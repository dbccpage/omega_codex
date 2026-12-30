import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
open scoped Matrix
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars Classical
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C G ι : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p] C] [CharZero C]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [HasQuad K] {r : Rad C} {δ δ₁ δ₂ : Chars G C → Kˣ →ₜ* Cˣ} {χ y : Chars G C} {g g₁ g₂ : Chars G C → C}

abbrev Sct (r : Rad C) (s : ∀ χ, H (δ χ)) : Prop := IsSec (monomials G C) (ball C .univ r.1) s
abbrev IsGenOnBall (r : Rad C) (δ : Chars G C → Kˣ →ₜ* Cˣ) : Prop := IsGen (monomials G C) (ball C .univ r.1) δ

theorem IsVectorFunctionOver.section_or_supercuspidal (h : IsVectorFunctionOver (hol G r) g) {s : ∀ χ, H (δ χ)} (k : Sct r s) : Sct r fun χ => g χ • s χ := IsSec.smul h.approx.unif k

theorem section_mul_right {s : ∀ χ, H (δ χ)} (h : Sct r s) (m : y ∈ bl G r) : Sct r fun χ => s (χ * y) :=
  IsSec.comp (affinoid_ball r.2.lt).unif h (· * y) (fun _ k => (bl G r).mul_mem k m) fun _ k =>
    ((IsVectorFunctionOver.of_mem (A := hol G r) (UnifLim.of_mem k).approx).right m).approx.unif

theorem offCollisions_of_mem_characterBall (h : IsGenOnBall r δ) (m : χ ∈ bl G r) : Off (δ χ) := ⟨fun k _ => (IsGen.avoids h m k).1, fun k _ => (IsGen.avoids h m k).2⟩

variable (r δ g) in
structure Coord where
  L : ∀ χ, H (δ χ) →ₗ[C] Emb p K → C
  s : Emb p K → ∀ χ, H (δ χ)
  hg : IsVectorFunctionOver (hol G r) g
  hs : ∀ a, Sct r (s a)
  hL : ∀ t, Sct r t → IsVectorFunctionOver (hol G r) fun χ => L χ (t χ)
  L_s : ∀ χ a, L χ (s a χ) = g χ • Pi.single a 1
  inj : ∀ χ ∈ bl G r, g χ ≠ 0 → Function.Injective (L χ)

theorem exists_coord (p2 : p ≠ 2) (h : IsGenOnBall r δ) : ∃ g : Chars G C → C, g 1 = 1 ∧ Nonempty (Coord r δ g) := by
  obtain ⟨b⟩ := (offCollisions_of_mem_characterBall h (one_mem _)).nonempty_basis p2
  choose s hs s1 using fun a => h.toIsFam.exists_sec p2 (bl G r).one_mem (offCollisions_of_mem_characterBall h (one_mem _)).2 (b a)
  choose l l1 hl using fun a => IsGen.exists_dual p2 h (bl G r).one_mem (b.coord a)
  let M (χ) : Matrix _ _ C := .of fun a b => l a χ (s b χ)
  have hM : IsVectorFunctionOver (hol G r) M := .matrix fun a b => .of_mem (hl a _ (hs b)).approx
  let L (χ) := (M χ).adjugate.mulVecLin ∘ₗ .pi (l · χ)
  have e (χ a) : L χ (s a χ) = (M χ).det • Pi.single a 1 := funext fun b =>
    (congrFun₂ (M χ).adjugate_mul b a).trans (by simp [Matrix.one_apply, Pi.single_apply])
  refine ⟨fun χ => (M χ).det, by simp only [M, l1, s1]; exact b.det_self, ⟨L, s, .det hM.entry, hs,
    fun t k => .pi fun a => IsVectorFunctionOver.sum _ fun b => (hM.adjugate.entry a b).mul (.of_mem (hl b t k).approx), e, fun χ m z => ?_⟩⟩
  obtain ⟨b⟩ := (offCollisions_of_mem_characterBall h m).nonempty_basis p2
  have := Module.Finite.of_basis b
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank b.equivFun.finrank_eq).2 fun v =>
    ⟨∑ a, v a • (M χ).det⁻¹ • s a χ, by simp only [map_sum, map_smul, e, inv_smul_smul₀ z, ← pi_eq_sum_univ']⟩

theorem exists_coords [Fintype ι] (p2 : p ≠ 2) {δ : ι → Chars G C → Kˣ →ₜ* Cˣ} (h : ∀ i, IsGenOnBall r (δ i)) :
    ∃ g : Chars G C → C, IsVectorFunctionOver (hol G r) g ∧ (∀ᶠ χ in gen G r, g χ ≠ 0) ∧ Nonempty (∀ i, Coord r (δ i) g) := by
  choose g g1 c using fun i => exists_coord p2 (h i)
  replace c (i) := (c i).some
  have hg (J) := IsVectorFunctionOver.prod J fun i => (c i).hg
  have e (i χ) := Finset.prod_erase_mul _ (g · χ) (Finset.mem_univ i)
  exact ⟨_, hg .univ, (hg _).gen_ne (one_mem _) (by simp [g1]), ⟨fun i => ⟨fun χ => (∏ j ∈ Finset.univ.erase i, g j χ) • (c i).L χ, (c i).s, hg _, (c i).hs,
    fun t k => (hg _).smul ((c i).hL t k), fun χ a => by simp only [LinearMap.smul_apply, (c i).L_s, smul_smul, e], fun χ m z =>
    (smul_right_injective _ (left_ne_zero_of_mul ((e i χ).trans_ne z))).comp ((c i).inj χ m (right_ne_zero_of_mul ((e i χ).trans_ne z)))⟩⟩⟩

namespace Coord
variable (c : Coord r δ g)

theorem L_sum (v : Emb p K → C) : c.L χ (∑ a, v a • c.s a χ) = g χ • v := by ext; simp [c.L_s, Pi.single_apply, mul_comm]
theorem surj (z : g χ ≠ 0) : Function.Surjective (c.L χ) := fun v => ⟨_, (c.L_sum _).trans (smul_inv_smul₀ z v)⟩
theorem sum_L (m : χ ∈ bl G r) (z : g χ ≠ 0) (h) : ∑ a, c.L χ h a • c.s a χ = g χ • h := c.inj χ m z (by rw [c.L_sum, map_smul])

@[simps] def right (m : y ∈ bl G r) : Coord r (fun χ => δ (χ * y)) fun χ => g (χ * y) where
  L χ := c.L _
  s a χ := c.s a _
  hg := c.hg.right m
  hs a := section_mul_right (c.hs a) m
  L_s χ := c.L_s _
  inj χ k := c.inj _ (mul_mem k m)
  hL t h := by
    have a (f : Chars G C → Chars G C) (e : f = id) (t : ∀ χ, H (δ (f χ))) : Sct r t → IsVectorFunctionOver (hol G r) fun χ => c.L _ (t χ) := by subst e; exact c.hL t
    have b (f : Chars G C → Emb p K → C) (h : IsVectorFunctionOver (hol G r) fun χ => f (χ * y⁻¹)) : IsVectorFunctionOver (hol G r) f := by simpa using h.right m
    exact b _ (a (· * y⁻¹ * y) (funext (by simp)) _ (section_mul_right h (inv_mem m)))

def mat (χ) (v : Emb p K → H (δ χ)) : Matrix (Emb p K) (Emb p K) C := .of fun a b => c.L χ (v b) a

theorem sc_mat {s : Emb p K → ∀ χ, H (δ χ)} (h : ∀ a, Sct r (s a)) : IsVectorFunctionOver (hol G r) fun χ => c.mat χ (s · χ) := .matrix fun a b => (c.hL _ (h b)).app a

theorem det_ne (m : χ ∈ bl G r) (z : g χ ≠ 0) (b : Module.Basis (Emb p K) C (H (δ χ))) : (c.mat χ b).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1
    (b.linearIndependent.map' (c.L χ) (LinearMap.ker_eq_bot.2 (c.inj χ m z))))).ne_zero

theorem vol_eq (m : χ ∈ bl G r) (z : g χ ≠ 0) (V : H (δ χ) [⋀^Emb p K]→ₗ[C] C) (v) :
    V v = (∏ _ : Emb p K, (g χ)⁻¹) * V (c.s · χ) * (c.mat χ v).det := by
  let e := LinearEquiv.ofBijective (c.L χ) ⟨c.inj χ m z, c.surj z⟩
  have : (fun a => (g χ)⁻¹ • c.s a χ) = Module.Basis.ofEquivFun e := funext fun a => by
    rw [Module.Basis.coe_ofEquivFun, e.eq_symm_apply]; show c.L χ _ = _; simp [c.L_s, z]
  rw [← smul_eq_mul _ (V _), ← V.map_smul_univ, this]
  exact DFunLike.congr_fun (V.eq_smul_basis_det (.ofEquivFun e)) v

variable (c₁ : Coord r δ₁ g₁) (c₂ : Coord r δ₂ g₂) (p2 : p ≠ 2) (F : Frame K) (h : IsGenOnBall r δ) {k₁ k₂ : Emb p K → ℕ}
  (e₁ : ∀ χ, Shift k₁ (δ₁ χ) (δ χ)) (e₂ : ∀ χ, Shift k₂ (δ₂ χ) (δ χ))
include p2 h

theorem exists_matrix : ∃ A : Chars G C → Matrix (Emb p K) (Emb p K) C, IsVectorFunctionOver (hol G r) A ∧ ∀ χ ∈ bl G r, wtPoly (δ χ) k₂ ≠ 0 → ∀ (v₁ : Emb p K → _) (v₂ : Emb p K → _) (t : Emb p K → C),
    (∀ a, F.shift (e₁ χ) (v₁ a) = t a • F.shift (e₂ χ) (v₂ a)) →
    A χ * c₁.mat χ v₁ = c₂.mat χ v₂ * Matrix.diagonal fun a => g₁ χ ^ 2 * wtPoly (δ χ) k₂ * t a := by
  choose s hs e using fun a => IsGen.exists_shift_eq F p2 h e₂ (IsSec.shift (c₁.hs a) F e₁)
  refine ⟨_, c₁.hg.smul (c₂.sc_mat hs), fun χ m q v₁ v₂ t k => ?_⟩
  by_cases z : g₁ χ = 0
  · simp [z]
  ext a b
  have : ∑ a, c₁.L χ (v₁ b) a • s a χ = wtPoly (δ χ) k₂ • g₁ χ • t b • v₂ b := (F.shift_bijective p2 (e₂ χ) q.isUnit).1 (by
    have := congrArg (F.shift (e₁ χ)) (c₁.sum_L m z (v₁ b))
    simp only [map_sum, map_smul] at this ⊢
    rw [← k, ← this, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [e a χ m, smul_comm])
  have := congr(c₂.L χ $this a)
  rw [Matrix.mul_diagonal, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mat, Matrix.of_apply, mul_comm (c₂.L χ _ _)] at this ⊢
  rw [this]; ring

end Coord

theorem exists_partner (p2 : p ≠ 2) (F : Frame K) (h : IsGenOnBall r δ) {k₁ k₂ : Emb p K → ℕ} (e₁ : ∀ χ, Shift k₁ (δ₁ χ) (δ χ))
    (e₂ : ∀ χ, Shift k₂ (δ₂ χ) (δ χ)) (hQ : IsVectorFunctionOver (hol G r) fun χ => wtPoly (δ χ) k₂) (q : wtPoly (δ χ) k₂ ≠ 0) {t : Chars G C → C}
    {u : ∀ χ, H (δ₁ χ)} {v : ∀ χ, H (δ χ)} (hu : Sct r u) (hv : Sct r v) (k : ∀ ψ ∈ bl G r, F.shift (e₁ ψ) (u ψ) = t ψ • v ψ) :
    ∃ (s₁ : ∀ χ, H (δ₁ χ)) (s₂ : ∀ χ, H (δ₂ χ)), (Sct r s₁ ∧ Sct r s₂ ∧ ∀ ψ ∈ bl G r, F.shift (e₁ ψ) (s₁ ψ) = t ψ • F.shift (e₂ ψ) (s₂ ψ)) ∧ s₁ χ = u χ := by
  obtain ⟨s, hs, e⟩ := IsGen.exists_shift_eq F p2 h e₂ hv
  refine ⟨_, _, ⟨(IsVectorFunctionOver.const (wtPoly (δ χ) k₂)⁻¹).section_or_supercuspidal (hQ.section_or_supercuspidal hu), (IsVectorFunctionOver.const (wtPoly (δ χ) k₂)⁻¹).section_or_supercuspidal hs, fun ψ m => ?_⟩, inv_smul_smul₀ q _⟩
  simp only [map_smul, k ψ m, e ψ m]; module

end ArtinSoluble.L.Blk.Dens
