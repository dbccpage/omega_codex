import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.GaloisNormalisedCocycles
open Filter Topology
open scoped commutatorElement
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Chars Blk Function
open Crys (coc)
open Crys.CrystallineBlocks (IsGal)
variable {p : ℕ} [Fact p.Prime] {C G α : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  {U : Set (Chars G C)} {χ : Chars G C} {f g h : Chars G C → C}

def zariskiNhdsChar (hU : Affinoid U) (χ : Chars G C) : Filter (Chars G C) where
  sets := {Z | ∃ h : Chars G C → C, Approx U h ∧ h χ ≠ 0 ∧ ∀ ψ ∈ U, h ψ ≠ 0 → ψ ∈ Z}
  univ_sets := ⟨_, .const 1, one_ne_zero, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨_, a, b, c⟩ s => ⟨_, a, b, fun ψ m n => s (c ψ m n)⟩
  inter_sets := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
    ⟨_, a.mul hU a', mul_ne_zero b b', fun ψ m n => ⟨c ψ m (left_ne_zero_of_mul n), c' ψ m (right_ne_zero_of_mul n)⟩⟩

theorem Reg.of_approx (h : Approx U f) : Reg U χ f := ⟨_, .const 1, one_ne_zero, by simpa using h⟩

theorem Reg.of_mul (hU : Affinoid U) (hg : Reg U χ g) (ne : g χ ≠ 0) (hh : Reg U χ h) (e : ∀ᶠ ψ in zariskiNhdsChar hU χ, h ψ = f ψ * g ψ) : Reg U χ f := by
  obtain ⟨⟨a, a1, a2, a3⟩, ⟨b, b1, b2, b3⟩, c, c1, c2, c3⟩ := And.intro hg (And.intro hh e)
  refine ⟨_, c1.mul hU (b1.mul hU a3), by simp [*], (c1.mul hU (a1.mul hU b3)).congr fun ψ m => ?_⟩
  by_cases z : c ψ = 0
  · simp [z]
  · rw [show h ψ = _ from c3 ψ m z]; ring

theorem Reg.det [Fintype α] [DecidableEq α] (hU : Affinoid U) {M : Chars G C → Matrix α α C} (h : ∀ i j, Reg U χ (M · i j)) :
    Reg U χ fun ψ => (M ψ).det := by
  simp only [Matrix.det_apply']
  exact .sum hU _ fun _ => .mul hU (.of_approx (.const _)) (.prod hU _ fun _ => h _ _)

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

section One
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {δ δ' : Kˣ →ₜ* Cˣ} {k : Emb p K → ℕ} {ψ : K.fixingSubgroup → C} {o : K.fixingSubgroup}

theorem off_gal (h : IsGal δ ψ) (ne : ψ o ≠ 1) (s : Shift k δ' δ) (off : AvoidsH2Collisions δ') : Off δ := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ⟨fun m le => BlockBundleRank.avoids0.2 fun e => ne ?_, fun m lt => BlockBundleRank.avoids2.2 fun e =>
    BlockBundleRank.avoids2.1 (off (m + fun σ => (k σ : ℤ)) fun σ => by have := lt σ; simp only [Pi.add_apply]; omega) ?_⟩
  · obtain ⟨r, a, rfl⟩ := h
    have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
    obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val.comp (map_continuous r)).norm).bddAbove
    have : ‖(BlockBundleRank.X C m (BlockBundleRank.P K) : C)‖ ≤ 1 := not_lt.1 fun l => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M l
      exact hn.not_ge (hM ⟨art K (BlockBundleRank.P K) ^ n, by rw [← e]; simp only [comp, map_pow, Units.val_pow_eq_pow_val, norm_pow]; rfl⟩)
    rw [BlockBundleRank.X_P, norm_zpow, Pow.norm_p p C, zpow_le_one_iff_right_of_lt_one₀ (Pow.inv_p_pos p) (Pow.inv_p_lt p)] at this
    have z := (Finset.sum_eq_zero_iff_of_nonpos fun σ _ => le σ).1 (le_antisymm (Finset.sum_nonpos fun σ _ => le σ) this)
    obtain rfl : r = 1 := onUnits_injective (e.trans (ext_val fun u => show _ = 1 by simp [BlockBundleRank.X_val, Blk.mono, z]))
    exact (a o).symm
  · rw [BlockBundleRank.shift_iff.1 s, e, BlockBundleRank.X_add]; exact mul_right_comm (G := Chars _ C) ..

theorem cocycle_commutator₃ (h : IsGal δ ψ) {z b} (hz : z ∈ coc b ψ) (o g) : z ⁅o, g⁆ = (ψ o - 1) * z g - (ψ g - 1) * z o := by
  have one : ψ ⁅o, g⁆ = 1 := by obtain ⟨r, a, -⟩ := h; rw [← a]; simp [commutatorElement_def]
  have := hz.2.2 ⁅o, g⁆ (g * o)
  rw [one, show ⁅o, g⁆ * (g * o) = o * g by simp [commutatorElement_def], hz.2.2 o, hz.2.2 g] at this
  linear_combination -this

theorem cls_bijective (h : IsGal δ ψ) (ne : ψ o ≠ 1) : Bijective (h.cls o) :=
  ⟨h.injective (sub_ne_zero.2 ne).isUnit, fun x => let ⟨z, e⟩ := h.exists_cls o x;
    ⟨(ψ o - 1)⁻¹ • z, by rw [LinearMap.map_smul, e, inv_smul_smul₀ (sub_ne_zero.2 ne)]⟩⟩

variable (δ ψ o) in
def commutatorValues₂ : H δ →ₗ[C] K.fixingSubgroup → C := Classical.epsilon fun q => ∀ b, ∀ z ∈ coc b ψ, q (ofGal _ fun g _ => z g) = fun g => z ⁅o, g⁆

theorem com_ofGal_eq_commutator (h : IsGal δ ψ) (ne : ψ o ≠ 1) : ∀ b, ∀ z ∈ coc b ψ, commutatorValues₂ δ ψ o (ofGal _ fun g _ => z g) = fun g => z ⁅o, g⁆ := by
  let e := LinearEquiv.ofBijective _ (cls_bijective h ne)
  refine Classical.epsilon_spec (p := fun q : H δ →ₗ[C] K.fixingSubgroup → C =>
    ∀ b, ∀ z ∈ coc b ψ, q (ofGal _ fun g _ => z g) = fun g => z ⁅o, g⁆)
    ⟨.funLeft C C (⁅o, ·⁆) ∘ₗ (coc o ψ).subtype ∘ₗ e.symm.toLinearMap, fun b z hz => funext fun g => ?_⟩
  show (e.symm _).1 ⁅o, g⁆ = _
  have eq := e.apply_symm_apply (ofGal _ fun g _ => z g)
  generalize e.symm _ = w at eq ⊢
  obtain ⟨r, a, m, c⟩ := h.mat
  have c' := Submodule.smul_mem _ (-1 : C) (c w.2)
  obtain ⟨t, ht⟩ := (ofGal_eq_zero a (add_mem (c hz) c')).1 (by
    rw [ofGal_add a (c hz) c', ofGal_smul a (c w.2), ← eq, neg_one_smul]; exact add_neg_cancel _)
  have (g : K.fixingSubgroup) : z g + -1 * w.1 g = ψ g * t () - t () := by have := congrFun (ht g) (); rwa [m] at this
  rw [cocycle_commutator₃ h hz, cocycle_commutator₃ h w.2]; linear_combination (ψ g - 1) * this o - (ψ o - 1) * this g

variable (ψ : K.fixingSubgroup →ₜ* Cˣ) [T2Space G] (π : K.fixingSubgroup →ₜ* G)

abbrev onK (χ : Chars G C) : Kˣ →ₜ* Cˣ := twist (onUnits ψ) (onUnits π) χ
abbrev onG (χ : Chars G C) (g : K.fixingSubgroup) : C := χ (π g) * ψ g

theorem isGal (χ : Chars G C) : IsGal (onK ψ π χ) (onG ψ π χ) := ⟨ψ * χ.comp π, fun _ => mul_comm _ _, DFunLike.ext _ _ fun _ => rfl⟩

theorem zariski_eventually_onG_ne_one (hU : Affinoid U) (ne : onG ψ π χ o ≠ 1) : ∀ᶠ ξ in zariskiNhdsChar hU χ, onG ψ π ξ o ≠ 1 :=
  ⟨_, ((Approx.apply _).mul hU (.const _)).sub (.const 1), sub_ne_zero.2 ne, fun _ _ => sub_ne_zero.1⟩

theorem reg_com_of_isSec (hU : Affinoid U) (mem : χ ∈ U) (ne : onG ψ π χ o ≠ 1) {s : ∀ χ, H (onK ψ π χ)} (h : IsSec (monomials G C) U s) (g) :
    Reg U χ fun ξ => commutatorValues₂ _ (onG ψ π ξ) o (s ξ) g := by
  obtain ⟨R⟩ := Fn.nonempty p C hU.unif ⟨_, mem⟩
  obtain ⟨x, hx⟩ := R.exists_char (fun _ => ψ) (fun _ => .const _) fun ε h =>
    (((Units.continuous_val.comp (map_continuous ψ)).tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt 1 h)).mono fun _ k _ _ => k.le
  obtain ⟨y, hy⟩ := R.exists_char (fun χ : Chars G C => χ.comp π) (fun g => (Approx.apply (π g)).unif) fun ε h =>
    ((map_continuous π).tendsto' 1 1 (map_one _)).eventually (hU.equi ε h)
  have e g χ m : R.ev χ ((x * y) g) = _ := ((R.ev χ).map_mul (x g).1 (y g).1).trans (congrArg₂ _ (hx g χ m) (hy g χ m))
  generalize x * y = r at e
  have u : R.IsUniversalCharacter₂ (onUnits r) (onK ψ π) := fun χ m => ⟨R.isHom χ, fun u => e _ χ m⟩
  obtain ⟨c, hc⟩ := u.exists_cls h
  have i : IsGal (onUnits r) (r ·) := ⟨r, fun _ => rfl, rfl⟩
  obtain ⟨z, hz⟩ := i.exists_cls o c
  have e' g χ m : R.ev χ (r g) = onG ψ π χ g := (e g χ m).trans (mul_comm _ _)
  refine .of_mul hU (.of_approx (R.hol (r o - 1)).approx) (by rwa [map_sub, map_one, e' _ _ mem, sub_ne_zero])
    (.of_approx (R.hol (z.1 ⁅o, g⁆)).approx) ?_
  filter_upwards [zariski_eventually_onG_ne_one ψ π hU ne, show U ∈ zariskiNhdsChar hU χ from ⟨_, .const 1, one_ne_zero, fun _ m _ => m⟩] with ξ n m
  have := com_ofGal_eq_commutator (isGal ψ π ξ) n o (fun g => R.ev ξ (z.1 g)) ⟨(R.continuous ξ).comp z.2.1, by simp only [z.2.2.1, map_zero],
    fun _ _ => by simp only [z.2.2.2, map_add, map_mul, e' _ ξ m]⟩
  rw [← i.map_cls (u ξ m) z, hz, LinearMap.map_smulₛₗ, hc ξ m, LinearMap.map_smul] at this
  exact (congrFun this g).symm.trans (mul_comm _ _)

variable (K) [HasQuad K]

def sides : Fin (half K) ⊕ Fin (half K) ≃ Emb p K := (Equiv.boolProdEquivSum _).symm.trans (.ofBijective _ (enum_bijective K).1)

@[simp] theorem sides_inl (j) : sides K (.inl j) = enum K false j := rfl
@[simp] theorem sides_inr (j) : sides K (.inr j) = enum K true j := rfl
end One

variable [IsAlgClosed C] [IsFiniteZpModule p G] [IsMulTorsionFree G] {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)]
  [∀ v, HasQuad (K v)] {φ : ∀ v, (K v)ˣ →ₜ* G} {v : V} {F : Frame (K v)} {δ δ' : (K v)ˣ →ₜ* Cˣ} {k : Emb p (K v) → ℕ} {E : Edge p G}

theorem exists_tau (hp : p ≠ 2) (B : Bd F) (full : Full φ) (hE : IsLocal E (φ v)) (s : Shift k δ' δ)
    (q : ∀ χ : Chars G C, H (twist δ (φ v) χ) →ₗ[C] Fin (half (K v)) ⊕ Fin (half (K v)) → C) : ∃ τ : Chars G C → C,
    (∀ U, Affinoid U → ∀ χ ∈ U, Off (twist δ (φ v) χ) →
      (∀ x : ∀ ψ, H (twist δ (φ v) ψ), IsSec (monomials G C) U x → ∀ i, Reg U χ fun ψ => q ψ (x ψ) i) → Reg U χ τ) ∧
    (∀ χ, Off (twist δ (φ v) χ) → Off (twist δ' (φ v) χ) → wtPoly (twist δ (φ v) χ) k ≠ 0 → Injective (q χ) → τ χ ≠ 0) ∧
    ∀ᶠ χ in E.near C, ∃ M₀ M₁ : Matrix (Fin (half (K v))) (Fin (half (K v))) C,
      letI N := Matrix.of fun i j => q χ (B.h _ (sides _ j)) i
      (Matrix.of fun i j => q χ (F.shift (shift_twist s (φ v) χ) (B.h _ (enum _ false j))) i) = N * M₀.fromRows (0 : Matrix (Fin (half (K v))) _ C) ∧
      (Matrix.of fun i j => q χ (F.shift (shift_twist s (φ v) χ) (B.h _ (enum _ true j))) i) = N * (0 : Matrix (Fin (half (K v))) _ C).fromRows M₁ ∧
      N.det * N.det * (M₀.det * M₁.det) = wtPoly (twist δ (φ v) χ) k * τ χ := by
  classical
  have ex (χ : Chars G C) (o : Off (twist δ (φ v) χ)) : ∃ t : C,
      ∀ x : Emb p (K v) → _, (Matrix.of fun j => q χ (x (sides _ j))).det = t * B.vol _ x := by
    obtain ⟨b⟩ := o.nonempty_basis hp
    let w := (Matrix.detRowAlternating.compLinearMap (q χ)).domDomCongr (sides (K v))
    have e (w : _ [⋀^Emb p (K v)]→ₗ[C] C) (x) : w x = w b * b.det x := congr($(w.eq_smul_basis_det b) x)
    exact ⟨w b / B.vol _ b, fun x => (e w x).trans (by rw [e (B.vol _) x, ← mul_assoc, div_mul_cancel₀ _ (vol_basis B o b)])⟩
  choose! t ht using ex
  obtain ⟨u, hu, e⟩ := exists_det_eq hp B full hE s
  refine ⟨fun χ => t χ * t χ * u χ, fun U hU χ m o r => ?_, fun χ o o' w i => mul_ne_zero (mul_self_ne_zero.2 ?_) ((e χ o o').1 w), ?_⟩
  · obtain ⟨b⟩ := o.nonempty_basis hp
    choose x hx e using fun σ => (isFam_twist hU δ (φ v)).exists_sec hp m o.2 (b σ)
    obtain ⟨z, h⟩ := reg_vol hp B hU m o
    have : Reg U χ t := .of_mul hU (h x hx) (by simpa only [e] using vol_basis B o b)
      (.det hU (M := fun ψ => .of fun j => q ψ (x (sides _ j) ψ)) fun _ => r _ (hx _))
      (Eventually.mono (f := zariskiNhdsChar hU χ) (p := fun ψ => Off (twist δ (φ v) ψ)) z fun ψ o => ht ψ o (x · ψ))
    exact (this.mul hU this).mul hU (.of_hol hU hu)
  · obtain ⟨b⟩ := o.nonempty_basis hp
    exact left_ne_zero_of_mul ((ht χ o b).symm.trans_ne ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
      ((b.linearIndependent.comp _ (sides _).injective).map' (q χ) (LinearMap.ker_eq_bot.2 i)))).ne_zero)
  filter_upwards [shift_h hp B hE s, near_twist hE δ B.c, near_twist hE δ' B.c] with χ sp ⟨n, o⟩ ⟨n', o'⟩
  obtain ⟨b, hb⟩ := B.basis n
  let y (σ) := F.shift (shift_twist s (φ v) χ) (B.h _ σ)
  let M := (b.toMatrix y).submatrix (sides _) (sides _)
  have z (t i j) : b.repr (y (enum _ t j)) (enum _ (!t) i) = 0 := Finsupp.notMem_support_iff.1 fun h => by
    have := b.mem_span_image.1 (hb ▸ sp (enum _ t j)) h
    simp [cmType, (enum_bijective (K v)).2] at this
  have blk : M = .fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by ext (i | i) (j | j); exacts [rfl, z true i j, z false i j, rfl]
  have mul (i j) : q χ (y (sides _ j)) i = ∑ l, q χ (B.h _ (sides _ l)) i * M l j := by
    rw [← b.sum_repr (y _), ← (sides _).sum_comp, map_sum, Finset.sum_apply, ← hb]
    exact Finset.sum_congr rfl fun _ _ => by rw [LinearMap.map_smul]; exact mul_comm _ _
  rw [blk] at mul
  refine ⟨M.toBlocks₁₁, M.toBlocks₂₂, Matrix.ext fun i j => (mul i (.inl j)).trans (by simp [Matrix.mul_apply]),
    Matrix.ext fun i j => (mul i (.inr j)).trans (by simp [Matrix.mul_apply]), ?_⟩
  have d1 : (Matrix.of fun i j => q χ (B.h _ (sides _ j)) i).det = _ := (Matrix.det_transpose _).trans (ht χ o (B.h _))
  have d2 : B.vol _ b * b.det y = _ := congr($((B.vol _).eq_smul_basis_det b) y).symm.trans ((e χ o o').2 (B.h _))
  rw [hb, B.vol_h n, B.vol_h n', one_mul] at d2
  rw [d1, B.vol_h n, ← Matrix.det_fromBlocks_zero₁₂ _ 0, ← blk, Matrix.det_submatrix_equiv_self, ← b.det_apply, d2]; ring

end ArtinSoluble.L.Multivectors.SeedGaloisForm
