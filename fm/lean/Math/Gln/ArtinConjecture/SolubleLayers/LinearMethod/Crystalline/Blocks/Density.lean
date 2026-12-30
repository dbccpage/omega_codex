import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Rank
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀}

theorem eventually_gen (h : χ₀ ∈ S.gen) (P : BallNeighbourhood χ₀) : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ S.gen := by
  refine (Site.eventually_clean h.1 P).and (eventually_all.2 fun u => eventually_all.2 fun σ => ?_)
  have := h.2 u σ
  simp only [abs_le, ← Finset.mem_Icc, eventually_all_finset] at this ⊢
  exact fun k m => ((BallNeighbourhood.Reg.of_hol ((S.hol_w u σ).sub (.const (k : C)))).ne (sub_ne_zero.2 (this k m))).mono fun _ => sub_ne_zero.1

inductive IsPol (P : BallNeighbourhood χ₀) : (S.X → (∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A) → A) → Prop
  | const {f : S.X → A} : P.RegOn S.gen f → IsPol P fun χ _ => f χ
  | coord (b k g) : IsPol P fun _ w => w b k g
  | add {Φ Ψ} : IsPol P Φ → IsPol P Ψ → IsPol P fun χ w => Φ χ w + Ψ χ w
  | mul {Φ Ψ} : IsPol P Φ → IsPol P Ψ → IsPol P fun χ w => Φ χ w * Ψ χ w

namespace IsPol
variable {J : Type}
theorem cst (a : A) : IsPol P fun _ _ => a := const ⟨_, .const a, by simp⟩
theorem sum (s : Finset J) {Φ : J → _} (h : ∀ j, IsPol P (Φ j)) : IsPol P fun χ w => ∑ j ∈ s, Φ j χ w := by
  simpa only [Finset.sum_fn] using Finset.sum_induction (s := s) Φ (IsPol P) (fun _ _ => add) (cst 0) fun j _ => h j
theorem prod (s : Finset J) {Φ : J → _} (h : ∀ j, IsPol P (Φ j)) : IsPol P fun χ w => ∏ j ∈ s, Φ j χ w := by
  simpa only [Finset.prod_fn] using Finset.prod_induction (s := s) Φ (IsPol P) (fun _ _ => mul) (cst 1) fun j _ => h j
theorem det [Fintype J] [DecidableEq J] {Φ : J → J → _} (h : ∀ i j, IsPol P (Φ i j)) : IsPol P fun χ w => (Matrix.of (Φ · · χ w)).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ => (cst _).mul (prod _ fun _ => h _ _)
end IsPol

def posOf (σ : ∀ u, Fin (S.a u) → Emb p (S.K u)) (χ : S.X) (x : ∀ a : Σ u, ν × Emb p (S.K u), H (twist (S.δ (a.1, a.2.1)) (onUnits (S.π a.1)) χ))
    (b : S.β) (k : Fin (S.a b.1)) : S.H b.1 → A := rep b χ ((F.F b.1).shift (S.shift b χ) (x ⟨b.1, b.2, σ b.1 k⟩))

theorem IsPol.isPoly {Φ} (h : IsPol P Φ) (gen : χ₀ ∈ S.gen) (σ) : ∃ (u : S.X → A) (Q : _), Approx P.U u ∧ IsUnit (u χ₀) ∧
    IsPoly (monomials S.G C) P.U (fun a : Σ u, ν × Emb p (S.K u) => twist (S.δ (a.1, a.2.1)) (onUnits (S.π a.1))) Q ∧
    ∀ᶠ χ in P.ballZariskiNhds, ∀ x, Q χ x = u χ * Φ χ (posOf F σ χ x) := by
  induction h with
  | const h =>
    obtain ⟨g, ⟨d, a, ne, c⟩, e⟩ := h
    exact ⟨_, _, a.smul P.aff (.const (1 : A)), (isUnit_iff C).2 (by simpa), .const c.unif, ((eventually_gen gen P).mp e).mono fun _ e _ => by simp [e]⟩
  | coord b k g =>
    obtain ⟨d, a, ne, cl⟩ := S.isOpen _ gen.1
    have : Blk.IsForm (monomials S.G C) P.U fun χ => (d χ • den b χ) • (LinearMap.proj g ∘ₗ rep b χ ∘ₗ (F.F b.1).shift (S.shift b χ)) := fun s hs => by
      obtain ⟨z, c, e⟩ := approx_rep (hs.shift (F.F b.1) (S.shift b)) g
      refine ((a _ P.aff).smul P.aff c).unif.congr fun χ m => ?_
      by_cases z : d χ = 0
      exacts [by simp [z], by simp [e χ m (cl χ z)]]
    exact ⟨_, _, a.smul (hol_den b) _ P.aff, (isUnit_den gen.1 b).smul (Units.mk0 _ ne),
      .form (⟨b.1, b.2, σ b.1 k⟩ : Σ u, ν × Emb p (S.K u)) this, .of_forall fun _ _ => rfl⟩
  | add _ _ x y =>
    obtain ⟨⟨u, Q, a, n, q, e⟩, u', Q', a', n', q', e'⟩ := And.intro x y
    exact ⟨_, _, a.mul P.aff a', n.mul n', (q.mul (.const a'.unif)).add (q'.mul (.const a.unif)), (e.and e').mono fun _ e _ => by simp only [e]; ring⟩
  | mul _ _ x y =>
    obtain ⟨⟨u, Q, a, n, q, e⟩, u', Q', a', n', q', e'⟩ := And.intro x y
    exact ⟨_, _, a.mul P.aff a', n.mul n', q.mul q', (e.and e').mono fun _ e _ => by simp only [e]; ring⟩

theorem dense (gen : χ₀ ∈ S.gen) (s : Bool) {Y} (hY : S.Mostly Y) : ∃ P : BallNeighbourhood χ₀, ∀ Φ, IsPol P Φ →
    (∀ᶠ χ in P.ballZariskiNhds, Y χ → ∀ w, (∀ b k, w b k ∈ F.blocks.half s b χ) → Φ χ w = 0) → ∀ w, (∀ b k, w b k ∈ S.Z b χ₀) → Φ χ₀ w = 0 := by
  have := isLocalRing C A
  obtain ⟨f, hf, f0, hY⟩ := hY
  obtain ⟨χ₁, f0⟩ := Function.ne_iff.1 f0
  obtain ⟨r, r1, den⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (density_bd_ball (C := C) (η := fun u j => S.δ (u, j)) S.odd (fun u => (F.B u).toBd₀) (full S)
    ⟨fun u σ => ⟨_, fun j => (like_δ (u, j)).wt (u := u) σ⟩, fun u _ _ ne => ⟨_, δ_ne ne⟩⟩ isLocal (hY.and (eventually_all.2 (shift_half F))))
  have P₁ : BallNeighbourhood χ₁ := Classical.ofNonempty
  obtain ⟨P, le⟩ := Site.exists_nbd_le_radius χ₀ (max_lt r1 P₁.lt)
  refine ⟨P, fun Φ h z w hw => ?_⟩
  have this u : ∃ (σ : Fin (S.a u) → Emb p (S.K u)) (τ : _), Function.LeftInverse τ σ ∧ ∀ k, side (σ k) = s :=
    have : Nonempty (Fin (S.a u)) := ⟨1, S.two_le u⟩
    have e := (Finset.equivFinOfCardEq (card_cmType u s)).symm
    ⟨_, _, Function.leftInverse_invFun (Subtype.val_injective.comp e.injective), fun k => (Finset.mem_filter.1 (e k).2).2⟩
  choose σ τ inv sd using this
  obtain ⟨u, Q, -, un, q, e⟩ := h.isPoly F gen σ
  obtain ⟨d, a, d0, ok⟩ := (e.and z).and (eventually_gen gen P)
  replace den := den ⟨le_of_max_le_left le, P.lt⟩ _ (q.mul (.const ((a.mul P.aff (hf _ P.aff)).smul P.aff (.const (1 : A))).unif)) (fun χ m y x hx => by
    by_cases z : d χ * f χ = 0
    · simp only [z, zero_smul, mul_zero]
    obtain ⟨⟨e, k⟩, g⟩ := ok χ m (left_ne_zero_of_mul z)
    refine mul_eq_zero_of_left ((e x).trans (mul_eq_zero_of_right _ (k (y.1 g (right_ne_zero_of_mul z)) _ fun b k => ?_))) _
    exact (half_eq F g.1 s).ge (Submodule.mem_map_of_mem (y.2 b s _ (sd b.1 k ▸ hx ⟨b.1, b.2, σ b.1 k⟩))))
  have this b k : ∃ t : ∀ χ, S.Block b χ, IsSec (monomials S.G C) P.U t ∧ rep b χ₀ ((F.F b.1).shift (S.shift b χ₀) (t χ₀)) = w b k := by
    obtain ⟨x, e⟩ := (shift_bijective F (b := b) (gen.2 _).flat).2 (S.cls b χ₀ (w b k))
    obtain ⟨t, a, rfl⟩ := (isFam_twist P.aff _ _).exists_sec S.odd P.mem (off_gen (gen.2 _)).2 x
    exact ⟨t, a, e ▸ rep_cls gen.1 (hw b k)⟩
  choose t ht tw using this
  have ap : UnifLim (monomials S.G C) P.U fun χ => Q χ fun a => t (a.1, a.2.1) (τ a.1 a.2.2) χ := by
    clear den ok e
    induction q with
    | const h => exact h
    | form a h => exact h _ (ht (a.1, a.2.1) _)
    | add _ _ a b => exact a.add b
    | mul _ _ a b => exact a.mul P.aff.unif b
  have : d χ₀ • Q χ₀ (fun a => t (a.1, a.2.1) (τ a.1 a.2.2) χ₀) = 0 := (Module.forall_dual_apply_eq_zero_iff C _).1 fun μ =>
    ((a.unif.smul P.aff.unif ap).map ⟨μ, S.continuous_linear μ⟩).approx.eq_zero_of_mul (p := p) (hf _ P.aff) P.pos
      (ball_mono (le_of_max_le_right le) P₁.mem) f0 (fun χ m n => by
        by_cases z : d χ = 0
        · simp only [z, zero_smul, map_zero]
        have := den χ m (fun u j => (off_gen (b := (u, j)) ((ok χ m z).2.2 u)).2) fun a => t (a.1, a.2.1) (τ a.1 a.2.2) χ
        rw [mul_smul_one, smul_eq_zero_iff_right (mul_ne_zero z n)] at this
        rw [this, smul_zero, map_zero]) χ₀ P.mem
  rw [smul_eq_zero_iff_right d0, BallNeighbourhood.self e, un.mul_right_eq_zero] at this
  exact (congrArg _ (funext₂ fun b k => ((tw b _).trans (congrArg _ (inv b.1 k))).symm)).trans this

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem density (h : χ₀ ∈ S.gen) (s : Bool) (x : ∀ b, S.Basis b χ₀)
    (Q : MvPolynomial (Σ b : S.β, Fin (S.a b.1) × Fin (2 * S.a b.1)) (S.X → A)) (reg : ∀ (P : BallNeighbourhood χ₀) m, P.RegOn S.gen (Q.coeff m))
    (z : S.Mostly fun χ => ∀ w : ∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A, (∀ b k, w b k ∈ F.blocks.half s b χ) →
      (∀ b k, w b k = ∑ l, w b k ((x b).g l) • (x b).κ l χ) → (∀ b l, (x b).κ l χ ∈ S.Z b χ) →
      Q.eval₂ (Pi.evalRingHom _ χ) (fun j => w j.1 j.2.1 ((x j.1).g j.2.2)) = 0) (m) : Q.coeff m χ₀ = 0 := by
  obtain ⟨P, den⟩ := dense F h s z
  replace den := den (fun χ w => Q.eval₂ (Pi.evalRingHom _ χ) fun j => w j.1 j.2.1 ((x j.1).g j.2.2))
    (.sum Q.support fun m => (IsPol.const (reg P m)).mul (.prod m.support fun j => by
      simpa using IsPol.prod (P := P) (.range (m j)) fun _ => .coord j.1 j.2.1 ((x j.1).g j.2.2))) (by
    filter_upwards [eventually_all.2 fun b => (x b).span P, eventually_all.2 fun b => eventually_all.2 fun l => ((x b).sec P l).2] with χ a c y w hw
    exact y w hw (fun b k => a b _ (F.blocks.half_le _ _ _ (hw b k))) c)
  replace den (y) : Q.eval₂ (Pi.evalRingHom _ χ₀) y = 0 := by
    simpa [fun b => BallNeighbourhood.self ((x b).dual P)] using den (fun b k => ∑ l, y ⟨b, k, l⟩ • (x b).κ l χ₀)
      fun b k => Submodule.sum_smul_mem _ _ fun l _ => BallNeighbourhood.self ((x b).sec P l).2
  by_cases! o : m ∉ Q.support
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 o]; rfl
  refine (Module.forall_dual_apply_eq_zero_iff C _).1 fun μ => ?_
  have : ∑ m ∈ Q.support, MvPolynomial.monomial m (μ (Q.coeff m χ₀)) = 0 := MvPolynomial.funext fun y => by
    rw [map_zero, ← μ.map_zero, ← den fun j => algebraMap C A (y j), CompatibilityTheory.MvPolynomial.eval₂_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.eval_monomial, mul_comm, ← smul_eq_mul, ← μ.map_smul, Algebra.smul_def, mul_comm]; simp [Finsupp.prod]
  simpa only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial, Finset.sum_ite_eq', o, if_true, CompatibilityTheory.MvPolynomial.coeff_zero] using congrArg (MvPolynomial.coeff m) this

end ArtinSoluble.L.Crys.CrystallineBlocks
