import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.LocalVectorProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.RationalPoints
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.HaarJacobian
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Tm
open ArtinSoluble.L.Loc (ext0 IsCc)
open ArtinSoluble.L.Loc.LocalModelProperties (extendByZeroFromUnits_val extendByZeroFromUnits_of_not_isUnit isCc_extendByZeroFromUnits)
open ArtinSoluble.L.Op (away)
variable (𝔰 : Stage Q K F) {n : ℕ}

theorem norm_lo (v) (x : K) : ‖lo 𝔰.X v x‖ ≤ 1 ↔ (𝔰.X.pl v).valuation K x ≤ 1 := by
  have key {A B : Type} [NormedField A] [NormedField B] (e : A ≃+* B) (h : IsHomeomorph e) (x) : ‖e x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
    have : ‖e x⁻¹‖ < 1 ↔ ‖x⁻¹‖ < 1 := by
      simp only [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, ← map_pow]
      rw [← map_zero e]; exact h.isInducing.tendsto_nhds_iff.symm
    by_cases z : x = 0
    · simp [z]
    · simpa [one_le_inv_iff₀, z] using this.not
  rw [RingHom.comp_apply, 𝔰.X.π_eq]
  refine (key (𝔰.X.iso v) (𝔰.X.homeo v) _).trans (Valued.toNormedField.norm_le_one_iff.trans ?_)
  rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; rfl

theorem lt_int {w} (h : w ∈ lt K a b n) (v) : w.map (lo 𝔰.X v) ∈ radInt (𝒦 v) a b := fun r c => by
  obtain ⟨x, e⟩ := mem_lt.1 h r c
  rw [map_apply, norm_lo, e]
  exact (𝔰.X.pl v).valuation_le_one (K := K) (n * x)

theorem dense_lo (y : ∀ v, 𝒦 v) : ∃ x : K, ∀ v, ‖lo 𝔰.X v x - y v‖ ≤ 1 := by
  have d := (localMatrixHomeomorph F 1).surjective.denseRange.comp ((mulVec_surjective_iff_isUnit.2 (isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis 1))).denseRange.comp
    (DenseRange.piMap fun _ => Q.dense) (continuous_const.matrix_mulVec continuous_id)) (localMatrixHomeomorph F 1).continuous
  obtain ⟨c, h⟩ := d.mem_nhds (x := fun v => .of fun _ _ => y v) (eventually_all.2 fun v =>
    (((continuous_apply v).matrix_elem 0 0).tendsto _).eventually_mem (Metric.closedBall_mem_nhds _ one_pos))
  refine ⟨(𝔰.basis 1).equivFun.symm c 0 0, fun v => ?_⟩
  have : ‖localMatrixHomeomorph F 1 (mx _ _ *ᵥ Q.e ∘ c) v 0 0 - y v‖ ≤ 1 := mem_closedBall_iff_norm.1 (h v)
  rwa [matrixInBasis_mulVec, unv_cv_eq_map_lo] at this

theorem hasCosetSum_tame_mul_wild_via_chineseRemainder (cop : ¬ p ∣ n) {f : _ → ℂ_[p]} {y} (h : HasCosetSum (away p (lt K a b n)) f y) {g : ∀ v, _ → ℂ_[p]} {z : P → ℂ_[p]} (h' : ∀ v, HasCosetSum (radicalIntAddSubgroup (𝒦 v) a b) (g v) (z v)) :
    HasCosetSum (lt K a b n) (fun w => f w * ∏ v, g v (w.map (lo 𝔰.X v))) (y * ∏ v, z v) := by
  have hp : p.Prime := Fact.out
  have n0 : n ≠ 0 := by rintro rfl; simp at cop
  have un (v) {n : ℕ} (c : p.Coprime n) (x : K) : ‖lo 𝔰.X v (n • x)‖ = ‖lo 𝔰.X v x‖ := by
    rw [nsmul_eq_mul, RingHom.map_mul, map_natCast, norm_mul, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 c, one_mul]
  have := h.mul ((HasCosetSum.pi h').comap (AddMonoidHom.pi fun v => (lo 𝔰.X v).toAddMonoidHom.mapMatrix) fun y => by
    choose x e using fun r c => dense_lo 𝔰 (y · r c)
    exact ⟨x, fun v _ r c => e r c v⟩) fun y => by
      obtain ⟨z, e, co, m, l⟩ := ArtinSoluble.L.Op.Tm.Full.split (lattice_lt K a b n0).full p y
      exact ⟨_, m, sub_mem_comm_iff.1 fun v _ r c => (un v co _).ge.trans (lt_int 𝔰 l v r c)⟩
  refine (congrArg (HasCosetSum · _ _) (le_antisymm ?_ ?_)).mp this
  swap
  · exact fun w m => ⟨ArtinSoluble.L.Op.Tm.le_away m, fun v _ => lt_int 𝔰 m v⟩
  rintro w ⟨⟨i, m⟩, int⟩
  refine mem_lt.2 fun r c => ?_
  have n0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 n0
  obtain ⟨x, e⟩ := n0.isUnit.dvd (a := w r c)
  refine (IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x fun u => ?_).imp fun _ h => e.trans (congrArg _ h.symm)
  by_cases t : u ∈ ArtinSoluble.L.Op.tame p K
  · obtain ⟨y, h⟩ := mem_lt.1 m r c
    rw [Matrix.smul_apply, e, ← mul_smul_comm, mul_right_inj' n0, nsmul_eq_mul, Nat.cast_pow] at h
    have one : u.valuation K p = 1 := (u.valuation_eq_one_iff_notMem (K := K)).2 t
    have : u.valuation K (y : K) ≤ 1 := u.valuation_le_one y
    rwa [← h, Valuation.map_mul, Valuation.map_pow, one, one_pow, one_mul] at this
  · obtain ⟨v, rfl⟩ := 𝔰.X.range_place.ge t
    rw [← norm_lo, ← un v (hp.coprime_iff_not_dvd.2 cop), nsmul_eq_mul, ← e]
    exact int v trivial r c

theorem exists_along {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] {F : Model 𝔈 L} {s t t'} (h : IsTerm (a := a) (b := b) F s t t') :
    ∃ (T : DominantFunction F (a + b)) (ι : Type) (_ : Fintype ι) (T₁ : ι → DominantFunction F a) (T₂ : ι → DominantFunction F b), T.Inv ∧ t = T.vec s ∧
    (∀ β, t' β = ∑ n, (T₁ n).vec s β.1 * (T₂ n).vec s β.2) ∧ ∀ {i l y}, HasCosetSum (radicalIntAddSubgroup L a b) (fun w => ext0 T.Ψ (tri l (p ^ i • w))) y →
    ∀ u x : Fin F.a → SquareMatrix₁₃ a ℂ_[p] × SquareMatrix₁₃ b ℂ_[p],
      y * (evalAt T.P (fun i => tri (u i) 0) * ∏ i, (u i).1.det ^ b) * (evalAt T.R (fun i => tri (x i) 0) * ∏ i, (x i).2.det ^ a) =
      (((p ^ i : ℕ) : ℂ_[p]) ^ 2) ^ (F.a * (a * b)) *
      ∑ n, ext0 (T₁ n).Ψ l.1 * ext0 (T₂ n).Ψ l.2 * (evalAt (T₁ n).P (Prod.fst ∘ u) * evalAt (T₂ n).P (Prod.snd ∘ u)) *
        (evalAt (T₁ n).R (Prod.fst ∘ x) * evalAt (T₂ n).R (Prod.snd ∘ x)) := by
  obtain ⟨T, ι, _, T₁, T₂, inv, e, e', H⟩ := h
  refine ⟨T, ι, _, T₁, T₂, inv, e, e', @fun i ⟨l₁, l₂⟩ y h u x => ?_⟩
  by_cases un : IsUnit l₁ ∧ IsUnit l₂
  · obtain ⟨⟨g, rfl⟩, g', rfl⟩ := un
    simp only [extendByZeroFromUnits_val]
    rw [← H (g, g'), along_eq T.cc inv.Ψ (g, g') h, F.finrank_eq]; ring
  · have z (w) : ext0 T.Ψ (tri (l₁, l₂) w) = 0 := extendByZeroFromUnits_of_not_isUnit _ (by simpa only [isUnit_iff_isUnit_det, det_tri, IsUnit.mul_iff] using un)
    simp only [z] at h
    rcases not_and_or.1 un with n | n <;> simp only [h.unique .zero, extendByZeroFromUnits_of_not_isUnit _ n, zero_mul, mul_zero, Finset.sum_const_zero]

end ArtinAllFields.EF.Op.Tm
