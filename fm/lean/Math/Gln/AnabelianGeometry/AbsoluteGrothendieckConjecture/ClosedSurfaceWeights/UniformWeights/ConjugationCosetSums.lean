import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.Basic

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMoments AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ProcyclicUniformWeights.U1
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

def conjEndHoms (N : Subgroup F) (hN : N.Normal) (x : F) : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N) where
  toFun φ := ⟨fun y => (φ : N → ℂ_[p]) ⟨x * y * x⁻¹, hN.conj_mem _ y.2 x⟩,
    mem_continuousPadicComplexHoms p _ ((continuousPadicComplexHoms_continuous p N φ).comp
      ((((continuous_const (y := x)).mul continuous_subtype_val).mul
        (continuous_const (y := x⁻¹))).subtype_mk fun y : N => hN.conj_mem _ y.2 x))
      (fun u v => by
        rw [← continuousPadicComplexHoms_map_mul p N φ]
        exact congrArg _ (Subtype.ext (by simp only [Subgroup.coe_mul]; group)))⟩
  map_add' φ ψ := Subtype.ext rfl
  map_smul' r φ := Subtype.ext rfl

theorem conjEndHoms_spec (N : Subgroup F) (hN : N.Normal) (x : F) :
    CSpecC p N x (conjEndHoms p N hN x) := by
  intro φ y z hz
  show (φ : N → ℂ_[p]) ⟨x * y * x⁻¹, hN.conj_mem _ y.2 x⟩ = _
  exact congrArg (φ : N → ℂ_[p])
    (Subtype.ext hz.symm : (⟨x * y * x⁻¹, hN.conj_mem _ y.2 x⟩ : N) = z)

theorem cSpecC_unique (N : Subgroup F) (hN : N.Normal) (x : F) (c c2 : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (h1 : CSpecC p N x c) (h2 : CSpecC p N x c2) : c = c2 :=
  LinearMap.ext fun φ => Subtype.ext (funext fun y => by
    rw [h1 φ y ⟨x * y * x⁻¹, hN.conj_mem _ y.2 x⟩ rfl, h2 φ y ⟨x * y * x⁻¹, hN.conj_mem _ y.2 x⟩ rfl])

theorem cSpecC_one (N : Subgroup F) : CSpecC p N 1 1 := by
  intro φ x y hxy
  have : y = x := Subtype.ext (by rw [hxy]; group)
  rw [this]
  rfl

theorem cSpecC_pow (N : Subgroup F) (hN : N.Normal) (d : F) (c : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N))
    (hc : CSpecC p N d c) (k : ℕ) : CSpecC p N (d ^ k) (c ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact cSpecC_one p N
  | succ k ih =>
    have e := conjPullback_mul_conjPullback p N hN (d ^ k) d (c ^ k) c (conjEndHoms p N hN (d * d ^ k)) ih hc
      (conjEndHoms_spec p N hN _)
    rw [pow_succ c, e, ← pow_succ' d]
    exact conjEndHoms_spec p N hN _

def zpowersQuotientPreimage (N : Subgroup F) [N.Normal] (e : F) : Subgroup F :=
  (Subgroup.zpowers (e : F ⧸ N)).comap (QuotientGroup.mk' N)

theorem le_zpowersQuotientPreimage (N : Subgroup F) [N.Normal] (e : F) : N ≤ zpowersQuotientPreimage N e := by
  intro x hx
  rw [zpowersQuotientPreimage, Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
  exact Subgroup.one_mem _

theorem out_mem_zpowersQuotientPreimage_iff (N : Subgroup F) [N.Normal] (e : F) (q : F ⧸ N) :
    Quotient.out q ∈ zpowersQuotientPreimage N e ↔ q ∈ Subgroup.zpowers (e : F ⧸ N) := by
  rw [zpowersQuotientPreimage, Subgroup.mem_comap, QuotientGroup.mk'_apply, QuotientGroup.out_eq']

theorem relIndex_eq_orderOf_quotient (N : Subgroup F) [N.Normal] (hNo : IsOpen (N : Set F)) (e : F) :
    N.relIndex (zpowersQuotientPreimage N e) = orderOf (e : F ⧸ N) := by
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have h1 := Subgroup.relIndex_mul_index (le_zpowersQuotientPreimage N e)
  have h2 : (zpowersQuotientPreimage N e).index = (Subgroup.zpowers (e : F ⧸ N)).index :=
    Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
  have h3 := Subgroup.index_mul_card (Subgroup.zpowers (e : F ⧸ N))
  rw [Nat.card_zpowers] at h3
  have h4 : N.index = Nat.card (F ⧸ N) := rfl
  have h5 : (Subgroup.zpowers (e : F ⧸ N)).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [h2, h4, ← h3, mul_comm (Subgroup.zpowers (e : F ⧸ N)).index] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h5) h1

theorem sum_trace_conj_pow_eq_orderOf_mul_finrank (N : Subgroup F) [hNn : N.Normal] (hNo : IsOpen (N : Set F))
    (e : F) (ce : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (hce : CSpecC p N e ce)
    [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p N)] [FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p (zpowersQuotientPreimage N e))] :
    ∑ k ∈ Finset.range (orderOf (e : F ⧸ N)), LinearMap.trace ℂ_[p] (ContinuousPadicComplexHoms p N) (ce ^ k) =
      (orderOf (e : F ⧸ N) : ℂ_[p]) * (Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p (zpowersQuotientPreimage N e)) : ℂ_[p]) := by
  classical
  have : Finite (F ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have hle := le_zpowersQuotientPreimage N e
  have hMo : IsOpen ((zpowersQuotientPreimage N e : Subgroup F) : Set F) := Subgroup.isOpen_mono hle hNo
  have hM := u1_sum p (zpowersQuotientPreimage N e) N hMo hNo hNn hle 1 (fun z hz => by simpa using hz) 1
    (cSpecC_one p _) (conjEndHoms p N hNn) (conjEndHoms_spec p N hNn) 1 1 (fun μ => rfl)
    (fun n => Commute.one_left _)
  simp only [inv_one, one_mul, LinearMap.trace_one] at hM
  rw [relIndex_eq_orderOf_quotient N hNo e] at hM
  rw [← hM]
  have hset : {q : F ⧸ N | Quotient.out q ∈ zpowersQuotientPreimage N e} =
      (fun k : ℕ => (e : F ⧸ N) ^ k) '' Set.Iio (orderOf (e : F ⧸ N)) := by
    ext q
    show Quotient.out q ∈ zpowersQuotientPreimage N e ↔ _
    rw [out_mem_zpowersQuotientPreimage_iff, (isOfFinOrder_of_finite (e : F ⧸ N)).mem_zpowers_iff_mem_range_orderOf,
      Finset.mem_image]
    simp only [Finset.mem_range, Set.mem_image, Set.mem_Iio]
  rw [hset, finsum_mem_image pow_injOn_Iio_orderOf, ← Finset.coe_range, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq : (Quotient.out ((e : F ⧸ N) ^ k))⁻¹ * e ^ k ∈ N := by
    apply QuotientGroup.eq.1
    rw [QuotientGroup.out_eq', QuotientGroup.mk_pow]
  rw [conjPullback_eq_of_inv_mul_mem p N hNn (conjEndHoms p N hNn) (conjEndHoms_spec p N hNn) _ _ hq,
    cSpecC_unique p N hNn (e ^ k) _ (ce ^ k) (conjEndHoms_spec p N hNn _) (cSpecC_pow p N hNn e ce hce k)]

end

theorem exists_surfSys_genus_add_index {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) :
    ∃ (h : ℕ) (a' b' : Fin h → V), SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g := by
  refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) F hP (fun V => ∃ (h : ℕ) (a' b' : Fin h → V),
    SurfSys p V h a' b' ∧ h + V.index = 1 + V.index * g) ⟨g, a, b, hS, by rw [Subgroup.index_top]; ring⟩
    ?_ V hV
  rintro U U' - ⟨h, a1, b1, hS1, he⟩ hI
  have hh := hS1.1
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  obtain ⟨a2, b2, hS2⟩ := exists_surfSys_of_index_p p U U' m a1 b1 hI hS1
  refine ⟨p * m + 1, a2, b2, hS2, ?_⟩
  rw [index_eq_mul_of_idxP p U U' hI]
  have e : m + U.index = U.index * g := by
    have he' := he
    generalize U.index * g = t at he' ⊢
    omega
  calc p * m + 1 + p * U.index = 1 + p * (m + U.index) := by ring
    _ = 1 + p * U.index * g := by rw [e]; ring

theorem finrank_hc_add_two_mul_index_and_pos {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) {g : ℕ}
    (a b : Fin g → (⊤ : Subgroup F)) (hS : SurfSys p ⊤ g a b) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) :
    Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) + 2 * V.index = 2 + V.index * (2 * g) ∧
      0 < Module.finrank ℂ_[p] (ContinuousPadicComplexHoms p V) := by
  obtain ⟨h, a', b', hS', he⟩ := exists_surfSys_genus_add_index p hP a b hS V hV
  rw [finrank_hc_eq_two_mul_genus p V hV a' b' hS']
  have h2 := hS'.1
  refine ⟨?_, by omega⟩
  have e2 : V.index * (2 * g) = 2 * (V.index * g) := by ring
  rw [e2]
  generalize V.index * g = t at he ⊢
  omega

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
