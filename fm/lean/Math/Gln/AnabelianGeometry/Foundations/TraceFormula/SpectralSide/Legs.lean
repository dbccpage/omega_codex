import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.SatakeAtPlace
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

def SignedLegs {α : Type} {s : ℕ} (up : Fin s → Bool) (V : Fin s → α) (e : Fin s → ℕ) : List (α × ℤ) := (List.finRange s).map fun i => (V i, (if up i then 1 else -1) * (e i : ℤ))

theorem trace_and_support_congr {X : Ce ka K} {Φ Ψ : ExtendedMatrixFamily X k → Om} (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (e : ∀ u, IsAdelicFamily u → Ψ u = Φ u) (N') :
    (∀ d, Tr X N' d Ψ = Tr X N' d Φ) ∧ (HasNoInvariantSubspace X Φ → HasNoInvariantSubspace X Ψ) ∧ (IsEllipticSupported X Φ → IsEllipticSupported X Ψ) :=
  have s : ∀ δ, Sup X Ψ δ → Sup X Φ δ := fun δ ⟨g, a, b⟩ => ⟨g, a, e _ (ad_inv_mul_cst_mul_tf h hX hk a δ) ▸ b⟩
  ⟨fun d => finsum_congr fun c => finsum_congr fun hc => by simp only [e _ (ad_inv_mul_cst_mul_tf h hX hk hc.1 _)], fun a δ b => a δ (s δ b), fun a δ b => a δ (s δ b)⟩

theorem signedLegs_one_perm_lgs {α : Type} {s : ℕ} (up : Fin s → Bool) (V : Fin s → α) :
    (SignedLegs up V 1).Perm (lgs (((List.finRange s).filter up).map V) (((List.finRange s).filter fun i => !up i).map V)) := by
  refine ((List.filter_append_perm up _).symm.map _).trans (.of_eq ?_)
  simp only [lgs, List.map_append, List.map_map]
  congr 1 <;> exact List.map_congr_left fun i hi => by simp at hi; simp [hi]

theorem lg_signedLegs {X : Ce ka K} {D : WeightData ka K Om k} {s : ℕ} {up : Fin s → Bool} {r : ℤ} (hr : (∑ i, if up i then 1 else -1) = D.b * r) {V : Fin s → P X.kb X.L} {e : Fin s → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (he : ∀ i, (V i).deg * e i = n) (hV : ∀ i, ∀ x ∈ D.T, ¬ liesOverPlace₄ X x (V i)) : IsLegListOffPlaces X D (n * r) (SignedLegs up V e) := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [mul_left_comm, ← hr, Finset.mul_sum, Fin.sum_univ_def]
    simp only [dl, SignedLegs, List.map_map, comp_def]
    congr 2; funext i; rw [← he i]; push_cast; ring
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    have : e i ≠ 0 := fun z => by have := he i; rw [z] at this; omega
    exact ⟨by cases up i <;> simpa, hV i⟩

theorem legs_perm {X : Ce ka K} {D : WeightData ka K Om k} {r l l'} (h : IsLegListOffPlaces X D r l) (p : l.Perm l') : IsLegListOffPlaces X D r l' :=
  ⟨(p.map _).sum_eq.symm.trans h.1, fun a ha => h.2 a (p.mem_iff.2 ha)⟩

theorem twisted_trace_eq_sum_period_rotation (hKt : BaseChangeHypotheses₂) (rt : BaseChangeSecondAuxiliaryStatement) {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) (av : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, th C 1 z ∈ RationalChartPoints C S n) (hk : 1 ≤ k)
    {D : WeightData ka K HR.Qb k} (hD : D.IsValidWeightData) (hT : ∀ x, x ∈ D.T ↔ x.1 ∈ S) {s : ℕ} {up : Fin s → Bool} {r : ℤ} (hr : (∑ i, if up i then 1 else -1) = D.b * r)
    (ir : ∀ (X : Ce ka K) V Φ, X.IsValidConstantExtension → IsLegListOffPlaces X D r (SignedLegs up V 1) → IsShiftedBaseKernel X D r Φ → HasNoInvariantSubspace X (kr (SignedLegs up V 1) Φ) ∧ IsEllipticSupported X (kr (SignedLegs up V 1) Φ)) :
    ∃ h : ℤ → ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb, (∀ d, IsFiniteSumOfTermsOnPoints C S 1 s (h d)) ∧ ∀ n, 1 ≤ n → ∀ z : Fin s → ClosureCoordinateTuple C, (∀ i, z i ∈ RationalChartPoints C S n) →
      (∀ d, h (d + D.b) n z = h d n z ∧ ∀ i, h (d + if up i then 1 else -1) n (update z i (th C 1 (z i))) = h d n z) ∧
      ∃ (x : Fin s → P ka K) (e : Fin s → ℕ), (∀ i, x i ∉ D.T ∧ (x i).deg * e i = n ∧ (Prim C n (z i) → e i = 1) ∧ (∀ A : Sat ka K Om, A.av C n (z i) = psm (A (x i)) (e i)) ∧
        ∀ i', Apart C (z i) (z i') → x i ≠ x i') ∧ (Injective x → ∀ Φ, IsShiftedBaseKernel (one ka K) D (n * r) Φ → IsEllipticSupported (one ka K) (kr (SignedLegs up x e) Φ) →
          ∑ d ∈ Finset.range D.b, h d n z = ∑ d ∈ Finset.range D.b, Tr (one ka K) D.N d (kr (SignedLegs up x e) Φ)) := by
  obtain ⟨-, h0, h1, -, pt, -, wl, -, cnt, ro, -⟩ := hKt
  have hl : ((((List.finRange s).filter up).length : ℤ)) - ((List.finRange s).filter fun i => !up i).length = D.b * r := by
    have := ((signedLegs_one_perm_lgs up id).map (·.2)).sum_eq
    rw [← hr, Fin.sum_univ_def]
    simpa [SignedLegs, lgs, comp_def, sub_eq_add_neg] using this.symm
  choose h rp H using fun d => rt ka K C S D.T ok hT k D r d s _ _ hk hD rfl hl
  refine ⟨h, rp, fun n hn => ?_⟩
  obtain ⟨-, p1, p2⟩ := pt ka K C S D.T ok hT
  obtain ⟨X, hX, rfl, ⟨ι⟩⟩ := p1 n hn
  replace p2 := (p2 X ι hX).2
  obtain ⟨N', hP, -⟩ := (h1 ka K X ℚ 1 hX le_rfl).1 D.N
  obtain ⟨Φ', hΦ'⟩ := (wl ka K X _ k hX hk inferInstance D N' hD hP).2 r
  have u := fun V => ((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 V).1
  choose bl hb hu using u
  replace ro := fun l a => ro ka K X _ k hX hk inferInstance D N' hD hP r l Φ' a hΦ'
  have cg := fun l a l' p => trace_and_support_congr h0 hX hk (fun u => (ro l a).2.1 l' u p) N'
  have key : ∀ (z : Fin s → ClosureCoordinateTuple C) (V : Fin s → P X.kb X.L), (∀ i, z i ∈ RationalChartPoints C S X.n ∧ IsPlaceOfPoint C X ι (V i) (z i)) →
      IsLegListOffPlaces X D r (SignedLegs up V 1) ∧ ∀ d, h d X.n z = Tr X N' d (kr (SignedLegs up V 1) Φ') := fun z V hz => by
    have lg : IsLegListOffPlaces X D r (SignedLegs up V 1) := by
      simpa using lg_signedLegs (e := 1) hr le_rfl (fun i => by simpa using ((p2 _ (hz i).1).2 _ _ (hz i).2 (hb _)).1) fun i x hx e => ((p2 _ (hz i).1).2 _ _ (hz i).2 e).2.1 hx
    have c := cg _ lg _ (signedLegs_one_perm_lgs up V)
    exact ⟨lg, fun d => (H d X ι N' Φ' z V hX hP hz hΦ' (c.2.1 (ir X V Φ' hX lg hΦ').1)).trans (c.1 d)⟩
  intro z hz
  choose V hV using fun i => (p2 _ (hz i)).1.exists
  obtain ⟨lg, e⟩ := key z V fun i => ⟨hz i, hV i⟩
  have p := fun i => (p2 _ (hz i)).2 _ _ (hV i) (hb _)
  have el := (ir X V Φ' hX lg hΦ').2
  refine ⟨fun d => ⟨by rw [e, e, ((ro _ lg).2.2 d).1], fun i => ?_⟩, bl ∘ V, fun i => X.n / (bl (V i)).deg, fun i => ⟨(p i).2.1, Nat.mul_div_cancel' (p i).2.2.1,
    fun a => by simp only [(p i).2.2.2.2.1.1 a]; exact Nat.div_self hn, (p i).2.2.2.2.2.1 Om, fun i' a b => ((p i).2.2.2.2.2.2.1 _ (hz i') _ (hV i')).1 a (by rw [show bl (V i) = bl (V i') from b]; exact hb _)⟩,
    fun inj Φ hΦ el' => ?_⟩
  · have tz := av _ hn _ (hz i)
    obtain ⟨W, hW⟩ := (p2 _ tz).1.exists
    obtain ⟨lg', e'⟩ := key (update z i (th C 1 (z i))) (update V i W) fun j => by
      by_cases q : j = i
      · subst q; simpa using ⟨tz, hW⟩
      · simpa [q] using ⟨hz j, hV j⟩
    have pm := fun U : Fin s → P X.kb X.L => (List.perm_cons_erase (List.mem_finRange i)).map fun j => (U j, (if up j then 1 else -1) * (((1 : Fin s → ℕ) j : ℕ) : ℤ))
    have l2 := legs_perm lg (pm V)
    have c := cg _ lg _ (pm V)
    rw [e, e', ← (cg _ lg' _ (pm _)).1, ← c.1, ((ro _ l2).2.2 d).2 W _ _ (by rw [(p i).2.2.2.1 W hW, List.map_cons]) ((ro _ l2).1 (c.2.2 el)), ((p2 _ tz).2 _ _ hW (hb _)).1]
    simp only [List.map_cons, update_self, Pi.one_apply, Nat.cast_one, mul_one, one_mul]
    congr 3
    exact List.map_congr_left fun j hj => by rw [update_of_ne ((List.nodup_finRange s).mem_erase_iff.1 hj).1]
  · have c := cnt ka K X _ k hX hk inferInstance D N' hD hP r ((List.finRange s).map fun i => ((V i, (if up i then 1 else -1) * ((1 : ℕ) : ℤ)),
      (bl (V i), (if up i then 1 else -1) * ((X.n / (bl (V i)).deg : ℕ) : ℤ)))) Φ' Φ
    simp only [List.map_map, comp_def] at c
    simp only [e]
    refine c lg ((List.nodup_finRange s).map inj) (fun a ha => ?_) hΦ' hΦ el el'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    refine ⟨hb _, ?_⟩
    simp only [(p i).1]
    rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel (p i).2.2.1]; simp

theorem sum_range_shift_of_periodic₂ {M : Type} [AddCommGroup M] {f : ℤ → M} {b : ℕ} (h : ∀ d, f (d + b) = f d) (c : ℤ) : ∑ d ∈ Finset.range b, f (d + c) = ∑ d ∈ Finset.range b, f d := by
  have st : ∀ c : ℤ, ∑ d ∈ Finset.range b, f (d + (c + 1)) = ∑ d ∈ Finset.range b, f (d + c) := fun c => by
    have := (Finset.sum_range_succ' (fun d => f (d + c)) b).symm.trans (Finset.sum_range_succ _ b)
    simp only [Nat.cast_zero, zero_add, add_comm (b : ℤ), h, add_left_inj] at this
    rw [← this]; exact Finset.sum_congr rfl fun d _ => by congr 1; push_cast; ring
  induction c using Int.induction_on with
  | zero => simp
  | succ c ih => rw [st, ih]
  | pred c ih => rw [← st, sub_add_cancel, ih]

open _root_.PadicSections.G.HE AutomorphismDegreeMod DegreeCharacterDensity in
theorem frobenius_mem_rationalChartPoints {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) {n z} (hz : z ∈ RationalChartPoints C S n) : th C 1 z ∈ RationalChartPoints C S n := by
  obtain ⟨σ, hσ⟩ : ∃ g : GK K, ∀ x ∈ kSet (K := K) C.p, g x = x ^ C.p ^ (C.f * 1) := by
    obtain ⟨i1, i2, hf⟩ := chr h
    have := h.2.2.1
    obtain ⟨g, hg⟩ := FunctionFieldLFunctionRoots.exists_galois_frobenius_on_constSet C.p h.1 ka K h.2.2.2.1
    refine ⟨g, fun x ⟨M, hM, hx⟩ => ?_⟩
    rw [hg x ⟨M, hM, by rw [h.2.1, ← pow_mul, mul_comm]; simpa using pow_iter C.p hx C.f 0⟩, h.2.1, mul_one]
  obtain ⟨⟨s, hs, b'⟩, c⟩ := hz
  refine ⟨⟨act σ s, ⟨FrobeniusConjugation₂.act_ne_top σ s hs.1, fun i => ?_⟩, by rwa [FrobeniusConjugation₂.below_act]⟩, fun i => by rw [Fx, th, pow_right_comm, c i]⟩
  obtain ⟨⟨n, a, b'⟩, h2⟩ := hs.2 i
  refine ⟨⟨n, a, by rw [th, pow_right_comm, b']⟩, ?_⟩
  rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂, th, ← hσ _ ⟨n, a, b'⟩, map_sub, AlgEquiv.commutes]
  simpa [AlgEquiv.aut_inv] using h2
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
