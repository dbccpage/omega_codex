import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
namespace ArtinSoluble.L.Rep.Minors
variable {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι]

def Deep (q : Ideal R) : Prop := ∃ a ∈ q, ∃ b ∈ q, ∃ c ∉ q, ∀ y, (a * y = 0 → c * y = 0) ∧ (a ∣ b * y → a ∣ c * y)

def Serre (c : R) : Prop := ∀ q : Ideal R, q.IsPrime → c ∉ q → ¬ q.height ≤ 1 → Deep q

structure Frames (f : R →+* S) (c : S) (e : ι → S) : Prop where
  indep : ∀ r : ι → R, ∑ i, e i * f (r i) = 0 → ∀ i, r i = 0
  span : ∀ y, ∃ r : ι → R, c * y = ∑ i, e i * f (r i)

theorem Serre.of_normal [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] : Serre (1 : R) := by
  intro q hq h1 h
  obtain ⟨a, ha, a0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := q) (by rintro rfl; simp at h)
  obtain ⟨b, hb, k⟩ := Set.not_subset.1 fun k : (q : Set R) ⊆ ⋃ P ∈ associatedPrimes R (R ⧸ Ideal.span {a}), P => by
    obtain ⟨P, hP, le⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite R _) ⊥ ⊥ fun _ h _ _ => h.1).1 k
    exact h ((Ideal.height_mono le).trans (CA.height_of_isAssociatedPrime a0 hP).le)
  rw [biUnion_associatedPrimes_eq_zero_divisors] at k
  refine ⟨a, ha, b, hb, 1, h1, fun y => ⟨by simp [a0], ?_⟩⟩
  simp only [one_mul, ← Ideal.Quotient.eq_zero_iff_dvd]
  exact fun e => by_contra fun n => k ⟨_, n, e⟩

theorem Serre.ascend {c₀ : R} (h : Serre c₀) {f : R →+* S} (hf : f.IsIntegral) {c} {e : ι → S} (F : Frames f c e) :
    Serre (f c₀ * c) := by
  intro q hq hc hh
  rw [hq.mul_mem_iff_mem_or_mem, not_or] at hc
  obtain ⟨a, ha, b, hb, s, hs, H⟩ := h (q.comap f) inferInstance hc.1 fun k => hh <| le_trans (by
    have := Order.height_le_height_apply_of_strictMono _ (CA.strictMono_comap f hf) ⟨q, hq⟩
    rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this) k
  have mul (a : R) (r : ι → R) : ∑ i, e i * f (a * r i) = f a * ∑ i, e i * f (r i) := by
    simp [Finset.mul_sum, mul_left_comm]
  refine ⟨f a, ha, f b, hb, f s * c, hq.mul_notMem hs hc.2, fun y => ?_⟩
  obtain ⟨r, hr⟩ := F.span y
  rw [mul_assoc, hr, ← mul]
  refine ⟨fun k => Finset.sum_eq_zero fun i _ => ?_, fun ⟨z, k⟩ => Finset.dvd_sum fun i _ => ?_⟩
  · rw [(H _).1 (F.indep (a * r ·) (by rw [mul, ← hr]; linear_combination c * k) i), map_zero, mul_zero]
  · obtain ⟨t, ht⟩ := F.span z
    refine (map_dvd f ((H _).2 ⟨t i, sub_eq_zero.1 (F.indep (fun i => b * r i - a * t i) ?_ i)⟩)).mul_left _
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, mul, ← hr, ← ht]
    linear_combination c * k

theorem Serre.free {c : R} (h : Serre c) [Algebra R S] [Module.Finite R S] [Module.Free R S] : Serre (algebraMap R S c) := by
  let e := Module.Free.chooseBasis R S
  have k (r : _ → R) : ∑ i, e i * algebraMap R S (r i) = ∑ i, r i • e i := by simp [Algebra.smul_def, mul_comm]
  simpa using h.ascend (f := algebraMap R S) Algebra.IsIntegral.isIntegral (c := 1) (e := e)
    ⟨fun r h => Fintype.linearIndependent_iff.1 e.linearIndependent r (k r ▸ h), fun y => ⟨e.repr y, by simp [k]⟩⟩

theorem Serre.equiv {c : R} (h : Serre c) (e : R ≃+* S) : Serre (e c) := by
  simpa using h.ascend (f := e.toRingHom) (RingHom.isIntegral_of_surjective _ e.surjective) (c := 1) (e := fun _ : Unit => 1)
    ⟨fun r h _ => by simpa using h, fun y => ⟨fun _ => e.symm y, by simp⟩⟩

theorem exists_frames [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Module.Finite R S] (P : Ideal R) [hP : P.IsPrime] (h : P.height ≤ 1) :
    ∃ c ∉ P, ∃ (ι : Type) (_ : Fintype ι) (e : ι → S), Frames (algebraMap R S) (algebraMap R S c) e := by
  have : IsPrincipalIdealRing (Localization.AtPrime P) := by
    rcases h.eq_or_lt with h | h
    · have := CA.isDiscreteValuationRing_of_height_one P h
      infer_instance
    · have : P = ⊥ := by simpa [Ideal.height_eq_zero_iff_eq_bot] using h
      refine (IsLocalRing.isField_iff_maximalIdeal_eq.2 ?_).isPrincipalIdealRing
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact (congrArg _ this).trans Ideal.map_bot
  let f := LocalizedModule.mkLinearMap P.primeCompl S
  have := Module.finitePresentation_of_finite (Localization.AtPrime P) (LocalizedModule P.primeCompl S)
  obtain ⟨ι, e, B, hB⟩ := Module.exists_basis_of_span_of_flat (R := Localization.AtPrime P) f (by
    simpa only [Set.image_univ] using span_eq_top_of_isLocalizedModule (Localization.AtPrime P) P.primeCompl f Submodule.span_univ)
  have := Module.Finite.finite_basis B
  have := Fintype.ofFinite ι
  have li : LinearIndependent R e := .of_comp f (by
    rw [show f ∘ e = B from (funext hB).symm]; exact B.linearIndependent.restrict_scalars' R)
  have : ⟨P, hP⟩ ∉ Module.support R (S ⧸ Submodule.span R (Set.range e)) := by
    rw [Module.notMem_support_iff']
    rintro ⟨y⟩
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span P.primeCompl _ _ _ (B.mem_span (f y))
    rw [show B = f ∘ e from funext hB, Set.range_comp, ← Submodule.map_span] at ht
    obtain ⟨z, hz, k⟩ := ht
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := P.primeCompl) (k.trans (f.map_smul t.1 y).symm)
    refine ⟨s * t, (s * t).2, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
    exact Set.mem_of_eq_of_mem ((mul_smul s.1 t.1 y).trans hs.symm) (Submodule.smul_mem _ s.1 hz)
  obtain ⟨c, hc, n⟩ := SetLike.not_le_iff_exists.1 (mt Module.mem_support_iff_of_finite.2 this)
  have k (r : _ → R) : ∑ i, e i * algebraMap R S (r i) = ∑ i, r i • e i := by simp [Algebra.smul_def, mul_comm]
  refine ⟨c, n, ι, ‹_›, e, fun r h => Fintype.linearIndependent_iff.1 li r (k r ▸ h), fun y => ?_⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1
    ((Submodule.Quotient.mk_eq_zero _ (x := c • y)).1 (Module.mem_annihilator.1 hc (Submodule.Quotient.mk y)))
  exact ⟨r, by rw [k, hr, Algebra.smul_def]⟩

variable [IsNoetherianRing R] {P : Ideal R} [hP : P.IsPrime]

theorem exists_colon {J : Ideal R} (h : J ≤ P) : ∃ (q : Ideal R) (r : R), q.IsPrime ∧ q ≤ P ∧ ∀ a, a ∈ q ↔ a * r ∈ J := by
  obtain ⟨q, ⟨le, r, hr⟩, max⟩ := set_has_maximal_iff_noetherian.2 ‹IsNoetherianRing R›
    {q : Ideal R | q ≤ P ∧ ∃ r, ∀ a, a ∈ q ↔ a * r ∈ J} ⟨J, h, 1, by simp⟩
  have key (b) (hb : ∀ a, a * b ∈ q → a ∈ P) (a) (ha : a * b ∈ q) : a ∈ q := by_contra fun n =>
    max (Submodule.comap (LinearMap.mulRight R b) q) ⟨hb, b * r, by simp [hr, mul_assoc]⟩
      (SetLike.lt_iff_le_and_exists.2 ⟨fun _ => Ideal.mul_mem_right b q, a, ha, n⟩)
  exact ⟨q, r, ⟨ne_top_of_le_ne_top hP.ne_top le, fun {a b} h => or_iff_not_imp_right.2 fun n => key b (fun s hs => by_contra fun k =>
    n (key s (fun _ h => (hP.mem_or_mem (le h)).resolve_right k) b (mul_comm s b ▸ hs))) a h⟩, le, hr⟩

def Grade (P : Ideal R) (d : ι → R) : Prop := ∀ q : Ideal R, q.IsPrime → q ≤ P → (∀ i, d i ∈ q) → Deep q

section
omit [Fintype ι]
theorem Grade.faithful {d : ι → R} (H : Grade P d) {y} (h : ∀ i, d i * y = 0) : ∃ s, s * y = 0 ∧ s ∉ P := by
  by_contra! k
  obtain ⟨q, r, hq, le, hr⟩ := exists_colon (J := LinearMap.ker (LinearMap.mulRight R y)) k
  simp only [LinearMap.mem_ker, LinearMap.mulRight_apply, mul_assoc] at hr
  obtain ⟨a, ha, _, -, c, hc, K⟩ := H q hq le fun i => (hr _).2 (by linear_combination r * h i)
  exact hc ((hr _).2 ((K _).1 ((hr _).1 ha)))

theorem Grade.exact {d v : ι → R} (H : Grade P d) (h : ∀ i j, d i * v j = d j * v i) :
    ∃ s, (∃ c, ∀ i, c * d i = s * v i) ∧ s ∉ P := by
  obtain ⟨J, hJ⟩ : ∃ J : Ideal R, ∀ s, s ∈ J ↔ ∃ c, ∀ i, c * d i = s * v i :=
    ⟨(R ∙ d).comap (.toSpanSingleton R _ v), by simp [Submodule.mem_span_singleton, funext_iff]⟩
  by_contra! k
  obtain ⟨q, r, hq, le, hr⟩ := exists_colon (J := J) fun s h => k s ((hJ s).1 h)
  simp only [hJ] at hr
  obtain ⟨a, ha, b, hb, c, hc, K⟩ := H q hq le fun i => (hr _).2 ⟨r * v i, fun j => by linear_combination r * h j i⟩
  obtain ⟨α, hα⟩ := (hr _).1 ha
  obtain ⟨β, hβ⟩ := (hr _).1 hb
  obtain ⟨s, e, hs⟩ := Grade.faithful (P := q) (fun q' h l => H q' h (l.trans le)) (y := b * α - a * β) fun i => by
    linear_combination b * hα i - a * hβ i
  obtain ⟨γ, hγ⟩ := (K (s * α)).2 ⟨s * β, by linear_combination e⟩
  refine hq.mul_notMem hc (hq.mul_notMem hc hs) ((hr _).2 ⟨c * γ, fun i => ?_⟩)
  linear_combination (K (γ * d i - c * s * r * v i)).1 (by linear_combination c * s * hα i - d i * hγ)

theorem Grade.lift (r : Reduction S R) {d v : ι → S} (H : Grade P fun i => r.π (d i)) (h : ∀ i j, d i * v j = d j * v i) (m : ℕ) :
    ∃ s c, r.π s ∉ P ∧ ∀ i, r.u ^ m ∣ s * v i - c * d i := by
  induction m generalizing v with
  | zero => exact ⟨1, 0, by simp [P.one_notMem]⟩
  | succ m ih =>
    obtain ⟨s, ⟨c, e⟩, hs⟩ := H.exact (v := fun i => r.π (v i)) fun i j => by simp only [← map_mul, h i j]
    obtain ⟨s, rfl⟩ := r.surj s
    obtain ⟨c, rfl⟩ := r.surj c
    choose w hw using fun i => (r.ker (s * v i - c * d i)).1 (by simp [e])
    obtain ⟨t, a, ht, k⟩ := ih (v := w) fun i j => sub_eq_zero.1 (r.reg _ (by
      linear_combination s * h i j - d i * hw j + d j * hw i))
    exact ⟨t * s, t * c + r.u * a, map_mul r.π .. ▸ hP.mul_notMem ht hs, fun i =>
      (k i).imp fun z e => by linear_combination t * hw i + r.u * e⟩
end

theorem Grade.near [IsNoetherianRing S] (r : Reduction S R) {d : ι → S} (H : Grade P fun i => r.π (d i)) {I : Ideal S}
    (hI : r.u ∈ I.radical) : ∃ k, ∀ v : ι → S, (∀ i j, d i * v j - d j * v i ∈ I ^ k) →
    ∃ s c, r.π s ∉ P ∧ ∀ i, s * v i - c * d i ∈ I := by
  classical
  obtain ⟨m, hm⟩ := hI
  let φ : (ι → S) →ₗ[S] ι × ι → S := .pi fun z => d z.1 • .proj z.2 - d z.2 • .proj z.1
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (Submodule.map φ ⊤)
  refine ⟨k + 1, fun v h => ?_⟩
  have := Submodule.smul_mono le_rfl inf_le_right ((hk (k + 1) k.le_succ).le (x := φ v) ⟨by
    rw [pi_eq_sum_univ (φ v)]; exact sum_mem fun z _ => Submodule.smul_mem_smul (h z.1 z.2) trivial, v, trivial, rfl⟩)
  rw [Nat.add_sub_cancel_left, pow_one, ← Submodule.map_smul''] at this
  obtain ⟨w, hw, e⟩ := this
  obtain ⟨s, c, hs, K⟩ := H.lift r (v := fun i => v i - w i) (fun i j => by
    have : d i * w j - d j * w i = d i * v j - d j * v i := congrFun e (i, j)
    linear_combination -this) m
  refine ⟨s, c, hs, fun i => ?_⟩
  have : w i ∈ I := by simpa using Submodule.smul_top_le_comap_smul_top I (LinearMap.proj i) hw
  convert I.add_mem (I.mem_of_dvd (K i) hm) (I.mul_mem_left s this) using 1
  ring

end ArtinSoluble.L.Rep.Minors
