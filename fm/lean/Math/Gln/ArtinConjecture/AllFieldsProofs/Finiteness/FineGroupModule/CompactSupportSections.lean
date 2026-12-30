import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.ClosureTorsionFree
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.FundamentalDomain
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Cx.Bd Topology
open scoped Pointwise

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R F : Type} [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup F] [Module R F]

omit [Fact p.Prime] in
theorem part_mem_fineSub (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (fin : B.V.Finite) {b : GA K n}
    (h : b ∈ 𝔫.fine X S) : part S b ∈ fineSub X 𝔫 S fin := by
  refine ⟨?_, by rw [part_part, Set.compl_inter_self, part_empty]; exact one_mem _⟩
  obtain ⟨x, hx, ht⟩ := h
  exact ⟨x, hx, by rwa [part_part, Set.inter_self]⟩

omit [Fact p.Prime] in
theorem compl_mem_fineSub (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (fin : B.V.Finite) {u : GA K n}
    (h : u ∈ cong p K n) : part Sᶜ u ∈ fineSub X 𝔫 S fin :=
  ⟨mem_fine X 𝔫 (by rw [part_part, Set.inter_compl_self, part_empty]), by rw [part_part, Set.inter_self]; exact part_mem_cong _ h⟩

theorem cpt (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (fin : B.V.Finite) {w : GA K n → Rˣ} {f : GA K n → F}
    (hf : f ∈ coef S (cong p K n) (piZero X 𝔫 S R F w)) :
    ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ b ∈ fineSub X 𝔫 S fin, a * b ∈ C := by
  obtain ⟨h1, h2, h3, C₁, hC₁, h4⟩ := hf
  choose D hD h5 using fun x => (h1 x).2.2
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, ht⟩ := hC₁.elim_finite_subcover (fun c : C₁ => (c : GA K n) • (cong p K n : Set (GA K n)))
    (fun c => isOpen_cong.smul _) fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_smul_set.2 ⟨1, one_mem _, mul_one c⟩⟩
  refine ⟨⋃ i ∈ t, (part S '' D (part Sᶜ (i : GA K n))) * {part Sᶜ (i : GA K n)},
    t.isCompact_biUnion fun i _ => ((hD _).image (continuous_part S)).mul isCompact_singleton, fun a ha => ?_⟩
  have hSa : part Sᶜ a ∈ C₁ := by_contra fun hm => ha (h4 a hm)
  obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.1 (ht hSa)
  obtain ⟨u, hu, hiu⟩ := Set.mem_smul_set.1 hm
  set y := part Sᶜ (i : GA K n)
  have ey : part Sᶜ a = y * part Sᶜ u := by
    rw [← map_mul, ← smul_eq_mul, hiu, part_part, Set.inter_self]
  have fa : f a = f (y * part S a) :=
    calc f a = f (part S a * part Sᶜ a) := by rw [part_mul_compl]
      _ = f (part S a * y * part Sᶜ u) := by rw [ey, mul_assoc]
      _ = f (part S a * y) := h2 u hu _
      _ = f (y * part S a) := by rw [(part_commute S Sᶜ disjoint_compl_right a (i : GA K n)).eq]
  have hne : (fun g => f (y * part S g)) a ≠ 0 := by show f (y * part S a) ≠ 0; rwa [← fa]
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ {b : GA K n × Unit × R | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = w b.1}, a * b.1 ∈ D y := by
    by_contra hn
    push Not at hn
    exact hne (h5 y a hn)
  refine ⟨part S b.1 * (part Sᶜ u)⁻¹, mul_mem (part_mem_fineSub X 𝔫 fin hb.1) (inv_mem (compl_mem_fineSub X 𝔫 fin hu)),
    Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_mul.2 ⟨part S (a * b.1), ⟨_, hab, rfl⟩, y, rfl, ?_⟩⟩⟩
  have c1 : Commute (part Sᶜ u) (part S b.1) := (part_commute Sᶜ S disjoint_compl_left u b.1)
  have c2 : Commute y (part S b.1) := (part_commute Sᶜ S disjoint_compl_left (i : GA K n) b.1)
  have k : y * part Sᶜ u * part S b.1 * (part Sᶜ u)⁻¹ = part S b.1 * y := by
    rw [mul_assoc y, c1.eq, ← mul_assoc, mul_inv_cancel_right, c2.eq]
  calc part S (a * b.1) * y = part S a * (part S b.1 * y) := by rw [map_mul, mul_assoc]
    _ = part S a * (y * part Sᶜ u * part S b.1 * (part Sᶜ u)⁻¹) := by rw [k]
    _ = part S a * part Sᶜ a * (part S b.1 * (part Sᶜ u)⁻¹) := by rw [ey]; group
    _ = a * (part S b.1 * (part Sᶜ u)⁻¹) := by rw [part_mul_compl]


theorem cut (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (fin : B.V.Finite) {w : GA K n → Rˣ} {D : Set (GA K n)}
    (cD : IsClopen D) (sD : Sat (fineSub X 𝔫 S fin) D) {f : GA K n → F} (hf : f ∈ coef S (cong p K n) (piZero X 𝔫 S R F w)) :
    D.indicator f ∈ coef S (cong p K n) (piZero X 𝔫 S R F w) := by
  classical
  obtain ⟨C, hC, hCf⟩ := cpt X 𝔫 fin hf
  obtain ⟨h1, h2, h3, C₁, hC₁, h4⟩ := hf
  have tube : ∀ᶠ z in 𝓝 (1 : GA K n), ∀ c ∈ C, (z * c ∈ D ↔ c ∈ D) := hC.eventually_forall_of_forall_eventually fun c _ => by
    have tm : Filter.Tendsto (fun q : GA K n × GA K n => q.1 * q.2) (𝓝 (1, c)) (𝓝 c) := by
      simpa using (continuous_mul.tendsto ((1 : GA K n), c))
    have ts : Filter.Tendsto (fun q : GA K n × GA K n => q.2) (𝓝 (1, c)) (𝓝 c) := continuous_snd.tendsto _
    by_cases hc : c ∈ D
    · exact ((tm.eventually (cD.isOpen.mem_nhds hc)).and (ts.eventually (cD.isOpen.mem_nhds hc))).mono fun q h => iff_of_true h.1 h.2
    · exact ((tm.eventually (cD.isClosed.isOpen_compl.mem_nhds hc)).and (ts.eventually (cD.isClosed.isOpen_compl.mem_nhds hc))).mono
        fun q h => iff_of_false h.1 h.2
  have usm : ∀ᶠ z in 𝓝 (1 : GA K n), ∀ a, D.indicator f (z * a) = D.indicator f a := (tube.and h3).mono fun z ⟨ht, hs⟩ a => by
    by_cases ha : f a = 0
    · simp [Set.indicator_apply, hs a, ha]
    · obtain ⟨b, hb, hab⟩ := hCf a ha
      have : z * a ∈ D ↔ a ∈ D := by rw [← sD (z * a) b hb, ← sD a b hb, mul_assoc]; exact ht _ hab
      simp only [Set.indicator_apply, this, hs a]
  refine ⟨fun x => ?_, fun u hu a => ?_, usm, C₁, hC₁, fun a ha => by simp [h4 a ha]⟩
  · obtain ⟨i1, i2, C', hC', i3⟩ := h1 x
    refine ⟨fun b hb g0 => ?_, ?_, C', hC', fun g0 hg0 => ?_⟩
    · have key : x * part S (g0 * b.1) ∈ D ↔ x * part S g0 ∈ D := by
        rw [map_mul, ← mul_assoc]; exact sD _ _ (part_mem_fineSub X 𝔫 fin hb.1)
      have := i1 b hb g0
      by_cases hD : x * part S g0 ∈ D
      · simp only [Set.indicator_apply, key, hD, if_true]
        exact this
      · have key' : x * part S (g0 * b.1) ∉ D := fun h => hD (key.1 h)
        simp only [Set.indicator_apply, if_neg key', if_neg hD, map_zero, smul_zero]
    · have t : Filter.Tendsto (fun z : GA K n => x * part S z * x⁻¹) (𝓝 1) (𝓝 1) :=
        Continuous.tendsto' ((continuous_const.mul (continuous_part S)).mul continuous_const) _ _ (by show x * part S 1 * x⁻¹ = 1; rw [map_one, mul_one, mul_inv_cancel])
      refine (t.eventually usm).mono fun z hz g0 => ?_
      show D.indicator f (x * part S (z * g0)) = D.indicator f (x * part S g0)
      have e : x * part S z * x⁻¹ * (x * part S g0) = x * part S (z * g0) := by rw [map_mul]; group
      rw [← e]; exact hz _
    · have := i3 g0 hg0
      simp only at this
      simp [Set.indicator_apply, this]
  · simp only [Set.indicator_apply, sD a _ (compl_mem_fineSub X 𝔫 fin hu), h2 u hu a]

end ArtinAllFieldsProofs.FineGroupModule
