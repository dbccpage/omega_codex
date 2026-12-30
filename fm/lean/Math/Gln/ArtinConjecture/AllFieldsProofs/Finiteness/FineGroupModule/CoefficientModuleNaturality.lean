import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModule
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ Topology
open scoped Pointwise

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]

omit [Fact p.Prime] in
theorem mem_pi {S T : Set (Pl K)} {π₀ : Submodule R (GA K n → F)} {f : GA K n → F} :
    f ∈ pi p S T π₀ ↔ ∃ g ∈ coef S (cong p K n) π₀, ∀ a, g (part T a) = f a := by
  simp only [pi, Submodule.mem_map, funext_iff, LinearMap.funLeft_apply]

theorem coef_left {S : Set (Pl K)} {U : Subgroup (GA K n)} {π : Submodule R (GA K n → F)} {f : GA K n → F}
    (h : f ∈ coef S U π) (x : GA K n) : (fun a => f (x * a)) ∈ coef S U π := by
  obtain ⟨h1, h2, h3, C, hC, h4⟩ := h
  have t : Filter.Tendsto (fun z => x * z * x⁻¹) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨fun y => by simpa only [mul_assoc] using h1 (x * y), fun u hu a => by simpa only [mul_assoc] using h2 u hu (x * a),
    (t.eventually h3).mono fun z hz a => by simpa [mul_assoc] using hz (x * a), (fun c => (part Sᶜ x)⁻¹ * c) '' C,
    hC.image (continuous_const_mul _), fun a ha => h4 _ fun hm => ha ⟨_, hm, by simp [map_mul]⟩⟩

theorem coef_pi {S T : Set (Pl K)} (le : S ⊆ T) (π₀ : Submodule R (GA K n → F)) :
    coef T (cong p K n) (pi p S T π₀) = coef S (cong p K n) π₀ := by
  have cS : Tᶜ ⊆ Sᶜ := Set.compl_subset_compl.2 le
  ext f
  constructor
  · rintro ⟨h1, h2, h3, C, hC, h4⟩
    choose g hg e using fun x => mem_pi.1 (h1 x)
    choose D hD h5 using fun x => (hg x).2.2.2
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => (c : GA K n) • (cong p K n : Set (GA K n)))
      (fun c => isOpen_cong.smul _) fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_smul_set.2 ⟨1, one_mem _, mul_one c⟩⟩
    refine ⟨fun x => ?_, fun u hu a => ?_, h3, ⋃ i ∈ t, D (part Tᶜ (i : GA K n)) * C,
      t.isCompact_biUnion fun i _ => (hD _).mul hC, fun a ha => ?_⟩
    · convert (hg x).1 1 using 1
      funext a
      have := e x (part S a)
      rw [part_part, Set.inter_eq_right.2 le] at this
      rw [one_mul, this]
    · have k := (part_mul_compl T (part Sᶜ u)).symm
      rw [part_part Tᶜ Sᶜ, Set.inter_eq_left.2 cS] at k
      rw [k, ← mul_assoc, h2 u hu, ← e a (part Sᶜ u)]
      have := (hg a).2.1 (part T u) (part_mem_cong _ hu) 1
      rw [one_mul, part_part] at this
      rw [part_part, Set.inter_comm T Sᶜ, this, ← map_one (part T), e a 1, map_one, mul_one]
    · by_contra hne
      have hTa : part Tᶜ a ∈ C := by_contra fun hm => hne (h4 a hm)
      obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.1 (ht hTa)
      obtain ⟨u, hu, hiu⟩ := Set.mem_smul_set.1 hm
      have y : part Tᶜ a = part Tᶜ (i : GA K n) * part Tᶜ u := by
        rw [← map_mul, ← smul_eq_mul, hiu, part_part, Set.inter_self]
      have fa : f a = g (part Tᶜ (i : GA K n)) (part T a) :=
        calc f a = f (part T a * part Tᶜ a) := by rw [part_mul_compl]
        _ = f (part T a * part Tᶜ (i : GA K n) * part Tᶜ u) := by rw [y, mul_assoc]
        _ = f (part T a * part Tᶜ (i : GA K n)) := h2 u hu _
        _ = f (part Tᶜ (i : GA K n) * part T a) := by rw [(part_commute T Tᶜ disjoint_compl_right a (i : GA K n)).eq]
        _ = g (part Tᶜ (i : GA K n)) (part T a) := (e _ _).symm
      have hS : part Sᶜ (part T a) ∈ D (part Tᶜ (i : GA K n)) := by_contra fun hm => hne (fa.trans (h5 _ _ hm))
      refine ha (Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_mul.2 ⟨_, hS, _, hTa, ?_⟩⟩)
      conv_rhs => rw [← part_mul_compl T a]
      rw [map_mul, part_part Sᶜ Tᶜ, Set.inter_eq_right.2 cS]
  · intro hf
    obtain ⟨h1, h2, h3, C, hC, h4⟩ := id hf
    refine ⟨fun x => mem_pi.2 ⟨_, coef_left hf x, fun a => rfl⟩, fun u hu a => ?_, h3, part Tᶜ '' C, hC.image (continuous_part _),
      fun a ha => h4 a fun hm => ha ⟨_, hm, ?_⟩⟩
    · have k : part Tᶜ u = part Sᶜ (part Tᶜ u) := by rw [part_part, Set.inter_eq_right.2 cS]
      rw [k]; exact h2 _ (part_mem_cong _ hu) a
    · rw [part_part, Set.inter_eq_left.2 cS]


theorem pi_self {S : Set (Pl K)} {π₀ : Submodule R (GA K n → F)} (h1 : ∀ g ∈ π₀, ∀ a, g (part S a) = g a)
    (h2 : ∀ g ∈ π₀, ∀ x, (fun a => g (x * a)) ∈ π₀) (h3 : ∀ g ∈ π₀, ∀ᶠ z in 𝓝 1, ∀ a, g (z * a) = g a) :
    pi p S S π₀ = π₀ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext g
  rw [mem_pi]
  constructor
  · rintro ⟨f, hf, e⟩
    convert hf.1 1 using 1
    funext a
    rw [← e, one_mul]
  · intro hg
    classical
    refine ⟨fun a => if part Sᶜ a ∈ cong p K n then g (part S a) else 0, ⟨fun x => ?_, fun u hu a => ?_, ?_, cong p K n, isCompact_cong,
      fun a ha => if_neg ha⟩, fun a => ?_⟩
    · have k (a : GA K n) : part Sᶜ (x * part S a) = part Sᶜ x := by rw [map_mul, part_part, Set.compl_inter_self, part_empty, mul_one]
      have k' (a : GA K n) : part S (x * part S a) = part S x * part S a := by rw [map_mul, part_part, Set.inter_self]
      simp only [k, k']
      by_cases hx : part Sᶜ x ∈ cong p K n
      · simp only [hx, if_true]
        convert h2 g hg (part S x) using 1
        funext a
        exact h1 _ (h2 g hg _) a
      · simp only [hx, if_false]
        exact π₀.zero_mem
    · simp only [map_mul, part_part, Set.inter_self, Set.inter_compl_self, part_empty, mul_one,
        Subgroup.mul_mem_cancel_right _ (part_mem_cong _ hu)]
    · have c1 : ∀ᶠ z in 𝓝 (1 : GA K n), part Sᶜ z ∈ cong p K n :=
        (continuous_part Sᶜ).continuousAt.preimage_mem_nhds (by rw [map_one]; exact isOpen_cong.mem_nhds (one_mem _))
      have c2 : ∀ᶠ z in 𝓝 (1 : GA K n), ∀ a, g (part S z * a) = g a :=
        ((continuous_part S).tendsto' 1 1 (map_one _)).eventually (h3 g hg)
      exact (c1.and c2).mono fun z hz a => by simp only [map_mul, Subgroup.mul_mem_cancel_left _ hz.1, hz.2]
    · simp [part_part, Set.compl_inter_self, part_empty, h1 g hg]

omit [Fact p.Prime] in
theorem mem_fine (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {a : GA K n} (h : part S a = 1) : a ∈ 𝔫.fine X S := by
  refine ⟨1, ⟨by simp [cut, 𝔫.𝕂.one_mem], 1, funext fun i => by simp [cut]⟩, ?_⟩
  rw [h]
  exact ⟨map_one _, fun v _ i j => by simp [Blk.idx, Matrix.one_apply, Fin.ext_iff], fun v i _ => by simp, fun v i j _ _ => by simp⟩

variable [Algebra ℤ_[p] R]

theorem piZero_part (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {w : GA K n → Rˣ}
    (sm : ∃ U ∈ 𝓝 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) : ∀ g ∈ piZero X 𝔫 S R F w, ∀ a, g (part S a) = g a := by
  obtain ⟨U, hU, hw⟩ := sm
  intro g hg a
  have m : part Sᶜ a ∈ 𝔫.fine X S := mem_fine X 𝔫 (by rw [part_part, Set.inter_compl_self, part_empty])
  have w1 : w (part Sᶜ a) = 1 := hw _ m (by rw [part_part, Set.inter_compl_self, part_empty]; exact mem_of_mem_nhds hU)
  have := hg.1 (part Sᶜ a, (), (w (part Sᶜ a) : R)) ⟨m, rfl⟩ (part S a)
  simpa [w1, part_mul_compl] using this.symm

theorem piZero_left (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {w : GA K n → Rˣ} :
    ∀ g ∈ piZero X 𝔫 S R F w, ∀ x, (fun a => g (x * a)) ∈ piZero X 𝔫 S R F w := fun g hg x => by
  simpa using left_mem hg x⁻¹

theorem piZero_smooth (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {w : GA K n → Rˣ} :
    ∀ g ∈ piZero X 𝔫 S R F w, ∀ᶠ z in 𝓝 1, ∀ a, g (z * a) = g a := fun _ hg => hg.2.1

theorem pi_piZero_self (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {w : GA K n → Rˣ}
    (sm : ∃ U ∈ 𝓝 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) : pi p S S (piZero X 𝔫 S R F w) = piZero X 𝔫 S R F w :=
  pi_self (piZero_part X 𝔫 sm) (piZero_left X 𝔫) (piZero_smooth X 𝔫)

section
variable {R' F' : Type} [CommRing R'] [AddCommGroup F'] [Module R' F'] {φ : R →+* R'} (v : F →ₛₗ[φ] F')

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem coef_map {S : Set (Pl K)} {U : Subgroup (GA K n)} {π : Submodule R (GA K n → F)} {π' : Submodule R' (GA K n → F')}
    (h : ∀ g ∈ π, v ∘ g ∈ π') {f : GA K n → F} (hf : f ∈ coef S U π) : v ∘ f ∈ coef S U π' := by
  obtain ⟨h1, h2, h3, C, hC, h4⟩ := hf
  exact ⟨fun x => h _ (h1 x), fun u hu a => congrArg v (h2 u hu a), h3.mono fun z hz a => congrArg v (hz a), C, hC,
    fun a ha => by simp [h4 a ha]⟩

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem pi_map {S T : Set (Pl K)} {π : Submodule R (GA K n → F)} {π' : Submodule R' (GA K n → F')} (h : ∀ g ∈ π, v ∘ g ∈ π')
    {f : GA K n → F} (hf : f ∈ pi p S T π) : v ∘ f ∈ pi p S T π' := by
  obtain ⟨g, hg, e⟩ := mem_pi.1 hf
  exact mem_pi.2 ⟨v ∘ g, coef_map v h hg, fun a => by simp [e]⟩

theorem piZero_map [Algebra ℤ_[p] R'] (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} {w : GA K n → Rˣ}
    {w' : GA K n → R'ˣ} (hw : ∀ b ∈ 𝔫.fine X S, (w' b : R') = φ (w b)) : ∀ g ∈ piZero X 𝔫 S R F w, v ∘ g ∈ piZero X 𝔫 S R' F' w' := by
  rintro g ⟨h1, h2, C, hC, h3⟩
  refine ⟨fun b hb g0 => ?_, h2.mono fun z hz a => congrArg v (hz a), C, hC, fun g0 hg0 => ?_⟩
  · have := congrArg v (h1 (b.1, (), (w b.1 : R)) ⟨hb.1, rfl⟩ g0)
    rw [hb.2, hw _ hb.1]
    simpa [map_smulₛₗ] using this
  · have := h3 g0 fun b hb => hg0 (b.1, (), (w' b.1 : R')) ⟨hb.1, rfl⟩
    simp [this]
end

theorem exists_pi (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S T : Set (Pl K)} (le : S ⊆ T) {w : GA K n → Rˣ}
    (sm : ∃ U ∈ 𝓝 1, ∀ a ∈ 𝔫.fine X S, part S a ∈ U → w a = 1) :
    (T = S → pi p S T (piZero X 𝔫 S R F w) = piZero X 𝔫 S R F w) ∧
      coef T (cong p K n) (pi p S T (piZero X 𝔫 S R F w)) = coef S (cong p K n) (piZero X 𝔫 S R F w) :=
  ⟨fun e => by subst e; exact pi_piZero_self X 𝔫 sm, coef_pi le _⟩

end ArtinAllFieldsProofs.FineGroupModule
