import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W]

variable (p V) in
structure i4L : Prop where
  cs : CompactSpace V
  dom : IsDomain (Br p V)
  ne : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1
  fd : ∃ n, ∀ ψ : Pt p V, Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) ≤ n
  pb : ∀ (U : Type) [Group U] [TopologicalSpace U] [CompactSpace U] (j : U → V) (ω : Pt p V → Pt p U), ∀ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j → (∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) → ∀ φ ∈ BoundedCharacterFunctions p U, φ ∘ ω ∈ BoundedCharacterFunctions p V

theorem i4L_of_isOpen : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → i4L p U := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  have ub := ub_of_uv h2 u
  obtain ⟨-, ⟨d, -⟩, -, -, -, pb⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)
  refine ⟨ub.1, d, th_ne u.2.1, ⟨finrank ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]), fun ψ => ?_⟩, pb⟩
  have i : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun c o => Subtype.ext (cocycle_eq_zero_of_comp_eq_zero ub _ c.2 o)
  exact ⟨.of_injective _ i, LinearMap.finrank_le_finrank_of_injective i⟩

theorem holdsOffThinSet_comp_of_surjective {ρ : Pt p V → Pt p W} (b : ∀ φ ∈ BoundedCharacterFunctions p W, φ ∘ ρ ∈ BoundedCharacterFunctions p V) (c : ∀ ψ : Pt p V, Continuous ψ → Continuous (ρ ψ))
    (s : ∀ χ : Pt p W, Continuous χ → ∃ ψ : Pt p V, Continuous ψ ∧ ρ ψ = χ) {R : Pt p W → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ρ ψ) := by
  obtain ⟨φ, m, ⟨χ, -, c1, n⟩, k⟩ := h
  obtain ⟨ψ, c2, rfl⟩ := s χ c1
  exact ⟨_, b φ m, ⟨ψ, trivial, c2, n⟩, fun ψ _ c3 n => k _ trivial (c ψ c3) n⟩

theorem boundedFunction_comp_pullback_mem (l : i4L p V) (l' : i4L p W) {j : W →* V} (c : Continuous j) : ∀ φ ∈ BoundedCharacterFunctions p W, (φ ∘ fun ψ : Pt p V => ψ.comp j) ∈ BoundedCharacterFunctions p V :=
  have := l'.cs
  l.pb W j _ 1 (IsLocallyConstant.const _) c fun _ _ => (mul_one _).symm

def inverseCharacter (ψ : Pt p V) : Pt p V := (Units.coeHom _).comp ψ.toHomUnits⁻¹

omit [TopologicalSpace V] in
theorem inverseCharacter_apply_eq_inv (ψ : Pt p V) (y) : inverseCharacter ψ y = (ψ y)⁻¹ := by simp [inverseCharacter]

omit [TopologicalSpace V] in
theorem i4_n0 (ψ : Pt p V) (y) : ψ y ≠ 0 := (ψ.toHomUnits y).ne_zero

theorem i4_tr (l : i4L p V) {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => R (ψ * ζ) :=
  have := l.cs
  holdsOffThinSet_comp_of_surjective (l.pb V id _ ζ z continuous_id fun _ _ => rfl) (fun _ c => c.mul z.continuous) (fun χ c => ⟨χ * inverseCharacter ζ,
    c.mul ((z.comp (·⁻¹)).continuous.congr fun y => (inverseCharacter_apply_eq_inv ζ y).symm), MonoidHom.ext fun y => by simp [inverseCharacter_apply_eq_inv, i4_n0]⟩) h

theorem holdsOffThinSet_linearIndependent {J X : Type} [Fintype J] {t : J → Pt p V → X → ℂ_[p]} (m : ∀ j y, (t j · y) ∈ BoundedCharacterFunctions p V) {ψ : Pt p V} (c : Continuous ψ) (h : LinearIndependent ℂ_[p] (t · ψ)) :
    HoldsOffThinSet fun χ => LinearIndependent ℂ_[p] (t · χ) := by
  obtain ⟨τ, n⟩ := exists_det_ne_zero_of_dotProduct_injective (fun y j => t j ψ y) fun σ o => funext (Fintype.linearIndependent_iff.1 h σ (funext fun y => by simpa [dotProduct, mul_comm] using o y))
  have e : ∀ Ψ : ContinuousCharacterPoint p V, vl Ψ (Matrix.of fun i j => bq (m j (τ i))).det = (Matrix.of fun i j => t j Ψ.1 (τ i)).det := fun Ψ => RingHom.map_det _ _
  refine Th_iff_exists_ne_zero_function.2 ⟨_, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨ψ, c⟩, (e _).trans_ne n⟩, fun Ψ o => Fintype.linearIndependent_iff.2 fun σ z => congrFun (Matrix.eq_zero_of_mulVec_eq_zero ((e Ψ).symm.trans_ne o) (funext fun i => ?_))⟩
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun z (τ i)

variable {M : Fa p V} {I : Fa p W}
theorem i4_b (h : sat M = M) (ψ) : TwistedCoboundaries ψ ≤ M ψ := h ▸ le_sup_left

theorem i4_z (h : sat M = M) {ψ : Pt p V} (c : Continuous ψ) : M ψ ≤ ContinuousTwistedCocycles ψ :=
  h ▸ sup_le ((span_singleton_le_iff_mem _ _).2 (character_sub_one_mem_Zc c)) (span_le.2 (by rintro _ ⟨s, -, a, -, rfl⟩; exact a ψ c))

theorem i4_fd (l : i4L p V) (h : sat M = M) {ψ : Pt p V} (c : Continuous ψ) : Module.Finite ℂ_[p] (M ψ) :=
  have := (l.fd.choose_spec ψ).1
  Submodule.finiteDimensional_of_le (i4_z h c)

theorem i4_in (h : sat M = M) {s : Pt p V → V → ℂ_[p]} (a : ∀ y, (s · y) ∈ BoundedCharacterFunctions p V) (b : ∀ χ : Pt p V, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ) (c : HoldsOffThinSet fun χ => s χ ∈ M χ) (ψ) : s ψ ∈ M ψ :=
  h.le ψ (mem_sup_right (subset_span ⟨s, a, b, c, rfl⟩))

theorem eq_span_sections_of_saturated (h : sat M = M) (ψ) : M ψ = span ℂ_[p] ((· ψ) '' {s : Pt p V → V → ℂ_[p] | (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ χ, s χ ∈ M χ}) := by
  refine le_antisymm ((h.ge ψ).trans (sup_le (span_mono ?_) (span_mono ?_))) (span_le.2 (by rintro _ ⟨s, a, rfl⟩; exact a.2 ψ))
  · rintro _ rfl
    exact ⟨fun χ u => χ u - 1, ⟨fun y => mem_boundedFunctions_congr (sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1)) fun χ _ => by simp, fun χ => i4_b h χ (subset_span rfl)⟩, rfl⟩
  · rintro _ ⟨s, a, b, c, rfl⟩
    exact ⟨s, ⟨a, i4_in h a b c⟩, rfl⟩

theorem exists_linearIndependent_sections_finrank (l : i4L p V) (h : sat M = M) {ψ : Pt p V} (c : Continuous ψ) : ∃ s : Fin (finrank ℂ_[p] (M ψ)) → Pt p V → V → ℂ_[p], (∀ i, (∀ y, (s i · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ χ, s i χ ∈ M χ) ∧
    LinearIndependent ℂ_[p] (s · ψ) := by
  have := i4_fd l h c
  rw [eq_span_sections_of_saturated h ψ] at this ⊢
  obtain ⟨f, a, -, b⟩ := exists_fun_fin_finrank_span_eq ℂ_[p] ((· ψ) '' {s : Pt p V → V → ℂ_[p] | (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ χ, s χ ∈ M χ})
  choose s m e using a
  exact ⟨s, m, by rwa [← funext e] at b⟩

theorem card_le_finrank_of_linearIndependent_of_mem {K E J : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype J] {S : Submodule K E} [Module.Finite K S] {v : J → E} (h : LinearIndependent K v) (m : ∀ j, v j ∈ S) :
    Fintype.card J ≤ finrank K S :=
  (LinearIndependent.of_comp S.subtype (v := fun j => (⟨v j, m j⟩ : S)) h).fintype_card_le_finrank

theorem i4_gr (l : i4L p V) (h : sat M = M) : ∃ r, HoldsOffThinSet fun χ => finrank ℂ_[p] (M χ) = r := by
  obtain ⟨n, hn⟩ := l.fd
  obtain ⟨_, ⟨ψ, c, rfl⟩, mx⟩ := Set.Finite.exists_maximal (s := (fun χ => finrank ℂ_[p] (M χ)) '' {χ | Continuous χ})
    ((Set.finite_le_nat n).subset (by rintro _ ⟨χ, c, rfl⟩; have := (hn χ).1; exact (finrank_mono (i4_z h c)).trans (hn χ).2)) ⟨_, 1, continuous_const, rfl⟩
  obtain ⟨s, m, i⟩ := exists_linearIndependent_sections_finrank l h c
  refine ⟨finrank ℂ_[p] (M ψ), holdsOffThinSubset_mono (holdsOffThinSet_linearIndependent (fun j => (m j).1) c i) fun χ _ d o => ?_⟩
  have := i4_fd l h d
  have k : finrank ℂ_[p] (M ψ) ≤ finrank ℂ_[p] (M χ) := by simpa using card_le_finrank_of_linearIndependent_of_mem o fun j => (m j).2 χ
  exact le_antisymm (mx ⟨χ, d, rfl⟩ k) k

theorem i4_cl (l : i4L p V) (l' : i4L p W) {j : W →* V} (c : Continuous j) (h : sat M = M) (h' : sat I = I) {r : ℕ}
    (g : HoldsOffThinSet fun χ => (∀ v ∈ M χ, v ∘ j ∈ I (χ.comp j)) ∧ finrank ℂ_[p] (I (χ.comp j)) = r) {ψ : Pt p V} (d : Continuous ψ) (e : finrank ℂ_[p] (I (ψ.comp j)) = r) :
    ∀ v ∈ M ψ, v ∘ j ∈ I (ψ.comp j) := by
  have := l.dom
  rw [eq_span_sections_of_saturated h ψ]
  refine (span_le (p := (I (ψ.comp j)).comap (LinearMap.funLeft _ _ j))).2 ?_
  rintro _ ⟨s, ⟨a, b⟩, rfl⟩
  by_contra n
  obtain ⟨t, m, i⟩ := exists_linearIndependent_sections_finrank l' h' (ψ := ψ.comp j) (d.comp c)
  have k := holdsOffThinSet_linearIndependent (t := fun o : Option _ => fun χ => o.elim (s χ ∘ j) fun i => t i (χ.comp j)) (by
    rintro (_ | i) y
    exacts [a (j y), boundedFunction_comp_pullback_mem l l' c _ ((m i).1 y)]) d (linearIndependent_option.2 ⟨i, fun o => n ((span_le.2 (by rintro _ ⟨i, rfl⟩; exact (m i).2 _) : _ ≤ I (ψ.comp j)) o)⟩)
  obtain ⟨χ, -, c1, k1, k2, k3⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain k g)
  have := i4_fd l' h' (ψ := χ.comp j) (c1.comp c)
  have := card_le_finrank_of_linearIndependent_of_mem (S := I (χ.comp j)) k1 (by rintro (_ | i); exacts [k2 _ (b χ), (m i).2 _])
  simp [e, k3] at this

theorem cocycle_comp_mem_cocycles_pullback {j : W →* V} (c : Continuous j) {ψ : Pt p V} {v} (m : v ∈ ContinuousTwistedCocycles ψ) : v ∘ j ∈ ContinuousTwistedCocycles (ψ.comp j) :=
  mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp c, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2]⟩

theorem i4_iso (l : i4L p V) (l' : i4L p W) {j : W →* V} {k : V →* W} (c : Continuous j) (c' : Continuous k) (e : j.comp k = .id _) {R : Pt p V → Prop} (h : HoldsOffThinSet R) :
    HoldsOffThinSet fun χ : Pt p W => R (χ.comp k) :=
  holdsOffThinSet_comp_of_surjective (boundedFunction_comp_pullback_mem l' l c') (fun _ d => d.comp c') (fun χ d => ⟨χ.comp j, d.comp c, by rw [MonoidHom.comp_assoc, e, MonoidHom.comp_id]⟩) h

theorem i4_ex (l : i4L p V) (l' : i4L p W) {j : W →* V} {k : V →* W} (c : Continuous j) (c' : Continuous k) (e : j.comp k = .id _) (e' : k.comp j = .id _) (h : sat M = M) (h' : sat I = I)
    (g : HoldsOffThinSet fun χ => ∀ v ∈ M χ, v ∘ j ∈ I (χ.comp j)) (ψ : Pt p V) : ∀ v ∈ M ψ, v ∘ j ∈ I (ψ.comp j) := by
  rw [eq_span_sections_of_saturated h ψ]
  refine (span_le (p := (I (ψ.comp j)).comap (LinearMap.funLeft _ _ j))).2 ?_
  rintro _ ⟨s, ⟨a, b⟩, rfl⟩
  have r : ∀ χ : Pt p W, (χ.comp k).comp j = χ := fun χ => by rw [MonoidHom.comp_assoc, e', MonoidHom.comp_id]
  have := i4_in h' (s := fun χ => s (χ.comp k) ∘ j) (fun y => boundedFunction_comp_pullback_mem l' l c' _ (a (j y))) (fun χ d => by have := cocycle_comp_mem_cocycles_pullback c (i4_z h (ψ := χ.comp k) (d.comp c') (b _)); rwa [r] at this)
    (holdsOffThinSubset_mono (i4_iso l l' c c' e g) fun χ _ _ o => by have := o _ (b _); rwa [r] at this) (ψ.comp j)
  simp only [MonoidHom.comp_assoc, e, MonoidHom.comp_id] at this
  exact this

section
variable {J : Type} [Fintype J] {j : W →* V} (nm : ∀ g y, ∃ z, j z = g * j y * g⁻¹) {χ : J → Pt p V} (i : Function.Injective χ) {ω : Pt p W} (e : ∀ a, (χ a).comp j = ω) (n : ω ≠ 1)
include nm i e n
omit [TopologicalSpace W] in
theorem mem_coboundaries_of_sum_comp_mem_coboundaries {c : J → V → ℂ_[p]} (m : ∀ a, c a ∈ ContinuousTwistedCocycles (χ a)) (h : ∑ a, c a ∘ j ∈ TwistedCoboundaries ω) (a) : c a ∈ TwistedCoboundaries (χ a) := by
  obtain ⟨t, ht⟩ := mem_span_singleton.1 h
  obtain ⟨y', n'⟩ : ∃ y, ω y - 1 ≠ 0 := not_forall.1 fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (o y))
  have ev : ∀ a y, χ a (j y) = ω y := fun a y => DFunLike.congr_fun (e a) y
  have cj : ∀ g y z, j z = g * j y * g⁻¹ → ω z = ω y ∧ ∀ a, c a (j z) = χ a g * c a (j y) + c a g * (1 - ω y) := fun g y z o => by
    have w : ω z = ω y := by rw [← ev a, o, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, ev]
    refine ⟨w, fun a => ?_⟩
    have h1 := (mem_Zc_iff_continuous_cocycle.1 (m a)).2 (j z) g
    rw [ev, w, o, inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 (m a)).2, ← o] at h1
    linear_combination -h1
  have s : ∀ g y, ∑ a, χ a g * c a (j y) + (∑ a, c a g) * (1 - ω y) = t * (ω y - 1) := fun g y => by
    obtain ⟨z, o⟩ := nm g y
    have := congrFun ht z
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Function.comp_apply, (cj g y z o).1, (cj g y z o).2, Finset.sum_add_distrib, ← Finset.sum_mul] at this
    exact this.symm
  have k : ∀ y, (ω y' - 1) * c a (j y) - (ω y - 1) * c a (j y') = 0 := fun y =>
    Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom V ℂ_[p]).comp χ i) (fun a => (ω y' - 1) * c a (j y) - (ω y - 1) * c a (j y')) (funext fun g => by
      have : ∑ a, ((ω y' - 1) * c a (j y) - (ω y - 1) * c a (j y')) * χ a g = (ω y' - 1) * ∑ a, χ a g * c a (j y) - (ω y - 1) * ∑ a, χ a g * c a (j y') := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, this, Pi.zero_apply]
      linear_combination (ω y' - 1) * s g y - (ω y - 1) * s g y') a
  refine mem_span_singleton.2 ⟨c a (j y') / (ω y' - 1), funext fun g => ?_⟩
  obtain ⟨z, o⟩ := nm g y'
  have h1 := k z
  rw [(cj g y' z o).1, (cj g y' z o).2] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff n']
  apply mul_left_cancel₀ n'
  linear_combination h1

variable {S : J → Submodule ℂ_[p] (V → ℂ_[p])} (b : ∀ a, TwistedCoboundaries (χ a) ≤ S a) (z : ∀ a, S a ≤ ContinuousTwistedCocycles (χ a))
include b z
omit [TopologicalSpace W] in
theorem mem_of_comp_mem_coboundaries_sup_iSup_map {a v} (m : v ∈ ContinuousTwistedCocycles (χ a)) (h : v ∘ j ∈ TwistedCoboundaries ω ⊔ ⨆ a, (S a).map (LinearMap.funLeft _ _ j)) : v ∈ S a := by
  obtain ⟨d, d1, u, u1, u2⟩ := mem_sup.1 h
  obtain ⟨f, f1, rfl⟩ := (mem_iSup_iff_exists_finsupp _ _).1 u1
  choose c c1 c2 using f1
  have := mem_coboundaries_of_sum_comp_mem_coboundaries nm i e n (c := fun x => (Pi.single a v : J → V → ℂ_[p]) x - c x) (fun x => sub_mem (by
    by_cases o : x = a
    · subst o; simpa
    · simp [o]) (z x (c1 x))) (by
    convert d1
    rw [← eq_sub_iff_add_eq, Finsupp.sum_fintype _ _ fun _ => rfl] at u2
    rw [u2]
    ext y
    simp [← c2, Pi.single_apply, ite_apply]) a
  simpa using add_mem (b a this) (c1 a)

omit [TopologicalSpace W] in
theorem i4_rk [∀ a, Module.Finite ℂ_[p] (S a)] : finrank ℂ_[p] ↥(TwistedCoboundaries ω ⊔ ⨆ a, (S a).map (LinearMap.funLeft ℂ_[p] ℂ_[p] j)) + Fintype.card J = ∑ a, finrank ℂ_[p] (S a) + 1 := by
  have n0 : ∀ {X : Type} [Group X] {ψ : Pt p X}, ψ ≠ 1 → (fun u => ψ u - 1) ≠ 0 := fun n o => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun o y))
  let F : (∀ a, S a) →ₗ[ℂ_[p]] W → ℂ_[p] := ∑ a, LinearMap.funLeft ℂ_[p] ℂ_[p] j ∘ₗ (S a).subtype ∘ₗ LinearMap.proj a
  have eF : ∀ c, F c = ∑ a, (c a).1 ∘ j := fun c => by simp only [F, LinearMap.sum_apply]; rfl
  have r : LinearMap.range F = ⨆ a, (S a).map (LinearMap.funLeft ℂ_[p] ℂ_[p] j) := by
    refine le_antisymm ?_ (iSup_le ?_)
    · rintro _ ⟨c, rfl⟩
      exact eF c ▸ sum_mem fun a _ => mem_iSup_of_mem a ⟨_, (c a).2, rfl⟩
    · rintro a _ ⟨v, m, rfl⟩
      refine ⟨Pi.single a ⟨v, m⟩, ?_⟩
      rw [eF, Finset.sum_eq_single a (fun x _ o => by simp [o]) (by simp), Pi.single_eq_same]; rfl
  let E : (J → ℂ_[p]) →ₗ[ℂ_[p]] ∀ a, S a := LinearMap.pi fun a => (LinearMap.proj a).smulRight ⟨_, b a (subset_span rfl)⟩
  have iE : Function.Injective E := (injective_iff_map_eq_zero _).2 fun t o => funext fun a =>
    (smul_eq_zero.1 (congrArg Subtype.val (congrFun o a))).resolve_right (n0 fun o => n (by rw [← e a, o]; rfl))
  have k : LinearMap.ker ((TwistedCoboundaries ω).mkQ ∘ₗ F) = LinearMap.range E := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, eF]
    constructor
    · intro o
      choose t ht using fun a => mem_span_singleton.1 (mem_coboundaries_of_sum_comp_mem_coboundaries nm i e n (fun a => z a (c a).2) o a)
      exact ⟨t, funext fun a => Subtype.ext (ht a)⟩
    · rintro ⟨t, rfl⟩
      exact sum_mem fun a _ => mem_span_singleton.2 ⟨t a, by rw [← e a]; rfl⟩
  have h1 := finrank_range_add_finrank_ker_eq ((TwistedCoboundaries ω).mkQ ∘ₗ F)
  rw [k, LinearMap.finrank_range_of_inj iE, finrank_pi_fintype ℂ_[p] (M := fun a => S a), finrank_fintype_fun_eq_card, LinearMap.range_comp] at h1
  have : Module.Finite ℂ_[p] (TwistedCoboundaries ω) := inferInstanceAs (Module.Finite _ (span _ _))
  have h2 := finrank_map_add_finrank_inf_ker₂ (TwistedCoboundaries ω ⊔ LinearMap.range F) (TwistedCoboundaries ω).mkQ
  rw [ker_mkQ, inf_eq_right.2 le_sup_left, Submodule.map_sup, mkQ_map_self, bot_sup_eq, show finrank ℂ_[p] (TwistedCoboundaries ω) = 1 from finrank_span_singleton (n0 n)] at h2
  rw [← r]; omega
end
end ProPGrothendieck.VirtuallySolubleAction
