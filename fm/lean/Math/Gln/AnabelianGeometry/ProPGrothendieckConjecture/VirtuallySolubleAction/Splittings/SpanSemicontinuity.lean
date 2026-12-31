import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule LinearMap
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V W U U' : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W]
def isRegularForm (f : Pt p V → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop := ∃ (J : Type) (_ : Fintype J) (y : J → U) (φ : J → Pt p V → ℂ_[p]), (∀ i, φ i ∈ BoundedCharacterFunctions p V) ∧ ∀ ψ c, f ψ c = ∑ i, φ i ψ * c (y i)
def killingRegularForms (M : Pt p V → Submodule ℂ_[p] (U → ℂ_[p])) : Set (Pt p V → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) := {f | isRegularForm f ∧ ∀ χ : Pt p V, Continuous χ → ∀ c ∈ M χ, f χ c = 0}
def commonKernelOfForms₂ (L : Set (Pt p V → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])) (ψ : Pt p V) : Submodule ℂ_[p] (U → ℂ_[p]) := ker (LinearMap.pi fun f : L => f.1 ψ)
def regularSections (M : Pt p V → Submodule ℂ_[p] (U → ℂ_[p])) : Set (Pt p V → U → ℂ_[p]) := {s | (∀ y, (s · y) ∈ BoundedCharacterFunctions p V) ∧ ∀ χ : Pt p V, Continuous χ → s χ ∈ M χ}
def isSpannedBySections (M : Pt p V → Submodule ℂ_[p] (U → ℂ_[p])) : Prop := ∀ ψ : Pt p V, Continuous ψ → M ψ ≤ span _ ((· ψ) '' regularSections M)
def isRegularPointMap (ω : Pt p V → Pt p W) : Prop := (∀ Ψ : Pt p V, Continuous Ψ → Continuous (ω Ψ)) ∧ ∀ φ ∈ BoundedCharacterFunctions p W, φ ∘ ω ∈ BoundedCharacterFunctions p V
variable {f : Pt p V → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {M Z : Pt p V → Submodule ℂ_[p] (U → ℂ_[p])} {L : Set (Pt p V → (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])} {φ : Pt p V → ℂ_[p]}
omit [TopologicalSpace V] in
theorem i2_a {ψ c} : c ∈ commonKernelOfForms₂ L ψ ↔ ∀ f ∈ L, f ψ c = 0 := ⟨fun h f m => congrFun h ⟨f, m⟩, fun h => funext fun f => h _ f.2⟩
theorem i2_sum {J : Type} [Fintype J] {a : J → Pt p V → ℂ_[p]} (h : ∀ i, a i ∈ BoundedCharacterFunctions p V) : (fun ψ => ∑ i, a i ψ) ∈ BoundedCharacterFunctions p V :=
  mem_boundedFunctions_congr (sum_mem (t := Finset.univ) fun i _ => h i) fun _ _ => (Finset.sum_apply ..).symm
theorem i2_ap (h : isRegularForm f) {s : Pt p V → U → ℂ_[p]} (m : ∀ y, (s · y) ∈ BoundedCharacterFunctions p V) : (fun ψ => f ψ (s ψ)) ∈ BoundedCharacterFunctions p V := by
  obtain ⟨J, _, y, φ, a, b⟩ := h
  simp only [b]
  exact i2_sum fun i => mul_mem_boundedFunctions (a i) (m _)
theorem isRegularForm_comp_isRegularPointMap {ω : Pt p W → Pt p V} (w : isRegularPointMap ω) (h : isRegularForm f) (k : U → U') : isRegularForm fun Ψ => f (ω Ψ) ∘ₗ funLeft _ _ k := by
  obtain ⟨J, _, y, φ, a, b⟩ := h
  exact ⟨J, inferInstance, k ∘ y, fun i => φ i ∘ ω, fun i => w.2 _ (a i), fun ψ c => b _ _⟩
theorem i2_w [IsTopologicalGroup V] [CompactSpace W] (v : HasFreeFiniteRankHomology p V) {ω : Pt p V → Pt p W} (j : W → V) {ζ} (z : ζ ∈ FiniteOrderCharacters₂ p W) (c : Continuous j) (h : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y) : isRegularPointMap ω :=
  ⟨fun Ψ d => ((d.comp c).mul (IsLocallyConstant.continuous z)).congr fun y => (h Ψ y).symm, (boundedRingNoetherianFactorial_holds p V v).2.2.2.2.2 W j ω ζ z c h⟩
theorem i2_one : (1 : Pt p V) ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.const 1
theorem i2_lc {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) {k : W →* V} (c : Continuous k) : ζ.comp k ∈ FiniteOrderCharacters₂ p W := show IsLocallyConstant (ζ ∘ k) from (show IsLocallyConstant ζ from z).comp_continuous c
theorem i2_lm {ζ η : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) (e : η ∈ FiniteOrderCharacters₂ p V) : ζ * η ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.mul z e
theorem i2_w1 [IsTopologicalGroup V] [CompactSpace W] (v : HasFreeFiniteRankHomology p V) {ω : Pt p V → Pt p W} (j : W → V) (c : Continuous j) (h : ∀ Ψ y, ω Ψ y = Ψ (j y)) : isRegularPointMap ω :=
  i2_w v j i2_one c fun Ψ y => by simp [h]
theorem i2_th {ω : Pt p W → Pt p V} (w : isRegularPointMap ω) (s : ∀ ψ : Pt p V, Continuous ψ → ∃ Ψ : Pt p W, Continuous Ψ ∧ ω Ψ = ψ) {R : Pt p V → Prop} (h : HoldsOffThinSet R) : HoldsOffThinSet fun Ψ => R (ω Ψ) := by
  obtain ⟨φ, m, ⟨ψ, -, c, n⟩, k⟩ := h
  obtain ⟨Ψ, d, rfl⟩ := s ψ c
  exact ⟨_, w.2 φ m, ⟨Ψ, trivial, d, n⟩, fun Φ _ e o => k _ trivial (w.1 Φ e) o⟩
theorem i2_ne (m : φ ∈ BoundedCharacterFunctions p V) {ψ : Pt p V} (c : Continuous ψ) (n : φ ψ ≠ 0) : HoldsOffThinSet (φ · ≠ 0) := ⟨φ, m, ⟨ψ, trivial, c, n⟩, fun _ _ _ => id⟩
theorem eq_zero_of_eq_zero_on_finiteOrderCharacters (td : ∀ R : Pt p V → Prop, HoldsOffThinSet R → ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ) (m : φ ∈ BoundedCharacterFunctions p V) (h : ∀ ψ ∈ FiniteOrderCharacters₂ p V, φ ψ = 0) (ψ : Pt p V) (c : Continuous ψ) : φ ψ = 0 :=
  by_contra fun n => let ⟨χ, a, b⟩ := td _ (i2_ne m c n); b (h χ a)
theorem i2_ps (M : Fa p V) : isSpannedBySections (sat M) := fun ψ _ => sup_le (span_mono (by
    rintro _ rfl
    exact ⟨fun χ u => χ u - 1, ⟨fun y => mem_boundedFunctions_congr (sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1)) fun _ _ => by simp, fun χ _ => mem_sup_left (subset_span rfl)⟩, rfl⟩)) (span_mono (by
    rintro _ ⟨s, a, b, d, rfl⟩
    exact ⟨s, ⟨a, fun χ _ => mem_sup_right (subset_span ⟨s, a, b, d, rfl⟩)⟩, rfl⟩))
theorem isSpannedBySections_comp_isRegularPointMap {ω : Pt p W → Pt p V} (w : isRegularPointMap ω) (h : isSpannedBySections M) : isSpannedBySections (M ∘ ω) := fun Ψ c => (h _ (w.1 Ψ c)).trans (span_mono (by
  rintro _ ⟨s, ⟨a, b⟩, rfl⟩
  exact ⟨s ∘ ω, ⟨fun y => w.2 _ (a y), fun χ d => b _ (w.1 χ d)⟩, rfl⟩))
theorem mem_killingRegularForms_of_regularSections (h : isSpannedBySections M) (a : isRegularForm f) (b : ∀ s ∈ regularSections M, ∀ χ : Pt p V, Continuous χ → f χ (s χ) = 0) : f ∈ killingRegularForms M :=
  ⟨a, fun χ c _ m => (span_le (p := ker (f χ))).2 (by rintro _ ⟨s, o, rfl⟩; exact b s o χ c) (h χ c m)⟩
theorem i2_sz (M : Fa p V) (ψ : Pt p V) (c : Continuous ψ) : sat M ψ ≤ ContinuousTwistedCocycles ψ := sup_le (span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc c)) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b ψ c))
theorem i2_T (l : ∀ f ∈ L, isRegularForm f) : ∃ T : (U → Br p V) →ₗ[Br p V] L → Br p V, ∀ (Ψ : ContinuousCharacterPoint p V) s, (LinearMap.pi fun f : L => f.1 Ψ.1) (vl Ψ ∘ s) = vl Ψ ∘ T s := by
  have : ∀ f : L, ∃ t : (U → Br p V) →ₗ[Br p V] Br p V, ∀ (Ψ : ContinuousCharacterPoint p V) s, f.1 Ψ.1 (vl Ψ ∘ s) = vl Ψ (t s) := fun f => by
    obtain ⟨J, _, y, φ, a, b⟩ := l _ f.2
    exact ⟨∑ i, bq (a i) • proj (y i), fun Ψ s => by simp [b, vl_bq_apply]⟩
  choose t h using this
  exact ⟨LinearMap.pi t, fun Ψ s => funext fun f => h f Ψ s⟩
theorem i2_rk {A C J J' : Type} [CommRing A] [Field C] (e : A →+* C) (S : Submodule A (J → A)) [Module.Finite A S] (T : (J → A) →ₗ[A] J' → A) (T' : (J → C) →ₗ[C] J' → C) (h : ∀ s, T' (e ∘ s) = e ∘ T s) {Z} (z : Z = vs e S) :
    finrank C (vs e (S.map T)) + finrank C ↥(Z ⊓ ker T') = finrank C Z := by
  subst z
  rw [← finrank_map_add_finrank_inf_ker₂ (vs e S) T', show (vs e S).map T' = vs e (S.map T) by rw [vs, vs, Submodule.map_span, map_coe, Set.image_image, Set.image_image, Set.image_congr fun s _ => h s]]
variable [IsDomain (Br p V)]
theorem i2_z (m : φ ∈ BoundedCharacterFunctions p V) (h : HoldsOffThinSet (φ · = 0)) (ψ : Pt p V) (c : Continuous ψ) : φ ψ = 0 :=
  by_contra fun n => let ⟨_, _, _, a⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain h (i2_ne m c n)); a.2 a.1
omit [IsDomain (Br p V)] in
theorem i2_st {M : Fa p V} {k : V → V} (z : ∀ ψ : Pt p V, Continuous ψ → (∀ y, ψ (k y) = ψ y) ∧ (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ k ∈ ContinuousTwistedCocycles ψ) ∧ ∀ c ∈ M ψ, c ∘ k ∈ M ψ) (ψ : Pt p V) (c : Continuous ψ) : ∀ c ∈ sat M ψ, c ∘ k ∈ sat M ψ := by
  refine (sup_le (span_le.2 ?_) (span_le.2 ?_) : sat M ψ ≤ (sat M ψ).comap (funLeft _ _ k))
  · rintro _ rfl
    exact mem_sup_left (subset_span (funext fun y => congrArg (· - 1) ((z ψ c).1 y)))
  · rintro _ ⟨s, a, b, d, rfl⟩
    exact mem_sup_right (subset_span ⟨fun χ => s χ ∘ k, fun y => a _, fun χ e => (z χ e).2.1 _ (b χ e), holdsOffThinSubset_mono d fun χ _ e => (z χ e).2.2 _, rfl⟩)
theorem i2_sa {L : Set (Pt p V → (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])} (l : ∀ f ∈ L, isRegularForm f) (b : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ commonKernelOfForms₂ L ψ) (ψ : Pt p V) (c : Continuous ψ) : sat (fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ψ ≤ commonKernelOfForms₂ L ψ :=
  sup_le (b ψ c) (span_le.2 (by
    rintro _ ⟨s, a, -, d, rfl⟩
    exact i2_a.2 fun f m => i2_z (i2_ap (l f m) a) (holdsOffThinSubset_mono d fun _ _ _ h => i2_a.1 h.2 f m) ψ c))
variable [IsNoetherianRing (Br p V)]
theorem i2_e2 {J : Type} [Fintype J] (x : J → U) (h : isSpannedBySections M) (z : ∀ ψ : Pt p V, Continuous ψ → M ψ ≤ Z ψ ∧ ∀ c ∈ Z ψ, c ∘ x = 0 → c = 0) : HoldsOffThinSet fun ψ => Z ψ ⊓ commonKernelOfForms₂ (killingRegularForms M) ψ ≤ M ψ := by
  obtain ⟨d, d0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (⊤ : Submodule (Br p V) (J → Br p V)) (LinearMap.pi fun s : regularSections M => ∑ i, bq (s.2.1 (x i)) • proj i)
  refine Th_iff_exists_ne_zero_function.2 ⟨d, d0, fun Ψ n c m => ?_⟩
  have k := k _ n (LinearMap.pi fun s : regularSections M => ∑ i, s.1 Ψ.1 (x i) • proj i) fun l _ => funext fun s => by simp [vl_bq_apply]
  have t : vs (vl Ψ) (⊤ : Submodule (Br p V) (J → Br p V)) = ⊤ := eq_top_iff.2 fun w _ => by
    rw [pi_eq_sum_univ' w]
    exact sum_mem fun i _ => smul_mem _ _ (by convert comp_mem_valueSpan (vl Ψ) (mem_top (x := Pi.single i 1)) using 1; ext j; simp [Pi.single_apply, apply_ite (vl Ψ)])
  obtain ⟨w, w1, w2⟩ : c ∘ x ∈ (M Ψ.1).map (funLeft _ _ x) := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun g o => by
    have e : ∀ v : J → ℂ_[p], g v = ∑ i, v i * g (Pi.single i 1) := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp
    have := k.ge (show (fun i => g (Pi.single i 1)) ∈ _ from ⟨t.ge trivial, funext fun s => by
      simpa using (e _).symm.trans ((mem_dualAnnihilator _).1 o _ (mem_map_of_mem (s.2.2 _ Ψ.2)))⟩)
    have := (span_le (p := ker (∑ i, c (x i) • proj i : (J → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]))).2 (by
      rintro _ ⟨l, ⟨-, u⟩, rfl⟩
      choose φ a b using fun i => exists_boundedFunction_eq_value (l i)
      have := i2_a.1 m.2 (fun ψ => ∑ i, φ i ψ • proj (x i)) (mem_killingRegularForms_of_regularSections h ⟨J, inferInstance, x, φ, a, fun _ _ => by simp⟩ fun s o χ q => by
        simpa [vl_bq_apply, b _ ⟨χ, q⟩, mul_comm] using congrArg (vl ⟨χ, q⟩) (congrFun u ⟨s, o⟩))
      simpa [b, mul_comm] using this) this
    rw [e]
    simpa using this
  rwa [← sub_eq_zero.1 ((z _ Ψ.2).2 _ (sub_mem ((z _ Ψ.2).1 w1) m.1) (sub_eq_zero.2 w2))]
variable [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))] {n : ℕ} (zc : ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p V)) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles Ψ.1) = n) (t1 : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1)
section
variable {L : Set (Pt p V → (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])} (l : ∀ f ∈ L, isRegularForm f)
include zc t1 l
theorem i2_e0 : HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ ≤ sat (fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ψ := by
  obtain ⟨T, hT⟩ := i2_T l
  obtain ⟨d, d0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p V)) T
  have b : CocycleSectionsAlongFamily (uc p V) ⊓ ker T ≤ sc fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ := fun s m => by
    obtain ⟨m1, m2⟩ := mem_inf.1 m
    refine mem_sc_iff.2 ⟨m1, Th_of_forall_continuous fun χ _ q => mem_inf.2 ⟨mem_zs_uc_iff.1 m1 ⟨χ, q⟩, ?_⟩⟩
    rw [commonKernelOfForms₂, mem_ker, hT ⟨χ, q⟩, mem_ker.1 m2]
    exact funext fun _ => map_zero _
  refine holdsOffThinSubset_mono (Th_and_of_isDomain t1 (th_vl_ne_zero d0)) fun ψ _ c h => ?_
  have a := k _ (h.2 c) (LinearMap.pi fun f : L => f.1 ψ) fun s _ => hT ⟨ψ, c⟩ s
  have e := sat_eq_coboundaries_sup_vs (M := fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ⟨ψ, c⟩
  exact ((inf_le_inf_right _ (zc ⟨ψ, c⟩ h.1).1.le).trans a.ge).trans ((vs_mono₂ _ b).trans (le_sup_right.trans e.ge))
theorem finrank_inf_commonKernelOfForms_generic_le : HoldsOffThinSet fun ψ => ∀ ω : Pt p V, Continuous ω → ω ≠ 1 → finrank ℂ_[p] ↥(ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ≤ finrank ℂ_[p] ↥(ContinuousTwistedCocycles ω ⊓ commonKernelOfForms₂ L ω) := by
  obtain ⟨T, hT⟩ := i2_T l
  generalize CocycleSectionsAlongFamily (uc p V) = S at *
  obtain ⟨d', d1, k'⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by simpa using Ideal.isPrime_bot) (S.map T) (.inl rfl)
  have r := fun (Ψ : ContinuousCharacterPoint p V) o => (i2_rk (vl Ψ) S T _ (hT Ψ) (zc Ψ o).1).trans (zc Ψ o).2
  refine holdsOffThinSubset_mono (Th_and_of_isDomain t1 (th_vl_ne_zero (a := d') fun o => d1 (o ▸ dvd_rfl))) fun ψ _ c h ω e o => ?_
  have a := r ⟨ψ, c⟩ h.1
  have b := r ⟨ω, e⟩ o
  have := (vs_inf_ker_le_of_rank_eq (vl ⟨ω, e⟩) T (LinearMap.pi fun f : L => f.1 ω) S fun s _ => hT ⟨ω, e⟩ s).1
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right (this.trans (k' _ (h.2 c)).ge) _).trans (a.trans b.symm).le)
theorem i2_e1 : HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ ≤ sat (fun ψ => ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ψ ∧
    ∀ ω : Pt p V, Continuous ω → ω ≠ 1 → finrank ℂ_[p] ↥(ContinuousTwistedCocycles ψ ⊓ commonKernelOfForms₂ L ψ) ≤ finrank ℂ_[p] ↥(ContinuousTwistedCocycles ω ⊓ commonKernelOfForms₂ L ω) := Th_and_of_isDomain (i2_e0 zc t1 l) (finrank_inf_commonKernelOfForms_generic_le zc t1 l)
end
theorem i2_e3 {M : Fa p V} (s : sat M = M) : HoldsOffThinSet fun ψ => ∀ ω : Pt p V, Continuous ω → finrank ℂ_[p] (M ω) ≤ finrank ℂ_[p] (M ψ) := by
  have b : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ := fun ψ _ => s ▸ le_sup_left
  obtain ⟨d', d1, k'⟩ := finrank_valueSpan_eq_off_hypersurface (C := ℂ_[p]) (f := 0) (by simpa using Ideal.isPrime_bot) (sc M) (.inl rfl)
  refine holdsOffThinSubset_mono (th_vl_ne_zero (a := d') (by simpa using d1)) fun ψ _ c h ω e => ?_
  have := (vs_inf_ker_le_of_rank_eq (vl ⟨ω, e⟩) .id .id (sc M) fun _ _ => rfl).1
  rw [map_id, ← k' _ (h c), ← sat_eq_vs_sc b, ← sat_eq_vs_sc b, s] at this
  exact this
end ProPGrothendieck.VirtuallySolubleAction
