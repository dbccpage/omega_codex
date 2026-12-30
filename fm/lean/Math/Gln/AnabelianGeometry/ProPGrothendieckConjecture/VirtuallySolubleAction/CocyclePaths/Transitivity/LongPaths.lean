import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Transitivity.AffineFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V U J : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Fintype J] {n : ℕ}
section
variable (N : Set (U → U)) (x : J → U) (E : Set (Pt p U → U → ℂ_[p]))
def psS (s : Pt p U → U → ℂ_[p]) : Prop := (∀ y, (s · y) ∈ BoundedCharacterFunctions p U) ∧ ∀ χ : Pt p U, Continuous χ → s χ ∈ ContinuousTwistedCocycles χ
def psM : Fa p U := fun ω => span ℂ_[p] ((· ω) '' E)
def psG (ω : Pt p U) : Prop := ∀ c ∈ ContinuousTwistedCocycles ω, (∀ α : J → Pt p U → ℂ_[p], (∀ j, α j ∈ BoundedCharacterFunctions p U) → (∀ ψ : Pt p U, Continuous ψ → ∀ u ∈ psM E ψ, (α · ψ) ⬝ᵥ (u ∘ x) = 0) → (α · ω) ⬝ᵥ (c ∘ x) = 0) → c ∈ psM E ω
def psE : Prop := (∀ s ∈ E, psS s) ∧ (fun ω : Pt p U => ⇑ω - 1) ∈ E ∧ HoldsOffThinSet fun ω => ∀ k ∈ N, ∀ c ∈ psM E ω, c ∘ k ∈ psM E ω
def genericPairCondition (I I' : Fa p U) : Prop := HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) (I χ) (I' (ψ * χ))
def psR (I : Fa p U) : Prop := sat I = I ∧ ∀ ψ : Pt p U, Continuous ψ → IsStableCocycleSubmodule N ψ (I ψ)
structure psH (τ : Fin n → Pt p U → Pt p U → End ℂ_[p] (U → ℂ_[p])) (o : U) : Prop where
  bf : BoundedFunctionRingProperties
  fv : HasFreeFiniteRankHomology p U
  f2 : HasFreeFiniteRankHomology p (U × U)
  ix : ∀ ψ : Pt p U, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = 0 → c = 0
  sz : ∀ ψ : Pt p U, Continuous ψ → ψ o ≠ 1 → ContinuousTwistedCocycles ψ ≤ psM {s | psS s} ψ
  o1 : HoldsOffThinSet fun ω : Pt p U => ω o ≠ 1
  e : ∃ σ : Fin n → J → Pt p (U × U) → U → ℂ_[p], (∀ i a y, (σ i a · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ i π ω c, τ i π ω c = ∑ a, c (x a) • σ i a (psD π ω)
  k : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ φ : Pt p U, Continuous φ → ∀ y, φ (k y) = φ y
  z : ∀ i (π ω : Pt p U), Continuous π → Continuous ω → (∀ c ∈ ContinuousTwistedCocycles π, τ i π ω c ∈ ContinuousTwistedCocycles ω) ∧ τ i π ω (⇑π - 1) = 0 ∧ (ω o = 1 → τ i π ω = 0) ∧ ∀ k ∈ N, ∀ c ∈ ContinuousTwistedCocycles π,
    τ i π ω c ∘ k ∈ span ℂ_[p] (Set.range (τ · π ω c)) ∧ τ i π ω (c ∘ k) ∈ span ℂ_[p] (Set.range (τ · π ω c))
  q : HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → ∀ C D, IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → (∀ i, ∀ c ∈ C, τ i χ (ψ * χ) c ∈ D) → HasInvariantPrimitives N ψ χ (ContinuousTwistedCocycles ψ) (TwistedCoboundaries χ) C D
  y : ∀ I I' : Fa p U, psR N I → psR N I' → genericPairCondition N I I' → I ≤ I'
  s : ∀ I : Fa p U, psR N I → genericPairCondition N I I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ
end
section
variable (τ : Fin n → Pt p U → Pt p U → End ℂ_[p] (U → ℂ_[p]))
def psP (χ : Pt p U) : ℕ → Pt p U → Set (End ℂ_[p] (U → ℂ_[p]))
  | 0 => fun ω => {P | ω = χ ∧ P = 1}
  | k + 1 => fun ω => {P | ∃ i, ∃ π ∈ FiniteOrderCharacters₂ p U, ∃ P' ∈ psP χ k π, P = τ i π ω * P'}
def psT (χ : Pt p U) (k : ℕ) (c : U → ℂ_[p]) (ω : Pt p U) : Submodule ℂ_[p] (U → ℂ_[p]) := TwistedCoboundaries ω ⊔ span ℂ_[p] {d | ∃ m ≥ k, ∃ P ∈ psP τ χ m ω, d = P c}
def psF (D : Set (Pt p U × (U → ℂ_[p]))) : Set (Pt p U → U → ℂ_[p]) := insert (fun ω : Pt p U => ⇑ω - 1) {s | ∃ i, ∃ q ∈ D, s = fun ω => τ i q.1 ω q.2}
def isAlgebraicCocyclePair (q : Pt p U × (U → ℂ_[p])) : Prop := q.1 ∈ FiniteOrderCharacters₂ p U ∧ q.2 ∈ ContinuousTwistedCocycles q.1 ∧ ∀ y, q.2 y ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range
def psC (χ : Pt p U) : Prop := ∀ c ∈ ContinuousTwistedCocycles χ, (∀ i, ∀ ω ∈ FiniteOrderCharacters₂ p U, τ i χ ω c ∈ TwistedCoboundaries ω) → c ∈ TwistedCoboundaries χ
def psO (ω : Pt p U) : Prop := ContinuousTwistedCocycles ω ≤ psM (psF τ {q | q.1 ∈ FiniteOrderCharacters₂ p U ∧ ∃ s, psS s ∧ q.2 = s q.1}) ω
end
variable {N : Set (U → U)} {x : J → U} {E E' : Set (Pt p U → U → ℂ_[p])} {τ : Fin n → Pt p U → Pt p U → End ℂ_[p] (U → ℂ_[p])} {o : U} {ω π χ : Pt p U} {g g' : Pt p V → Pt p U} {u : Pt p V → U → ℂ_[p]}
omit [IsTopologicalGroup U] in
theorem const_mem_boundedFunctions {a} (h : a ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).range) : (fun _ : Pt p U => a) ∈ BoundedCharacterFunctions p U := by
  obtain ⟨a, rfl⟩ := h
  convert smul_mem _ a (character_apply_mem_boundedFunctions (p := p) (1 : U)) using 1
  ext; simp [Algebra.smul_def]
omit [IsTopologicalGroup U] in
theorem ps_s1 : psS fun ω : Pt p U => ⇑ω - 1 := ⟨fun y => mem_boundedFunctions_congr (sub_mem (character_apply_mem_boundedFunctions (p := p) y) (character_apply_mem_boundedFunctions 1)) fun _ _ => by simp, fun χ c => mem_continuousTwistedCocycles_iff₂.2 ⟨c.sub continuous_const, fun a b => by simp [mul_sub]⟩⟩
omit [IsTopologicalGroup U] in
theorem coboundary_le_cocycle (c : Continuous ω) : TwistedCoboundaries ω ≤ ContinuousTwistedCocycles ω := (span_singleton_le_iff_mem _ _).2 (ps_s1.2 ω c)
omit [IsTopologicalGroup U] in
theorem span_sections_le_cocycles (h : ∀ s ∈ E, psS s) (c : Continuous ω) : psM E ω ≤ ContinuousTwistedCocycles ω := span_le.2 (by rintro _ ⟨s, m, rfl⟩; exact (h s m).2 ω c)
omit [IsTopologicalGroup U] [TopologicalSpace U] in
theorem mem_coboundaries_iff_of_apply_ne_one {c : U → ℂ_[p]} (h : ω o ≠ 1) : c ∈ TwistedCoboundaries ω ↔ ∀ y, c y * (ω o - 1) - c o * (ω y - 1) = 0 := mem_span_singleton.trans
  ⟨by rintro ⟨t, rfl⟩ y; simp only [Pi.smul_apply, smul_eq_mul]; ring, fun k => ⟨c o / (ω o - 1), funext fun y => by
    have := sub_ne_zero.2 h
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination -k y⟩⟩
omit [IsTopologicalGroup U] [TopologicalSpace U] [Group U] in
theorem comp_mem_of_mem_span {W : Type} {S : Set (U → ℂ_[p])} {T : Submodule ℂ_[p] (W → ℂ_[p])} {k : W → U} (h : ∀ d ∈ S, d ∘ k ∈ T) : ∀ c ∈ span ℂ_[p] S, c ∘ k ∈ T := fun _ m => (span_le (p := T.comap (LinearMap.funLeft _ _ k))).2 h m
variable (H : psH N x τ o)
include H
theorem comp_mem_cocycles_of_mem {k} (m : k ∈ N) (c : Continuous ω) {d} (h : d ∈ ContinuousTwistedCocycles ω) : d ∘ k ∈ ContinuousTwistedCocycles ω := mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 h).1.comp (H.k k m).1, fun a b => by simp [(H.k k m).2.1, (mem_continuousTwistedCocycles_iff₂.1 h).2, (H.k k m).2.2 ω c]⟩
theorem mem_of_comp_mem_map_funLeft {S : Submodule ℂ_[p] (U → ℂ_[p])} (l : S ≤ ContinuousTwistedCocycles ω) {c} (m : c ∈ ContinuousTwistedCocycles ω) : c ∘ x ∈ S.map (LinearMap.funLeft _ _ x) → c ∈ S := fun ⟨d, a, b⟩ =>
  sub_eq_zero.1 (H.ix ω _ (sub_mem (l a) m) (sub_eq_zero.2 b)) ▸ a
theorem cocycle_mem_of_generic_mem {R} (d : psN R) (b : ∀ y, (u · y) ∈ span ℂ_[p] (BoundedCharacterFunctions p V : Set (Pt p V → ℂ_[p]))) {S : Submodule ℂ_[p] (U → ℂ_[p])} (l : S ≤ ContinuousTwistedCocycles ω) (h : ∀ Ψ : Pt p V, Continuous Ψ → R Ψ → u Ψ ∈ S)
    {Ψ : Pt p V} (c : Continuous Ψ) (z : u Ψ ∈ ContinuousTwistedCocycles ω) : u Ψ ∈ S := mem_of_comp_mem_map_funLeft H l z (by_contra fun q => by
  obtain ⟨β, a, e⟩ := ps_fn q
  have := d (∑ j, β j • (u · (x j))) (sum_mem fun j _ => smul_mem _ _ (b _)) (fun Φ c r => (Finset.sum_apply ..).trans (e _ ⟨_, h Φ c r, rfl⟩)) Ψ c
  rw [Finset.sum_apply] at this
  exact one_ne_zero (a.symm.trans this))
theorem step_apply_mem_of_mul_bounded_mem (fv : HasFreeFiniteRankHomology p V) (a : psA g) (a' : psA g') (T : AddSubmonoid (Pt p V → ℂ_[p])) (t : ∀ f ∈ T, ∀ φ ∈ BoundedCharacterFunctions p V, f * φ ∈ T) (b : ∀ y, (u · y) ∈ T) (i y) : (fun Ψ => τ i (g Ψ) (g' Ψ) (u Ψ) y) ∈ T := by
  obtain ⟨σ, s, e⟩ := H.e
  have := H.fv.1
  convert sum_mem (t := Finset.univ) fun j _ => t _ (b (x j)) _ (affineCharMap_comp_mem_bounded fv (affineCharMap_div a a') (s i j y)) using 1
  ext; simp [e]
theorem ps_t1 (fv : HasFreeFiniteRankHomology p V) (a : psA g) (a' : psA g') (b : ∀ y, (u · y) ∈ BoundedCharacterFunctions p V) (i y) : (fun Ψ => τ i (g Ψ) (g' Ψ) (u Ψ) y) ∈ BoundedCharacterFunctions p V := step_apply_mem_of_mul_bounded_mem H fv a a' (BoundedCharacterFunctions p V).toAddSubmonoid (fun _ a _ => mul_mem_boundedFunctions a) b i y
theorem ps_g (h : ∀ s ∈ E, psS s) : HoldsOffThinSet (psG x E) := by
  have := ps_dom H.fv
  have := (boundedRingNoetherianFactorial_holds p U H.fv).1
  obtain ⟨d, d0, k⟩ := ps_ann (C := ℂ_[p]) {a : J → Br p U | ∃ s ∈ E, ∀ Ψ, vl Ψ ∘ a = s Ψ.1 ∘ x}
  refine Th_iff_exists_ne_zero_function.2 ⟨d, d0, fun Ψ o c m q => mem_of_comp_mem_map_funLeft H (span_sections_le_cocycles h Ψ.2) m (span_le.2 (by rintro _ ⟨a, ⟨s, b, e⟩, rfl⟩; exact ⟨_, subset_span ⟨s, b, rfl⟩, (e Ψ).symm⟩) (k _ o _ fun α l => ?_))⟩
  choose φ φ1 φ2 using fun j => exists_boundedFunction_eq_value (α j)
  rw [← show (φ · Ψ.1) = vl Ψ ∘ α from funext fun j => φ2 j Ψ]
  refine q φ φ1 fun ψ c => (span_le (p := LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] (φ · ψ) ∘ₗ LinearMap.funLeft _ _ x))).2 ?_
  rintro _ ⟨s, b, rfl⟩
  rw [show (φ · ψ) = vl ⟨ψ, c⟩ ∘ α from funext fun j => φ2 j ⟨ψ, c⟩]
  exact ((vl ⟨ψ, c⟩).map_dotProduct α fun j => bq ((h s b).1 (x j))).symm.trans (by rw [l _ ⟨s, b, fun _ => rfl⟩, map_zero])
theorem ps_ext (fv : HasFreeFiniteRankHomology p V) (a : psA g) (b : ∀ y, (u · y) ∈ BoundedCharacterFunctions p V) {R} (r : HoldsOffThinSet R) (h : ∀ Ψ ∈ FiniteOrderCharacters₂ p V, R Ψ → u Ψ ∈ psM E (g Ψ)) {Ψ : Pt p V} (c : Continuous Ψ) (z : u Ψ ∈ ContinuousTwistedCocycles (g Ψ)) (G : psG x E (g Ψ)) :
    u Ψ ∈ psM E (g Ψ) := G _ z fun α m k => by
  have := H.fv.1
  have := ps_dn fv H.bf r (sum_mem (t := Finset.univ) fun j _ => mul_mem_boundedFunctions (affineCharMap_comp_mem_bounded fv a (m j)) (b (x j))) (fun Φ d q => (Finset.sum_apply ..).trans (k _ ((continuous_and_mem_Ch_of_affineFamily a).1 d.continuous) _ (h Φ d q))) Ψ c
  rwa [Finset.sum_apply] at this
theorem ps_sat (e : psE N E) : HoldsOffThinSet fun ω => sat (psM E) ω = psM E ω := holdsOffThinSubset_mono (ps_g H e.1) fun ω _ c G => le_antisymm
  (sup_le ((span_singleton_le_iff_mem _ _).2 (subset_span ⟨_, e.2.1, rfl⟩)) (span_le.2 (by rintro _ ⟨s, a, b, d, rfl⟩; exact ps_ext H H.fv affineCharMap_id a d (fun _ _ => id) c (b ω c) G)))
  (le_sup_of_le_right (span_mono (by rintro _ ⟨s, m, rfl⟩; exact ⟨s, (e.1 s m).1, (e.1 s m).2, Th_of_forall_continuous fun _ _ => subset_span ⟨s, m, rfl⟩, rfl⟩)))
theorem ps_r (e : psE N E) : psR N (sat (psM E)) := by
  have := ps_dom H.fv
  have k : ∀ M M' : Fa p U, HoldsOffThinSet (fun ω => M ω = M' ω) → sat M ≤ sat M' := fun M M' h ω => sup_le_sup_left (span_mono (by rintro _ ⟨s, a, b, d, f⟩; exact ⟨s, a, b, holdsOffThinSubset_mono (Th_and_of_isDomain h d) fun _ _ _ o => o.1 ▸ o.2, f⟩)) _
  refine ⟨(k _ _ (ps_sat H e)).antisymm (k _ _ (holdsOffThinSubset_mono (ps_sat H e) fun _ _ _ => .symm)), fun ψ c => ⟨le_sup_left, sup_le (coboundary_le_cocycle c) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b ψ c)), fun k m c' m' =>
    (sup_le (fun d a => ?_) (span_le.2 ?_) : sat (psM E) ψ ≤ Submodule.comap (LinearMap.funLeft _ _ k) (sat (psM E) ψ)) m'⟩⟩
  · exact mem_sup_left (((comp_eq_self_of_mem_bc ((H.k k m).2.2 ψ c) a).symm ▸ a : d ∘ k ∈ _))
  rintro _ ⟨s, a, b, d, rfl⟩
  exact mem_sup_right (subset_span ⟨(s · ∘ k), fun y => a (k y), fun χ c => comp_mem_cocycles_of_mem H m c (b χ c), holdsOffThinSubset_mono (Th_and_of_isDomain e.2.2 d) fun _ _ _ o => o.1 k m _ o.2, rfl⟩)
theorem ps_q (e : psE N E) (e' : psE N E') (h : ∀ s ∈ E, ∀ i, ∀ π ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, τ i π ω (s π) ∈ psM E' ω) : genericPairCondition N (sat (psM E)) (sat (psM E')) := by
  have := ps_dom H.fv
  have := ps_dom H.f2
  have := H.fv.1
  have a := affineCharMap_comp (p := p) (.inr U U) (.prodMk_right 1)
  have a' := affineCharMap_mul (affineCharMap_comp (p := p) (.inl U U) (.prodMk_left 1)) a
  have s : ∀ ψ : Pt p U, Continuous ψ → Continuous ((1 : Pt p U).coprod ψ) := fun ψ c => continuous_const.mul c.snd'
  refine holdsOffThinSubset_mono (Th_and_of_isDomain H.q (Th_and_of_isDomain (holdsOffThinSet_comp_of_exists_lift H.f2 a (fun ψ c => ⟨_, s ψ c, by simp⟩) (ps_sat H e)) (holdsOffThinSet_comp_of_exists_lift H.f2 a' (fun ψ c => ⟨_, s ψ c, by simp⟩) (Th_and_of_isDomain (ps_sat H e') (ps_g H e'.1))))) ?_
  rintro Ψ - c ⟨q, b, d, G⟩ _ _ rfl rfl
  have c1 := (continuous_and_mem_Ch_of_affineFamily a).1 c
  have c2 := (continuous_and_mem_Ch_of_affineFamily a').1 c
  refine q _ _ rfl rfl _ _ ((ps_r H e).2 _ c1) ((ps_r H e').2 _ c2) fun i => ?_
  rw [b, d]
  refine fun c' m' => (span_le (p := Submodule.comap (τ i _ _) (psM E' _))).2 ?_ m'
  rintro _ ⟨s, m, rfl⟩
  exact ps_ext H H.f2 a' (ps_t1 H H.f2 a a' (fun y => affineCharMap_comp_mem_bounded H.f2 a ((e.1 s m).1 y)) i) (Th_of_forall_continuous fun _ _ => trivial) (fun Φ k _ => h s m i _ ((continuous_and_mem_Ch_of_affineFamily a).2 k) _ ((continuous_and_mem_Ch_of_affineFamily a').2 k)) c
    ((H.z i _ _ c1 c2).1 _ ((e.1 s m).2 _ c1)) G
theorem ps_y (e : psE N E) (e' : psE N E') (h : ∀ s ∈ E, ∀ i, ∀ π ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, τ i π ω (s π) ∈ psM E' ω) : HoldsOffThinSet fun ω => psM E ω ≤ psM E' ω :=
  have := ps_dom H.fv
  holdsOffThinSubset_mono (Th_and_of_isDomain (ps_sat H e) (ps_sat H e')) fun ω _ _ o => o.1 ▸ o.2 ▸ H.y _ _ (ps_r H e) (ps_r H e') (ps_q H e e' h) ω
variable {c : U → ℂ_[p]}
theorem isAlgebraicCocyclePair_of_finiteOrder {s} (h : psS s) (m : π ∈ FiniteOrderCharacters₂ p U) : isAlgebraicCocyclePair (π, s π) := ⟨m, h.2 π m.continuous, fun y => apply_mem_range_padicAlgCl H.fv (h.1 y) m⟩
theorem ps_fs {q} (h : isAlgebraicCocyclePair q) (i) : psS fun ω => τ i q.1 ω q.2 := ⟨ps_t1 (u := fun _ => q.2) H H.fv (affineCharMap_const h.1) affineCharMap_id (fun y => const_mem_boundedFunctions (h.2.2 y)) i, fun ω c => (H.z i _ ω h.1.continuous c).1 _ h.2.1⟩
theorem ps_f {D} (h : ∀ q ∈ D, isAlgebraicCocyclePair q) : psE N (psF τ D) := by
  refine ⟨by rintro _ (rfl | ⟨i, q, m, rfl⟩); exacts [ps_s1, ps_fs H (h q m) i], .inl rfl, Th_of_forall_continuous fun ω c k m => comp_mem_of_mem_span ?_⟩
  rintro _ ⟨_, rfl | ⟨i, q, a, rfl⟩, rfl⟩
  · exact subset_span ⟨_, .inl rfl, (comp_eq_self_of_mem_bc ((H.k k m).2.2 ω c) (sub_one_mem_coboundaries₂ ω)).symm⟩
  exact span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, .inr ⟨j, q, a, rfl⟩, rfl⟩) ((H.z i _ ω (h q a).1.continuous c).2.2.2 k m _ (h q a).2.1).1
theorem isAlgebraicCocyclePair_of_longPath (h : c ∈ ContinuousTwistedCocycles χ) : ∀ (m) (ω : Pt p U), Continuous ω → ∀ P ∈ psP τ χ m ω, P c ∈ ContinuousTwistedCocycles ω
  | 0, _, _, _, ⟨rfl, rfl⟩ => h
  | m + 1, ω, d, _, ⟨i, π, a, P, b, rfl⟩ => (H.z i π ω a.continuous d).1 _ (isAlgebraicCocyclePair_of_longPath h m π a.continuous P b)
theorem longPath_aux (h : isAlgebraicCocyclePair (χ, c)) : ∀ m, ∀ ω ∈ FiniteOrderCharacters₂ p U, ∀ P ∈ psP τ χ m ω, isAlgebraicCocyclePair (ω, P c)
  | 0, _, _, _, ⟨rfl, rfl⟩ => h
  | m + 1, _, d, _, ⟨i, π, a, P, b, rfl⟩ => isAlgebraicCocyclePair_of_finiteOrder H (ps_fs H (longPath_aux h m π a P b) i) d
theorem path_span_le_cocycles (h : c ∈ ContinuousTwistedCocycles χ) (d : Continuous ω) (k) : psT τ χ k c ω ≤ ContinuousTwistedCocycles ω := sup_le (coboundary_le_cocycle d) (span_le.2 (by rintro _ ⟨m, -, P, a, rfl⟩; exact isAlgebraicCocyclePair_of_longPath H h m ω d P a))
theorem ps_sk {s : Pt p U → U → ℂ_[p]} (h : psS s) {k} (m : k ∈ N) : psS (s · ∘ k) := ⟨fun y => h.1 (k y), fun χ c => comp_mem_cocycles_of_mem H m c (h.2 χ c)⟩
theorem ps_o : HoldsOffThinSet (psO τ) := by
  have := ps_dom H.fv
  refine holdsOffThinSubset_mono (Th_and_of_isDomain H.o1 (ps_y H (E := {s | psS s}) ⟨fun _ => id, ps_s1, Th_of_forall_continuous fun ω _ k m => comp_mem_of_mem_span ?_⟩
    (ps_f H (D := {q | q.1 ∈ FiniteOrderCharacters₂ p U ∧ ∃ s, psS s ∧ q.2 = s q.1}) ?_) fun s h i π a ω _ => subset_span ⟨_, .inr ⟨i, (π, s π), ⟨a, s, h, rfl⟩, rfl⟩, rfl⟩)) fun ω _ d h => (H.sz ω d h.1).trans h.2
  · rintro _ ⟨s, h, rfl⟩
    exact subset_span ⟨_, ps_sk H h m, rfl⟩
  rintro ⟨π, _⟩ ⟨a, s, h, rfl : _ = s π⟩
  exact isAlgebraicCocyclePair_of_finiteOrder H h a
theorem ps_b0 (a : Continuous π) (d : Continuous ω) (i) (h : c ∈ TwistedCoboundaries π) : τ i π ω c = 0 := by
  obtain ⟨t, rfl⟩ := mem_bc_iff_smul.1 h
  rw [map_smul, (H.z i π ω a d).2.1, smul_zero]
theorem ps_st {k} (h : c ∈ ContinuousTwistedCocycles χ) (t : HoldsOffThinSet fun π => π ∈ FiniteOrderCharacters₂ p U → ContinuousTwistedCocycles π ≤ psT τ χ k c π) (a : ω ∈ FiniteOrderCharacters₂ p U) (r : psO τ ω) : ContinuousTwistedCocycles ω ≤ psT τ χ (k + 1) c ω := r.trans (span_le.2 (by
  rintro _ ⟨_, rfl | ⟨i, ⟨π, _⟩, ⟨b, s, d, rfl : _ = s π⟩, rfl⟩, rfl⟩
  · exact mem_sup_left (sub_one_mem_coboundaries₂ ω)
  refine cocycle_mem_of_generic_mem H (u := fun π => τ i π ω (s π)) (not_thin_finiteOrder_and_of_holdsOffThinSet H.fv H.bf t) (fun y => subset_span (ps_t1 H H.fv affineCharMap_id (affineCharMap_const a) d.1 i y)) (path_span_le_cocycles H h a.continuous _) (fun π e f => ?_) b.continuous
    ((H.z i π ω b.continuous a.continuous).1 _ (d.2 π b.continuous))
  refine (sup_le (fun u m => ?_) (span_le.2 ?_) : psT τ χ k c π ≤ Submodule.comap (τ i π ω) (psT τ χ (k + 1) c ω)) (f.2 f.1 (d.2 π e))
  · exact Submodule.mem_comap.2 (by rw [ps_b0 H e a.continuous i m]; exact zero_mem _)
  rintro _ ⟨m, l, P, q, rfl⟩
  exact mem_sup_right (subset_span ⟨m + 1, Nat.succ_le_succ l, _, ⟨i, π, f.1, P, q, rfl⟩, rfl⟩)))
theorem mul_sub_one_sub_mul_sub_one_mem_bounded {u : Pt p U → U → ℂ_[p]} {g : Pt p U → Pt p U} (a : psA g) (b : ∀ y, (u · y) ∈ BoundedCharacterFunctions p U) (y) : (fun Ψ => u Ψ y * (g Ψ o - 1) - u Ψ o * (g Ψ y - 1)) ∈ BoundedCharacterFunctions p U :=
  have := H.fv.1
  sub_mem (mul_mem_boundedFunctions (b y) (affineCharMap_comp_mem_bounded H.fv a (ps_s1.1 o))) (mul_mem_boundedFunctions (b o) (affineCharMap_comp_mem_bounded H.fv a (ps_s1.1 y)))
theorem ps_c : HoldsOffThinSet (psC τ) := by
  have := ps_dom H.fv
  have := (boundedRingNoetherianFactorial_holds p U H.fv).1
  have := H.fv.1
  obtain ⟨σ, s, e⟩ := H.e
  let W : Submodule (Br p U) (J → Br p U) := ⟨⟨⟨{a | ∃ s, psS s ∧ ∀ Ψ, vl Ψ ∘ a = s Ψ.1 ∘ x}, fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s + t, ⟨fun y => add_mem (a.1 y) (c.1 y), fun χ k => add_mem (a.2 χ k) (c.2 χ k)⟩,
    fun Ψ => funext fun j => (map_add ..).trans (congrArg₂ (· + ·) (congrFun (b Ψ) j) (congrFun (d Ψ) j))⟩⟩, 0, ⟨fun _ => zero_mem _, fun _ _ => zero_mem _⟩, fun Ψ => funext fun _ => map_zero _⟩, fun f _ ⟨t, c, d⟩ =>
    let ⟨φ, a, b⟩ := exists_boundedFunction_eq_value f
    ⟨fun ψ => φ ψ • t ψ, ⟨fun y => mul_mem_boundedFunctions a (c.1 y), fun χ k => smul_mem _ _ (c.2 χ k)⟩, fun Ψ => funext fun j => (map_mul ..).trans (congrArg₂ (· * ·) (b Ψ).symm (congrFun (d Ψ) j))⟩⟩
  let m := fun (r : Fin n × FiniteOrderCharacters₂ p U × U) (j : J) => bq (mul_sub_one_sub_mul_sub_one_mem_bounded H (affineCharMap_const r.2.1.2) (fun y => affineCharMap_comp_mem_bounded H.fv (affineCharMap_div affineCharMap_id (affineCharMap_const r.2.1.2)) (s r.1 j y)) r.2.2)
  have mk : ∀ (Ψ : ContinuousCharacterPoint p U) r (c : U → ℂ_[p]), (vl Ψ ∘ m r) ⬝ᵥ (c ∘ x) = τ r.1 Ψ.1 r.2.1 c r.2.2 * (r.2.1.1 o - 1) - τ r.1 Ψ.1 r.2.1 c o * (r.2.1.1 r.2.2 - 1) := fun Ψ r c => by
    simp only [e, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => show (_ * _ - _ * _) * c (x j) = c (x j) * _ * _ - c (x j) * _ * _ by ring
  have : Module.Finite (Br p U) W := Module.Finite.iff_fg.2 (IsNoetherian.noetherian W)
  obtain ⟨d, d0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) W (LinearMap.pi fun r => dotProductBilin (Br p U) (Br p U) (m r))
  let K : Fa p U := fun π => ContinuousTwistedCocycles π ⊓ ⨅ i, ⨅ ω : FiniteOrderCharacters₂ p U, (TwistedCoboundaries ω.1).comap (τ i π ω)
  have mK : ∀ π c, c ∈ K π ↔ c ∈ ContinuousTwistedCocycles π ∧ ∀ i, ∀ ω ∈ FiniteOrderCharacters₂ p U, τ i π ω c ∈ TwistedCoboundaries ω := fun π c => by simp [K]
  let E := {s | psS s ∧ ∀ π : Pt p U, Continuous π → s π ∈ K π}
  have l : ∀ π : Pt p U, Continuous π → psM E π ≤ K π := fun π a => span_le.2 (by rintro _ ⟨s, h, rfl⟩; exact h.2 π a)
  have t : HoldsOffThinSet fun π => K π ≤ psM E π := holdsOffThinSubset_mono (Th_and_of_isDomain H.o1 ((Th_iff_exists_ne_zero_function (R := fun π => ∀ a, vl ⟨π, a⟩ d ≠ 0)).2 ⟨d, d0, fun Ψ h _ => h⟩)) fun π _ a h c b => mem_of_comp_mem_map_funLeft H ((l π a).trans inf_le_left) b.1 (by
    refine span_le.2 ?_ ((k _ (h.2 a) (LinearMap.pi fun r => dotProductBilin ℂ_[p] ℂ_[p] (vl ⟨π, a⟩ ∘ m r)) fun s _ => funext fun r => ((vl _).map_dotProduct _ s).symm).ge ⟨?_, funext fun r => (mk ⟨π, a⟩ r c).trans ?_⟩)
    · rintro _ ⟨w, ⟨⟨s, s1, s2⟩, z⟩, rfl⟩
      refine ⟨s π, subset_span ⟨s, ⟨s1, fun ψ q => (mK _ _).2 ⟨s1.2 ψ q, fun i ω r => (em (ω o = 1)).elim (fun f => by rw [(H.z i ψ ω q r.continuous).2.2.1 f]; exact zero_mem _) fun f => (mem_coboundaries_iff_of_apply_ne_one f).2 fun y => ?_⟩⟩, rfl⟩, (s2 ⟨π, a⟩).symm⟩
      rw [← mk ⟨ψ, q⟩ (i, ⟨ω, r⟩, y), ← s2 ⟨ψ, q⟩, ← RingHom.map_dotProduct]
      exact (congrArg _ (congrFun z _)).trans (map_zero _)
    · refine (span_le (p := Submodule.comap (LinearMap.funLeft _ _ x) (vs (vl ⟨π, a⟩) W))).2 ?_ (H.sz π a h.1 b.1)
      rintro _ ⟨s, q, rfl⟩
      exact comp_mem_valueSpan (vl ⟨π, a⟩) (W := W) (s := fun j => bq (q.1 (x j))) ⟨s, q, fun _ => rfl⟩
    obtain ⟨t, f⟩ := mem_bc_iff_smul.1 (((mK _ _).1 b).2 r.1 _ r.2.1.2)
    rw [← f]
    show t * (_ - 1) * _ - t * (_ - 1) * _ = 0
    ring)
  refine holdsOffThinSubset_mono (Th_and_of_isDomain t (ps_y H (E := E) (E' := psF τ ∅) ⟨fun _ => And.left, ⟨ps_s1, fun π a => (mK _ _).2 ⟨ps_s1.2 π a, fun i ω r => by rw [(H.z i π ω a r.continuous).2.1]; exact zero_mem _⟩⟩,
    holdsOffThinSubset_mono t fun π _ a h k m c b => h ?_⟩ (ps_f H (by simp)) fun s h i π a ω r => span_mono (by rintro _ rfl; exact ⟨_, .inl rfl, rfl⟩) (((mK _ _).1 (h.2 π a.continuous)).2 i ω r)))
    fun π _ a h c b q => span_le.2 (by rintro _ ⟨_, rfl | ⟨_, _, ⟨⟩, _⟩, rfl⟩; exact sub_one_mem_coboundaries₂ π) (h.2 (h.1 ((mK _ _).2 ⟨b, q⟩)))
  obtain ⟨b, q⟩ := (mK _ _).1 (l π a b)
  exact (mK _ _).2 ⟨comp_mem_cocycles_of_mem H m a b, fun i ω r => span_le.2 (by rintro _ ⟨j, rfl⟩; exact q j ω r) ((H.z i π ω a r.continuous).2.2.2 k m c b).2⟩
theorem ps_1 (h : isAlgebraicCocyclePair (χ, c)) (b : c ∉ TwistedCoboundaries χ) (r : psC τ χ) : HoldsOffThinSet fun π => π ∈ FiniteOrderCharacters₂ p U → ContinuousTwistedCocycles π ≤ psT τ χ 1 c π := by
  have := ps_dom H.fv
  have e := ps_f H (D := {q | q.1 ∈ FiniteOrderCharacters₂ p U ∧ ∃ m, ∃ P ∈ psP τ χ m q.1, q.2 = P c}) (by rintro ⟨π, _⟩ ⟨a, m, P, d, rfl : _ = P c⟩; exact longPath_aux H h m π a P d)
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (ps_sat H e) ((H.s _ (ps_r H e) (ps_q H e e ?_)).resolve_left fun t => b (r c h.2.1 fun i ω a => ?_))) fun π _ _ f _ => (f.2.symm.trans f.1).le.trans (span_le.2 ?_)
  · rintro _ (rfl | ⟨j, ⟨π', _⟩, ⟨a, m, P, d, rfl : _ = P c⟩, rfl⟩) i π u ω v
    · rw [(H.z i π ω u.continuous v.continuous).2.1]; exact zero_mem _
    exact subset_span ⟨_, .inr ⟨i, (π, _), ⟨u, m + 1, _, ⟨j, π', a, P, d, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · by_cases f : ω o = 1
    · rw [(H.z i χ ω h.1.continuous a.continuous).2.2.1 f]; exact zero_mem _
    exact (mem_coboundaries_iff_of_apply_ne_one f).2 fun y => ps_dn H.fv H.bf (Th_and_of_isDomain H.o1 (Th_and_of_isDomain (ps_sat H e) t)) (mul_sub_one_sub_mul_sub_one_mem_bounded H affineCharMap_id (ps_fs H h i).1 y)
      (fun ψ _ q => (mem_coboundaries_iff_of_apply_ne_one q.1).1 ((q.2.1.symm.trans q.2.2).le (subset_span ⟨_, .inr ⟨i, (χ, c), ⟨h.1, 0, 1, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩)) y) ω a.continuous
  rintro _ ⟨_, rfl | ⟨j, ⟨π', _⟩, ⟨a, m, P, d, rfl : _ = P c⟩, rfl⟩, rfl⟩
  · exact mem_sup_left (sub_one_mem_coboundaries₂ π)
  exact mem_sup_right (subset_span ⟨m + 1, m.succ_pos, _, ⟨j, π', a, P, d, rfl⟩, rfl⟩)
theorem ps_all : ∃ R : Pt p U → Prop, HoldsOffThinSet R ∧ ∀ χ ∈ FiniteOrderCharacters₂ p U, ∀ ω ∈ FiniteOrderCharacters₂ p U, R χ → R ω → ∀ c ∈ ContinuousTwistedCocycles χ, c ∉ TwistedCoboundaries χ → ContinuousTwistedCocycles ω ≤ psT τ χ 3 c ω := by
  have := ps_dom H.fv
  refine ⟨_, Th_and_of_isDomain H.o1 (Th_and_of_isDomain (ps_c H) (ps_o H)), fun χ a ω a' r r' c z b => (H.sz ω a'.continuous r'.1).trans (span_le.2 ?_)⟩
  rintro _ ⟨s, h, rfl⟩
  refine mem_of_comp_mem_map_funLeft H (path_span_le_cocycles H z a'.continuous 3) (h.2 ω a'.continuous) (by_contra fun q => ?_)
  obtain ⟨β, β1, β2⟩ := ps_fn q
  obtain ⟨l, μ, g, e⟩ := mem_span_set'.1 (H.sz χ a.continuous r.1 z)
  have g1 : ∀ i, isAlgebraicCocyclePair (χ, (g i).1) := fun i => let ⟨_, u, v⟩ := (g i).2; v ▸ isAlgebraicCocyclePair_of_finiteOrder H u a
  obtain ⟨y, f⟩ := not_forall.1 (mt (mem_coboundaries_iff_of_apply_ne_one r.1).2 b)
  have al := fun {ψ} (u : ψ ∈ FiniteOrderCharacters₂ p U) y => (isAlgebraicCocyclePair_of_finiteOrder H ps_s1 u).2.2 y
  have k : ∀ μ : Fin l → ℂ_[p], μ ⬝ᵥ (fun i => (g i).1 y * (χ o - 1) - (g i).1 o * (χ y - 1)) = (∑ i, μ i • (g i).1) y * (χ o - 1) - (∑ i, μ i • (g i).1) o * (χ y - 1) := fun μ => by
    simp only [dotProduct, Finset.sum_apply, Finset.sum_mul, ← Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc]
  have k' : ∀ (μ : Fin l → ℂ_[p]) (β : J → ℂ_[p]) (P : End ℂ_[p] (U → ℂ_[p])), ∑ i, μ i * β ⬝ᵥ (P (g i).1 ∘ x) = β ⬝ᵥ (P (∑ i, μ i • (g i).1) ∘ x) := fun μ β P => by
    have := map_sum (dotProductBilin ℂ_[p] ℂ_[p] β ∘ₗ LinearMap.funLeft _ _ x ∘ₗ P) (fun i => μ i • (g i).1) Finset.univ
    simp only [map_smul] at this
    exact this.symm
  obtain ⟨μ', β', m1, m2, m3, m4⟩ := exists_dotProduct_transfer_algebraMap_range (PadicAlgCl p) ((c y * (χ o - 1) - c o * (χ y - 1))⁻¹ • μ) β
  have z' : isAlgebraicCocyclePair (χ, ∑ i, μ' i • (g i).1) := ⟨a, show ∑ i, μ' i • (g i).1 ∈ ContinuousTwistedCocycles χ from sum_mem fun i _ => smul_mem _ _ (g1 i).2.1, fun y => show (∑ i, μ' i • (g i).1) y ∈ _ by rw [Finset.sum_apply]; exact sum_mem fun i _ => mul_mem (m1 i) ((g1 i).2.2 y)⟩
  have b' : ∑ i, μ' i • (g i).1 ∉ TwistedCoboundaries χ := fun u => one_ne_zero ((m3 (fun i => (g i).1 y * (χ o - 1) - (g i).1 o * (χ y - 1)) (fun i => sub_mem (mul_mem ((g1 i).2.2 y) (al a o)) (mul_mem ((g1 i).2.2 o) (al a y))) (by
    rw [smul_dotProduct, k, e, smul_eq_mul, inv_mul_cancel₀ f])).symm.trans ((k μ').trans ((mem_coboundaries_iff_of_apply_ne_one r.1).1 u y)))
  have t := ps_st H z'.2.1 (holdsOffThinSubset_mono (ps_o H) fun π _ _ u v => ps_st H z'.2.1 (ps_1 H z' b' r.2.1) v u) a' r'.2.2 (h.2 ω a'.continuous)
  refine one_ne_zero ((Nat.cast_one.symm.trans (m4 _ 1 (fun j => (isAlgebraicCocyclePair_of_finiteOrder H h a').2.2 (x j)) (β1.trans Nat.cast_one.symm)).symm).trans
    ((sup_le ((span_singleton_le_iff_mem _ _).2 ?_) (span_le.2 ?_) : _ ≤ LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] β' ∘ₗ LinearMap.funLeft _ _ x)) t))
  · exact (m4 _ 0 (fun j => al a' (x j)) ((β2 _ ⟨_, mem_sup_left (sub_one_mem_coboundaries₂ ω), rfl⟩).trans Nat.cast_zero.symm)).trans Nat.cast_zero
  rintro _ ⟨m, u, P, v, rfl⟩
  refine (k' μ' β' P).symm.trans (m2 _ (fun i j => (longPath_aux H (g1 i) m ω a' P v).2.2 (x j)) ?_)
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, k', e]
  rw [β2 (P c ∘ x) ⟨_, mem_sup_right (subset_span ⟨m, u, P, v, rfl⟩), rfl⟩, mul_zero]
end ProPGrothendieck.VirtuallySolubleAction
