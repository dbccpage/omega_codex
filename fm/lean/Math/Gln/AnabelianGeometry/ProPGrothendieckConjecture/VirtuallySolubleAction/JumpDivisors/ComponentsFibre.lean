import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.SplittingRotation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.CommonKernel

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule MonoidHom Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V J I : Type} [Group V] [Fintype J] {N N₀ : Set (V → V)} {ψ χ : Pt p V} {Y A C A' C' : Fa p V} {x : J → V} {φ : Pt p (V × V) → ℂ_[p]} {σ : I → J → J → Pt p (V × V) → V → ℂ_[p]}
  {R R' : Pt p (V × V) → Prop}
abbrev jl (Ψ : Pt p (V × V)) : Pt p V := Ψ.comp (inl _ _)
abbrev jr (Ψ : Pt p (V × V)) : Pt p V := Ψ.comp (inr _ _)
abbrev fibreOverFirstCharacter (ψ : Pt p V) : Set (Pt p (V × V)) := {Ψ | Ψ.comp (.inl _ _) = ψ}
variable (x) in
def jm (s : J → J → V → ℂ_[p]) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) →ₗ[ℂ_[p]] V → ℂ_[p] := ∑ a, ∑ b, (LinearMap.proj (x a) : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).smulRight ((LinearMap.proj (x b) : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).smulRight (s a b))
omit [Group V] in
theorem jm_apply₂ (s v c) : jm (p := p) x s v c = ∑ a, ∑ b, (v (x a) * c (x b)) • s a b := by simp only [jm, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_smul]
omit [Group V] in
theorem jw_jm (θ y y' s v c) : jw θ y y' (jm (p := p) x s v c) = (fun a => ∑ b, c (x b) * jw θ y y' (s a b)) ⬝ᵥ (v ∘ x) := by
  simp only [jm_apply₂, map_sum, map_smul, smul_eq_mul, dotProduct, Finset.sum_mul, Function.comp]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
variable [TopologicalSpace V]
theorem continuous_jl_jr_mul {Ψ : Pt p (V × V)} (c : Continuous Ψ) : Continuous (jl Ψ) ∧ Continuous (jr Ψ) ∧ Continuous (jl Ψ * jr Ψ) := ⟨c.comp (.prodMk_left 1), c.comp (.prodMk_right 1), (c.comp (.prodMk_left 1)).mul (c.comp (.prodMk_right 1))⟩
variable (x N Y φ σ) in
def jQ : Prop := φ ∈ BoundedCharacterFunctions p _ ∧ (∀ j a b y, (σ j a b · y) ∈ BoundedCharacterFunctions p _) ∧ ∀ Ψ : Pt p (V × V), Continuous Ψ → φ Ψ ≠ 0 → ∀ A C, IsStableCocycleSubmodule N (jl Ψ) A → IsStableCocycleSubmodule N (jr Ψ) C → C ≤ Y (jr Ψ) →
  ((∃ S, SplitsModuloBoundaries N (jl Ψ) (jr Ψ) A C S) ↔ ∀ j, ∀ v ∈ A, ∀ c ∈ C, jm x (σ j · · Ψ) v c ∈ TwistedCoboundaries (jl Ψ * jr Ψ))
variable (x N Y) in
def jY (r : ℕ) : Prop := ∀ Φ : Pt p (V × V), Continuous Φ → jl Φ ≠ 1 → jr Φ ≠ 1 → jl Φ * jr Φ ≠ 1 → finrank ℂ_[p] (Y (jr Φ)) = r → TensorHasNoCommonConstituent N (jl Φ) (jr Φ) (Y (jr Φ)) → ∃ (n : ℕ) (σ : Fin n → _) (φ : _), φ Φ ≠ 0 ∧ jQ N Y x φ σ
theorem ti_jf_ne_zero (c : Continuous ψ) (m : φ ∈ BoundedCharacterFunctions p _) (d : Continuous χ) (n : φ (ψ.coprod χ) ≠ 0) : HoldsOffThinSubset (fibreOverFirstCharacter ψ) (φ · ≠ 0) := ⟨φ, m, ⟨_, coprod_comp_inl _ _, continuous_coprod_character c d, n⟩, fun _ _ _ => id⟩
theorem ti_jf_and (fb : fibreFunctionsProperty p V) (c : Continuous ψ) (h : HoldsOffThinSubset (fibreOverFirstCharacter ψ) R) (h' : HoldsOffThinSubset (fibreOverFirstCharacter ψ) R') : HoldsOffThinSubset (fibreOverFirstCharacter ψ) fun Ψ => R Ψ ∧ R' Ψ := by
  obtain ⟨a, m, ⟨Φ, rfl, d, n⟩, k⟩ := h
  obtain ⟨b, m', ⟨Φ', e, d', n'⟩, k'⟩ := h'
  have := mt ((fb _ _ c rfl (fun χ => a ((jl Φ).coprod χ)) (subset_span ⟨a, m, rfl⟩)).2 (fun χ => b ((jl Φ).coprod χ)) (subset_span ⟨b, m', rfl⟩))
    (not_or.2 ⟨fun o => n (coprod_unique Φ ▸ o _ (continuous_jl_jr_mul d).2.1), fun o => n' (by have := o _ (continuous_jl_jr_mul d').2.1; rwa [← show jl Φ' = jl Φ from e, coprod_unique] at this)⟩)
  push Not at this
  obtain ⟨χ, u, w⟩ := this
  exact holdsOffThinSubset_mono (ti_jf_ne_zero (φ := a * b) c (mul_mem_boundedFunctions m m') u w) fun Ψ s t o => ⟨k Ψ s t (left_ne_zero_of_mul (b := b Ψ) o), k' Ψ s t (right_ne_zero_of_mul (a := a Ψ) o)⟩
variable [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) (f' : HasFreeFiniteRankHomology p (V × V))
include f
theorem coprod_slice_mem_bf (m : φ ∈ BoundedCharacterFunctions p _) (d : χ ∈ FiniteOrderCharacters₂ p V) : (fun ψ : Pt p V => φ (ψ.coprod χ)) ∈ BoundedCharacterFunctions p V := have := f.1
  (jM_of_twisted_pullback f (τ := (·.coprod χ)) Prod.fst (ζ := χ.comp (.snd _ _)) (IsLocallyConstant.comp_continuous (g := χ) d continuous_snd) continuous_fst fun _ _ => rfl).1 φ m
theorem exists_ch_coprod_slice_ne_zero (fb : fibreFunctionsProperty p V) (m : φ ∈ BoundedCharacterFunctions p _) {Φ : Pt p (V × V)} (c : Continuous Φ) (n : φ Φ ≠ 0) : ∃ χ ∈ FiniteOrderCharacters₂ p V, (fun ψ : Pt p V => φ (ψ.coprod χ)) ∈ BoundedCharacterFunctions p V ∧ φ ((jl Φ).coprod χ) ≠ 0 := by
  by_contra! o
  exact n (coprod_unique Φ ▸ (fb _ _ (continuous_jl_jr_mul c).1 rfl (fun χ => φ ((jl Φ).coprod χ)) (subset_span ⟨φ, m, rfl⟩)).1 (fun χ d => o χ d (coprod_slice_mem_bf f m d)) _ (continuous_jl_jr_mul c).2.1)
include f'
theorem holdsOffThinSubset_fibre_of_holdsOffThinSet {R : Pt p V → Prop} (c : Continuous ψ) (h : HoldsOffThinSet R) : HoldsOffThinSubset (fibreOverFirstCharacter ψ) (fun Ψ => R (jr Ψ)) ∧ HoldsOffThinSubset (fibreOverFirstCharacter ψ) fun Ψ => R (jl Ψ * jr Ψ) := by
  obtain ⟨a, m, ⟨χ, -, d, n⟩, k⟩ := h
  exact ⟨holdsOffThinSubset_mono (ti_jf_ne_zero c (inl_inr_mul_mem_bf f f' m).2.1 d (by rwa [coprod_comp_inr])) fun _ _ t => k _ trivial (continuous_jl_jr_mul t).2.1, holdsOffThinSubset_mono (ti_jf_ne_zero (χ := inverseCharacterByInversion ψ * χ) c (inl_inr_mul_mem_bf f f' m).2.2 ((continuous_jv₂ c).mul d) (by
    rwa [coprod_comp_inr, coprod_comp_inl, ← mul_assoc, mul_comm ψ, jv_mul_self, one_mul])) fun _ _ t => k _ trivial (continuous_jl_jr_mul t).2.2⟩
theorem exists_generic_point_over_generic_point (fb : fibreFunctionsProperty p V) {S} (h : IsPrimeDivisorOfDisc S ∨ S = Set.univ) (g : IsGenericPointOf S ψ) : ∃ Φ : Pt p (V × V), IsGenericPointOf {Ψ | Ψ.comp (.inl _ _) ∈ S} Φ ∧ (∀ F ∈ BoundedCharacterFunctions p _, F Φ = 0 ↔ ∀ χ : Pt p V, Continuous χ → F (ψ.coprod χ) = 0) ∧ Gd (jl Φ) ∧ Gd (jr Φ) ∧ Gd (jl Φ * jr Φ) := by
  have c := g.2.1
  obtain ⟨Φ, e⟩ := (boundedRingNoetherianFactorial_holds p _ f').2.2.1 (⨅ χ : ContinuousCharacterPoint p V, RingHom.ker (vl ⟨ψ.coprod χ.1, continuous_coprod_character c χ.2⟩)) ⟨fun o => by simpa using Ideal.mem_iInf.1 (o.ge (mem_top (x := 1))) ⟨ψ, c⟩, fun {a b} o => by
    obtain ⟨a', u, w⟩ := exists_boundedFunction_eq_value a
    obtain ⟨b', u', w'⟩ := exists_boundedFunction_eq_value b
    simp only [Ideal.mem_iInf, RingHom.mem_ker, map_mul, ← w, ← w', Subtype.forall] at o ⊢
    exact (fb ψ _ c rfl (fun χ => a' (ψ.coprod χ)) (subset_span ⟨_, u, rfl⟩)).2 (fun χ => b' (ψ.coprod χ)) (subset_span ⟨_, u', rfl⟩) o⟩
  have k : ∀ F ∈ BoundedCharacterFunctions p _, F Φ.1 = 0 ↔ ∀ χ : Pt p V, Continuous χ → F (ψ.coprod χ) = 0 := fun F m => by simpa only [Ideal.mem_iInf, RingHom.mem_ker, vl_bq_apply, Subtype.forall] using SetLike.ext_iff.1 e (bq m)
  have s : jl Φ.1 ∈ S := by
    obtain ⟨⟨a, m, rfl⟩, -⟩ | rfl := h
    exacts [⟨(continuous_jl_jr_mul Φ.2).1, (k _ (inl_inr_mul_mem_bf f f' m).1).2 fun _ _ => by rw [coprod_comp_inl]; exact g.1.2⟩, trivial]
  have G : IsGenericPointOf {Ψ : Pt p (V × V) | Ψ.comp (.inl _ _) ∈ S} Φ.1 := ⟨s, Φ.2, fun _ ⟨a, m, ⟨Ψ, u, d, n⟩, l⟩ => l _ s Φ.2 fun o =>
    let ⟨χ, w, m', n'⟩ := exists_ch_coprod_slice_ne_zero f fb m d n; n' (eq_zero_on_of_gp g m' ((k a m).1 o χ w.continuous) _ u (continuous_jl_jr_mul d).1)⟩
  have q : ∀ χ : Pt p V, (ψ.coprod χ).comp (inl _ _) ∈ S := fun χ => by rw [coprod_comp_inl]; exact g.1
  exact ⟨Φ.1, G, k, ⟨S, h, gp_map_of_jM (τ := jl) ⟨fun _ m => (inl_inr_mul_mem_bf f f' m).1, fun _ d => (continuous_jl_jr_mul d).1⟩ G s fun χ u d => ⟨χ.coprod χ, show (χ.coprod χ).comp (inl _ _) ∈ S by rwa [coprod_comp_inl], continuous_coprod_character d d, coprod_comp_inl _ _⟩⟩,
    ⟨_, .inr rfl, gp_map_of_jM (τ := jr) ⟨fun _ m => (inl_inr_mul_mem_bf f f' m).2.1, fun _ d => (continuous_jl_jr_mul d).2.1⟩ G trivial fun χ _ d => ⟨_, q χ, continuous_coprod_character c d, coprod_comp_inr _ _⟩⟩,
    _, .inr rfl, gp_map_of_jM (τ := fun Ψ => jl Ψ * jr Ψ) ⟨fun _ m => (inl_inr_mul_mem_bf f f' m).2.2, fun _ d => (continuous_jl_jr_mul d).2.2⟩ G trivial fun χ _ d => ⟨_, q (inverseCharacterByInversion ψ * χ), continuous_coprod_character c ((continuous_jv₂ c).mul d), by
      rw [jl, jr, coprod_comp_inr, coprod_comp_inl, ← mul_assoc, mul_comm ψ, jv_mul_self, one_mul]⟩⟩
theorem jQ.b (q : jQ N Y x φ σ) (t : jS C) (j y y' a) : (fun Ψ => ∑ b, t.1 (jr Ψ) (x b) * jw ⇑(jl Ψ * jr Ψ) y y' (σ j a b Ψ)) ∈ BoundedCharacterFunctions p _ :=
  mem_boundedFunctions_congr (sum_mem fun b (_ : b ∈ Finset.univ) => mul_mem_boundedFunctions (inl_inr_mul_mem_bf f f' (t.2.1 (x b))).2.1 (sub_mem (mul_mem_boundedFunctions (inl_inr_mul_mem_bf f f' (eval_sub_one_mem_bf y')).2.2 (q.2.1 j a b y)) (mul_mem_boundedFunctions (inl_inr_mul_mem_bf f f' (eval_sub_one_mem_bf y)).2.2 (q.2.1 j a b y')))) fun _ _ => by
    rw [Finset.sum_apply]; rfl
theorem jQ.c (q : jQ N Y x φ σ) (s : sat Y = Y) (s' : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (Y ψ)) (y₀ : V) : ∃ I, splittingsReadOnRegularForms x N Y (fun Ψ => φ Ψ * ((jl Ψ * jr Ψ) y₀ - 1)) I := by
  refine ⟨Set.range fun (i : jS Y × I × V × V) a Ψ => ∑ b, i.1.1 (jr Ψ) (x b) * jw ⇑(jl Ψ * jr Ψ) i.2.2.1 i.2.2.2 (σ i.2.1 a b Ψ), mul_mem_boundedFunctions q.1 (inl_inr_mul_mem_bf f f' (eval_sub_one_mem_bf y₀)).2.2, ?_, fun ψ χ c d o => ?_⟩
  · rintro _ ⟨i, rfl⟩ a
    exact q.b f f' _ _ _ _ _
  obtain ⟨o, n⟩ := mul_ne_zero_iff.1 o
  have k := q.2.2 _ (continuous_coprod_character c d) o
  have e := (congrFun s χ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq s ψ) χ)
  simp only [jl, jr, coprod_comp_inl, coprod_comp_inr, Set.forall_mem_range, ← jw_jm] at n k ⊢
  replace n : ψ * χ ≠ 1 := fun u => n (by rw [u]; simp)
  refine ⟨n, fun A a => splitting_top_iff_exists_witness.trans ((k A _ a (s' χ d) le_rfl).trans ⟨fun h i v m => jw_eq_zero_of_mem_coboundaries (h _ v m _ (e.ge (subset_span ⟨i.1, rfl⟩))) _ _, fun h j v m => e.trans_le ((span_le (p := (TwistedCoboundaries _).comap (jm x _ v))).2 ?_)⟩)⟩
  rintro _ ⟨t, rfl⟩
  exact mem_coboundaries_of_jw_eq_zero n fun y y' => h (t, j, y, y') v m
theorem jQ.cl (q : jQ N Y x φ σ) (n : HoldsOffThinSet (φ · ≠ 0)) (a : sat A = A) (c : sat C = C) (s : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (C ψ)) (le : C ≤ Y)
    (h : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → HasInvariantPrimitives N ψ χ (A ψ) (TwistedCoboundaries χ) (C χ) (TwistedCoboundaries (ψ * χ))) {Ψ : Pt p (V × V)} (d : Continuous Ψ) (o : jl Ψ * jr Ψ ≠ 1) (j) :
    ∀ v ∈ A (jl Ψ), ∀ w ∈ C (jr Ψ), jm x (σ j · · Ψ) v w ∈ TwistedCoboundaries (jl Ψ * jr Ψ) := by
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f'
  have e := fun χ => (congrFun a χ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq a ψ) χ)
  have e' := fun χ => (congrFun c χ).symm.trans (saturation_eq_span_range_sections (fun ψ _ => coboundaries_le_of_sat_eq c ψ) χ)
  rw [e, e']
  refine bilinear_mem_of_mem_span_range _ fun u t => mem_coboundaries_of_jw_eq_zero o fun y y' => eq_zero_of_holdsOffThinSet_eq_zero (φ := fun Ψ => jw ⇑(jl Ψ * jr Ψ) y y' (jm x (σ j · · Ψ) (u.1 (jl Ψ)) (t.1 (jr Ψ))))
    (mem_boundedFunctions_congr (sum_mem fun b (_ : b ∈ Finset.univ) => mul_mem_boundedFunctions (q.b f f' t j y y' b) (inl_inr_mul_mem_bf f f' (u.2.1 (x b))).1) fun _ _ => by rw [Finset.sum_apply, jw_jm]; rfl) (holdsOffThinSubset_mono (Th_and_of_isDomain n h) fun Φ _ d k => jw_eq_zero_of_mem_coboundaries ?_ _ _) d
  exact (q.2.2 Φ d k.1 _ _ (s _ (continuous_jl_jr_mul d).1).1 (s _ (continuous_jl_jr_mul d).2.1).2 (le _)).1 (splitting_coboundaries_iff_exists_witness.1 (k.2 _ _ rfl rfl)) j _ ((e _).ge (subset_span ⟨u, rfl⟩)) _ ((e' _).ge (subset_span ⟨t, rfl⟩))
variable (fb : fibreFunctionsProperty p V) (n1 : HoldsOffThinSet fun ψ : Pt p V => ψ ≠ 1)
include fb n1
theorem jQ.lo (q : jQ N Y x φ σ) (cψ : Continuous ψ) (cχ : Continuous χ) (n : φ (ψ.coprod χ) ≠ 0) (a : sat A = A) (c : sat C = C) (a' : sat A' = A') (c' : sat C' = C')
    (s : ∀ ψ : Pt p V, Continuous ψ → (IsStableCocycleSubmodule N ψ (A ψ) ∧ IsStableCocycleSubmodule N ψ (C ψ)) ∧ (IsStableCocycleSubmodule N ψ (A' ψ) ∧ IsStableCocycleSubmodule N ψ (C' ψ)) ∧ IsStableCocycleSubmodule N ψ (Y ψ)) (le : C ≤ Y) (le' : C' ≤ Y) (u : HoldsOffThinSet fun χ => Y χ ≤ C χ ⊔ C' χ)
    (h : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → HasInvariantPrimitives N ψ χ (A ψ) (TwistedCoboundaries χ) (C χ) (TwistedCoboundaries (ψ * χ)))
    (h' : HoldsOffThinSet fun Ψ : Pt p (V × V) => ∀ ψ χ, ψ = Ψ.comp (inl _ _) → χ = Ψ.comp (inr _ _) → HasInvariantPrimitives N ψ χ (A' ψ) (TwistedCoboundaries χ) (C' χ) (TwistedCoboundaries (ψ * χ))) :
    IsStableCocycleSubmodule N ψ (A ψ ⊓ A' ψ) ∧ HoldsOffThinSubset (fibreOverFirstCharacter ψ) fun Ψ => ∀ χ, χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (A ψ ⊓ A' ψ) (Y χ) (Y χ) ⊤ := by
  obtain ⟨⟨s1, -⟩, ⟨s2, -⟩, -⟩ := s ψ cψ
  have st : IsStableCocycleSubmodule N ψ (A ψ ⊓ A' ψ) := ⟨le_inf s1.1 s2.1, inf_le_left.trans s1.2.1, fun k m v w => ⟨s1.2.2 k m v w.1, s2.2.2 k m v w.2⟩⟩
  have t : HoldsOffThinSet (φ · ≠ 0) := ⟨φ, q.1, ⟨_, trivial, continuous_coprod_character cψ cχ, n⟩, fun _ _ _ => id⟩
  refine ⟨st, holdsOffThinSubset_mono (ti_jf_and fb cψ (ti_jf_ne_zero cψ q.1 cχ n) (ti_jf_and fb cψ (holdsOffThinSubset_fibre_of_holdsOffThinSet f f' cψ u).1 (holdsOffThinSubset_fibre_of_holdsOffThinSet f f' cψ n1).2)) ?_⟩
  rintro Ψ rfl d ⟨k1, k2, k3⟩ _ rfl
  exact splitting_top_iff_exists_witness.2 ((q.2.2 Ψ d k1 _ _ st (s _ (continuous_jl_jr_mul d).2.1).2.2 le_rfl).2 fun j v m => k2.trans (sup_le (c := (TwistedCoboundaries _).comap (jm x _ v)) (q.cl f f' t a c (fun ψ c => (s ψ c).1) le h d k3 j v m.1)
    (q.cl f f' t a' c' (fun ψ c => (s ψ c).2.1) le' h' d k3 j v m.2)))
theorem exists_st_ge_ti_sq {r} (cx : jY N Y x r) (rk : HoldsOffThinSet fun χ => finrank ℂ_[p] (Y χ) = r) (s : sat Y = Y) (z : ∀ ψ : Pt p V, Continuous ψ → ψ ≠ 1 → ContinuousTwistedCocycles ψ ≤ sat ContinuousTwistedCocycles ψ) (g : IsCharacterFixingGroup p N₀) (le : N ⊆ N₀)
    (nm : ∀ g : MulAut V, ⇑g ∈ N₀ → ∀ k ∈ N, g ∘ k ∘ g.symm ∈ N) (s' : ∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N₀ ψ (Y ψ)) (c : Continuous ψ) (n : ψ ≠ 1) {Φ : Pt p (V × V)} (d : Continuous Φ)
    (k : ∀ F ∈ BoundedCharacterFunctions p _, F Φ = 0 ↔ ∀ χ : Pt p V, Continuous χ → F (ψ.coprod χ) = 0) (ft : TensorHasNoCommonConstituent N (jl Φ) (jr Φ) (Y (jr Φ))) {B} (b : IsStableCocycleSubmodule N ψ B) (h : HoldsOffThinSubset (fibreOverFirstCharacter ψ) fun Ψ => ∀ χ, χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ B (Y χ) (Y χ) ⊤) :
    ∃ A, B ≤ A ∧ IsStableCocycleSubmodule N₀ ψ A ∧ HoldsOffThinSubset (fibreOverFirstCharacter ψ) fun Ψ => ∀ χ, χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N₀ ψ χ A (Y χ) (Y χ) ⊤ := by
  obtain ⟨φ, m, o, q⟩ := splitPart_f2 f f' s z d ft
  obtain ⟨χ, u⟩ := not_forall.1 (mt (k φ m).2 o)
  refine ⟨sInf {A | B ≤ A ∧ IsStableCocycleSubmodule N₀ ψ A}, le_sInf fun _ a => a.1, ⟨le_sInf fun _ a => a.2.1, sInf_le ⟨b.2.1, (g.z c).1⟩, fun l w v a => mem_sInf.2 fun A a' => a'.2.2.2 l w v (mem_sInf.1 a A a')⟩,
    holdsOffThinSubset_mono (ti_jf_and fb c (ti_jf_and fb c (ti_jf_ne_zero c m (of_not_imp u) (not_of_not_imp u)) h) (ti_jf_and fb c (holdsOffThinSubset_fibre_of_holdsOffThinSet f f' c rk).1 (ti_jf_and fb c (holdsOffThinSubset_fibre_of_holdsOffThinSet f f' c n1).1 (holdsOffThinSubset_fibre_of_holdsOffThinSet f f' c n1).2))) ?_⟩
  rintro Ψ rfl e ⟨⟨k1, k2⟩, k3, k4, k5⟩ _ rfl
  have ft := q Ψ _ _ e rfl rfl (fun F w u => coprod_unique Ψ ▸ (k F w).1 u _ (continuous_jl_jr_mul e).2.1) k1 n k4 k5
  obtain ⟨_, σ, φ', o', q'⟩ := cx Ψ e n k4 k5 k3 ft
  have y := s' _ (continuous_jl_jr_mul e).2.1
  obtain ⟨S, w⟩ := splitting_top_iff_exists_witness.1 (k2 _ rfl)
  obtain ⟨A, a1, a2, S, w⟩ := exists_stable_splitting_of_normal_part (fun l w => let ⟨t, t1, t2, t3, t4, t5⟩ := g.2 l w; ⟨t, t1, t2, t3, t4 _ c, t4 _ (continuous_jl_jr_mul e).2.1, t5, nm t (t1 ▸ w)⟩) le g.1 (⨅ j, ⨅ w ∈ Y (jr Ψ), (TwistedCoboundaries (jl Ψ * jr Ψ)).comap ((jm x (σ j · · Ψ)).flip w))
    (fun A a => (q'.2.2 Ψ e o' A _ a ⟨y.1, y.2.1, fun l w => y.2.2 l (le w)⟩ le_rfl).trans (by
      simp only [le_iInf_iff]
      exact forall_congr' fun _ => ⟨fun h w a v b => h v b w a, fun h v b w a => h w a b⟩)) ft y n b w
  exact splitting_top_iff_exists_witness.2 ⟨S, fun v m => w v (mem_sInf.1 m A ⟨a1, a2⟩)⟩
omit f' fb in
theorem exists_sat_st_th_eq_jK [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))] (z : ∀ Ψ : ContinuousCharacterPoint p V, Ψ.1 ≠ 1 → ContinuousTwistedCocycles Ψ.1 = vs (vl Ψ) (CocycleSectionsAlongFamily (uc p V))) (g : IsCharacterFixingGroup p N) (T) (s : HoldsOffThinSet fun ψ => ∀ c, IsStableCocycleSubmodule N ψ (jK x T ⟨ψ, c⟩)) :
    ∃ A : Fa p V, sat A = A ∧ (∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (A ψ)) ∧ HoldsOffThinSet fun ψ => ∀ c, A ψ = jK x T ⟨ψ, c⟩ := by
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f
  obtain ⟨M, m1, m2⟩ : ∃ M : Fa p V, (∀ ψ : Pt p V, Continuous ψ → IsStableCocycleSubmodule N ψ (M ψ)) ∧ ∀ ψ c, IsStableCocycleSubmodule N ψ (jK x T ⟨ψ, c⟩) → M ψ = jK x T ⟨ψ, c⟩ :=
    ⟨fun ψ => if h : ∃ c, IsStableCocycleSubmodule N ψ (jK x T ⟨ψ, c⟩) then jK x T ⟨ψ, h.1⟩ else ContinuousTwistedCocycles ψ, fun ψ c => by beta_reduce; split_ifs with h; exacts [h.2, (g.z c).1], fun ψ c o => dif_pos ⟨c, o⟩⟩
  let L := LinearMap.pi fun t : T => dotProductBilin (Br p V) (Br p V) t.1 ∘ₗ LinearMap.funLeft _ _ x
  obtain ⟨d, d0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p V)) L
  refine ⟨sat M, sat_sat₂ fun ψ c => (m1 ψ c).1, fun ψ => g.sat m1, holdsOffThinSubset_mono (Th_and_of_isDomain (holdsOffThinSet_saturation_eq (fun ψ c => (m1 ψ c).1) (inf_le_left (b := LinearMap.ker L)) (holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain s n1) (th_vl_ne_zero d0)) fun ψ _ _ o c => ?_)) s) fun ψ _ _ o c => o.1.trans (m2 ψ c (o.2 c))⟩
  rw [k _ (o.2 c) (LinearMap.pi fun t : T => dotProductBilin ℂ_[p] ℂ_[p] (vl ⟨ψ, c⟩ ∘ t.1) ∘ₗ LinearMap.funLeft _ _ x) fun u _ => funext fun t => by simp [L, dotProduct, funLeft_eq_comp], ← z ⟨ψ, c⟩ o.1.2,
    ← sup_eq_right.2 (m1 ψ c).1, m2 ψ c (o.1.1 c)]
  congr 2
  exact Submodule.ext fun v => and_congr_right fun _ => ⟨fun h => funext fun t => h t.1 t.2, fun h t m => congrFun h ⟨t, m⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
