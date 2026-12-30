import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FreeGeneratorsBelowMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FractionFieldExactness

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.MarkedSurfaceGroups (ClosedSurfaceCharacters)
open ProPGrothendieck.SurfaceGroupOuterActions.B (idS idH id_ext id_am id_dom)
open scoped Classical
attribute [local instance] id_dom
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n C S : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)}
def valuesOnGeneratorsMap : (X.Q → Matrix n n (PS p σ)) →ₗ[PS p σ] X.I × n × n → PS p σ := ⟨⟨fun E j => E (X.z j.1) j.2.1 j.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
variable (ρ) in
def isDualDerivationBasis (D : X.I × n × n → X.Q → Matrix n n (PS p σ)) : Prop := ∀ j, IsFamilyDerivation ρ (D j) ∧ ∀ i, valuesOnGeneratorsMap (D j) i = if i = j then 1 else 0
def loopValues (x : C → X.Q) (D : X.I × n × n → X.Q → Matrix n n (PS p σ)) (t : C × n × n) (j : X.I × n × n) : PS p σ := D j (x t.1) t.2.1 t.2.2
variable [Finite σ] [Nonempty n] (f : IsIntegralFamily₂ ρ)
include f
theorem exists_isDualDerivationBasis : ∃ D, isDualDerivationBasis ρ D := by
  choose D d e using fun j : X.I × n × n => (derivation_with_given_values p X σ n ρ f fun i => of fun a b => if (i, a, b) = j then 1 else 0).exists
  exact ⟨D, fun j => ⟨d j, fun i => congrFun₃ (e j) i.1 i.2.1 i.2.2⟩⟩
theorem span_up_to_scalar_iff_isExactOverFractionField {D} (d : isDualDerivationBasis ρ D) (x : C → X.Q) (G : S → X.Q → Matrix n n (PS p σ)) (g : ∀ s, IsFamilyDerivation ρ (G s) ∧ ∀ c, G s (x c) = 0) : (∀ s t, loopValues x D t ⬝ᵥ valuesOnGeneratorsMap (G s) = 0) ∧
    ((∀ E, IsFamilyDerivation ρ E → (∀ c, E (x c) = 0) → ∃ s : PS p σ, s ≠ 0 ∧ s • E ∈ Submodule.span (PS p σ) (Set.range G)) ↔ IsExactOverFractionField (fun s => valuesOnGeneratorsMap (G s)) (loopValues x D)) := by
  obtain ⟨L, hL⟩ : ∃ L : _ →ₗ[PS p σ] _, ∀ u, L u = ∑ j, u j • D j := ⟨Fintype.linearCombination _ D, fun _ => rfl⟩
  have a : ∀ u, IsFamilyDerivation ρ (L u) := fun u => hL u ▸ (derivationsAlongRep₂ ρ).sum_mem fun j _ => (derivationsAlongRep₂ ρ).smul_mem _ (d j).1
  have b : ∀ u, valuesOnGeneratorsMap (L u) = u := fun u => funext fun i => by simp [hL, (d _).2]
  have c : ∀ E, IsFamilyDerivation ρ E → L (valuesOnGeneratorsMap E) = E := fun E e => De_ext_of_eq_on_generators f (a _) e fun i => Matrix.ext fun k l => congrFun (b _) (i, k, l)
  have z : ∀ u, (∀ t, loopValues x D t ⬝ᵥ u = 0) ↔ ∀ c, L u (x c) = 0 := fun u => by
    simp [← Matrix.ext_iff, hL, loopValues, dotProduct, Matrix.sum_apply, mul_comm]
  refine ⟨fun s => (z _).2 (by rw [c _ (g s).1]; exact (g s).2), fun h u k => ?_, fun h E e k => ?_⟩
  · obtain ⟨s, s0, m⟩ := h _ (a u) ((z u).1 k)
    have := Submodule.apply_mem_span_image_of_mem_span valuesOnGeneratorsMap m
    rw [map_smul, b, ← Set.range_comp] at this
    exact ⟨s, s0, this⟩
  · obtain ⟨s, s0, m⟩ := h (valuesOnGeneratorsMap E) ((z _).2 (by rwa [c _ e]))
    have := Submodule.apply_mem_span_image_of_mem_span L m
    rw [map_smul, c _ e, ← Set.range_comp, show (L ∘ fun s => valuesOnGeneratorsMap (G s)) = G from funext fun s => c _ (g s).1] at this
    exact ⟨s, s0, this⟩
theorem exists_isDualDerivationBasis_specialisation {D} (d : isDualDerivationBasis ρ D) {t A φ} (h : idH t A φ) {ρ'} (m : IsSpecialisationAt ρ t ρ') : ∃ D', isDualDerivationBasis ρ' D' ∧ ∀ j q k l, idS t (D j q k l) (D' j q k l) := by
  have rp := unipotentFunctions_RP_of_AN an_holds₄
  choose D' c s using fun j => exists_derivation_idS_specialization h rp f m (d j).1 (hasAnalyticCoeffBounds_derivation rp f (d j).1 (M := 1) fun x k l I => by
    rw [show D j (X.z x) k l = _ from (d j).2 (x, k, l)]
    split_ifs
    exacts [by simpa using ((f k k I).2 1).1, norm_zero.trans_le zero_le_one])
  refine ⟨D', fun j => ⟨c j, fun i => ?_⟩, s⟩
  have := s j (X.z i.1) i.2.1 i.2.2
  rw [show D j (X.z i.1) i.2.1 i.2.2 = _ from (d j).2 i] at this
  refine id_ext (this.2.unique ?_)
  split_ifs
  exacts [by simpa using (h.2 1).2, by simpa using (h.2 0).2]
omit f [Finite σ] [Nonempty n] in
variable (ρ) in
def goodSpanGenerators (M : FramedMarkedGroup X) (𝒲 : Set (WordCombination X)) (b : Prop) : 𝒲 ⊕ {l // l ∈ ClosedSurfaceCharacters p M.x ∧ (b ∨ l.comp M.f = 1)} → X.Q → Matrix n n (PS p σ) :=
  Sum.elim (fun w => cw (ev w.1) ρ) fun l y => zC p (l.1 y).toAdd • ρ y
theorem Gd_iff_Xc_generatorValues (si : SymbolsDifferByInnerDerivations) {D} (d : isDualDerivationBasis ρ D) (M : FramedMarkedGroup X) (𝒲 b) : (∀ s t, loopValues M.x D t ⬝ᵥ valuesOnGeneratorsMap (goodSpanGenerators ρ M 𝒲 b s) = 0) ∧
    (M.Gd ρ 𝒲 b ↔ IsExactOverFractionField (fun s => valuesOnGeneratorsMap (goodSpanGenerators ρ M 𝒲 b s)) (loopValues M.x D)) := by
  convert span_up_to_scalar_iff_isExactOverFractionField f d M.x (goodSpanGenerators ρ M 𝒲 b) (Sum.rec (fun w => isFamilyDerivation_word_and_kills_marks M si f w) fun l => ⟨De_character_smul f l.2.1.1, fun c => by simp [goodSpanGenerators, l.2.1.2 c]⟩) using 2
  rw [FramedMarkedGroup.Gd, goodSpanGenerators, Set.Sum.elim_range]
  congr! 9
  ext E
  simp only [Set.mem_union, Set.mem_range, Subtype.exists, Set.mem_ofPred_eq, exists_prop, and_assoc, @eq_comm _ E]
theorem idS_goodSpanGenerators (M : FramedMarkedGroup X) (𝒲 b) {t A φ} (h : idH t A φ) {ρ'} (m : IsSpecialisationAt ρ t ρ') (s q k l) : idS t (goodSpanGenerators ρ M 𝒲 b s q k l) (goodSpanGenerators ρ' M 𝒲 b s q k l) := by
  have rp := unipotentFunctions_RP_of_AN an_holds₄
  obtain w | u := s
  · exact idS_cw_of_analytic_bounds m.1 (hasAnalyticCoeffBounds_rep rp f) (idS_rep_entries rp f m) (ev_ev an_holds₄ w.1) q k l
  obtain ⟨a, e, e'⟩ := h.ex (idS_rep_entries rp f m q k l)
  have := h.2 (zC p (u.1 q).toAdd • a)
  rwa [map_smul, e', Subalgebra.coe_smul, e] at this
omit f
theorem id_of (si : SymbolsDifferByInnerDerivations) : GoodFamilyIdentityPrinciple₂ := by
  intro p _ X σ n _ _ _ _ ρ f M 𝒲 b
  obtain ⟨A, e, a1, a2⟩ := B.ek.1 p σ
  have k := ((unipotentFunctions_RP_of_AN an_holds₄).2 p X σ n ρ f).2.2.2.2.2
  have : Nonempty {x : _ × _ // IsSpecialisationAt ρ x.1 x.2} := let ⟨r, a, _⟩ := k 0 (by simp); ⟨⟨(0, r), a⟩⟩
  have H : ∀ x : {x : _ × _ // IsSpecialisationAt ρ x.1 x.2}, idH x.1.1 A ((Algebra.ofId _ _).comp (e x.1.1)) := fun x => ⟨fun f => (a1 f).2, fun a => ⟨(a1 _).1 a.2, by
    rw [show (Algebra.ofId _ (PS p Empty)).comp (e _) a 0 = e _ a from id_am (p := p) (σ := Empty) (e _ a)]; exact ((a2 _ x.2.1).1 a).1⟩⟩
  obtain ⟨D, d⟩ := exists_isDualDerivationBasis f
  choose D' d' u using fun x => exists_isDualDerivationBasis_specialisation f d (H x) x.2
  have G := Gd_iff_Xc_generatorValues f si d M 𝒲 b
  have O := holdsGenerically_Xc H genusZero_XC_holds (U' := fun x s => valuesOnGeneratorsMap (goodSpanGenerators x.1.2 M 𝒲 b s)) (F' := fun x => loopValues M.x (D' x)) G.1 (fun x s _ => idS_goodSpanGenerators f M 𝒲 b (H x) x.2 s _ _ _) fun x _ _ => u x _ _ _ _
  refine ⟨fun t ρ' m g => G.2.2 (O.1 ⟨(t, ρ'), m⟩ ((Gd_iff_Xc_generatorValues (ρ := ρ') ?_ si (d' ⟨(t, ρ'), m⟩) M 𝒲 b).2.1 g)), fun g => ?_⟩
  · obtain ⟨r, a, b⟩ := k t m.1
    rwa [show ρ' = r from MonoidHom.ext fun q => Matrix.ext fun k l => id_ext ((m.2 q k l).unique (a.2 q k l))]
  obtain ⟨c, c0, hc⟩ := O.2 (G.2.1 g)
  obtain ⟨s, s1, s2⟩ := ((a2 0 (by simp)).1 c).2.2 c0 1 one_pos
  obtain ⟨r, a, o⟩ := k s fun i => (s1 i).2
  exact ⟨s, r, a, (Gd_iff_Xc_generatorValues o si (d' ⟨(s, r), a⟩) M 𝒲 b).2.2 (hc ⟨(s, r), a⟩ fun z => s2 ((id_am (p := p) (σ := Empty) (e s c)).symm.trans (congrFun z 0)))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
