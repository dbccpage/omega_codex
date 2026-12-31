import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.PolynomialCongruence
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteNormalization.Main
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.PlacesBoundedDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.FunctionWithOnePole
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.RiemannRoch
noncomputable section
open Classical Filter IsLocalRing PadicSections.B PadicSections.V
namespace PadicSections.G.FunctionFieldLanglands.SpecializationFiniteTypeModel
open GenericValuationFilter
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
theorem adj_mem {s : Set L} {V : ValuationSubring L} (hc : ∀ c, algebraMap Ω L c ∈ V) (hs : ∀ t ∈ s, t ∈ V) {f : L}
    (hf : f ∈ Algebra.adjoin Ω s) : f ∈ V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact hc r
  | add x y _ _ a b => exact V.add_mem _ _ a b
  | mul x y _ _ a b => exact V.mul_mem _ _ a b
theorem places (x f : L) : (∀ V : HPlace Ω L, x ∈ V.1 → f ∈ V.1) ↔ ∀ V : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ V) → x ∈ V → f ∈ V := by
  refine ⟨fun h V hc hx => ?_, fun h V => h V.1 V.2.1⟩
  by_cases ht : V = ⊤
  · exact ht ▸ trivial
  · exact h ⟨V, hc, ht⟩ hx
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem fg [IsAlgClosed Ω] (hF : IsFunField Ω L) {x : L} (hx : Transcendental Ω x) : ∃ (m : ℕ) (u : Fin m → L),
    ∀ f, f ∈ Algebra.adjoin Ω (Set.range u) ↔ ∀ V : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ V) → x ∈ V → f ∈ V := by
  have : FiniteDimensional (IntermediateField.adjoin Ω ({x} : Set L)) L := PadicSections.Y.Fin_fd hF hx
  set R := Algebra.adjoin Ω ({x} : Set L)
  have : Algebra.FiniteType Ω R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton x, rfl⟩)
  let e := (FractionRing.algEquiv R (IntermediateField.adjoin Ω ({x} : Set L)))
  letI : Algebra (FractionRing R) L := ((algebraMap (IntermediateField.adjoin Ω ({x} : Set L)) L).comp (e : _ →+* _)).toAlgebra
  have : IsScalarTower R (FractionRing R) L := IsScalarTower.of_algebraMap_eq fun r => by
    change _ = algebraMap (IntermediateField.adjoin Ω ({x} : Set L)) L (e _)
    rw [e.commutes]; rfl
  have : FiniteDimensional (FractionRing R) L := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl L) (by
    ext y
    change algebraMap (IntermediateField.adjoin Ω ({x} : Set L)) L (e (e.symm y)) = _
    rw [e.apply_symm_apply]; rfl)
  have := Mv.fN_of Ω R L
  have h1 : Algebra.FiniteType Ω (integralClosure R L) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨t, ht⟩ := (Subalgebra.fg_iff_finiteType ((integralClosure R L).restrictScalars Ω)).2 h1
  refine ⟨t.card, fun i => t.equivFin.symm i, fun f => ?_⟩
  rw [show Set.range (fun i => (t.equivFin.symm i : L)) = t from by
    ext y; exact ⟨fun ⟨i, h⟩ => h ▸ (t.equivFin.symm i).2, fun h => ⟨t.equivFin ⟨y, h⟩, by simp⟩⟩, ht]
  refine ⟨fun h V hc hxV => ValConjDet.mem_of_int R.toSubring V (fun r hr => adj_mem hc (by simpa using hxV) hr) h, fun h => ?_⟩
  exact int_of R.toSubring f fun V hV => h V (fun c => hV (R.algebraMap_mem c)) (hV (Algebra.subset_adjoin rfl))
theorem model (hS : LocalSystemEquidistribution.GoodReductionAtUnitConstants) [IsAlgClosed Ω] (hF : IsFunField Ω L) {x : L} (hx : Transcendental Ω x) :
    ∃ (m : ℕ) (u : Fin m → L) (J : Finset (MvPolynomial (Fin m) Ω)),
    (∀ f, f ∈ Algebra.adjoin Ω (Set.range u) ↔ ∀ V : ValuationSubring L, (∀ c, algebraMap Ω L c ∈ V) → x ∈ V → f ∈ V) ∧
    (∀ P ∈ J, MvPolynomial.aeval u P = 0) ∧ ∀ᶠ O in gen Ω, IsClosedEquicharRankOneValuedField Ω O → ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField O) Fb)
      (R : GoodReductionWithPlaces Ω O L Fb {V | x ∉ V.1}),
      (∀ B : ValuationSubring L, B = R.Gr.A ↔ (∀ c, algebraMap Ω L c ∈ B ↔ c ∈ O) ∧ ∀ c ∈ O, B.valuation (x - algebraMap Ω L c) = 1) ∧
      (∀ W, W ∉ R.redSet ↔ R.Gr.red x ∈ W.1) ∧
      ∀ z : Fin m → Ω, (∀ i, z i ∈ O) → (∀ P ∈ J, O.valuation (MvPolynomial.eval z P) < 1) →
        ∃! V : ValuationSubring L, V ≤ R.Gr.A ∧ (∀ c ∈ O, algebraMap Ω L c ∈ V) ∧ ∀ i, V.valuation (u i - algebraMap Ω L (z i)) < 1 := by
  obtain ⟨m, u, hu⟩ := fg hF hx
  obtain ⟨J, hJ⟩ := (IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval u : MvPolynomial (Fin m) Ω →ₐ[Ω] L)))
  have hfin : {V : HPlace Ω L | x ∉ V.1}.Finite :=
    (finite_zeros_of_transcendental hF (z := x⁻¹) (fun h => hx (IsAlgebraic.inv_iff.1 h))).subset fun V hV => (SpecializationValuationComparison.lt_iff _ _).2 (Or.inr (by simpa using hV))
  have h1 := ev_iff.2 ((hS Ω L _ m u x ∅ J hF hfin hx (by simp) (fun f => by
    rw [hu, ← places]; simp) hJ).imp fun C h => ⟨h.1, fun O a b => h.2 O b a⟩)
  have h2 := eventually_mem_valuationSubring_generic (algebraMap Ω L) (Set.range u) x fun V a b => adj_mem a b ((hu x).2 fun _ _ h => h)
  have h3 := eventually_all.2 fun i => eventually_mem_valuationSubring_generic (algebraMap Ω L) {x} (u i) fun V a b => (hu _).1 (Algebra.subset_adjoin ⟨i, rfl⟩) V a (b x rfl)
  refine ⟨m, u, J, hu, fun P hP => (show P ∈ RingHom.ker _ from hJ ▸ Submodule.subset_span hP), ?_⟩
  filter_upwards [h1, h2, h3] with O h1 h2 h3 hO
  obtain ⟨Fb, _, _, R, -, hB, huA, hring, hpt⟩ := h1 hO
  have : IsAlgClosed (ResidueField O) := hO.2.2.1
  have hxv := ((hB _).1 rfl).2
  have hxA : x ∈ R.Gr.A := by simpa using ((SpecializationValuationComparison.eq_iff _ _).1 (hxv 0 O.zero_mem)).1
  have hk : ∀ {V : ValuationSubring L} {W : ValuationSubring Fb}, (∀ a : R.Gr.A, a.1 ∈ V ↔ R.Gr.res a ∈ W) →
      ((∀ c ∈ O, algebraMap Ω L c ∈ V) ↔ ∀ c, algebraMap (ResidueField O) Fb c ∈ W) := fun {V W} h => by
    refine ⟨fun h' c => ?_, fun h' c hc => (h ⟨_, (R.Gr.int_iff c).2 hc⟩).2 (R.Gr.res_const c hc ▸ h' _)⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    rw [← R.Gr.res_const c c.2, ← h]; exact h' c c.2
  have hred : ∀ W, W ∉ R.redSet ↔ R.Gr.red x ∈ W.1 := fun W => by
    obtain ⟨V, hV, h⟩ := SpecializationValuationComparison.pre R.Gr.res R.Gr.res_eq_zero W.1
    have hc := (hk h).2 W.2.1
    rw [Defs_red_mem _ hxA, ← h]
    refine ⟨fun hW => h2 V hc ?_, fun hxV hW => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (h ⟨_, huA i⟩).2 (Defs_red_mem _ (huA i) ▸ (hring _).1 (Algebra.subset_adjoin ⟨i, rfl⟩) W hW)
    · obtain ⟨f, hf, hf'⟩ := absPowerPole_exists _ Fb R.Gr.isFunField_reduction W
      refine hf (adj_mem W.2.1 ?_ ((hring f).2 fun W' hW' => by_contra fun a => hW' (hf' W' a ▸ hW)))
      rintro _ ⟨i, rfl⟩
      simp only [Defs_red_mem _ (huA i)]
      exact (h ⟨_, huA i⟩).1 (h3 i V hc (by simpa using hxV))
  refine ⟨Fb, _, _, R, hB, hred, fun z hz hJz => ?_⟩
  have hval : ∀ {V : ValuationSubring L} {W : ValuationSubring Fb}, V ≤ R.Gr.A → (∀ a : R.Gr.A, a.1 ∈ V ↔ R.Gr.res a ∈ W) → ∀ i,
      V.valuation (u i - algebraMap Ω L (z i)) < 1 ↔ W.valuation (R.Gr.red (u i) - algebraMap _ Fb (residue O ⟨_, hz i⟩)) < 1 := fun hV h i => by
    rw [Defs_red_mem _ (huA i), ← R.Gr.res_const, ← map_sub, ← SpecializationValuationComparison.rel_lt _ R.Gr.res_eq_zero hV h]; rfl
  obtain ⟨W, hW, hWz⟩ := (hpt fun i => ⟨z i, hz i⟩).1 hJz
  obtain ⟨V, hV, h⟩ := SpecializationValuationComparison.pre R.Gr.res R.Gr.res_eq_zero W.1
  refine ⟨V, ⟨hV, (hk h).2 W.2.1, fun i => (hval hV h i).2 (hWz i)⟩, fun V' ⟨hV', hc', hz'⟩ => ?_⟩
  obtain ⟨W', h'⟩ := SpecializationValuationComparison.img R.Gr.res R.Gr.res_surj R.Gr.res_eq_zero V' hV'
  have hk' := (hk h').1 hc'
  have hcg : ∀ f, (∀ W ∉ R.redSet, f ∈ W.1) → ∃ c, W.1.valuation (f - algebraMap (ResidueField O) Fb c) < 1 ∧
      W'.valuation (f - algebraMap (ResidueField O) Fb c) < 1 := fun f hf => by
    have hf := (hring f).2 hf
    rw [Algebra.adjoin_range_eq_range_aeval] at hf
    obtain ⟨P, rfl⟩ := hf
    refine ⟨MvPolynomial.eval (fun i => residue O ⟨_, hz i⟩) P, ?_⟩
    have e : algebraMap (ResidueField O) Fb (MvPolynomial.eval (fun i => residue O ⟨_, hz i⟩) P) =
        MvPolynomial.eval₂ (algebraMap _ Fb) (fun i => algebraMap _ Fb (residue O ⟨_, hz i⟩)) P := MvPolynomial.eval₂_comp _ _ _
    rw [e]
    exact ⟨(ev_top (cong _ P) W.1 (fun c _ => W.2.1 c) _ _ (fun i => W.2.1 _) hWz).2,
      (ev_top (cong _ P) W' (fun c _ => hk' c) _ _ (fun i => hk' _) fun i => (hval hV' h' i).1 (hz' i)).2⟩
  have hnc : ∀ c, algebraMap (ResidueField O) Fb c ≠ R.Gr.red x := fun c e => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    rw [← R.Gr.res_const c c.2, Defs_red_mem _ hxA, eq_comm, ← sub_eq_zero, ← map_sub, R.Gr.res_eq_zero] at e
    exact e.ne (hxv c c.2)
  obtain ⟨c, -, hc⟩ := hcg _ fun W => (hred W).1
  have hx' : R.Gr.red x ∈ W' := by simpa using W'.add_mem _ _ ((W'.valuation_le_one_iff _).1 hc.le) (hk' c)
  have ht : W' ≠ ⊤ := fun e => by
    rw [SpecializationValuationComparison.lt_iff] at hc
    exact hc.elim (fun a => hnc c (sub_eq_zero.1 a).symm) fun a => a (e ▸ trivial)
  obtain ⟨Q, hQ⟩ : ∃ Q : HPlace (ResidueField O) Fb, R.Gr.red x ∉ Q.1 := by
    by_contra! hQ
    obtain ⟨c, hc⟩ := const_of (algebraMap (ResidueField O) Fb) _ fun V a => (places 0 _).1 (fun V _ => hQ V) V a V.zero_mem
    exact hnc c hc
  have hWW : W' = W.1 := by
    by_contra hne
    obtain ⟨f, hf, h1, h2⟩ := exists_function_separating_places₂ _ Fb R.Gr.isFunField_reduction Q W ⟨W', hk', ht⟩ (fun e => hQ (e ▸ (hred W).1 hW))
      (fun e => hQ (e ▸ hx')) fun e => hne (congrArg Subtype.val e)
    obtain ⟨c, c1, c2⟩ := hcg f fun V hV => hf V fun e => hQ (e ▸ (hred V).1 hV)
    have := Valuation.map_sub_lt _ h1 c1
    rw [sub_sub_cancel, SpecializationValuationComparison.lt_iff, ← map_inv₀] at this
    rw [this.resolve_right fun a => a (W.2.1 _), sub_zero] at c2
    exact h2 c2
  ext a
  exact ⟨fun ha => (h ⟨a, hV' ha⟩).2 (hWW ▸ (h' ⟨a, hV' ha⟩).1 ha), fun ha => (h' ⟨a, hV ha⟩).2 (hWW ▸ (h ⟨a, hV ha⟩).1 ha)⟩
end PadicSections.G.FunctionFieldLanglands.SpecializationFiniteTypeModel
