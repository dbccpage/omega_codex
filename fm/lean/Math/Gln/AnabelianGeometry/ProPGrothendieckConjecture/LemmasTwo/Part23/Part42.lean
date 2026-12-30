import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem eventually_cusp_class_isConj {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ} (c : Continuous χ)
    (X : CuspidalExtension.Mx χ g n P E) (κ : E → P → P) (k : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹) : ∀ᶠ e in 𝓝 1, ∀ i, IsConj (X.S.c i (ofAdd (χ (X.π e) : ℤ_[p]))) (κ e (X.S.c i (ofAdd 1))) := by
  refine eventually_all.2 fun i => ?_
  have cl : ∀ i', IsClosed {e | IsConj (X.S.c i' (ofAdd (χ (X.π e) : ℤ_[p]))) (κ e (X.S.c i (ofAdd 1)))} := fun i' => by
    have u : Continuous fun z : E × P => X.S.c i' (ofAdd (χ (X.π z.1) : ℤ_[p])) := (X.S.c i').continuous.comp (continuous_ofAdd.comp (Units.continuous_val.comp (c.comp (X.π.continuous.comp continuous_fst))))
    have := isClosedMap_fst_of_compactSpace _ (isClosed_eq (X.j.continuous.comp ((continuous_snd.mul u).mul continuous_snd.inv)) ((continuous_fst.mul (continuous_const (y := X.j (X.S.c i (ofAdd 1))))).mul continuous_fst.inv))
    convert this using 1
    exact Set.ext fun e => ⟨fun h => (isConj_iff.1 h).elim fun s w => ⟨(e, s), (congrArg X.j w).trans (k _ _), rfl⟩, fun ⟨z, w, o⟩ => o ▸ isConj_iff.2 ⟨z.2, X.inj (Eq.trans w (k _ _).symm)⟩⟩
  have ev : ∀ i', ∀ᶠ e in 𝓝 (1 : E), IsConj (X.S.c i' (ofAdd (χ (X.π e) : ℤ_[p]))) (κ e (X.S.c i (ofAdd 1))) → IsConj (X.S.c i (ofAdd (χ (X.π e) : ℤ_[p]))) (κ e (X.S.c i (ofAdd 1))) := fun i' => by
    by_cases h : IsConj (X.S.c i' (ofAdd (χ (X.π 1) : ℤ_[p]))) (κ 1 (X.S.c i (ofAdd 1)))
    · rw [map_one, map_one, Units.val_one, show κ 1 (X.S.c i (ofAdd 1)) = X.S.c i (ofAdd 1) from X.inj (by simp [k])] at h
      obtain ⟨s, h⟩ := isConj_iff.1 h
      exact .of_forall fun e w => (isConj_iff.2 ⟨s, (conj_ofAdd_eq_ofAdd_mul_of_one _ _ s 1 h _).trans (by rw [one_mul])⟩).symm.trans w
    · exact mem_of_superset ((cl i').isOpen_compl.mem_nhds h) fun e o w => (o w).elim
  exact (eventually_all.2 ev).mono fun e w => ((X.mark e (κ e) (k e)).1 i).elim w
theorem weight_statement_of_motivesHaveWeightsZeroOne (lh : MotivesHaveWeightsZeroOne) (wk : WeightsFromCompletedLayers) : SecondWeightStatement := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg H
  obtain ⟨ι, -⟩ := AbsoluteGenusZero.exists_embedding_padicAlgCl_finite_subextension p K Ω
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := ι.charZero
  have ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range := Subgroup.ext X.ex
  have : X.j.toMonoidHom.range.Normal := ex ▸ inferInstance
  obtain ⟨κ, k⟩ : ∃ κ : E →* MulAut P, ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective (f := X.j.toMonoidHom) X.inj).symm).toMonoidHom.comp (MulAut.conjNormal (H := X.j.toMonoidHom.range)), fun e q => MonoidHom.apply_ofInjective_symm (f := X.j.toMonoidHom) X.inj _⟩
  let N := pairsOverEmbedding X.π.toMonoidHom ι
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι X.π.continuous).isCompact
  have : Pf N := {}
  let j : P →* N := ((MonoidHom.inl _ _).comp X.j.toMonoidHom).codRestrict _ fun q y => congrArg (fun s : Ω ≃ₐ[K] Ω => ι (s y)) ((X.ex _).2 ⟨q, rfl⟩)
  let κ' : N →* MulAut P := κ.comp ((MonoidHom.fst _ _).comp N.subtype)
  let r : N →* padicAbsGaloisGroup p := (MonoidHom.snd _ _).comp N.subtype
  have kr : ∀ z, r z = 1 → z ∈ j.range := fun z o => ((X.ex z.1.1).1 (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun o _)))).imp fun q e => Subtype.ext (Prod.ext e (Eq.symm o))
  have c1 : Tendsto (fun z : N => z.1.1) (𝓝 1) (𝓝 1) := (continuous_fst.comp continuous_subtype_val).tendsto' _ _ rfl
  have W := wk p P N j κ' r ⟨p2, fun U o _ => X.S.pro ⟨U, o⟩, (X.j.continuous.prodMk continuous_const).subtype_mk _, fun a b e => X.inj (congrArg (·.1.1) e), continuous_snd.comp continuous_subtype_val,
    by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι X.surj, rfl, fun e q => Subtype.ext (Prod.ext (k e.1.1 q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)), .of_forall kr, fun e o => ⟨0, by simpa using kr e o⟩⟩
    g n X.S (le_antisymm kr (by rintro _ ⟨q, rfl⟩; rfl)) ⟨hg, (c1.eventually (eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) k)).mono fun e w i => by
      have ch : cy p K Ω (X.π e.1.1) = padicCyclotomicChar (r e) := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => e.2 y).symm
      rw [← ch]
      exact w i⟩ (fun e x m => mem_cusp_groups_of_conj X e.1.1 x _ (k _ _) m) (lh p g n K Ω P E X p2 hg H ι N κ' rfl fun z => k _)
  refine ⟨ι, (κ ·), k, fun O l u => Submodule.span_mono ?_ (W O l u)⟩
  rintro ψ ⟨a, b, m, d, e⟩
  refine ⟨a, b, m, d, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at e
  exact e.mono fun z w o => w ⟨z, o⟩ rfl trivial
end ProPGrothendieck.MotivicMarkedExtensions.W
