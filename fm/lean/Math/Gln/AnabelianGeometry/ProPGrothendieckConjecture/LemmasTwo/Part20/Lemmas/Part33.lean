import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part42

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem weightsAtEachPlace_of_surfaceGroupOuterActions (lh : W.MotivesHaveWeightsZeroOne) (wk : W.WeightsFromCompletedLayers) : WeightsAtEachPlace := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg H ι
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
    g n X.S (le_antisymm kr (by rintro _ ⟨q, rfl⟩; rfl)) ⟨hg, (c1.eventually (W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) k)).mono fun e w i => by
      have ch : cy p K Ω (X.π e.1.1) = padicCyclotomicChar (r e) := (CurvesBelowTowersStatements.chi_eq p ι (MulSemiringAction.toRingAut _ Ω (X.π e.1.1)) e.1.2.toRingEquiv fun y => e.2 y).symm
      rw [← ch]
      exact w i⟩ (fun e x m => mem_cusp_groups_of_conj X e.1.1 x _ (k _ _) m) (lh p g n K Ω P E X p2 hg H ι N κ' rfl fun z => k _)
  refine ⟨(κ ·), k, fun O l u => Submodule.span_mono ?_ (W O l u)⟩
  rintro ψ ⟨a, b, m, d, e⟩
  refine ⟨a, b, m, d, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at e
  exact e.mono fun z w o => w ⟨z, o⟩ rfl trivial
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
