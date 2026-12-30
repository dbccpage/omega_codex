import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.PluckerVectors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Lagrangian
namespace ArtinSoluble.R.Slice.Graphs
open Charts Red Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.Graphs) {B : D.Layer}
  {Q : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem _root_.ArtinSoluble.R.Red.exists_field {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) (x) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra B κ) (π : r.O ⊥ →+* κ) (i : Localization.AtPrime x.asIdeal →ₐ[B] κ),
      Function.Injective (algebraMap B κ) ∧ Function.Injective i ∧ (∀ a, π (algebraMap A _ a) = algebraMap B κ (r.π a)) ∧
      ∀ z, i (r.red x z) = π ((r.spec bot_le).toRingHom z) := by
  have fr : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra B R],
      ∃ (κ : Type) (_ : Field κ) (_ : Algebra B κ) (i : R →ₐ[B] κ), Function.Injective i := fun R _ _ _ =>
    ⟨FractionRing R, inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  obtain ⟨κ, _, _, i, hi⟩ := fr (Localization.AtPrime (⊥ : PrimeSpectrum B).asIdeal)
  refine ⟨κ, inferInstance, inferInstance, i.toRingHom.comp (r.red ⊥), i.comp (Reduction.specBar bot_le), ?_,
    hi.comp (Reduction.specBar_injective (bot_le : ⊥ ≤ x)),
    fun a => by rw [RingHom.comp_apply, Reduction.red_algebraMap]; exact i.commutes _, fun z => congrArg i (r.red_spec bot_le z).symm⟩
  rw [← i.comp_algebraMap]
  exact hi.comp (IsLocalization.injective _ (⊥ : PrimeSpectrum B).asIdeal.primeCompl_le_nonZeroDivisors)

theorem _root_.ArtinSoluble.R.Red.apply_of_comp {α β R : Type} [CommRing R] {f : β → R} {v : α → β} {c : R} {w : α → R}
    (h : f ∘ v = c • w) (a) : f (v a) = c * w a := congrFun h a

theorem _root_.ArtinSoluble.R.Red.red_pushO {d : ℕ} (Y : SliceRing p d) [Y.Principal] {G H : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (φ : G →ₜ* H) (y : PrimeSpectrum (Iwasawa Y.Λbar H))
    : ∃ f : Localization.AtPrime (Y.inflate φ y).asIdeal →+* Localization.AtPrime y.asIdeal,
    (∀ a, f (algebraMap (Iwasawa Y.Λbar G) _ a) = algebraMap (Iwasawa Y.Λbar H) _ (push Y.Λbar φ a)) ∧
    (∀ a, push Y.Λbar φ a ∉ y.asIdeal → IsUnit (algebraMap _ (Localization.AtPrime (Y.inflate φ y).asIdeal) a)) ∧
    ∀ z, (Y.reduction H).red y (Y.pushO φ y z) = f ((Y.reduction G).red _ z) := by
  obtain ⟨f, hf⟩ : ∃ f : Localization.AtPrime (Y.inflate φ y).asIdeal →+* Localization.AtPrime y.asIdeal,
      ∀ a, f (algebraMap (Iwasawa Y.Λbar G) _ a) = algebraMap (Iwasawa Y.Λbar H) _ (push Y.Λbar φ a) :=
    ⟨_, Localization.localRingHom_to_map (Y.inflate φ y).asIdeal y.asIdeal (push Y.Λbar φ).toRingHom rfl⟩
  refine ⟨f, hf, fun a ha => IsLocalization.map_units (M := (Y.inflate φ y).asIdeal.primeCompl) _ ⟨a, ha⟩, fun z => ?_⟩
  rw [SliceRing.pushO, Reduction.red_map (g := f)]
  intro a
  rw [hf, SliceRing.reduction_π, SliceRing.reduction_π, push_mapCoeff]; rfl

theorem _root_.ArtinSoluble.R.Red.isUnit_of_vec {ι κ R : Type} [Fintype ι] [CommRing R] {π ε} {w : (ι → κ) → R} {a}
    (h : IsUnit (SignedPerm.vec π ε w a)) : IsUnit (w (π ∘ a)) := by
  rw [SignedPerm.vec, Units.smul_def, zsmul_eq_mul] at h
  exact isUnit_of_mul_isUnit_right h

variable {C} in
theorem IsVec.incl_apply {t : Bool} {wT w} (hw : C.IsVec t B Q y wT w) (a) :
    ((X.reduction (D.T C.S₀)).spec bot_le).toRingHom (wT a) =
      algebraMap (Iwasawa X.Λ (D.T C.S₀)) C.𝔬 (push X.Λ (D.toTorus B.le_K subset_rfl) (X.ΘL t B C.S₀)) *
        pluckerVector₂ (frame ∅ (B.on Q (C.M.G t B))) a := by
  rw [Red.apply_of_comp hw.incl_wT a, twistO, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

variable {C} in
theorem IsVec.res_apply {t : Bool} {wT w} (hw : C.IsVec t B Q y wT w) (a) : X.pushO C.toΓ y (wT a) = C.eul t B y * w a :=
  Red.apply_of_comp hw.res_wT a

variable {C} in
theorem IsVec.galVec_large {t : Bool} {wT w} (hw : C.IsVec t B Q y wT w) (hB : B.IsAnticyclotomic₂) (h : X.SafeAt B Q y) :
    ∃ u : (Localization.AtPrime y.asIdeal)ˣ, ∀ a,
      layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) C.S₀ B Q t ((TwistedRepOverT X (pPlaces p)).base (Localization.AtPrime y.asIdeal)) a =
        u * SignedPerm.vec (C.M.relabel.perm B Q) (C.M.relabel.signs B Q)
          (fun a => (X.reduction D.Γ).red y (C.eul t B y * w a)) a := by
  obtain ⟨κ, _, _, π, i, inj, hi, hπ, hr⟩ := Red.exists_field (X.reduction (D.T C.S₀)) (X.inflate C.toΓ y)
  rw [SliceRing.reduction_π] at hπ
  have H : Gauss (algebraMap (Iwasawa X.Λ (D.T C.S₀)) C.𝔬) π := ⟨C.laws, C.large.toIsGoodModulus, C.cStable, inj, hπ⟩
  obtain ⟨f, hf, un, e⟩ := Red.red_pushO X.toSliceRing C.toΓ y
  obtain ⟨u, hu⟩ := H.vec_eq C.M t hB h.splits (simpleFor _ X C.large.pPlaces_subset h.simple un) i hi f hf
    (fun a => (X.reduction (D.T C.S₀)).red _ (wT a)) fun a => by rw [hr, hw.incl_apply]
  refine ⟨u, fun a => ?_⟩
  rw [hu, SignedPerm.vec, SignedPerm.vec, ← e, hw.res_apply]

variable {C} in
theorem IsVec.galVec_eq {t : Bool} {wT w} (hw : C.IsVec t B Q y wT w) (hB : B.IsAnticyclotomic₂) (h : X.SafeAt B Q y)
    (hy : B.Clean X.n ∨ y = ⊥) : ∃ u : (Localization.AtPrime y.asIdeal)ˣ, ∀ a,
      layerPluckerVector (IwasawaAlgebraOfT X (pPlaces p)) (pPlaces p) B Q t ((TwistedRepOverT X (pPlaces p)).base (Localization.AtPrime y.asIdeal)) a =
        u * SignedPerm.vec (C.M.relabel.perm B Q) (C.M.relabel.signs B Q) ((X.reduction D.Γ).red y ∘ w) a := by
  obtain ⟨u, hu⟩ := hw.galVec_large hB h
  obtain ⟨c, hc⟩ := vec_eul (R := Localization.AtPrime y.asIdeal) C.laws t h hy C.large.toIsGoodModulus
    fun a ha => IsLocalization.map_units (M := y.asIdeal.primeCompl) _ ⟨a, ha⟩
  rw [← show (X.reduction D.Γ).red y (C.eul t B y) = algebraMap (IwasawaAlgebraOfT X (pPlaces p)) _
    (ev X B.le_K (X.subset_level B) ((X.layerMeasureSystem t B).eul (X.level B) (C.S₀ \ X.level B))) from Reduction.red_algebraMap _ _ _] at hc
  refine ⟨c⁻¹ * u, fun a => ?_⟩
  rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq]
  refine mul_left_cancel₀ (C.red_eul_ne_zero t h.safe y) ?_
  rw [mul_left_comm, ← hc, hu, mul_left_comm]
  simp only [SignedPerm.vec, RingHom.map_mul, Function.comp_apply, mul_smul_comm]

theorem reduces (t : Bool) (hB : B.IsAnticyclotomic₂) (hy : B.Clean X.n ∨ y = ⊥) (hQ : B.Sufficient y Q) :
    ∃ (J : Finset (B.Places Q)) (A : Matrix (B.Places Q) (B.Places Q) (X.O y)), IsUnit (X.DL t B Q y J) ∧
      C.𝓛 t B Q = graph J (A.map ((X.reduction D.Γ).spec bot_le)) ∧
      (graph J (A.map ((X.reduction D.Γ).red y))).map (C.M.relabel.equiv B Q (Localization.AtPrime y.asIdeal)).toLinearMap =
        B.selmerBundle X.toSliceRing Q (Localization.AtPrime y.asIdeal) (D.side t).ConjugatePlaces := by
  have h : X.SafeAt B Q y := ⟨hB.safe, hQ.splits, hQ.inU, hQ.simple⟩
  obtain ⟨wT, w, hw⟩ := C.exists_isVec t h
  obtain ⟨u, hu⟩ := hw.galVec_eq hB h hy
  obtain ⟨⟨a, ha⟩, sp⟩ := vec_bundle t hQ
  rw [hu, Units.isUnit_units_mul] at ha
  obtain ⟨J, hJ⟩ := hw.isLagr.exists_isUnit (isUnit_of_map_unit ((X.reduction D.Γ).red y) _ (Red.isUnit_of_vec ha))
  refine ⟨J, chart w J, hw.w_select J ▸ hJ, hw.𝓛_eq hB.safe (hw.w_select J ▸ hJ), ?_⟩
  rw [← sp, funext hu, SignedPerm.space_unit_mul, SignedPerm.space_vec, ← chart_map _ hJ,
    (hw.isLagr.1.map ((X.reduction D.Γ).red y)).space_eq (hJ.map ((X.reduction D.Γ).red y)), Relabel.equiv]

end ArtinSoluble.R.Slice.Graphs
