import Gln.ArtinConjecture.AllFields.SphereSpectrum.OperatorDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldFunctoriality
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.RestrictionOfScalars.AdelicCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
open Function Matrix
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.K
open Kron Ch ArtinAllFields.Cx
variable {p N d : ℕ} {E K L J G : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L] [Algebra E K] [Fintype J]
  [DecidableEq J] [Group G] [MulSemiringAction G K] [SMulCommClass G E K] (b : Module.Basis (Fin d) E K) (P : Set (Pl E)) {X : Side p K}

def flat : Mat K N N ≃ₜ (Fin N × Fin N → Af K) :=
  ⟨⟨fun y a => y a.1 a.2, fun y => of (curry y), fun _ => rfl, fun _ => rfl⟩, continuous_pi fun _ => continuous_id.matrix_elem _ _,
    continuous_matrix fun i j => continuous_apply (i, j)⟩

theorem flat_apply (y : Mat K N N) (a) : flat y a = y a.1 a.2 := rfl

def chart : Mat K N N ≃ₜ ((Fin N × Fin N) × Fin d → Af E) := flat.trans (RestrictionOfScalars.hom b P).toHomeomorph

theorem chart_apply (y : Mat K N N) : chart b P y = RestrictionOfScalars.hom b P (flat y) := rfl

theorem resSet_chart {O U : Set (Mat K N N)} (t : IsTest O U) : resSet b P {y | of (curry y) ∈ U} = chart b P '' U := by
  rw [show {y | of (curry y) ∈ U} = flat '' U from (flat.image_eq_preimage_symm U).symm, RestrictionOfScalars.resSet_eq b P (t.image flat (Set.mapsTo_univ _ _)),
    Set.image_image]; rfl

theorem homGeneralLinear_val (γ : GeneralLinearOver K N × GeneralLinearOver K N) (a c) : (Zeta.homSpaceRep γ).val a c = γ.2.val a.1 c.1 * γ.1⁻¹.val c.2 a.2 := rfl

theorem homGeneralLinear_map (i : K →+* L) (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Zeta.homSpaceRep (γ.map (generalLinearEmbeddingMap i) (generalLinearEmbeddingMap i)) = GeneralLinearGroup.map i (Zeta.homSpaceRep γ) :=
  Units.ext (Matrix.ext fun _ _ => (map_mul i _ _).symm)

theorem flat_mvMat (γ) (y : Mat K N N) : flat (X.mvMat γ y) = act X.P (Zeta.homSpaceRep γ) (flat y) := by
  have e (γ : GeneralLinearOver K N) : (X.emb γ).val = idem X.P • (γ⁻¹.val.map (algebraMap K (Af K)))ᵀ + idem X.Pᶜ • γ.val.map (algebraMap K (Af K)) := rfl
  have m (A B A' B' : Mat K N N) : (idem X.P • A + idem X.Pᶜ • B) * y * (idem X.P • A' + idem X.Pᶜ • B') =
      idem X.P • (A * y * A') + idem X.Pᶜ • (B * y * B') := by simp [add_mul, mul_add, smul_smul]
  rw [Side.mvMat, ← map_inv, e, e, m]
  funext a
  rw [act, ← map_inv]
  simp only [flat_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, mulVec, vecMul, dotProduct, Fintype.sum_prod_type_right,
    Matrix.mul_apply, Finset.sum_mul, map_apply, transpose_apply, homGeneralLinear_val, _root_.map_mul, Prod.fst_inv, Prod.snd_inv]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem galoisMatrix_mulVec_coordinates (σ : G) (l : J → K) : (galoisMatrix b J σ).val *ᵥ RestrictionOfScalars.co b l = RestrictionOfScalars.co b (σ • l) := by
  have e (a c) : (galoisMatrix b J σ).val a c = diagonal (fun _ => LinearMap.toMatrix b b (DistribMulAction.toModuleEnd E K σ)) a.1 c.1 a.2 c.2 := rfl
  funext a
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, e]
  rw [Fintype.sum_eq_single a.1 fun j n => by simp [n.symm], diagonal_apply_eq]
  exact congrFun (LinearMap.toMatrix_mulVec_repr b b (DistribMulAction.toModuleEnd E K σ) (l a.1)) a.2

theorem co_ext {γ δ : GL (J × Fin d) E} (h : ∀ l, γ.val *ᵥ RestrictionOfScalars.co b l = δ.val *ᵥ RestrictionOfScalars.co b l) : γ = δ :=
  Units.ext (ext_iff_mulVec.2 ((RestrictionOfScalars.co b).surjective.forall.2 h))

theorem restrictScalars_map_eq_galoisMatrix_conj (σ : G) (γ : GL J K) : restrictScalarsGL₂ b (GeneralLinearGroup.map (gal K σ) γ) = galoisMatrix b J σ * restrictScalarsGL₂ b γ * (galoisMatrix b J σ)⁻¹ :=
  eq_mul_inv_of_mul_eq <| co_ext b fun l => by
    simp only [Units.val_mul, ← mulVec_mulVec, galoisMatrix_mulVec_coordinates, RestrictionOfScalars.restrictScalarsGL_mulVec_coord]
    exact congrArg _ (funext fun j => ((gal K σ).map_mulVec γ.val l j).symm)

theorem actRat_res {γ : GL (J × Fin d) E} {t : Rat K J} {t'} (hx : ∀ l, t'.1 ⬝ᵥ γ.val *ᵥ RestrictionOfScalars.co b l = Algebra.trace E K (t.1 ⬝ᵥ l))
    (hl : γ.val *ᵥ RestrictionOfScalars.co b t.2 = t'.2) : actRat γ (resRat b t) = t' := by
  have : t'.1 ᵥ* γ.val = RestrictionOfScalars.co b.traceDual t.1 := dotProduct_eq _ _ ((RestrictionOfScalars.co b).surjective.forall.2 fun l => by rw [← dotProduct_mulVec, hx, RestrictionOfScalars.co_dot])
  simp only [RestrictionOfScalars.resRat_eq, actRat, hl, ← this, vecMul_vecMul, Units.mul_inv, vecMul_one]

theorem above_eq : above K P = below (algebraMap E K) ⁻¹' P :=
  Set.ext fun w => ⟨fun ⟨v, m, e⟩ => by rwa [Set.mem_preimage, show below (algebraMap E K) w = v from IsDedekindDomain.HeightOneSpectrum.ext e], fun m => ⟨_, m, rfl⟩⟩

theorem finiteAdeleEmbeddingMap_pt [Algebra E L] {i : K →+* L} (hi : ∀ x, i (algebraMap E K x) = algebraMap E L x) (t : Rat K J) :
    (fun j => finiteAdeleEmbeddingMap i (pt (above K P) t j)) = pt (above L P) (i ∘ t.1, i ∘ t.2) := by
  have : below i ⁻¹' above K P = above L P := by
    simp only [above_eq, Set.preimage_preimage, ← below_comp, show i.comp (algebraMap E K) = algebraMap E L from RingHom.ext hi]
  funext j; simp [pt, finiteAdeleEmbeddingMap_idem, this]

theorem chart_gal (σ : G) (y : Mat K N N) : chart b P (y.map (finiteAdeleEmbeddingMap (gal K σ))) = act P (galoisMatrix b _ σ) (chart b P y) := by
  refine RestrictionOfScalars.eq_of_pt (above K P) (f := fun y => RestrictionOfScalars.hom b P fun j => finiteAdeleEmbeddingMap (gal K σ) (y j)) (g := fun y => act P (galoisMatrix b _ σ) (RestrictionOfScalars.hom b P y))
    (fun t => ?_) (by fun_prop) (by fun_prop) (flat y)
  beta_reduce
  rw [finiteAdeleEmbeddingMap_pt P (i := gal K σ) (smul_algebraMap σ), RestrictionOfScalars.hom_pt, RestrictionOfScalars.hom_pt, act_pt]
  refine congrArg _ (actRat_res b (fun l => ?_) (galoisMatrix_mulVec_coordinates ..)).symm
  rw [galoisMatrix_mulVec_coordinates, RestrictionOfScalars.resRat_eq, RestrictionOfScalars.co_dot, ← Algebra.trace_eq_of_algEquiv (MulSemiringAction.toAlgEquiv E K σ) (t.1 ⬝ᵥ l)]
  exact congrArg _ ((gal K σ).map_dotProduct _ _).symm

variable {P}

theorem chart_mvMat (h : X.P = above K P) (γ) (y : Mat K N N) : chart b P (X.mvMat γ y) = act P (restrictScalarsGL₂ b (Zeta.homSpaceRep γ)) (chart b P y) := by
  rw [chart_apply, flat_mvMat, h, RestrictionOfScalars.hom_act]; rfl

theorem chart_ne [NeZero N] {y : Mat K N N} {v} {T : Set (Pl E)} (h : ev v y.det ≠ 0) (m : v ∈ above K T) : idem T • chart b P y ≠ 0 := fun z => h <| by
  rw [chart_apply, ← RestrictionOfScalars.hom_smul, EmbeddingLike.map_eq_zero_iff, RestrictionOfScalars.up_idem] at z
  rw [RingHom.map_det]
  exact det_eq_zero_of_row_eq_zero 0 fun j => by simpa [ArtinSoluble.Z.K.Ad.ev_idem, m, flat_apply] using congrArg (ev v) (congrFun z (0, j))

theorem chart_punct [NeZero N] [Fact p.Prime] {S} (g : IsGalLev G X S) (h : X.P = above K P) (ne : P.Nonempty) :
    Set.MapsTo (chart b P) {y : Mat K N N | ∀ v ∈ S, ev v y.det ≠ 0} (punct P) := fun y m => by
  have w : X.P ⊆ wild p K := by obtain ⟨_, _, -, -, e⟩ := X.quad; exact e ▸ Set.sep_subset _ _
  obtain ⟨v, a⟩ : (above K P).Nonempty := above_eq (K := K) P ▸ ne.preimage (below_surjective _)
  obtain ⟨l, pl, n, u, us, ul⟩ := g.tame
  refine ⟨chart_ne b (m v (g.wild (w (h ▸ a)))) a, chart_ne b (m u us) ?_⟩
  rw [above_eq, Set.preimage_compl, ← above_eq, ← h]
  obtain ⟨x, z, e⟩ := ((Nat.coprime_primes pl Fact.out).2 n).cast (R := NumberField.RingOfIntegers K)
  exact fun k => u.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ ul) (Ideal.mul_mem_left _ _ (w k)))

include b in
theorem card_eq_symmetricSpace_dim [NumberField.IsTotallyComplex K] (r : Module.finrank ℚ E = 2) : Fintype.card ((Fin N × Fin N) × Fin d) = dimX K N := by
  have := Module.finrank_mul_finrank ℚ E K
  rw [r, Module.finrank_eq_card_basis b, NumberField.IsTotallyComplex.finrank K] at this
  simp only [Fintype.card_fin, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at this
  rw [dimX, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, ← this]; simp; ring

end ArtinAllFields.SphereSpectrum.BrauerQuotient.K
