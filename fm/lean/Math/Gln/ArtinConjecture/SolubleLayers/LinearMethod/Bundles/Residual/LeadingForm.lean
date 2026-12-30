import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.GaussPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.FiniteExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.GaloisSelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GroupRingElement
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.PrincipalMinors
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function
open Rep (Chain Indep GModel LModel)
open ArtinSoluble.R.Red (marksK baseFieldRows)
attribute [local instance] R.Moduli.isCompleteNoetherianLocal_iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {B : D.Layer} {Q : Finset D.Probe} {M : SliceTheory.Meas X} {b : Bool}
  {κ A : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ]
  [CommRing A] [IsLocalRing A] [Algebra κ A] [Module.Finite κ A] [Algebra (Iwasawa X.Λbar D.Γ) A] [IsScalarTower (Iwasawa X.Λbar D.Γ) κ A]
  (G : Gal M b) {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar κ} (hx : IsGauss x) (a : Adm B x.T.S) {η : B.Gal →* A} (odd : ∀ g, g ^ 2 = 1 → η g = 1)
include hx a odd

namespace ResidualLeadingForm
set_option linter.unusedSectionVars false

omit hx a in
theorem exists_pow : ∃ k : ℕ, ∀ g, η (B.toGal g) ^ p ^ k = 1 := by
  obtain ⟨k, h⟩ := IsPGroup.iff_card.1 (R.Setting.Layer.isPGroup_ker (le_top (a := B)))
  refine ⟨k, fun g => (map_pow _ _ _).symm.trans (odd _ ?_)⟩
  rw [pow_right_comm, ← h, ← map_pow]
  refine orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard _ ?_)
  rw [MonoidHom.mem_ker, R.Setting.Layer.res_toGal, R.Setting.Layer.toGal_eq_one]
  exact (D.mem_Kω (g := g.1 ^ 2)).2 ⟨(g ^ 2).2, by simp [Int.units_sq]⟩

omit hx a odd in
theorem inK_eq_of_mem {g} (h : g ∈ D.K) : Lines.inK D.K.toSubgroup g = ⟨g, h⟩ := dif_pos h

omit hx in
theorem isFin : x.T.IsFin fun g => η (B.toGal (Lines.inK _ g)) := by
  obtain ⟨k, h⟩ := exists_pow odd
  have one (g) (m : g ∈ D.K) (u : g ∈ B.U) : η (B.toGal (Lines.inK _ g)) = 1 := by rw [inK_eq_of_mem m, (B.toGal_eq_one (g := ⟨g, m⟩)).2 u, map_one]
  exact KuriharaNumbers.KuriharaLevel.isFin_of (fun g a h b => by simp only [inK_eq_of_mem a, inK_eq_of_mem b, inK_eq_of_mem (mul_mem a b), ← map_mul]; rfl) (fun _ _ => h _) B.U one
    fun w n g i m => one g m (a.unram w n ⟨i, m⟩)

omit odd in
theorem algebraMap_iw_eq_push (r) : algebraMap κ A (x.iwasawaTwist r) = algebraMap (Iwasawa X.Λbar D.Γ) A (Iwasawa.push X.Λbar (D.toTorus le_rfl a.level.pPlaces_subset) r) := by
  obtain ⟨π, h, e⟩ := hx.iw
  obtain rfl : π = D.toTorus le_rfl a.level.pPlaces_subset :=
    DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => (h g).trans (D.toTorus_toCl le_rfl a.level.pPlaces_subset g).symm)
  rw [e, ← IsScalarTower.algebraMap_apply]

theorem tw_iw_of (g : D.GK) : (tw x η).iwasawaTwist (Iwasawa.of X.Λbar (toCl _ x.T.S g)) = algebraMap _ A (Iwasawa.of X.Λbar (D.toΓ g)) * η (B.toGal g) := by
  have := (KuriharaNumbers.BoundaryTwist.isMul (x := x.map (algebraMap κ A)) (isFin a odd)).ch g g.2
  simp only [KuriharaNumbers.BoundaryTwist.ch, cl_coe, inK_eq_of_mem g.2] at this
  exact this.trans (congrArg (· * _) ((algebraMap_iw_eq_push hx a _).trans (by rw [Iwasawa.push_of, D.toTorus_toCl])))

theorem tw_iw_algebraMap (r : X.Λbar) : (tw x η).iwasawaTwist (algebraMap _ _ r) = algebraMap (Iwasawa X.Λbar D.Γ) A (algebraMap _ _ r) :=
  (RingHom.congr_fun (KuriharaNumbers.BoundaryTwist.coef_mul (x := x.map (algebraMap κ A)) (isFin a odd)) r).trans
    ((algebraMap_iw_eq_push hx a (algebraMap _ _ r)).trans (by rw [AlgHom.commutes]))

variable (b) in
theorem univ_map : (D.univ X.V b x.T.S).map (tw x η).iwasawaTwist = rep X.toSliceRing (LagrangianSigns.br A B b * η) := by
  ext g i j
  rw [R.Red.univ_map_apply, tw_iw_of hx a odd, tw_iw_algebraMap hx a odd, R.Red.coe_branch B]
  show _ = ((B.branchGal b (B.toGal g) : ℤ) * η (B.toGal g)) * algebraMap (Iwasawa X.Λbar D.Γ) A (R.Red.TwistedRepOverT X (pPlaces p) g i j)
  rw [R.Red.VT_apply_eq_of_mul_algebraMap, RingHom.map_mul]
  ring

theorem exists_finite : ∃ (A' : Type) (_ : CommRing A') (_ : CA.IsCNL A') (_ : Algebra (Iwasawa X.Λbar D.Γ) A') (_ : Algebra A' A)
    (_ : IsScalarTower (Iwasawa X.Λbar D.Γ) A' A) (_ : Module.Finite (Iwasawa X.Λbar D.Γ) A') (_ : IsLocalHom (algebraMap (Iwasawa X.Λbar D.Γ) A'))
    (j : Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S) →+* A'), IsLocalHom j ∧ ∀ r, (tw x η).f (algebraMap _ _ r) = algebraMap A' A (j r) := by
  have m := KuriharaNumbers.BoundaryTwist.isMul (x := x.map (algebraMap κ A)) (isFin a odd)
  obtain ⟨ν, k, h, e⟩ := isFin a odd
  exact KuriharaNumbers.Fn.exists_finite (k := k) ν (DFunLike.congr_fun h) m.pow
    ((toCl_surjective _ _).forall.2 fun g => by rw [← cl_coe, e g g.2]; exact m.ch g g.2)
    (Iwasawa.push X.Λbar (D.toTorus le_rfl a.level.pPlaces_subset)).toRingHom ⟨(Iwasawa.isLocalHom_push _).1⟩ (algebraMap_iw_eq_push hx a)

omit a odd in
theorem isUnit {r : Iwasawa X.Λbar D.Γ} (h : r ≠ 0) : IsUnit (algebraMap _ A r) := by
  rw [IsScalarTower.algebraMap_apply _ κ]; exact ((map_ne_zero_iff _ hx.inj).2 h).isUnit.map _

omit hx a odd in
theorem up_iw_eq_mapCoeff (y : KuriharaNumbers.BoundaryTwist D.B D.K X.Λbar A) (r) : (up y).iwasawaTwist r = y.iwasawaTwist (Iwasawa.mapCoeff _ (Ideal.Quotient.mk X.𝔓) r) := by
  simp [KuriharaNumbers.BoundaryTwist.iwasawaTwist, Edge.spec]

open IsLocalRing in
theorem near (r) (h : X.barAt le_rfl a.level.pPlaces_subset r ≠ 0) : IsUnit ((up (tw x η)).iwasawaTwist r) := by
  obtain ⟨k, hk⟩ := exists_pow odd
  have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (((residue A).comp (algebraMap (Iwasawa X.Λbar D.Γ) A)).comp (algebraMap X.Λbar _)), CharP.cast_eq_zero, RingHom.map_zero])
  have e := KuriharaNumbers.BoundaryTwist.mul_map (x := x.map (algebraMap κ A)) (isFin a odd) (residue A)
  rw [KuriharaNumbers.BoundaryTwist.mul_congr (η := residue A ∘ _) (η' := 1) _ fun g _ => iterateFrobenius_inj _ p k (by simp [iterateFrobenius_def, ← map_pow (residue A), hk]),
    KuriharaNumbers.BoundaryTwist.mul_one] at e
  have e (r) : residue A ((tw x η).iwasawaTwist r) = residue A (algebraMap κ A (x.iwasawaTwist r)) := RingHom.congr_fun (eq_of_heq (KuriharaNumbers.BoundaryTwist.mk.inj e).2) (algebraMap _ _ r)
  rw [up_iw_eq_mapCoeff, ← residue_ne_zero_iff_isUnit, e, residue_ne_zero_iff_isUnit, algebraMap_iw_eq_push hx a, Iwasawa.push_mapCoeff]
  exact isUnit hx h

omit hx odd in
theorem fixedPlaces_subset_level : D.pR ⊆ x.T.S := Set.union_subset a.level.pPlaces_subset a.R

variable (b) (hM : M.Layers) (t : Bool)
include hM

omit hx odd in
theorem H_axis (w) (n : w ∉ x.T.S) (φ : D.GK) (h : w.IsFrob D.K φ) :
    ((M.sys t b .K).H w).map (Ideal.Quotient.mk X.𝔓) = (X.V.twist (D.branch _ b) φ).charpolyRev := by
  rw [M.sys_frob t b .K (n <| a.level.pPlaces_subset ·) h, D.eulerPoly_map_char _ (CharP.cast_eq_zero X.Λbar p), hM.H_K,
    hM.H_axis w (n <| fixedPlaces_subset_level a ·) φ h, MatRep.twist_apply, R.LawsAux.charpolyRev_smul]

theorem thru (s : B.Splits Q) : (M.sys t b .K).Thru (up (tw x η)) (marksK Q) where
  odd := D.p_ne_two
  complex := D.K_complex
  norm := (hM.normRel t b .K fun _ => rfl).mono (fixedPlaces_subset_level a)
  const w n := (M.sys_const t b .K).trans (by rw [hM.H_K, hM.H_coeff_zero w (n <| fixedPlaces_subset_level a ·)])
  new := ⟨fun q => q.1.isDeep, fun q h => q.1.not_good (a.good _ ⟨h, q.1.notMem_pPlaces⟩),
    fun i j g hg e => Subtype.ext (s.distinct _ i.2 _ j.2 ⟨g, hg, e⟩)⟩
  root q := (congrArg _ (hM.heckePolynomial_eq_of_testPlace t b q)).trans (hM.eval_one_H_probe_eq_zero₂ q)
  one := fun ⟨q, m⟩ => by
    have := tw_iw_of hx a odd q.φK
    rw [show D.toΓ q.φK = 1 from q.toT_eq_one_of_mem_decomposition q.notMem_pPlaces q.isDeep.isFrob.mem_D,
      (B.toGal_eq_one (g := q.φK)).2 ((q.split_iff B).1 (s.split q m)), MonoidHom.map_one, RingHom.map_one, η.map_one, one_mul, ← cl_coe] at this
    exact (up_iw_eq_mapCoeff _ _).trans ((congrArg _ (Iwasawa.mapCoeff_of ..)).trans this)

theorem through (s : B.Splits Q) : (M.sys t b .K).Through (up (tw x η)) (marksK Q) := by
  have T := thru b hx a odd hM t s
  refine T.through (R.Slice.kuriharaRichHypotheses_of_isUnit le_rfl a.level.pPlaces_subset T.norm.base (H_axis b a hM t) R.Setting.memOpenSet_bot (near hx a odd))
    fun q => near hx a odd _ ?_
  have hq := (hM.simple_iff_derivative ⊥ q).1 (R.Setting.simple_bot q.1)
  rw [Polynomial.derivative_map, Polynomial.eval_one_map, ← hM.heckePolynomial_eq_of_testPlace t b] at hq
  rwa [R.Slice.barAt_apply, AlgHom.commutes, Iwasawa.mapCoeff_algebraMap]

end ResidualLeadingForm

theorem indep_cyc : Indep (Iwasawa X.Λbar D.Γ) (rep X.toSliceRing (LagrangianSigns.br A B b * η)) (cyc G (tw x η)) := by
  obtain ⟨A', _, _, _, _, _, _, _, j, _, hj⟩ := ResidualLeadingForm.exists_finite hx a odd
  have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)) := {}
  rw [← ResidualLeadingForm.univ_map b hx a odd]
  exact KuriharaNumbers.Fn.indep_of_finite ((G.indep x.T.S).map j (tw x η).f hj)

theorem lead_eq_num (hM : M.Layers) (t : Bool) (s : B.Splits Q) : ∃ (N : Mod X.toSliceRing Q x.T.S (LagrangianSigns.br A B b * η)) (u : Aˣ), ∀ J,
    (M.sys t b .K).lead (up (tw x η)) (marksK Q) J = u * N.num (marksK Q) (baseFieldRows A Q) (fun i => cyc G (tw x η) (t, i)) J := by
  obtain ⟨A', _, _, _, _, _, _, _, j, _, hj⟩ := ResidualLeadingForm.exists_finite hx a odd
  have T := ResidualLeadingForm.thru b hx a odd hM t s
  have T' := ResidualLeadingForm.through b hx a odd hM t s
  have W : R.Red.IsTw (Iwasawa X.Λbar D.Γ) (rep X.toSliceRing (LagrangianSigns.br A B b * η)) x.T.S _ :=
    (R.Red.isTw_base A X (isLevel_pPlaces _) fun q => q.notMem_pPlaces).twist a.anti _ a.level.pPlaces_subset a.level a.good
      fun g ⟨w, n, i⟩ => by rw [B.toGal_eq_one.2 (a.unram w n ⟨i, g.2⟩), map_one]
  have l (q : Q) := W.isLineMat (R.Red.simpleFor A X subset_rfl (fun q _ => R.Setting.simple_bot q) fun _ h => ResidualLeadingForm.isUnit hx (ne_zero_of_map h)) q.2
  simp only [← R.Red.inK_frobenius] at l
  obtain ⟨N⟩ := Rep.nonempty_lModel ⟨T.odd, T.complex, a.level, a.tame⟩ T.new W.rep l
  obtain ⟨N', e⟩ := KuriharaNumbers.Gal.exists_top (a.level.union (Lines.isPrimeSet_primes _ _)) (Z := x.T.S \ pPlaces p)
    (fun g m w h => ⟨a.level.stable g m w h.1, mt ((isLevel_pPlaces _).stable.smul_mem_iff m).1 h.2⟩) (fun _ h => .inl h.1)
    (W.rep.mono Set.subset_union_left) N (algebraMap _ A') (IsScalarTower.algebraMap_apply _ _ _)
  obtain ⟨u, h⟩ := T'.kuriharaNumber_eq_unit_mul_num a.tame (Ideal.Quotient.mk X.𝔓) (tw x η).f (fun _ => rfl) j hj (V := X.V.twist (D.branch _ b))
    (by apply R.Slice.KuriharaSlice.isRep_branch; exact a.level.pPlaces_subset) (by rw [← ResidualLeadingForm.univ_map b hx a odd, show (algebraMap A' A).comp j = (tw x η).iwasawaTwist from (RingHom.ext hj).symm]; rfl)
    (ResidualLeadingForm.H_axis b a hM t) l (c := fun i => cyc G (tw x η) (t, i)) (fun S le => by
      have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup S.S)) := {}
      obtain ⟨P, -, h, -⟩ := G.det S.S (a.R.trans le) (a.tame.mono (Set.diff_subset_diff_left le))
      obtain ⟨P', e⟩ := KuriharaNumbers.Fn.exists_detAt (KuriharaNumbers.Rg D.B X.Λbar S) P
      obtain ⟨v, c, -⟩ := G.indep S.S
      exact ⟨P', _, (h t).trans (.of_eq (e _)), fun k => ⟨Submodule.subset_span ⟨_, c _⟩,
        (KuriharaNumbers.Gal.chain_map _ _ _).symm.trans (congrArg _ (G.lower _ _ le _))⟩⟩) N'
  obtain ⟨v, hv⟩ : IsUnit (∏ i, (M.sys t b .K).cof (up (tw x η)) (marksK Q i)) := IsUnit.prod_univ_iff.2 T'.base.simple
  exact ⟨N, v * u, fun J => by rw [T.lead_eq_prod_mul_kuriharaNumber T', h, ← hv, ← mul_assoc]; exact congrArg _ (e _)⟩

end ArtinSoluble.L.LagrangianBundles.Tr
