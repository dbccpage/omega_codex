import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.TwistedForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ChangeOfVariable
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal IsFrob)
open LocalCorrespondence (lf)
open ArtinGalois.Fam (Tw IsAlmostSphericalCuspForm Lies HasEmbeddingParameter)

variable {K : Fld} [NumberField K] {η : Gal K →* ℂˣ} {n : ℕ} {φ φ' : RamanujanSelberg.G K n → ℂ}

theorem ex_lies (v : RamanujanSelberg.Pl K) : ∃ P, Lies P v := by
  haveI := v.isMaximal
  haveI : Algebra.IsIntegral (𝓞 K) Zb := ⟨fun x => (x.isIntegral).tower_top⟩
  obtain ⟨P, hP, ho⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K) Zb)]; exact bot_le)
  exact ⟨P, hP, ho⟩

def ideleCharacterCompDet (η : Gal K →* ℂˣ) : RamanujanSelberg.G K n →* ℂ := (Units.coeHom ℂ).comp ((ideleCharacterOfGalois η).comp GeneralLinearGroup.det)

theorem mv_eq (hη : IsOpen (η.ker : Set (Gal K))) (ψ : RamanujanSelberg.G K n → ℂ) :
    mv (MonoidHom.id _) (ideleCharacterCompDet η) ψ = ArtinGaloisProofs.e_tw.twist (frm_cusp hη) ψ :=
  funext fun g => by
    simp only [mv_apply, ArtinGaloisProofs.e_tw.twist, chr_frm hη, ideleCharacterCompDet, MonoidHom.id_apply]; rfl

def fz (η : Gal K →* ℂˣ) (w : RamanujanSelberg.Pl K) (a : Multiset ℂ) : Multiset ℂ :=
  a.map ((idv η w (ArtinGaloisProofs.e_tw.exists_unif w).choose : ℂ) * ·)

theorem good_tw (hη : IsOpen (η.ker : Set (Gal K))) :
    Good (n := n) (MonoidHom.id _) (ideleCharacterCompDet η) (Equiv.refl _) (fz η) where
  cusp ψ h := mv_eq hη ψ ▸ ArtinGaloisProofs.e_tw.cusp_twist _ h
  sat ψ := (eventually_localIdeleCharacter_unramified hη).mono fun w hw a ha => by
    rw [mv_eq hη, Equiv.refl_apply]
    exact ArtinGaloisProofs.e_tw.sat_twist (frm_cusp hη) ha (sat_frm hw (ArtinGaloisProofs.e_tw.exists_unif w).choose_spec)
  surj g := ⟨g, rfl⟩
  ne g := Units.ne_zero _

theorem fz_eq (hη : IsOpen (η.ker : Set (Gal K))) {w : RamanujanSelberg.Pl K}
    (hw : ∀ u : (w.adicCompletion K)ˣ, Valued.v (u : w.adicCompletion K) = 1 → idv η w u = 1)
    {P : Ideal Zb} (hP : Lies P w) {f : Gal K} (hf : IsFrob K P f) (a : Multiset ℂ) :
    fz η w a = a.map (· * (η f⁻¹ : ℂ)) := by
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [frob_val hP f hf hη hw (ArtinGaloisProofs.e_tw.exists_unif w).choose_spec, mul_comm]

theorem rel_of_tw (hη : IsOpen (η.ker : Set (Gal K))) (h : Tw η φ φ') : Rel (Equiv.refl _) (fz η) φ φ' := by
  filter_upwards [eventually_localIdeleCharacter_unramified hη, h] with w hw h1 a ha
  obtain ⟨P, hP⟩ := ex_lies w
  haveI := hP.1
  obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨f, hf⟩ : ∃ f : Gal K, IsFrob K P f := ⟨⟨g, hg.1⟩, hg⟩
  rw [fz_eq hη hw hP hf a]
  exact h1 P f a hP hf ha

theorem tw_ex (hη : IsOpen (η.ker : Set (Gal K))) (h : IsAlmostSphericalCuspForm φ) : ∃ φ', IsAlmostSphericalCuspForm φ' ∧ Tw η φ φ' := by
  refine ⟨mv (MonoidHom.id _) (ideleCharacterCompDet η) φ, (good_tw hη).cu h, ?_⟩
  filter_upwards [eventually_localIdeleCharacter_unramified hη, (good_tw hη).sat φ] with w hw h1 P f a hP hf ha
  rw [← fz_eq hη hw hP hf a]
  exact h1 a ha

theorem cdet_jInf_eq_one (hη : IsOpen (η.ker : Set (Gal K))) (w : InfinitePlace K) (hw : w.IsComplex) (x : GL (Fin n) ℂ) :
    ideleCharacterCompDet η (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) x) = 1 := by
  show ((ideleCharacterOfGalois η (GeneralLinearGroup.det _)) : ℂ) = 1
  set d : (RamanujanSelberg.Ad K)ˣ := GeneralLinearGroup.det
    (RamanujanSelberg.infinitePlaceEmbedding w (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw) x) with hd
  have hmap : ∀ {B : Type} [CommRing B] (q : RamanujanSelberg.Ad K →+* B),
      (∀ z : w.Completion, q ((Pi.single (M := fun w : InfinitePlace K => w.Completion) w z, 0) : RamanujanSelberg.Ad K) = 0) →
        q d = 1 := fun q hq => by
    rw [hd, GeneralLinearGroup.val_det_apply, RingHom.map_det]
    refine (congrArg Matrix.det (Matrix.ext fun a b => ?_)).trans Matrix.det_one
    show q ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) a b + _) = _
    rw [map_add]
    refine (congrArg (_ + ·) (hq _)).trans ?_
    rw [add_zero]
    by_cases e : a = b
    · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, map_zero]
  have h1 : adeleUnitsToIdele d = ((1, fun u => (Units.map (evC u).toMonoidHom d)), 1) := by
    refine Prod.ext (Prod.ext (funext fun u => Units.ext ?_) rfl) (Units.ext ?_)
    · refine hmap (evR u) fun z => ?_
      show InfinitePlace.Completion.extensionEmbeddingOfIsReal u.2 (Pi.single (M := fun w : InfinitePlace K => w.Completion) w z u.1) = 0
      rw [Pi.single_eq_of_ne, map_zero]
      exact fun h => (InfinitePlace.not_isReal_iff_isComplex.2 hw) (h ▸ u.2)
    · exact hmap (RingHom.snd _ _) fun z => rfl
  have h2 : ideleCharacterOfGalois η d = 1 := by
    show WeilDeligneTheory.hecke K η (adeleUnitsToIdele d) = 1
    rw [h1]
    exact (WeilDeligneTheory.hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr K (eta_cont hη)).2 _
  rw [h2, Units.val_one]

theorem inf_id {m : ℕ} (χ : Fin m → ℂ → ℂ) : InfMv (MonoidHom.id (GL (Fin m) ℂ)) id χ χ where
  ku _ h := h
  exp _ _ := rfl
  inv _ := rfl
  principalSeriesCompMemSpan _ h := Submodule.subset_span h

theorem tw_par (hη : IsOpen (η.ker : Set (Gal K))) (h : IsAlmostSphericalCuspForm φ) (h' : IsAlmostSphericalCuspForm φ') (t : Tw η φ φ') (e : K →+* ℂ)
    (P : Multiset (ℤ × ℂ)) (hP : HasEmbeddingParameter e φ P) : HasEmbeddingParameter e φ' P := by
  have main : ∀ (w : InfinitePlace K) (hw : w.IsComplex) Q, ArtinGalois.Aut.HasComplexLocalParameter w hw φ Q → ArtinGalois.Aut.HasComplexLocalParameter w hw φ' Q := by
    rintro w hw Q ⟨a, ha, rfl, hm⟩
    exact (good_tw hη).complexParameter_transfer h.2 (rel_of_tw hη t) h'.1.ne (θ := MonoidHom.id _) (d := id) (fun _ => rfl)
      (fun x => cdet_jInf_eq_one hη w hw x) (inf_id _) (fun _ hg => hg) ha hm
  exact fun w hw => ⟨fun he => main w hw _ ((hP w hw).1 he), fun he => main w hw _ ((hP w hw).2 he)⟩

def twIrr {x : LocalCorrespondence.LF} {m : ℕ} (σ : LocalCorrespondence.Irr x m) (χ : x.Kˣ →* ℂˣ) (hc : IsOpen {g : x.G m | χ (GeneralLinearGroup.det g) = 1}) :
    LocalCorrespondence.Irr x m where
  V := σ.V
  π :=
    { toFun := fun g => (χ (GeneralLinearGroup.det g) : ℂ) • σ.π g
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul]
        refine LinearMap.ext fun a => ?_
        simp [smul_smul, mul_comm] }
  smooth a := by
    let S : Subgroup (x.G m) :=
      { carrier := {g | ((χ (GeneralLinearGroup.det g) : ℂ) • σ.π g) a = a}
        one_mem' := by simp
        mul_mem' := fun {g h} hg hh => by
          simp only [Set.mem_setOf_eq, LinearMap.smul_apply, map_mul, Units.val_mul, Module.End.mul_apply] at hg hh ⊢
          rw [mul_smul, ← map_smul, hh, hg]
        inv_mem' := fun {g} hg => by
          simp only [Set.mem_setOf_eq, LinearMap.smul_apply, map_inv, Units.val_inv_eq_inv_val] at hg ⊢
          conv_lhs => rw [← hg]
          rw [map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul, ← Module.End.mul_apply,
            ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
    refine Subgroup.isOpen_of_mem_nhds S (g := 1) (Filter.mem_of_superset
      ((hc.inter (σ.smooth a)).mem_nhds ⟨by simp, by simp⟩) fun g ⟨h1, h2⟩ => ?_)
    show ((χ (GeneralLinearGroup.det g) : ℂ) • σ.π g) a = a
    rw [LinearMap.smul_apply, show χ (GeneralLinearGroup.det g) = 1 from h1, Units.val_one, one_smul]
    exact h2
  irr := by
    haveI := σ.irr
    refine (OrderIso.isSimpleOrder_iff (β := Subrepresentation σ.π)
      { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
          have := S.toSubmodule.smul_mem ((χ (GeneralLinearGroup.det g) : ℂ))⁻¹ (S.apply_mem_toSubmodule g hv)
          simpa [smul_smul] using this⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule g hv)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }).2 σ.irr

theorem tw_wd {x : LocalCorrespondence.LF} {m : ℕ} (V : LocalCorrespondence.WD x m) (c : x.W →* ℂˣ) (hc : IsOpen {w | c w = 1}) :
    ∃ V' : LocalCorrespondence.WD x m, V'.N = V.N ∧ ∀ w, V'.ρ w = (c w : ℂ) • V.ρ w := by
  refine ⟨{ ρ := { toFun := fun w => (c w : ℂ) • V.ρ w, map_one' := by simp,
                   map_mul' := fun a b => by simp [smul_smul, mul_comm] }
            N := V.N, nil := V.nil, smooth := ?_, rel := fun w => ?_, ss := fun w => ?_ }, rfl, fun _ => rfl⟩
  · refine Subgroup.isOpen_of_mem_nhds (MonoidHom.ker _) (g := 1) (Filter.mem_of_superset
      ((hc.inter V.smooth).mem_nhds ⟨map_one c, map_one V.ρ⟩) fun w ⟨h1, h2⟩ => ?_)
    show (c w : ℂ) • V.ρ w = 1
    rw [show c w = 1 from h1, show V.ρ w = 1 from h2, Units.val_one, one_smul]
  · show ((c w : ℂ) • V.ρ w) * V.N = LocalCorrespondence.LF.nrm 1 w • (V.N * ((c w : ℂ) • V.ρ w))
    rw [smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]
  · show Module.End.IsSemisimple ((c w : ℂ) • V.ρ w).mulVecLin
    rw [show ((c w : ℂ) • V.ρ w).mulVecLin = (c w : ℂ) • (V.ρ w).mulVecLin from map_smul Matrix.toLin' _ _]
    exact Module.End.IsSemisimple_smul _ (V.ss w)

set_option maxHeartbeats 800000 in
theorem localIdeleCharacter_artin (hη : IsOpen (η.ker : Set (Gal K))) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (w : RamanujanSelberg.Pl K)
    (i : Qb →+* (lf w).Kb) (hi : RegularReciprocity.St.Over w i) (u : (lf w).W) (g : Gal K) (hu : RegularReciprocity.St.IsWeilGroupImage i u g) :
    idv η w (a (lf w) u) = η g := by
  obtain ⟨P, hP⟩ := ex_lies w
  obtain ⟨hm, ho⟩ := hP
  let pt : WeilDeligneTheory.Pt := ⟨K, inferInstance, w, P, hm, ho⟩
  obtain ⟨ι, hι⟩ := LocalCorrespondence.dw4.1 (lf w) pt (RingEquiv.refl _) ⟨fun _ => rfl, rfl⟩
  let M := hι.toModel₂ LocalCorrespondence.Fin0.dw3
  obtain ⟨s, hs⟩ := LocalCorrespondence.emb (lf w) i ι
  have hsK : s ∈ Gal K := fun ⟨x, hx⟩ => by
    refine ι.injective ?_
    show ι (s x) = ι x
    rw [← hs]
    exact (hi ⟨x, hx⟩).trans (hι.alg ⟨x, hx⟩).symm
  have he : ((M.θ u : pt.W) : AbsGaloisRat) = s * g * s⁻¹ := by
    refine AlgEquiv.ext fun z => ι.injective ?_
    show M.ι ((M.θ u : AbsGaloisRat) z) = ι (s ((g : AbsGaloisRat) (s⁻¹ z)))
    rw [M.eq, ← hs, hu, hs]
    show u.1.1 (ι z) = u.1.1 (ι (s (s⁻¹ z)))
    exact congrArg _ (congrArg _ (AlgEquiv.apply_symm_apply s z).symm)
  have h1 := localIdeleCharacter_reciprocity (η := η) hη hm ho (M.θ u) (⟨s, hsK⟩ * g * ⟨s, hsK⟩⁻¹) he.symm
  have h2 : a (lf w) u = WeilDeligneTheory.weilReciprocityMap pt (M.θ u) := Units.ext (LocalCorrespondence.Fin0.artin_reciprocity_aux_holds LocalCorrespondence.dic.ov a ha (lf w) M u)
  rw [h2]
  refine h1.trans ?_
  rw [map_mul, map_mul, map_inv, mul_comm (η ⟨s, hsK⟩), mul_assoc, mul_inv_cancel, mul_one]

end ArtinGaloisProofs.F8B_tw
