import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.IdeleCharacterData
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.SchwartzFourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleClassRepresentatives.CongruenceSubgroup
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.ReadingsOpen
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K]

abbrev dt : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 →* (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := Matrix.GeneralLinearGroup.det

def scal : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 := Units.map (Matrix.scalar (Fin 1) : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).toMonoidHom

theorem ideleDet_val_eq_entry (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : (dt x).val = x.val 0 0 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]

theorem mat_ext {y z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)} (h : ∀ w, y 0 0 w = z 0 0 w) : y = z := Matrix.ext fun i j => by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact Ad.ev_ext h

theorem mat_mul (x y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (x * y) 0 0 w = x 0 0 w * y 0 0 w := by
  rw [Matrix.mul_apply, Fin.sum_univ_one]; rfl

theorem dt_scal_eq_self (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : dt (scal y) = y := Units.ext (by rw [ideleDet_val_eq_entry]; simp [scal])

theorem scalar_ideleDet (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : scal (dt x) = x := Units.ext (Matrix.ext fun i j => by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← ideleDet_val_eq_entry, ← ideleDet_val_eq_entry, dt_scal_eq_self])

theorem dt_injective : Function.Injective (dt (K := K)) := fun x y h => by rw [← scalar_ideleDet x, h, scalar_ideleDet]

theorem val_at (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : x.val 0 0 w = (loc w (dt x) : w.adicCompletion K) := by
  rw [loc_val, ideleDet_val_eq_entry]

theorem det_cpt (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : Matrix.GeneralLinearGroup.det (ArtinGalois.Z.cpt w x) = loc w (dt x) := Units.ext (by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one, loc_val, ideleDet_val_eq_entry]
  rfl)

theorem det_inj {R : Type} [CommRing R] {g h : GL (Fin 1) R}
    (e : Matrix.GeneralLinearGroup.det g = Matrix.GeneralLinearGroup.det h) : g = h := Units.ext (Matrix.ext fun i j => by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.det_fin_one] using congrArg Units.val e)

theorem dt_iK_eq_principalIdele (l : Kˣ) : dt (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)) = ArtinAllFieldsProofs.Z.X.principalIdele K l := Units.ext (by
  rw [ideleDet_val_eq_entry]
  show algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) ((Matrix.scalar (Fin 1) (l : K)) 0 0) = algebraMap K (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) (l : K)
  simp)

theorem glOne_det (g : GL (Fin 1) K) : ArtinAllFieldsProofs.Z.X.gl1 (Matrix.GeneralLinearGroup.det g) = g := det_inj (Units.ext (by
  simp [ArtinAllFieldsProofs.Z.X.gl1]))

theorem finiteIdeleNorm_ideleDet (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : finiteIdeleNorm (dt a) = ArtinAllFieldsProofs.Z.X.absA a := by
  rw [finiteIdeleNorm_def]
  exact finprod_congr fun w => by rw [← det_cpt]; rfl

def LocalDeterminantGroup (Uw : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    Subgroup (w.adicCompletion K)ˣ := (Uw w).map Matrix.GeneralLinearGroup.det

variable {Uw : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))} {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)}

theorem mem_U (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : x ∈ U ↔ dt x ∈ IdelesWithComponentsIn (LocalDeterminantGroup Uw) := by
  rw [hm, mem_idelesWithComponentsIn]
  exact forall_congr' fun w => ⟨fun h => ⟨_, h, det_cpt x w⟩, fun ⟨g, hg, e⟩ => by
    rwa [← det_inj (e.trans (det_cpt x w).symm)]⟩

theorem mem_scal (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : scal y ∈ U ↔ y ∈ IdelesWithComponentsIn (LocalDeterminantGroup Uw) := by
  rw [mem_U hm, dt_scal_eq_self]

theorem mem_localDeterminantGroup (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (u : (w.adicCompletion K)ˣ) :
    u ∈ LocalDeterminantGroup Uw w ↔ scal (localIdeleHom₂ w u) ∈ U := by
  rw [mem_scal hm, mem_idelesWithComponentsIn]
  refine ⟨fun h v => ?_, fun h => by have := h w; rwa [localComponent_localIdele_self] at this⟩
  rcases eq_or_ne v w with rfl | hv
  · rwa [localComponent_localIdele_self]
  · rw [localComponent_localIdele_of_ne hv]; exact one_mem _

theorem isOpen_localDeterminantGroup (hU : ArtinAllFieldsProofs.Z.X.IsOpenIn U) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    IsOpen (LocalDeterminantGroup Uw w : Set (w.adicCompletion K)ˣ) := by
  rw [show (LocalDeterminantGroup Uw w : Set (w.adicCompletion K)ˣ) = (fun u => scal (localIdeleHom₂ w u)) ⁻¹' (U : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) from
    Set.ext fun u => mem_localDeterminantGroup hm w u]
  have hc : Continuous (Matrix.scalar (Fin 1) : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) :=
    continuous_pi fun i => continuous_pi fun j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact continuous_id
  exact hU.1.preimage ((Continuous.units_map _ hc).comp (continuous_localIdele w))

theorem valuation_eq_one_of_mem_Vl (hU : ArtinAllFieldsProofs.Z.X.IsOpenIn U) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)
    (u : (w.adicCompletion K)ˣ) (hu : u ∈ LocalDeterminantGroup Uw w) : Valued.v (u : w.adicCompletion K) = 1 := by
  have h := (ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.mem_integralGLOne_iff_valued_eq_one w _).1 (hU.2 _ ((mem_localDeterminantGroup hm w u).1 hu) w)
  rwa [← Matrix.det_fin_one (ArtinGalois.Z.cpt w (scal (localIdeleHom₂ w u))).val, ← Matrix.GeneralLinearGroup.val_det_apply, det_cpt, dt_scal_eq_self,
    localComponent_localIdele_self] at h

theorem mem_Vl_of_valuation_eq_one {S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} (hout : ∀ w, w ∉ S → Uw w = RamanujanSelberg.KO w 1) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (hw : w ∉ S)
    (u : (w.adicCompletion K)ˣ) (hu : Valued.v (u : w.adicCompletion K) = 1) : u ∈ LocalDeterminantGroup Uw w := by
  refine ⟨Units.map (Matrix.scalar (Fin 1) : w.adicCompletion K →+* _).toMonoidHom u, ?_, Units.ext (by simp)⟩
  rw [SetLike.mem_coe, hout w hw, ArtinAllFieldsLemmas.IdeleCongruenceSubgroup₃.mem_integralGLOne_iff_valued_eq_one]
  simpa using hu

theorem gamma_comap (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) :
    U.comap ((ArtinGalois.Z.iK K 1).comp ArtinAllFieldsProofs.Z.X.gl1) = (IdelesWithComponentsIn (LocalDeterminantGroup Uw)).comap (ArtinAllFieldsProofs.Z.X.principalIdele K) := Subgroup.ext fun l => by
  simp only [Subgroup.mem_comap, MonoidHom.comp_apply, mem_U hm, dt_iK_eq_principalIdele]

theorem mem_sup (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :
    x ∈ (ArtinGalois.Z.iK K 1).range ⊔ U ↔ dt x ∈ (ArtinAllFieldsProofs.Z.X.principalIdele K).range ⊔ IdelesWithComponentsIn (LocalDeterminantGroup Uw) := by
  have h1 : (ArtinGalois.Z.iK K 1).range.map dt = (ArtinAllFieldsProofs.Z.X.principalIdele K).range := Subgroup.ext fun y => by
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨Matrix.GeneralLinearGroup.det g, by rw [← dt_iK_eq_principalIdele, glOne_det]⟩
    · rintro ⟨l, rfl⟩
      exact ⟨_, ⟨ArtinAllFieldsProofs.Z.X.gl1 l, rfl⟩, dt_iK_eq_principalIdele l⟩
  have h2 : U.map dt = IdelesWithComponentsIn (LocalDeterminantGroup Uw) := Subgroup.ext fun y =>
    ⟨fun ⟨u, hu, e⟩ => e ▸ (mem_U hm u).1 hu, fun h => ⟨scal y, (mem_scal hm y).2 h, dt_scal_eq_self y⟩⟩
  rw [← h1, ← h2, ← Subgroup.map_sup]
  exact (Subgroup.mem_map_iff_mem dt_injective).symm

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {S P : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)} {χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ}
  {k : (K →+* ℂ) → ℤ} {V : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (w.adicCompletion K)ˣ}

def hloc (D : Dat ι χ k V) (P : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : w.adicCompletion K → ℂ :=
  if w ∈ P then fU (V w) (D.cW w) else fU (V w) (D.cW w)⁻¹

theorem restrictedChar_coe_of_mem {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (W : Subgroup (w.adicCompletion K)ˣ) (c : (w.adicCompletion K)ˣ →* ℂˣ) {u : (w.adicCompletion K)ˣ}
    (hu : u ∈ W) : fU W c (u : w.adicCompletion K) = (c u : ℂ) := by
  rw [fU, cfun_units_val, show ind W (u : w.adicCompletion K) = 1 from Set.indicator_of_mem (Set.mem_image_of_mem _ hu) _, one_mul]

theorem hA_eq (D : Dat ι χ k (LocalDeterminantGroup Uw)) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) (hP : P ⊆ S) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)
    (ha : ∀ w ∈ S, loc w (dt a) = 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)) :
    ArtinAllFieldsProofs.Z.X.hA ι S P U a χ k y =
      if ∀ w, w ∉ S → Valued.v (y 0 0 w * ((loc w (dt a))⁻¹ : (w.adicCompletion K)ˣ)) ≤ 1 then
        (D.C (dt a))⁻¹ * ∏ w ∈ D.fin.toFinset, hloc D P w (y 0 0 w) else 0 := by
  let z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) := y * a⁻¹.val
  have hz : ∀ w, z 0 0 w = y 0 0 w * ((loc w (dt a))⁻¹ : (w.adicCompletion K)ˣ) := fun w => by
    rw [mat_mul, val_at, map_inv, map_inv]
  have hzS : ∀ w ∈ S, z 0 0 w = y 0 0 w := fun w hw => by rw [hz, ha w hw, inv_one, Units.val_one, mul_one]
  have hint : z ∈ ArtinSoluble.X.Katz.integralMatricesOff S ↔ ∀ w, w ∉ S → Valued.v (y 0 0 w * ((loc w (dt a))⁻¹ : (w.adicCompletion K)ˣ)) ≤ 1 := by
    refine forall₂_congr fun w _ => ⟨fun h => ?_, fun h i j => ?_⟩
    · have := Valued.toNormedField.norm_le_one_iff.1 (h 0 0)
      rwa [hz] at this
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact Valued.toNormedField.norm_le_one_iff.2 (by rw [hz]; exact h)
  have hread : ∀ x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, ArtinSoluble.X.Katz.Reads S P x z ↔ ∀ w ∈ S, z 0 0 w =
      (((if w ∈ P then (loc w (dt x))⁻¹ else loc w (dt x)) : (w.adicCompletion K)ˣ) : w.adicCompletion K) := fun x => by
    rw [ArtinAllFieldsLemmas.LinearFormBound.reads_iff]
    refine forall₂_congr fun w _ => ?_
    rw [val_at, val_at, map_inv, map_inv]
    split_ifs <;> rfl
  by_cases hb : ArtinAllFieldsProofs.Z.X.InBox S P U a y
  · obtain ⟨hi, hr⟩ := hb.choose_spec
    rw [ArtinAllFieldsProofs.Z.X.hA, dif_pos hb, if_pos (hint.1 hi)]
    generalize hb.choose = x at hr ⊢
    have hxV : ∀ w, loc w (dt x.1) ∈ LocalDeterminantGroup Uw w := fun w => mem_idelesWithComponentsIn.1 ((mem_U hm x.1).1 x.2) w
    show ArtinAllFieldsProofs.Z.inv ι ((smH ι χ k (dt (a * x.1))))⁻¹ = _
    rw [← D.ι_C, ← map_inv₀, inv_apply, map_mul, map_mul, mul_inv]
    congr 1
    rw [D.C_prod, finprod_eq_prod_of_mulSupport_subset _ (s := D.fin.toFinset) fun w hw => by
      by_contra hw'
      rw [Set.Finite.coe_toFinset] at hw'
      exact hw (show (D.cW w (loc w (dt x.1)) : ℂ) = 1 by rw [D.localComponent_eq_one_of_notMem hw' (D.unit w _ (hxV w)), Units.val_one]), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwS := D.fin.mem_toFinset.1 hw
    rw [← hzS w hwS, (hread x.1).1 hr w hwS, hloc]
    by_cases hwP : w ∈ P
    · rw [if_pos hwP, if_pos hwP, restrictedChar_coe_of_mem _ _ (inv_mem (hxV w)), map_inv, Units.val_inv_eq_inv_val]
    · rw [if_neg hwP, if_neg hwP, restrictedChar_coe_of_mem _ _ (hxV w), MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
  · rw [ArtinAllFieldsProofs.Z.X.hA, dif_neg hb]
    split_ifs with hi
    · refine (mul_eq_zero.2 (Or.inr (Finset.prod_eq_zero_iff.2 ?_))).symm
      by_contra hne
      push Not at hne
      have hex : ∀ w ∈ S, ∃ u ∈ LocalDeterminantGroup Uw w, z 0 0 w = (u : w.adicCompletion K) := fun w hw => by
        have h := hne w (D.fin.mem_toFinset.2 hw)
        rw [hzS w hw]
        by_contra hn
        refine h ?_
        have hz0 : y 0 0 w ∉ Units.val '' (LocalDeterminantGroup Uw w : Set (w.adicCompletion K)ˣ) := fun ⟨u, hu, e⟩ => hn ⟨u, hu, e.symm⟩
        rw [hloc]; split_ifs <;> exact restrictedChar_eq_zero_of_notMem _ hz0
      choose u hu he using hex
      let xd : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := ∏ w : D.fin.toFinset, localIdeleHom₂ w.1
        (if w.1 ∈ P then (u w.1 (D.fin.mem_toFinset.1 w.2))⁻¹ else u w.1 (D.fin.mem_toFinset.1 w.2))
      have hloc' : ∀ v, ∀ hv : v ∈ S, loc v xd = if v ∈ P then (u v hv)⁻¹ else u v hv := fun v hv => by
        rw [map_prod, Finset.prod_eq_single ⟨v, D.fin.mem_toFinset.2 hv⟩
          (fun b _ hb => localComponent_localIdele_of_ne (fun e => hb (Subtype.ext e.symm)) _) (by simp), localComponent_localIdele_self]
      have hxU : scal xd ∈ U := (mem_scal hm xd).2 (mem_idelesWithComponentsIn.2 fun v => by
        by_cases hv : v ∈ S
        · rw [hloc' v hv]; split_ifs
          · exact inv_mem (hu v hv)
          · exact hu v hv
        · rw [map_prod, Finset.prod_eq_one fun b _ => localComponent_localIdele_of_ne (fun e => hv (by rw [e]; exact D.fin.mem_toFinset.1 b.2)) _]
          exact one_mem _)
      refine hb ⟨⟨scal xd, hxU⟩, hint.2 hi, (hread _).2 fun w hw => ?_⟩
      rw [dt_scal_eq_self, hloc' w hw, he w hw]
      split_ifs <;> simp
    · rfl

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
