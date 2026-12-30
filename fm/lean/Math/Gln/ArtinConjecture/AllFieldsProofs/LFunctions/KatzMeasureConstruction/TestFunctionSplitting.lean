import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.SmoothPartLocallyConstant
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzTestFunctionSplitting
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X

variable {K : Type} [Field K] [NumberField K] {S T : Set (FinitePlaceType K)}

abbrev dt (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : (FiniteAdeles₆ K)ˣ := Matrix.GeneralLinearGroup.det x

def sc : (FiniteAdeles₆ K)ˣ →* ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 := Units.map (Matrix.scalar (Fin 1) : FiniteAdeles₆ K →+* ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)).toMonoidHom

theorem ideleDet_val (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : (dt x).val = x.val 0 0 := Matrix.det_fin_one _

theorem dt_inv_val_eq_entry (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : ((dt x)⁻¹).val = (x⁻¹).val 0 0 := by
  rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]

theorem ideleDet_scalar (r : (FiniteAdeles₆ K)ˣ) : dt (sc r) = r := Units.ext ((ideleDet_val _).trans (by simp [sc]))

theorem dt_val_eq_one_of_component_eq_one {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {w : FinitePlaceType K} (h : ArtinGalois.Z.cpt w a = 1) : (dt a).val w = 1 := by
  rw [ideleDet_val]
  have : (a.val 0 0) w = (1 : Matrix (Fin 1) (Fin 1) (w.adicCompletion K)) 0 0 :=
    congrArg (fun g : GL (Fin 1) (w.adicCompletion K) => g.val 0 0) h
  simpa using this

theorem valuation_dt_eq_one {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hx : x ∈ U) (w : FinitePlaceType K) :
    Valued.v ((dt x).val w) = 1 := by
  obtain ⟨g, hg⟩ := hU.2 x hx w
  obtain ⟨g', hg'⟩ := hU.2 x⁻¹ (U.inv_mem hx) w
  have h1 : Valued.v ((dt x).val w) ≤ 1 := by
    rw [ideleDet_val]
    have e : (g.val 0 0).val = (x.val 0 0) w :=
      congrArg (fun q : GL (Fin 1) (w.adicCompletion K) => q.val 0 0) hg
    rw [← e]; exact (g.val 0 0).2
  have h2 : Valued.v (((dt x)⁻¹).val w) ≤ 1 := by
    rw [dt_inv_val_eq_entry]
    have e : (g'.val 0 0).val = ((x⁻¹).val 0 0) w :=
      congrArg (fun q : GL (Fin 1) (w.adicCompletion K) => q.val 0 0) hg'
    rw [← e]; exact (g'.val 0 0).2
  rw [inv_apply', map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using apply_ne (dt x) w))] at h2
  exact le_antisymm h1 h2

def good (S : Set (FinitePlaceType K)) : Set (FiniteAdeles₆ K) :=
  {z | z ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∧ ∀ w ∈ S, Valued.v (z w) = 1}

theorem isClopen_good (hS : S.Finite) : IsClopen (good S) := by
  have hi : IsClopen (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₆ K)) :=
    ⟨ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.isClosed, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂⟩
  have hw : ∀ w : FinitePlaceType K, IsClopen {z : FiniteAdeles₆ K | Valued.v (z w) = 1} := fun w => by
    have : {z : FiniteAdeles₆ K | Valued.v (z w) = 1} = (ArtinSoluble.Z.K.Ad.ev w) ⁻¹' (Metric.sphere 0 1) := by
      ext z
      change Valued.v (z w) = 1 ↔ z w ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, le_antisymm_iff, le_antisymm_iff, Valued.toNormedField.norm_le_one_iff,
        Valued.toNormedField.one_le_norm_iff]
    rw [this]
    exact ⟨Metric.isClosed_sphere.preimage (ArtinSoluble.Z.K.Ad.continuous_ev w),
      (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage (ArtinSoluble.Z.K.Ad.continuous_ev w)⟩
  have : good S = (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (FiniteAdeles₆ K)) ∩ ⋂ w ∈ S, {z : FiniteAdeles₆ K | Valued.v (z w) = 1} := by
    ext z; simp [good]
  rw [this]
  exact hi.inter (hS.isClopen_biInter fun w _ => hw w)

def comp' (T : Set (FinitePlaceType K)) (z : good S) (w : FinitePlaceType K) : (w.adicCompletionIntegers K : Set (w.adicCompletion K)) :=
  if hw : w ∈ S then
    if w ∈ T then ⟨(z.1 w)⁻¹, le_of_eq (show Valued.v ((z.1 w)⁻¹) = 1 by rw [map_inv₀, z.2.2 w hw, inv_one])⟩
    else ⟨z.1 w, (z.2.2 w hw).le⟩
  else ⟨1, one_mem _⟩

theorem comp'_val (T : Set (FinitePlaceType K)) (z : good S) (w : FinitePlaceType K) :
    (comp' T z w).1 = if w ∈ S then (if w ∈ T then (z.1 w)⁻¹ else z.1 w) else 1 := by
  unfold comp'; split_ifs <;> rfl

theorem continuous_comp' (T : Set (FinitePlaceType K)) : Continuous (comp' (S := S) T) := by
  refine continuous_pi fun w => Continuous.subtype_mk ?_ (fun z => (comp' T z w).2)
  have c : Continuous fun z : good S => z.1 w := (ArtinSoluble.Z.K.Ad.continuous_ev w).comp continuous_subtype_val
  simp only [comp'_val]
  split_ifs with h h'
  · exact c.inv₀ fun z e => by simpa [e] using z.2.2 w h
  · exact c
  · exact continuous_const

def rd (T : Set (FinitePlaceType K)) (z : good S) : (FiniteAdeles₆ K)ˣ where
  val := ArtinSoluble.Z.K.Ad.str (comp' T z)
  inv := ArtinSoluble.Z.K.Ad.str (comp' Tᶜ z)
  val_inv := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_mul, map_one]
    change (comp' T z w).1 * (comp' Tᶜ z w).1 = 1
    rw [comp'_val, comp'_val]
    by_cases hw : w ∈ S
    · have : z.1 w ≠ 0 := fun e => by simpa [e] using z.2.2 w hw
      by_cases hT : w ∈ T <;> simp [hw, hT, this]
    · simp [hw]
  inv_val := ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    rw [map_mul, map_one]
    change (comp' Tᶜ z w).1 * (comp' T z w).1 = 1
    rw [comp'_val, comp'_val]
    by_cases hw : w ∈ S
    · have : z.1 w ≠ 0 := fun e => by simpa [e] using z.2.2 w hw
      by_cases hT : w ∈ T <;> simp [hw, hT, this]
    · simp [hw]

theorem readingIdele_apply (T : Set (FinitePlaceType K)) (z : good S) (w : FinitePlaceType K) :
    (rd T z).val w = if w ∈ S then (if w ∈ T then (z.1 w)⁻¹ else z.1 w) else 1 := comp'_val T z w

theorem continuous_readingIdele (T : Set (FinitePlaceType K)) : Continuous (rd (S := S) T) :=
  Units.continuous_iff.2 ⟨ArtinSoluble.Z.K.Ad.continuous_str.comp (continuous_comp' T),
    ArtinSoluble.Z.K.Ad.continuous_str.comp (continuous_comp' Tᶜ)⟩

def agree (S : Set (FinitePlaceType K)) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)) : Subgroup (FiniteAdeles₆ K)ˣ where
  carrier := {r | ∃ x ∈ U, ∀ w ∈ S, r.val w = (dt x).val w}
  one_mem' := ⟨1, U.one_mem, fun w _ => by rw [show dt (1 : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) = 1 from map_one _]⟩
  mul_mem' := by
    rintro r r' ⟨x, hx, e⟩ ⟨x', hx', e'⟩
    exact ⟨x * x', U.mul_mem hx hx', fun w hw => by
      rw [show dt (x * x') = dt x * dt x' from map_mul _ _ _, mul_apply', mul_apply', e w hw, e' w hw]⟩
  inv_mem' := by
    rintro r ⟨x, hx, e⟩
    exact ⟨x⁻¹, U.inv_mem hx, fun w hw => by
      rw [show dt x⁻¹ = (dt x)⁻¹ from map_inv _ _, inv_apply', inv_apply', e w hw]⟩

theorem isClopen_agree {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) : IsClopen (agree S U : Set (FiniteAdeles₆ K)ˣ) := by
  have c : Continuous (sc (K := K)) := Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal
  have o : IsOpen (agree S U : Set (FiniteAdeles₆ K)ˣ) :=
    Subgroup.isOpen_mono (H₁ := U.comap sc) (fun r hr => ⟨sc r, hr, fun w _ => by rw [ideleDet_scalar]⟩) (hU.1.preimage c)
  exact ⟨Subgroup.isClosed_of_isOpen _ o, o⟩

def zf (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : FiniteAdeles₆ K := y 0 0 * ((dt a)⁻¹).val

theorem mul_inv_entry_eq_zf (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : (y * a⁻¹.val) 0 0 = zf a y := by
  rw [zf, dt_inv_val_eq_entry, Matrix.mul_apply, Fin.sum_univ_one]

theorem adelicEntry_apply_of_component_eq_one {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) {w : FinitePlaceType K} (h : ArtinGalois.Z.cpt w a = 1) :
    zf a y w = y 0 0 w := by
  change y 0 0 w * ((dt a)⁻¹).val w = _
  rw [inv_apply', dt_val_eq_one_of_component_eq_one h, inv_one, mul_one]

theorem reads_iff (S T : Set (FinitePlaceType K)) (x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    ArtinSoluble.X.Katz.Reads S T x z ↔ ∀ w ∈ S, z 0 0 w = if w ∈ T then ((dt x).val w)⁻¹ else (dt x).val w := by
  have key : ∀ w, ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.X.Katz.mix T x⁻¹.val x.val 0 0) =
      if w ∈ T then ((dt x).val w)⁻¹ else (dt x).val w := fun w => by
    rw [← inv_apply', dt_inv_val_eq_entry, ideleDet_val]
    change ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.Z.K.idem T * x⁻¹.val 0 0 + ArtinSoluble.Z.K.idem Tᶜ * x.val 0 0) =
      if w ∈ T then ArtinSoluble.Z.K.Ad.ev w (x⁻¹.val 0 0) else ArtinSoluble.Z.K.Ad.ev w (x.val 0 0)
    rw [map_add, map_mul, map_mul]
    by_cases hT : w ∈ T <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, hT]
  constructor
  · intro h w hw
    have := congrArg (fun m : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K) => ArtinSoluble.Z.K.Ad.ev w (m 0 0)) h
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, if_pos hw, one_mul, key] at this
    exact this
  · intro h
    refine Matrix.ext fun i j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    rw [map_mul, map_mul, key, ArtinSoluble.Z.K.Ad.ev_idem]
    by_cases hw : w ∈ S
    · exact congrArg _ (h w hw)
    · simp [hw]

theorem exists_readingIdele_eq_det {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) {x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} (hx : x ∈ U)
    {z : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)} (hi : z ∈ ArtinSoluble.X.Katz.integralMatricesOff S) (hr : ArtinSoluble.X.Katz.Reads S T x z) :
    ∃ h : z 0 0 ∈ good S, ∀ w ∈ S, (rd T ⟨z 0 0, h⟩).val w = (dt x).val w := by
  rw [reads_iff] at hr
  have hv : ∀ w ∈ S, Valued.v (z 0 0 w) = 1 := fun w hw => by
    rw [hr w hw]; split_ifs
    · rw [map_inv₀, valuation_dt_eq_one hU hx w, inv_one]
    · exact valuation_dt_eq_one hU hx w
  refine ⟨⟨fun w => ?_, hv⟩, fun w hw => ?_⟩
  · by_cases hw : w ∈ S
    · exact (hv w hw).le
    · exact Valued.toNormedField.norm_le_one_iff.1 (hi w hw 0 0)
  · rw [readingIdele_apply, if_pos hw]
    by_cases hT : w ∈ T <;> simp [hr w hw, hT]

theorem inBox_iff {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    InBox S T U a y ↔ ∃ h : zf a y ∈ good S, rd T ⟨zf a y, h⟩ ∈ agree S U := by
  constructor
  · rintro ⟨x, hi, hr⟩
    obtain ⟨h, e⟩ := exists_readingIdele_eq_det hU x.2 hi hr
    simp only [mul_inv_entry_eq_zf] at h e
    exact ⟨h, x.1, x.2, e⟩
  · rintro ⟨h, x, hx, e⟩
    refine ⟨⟨x, hx⟩, fun w hw i j => ?_, (reads_iff _ _ _ _).2 fun w hw => ?_⟩
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      refine Valued.toNormedField.norm_le_one_iff.2 ?_
      rw [mul_inv_entry_eq_zf]; exact h.1 w
    · rw [mul_inv_entry_eq_zf, ← e w hw, readingIdele_apply, if_pos hw]
      by_cases hT : w ∈ T <;> simp [hT]

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
variable [Algebra E K] {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}

theorem hA_eq (lev : IsLevel ι E ιE K S) {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)
    (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) : hA ι S T U a χ k y =
      if h : zf a y ∈ good S then
        (if rd T ⟨zf a y, h⟩ ∈ agree S U then inv ι (sm ι χ k (dt a) * sm ι χ k (rd T ⟨zf a y, h⟩))⁻¹ else 0)
      else 0 := by
  by_cases hb : InBox S T U a y
  · obtain ⟨h, hm⟩ := (inBox_iff hU a y).1 hb
    obtain ⟨h', e⟩ := exists_readingIdele_eq_det hU hb.choose.2 hb.choose_spec.1 hb.choose_spec.2
    simp only [mul_inv_entry_eq_zf] at h' e
    rw [hA, dif_pos hb, dif_pos h, if_pos hm, map_mul, smoothPart_mul₂]
    congr 3
    refine smoothPart_congr_of_isLevel lev (fun w hw => (e w hw).symm) fun w hw => ?_
    rw [valuation_dt_eq_one hU hb.choose.2 w, readingIdele_apply, if_neg hw, map_one]
  · rw [hA, dif_neg hb]
    split_ifs with h hm
    · exact absurd ((inBox_iff hU a y).2 ⟨h, hm⟩) hb
    all_goals rfl

theorem testFunction_schwartz (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k)
    {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :
    ArtinSoluble.X.Katz.IsSchwartzBruhat₂ (hA ι S T U a χ k) := by
  constructor
  · have g : IsLocallyConstant fun z : good S =>
        if rd T z ∈ agree S U then inv ι (sm ι χ k (dt a) * sm ι χ k (rd T z))⁻¹ else 0 := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
      have c := (continuous_readingIdele (S := S) T).tendsto z
      filter_upwards [c.eventually ((IsLocallyConstant.iff_eventually_eq _).1 (smoothPart_locally lev hc ha) (rd T z)),
        c.eventually ((IsLocallyConstant.iff_eventually_eq _).1
          ((IsLocallyConstant.iff_exists_open fun r : (FiniteAdeles₆ K)ˣ => decide (r ∈ agree S U)).2 fun r => by
            by_cases h : r ∈ agree S U
            · exact ⟨agree S U, (isClopen_agree hU).2, h, fun r' h' => by simp [h, show r' ∈ agree S U from h']⟩
            · exact ⟨(agree S U : Set (FiniteAdeles₆ K)ˣ)ᶜ, (isClopen_agree hU).1.isOpen_compl, h,
                fun r' h' => by simp [h, show r' ∉ agree S U from h']⟩) (rd T z))] with z' e1 e2
      simp only [decide_eq_decide] at e2
      simp only [e1, e2]
    have hz : Continuous (zf a) := (continuous_id.matrix_elem 0 0).mul continuous_const
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    simp only [hA_eq lev hU]
    by_cases h : zf a y ∈ good S
    · have o := (isClopen_good lev.finite).2
      have ev := (IsLocallyConstant.iff_eventually_eq _).1 g ⟨zf a y, h⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at ev
      filter_upwards [(hz.tendsto y).eventually ev, (hz.tendsto y).eventually (o.mem_nhds h)] with y' e h'
      rw [dif_pos (show zf a y' ∈ good S from h'), dif_pos h]
      exact e ⟨zf a y', h'⟩ rfl
    · filter_upwards [(hz.tendsto y).eventually ((isClopen_good lev.finite).1.isOpen_compl.mem_nhds h)] with y' h'
      rw [dif_neg h, dif_neg (show zf a y' ∉ good S from h')]
  · refine HasCompactSupport.intro ((ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).image
      (f := fun t => Matrix.scalar (Fin 1) t * a.val) ?_) fun y hy => ?_
    · exact ((continuous_pi fun _ => continuous_id).matrix_diagonal).matrix_mul continuous_const
    · rw [hA_eq lev hU]
      refine dif_neg fun h => hy ⟨zf a y, h.1, ?_⟩
      have e : Matrix.scalar (Fin 1) (zf a y) = y * a⁻¹.val := by
        refine Matrix.ext fun i j => ?_
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, mul_inv_entry_eq_zf]; simp
      change Matrix.scalar (Fin 1) (zf a y) * a.val = y
      rw [e, mul_assoc, Units.inv_mul, mul_one]

theorem split_point (hs : Std ι E ιE) (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ)
    (hk : IsCrit ι E ιE χ k) {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1}
    (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) :
    latticeTestFunctionLinearMap ι (Φ E ιE K) S (P ι E ιE K) U a (fun g => (χ g : ℂ_[p])) y =
      ι (hA ι S (P ι E ιE K) U a χ k y) *
        ∏ σ, ArtinSoluble.X.Katz.ev ι (y.map (ArtinSoluble.Z.K.padicEmb ι σ)) (katzMonomialSymbol E ιE K k σ) := by
  by_cases hb : InBox S (P ι E ιE K) U a y
  · simp only [latticeTestFunctionLinearMap, LinearMap.pi_apply, dif_pos hb, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, hA]
    obtain ⟨-, hr⟩ := hb.choose_spec
    rw [reads_iff] at hr
    generalize (hb.choose : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) = x at hr ⊢
    change _ * (χ (cls K S (dt (a * x))⁻¹) : ℂ_[p]) = ι (inv ι (sm ι χ k (dt (a * x)))⁻¹) * _
    obtain ⟨c, hc'⟩ := smoothPart_range lev hc hk.1 (dt (a * x))
    rw [inv_spec ⟨c⁻¹, by rw [map_inv₀, hc']⟩,
      show cls K S (dt (a * x))⁻¹ = (cls K S (dt (a * x)))⁻¹ from rfl, map_inv, Units.val_inv_eq_inv_val]
    have e : (χ (cls K S (dt (a * x))) : ℂ_[p]) =
        sm ι χ k (dt (a * x)) * ∏ σ, ArtinSoluble.Z.K.padicEmb ι σ (dt (a * x)).val ^ k σ := by
      rw [sm, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
      exact fun σ _ => by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (emb_ne σ _))]
    rw [e, mul_inv, mul_left_comm, ← Finset.prod_inv_distrib]
    congr 1
    rw [← Finset.univ_inter (Φ E ιE K), ← Finset.prod_ite_mem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
    have hwS := ind_mem lev hw
    have hr' := hr w hwS
    rw [mul_inv_entry_eq_zf, adelicEntry_apply_of_component_eq_one y (ha w hwS)] at hr'
    have hd : (dt (a * x)).val w = (dt x).val w := by
      rw [show dt (a * x) = dt a * dt x from map_mul _ _ _, mul_apply', dt_val_eq_one_of_component_eq_one (ha w hwS), one_mul]
    have evv : ArtinSoluble.X.Katz.ev ι (y.map (ArtinSoluble.Z.K.padicEmb ι σ)) (katzMonomialSymbol E ιE K k σ) =
        ArtinSoluble.Z.K.padicEmb ι σ (y 0 0) ^ degOf E ιE K k σ := by
      simp [ArtinSoluble.X.Katz.ev, katzMonomialSymbol]
    rw [evv, degOf]
    by_cases hσ : σ ∈ Φ E ιE K
    · rw [if_pos (show w ∈ P ι E ιE K from ⟨σ, hσ, hw⟩)] at hr'
      rw [if_pos hσ, if_pos hσ]
      have e1 : ArtinSoluble.Z.K.padicEmb ι σ (y 0 0) = ArtinSoluble.Z.K.padicEmb ι σ ((dt (a * x))⁻¹).val :=
        emb_congr hw (by rw [inv_apply', hd, hr'])
      have e2 : ArtinSoluble.Z.K.padicEmb ι σ (y 0 0) = (ArtinSoluble.Z.K.padicEmb ι σ (dt (a * x)).val)⁻¹ := by
        rw [e1]; exact eq_inv_of_mul_eq_one_left (by rw [← emb_mul, Units.inv_mul, emb_one])
      rw [e2, inv_inv, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg (by linarith [(hk.2 σ).1 hσ]),
        zpow_sub_one₀ (emb_ne σ _), mul_inv, inv_inv, mul_comm]
    · rw [if_neg (not_mem_P hs hσ hw)] at hr'
      rw [if_neg hσ, if_neg hσ, one_mul,
        emb_congr hw (x := y 0 0) (y := (dt (a * x)).val) (hr'.trans hd.symm),
        ← zpow_natCast, Int.toNat_of_nonneg (by linarith [(hk.2 σ).2 hσ]), zpow_neg]
  · simp [latticeTestFunctionLinearMap, hA, hb]

theorem reads_p (lev : IsLevel ι E ιE K S) {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)} (hU : IsOpenIn U) {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1}
    (ha : ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) (y : ArtinSoluble.X.Katz.SquareMatrix₂ 1 (FiniteAdeles₆ K)) (hy : hA ι S T U a χ k y ≠ 0) :
    ∃ x : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w, ArtinGalois.Z.cpt w x ∈ RamanujanSelberg.KO w 1) ∧
      ArtinSoluble.X.Katz.Reads (ArtinSoluble.X.Katz.places ι Finset.univ) T x (ArtinSoluble.X.Katz.pull T a 1 y) := by
  have hb : InBox S T U a y := by by_contra h; exact hy (dif_neg h)
  obtain ⟨x, -, hr⟩ := hb
  refine ⟨x.1, hU.2 x.1 x.2, (reads_iff _ _ _ _).2 fun w hw => ?_⟩
  obtain ⟨σ, -, hσ⟩ := hw
  have hwS := ind_mem lev hσ
  have := (reads_iff _ _ _ _).1 hr w hwS
  rw [mul_inv_entry_eq_zf, adelicEntry_apply_of_component_eq_one y (ha w hwS)] at this
  rw [← this]
  change ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.X.Katz.pull T a 1 y 0 0) = _
  have h1 : ArtinSoluble.Z.K.Ad.ev w (a.val 0 0) = 1 := by rw [← ideleDet_val]; exact dt_val_eq_one_of_component_eq_one (ha w hwS)
  have h2 : ArtinSoluble.Z.K.Ad.ev w (a⁻¹.val 0 0) = 1 := by
    rw [← dt_inv_val_eq_entry]; change ((dt a)⁻¹).val w = 1
    rw [inv_apply', dt_val_eq_one_of_component_eq_one (ha w hwS), inv_one]
  simp only [ArtinSoluble.X.Katz.pull, ArtinSoluble.X.Katz.mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, inv_one,
    Units.val_one, one_mul, mul_one, Matrix.mul_apply, Fin.sum_univ_one, map_add, map_mul, h1, h2,
    ArtinSoluble.Z.K.Ad.ev_idem]
  by_cases hT : w ∈ T <;> simp [hT] <;> rfl

end ArtinAllFieldsLemmas.KatzTestFunctionSplitting

open ArtinAllFieldsLemmas.KatzTestFunctionSplitting in
theorem ArtinAllFieldsProofs.Z.X.headTestSplit_holds : ArtinAllFieldsProofs.Z.X.HeadTestSplit := by
  unfold ArtinAllFieldsProofs.Z.X.HeadTestSplit
  intro p _ ι E _ _ ιE hs K _ _ _ S lev U hU a ha χ k hc hk
  exact ⟨funext fun y => split_point hs lev hc hk ha y, testFunction_schwartz lev hc hk.1 hU a,
    fun y hy => reads_p lev hU ha y hy⟩
