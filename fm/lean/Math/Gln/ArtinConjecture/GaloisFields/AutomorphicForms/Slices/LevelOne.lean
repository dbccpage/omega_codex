import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.LevelStatements
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW
variable {k : Fld} [NumberField k] [IsCMField k]

theorem valued_entry_le_one_of_mem_integralGL₂ {w : RamanujanSelberg.Pl k} {r : ℕ} {x : GL (Fin r) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w r) (i j : Fin r) :
    Valued.v (x.val i j) ≤ 1 := by
  obtain ⟨y, rfl⟩ := hx
  exact (y.val i j).2

theorem norm_entry_le_one_of_mem_integralGL₃ {w : RamanujanSelberg.Pl k} {r : ℕ} {x : GL (Fin r) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w r) (i j : Fin r) :
    ‖x.val i j‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff).mpr (valued_entry_le_one_of_mem_integralGL₂ hx i j)

theorem norm_det_eq_one_of_mem_integralGL₄ {w : RamanujanSelberg.Pl k} {r : ℕ} {x : GL (Fin r) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w r) :
    ‖x.val.det‖ = 1 := by
  have h1 := det_le_one w x.val (norm_entry_le_one_of_mem_integralGL₃ hx)
  have h2 := det_le_one w (x⁻¹).val (norm_entry_le_one_of_mem_integralGL₃ (inv_mem hx))
  have h3 : x.val.det * (x⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  have := mul_le_mul_of_nonneg_left h2 (norm_nonneg x.val.det)
  linarith

theorem localAbsDet_mul_of_integral {r : ℕ} (a u : RamanujanSelberg.G k r) (hu : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r) (w : RamanujanSelberg.Pl k) : localAbsDet (a * u) w = localAbsDet a w := by
  unfold localAbsDet
  rw [map_mul, Units.val_mul, Matrix.det_mul, norm_mul, norm_det_eq_one_of_mem_integralGL₄ (hu w), mul_one]

theorem absDetAtPlace_eq_mul_of_integral {r : ℕ} (a u : RamanujanSelberg.G k r) (hu : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r) (v : (places k).V) : avF a v = avF (a * u) v := by
  unfold avF
  simp only [localAbsDet_mul_of_integral a u hu]

def adeleToComplexHom (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).toRingHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))

theorem complexComponent_eq_map_adeleToComplexHom {N : ℕ} (w : InfinitePlace k) (s : RamanujanSelberg.G k N) : cI w s = s.val.map (adeleToComplexHom w) := rfl

theorem complexComponent_mul₂ {N : ℕ} (w : InfinitePlace k) (s s' : RamanujanSelberg.G k N) : cI w (s * s') = cI w s * cI w s' := by
  rw [complexComponent_eq_map_adeleToComplexHom, complexComponent_eq_map_adeleToComplexHom, complexComponent_eq_map_adeleToComplexHom, Units.val_mul, Matrix.map_mul]

theorem complexComponent_eq_one_of_fst_eq_one {N : ℕ} (w : InfinitePlace k) (u : RamanujanSelberg.G k N) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) :
    cI w u = 1 := by
  ext i j
  rw [complexComponent_eq_map_adeleToComplexHom, Matrix.map_apply]
  show (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)) ((u.val i j).1 w) = _
  rw [hu i j]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, Matrix.one_apply_eq]
    exact map_one (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))
  · rw [if_neg h, Matrix.one_apply_ne h]
    exact map_zero (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w))

theorem complexComponent_inv_eq_one {N : ℕ} (w : InfinitePlace k) (u : RamanujanSelberg.G k N) (hu : cI w u = 1) : cI w u⁻¹ = 1 := by
  have := complexComponent_mul₂ w u⁻¹ u
  rw [inv_mul_cancel, hu, mul_one] at this
  rw [← this]
  rw [complexComponent_eq_map_adeleToComplexHom, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem ab_mul {r : ℕ} (a u : RamanujanSelberg.G k r) (hu : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r)
    (hu1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) : ab (a * u) = ab a := by
  unfold ab
  have e1 : (fun w => localAbsDet (a * u) w) = fun w => localAbsDet a w := funext (localAbsDet_mul_of_integral a u hu)
  simp only [e1, complexComponent_mul₂, complexComponent_eq_one_of_fst_eq_one _ u hu1, mul_one]

theorem c_fst (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c) (x : RamanujanSelberg.Ad k) (h : x.1 = 0 ∨ x.1 = 1) : (c x).1 = x.1 := by
  have hadd : ∀ p q : RamanujanSelberg.Ad k, (p + q).1 = p.1 + q.1 := fun p q => rfl
  have hmul : ∀ p q : RamanujanSelberg.Ad k, (p * q).1 = p.1 * q.1 := fun p q => rfl
  have hF : ∀ y, (c (inF y)).1 = 0 := fun y => by
    rw [finiteAdeleInclusion_eq_idempotent_mul, map_mul, hmul, map_finiteIdempotent_fst₂ c hc, zero_mul]
  have hI : (c eI).1 = 1 := by
    have : (c eF).1 + (c eI).1 = 1 := by rw [← hadd, ← map_add, finiteIdempotent_add_infiniteIdempotent₂, map_one]; rfl
    rw [map_finiteIdempotent_fst₂ c hc, zero_add] at this
    exact this
  conv_lhs => rw [split_eq x]
  rw [map_add, hadd, hF, add_zero]
  rcases h with h | h
  · rw [h]
    have e : inI (0 : InfiniteAdeleRing k) = (0 : RamanujanSelberg.Ad k) := Prod.ext rfl rfl
    rw [e, map_zero]
    rfl
  · rw [h]
    have e : inI (1 : InfiniteAdeleRing k) = eI := rfl
    rw [e, hI]

theorem complexComponent_bar_eq_one (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (u : RamanujanSelberg.G k N)
    (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) : cI w (g.bar u) = 1 := by
  refine complexComponent_eq_one_of_fst_eq_one w _ fun i j => ?_
  rw [bar_val, Matrix.map_apply, c_fst g.c g.hc _ (by rw [hu i j]; split_ifs <;> simp), hu i j]

theorem complexComponent_act_of_fst_eq_one (g : GlobalChoices k) {N : ℕ} (w : InfinitePlace k) (s u : RamanujanSelberg.G k N)
    (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) : cI w (g.act s u) = cI w s := by
  unfold GlobalChoices.act
  rw [complexComponent_mul₂, complexComponent_mul₂, complexComponent_inv_eq_one _ _ (complexComponent_eq_one_of_fst_eq_one w u hu), complexComponent_bar_eq_one g w u hu, one_mul, mul_one]

theorem blk_entry {N r : ℕ} (h : r ≤ N) (u : RamanujanSelberg.G k r) (i j : Fin N) :
    (GlobalChoices.un (blk u.val) : RamanujanSelberg.G k N).val i j =
      if h' : i.val < r ∧ j.val < r then u.val ⟨i, h'.1⟩ ⟨j, h'.2⟩ else if i = j then 1 else 0 := by
  rw [unitOfMatrix_val₂ _ (isUnit_blk h _ u.isUnit)]
  rfl

theorem blk_fst {N r : ℕ} (h : r ≤ N) (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (i j : Fin N) :
    ((GlobalChoices.un (blk u.val) : RamanujanSelberg.G k N).val i j).1 = if i = j then 1 else 0 := by
  rw [blk_entry h]
  split_ifs with h1 h2 h2
  · rw [hu]; rw [if_pos (Fin.ext (by simp [h2]))]
  · rw [hu]; rw [if_neg (fun e => h2 (Fin.ext (by simpa using congrArg Fin.val e)))]
  · rfl
  · rfl

theorem blk_cpt {N r : ℕ} (h : r ≤ N) (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k) (i j : Fin N) :
    (cpt v (GlobalChoices.un (blk u.val) : RamanujanSelberg.G k N)).val i j =
      if h' : i.val < r ∧ j.val < r then (cpt v u).val ⟨i, h'.1⟩ ⟨j, h'.2⟩ else if i = j then 1 else 0 := by
  rw [cpt_val, blk_entry h]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rfl

theorem localComponent_block_mem_integralGL {N r : ℕ} (h : r ≤ N) (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k) (hu : cpt v u ∈ RamanujanSelberg.KO v r) :
    cpt v (GlobalChoices.un (blk u.val) : RamanujanSelberg.G k N) ∈ RamanujanSelberg.KO v N := by
  obtain ⟨y, hy⟩ := hu
  refine ⟨(isUnit_blk h y.val y.isUnit).unit, ?_⟩
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [blk_cpt h, ← hy]
  show (((blk y.val : Matrix (Fin N) (Fin N) (v.adicCompletionIntegers k)) i j : v.adicCompletionIntegers k) :
    v.adicCompletion k) = _
  simp only [blk, of_apply]
  split_ifs <;> rfl

theorem blk_lev {N r L : ℕ} (h : r ≤ N) (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k)
    (hu : ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)) (i j : Fin N) :
    Valued.v (((cpt v (GlobalChoices.un (blk u.val) : RamanujanSelberg.G k N)).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k) := by
  rw [Matrix.sub_apply, blk_cpt h]
  split_ifs with h1 h2
  · have := hu ⟨i, h1.1⟩ ⟨j, h1.2⟩
    rw [Matrix.sub_apply] at this
    convert this using 3
    by_cases e : i = j
    · subst e; simp
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne (fun e' => e (Fin.ext (by simpa using congrArg Fin.val e')))]
  · subst h2; simp
  · rw [Matrix.one_apply_ne h2, sub_zero, map_zero]; exact zero_le'

theorem phi_inv (g : GlobalChoices k) {n r : ℕ} (h : r ≤ 2 * n + 1) (l : (k →+* ℂ) → Multiset ℤ) (κ : ℕ)
    (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ) (ha : Arch l κ Φa) (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ) (B : ℝ) (Lv : ℕ) (y : ℕ → ℝ)
    (hsz : Size g Φf B Lv y) (u : RamanujanSelberg.G k r) (hu1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0)
    (hu2 : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k))
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) : (Φa * Φf) (g.act s (GlobalChoices.un (blk u.val))) = (Φa * Φf) s := by
  rw [Pi.mul_apply, Pi.mul_apply]
  congr 1
  · obtain ⟨x, Φ, v, hdec, -⟩ := ha
    rw [hdec, hdec]
    congr 1
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [complexComponent_act_of_fst_eq_one g w s _ (blk_fst h u hu1)]
  · have := hsz.lev s hs (GlobalChoices.un (blk u.val)) (blk_fst h u hu1)
      (fun v => ⟨localComponent_block_mem_integralGL h u v (hu2 v).1, blk_lev h u v (hu2 v).2⟩) 1
    simpa [GlobalChoices.act, GlobalChoices.bar] using this

theorem inv_lev {w : RamanujanSelberg.Pl k} {r L : ℕ} {x : GL (Fin r) (w.adicCompletion k)} (hx : x ∈ RamanujanSelberg.KO w r)
    (h : ∀ i j, Valued.v ((x.val - 1) i j) ≤ Valued.v (L : w.adicCompletion k)) (i j : Fin r) :
    Valued.v (((x⁻¹).val - 1) i j) ≤ Valued.v (L : w.adicCompletion k) := by
  have e : (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) := by
    rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
  rw [e, Matrix.neg_apply, Valuation.map_neg, Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun p _ => ?_
  rw [map_mul]
  calc Valued.v ((x⁻¹).val i p) * Valued.v ((x.val - 1) p j) ≤ 1 * Valued.v (L : w.adicCompletion k) :=
        mul_le_mul' (valued_entry_le_one_of_mem_integralGL₂ (inv_mem hx) i p) (h p j)
    _ = _ := one_mul _

def adeleInfinitePartRingHom : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k := RingHom.fst _ _

theorem inv_fst {r : ℕ} (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (i j : Fin r) :
    ((u⁻¹).val i j).1 = if i = j then 1 else 0 := by
  have h1 : u.val.map (adeleInfinitePartRingHom (k := k)) = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]
    show (u.val i j).1 = _
    rw [hu]
    by_cases e : i = j
    · subst e; rw [if_pos rfl, Matrix.one_apply_eq]
    · rw [if_neg e, Matrix.one_apply_ne e]
  have h2 : (u⁻¹).val.map (adeleInfinitePartRingHom (k := k)) = 1 := by
    have := Matrix.map_mul (L := (u⁻¹).val) (M := u.val) (f := (adeleInfinitePartRingHom (k := k)))
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), h1, mul_one] at this
    exact this.symm
  have := congrFun (congrFun h2 i) j
  rw [Matrix.map_apply] at this
  change ((u⁻¹).val i j).1 = _ at this
  rw [this]
  by_cases e : i = j
  · subst e; rw [if_pos rfl, Matrix.one_apply_eq]
  · rw [if_neg e, Matrix.one_apply_ne e]

theorem jFin_val {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    (RamanujanSelberg.finitePlaceEmbedding v x).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j +
      (show RamanujanSelberg.Ad k from (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v ((x.val - 1) i j))) :=
  rfl

theorem one_snd {r : ℕ} (w : RamanujanSelberg.Pl k) (i j : Fin r) :
    ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 w = (1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) i j := by
  by_cases e : i = j
  · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e]; rfl

theorem one_fst {r : ℕ} (i j : Fin r) :
    ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst e; rw [Matrix.one_apply_eq, if_pos rfl]; rfl
  · rw [Matrix.one_apply_ne e, if_neg e]; rfl

theorem localEmbedding_apply_fst {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    ((RamanujanSelberg.finitePlaceEmbedding v x).val i j).1 = if i = j then 1 else 0 := by
  rw [jFin_val]
  change ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + (0 : InfiniteAdeleRing k) = _
  rw [add_zero, one_fst]

theorem localComponent_localEmbedding_apply {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (w : RamanujanSelberg.Pl k) (i j : Fin r) :
    (cpt w (RamanujanSelberg.finitePlaceEmbedding v x)).val i j = if h : w = v then h ▸ x.val i j else (1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) i j := by
  rw [cpt_val, jFin_val]
  change ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).2 w +
    (RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v ((x.val - 1) i j)) w = _
  rw [one_snd]
  split_ifs with h
  · subst h
    rw [RestrictedProduct.single_eq_same, Matrix.sub_apply, add_sub_cancel]
  · rw [RestrictedProduct.single_eq_of_ne _ _ h, add_zero]

theorem localComponent_localEmbedding_self {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x :=
  Units.ext (Matrix.ext fun i j => by rw [localComponent_localEmbedding_apply, dif_pos rfl])

theorem localComponent_localEmbedding_of_ne {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (w : RamanujanSelberg.Pl k) (h : w ≠ v) :
    cpt w (RamanujanSelberg.finitePlaceEmbedding v x) = 1 :=
  Units.ext (Matrix.ext fun i j => by rw [localComponent_localEmbedding_apply, dif_neg h]; rfl)

theorem cpt_jFin_mem_KO {r : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (hx : x ∈ RamanujanSelberg.KO v r) (w : RamanujanSelberg.Pl k) :
    cpt w (RamanujanSelberg.finitePlaceEmbedding v x) ∈ RamanujanSelberg.KO w r := by
  by_cases h : w = v
  · subst h; rw [localComponent_localEmbedding_self]; exact hx
  · rw [localComponent_localEmbedding_of_ne v x w h]; exact one_mem _

theorem one_le_valued_natCast_of_notMem {w : RamanujanSelberg.Pl k} {L : ℕ} (h : (L : 𝓞 k) ∉ w.asIdeal) : 1 ≤ Valued.v (L : w.adicCompletion k) := by
  have h1 : ¬ levelLocalNorm L w < 1 := fun h' => h ((norm_level_lt_one_iff L w).mp h')
  have h2 : ‖(1 : w.adicCompletion k)‖ ≤ ‖(L : w.adicCompletion k)‖ := by
    rw [norm_one]; exact not_lt.mp h1
  rw [← map_one (Valued.v (R := w.adicCompletion k))]
  exact (Valued.toNormedField.norm_le_iff).mp h2

theorem v_one_le {r : ℕ} (w : RamanujanSelberg.Pl k) (i j : Fin r) : Valued.v ((1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) i j) ≤ 1 := by
  by_cases e : i = j
  · subst e; rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne e, map_zero]; exact zero_le'

theorem valued_localEmbedding_sub_one_le_level {r L : ℕ} (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (hx : x ∈ RamanujanSelberg.KO v r)
    (hL : (L : 𝓞 k) ∉ v.asIdeal) (w : RamanujanSelberg.Pl k) (i j : Fin r) :
    Valued.v (((cpt w (RamanujanSelberg.finitePlaceEmbedding v x)).val - 1) i j) ≤ Valued.v (L : w.adicCompletion k) := by
  by_cases h : w = v
  · subst h
    rw [localComponent_localEmbedding_self, Matrix.sub_apply]
    exact (Valuation.map_sub_le _ (valued_entry_le_one_of_mem_integralGL₂ hx i j) (v_one_le w i j)).trans (one_le_valued_natCast_of_notMem hL)
  · rw [localComponent_localEmbedding_of_ne v x w h, Units.val_one, sub_self, Matrix.zero_apply, map_zero]; exact zero_le'

theorem inv_lastRow_sub_one_snd {r : ℕ} (h1 : 1 ≤ r) (u : RamanujanSelberg.G k r) (m : Fin r) (w : RamanujanSelberg.Pl k) :
    (((u⁻¹).val ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0 : RamanujanSelberg.Ad k).2 w) =
      (((cpt w u)⁻¹).val - 1) ⟨r - 1, by omega⟩ m := by
  have e : ((if m.val = r - 1 then 1 else 0 : RamanujanSelberg.Ad k).2 w) = (1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) ⟨r - 1, by omega⟩ m := by
    by_cases e : m.val = r - 1
    · rw [if_pos e, show (⟨r - 1, by omega⟩ : Fin r) = m from Fin.ext e.symm, Matrix.one_apply_eq]; rfl
    · rw [if_neg e, Matrix.one_apply_ne (fun e' => e (by rw [← e'])) ]; rfl
  rw [Matrix.sub_apply, ← map_inv, ← e]
  rfl

theorem inv_lastRow_sub_one_fst {r : ℕ} (h1 : 1 ≤ r) (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (m : Fin r) :
    (((u⁻¹).val ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0 : RamanujanSelberg.Ad k).1) = 0 := by
  change ((u⁻¹).val ⟨r - 1, by omega⟩ m).1 - (if m.val = r - 1 then (1 : RamanujanSelberg.Ad k) else 0).1 = 0
  rw [inv_fst u hu]
  by_cases e : m.val = r - 1
  · rw [if_pos e, if_pos (Fin.ext e.symm)]; exact sub_self _
  · rw [if_neg e, if_neg (fun e' => e (by rw [← e']))]; exact sub_self _

theorem valued_natCast_adicCompletion_le_one (L : ℕ) (w : RamanujanSelberg.Pl k) : Valued.v (L : w.adicCompletion k) ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).mp (norm_level_le_one L w)

theorem slice_eq (hI : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Inv) (g : GlobalChoices k) {n r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n) (Φ Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (hΦf : ∀ s, Φ s ≠ 0 → Φf s ≠ 0) (M : ℝ) (t : ValuationSlice k) (u : RamanujanSelberg.G k r)
    (hu1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (hKO : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r)
    (hinv : ∀ s, g.InAdelicSymmetricSpace s → Φ (g.act s (GlobalChoices.un (blk u.val))) = Φ s)
    (hψ : ∀ a : RamanujanSelberg.G k r, (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
      ∀ b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k),
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 →
      g.ψ (∑ m : Fin r, ((u⁻¹).val ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0) *
        SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩) = 1)
    (a : RamanujanSelberg.G k r) : slice g _ r Φ M t (a * u) = slice g _ r Φ M t a := by
  unfold slice
  have hav : (∀ v, avF (a * u) v = RamanujanSelberg.q v.1 ^ (-t v)) ↔ (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) := by
    simp only [← absDetAtPlace_eq_mul_of_integral a u hKO]
  by_cases hs : ∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)
  · rw [if_pos (hav.mpr hs), if_pos hs, ab_mul a u hKO hu1,
      hI k g n r h1 h2 Φ u hu1 hKO hinv a (fun b hb => hψ a hs b (hΦf _ hb))]
  · rw [if_neg (fun h => hs (hav.mp h)), if_neg hs]

theorem slLvl_of (hI : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Inv) (hP : ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance.Psi) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlLvl := by
  intro k _ _ g n hk
  obtain ⟨O, C₀, hP⟩ := hP k g n hk
  refine ⟨max O 0 + 1, 0, fun M₀ _ => ⟨0, fun κ _ l Φa ha M _ _ j _ => ⟨max C₀ 0, fun Φf B Lv y _ _ hsz r hr t ht => ?_⟩⟩⟩
  obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
  obtain ⟨L₀, Sg₀, hL0, hL0b, hψ⟩ := hP Φf B Lv y hsz r hr1 hrn t
  have hLv : 0 < Lv := hsz.pos
  have hrN : r ≤ 2 * n + 1 := by omega
  have hΦf : ∀ s, (Φa * Φf) s ≠ 0 → Φf s ≠ 0 := fun s hs => right_ne_zero_of_mul hs
  refine ⟨Lv * L₀, Sg₀ ∪ (finite_setOf_natCast_mem_asIdeal Lv hLv).toFinset, Nat.mul_pos hLv hL0, ?_, ?_, ?_⟩
  · have hX : (1 : ℝ) ≤ Lv * max 1 t.Q :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hLv) (le_max_left _ _)
    have hLvX : (Lv : ℝ) ≤ Lv * max 1 t.Q := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hL0' : (L₀ : ℝ) ≤ max C₀ 0 * (Lv * max 1 t.Q) ^ max O 0 :=
      hL0b.trans (bound_mono hX (le_max_left _ _) (le_max_right _ _) (le_max_left _ _))
    rw [Nat.cast_mul, Real.rpow_add (by linarith), Real.rpow_one]
    calc (Lv : ℝ) * L₀ ≤ (Lv * max 1 t.Q) * (max C₀ 0 * (Lv * max 1 t.Q) ^ max O 0) :=
          mul_le_mul hLvX hL0' (by positivity) (by linarith)
      _ = _ := by ring
  · intro u hu1 hu2 a
    have hKO : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r := fun v => (hu2 v).1
    have hlev : ∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧
        ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k) := by
      intro v
      refine ⟨(hu2 v).1, fun i j => ((hu2 v).2 i j).trans ?_⟩
      rw [Nat.cast_mul, map_mul]
      calc Valued.v (Lv : v.adicCompletion k) * Valued.v (L₀ : v.adicCompletion k) ≤
            Valued.v (Lv : v.adicCompletion k) * 1 := mul_le_mul' le_rfl (valued_natCast_adicCompletion_le_one L₀ v)
        _ = _ := mul_one _
    refine slice_eq hI g hr1 hrn _ Φf hΦf M t u hu1 hKO (phi_inv g hrN l κ Φa ha Φf B Lv y hsz u hu1 hlev) ?_ a
    intro a' ha' b hb
    refine hψ a' b ha' hb _ fun m => ⟨inv_lastRow_sub_one_fst hr1 u hu1 m, fun w => ?_⟩
    rw [inv_lastRow_sub_one_snd hr1 u m w]
    have hv := inv_lev (hu2 w).1 (hu2 w).2 ⟨r - 1, by omega⟩ m
    have hn : ‖(((cpt w u)⁻¹).val - 1) ⟨r - 1, by omega⟩ m‖ ≤ ‖((Lv * L₀ : ℕ) : w.adicCompletion k)‖ :=
      (Valued.toNormedField.norm_le_iff).mpr hv
    have hb1 : ‖((Lv * L₀ : ℕ) : w.adicCompletion k)‖ ≤ ‖(L₀ : w.adicCompletion k)‖ := by
      rw [Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_level_le_one Lv w)
    exact ⟨(hn.trans hb1).trans (norm_level_le_one L₀ w), fun _ => hn.trans hb1⟩
  · intro v hv x hx a
    have hvL : (Lv : 𝓞 k) ∉ v.asIdeal := fun h =>
      hv (Finset.mem_union_right _ ((finite_setOf_natCast_mem_asIdeal Lv hLv).mem_toFinset.mpr h))
    have hv0 : v ∉ Sg₀ := fun h => hv (Finset.mem_union_left _ h)
    have hu1 := localEmbedding_apply_fst v x
    have hKO := cpt_jFin_mem_KO v x hx
    refine slice_eq hI g hr1 hrn _ Φf hΦf M t (RamanujanSelberg.finitePlaceEmbedding v x) hu1 hKO
      (phi_inv g hrN l κ Φa ha Φf B Lv y hsz _ hu1 fun w => ⟨hKO w, valued_localEmbedding_sub_one_le_level v x hx hvL w⟩) ?_ a
    intro a' ha' b hb
    refine hψ a' b ha' hb _ fun m => ⟨inv_lastRow_sub_one_fst hr1 _ hu1 m, fun w => ?_⟩
    rw [inv_lastRow_sub_one_snd hr1 _ m w, ← map_inv, ← map_inv]
    by_cases hw : w = v
    · subst hw
      rw [localComponent_localEmbedding_self, Matrix.sub_apply]
      have : ‖(x⁻¹).val ⟨r - 1, by omega⟩ m - (1 : Matrix (Fin r) (Fin r) (w.adicCompletion k)) ⟨r - 1, by omega⟩ m‖ ≤ 1 :=
        (Valued.toNormedField.norm_le_one_iff).mpr
          (Valuation.map_sub_le _ (valued_entry_le_one_of_mem_integralGL₂ (inv_mem hx) _ _) (v_one_le w _ _))
      exact ⟨this, fun h => absurd h hv0⟩
    · rw [localComponent_localEmbedding_of_ne v x⁻¹ w hw, Units.val_one, sub_self, Matrix.zero_apply, norm_zero]
      exact ⟨zero_le_one, fun _ => norm_nonneg _⟩

end ArtinGaloisProofs.SliceMinorEstimates
