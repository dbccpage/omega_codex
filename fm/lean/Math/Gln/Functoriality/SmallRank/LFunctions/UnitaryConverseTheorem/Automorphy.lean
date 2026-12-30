import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseTheorem.SatakeBounds
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MirabolicWeakApproximation
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.MirabolicInvariance
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ModerateGrowth
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Automorphy
section
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.Automorphy₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite mirabolic_decomposition₂ lastBasisVector_vecMul₂)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section loc
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {v : AdelicSymplecticBasics.Pl K} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω : (Fv K v)ˣ →* ℂˣ} {f : ℤ}
theorem cor_one (l : RamifiedLocalData t ω f) {h} (hh : h ∈ l.K') : ‖h.val (Fin.last n) (Fin.last n)‖ = 1 := by
  have h1 : ‖h.val (Fin.last n) (Fin.last n) - 1‖ < ‖(1 : Fv K v)‖ := by
    rw [norm_one]; exact (K_ent l hh).2.trans_lt (q_lt l)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
  rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at this
theorem cor_mul (l : RamifiedLocalData t ω f) {g h} (hg : g ∈ l.K') (hh : h ∈ l.K') :
    ‖(g * h).val (Fin.last n) (Fin.last n) - g.val (Fin.last n) (Fin.last n) * h.val (Fin.last n) (Fin.last n)‖ ≤
      (SymplecticTransfer.qv v)⁻¹ ^ (2 * l.r) := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (q0 v _) fun i _ => ?_
  rw [norm_mul, two_mul, pow_add]
  exact mul_le_mul ((K_ent l hg).1 i).2 ((K_ent l hh).1 i).1 (norm_nonneg _) (q0 v _)
def K2 (l : RamifiedLocalData t ω f) : Subgroup (GLv (Fin (n + 1)) v) where
  carrier := {g | g ∈ l.K' ∧ ‖g.val (Fin.last n) (Fin.last n) - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ (2 * l.r)}
  one_mem' := ⟨one_mem _, by simpa using q0 v _⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    have e : (a * b).val (Fin.last n) (Fin.last n) - 1 =
        ((a * b).val (Fin.last n) (Fin.last n) - a.val (Fin.last n) (Fin.last n) * b.val (Fin.last n) (Fin.last n)) +
        ((a.val (Fin.last n) (Fin.last n) - 1) * b.val (Fin.last n) (Fin.last n) + (b.val (Fin.last n) (Fin.last n) - 1)) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (cor_mul l ha.1 hb.1)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb.2)))
    rw [norm_mul, cor_one l hb.1, mul_one]; exact ha.2⟩
  inv_mem' := fun {a} ha => by
    have hi : a⁻¹ ∈ l.K' := inv_mem ha.1
    refine ⟨hi, ?_⟩
    have c := cor_mul l hi ha.1
    rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq] at c
    have e : (a⁻¹).val (Fin.last n) (Fin.last n) - 1 =
        -(1 - (a⁻¹).val (Fin.last n) (Fin.last n) * a.val (Fin.last n) (Fin.last n)) +
        (a⁻¹).val (Fin.last n) (Fin.last n) * -(a.val (Fin.last n) (Fin.last n) - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]; exact c
    · rw [norm_mul, cor_one l hi, one_mul, norm_neg]; exact ha.2
theorem K2_open (l : RamifiedLocalData t ω f) : IsOpen (K2 l : Set (GLv (Fin (n + 1)) v)) := by
  have e : (K2 l : Set (GLv (Fin (n + 1)) v)) = (l.K' : Set _) ∩
      (fun g : GLv (Fin (n + 1)) v => g.val (Fin.last n) (Fin.last n)) ⁻¹' Metric.closedBall 1 ((SymplecticTransfer.qv v)⁻¹ ^ (2 * l.r)) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_preimage, mem_closedBall_iff_norm]
    rfl
  rw [e]
  have q1 : (SymplecticTransfer.qv v)⁻¹ ^ (2 * l.r) ≠ 0 := pow_ne_zero _ (inv_ne_zero (SymplecticTransfer.residueCard_pos₃ v).ne')
  exact l.op.inter ((IsUltrametricDist.isOpen_closedBall _ q1).preimage (Units.continuous_val.matrix_elem _ _))
theorem up_K (l : RamifiedLocalData t ω f) {h : GLv (Fin (n + 1)) v} (h1 : h.val.submatrix Fin.castSucc Fin.castSucc = 1)
    (h2 : ∀ i : Fin n, h.val (Fin.last n) i.castSucc = 0) (h3 : ∀ i : Fin n, ‖h.val i.castSucc (Fin.last n)‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r)
    (h4 : h.val (Fin.last n) (Fin.last n) = 1) : h ∈ l.K' := by
  rw [← SetLike.mem_coe, l.hK]
  refine ⟨⟨1, (l.small 1 fun i j => by simpa using q0 v l.r).1, by simp [h1]⟩, fun i => ⟨h3 i, ?_⟩, ?_⟩
  · rw [h2]; simpa using q0 v l.r
  · rw [h4]; simpa using q0 v l.r
end loc
section
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem nLo_K {D : Dat k n} (L : D.L) (c : Fin n → k) (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r)
    {u} (hu : u ∈ D.S) : cp u (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c)).2 ∈ (L u).K' := by
  rw [localComponent_rational]
  have e : ∀ i j, (GeneralLinearGroup.map (toV u) (lastRowLowerUnipotent c)).val i j = toV u (xM (Nat.lt_succ_self n) (-c) j i) := fun _ _ => rfl
  refine lo_K (L u) (Matrix.ext fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
  · rw [Matrix.submatrix_apply, e, xM_apply_eq_dite, dif_neg (by simp; omega)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp [(Fin.castSucc_lt_last i).ne']
  · rw [e, xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]
    simpa using hc u hu i
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp
structure Ctx {D : Dat k n} (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) : Prop where
  hW : W ∈ D.𝒲
  lf : LocFam (LocalWhittakerSpaces D.φ)
  gt : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded true (GlobalWhittakerProduct L true W ξ)
  gf : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerProduct L false W ξ))
  uv : ∃ C : ℂ, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InLocalSubgroups L g → ser (GlobalWhittakerProduct L true W ξ) g = C * ser (dualWhittaker₃ (GlobalWhittakerProduct L false W ξ)) (iT g)
variable {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem inLocalSubgroups_rational_mul {γ : GL (Fin (n + 1)) k} (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ (L u).K') {h} (hh : InLocalSubgroups L h) :
    InLocalSubgroups L (rationalToAdelicGL₄ k _ γ * h) := fun u hu => by
  rw [Prod.snd_mul, map_mul]
  exact mul_mem (hγ u hu) (hh u hu)
theorem U_lo (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (c : Fin n → k)
    (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) {h} (hh : InLocalSubgroups L h) :
    ser (GlobalWhittakerProduct L true W ξ) (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c) * h) = ser (GlobalWhittakerProduct L true W ξ) h := by
  obtain ⟨C, hC⟩ := H.uv
  rw [hC ξ hξ _ (inLocalSubgroups_rational_mul (fun u hu => nLo_K L c hc hu) hh), hC ξ hξ _ hh, RankinSelbergTheory.adelicInvTranspose_mul, iT_lastRowLowerUnipotent, whittakerSeries_rational_unipotentRadical_mul (H.gf ξ hξ)]
theorem nne (i : Fin n) : (i : ℕ) ≠ n := i.2.ne
theorem ne_fin_val (i : Fin n) : n ≠ (i : ℕ) := i.2.ne'
theorem vecMul_lastRowLowerUnipotent_castSucc (x : Fin (n + 1) → k) (a : Fin n → k) (j : Fin n) :
    (x ᵥ* (lastRowLowerUnipotent a).val) j.castSucc = x j.castSucc - x (Fin.last n) * a j := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, nLo_val, xM_apply_eq_dite]
  simp [Matrix.one_apply, Fin.ext_iff, sub_eq_add_neg, nne, ne_fin_val]
  try (simp only [Fin.val_inj]; simp)
theorem vecMul_lastRowLowerUnipotent_last (x : Fin (n + 1) → k) (a : Fin n → k) : (x ᵥ* (lastRowLowerUnipotent a).val) (Fin.last n) = x (Fin.last n) := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, nLo_val, xM_apply_eq_dite]
  simp [Matrix.one_apply, Fin.ext_iff, nne, ne_fin_val]
theorem vecMul_lastColumnUnipotent_castSucc (x : Fin (n + 1) → k) (b : Fin n → k) (j : Fin n) :
    (x ᵥ* (xk (Nat.lt_succ_self n) b).val) j.castSucc = x j.castSucc := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, xk_val_eq_xM, xM_apply_eq_dite]
  simp [Matrix.one_apply, Fin.ext_iff, nne, ne_fin_val]
  try (simp only [Fin.val_inj]; simp)
theorem vecMul_lastColumnUnipotent_last (x : Fin (n + 1) → k) (b : Fin n → k) :
    (x ᵥ* (xk (Nat.lt_succ_self n) b).val) (Fin.last n) = (∑ i, x i.castSucc * b i) + x (Fin.last n) := by
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, xk_val_eq_xM, xM_apply_eq_dite]
  simp [Matrix.one_apply, Fin.ext_iff]
theorem lastColumnUnipotent_mem_localSubgroup {D : Dat k n} (L : D.L) (b : Fin n → k) (hb : ∀ u ∈ D.S, ∀ i, ‖toV u (b i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r)
    {u} (hu : u ∈ D.S) : cp u (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b)).2 ∈ (L u).K' := by
  rw [localComponent_rational]
  have e : ∀ i j, (GeneralLinearGroup.map (toV u) (xk (Nat.lt_succ_self n) b)).val i j =
    toV u (xM (Nat.lt_succ_self n) b i j) := fun _ _ => rfl
  refine up_K (L u) (Matrix.ext fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
  · rw [Matrix.submatrix_apply, e, xM_apply_eq_dite, dif_neg (by simp; omega)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp [(Fin.castSucc_lt_last i).ne']
  · rw [e, xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]
    simpa using hb u hu i
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp
theorem ex_c (L : D.L) : ∃ c : k, ∀ u ∈ D.S, ‖toV u c‖ = (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := by
  have ho : IsOpen {y : ∀ v : D.S, Fv k v.1 | ∀ v, ‖y v - ((SymplecticTransfer.unif v.1).val) ^ (L v.1).r‖ < (SymplecticTransfer.qv v.1)⁻¹ ^ (L v.1).r} := by
    have e : {y : ∀ v : D.S, Fv k v.1 | ∀ v, ‖y v - ((SymplecticTransfer.unif v.1).val) ^ (L v.1).r‖ < (SymplecticTransfer.qv v.1)⁻¹ ^ (L v.1).r} =
        ⋂ v, {y | ‖y v - ((SymplecticTransfer.unif v.1).val) ^ (L v.1).r‖ < (SymplecticTransfer.qv v.1)⁻¹ ^ (L v.1).r} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    exact isOpen_iInter_of_finite fun v => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨c, hc⟩ := (SimpleTraceFormula.Soft.dense_S D.S).exists_mem_open ho ⟨fun v => ((SymplecticTransfer.unif v.1).val) ^ (L v.1).r, fun v => by
    simpa using pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v.1)) _⟩
  refine ⟨c, fun u hu => ?_⟩
  have h : ‖toV u c - ((SymplecticTransfer.unif u).val) ^ (L u).r‖ < (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := hc ⟨u, hu⟩
  have n1 : ‖((SymplecticTransfer.unif u).val) ^ (L u).r‖ = (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := by rw [norm_pow, SymplecticTransfer.norm_unif]
  rw [← n1] at h ⊢
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem U_gam (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (γ : GL (Fin (n + 1)) k)
    (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ K2 (L u)) {h} (hh : InLocalSubgroups L h) :
    ser (GlobalWhittakerProduct L true W ξ) (rationalToAdelicGL₄ k _ γ * h) = ser (GlobalWhittakerProduct L true W ξ) h := by
  obtain ⟨u0, hu0⟩ := D.ne
  obtain ⟨c, hc⟩ := ex_c L
  have hn : 0 < n := by have := D.hn; omega
  let i0 : Fin n := ⟨0, hn⟩
  set e := γ.val (Fin.last n) (Fin.last n) with he
  have E : ∀ u ∈ D.S, (∀ i : Fin n, ‖toV u (γ.val (Fin.last n) i.castSucc)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) ∧
      ‖toV u e - 1‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (2 * (L u).r) ∧ ‖toV u e‖ = 1 := fun u hu => by
    have h2 := hγ u hu
    have h1 := K_ent (L u) h2.1
    have h3 := cor_one (L u) h2.1
    have h4 := h2.2
    rw [localComponent_rational] at h1 h3 h4
    exact ⟨fun i => (h1.1 i).2, h4, h3⟩
  have qp : ∀ u, (0 : ℝ) < (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u => pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ u)) _
  have e0 : e ≠ 0 := fun h0 => by
    have := (E u0 hu0).2.2
    rw [h0, map_zero, norm_zero] at this
    exact zero_ne_one this
  have c0 : c ≠ 0 := fun h0 => by
    have := hc u0 hu0
    rw [h0, map_zero, norm_zero] at this
    exact (qp u0).ne this
  let a1 : Fin n → k := Pi.single i0 c
  let b : Fin n → k := Pi.single i0 ((1 - e) / c)
  let a2 : Fin n → k := fun i => -(γ.val (Fin.last n) i.castSucc + a1 i) / e
  have s1 : ∀ u ∈ D.S, ∀ i, ‖toV u (a1 i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u hu i => by
    by_cases hi : i = i0
    · subst hi; simp only [a1, Pi.single_eq_same]; exact (hc u hu).le
    · simp only [a1, Pi.single_eq_of_ne hi, map_zero, norm_zero]; exact (qp u).le
  have s2 : ∀ u ∈ D.S, ∀ i, ‖toV u (b i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u hu i => by
    by_cases hi : i = i0
    · subst hi
      simp only [b, Pi.single_eq_same]
      rw [map_div₀, norm_div, hc u hu, div_le_iff₀ (qp u), map_sub, map_one, norm_sub_rev, ← pow_add, ← two_mul]
      exact (E u hu).2.1
    · simp only [b, Pi.single_eq_of_ne hi, map_zero, norm_zero]; exact (qp u).le
  have s3 : ∀ u ∈ D.S, ∀ i, ‖toV u (a2 i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u hu i => by
    simp only [a2]
    rw [map_div₀, norm_div, (E u hu).2.2, div_one, map_neg, norm_neg, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((E u hu).1 i) (s1 u hu i))
  let m : GL (Fin (n + 1)) k := lastRowLowerUnipotent a1 * xk (Nat.lt_succ_self n) b * lastRowLowerUnipotent a2
  have row : ∀ j, γ.val (Fin.last n) j = m.val (Fin.last n) j := fun j => by
    have r1 : m.val (Fin.last n) = (((lastRowLowerUnipotent a1).val (Fin.last n)) ᵥ* (xk (Nat.lt_succ_self n) b).val) ᵥ* (lastRowLowerUnipotent a2).val := by
      simp only [m, Units.val_mul, Matrix.mul_apply_eq_vecMul, Matrix.vecMul_vecMul]
    have r2 : ∀ i : Fin n, (lastRowLowerUnipotent a1).val (Fin.last n) i.castSucc = -a1 i := fun i => by
      rw [nLo_val, xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]; rfl
    have r3 : (lastRowLowerUnipotent a1).val (Fin.last n) (Fin.last n) = 1 := by
      rw [nLo_val, xM_apply_eq_dite, dif_neg (by simp)]; simp
    have r4 : (∑ i, (lastRowLowerUnipotent a1).val (Fin.last n) i.castSucc * b i) + (lastRowLowerUnipotent a1).val (Fin.last n) (Fin.last n) = e := by
      simp only [r2, r3]
      rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [b, Pi.single_eq_of_ne hi]) (by simp)]
      simp only [a1, b, Pi.single_eq_same]
      field_simp
      ring
    rw [r1]
    induction j using Fin.lastCases with
    | last => rw [vecMul_lastRowLowerUnipotent_last, vecMul_lastColumnUnipotent_last, r4]
    | cast i =>
      rw [vecMul_lastRowLowerUnipotent_castSucc, vecMul_lastColumnUnipotent_castSucc, vecMul_lastColumnUnipotent_last, r4, r2]
      simp only [a2]
      field_simp
      ring
  have mir : IsMirabolic (γ * m⁻¹) := by
    have e1 : SymplecticTransfer.eA (n + 1) k ᵥ* γ.val = SymplecticTransfer.eA (n + 1) k ᵥ* m.val := funext fun j => by
      rw [lastBasisVector_vecMul₂, lastBasisVector_vecMul₂]; exact row j
    rw [IsMirabolic, Units.val_mul, ← vecMul_vecMul, e1, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel]
    simp
  obtain ⟨g, x, hx⟩ := mirabolic_decomposition₂ mir
  have eγ : γ = xk (Nat.lt_succ_self n) x * emb n.le_succ g * m := by rw [← hx, inv_mul_cancel_right]
  have i3 : InLocalSubgroups L (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent a2) * h) := inLocalSubgroups_rational_mul (fun u hu => nLo_K L a2 s3 hu) hh
  have i2 : InLocalSubgroups L (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b) * (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent a2) * h)) := inLocalSubgroups_rational_mul (fun u hu => lastColumnUnipotent_mem_localSubgroup L b s2 hu) i3
  calc _ = ser (GlobalWhittakerProduct L true W ξ) (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) x) * (rationalToAdelicGL₄ k _ (emb n.le_succ g) *
        (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent a1) * (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b) * (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent a2) * h))))) := by
        conv_lhs => rw [eγ]
        simp only [m, map_mul, mul_assoc]
    _ = _ := by
        rw [whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ), U_lo H hξ _ s1 i2, whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), U_lo H hξ _ s3 hh]
def InSmallerLocalSubgroups {D : Dat k n} (L : D.L) (g : G k (n + 1)) : Prop := ∀ u ∈ D.S, cp u g.2 ∈ K2 (L u)
theorem InSmallerLocalSubgroups.inK {g} (h : InSmallerLocalSubgroups L g) : InLocalSubgroups L g := fun u hu => (h u hu).1
def Phi (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  ser (GlobalWhittakerProduct L true W ξ) ((rationalToAdelicGL₄ k _ (Classical.epsilon fun γ : GL (Fin (n + 1)) k => InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)))⁻¹ * g)
theorem phi_eq (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (γ : GL (Fin (n + 1)) k) (g) (hγ : InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W ξ g = ser (GlobalWhittakerProduct L true W ξ) ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k _ γ0)⁻¹ * g = rationalToAdelicGL₄ k _ (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 ∈ K2 (L u) := fun u hu => by
    have e2 : (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 = ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g).2 * (((rationalToAdelicGL₄ k _ γ)⁻¹ * g).2)⁻¹ := by
      rw [e, Prod.snd_mul (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)), mul_inv_cancel_right]
    rw [e2, map_mul, map_inv]
    exact mul_mem (h0 u hu) (inv_mem (hγ u hu))
  show ser (GlobalWhittakerProduct L true W ξ) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [e, U_gam H hξ _ hd hγ.inK]
theorem inSmallerLocalSubgroups_one : InSmallerLocalSubgroups L (1 : G k (n + 1)) := fun u _ => by
  show cp u 1 ∈ _
  rw [map_one]; exact one_mem _
theorem phi_eq_whittakerSeries (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (g) (hg : InSmallerLocalSubgroups L g) : Phi L W ξ g = ser (GlobalWhittakerProduct L true W ξ) g := by
  rw [phi_eq H hξ 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem phi_rat (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (η : GL (Fin (n + 1)) k) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) : Phi L W ξ (rationalToAdelicGL₄ k _ η * g) = Phi L W ξ g := by
  obtain ⟨γ, hγ⟩ := hW
  have e : (rationalToAdelicGL₄ k _ (η * γ))⁻¹ * (rationalToAdelicGL₄ k _ η * g) = (rationalToAdelicGL₄ k _ γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq H hξ γ g hγ, phi_eq H hξ (η * γ) _ (by rw [e]; exact hγ), e]
theorem whittakerSeries_rightTranslate₃ (ξ : GLFiniteAdeles k (n + 1) → ℂ) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) (x : G k (n + 1)) :
    ser (GlobalWhittakerProduct L true W (SymplecticTransfer.rt h ξ)) x = ser (GlobalWhittakerProduct L true W ξ) (x * ((1, h) : G k (n + 1))) := by
  unfold ser GlobalWhittakerProduct
  refine tsum_congr fun q => ?_
  have e : ∀ u ∈ D.S, (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (x * ((1, h) : G k (n + 1)))).2) =
      (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * x).2) := fun u hu => by
    rw [← mul_assoc, Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  rw [Finset.prod_congr rfl e]
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, mul_one, mul_assoc]
theorem inSmallerLocalSubgroups_mul_away {g} (hg : InSmallerLocalSubgroups L g) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) : InSmallerLocalSubgroups L (g * ((1, h) : G k (n + 1))) := fun u hu => by
  rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  exact hg u hu
theorem phi_rightTranslate_of_exists_rational (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W (SymplecticTransfer.rt h ξ) g = Phi L W ξ (g * ((1, h) : G k (n + 1))) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) hW
  have h1 : InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * (g * ((1, h) : G k (n + 1)))) := by
    rw [← mul_assoc]; exact inSmallerLocalSubgroups_mul_away h0 hh
  show ser (GlobalWhittakerProduct L true W (SymplecticTransfer.rt h ξ)) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [whittakerSeries_rightTranslate₃ _ hh, phi_eq H hξ γ0 _ h1, mul_assoc]
end
end SolubleTowers.UnitaryConverse.Automorphy₂
end
end
end
section
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.Automorphy₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section arch
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end arch
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem isOpen_S (L : D.L) : IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ K2 (L u)} := by
  have : {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u x ∈ K2 (L u)} = ⋂ u ∈ D.S, (cp (ι := Fin (n + 1)) u) ⁻¹' (K2 (L u) : Set _) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [this]
  exact isOpen_biInter_finset fun u _ => (K2_open (L u)).preimage (continuous_localComponent₂ u)
theorem weakApproximation_smallerLocalSubgroups (L : D.L) (g : G k (n + 1)) : ∃ γ : GL (Fin (n + 1)) k, InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  have ho : IsOpen {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ K2 (L v.1)} := by
    have : {y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 | ∀ v, (y v)⁻¹ * cp v.1 g.2 ∈ K2 (L v.1)} =
        ⋂ v, (fun y : ∀ v : D.S, GLv (Fin (n + 1)) v.1 => (y v)⁻¹ * cp v.1 g.2) ⁻¹' (K2 (L v.1) : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]; exact Iff.rfl
    rw [this]
    exact isOpen_iInter_of_finite fun v => (K2_open (L v.1)).preimage ((continuous_apply v).inv.mul continuous_const)
  obtain ⟨γ, hγ⟩ := (SimpleTraceFormula.Soft.waX (K := k) (n := n + 1) D.S).exists_mem_open ho
    ⟨fun v => cp v.1 g.2, fun v => by simp [one_mem]⟩
  refine ⟨γ, fun u hu => ?_⟩
  have := hγ ⟨u, hu⟩
  rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv]
  exact this
theorem phi_cont (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hU : Continuous (ser (GlobalWhittakerProduct L true W ξ))) :
    Continuous (Phi L W ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := weakApproximation_smallerLocalSubgroups L g0
  have hc : Continuous fun g : G k (n + 1) => (rationalToAdelicGL₄ k _ γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G k (n + 1) | InSmallerLocalSubgroups L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)} ∈ 𝓝 g0 :=
    ((isOpen_S L).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq H hξ γ g hg).symm
theorem moderateGrowth_phi_of_whittakerSeries (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (ser (GlobalWhittakerProduct L true W ξ))) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi L W ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin (n + 1)) k, IsOpen {x : GLFiniteAdeles k (n + 1) | ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) ∈ K2 (L u)} := fun γ =>
    (isOpen_S L).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => by
    obtain ⟨γ, hγ⟩ := weakApproximation_smallerLocalSubgroups L ((1, x) : G k (n + 1))
    exact Set.mem_iUnion.2 ⟨γ, hγ⟩
  have hb : ∀ γ : GL (Fin (n + 1)) k, ∃ C A : ℝ, ∀ b : G k (n + 1), b.2 ∈ (fun x => (rationalToAdelicGL₄ k _ γ)⁻¹.2 * x) '' Ω →
      ‖ser (GlobalWhittakerProduct L true W ξ) b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin (n + 1)) k → ℝ := fun γ => 1 + (n + 1 : ℕ) * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k _ γ)⁻¹ + (n + 1 : ℕ) * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg (rationalToAdelicGL₄ k _ γ)⁻¹)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (archimedeanNorm_nonneg ((rationalToAdelicGL₄ k _ γ)⁻¹)⁻¹)
    simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, ∀ u ∈ D.S, cp u ((rationalToAdelicGL₄ k _ γ)⁻¹.2 * a.2) ∈ K2 (L u) := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k _ γ)⁻¹ * a
  have hΦ : Phi L W ξ a = ser (GlobalWhittakerProduct L true W ξ) b := phi_eq H hξ γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := UnitaryConverseTheorem.hI_ge b
  have ha1 := UnitaryConverseTheorem.hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖ser (GlobalWhittakerProduct L true W ξ) b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)
end SolubleTowers.UnitaryConverse.Automorphy₂
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.Automorphy₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite mirabolic_decomposition₂ lastBasisVector_vecMul₂ eA_vecMul_emb eA_vecMul_xk)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem weakApproximation_mirabolic (L : D.L) (z : ∀ v : D.S, GLv (Fin (n + 1)) v.1) (hz : ∀ v, IsMirabolic (z v)) :
    ∃ (b : Fin n → k) (δ : GL (Fin n) k), ∀ u (hu : u ∈ D.S),
      (cp u (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b * emb n.le_succ δ)).2)⁻¹ * z ⟨u, hu⟩ ∈ (L u).K' := by
  choose g x hx using fun v => mirabolic_decomposition₂ (hz v)
  let f : ∀ v : D.S, (Fin n → ∀ v : D.S, Fv k v.1) × (∀ v : D.S, GLv (Fin n) v.1) → GLv (Fin (n + 1)) v.1 := fun v p =>
    (xk (Nat.lt_succ_self n) (fun i => p.1 i v) * emb n.le_succ (p.2 v))⁻¹ * z v
  have fc : ∀ v, Continuous (f v) := fun v => (((continuous_xk (Nat.lt_succ_self n)).comp
    (continuous_pi fun i => (continuous_apply v).comp ((continuous_apply i).comp continuous_fst))).mul
    ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont n.le_succ).comp ((continuous_apply v).comp continuous_snd))).inv.mul continuous_const
  have ho : IsOpen {p | ∀ v, f v p ∈ (L v.1).K'} := by
    have : {p | ∀ v, f v p ∈ (L v.1).K'} = ⋂ v, (f v) ⁻¹' ((L v.1).K' : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [this]
    exact isOpen_iInter_of_finite fun v => (L v.1).op.preimage (fc v)
  have hd : DenseRange (Prod.map (fun (b : Fin n → k) (i : Fin n) (v : D.S) => toV v.1 (b i))
      (fun (δ : GL (Fin n) k) (v : D.S) => cp v.1 (rationalToAdelicGL₄ k _ δ).2)) :=
    DenseRange.prodMap (DenseRange.piMap fun _ => SimpleTraceFormula.Soft.dense_S D.S) (SimpleTraceFormula.Soft.waX D.S)
  obtain ⟨⟨b, δ⟩, h⟩ := hd.exists_mem_open ho ⟨(fun i v => x v i, g), fun v => by
    simp only [f]
    rw [← hx v, inv_mul_cancel]; exact one_mem _⟩
  refine ⟨b, δ, fun u hu => ?_⟩
  have := h ⟨u, hu⟩
  rw [localComponent_rational, map_mul, RankinSelbergTheory.C2.map_xk]
  have e : GeneralLinearGroup.map (toV u) (emb n.le_succ δ) = emb n.le_succ (cp u (rationalToAdelicGL₄ k _ δ).2) := by
    rw [localComponent_rational]; exact RankinSelbergTheory.RootExchange₂.emb_map _ _ _
  rw [e]
  exact this
theorem U_zero (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hz : ∀ g, InLocalSubgroups L g → ser (GlobalWhittakerProduct L true W ξ) g = 0) (g) :
    ser (GlobalWhittakerProduct L true W ξ) g = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : RationalUnipotentQuotient k n, GlobalWhittakerProduct L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by unfold ser; simp [hall])
  set y := em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g with hy
  have hw : ∀ u ∈ D.S, (L u).w true (cp u y.2) ≠ 0 := fun u hu =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hq) u hu
  have ex : ∀ v : D.S, ∃ z : GLv (Fin (n + 1)) v.1, IsMirabolic z ∧ ∃ k' ∈ (L v.1).K', cp v.1 g.2 = z * k' := fun v => by
    obtain ⟨x, -, hx⟩ := (L v.1).sup1
    obtain ⟨a, k', hk', ha, e⟩ := hx _ (hw v.1 v.2)
    have hc : IsMirabolic (cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2) := by
      rw [RankinSelbergTheory.RootExchange₂.em_rat, localComponent_rational, show GeneralLinearGroup.map (toV v.1) (emb n.le_succ q.out) = _ from RankinSelbergTheory.RootExchange₂.emb_map _ _ _]
      exact eA_vecMul_emb _
    refine ⟨(cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2)⁻¹ * a * emb n.le_succ x,
      (hc.inv.mul (isMirabolic_of_unitriangular ha)).mul (eA_vecMul_emb _), k', hk', ?_⟩
    have : cp v.1 y.2 = cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2 * cp v.1 g.2 := by
      rw [hy, Prod.snd_mul, map_mul]
    rw [this] at e
    rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e, inv_mul_cancel_left]
  choose z hz1 k' hk' hzk using ex
  obtain ⟨b, δ, h⟩ := weakApproximation_mirabolic L z hz1
  set p := xk (Nat.lt_succ_self n) b * emb n.le_succ δ
  have hK : InLocalSubgroups L ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := fun u hu => by
    rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv, hzk ⟨u, hu⟩, ← mul_assoc]
    exact mul_mem (h u hu) (hk' ⟨u, hu⟩)
  have e : ser (GlobalWhittakerProduct L true W ξ) g = ser (GlobalWhittakerProduct L true W ξ) ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := by
    conv_lhs => rw [show g = rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b) * (rationalToAdelicGL₄ k _ (emb n.le_succ δ) * ((rationalToAdelicGL₄ k _ p)⁻¹ * g)) by
      simp only [p, map_mul]; group]
    rw [whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ)]
  exact hne (e.trans (hz _ hK))
end SolubleTowers.UnitaryConverse.Automorphy₂
end
end
end
section
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.Automorphy₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
end
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
def wA (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (x : ∀ u : AdelicSymplecticBasics.Pl k, GLv (Fin n) u) (a : G k (n + 1)) : ℂ :=
  W a.1 * ∏ u ∈ D.S, (L u).w true (cp u a.2 * emb n.le_succ (x u))
theorem wg {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b a : G k (n + 1)) :
    GlobalWhittakerProduct L true W ξ (b * gA D.S X a) = wA L W x (b * a) * ξ b.2 := by
  have e1 : ξ (b.2 * (pG D.S _ a.2 * X)) = ξ b.2 := by
    have := congrFun (rt_congr_off_finset hξ (h := pG D.S _ a.2 * X) (h' := 1) fun v hv => by
      rw [map_mul, cp_pG_of_not_mem hv, hX.2 v hv, one_mul, map_one]) b.2
    simpa [SymplecticTransfer.rightTranslate_apply₂] using this
  have e2 : ∀ u ∈ D.S, (L u).w true (cp u (b * gA D.S X a).2) = (L u).w true (cp u (b * a).2 * emb n.le_succ (x u)) :=
    fun u hu => by
      congr 1
      simp only [gA, Prod.snd_mul, map_mul, cp_pG_of_mem hu, hX.1 u hu, mul_assoc]
  unfold GlobalWhittakerProduct wA
  rw [Finset.prod_congr rfl e2]
  simp only [gA, Prod.fst_mul, Prod.snd_mul, e1]
  ring
theorem wg1 {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (a : G k (n + 1)) :
    GlobalWhittakerProduct L true W ξ (gA D.S X a) = wA L W x a * ξ 1 := by
  simpa using wg (L := L) (W := W) hX hξ 1 a
theorem whittaker_of_context (H : Ctx L W) {x} {X} (hX : IsEmbeddedAtRamifiedPlaces D.S x X) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (h1 : ξ 1 ≠ 0) :
    SemilocalWhittakerData (LocalWhittakerSpaces D.φ) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) := by
  refine ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK, fun v W' hW' u hu a => ?_, ?_, fun h hh a => ?_, fun u hu hU a => ?_⟩
  · rw [additiveCharacter_single_place, span_wh' hW' u hu a]
    have := UnitaryLift.PsiM.std_eq (ptV k v.1)
    congr 3
  · have e : wA L W x = fun a => GlobalWhittakerProduct L true W ξ (gA D.S X a) / ξ 1 := funext fun a => by
      rw [wg1 hX hξ, mul_div_cancel_right₀ _ h1]
    rw [e]
    exact ((H.gt ξ hξ).cont.comp (continuous_gA _ _)).div_const _
  · unfold wA
    rw [show (a * ((1, h) : G k (n + 1))).1 = a.1 from mul_one a.1]
    refine congrArg _ (Finset.prod_congr rfl fun u hu => ?_)
    rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  · have c := (H.gt ξ hξ).wh u hU (gA D.S X a)
    rw [wg hX hξ, wg1 hX hξ] at c
    have e : ξ u.2 = ξ 1 := by
      have := congrFun (rt_congr_off_finset hξ (h := u.2) (h' := 1) fun v hv => by
        rw [map_one]; exact LocalHarmonicAnalysis.NumberFieldFlath.mem_supportedAtSubgroup.1 hu v hv) 1
      simpa [SymplecticTransfer.rightTranslate_apply₂] using this
    rw [e, ← mul_assoc] at c
    exact mul_right_cancel₀ h1 c
end SolubleTowers.UnitaryConverse.Automorphy₂
end
end
section
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.UnitaryConverse.Automorphy₂
open UnitaryConverseTheorem UnitaryConverseTheorem.Cp UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb)
open RankinSelbergTheory.RootExchange₂ (em_rat)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem term_eq (w : G k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (a) (γ : GL (Fin (n + 1)) k) :
    term D.S w (kk n) ξ a 1 γ = w (rationalToAdelicGL₄ k _ γ * a) * ξ (rationalToAdelicGL₄ k _ γ).2 := by
  have p := detNormOutside_pos (S := D.S) γ
  unfold term kk
  rw [one_mul, mul_assoc (w _), ← Complex.ofReal_mul, ← Real.rpow_add p]
  simp
theorem nz0 (H : Ctx L W) (hn : 1 ≤ n) (h1 : W 1 ≠ 0)
    (hc : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), LocallyUniformAbsConv fun (q : RationalUnipotentQuotient k n) g => GlobalWhittakerProduct L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g))
    (h0 : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InLocalSubgroups L g → ser (GlobalWhittakerProduct L true W ξ) g = 0) : False := by
  choose x hx hx' using fun u => (L u).sup1
  obtain ⟨X, hX1, hX2⟩ := ex_X (fun u => emb n.le_succ (x u)) D.S
  have hX : IsEmbeddedAtRamifiedPlaces D.S x X := ⟨hX1, hX2⟩
  obtain ⟨ξ0, hξ0, h10⟩ := UnitaryConverseTheorem.exists_one H.lf
  obtain ⟨R, hR⟩ := SymplecticTransfer.exists_reps_left (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp (n + 1) 0 k)
  have hτ : ∀ {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (q : RationalUnipotentQuotient k n) a,
      term D.S (wA L W x) (kk n) ξ a 1 (eqQ R q) = GlobalWhittakerProduct L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * gA D.S X a) := fun hξ q a => by
    rw [term_eq, wg hX hξ, em_rat]
    rfl
  have := UnitaryConverseTheorem.whittakerCoefficientFormula_holds k D.S (n + 1) (LocalWhittakerSpaces D.φ) (by omega) H.lf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK k) (wA L W x) (MirabolicCosetRepresentatives R) (Pif (LocalWhittakerSpaces D.φ) : Set _) (kk n)
    (whittaker_of_context H hX hξ0 h10) (isReps_mirabolicCosetRepresentatives hR) (Submodule.span_eq _) (by simp [kk])
    (fun ξ hξ => ⟨locallyUniformAbsConv_of_comp (eqQ R) (continuous_gA _ _) (hτ hξ) (hc ξ hξ), fun a => by
      rw [← (eqQ R).tsum_eq]
      simp only [hτ hξ]
      exact U_zero H hξ (h0 ξ hξ) _⟩)
  unfold wA at this
  refine mul_ne_zero h1 (Finset.prod_ne_zero_iff.2 fun u hu => ?_) this
  simpa using hx u
theorem globalWhittakerProduct_add_apply (ξ η : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalWhittakerProduct L b W (ξ + η) g = GlobalWhittakerProduct L b W ξ g + GlobalWhittakerProduct L b W η g := by
  simp only [GlobalWhittakerProduct, Pi.add_apply]; ring
theorem globalWhittakerProduct_smul_apply (c : ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (b g) : GlobalWhittakerProduct L b W (c • ξ) g = c * GlobalWhittakerProduct L b W ξ g := by
  simp only [GlobalWhittakerProduct, Pi.smul_apply, smul_eq_mul]; ring
theorem ser_K {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {X : GLFiniteAdeles k (n + 1)} (h1 : ∀ u ∈ D.S, cp u X ∈ (L u).K') (h2 : ∀ v ∉ D.S, cp v X = 1) :
    ∃ c : ℂ, ∀ y, ser (GlobalWhittakerProduct L true W ξ) (y * ((1, X) : G k (n + 1))) = c * ser (GlobalWhittakerProduct L true W ξ) y := by
  refine ⟨∏ u ∈ D.S, ((D.t u).χ (UnitaryConverseTheorem.Cp.ul (cp u X)))⁻¹, fun y => ?_⟩
  unfold ser
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [← mul_assoc]
  set z := em n.le_succ (rationalToAdelicGL₄ k _ q.out) * y with hz
  have e1 : ξ (z.2 * X) = ξ z.2 := by
    have := congrFun (rt_congr_off_finset hξ (h := X) (h' := 1) fun v hv => by rw [h2 v hv, map_one]) z.2
    simpa [SymplecticTransfer.rightTranslate_apply₂] using this
  have e2 : ∀ u ∈ D.S, (L u).w true (cp u (z * ((1, X) : G k (n + 1))).2) =
      ((D.t u).χ (UnitaryConverseTheorem.Cp.ul (cp u X)))⁻¹ * (L u).w true (cp u z.2) := fun u hu => by
    rw [Prod.snd_mul, map_mul]; exact (L u).rk true _ (h1 u hu) _
  unfold GlobalWhittakerProduct
  rw [Finset.prod_congr rfl e2, Finset.prod_mul_distrib]
  simp only [Prod.fst_mul, Prod.snd_mul, mul_one, e1]
  ring
theorem _root_.SolubleTowers.UnitaryConverse.tAut : AutomorphyReduction := by
  intro hL hG hC hV hIn k _ n D L
  obtain ⟨hLF, hloc⟩ := hL hIn k n D
  obtain ⟨W, hW, hW1⟩ := D.fam.ne
  obtain ⟨C, hCuv⟩ := hV hIn k n D L
  have H : Ctx L W := ⟨hW, hLF, fun ξ hξ => (hG hIn k n D L W hW ξ hξ true).1,
    fun ξ hξ => (hG hIn k n D L W hW ξ hξ false).2, ⟨C, fun ξ hξ g hg => hCuv W hW ξ hξ g hg⟩⟩
  have hn : 1 ≤ n := by have := D.hn; omega
  have cv := fun ξ (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) => hC k n hn true _ (H.gt ξ hξ)
  have hadd : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ η ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, ser (GlobalWhittakerProduct L true W (ξ + η)) g =
      ser (GlobalWhittakerProduct L true W ξ) g + ser (GlobalWhittakerProduct L true W η) g := fun ξ hξ η hη g => by
    unfold ser
    simp only [globalWhittakerProduct_add_apply]
    exact (summable_of_locallyUniformAbsConv (cv ξ hξ).1 g).tsum_add (summable_of_locallyUniformAbsConv (cv η hη).1 g)
  have hsmul : ∀ (c : ℂ) ξ g, ser (GlobalWhittakerProduct L true W (c • ξ)) g = c * ser (GlobalWhittakerProduct L true W ξ) g := fun c ξ g => by
    unfold ser
    simp only [globalWhittakerProduct_smul_apply]
    exact tsum_mul_left
  let L' : Pif (LocalWhittakerSpaces D.φ) →ₗ[ℂ] (G k (n + 1) → ℂ) :=
    { toFun := fun ξ => Phi L W ξ.1
      map_add' := fun ξ η => funext fun g => hadd ξ.1 ξ.2 η.1 η.2 _
      map_smul' := fun c ξ => funext fun g => hsmul c ξ.1 _ }
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L'
  have hΨξ : ∀ ξ (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)), Ψ ξ = Phi L W ξ := fun ξ hξ => congrArg (fun f => f ⟨ξ, hξ⟩) hΨ
  refine ⟨Ψ, fun ξ hξ => ?_, ?_⟩
  · rw [hΨξ ξ hξ]
    refine ⟨phi_cont H hξ (cv ξ hξ).2.1, moderateGrowth_phi_of_whittakerSeries H hξ (cv ξ hξ).2.2, fun γ a => phi_rat H hξ γ (weakApproximation_smallerLocalSubgroups L a), fun h hh => ?_⟩
    rw [hΨξ _ (rInv_Pif_of_locFam H.lf h ξ hξ)]
    funext g
    rw [phi_rightTranslate_of_exists_rational H hξ hh (weakApproximation_smallerLocalSubgroups L g), SymplecticTransfer.rightTranslate_apply₂]
  · by_contra hcon
    push Not at hcon
    refine nz0 H hn hW1 (fun ξ hξ => (cv ξ hξ).1) fun ξ hξ g hg => ?_
    obtain ⟨X, hX1, hX2⟩ := ex_X (fun u => cp u g.2) D.S
    obtain ⟨c, hc⟩ := ser_K (L := L) (W := W) hξ (X := X) (fun u hu => by rw [hX1 u hu]; exact hg u hu) hX2
    have hg2 : InSmallerLocalSubgroups L (g * ((1, X⁻¹) : G k (n + 1))) := fun u hu => by
      rw [Prod.snd_mul, map_mul]
      show cp u g.2 * cp u X⁻¹ ∈ _
      rw [map_inv, hX1 u hu, mul_inv_cancel]; exact one_mem _
    have h0 := hc (g * ((1, X⁻¹) : G k (n + 1)))
    rw [show g * ((1, X⁻¹) : G k (n + 1)) * ((1, X) : G k (n + 1)) = g by rw [mul_assoc, Prod.mk_mul_mk]; simp,
      ← phi_eq_whittakerSeries H hξ _ hg2, ← hΨξ ξ hξ, hcon ξ hξ] at h0
    simpa using h0
end SolubleTowers.UnitaryConverse.Automorphy₂
end
end
end
