import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SiegelSetVolume
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
open WhittakerFunctionals
theorem chain (c : ℝ) : ∃ c', ∀ t : ι → ℝ, (∀ i j, i ⋖ j → -c ≤ t i - t j) → ∀ a b, a ≤ b → -c' ≤ t a - t b := by
  classical
  let _ : LocallyFiniteOrder ι := Fintype.toLocallyFiniteOrder
  let r : ι → ℕ := fun a => (Finset.univ.filter (· < a)).card
  have r1 : ∀ a b, a < b → r a < r b := fun a b h => Finset.card_lt_card ⟨fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩, fun hs => by
      simpa using hs (x := a) (by simpa using h)⟩
  refine ⟨|c| * Fintype.card ι, fun t h a b hab => ?_⟩
  have : Antitone fun a => t a - |c| * r a := (antitone_iff_forall_covBy _).2 fun i j hij => by
    have : (r i : ℝ) + 1 ≤ r j := by exact_mod_cast r1 i j hij.lt
    nlinarith [h i j hij, le_abs_self c, abs_nonneg c]
  have h1 := this hab
  have : (r b : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ _
  have : (0 : ℝ) ≤ r a := by positivity
  dsimp only at h1
  nlinarith [abs_nonneg c]
theorem LA_det_aT (t : ι → ℝ) : LA (aT t : GL ι (AA F S0)).val.det = Fintype.card (InfinitePlace F) * ∑ i, t i := by
  rw [aT, dU, det_diagonal, lg.prod _ fun i => (eU (t i)).isUnit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => LA_eA_eq_card_mul _
def mk1 (g : GL ι (AA F S0)) (h : LA g.val.det = 0) : G1 F S0 ι := ⟨toG g, mem_normOneAdelicGL_iff.2 (by rw [abDet_toG, h, Real.exp_zero])⟩
def ρL (w : InfinitePlace F) : G1 F S0 ι →* Matrix ι ι ℝ :=
  (evR w).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp (G1 F S0 ι).subtype))
theorem ρL_eq {w} {g : G1 F S0 ι} {g'} (h : toG g' = g.1) : ρL w g = g'.val.map (evW w) := by
  show g.1.1.val.map (evR w) = _
  rw [← h]; rfl
theorem pull_cpt {S : Set (GL ι (AA F S0))} (h : IsCompact S) :
    IsCompact (Subtype.val ⁻¹' (toG '' S) : Set (G1 F S0 ι)) :=
  isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage (h.image continuous_toG₂)
theorem LA_det_mul_eq_add (a b : GL ι (AA F S0)) : LA (a * b).val.det = LA a.val.det + LA b.val.det := by
  rw [Units.val_mul, det_mul, lg.1 _ _ (gl_det_isUnit a) (gl_det_isUnit b)]
theorem siegel1 : ∃ (ω : Set (GL ι (AA F S0))) (D : Set (ι → (AA F S0)ˣ)) (c R : ℝ), IsCompact ω ∧ IsCompact D ∧
    (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : G1 F S0 ι, ∃ γ ∈ (ΓL F S0 ι).subgroupOf (G1 F S0 ι), ∃ u ∈ ω, ∃ t, ∃ d ∈ D,
      ∃ k ∈ AdelicMaximalCompact₃ F S0 ι, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ R ∧ (γ * g).1 = toG (u * aT t * (dU d * k)) := by
  obtain ⟨ω, D, c, h1, h2, h3, h4⟩ := siegel (F := F) (S0 := S0) (ι := ι)
  obtain ⟨c', hc⟩ := chain (ι := ι) c
  obtain ⟨B, hB⟩ := ((h2.image continuous_dU).mul isCompact_adelicMaximalCompact₃).bddAbove_image (f := fun y => |Real.log (abDet (toG y))|)
    ((abDet_cont.comp continuous_toG₂).log fun y => (abDet_pos _).ne').abs.continuousOn
  refine ⟨ω, D, c', B, h1, h2, h3, fun g => ?_⟩
  obtain ⟨g', hg⟩ := toG_surjective₂ g.1
  obtain ⟨γ, u, hu, t, d, hd, k, hk, h, e⟩ := h4 g'
  have e' : rationalToAdelicGL₃ γ * g.1 = toG (u * aT t * (dU d * k)) := by rw [← e, map_mul, hg, toG_map_eq_ratGL]
  refine ⟨⟨rationalToAdelicGL₃ γ, rationalPointsGL_le_normOne (mem_ΓL.2 ⟨_, rfl⟩)⟩, mem_ΓL.2 ⟨_, rfl⟩, u, hu, t, d, hd, k, hk, hc t h, ?_, e'⟩
  have a := congrArg abDet e'
  rw [abDet_mul, adelicAbsDet_rationalGL, mem_normOneAdelicGL_iff.1 g.2, abDet_toG, LA_det_mul_eq_add, LA_det_mul_eq_add, (h3 u hu).det, lg.one, LA_det_aT, one_mul,
    eq_comm, Real.exp_eq_one_iff] at a
  have b : |Real.log (abDet (toG (dU d * k)))| ≤ B := hB ⟨_, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, rfl⟩
  rw [abDet_toG, Real.log_exp, show LA (dU d * k).val.det = -(Fintype.card (InfinitePlace F) * ∑ i, t i) by linarith,
    abs_neg, abs_mul] at b
  have : (1 : ℝ) ≤ Fintype.card (InfinitePlace F) := by exact_mod_cast Fintype.card_pos
  exact (le_mul_of_one_le_left (abs_nonneg _) (this.trans (le_abs_self _))).trans b
set_option maxHeartbeats 1600000 in
theorem generalLinearFiniteVolume_totallyReal (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) : GeneralLinearFiniteVolume F S0 := by
  intro ι _ _ _ m
  have := m.haar
  obtain ⟨ω, D, c, R, h1, h2, h3, h4⟩ := siegel1 (F := F) (S0 := S0) (ι := ι)
  have hY := (h2.image continuous_dU).mul (isCompact_adelicMaximalCompact₃ (F := F) (S0 := S0) (ι := ι))
  have hB : IsCompact (univ.pi fun _ : ι => Icc (-R) R) := isCompact_univ_pi fun _ => isCompact_Icc
  rcases subsingleton_or_nontrivial ι with hι | hι
  · refine (fd_le m.μ m.fd fun g => ?_).trans_lt (pull_cpt ((h1.mul (hB.image aT_cont)).mul hY)).measure_lt_top
    obtain ⟨γ, hγ, u, hu, t, d, hd, k, hk, -, h, e⟩ := h4 g
    refine ⟨γ, hγ, _, ⟨_, ⟨u, hu, _, ⟨t, fun i _ => abs_le.1 ?_, rfl⟩, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, rfl⟩, e.symm⟩
    rwa [Fintype.sum_subsingleton _ i] at h
  obtain ⟨a, ha⟩ := Finite.exists_min (id : ι → ι)
  obtain ⟨b, hb⟩ := Finite.exists_max (id : ι → ι)
  have hab : a < b := lt_of_le_of_ne (ha b) fun e => by
    obtain ⟨x, y, h⟩ := exists_pair_ne ι
    exact h ((le_antisymm (hb x) (e ▸ ha x)).trans (le_antisymm (hb y) (e ▸ ha y)).symm)
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  have hC : IsCompact (⋃ i, ⋃ j, (fun u : GL ι (AA F S0) => u.val i j) '' ω) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => h1.image (gl_entry_cont i j)
  obtain ⟨K, k1, l1⟩ := cpt_GL (ι := ι) (((box_cpt (Real.exp c)).mul hC).insert 0)
  obtain ⟨B, hB'⟩ := h1.bddAbove_image (f := fun u => |evW w (u.val a b)|)
    ((continuous_evW w).comp (gl_entry_cont a b)).abs.continuousOn
  let r : ℝ → AA F S0 := fun s => ((fun _ => s, 0), 0)
  let x' : ℝ → GL ι (AA F S0) := fun s => ⟨transvection a b (r s), transvection a b (-r s),
    by rw [transvection_mul_transvection_same _ _ hab.ne]; simp, by rw [transvection_mul_transvection_same _ _ hab.ne]; simp⟩
  have tc : Continuous fun s : AA F S0 => transvection a b s := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  have rc : Continuous r := by fun_prop
  have xc : Continuous x' := Units.continuous_iff.2 ⟨tc.comp rc, tc.comp rc.neg⟩
  have x0 : ∀ s, LA (x' s).val.det = 0 := fun s => by
    rw [show (x' s).val.det = 1 from det_transvection_of_ne a b hab.ne _, lg.one]
  have xr : ∀ s, ρL w (mk1 (x' s) (x0 s)) = transvection a b s := fun s => by
    rw [ρL_eq (g' := x' s) rfl]
    ext i j
    simp only [x', transvection, Matrix.map_apply, Matrix.add_apply, map_add, single, of_apply, one_apply, apply_ite (evW w),
      map_one, map_zero]
    rfl
  have n0 : (0 : ℝ) < Fintype.card ι := by positivity
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let mn : (ι → ℝ) → ι → ℝ := fun t _ => (∑ i, t i) / Fintype.card ι
  have A0 : ∀ t, LA (aT (t - mn t) : GL ι (AA F S0)).val.det = 0 := fun t => by
    rw [LA_det_aT]; simp [mn, Finset.sum_sub_distrib]; field_simp; ring
  refine vol_fin m.μ (ρ := ρL w) (wt := wt) ?_ (pull_cpt (k1.inter_right ((rad_closed wt).preimage Units.continuous_val)))
    (pull_cpt ((hB.image aT_cont).mul hY)) ?_ ?_ (x := fun s => mk1 (x' s) (x0 s)) ((continuous_toG₂.comp xc).subtype_mk _)
    (fun s i j h => ?_) (a := a) (b := b) (fun s M h => ?_) (A := fun t => mk1 _ (A0 t))
    ((continuous_toG₂.comp (aT_cont.comp (by fun_prop))).subtype_mk _) (fun s t => Subtype.ext ?_) (fun t => ?_) m.fd
    (C := |B| * Real.exp (2 * c + R)) (k := (Fintype.card ι : ℝ)⁻¹) (by positivity) fun g => ?_
  · exact (Units.continuous_val.comp continuous_subtype_val.fst).matrix_map ((continuous_apply w).comp continuous_fst)
  · rintro u ⟨u', h, e⟩
    rw [ρL_eq e]; exact Rad.map h.2 _
  · rintro y ⟨_, ⟨_, ⟨t, -, rfl⟩, _, ⟨_, ⟨d, -, rfl⟩, k, hk, rfl⟩, rfl⟩, e⟩
    rw [ρL_eq e]
    simp only [Units.val_mul, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k.val.map _), hk.1 w]
    simp only [aT, dU, diagonal_map (map_zero (evW w)), diagonal_transpose, Matrix.one_mul, diagonal_mul_diagonal]
    exact isDiag_diagonal _
  · rw [xr, transvection, Matrix.add_apply, single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact (hw hab).not_ge h
  · rw [xr, transvection_mul_apply_same, h b b le_rfl]; simp [add_comm]
  · show toG _ = toG _ * toG _
    rw [← map_mul, ← aT_add]; congr 2; funext i; simp [mn, Finset.sum_add_distrib]; ring
  · rw [ρL_eq (g' := aT (t - mn t)) rfl]
    exact (isDiag_diagonal _).map (map_zero _)
  obtain ⟨γ, hγ, u, hu, t, d, hd, k, hk, ht, hR, e⟩ := h4 g
  have ent : ∀ i j, ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val i j = eA' (t j - t i) * u.val i j := fun i j => by
    rw [aT, dU_conj_apply, mul_right_comm]
    congr 1
    exact (e_add _ _).symm.trans (congrArg _ (by simp [mn]))
  have ru : Rad wt ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val := fun i j h => by
    rw [ent, (isUpperUnitriangular_iff_rad hw).1 (h3 u hu) i j h, one_apply]
    split_ifs with o
    · simp [o, e_zero]
    · simp
  have u0 : LA ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val.det = 0 := by rw [ru.det, lg.one]
  have m1 : |(∑ i, t i) / Fintype.card ι| ≤ R := by
    rw [abs_div, abs_of_pos n0]; exact (div_le_self (abs_nonneg _) n1).trans hR
  have e2 : γ * g = mk1 _ (A0 t) * mk1 _ u0 * ((mk1 _ (A0 t) * mk1 _ u0)⁻¹ * (γ * g)) := by group
  refine ⟨γ, hγ, t, mk1 _ u0, ⟨_, ⟨l1 _ ru.det fun i j => ?_, ru⟩, rfl⟩, _, ⟨aT (mn t) * (dU d * k),
    ⟨_, ⟨mn t, fun i _ => abs_le.1 m1, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, rfl⟩, ?_⟩, e2, ?_⟩
  · rw [ent]
    rcases le_or_gt i j with o | o
    · exact .inr ⟨_, ⟨fun w => by simpa using by linarith [ht i j o], fun v => by simp⟩, _,
        mem_iUnion₂.2 ⟨i, j, u, hu, rfl⟩, rfl⟩
    · rw [h3 u hu i j o.le, one_apply_ne o.ne', mul_zero]; exact .inl rfl
  · show _ = (toG _ * toG _)⁻¹ * (γ * g).1
    have : (aT t : GL ι (AA F S0)) = aT (t - mn t) * aT (mn t) := by rw [← aT_add, sub_add_cancel]
    rw [e, ← map_mul, ← map_inv, ← map_mul, this]; congr 1; group
  · rw [ρL_eq (g' := (aT (t - mn t))⁻¹ * u * aT (t - mn t)) rfl, Matrix.map_apply, ent, map_mul, evW_eA_eq_exp, abs_mul,
      abs_of_pos (Real.exp_pos _), mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul ((hB' ⟨u, hu, rfl⟩).trans (le_abs_self B)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have k1 : ∀ i j, t i - t j ≤ t a - t b + 2 * c := fun i j => by linarith [ht a i (ha i), ht j b (hb j)]
    have k2 : ∀ i, |t i| ≤ t a - t b + 2 * c + R := fun i => by
      have p1 := Finset.sum_le_card_nsmul Finset.univ (fun j => t i - t j) _ fun j _ => k1 i j
      have p2 := Finset.sum_le_card_nsmul Finset.univ (fun j => t j - t i) _ fun j _ => k1 j i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p1 p2
      obtain ⟨q1, q2⟩ := abs_le.1 m1
      rw [le_div_iff₀ n0] at q1
      rw [div_le_iff₀ n0] at q2
      exact abs_le.2 ⟨le_of_mul_le_mul_left (by nlinarith) n0, le_of_mul_le_mul_left (by nlinarith) n0⟩
    have p := Finset.sum_le_card_nsmul Finset.univ (fun i => |t i|) _ fun i _ => k2 i
    rw [Finset.card_univ, nsmul_eq_mul, ← inv_mul_le_iff₀ n0] at p
    linarith
end LocalHarmonicAnalysis.Red
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open SymplecticTransfer Red WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
def eA (τ : ℝ) : R × B := (algebraMap ℝ R (Real.exp τ), 1)
theorem e_add (a b : ℝ) : (eA (a + b) : R × B) = eA a * eA b := by simp [eA, Real.exp_add]
theorem e_zero : (eA 0 : R × B) = 1 := by simp [eA, Prod.mk_one_one]
theorem e_neg (a : ℝ) : (eA (-a) : R × B) * eA a = 1 := by rw [← e_add, neg_add_cancel, e_zero]
theorem e_unit (a : ℝ) : IsUnit (eA a : R × B) := IsUnit.of_mul_eq_one _ (by rw [mul_comm, e_neg])
theorem e_cont : Continuous (eA : ℝ → R × B) := by unfold eA; fun_prop
theorem e_norm (a : ℝ) (x : R × B) : ‖(eA a * x).1‖ = Real.exp a * ‖x.1‖ := by
  rw [Prod.fst_mul, eA, ← Algebra.smul_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
theorem e_snd (a : ℝ) (x : R × B) : (eA a * x).2 = x.2 := one_mul _
variable (F R B) in
structure AD where
  φ : F →+* R × B
  L : R × B → ℝ
  d : ℝ
  d1 : 1 ≤ d
  lg : IsLogModule φ L
  Le : ∀ τ, L (eA τ) = d * τ
  O : Subring B
  OrderIsOpen : IsOpen (O : Set B)
  Oc : IsCompact (O : Set B)
  idl : ∀ U ∈ 𝓝 (0 : B), ∃ I : AddSubgroup B, IsOpen (I : Set B) ∧ (I : Set B) ⊆ U ∧ ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I
  dense : DenseRange fun q => (φ q).2
  cocpt : ∃ C, IsCompact C ∧ ∀ x, ∃ q, x + φ q ∈ C
  disc : ∀ C, IsCompact C → {q | φ q ∈ C}.Finite
  idele : ∃ C, IsCompact C ∧ ∀ t : (R × B)ˣ, ∃ (q : F) (τ : ℝ) (c : (R × B)ˣ), q ≠ 0 ∧ c.val ∈ C ∧ (c⁻¹).val ∈ C ∧
    t.val = φ q * eA τ * c.val
  χ : R →ₐ[ℝ] ℂ
variable (D : AD F R B)
def AD.box (r : ℝ) : Set (R × B) := {x | ‖x.1‖ ≤ r ∧ x.2 ∈ D.O}
theorem AD.box_cpt (r : ℝ) : IsCompact (D.box r) := by
  have := FiniteDimensional.proper_real R
  convert (isCompact_closedBall (0 : R) r).prod D.Oc using 1
  ext x; simp [AD.box]
theorem AD.dirichlet {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ y : R × B, ∃ p : ℕ, 1 ≤ p ∧ p ≤ N ∧ ∃ q : F,
    D.φ q + p * y ∈ D.box δ := by
  classical
  obtain ⟨C, c1, c3⟩ := D.cocpt
  have hV : D.box δ ∈ 𝓝 0 := inter_mem ((continuous_fst.norm.tendsto' 0 0 (by simp)).eventually (eventually_le_nhds hδ))
    ((D.OrderIsOpen.preimage continuous_snd).mem_nhds (zero_mem D.O))
  obtain ⟨V, hV', h⟩ := exists_nhds_half_neg hV
  obtain ⟨t, -, ht⟩ := c1.elim_nhds_subcover (fun x => {y | y - x ∈ V}) fun x _ =>
    ((continuous_sub_right x).tendsto' x 0 (sub_self x)) hV'
  refine ⟨t.card, fun y => ?_⟩
  choose q hq using c3
  have : ∀ i : ℕ, ∃ x ∈ t, (i : _) * y + D.φ (q (i * y)) - x ∈ V := fun i => by
    simpa using Set.mem_iUnion₂.1 (ht (hq (i * y)))
  choose x hx hx' using this
  have key : ∀ i j : ℕ, i < j → j < t.card + 1 → x i = x j → ∃ p : ℕ, 1 ≤ p ∧ p ≤ t.card ∧ ∃ q : F,
      D.φ q + p * y ∈ D.box δ := fun i j hij hj e => by
    have := h _ (hx' j) _ (hx' i)
    rw [e, show ∀ a b c d x : R × B, a + b - x - (c + d - x) = (b - d) + (a - c) by intros; ring,
      ← map_sub, ← sub_mul, ← Nat.cast_sub hij.le] at this
    exact ⟨j - i, by omega, by omega, _, this⟩
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.card + 1))
    (t := t) (by simp) (f := x) fun i _ => hx i
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (Finset.mem_range.1 hj) e
  · exact key j i h (Finset.mem_range.1 hi) e.symm
theorem AD.L_inv (c : (R × B)ˣ) : D.L (c⁻¹).val = -D.L c.val := by
  have := D.lg.1 _ _ (c⁻¹).isUnit c.isUnit
  rw [Units.inv_mul, D.lg.one] at this; linarith
theorem AD.minkowskiRankTwo_data : MinkowskiRankTwo D.φ D.L := by
  obtain ⟨C, hC, h⟩ := D.idele
  obtain ⟨B', hB⟩ := D.lg.2.2 C hC
  refine ⟨_, (D.box_cpt 1).union ((D.box_cpt 1).mul hC), fun M => ?_⟩
  have d0 : 0 < D.d := one_pos.trans_le D.d1
  obtain ⟨N, hN⟩ := D.dirichlet (Real.exp_pos (-(M / D.d)))
  refine ⟨B' + D.d * (M / D.d + N), ?_⟩
  rintro _ _ u ⟨t1, rfl⟩ ⟨t2, rfl⟩ hl
  obtain ⟨q, τ, c, q0, c1, c2, e⟩ := h (t1 * t2⁻¹)
  obtain ⟨p, p1, p2, x2, a1, a2⟩ := hN (D.φ q⁻¹ * u * (t2⁻¹).val)
  have l1 : τ + M / D.d ≤ -N := by
    have a := D.lg.1 _ _ t1.isUnit (t2⁻¹).isUnit
    have uq : IsUnit (D.φ q) := (IsUnit.mk0 _ q0).map _
    rw [← Units.val_mul, e, D.lg.1 _ _ (uq.mul (e_unit _)) c.isUnit, D.lg.1 _ _ uq (e_unit _), D.lg.2.1 _ q0, D.Le,
      D.L_inv] at a
    have := hB _ c2 (c⁻¹).isUnit
    rw [D.L_inv] at this
    refine le_of_mul_le_mul_left ?_ d0
    linarith
  have h1 := e_neg (R := R) (B := B) (M / D.d)
  have h2 : D.φ q⁻¹ * D.φ q = 1 := by rw [← map_mul, inv_mul_cancel₀ q0, map_one]
  have h3 := t2.inv_mul
  rw [Units.val_mul] at e
  refine ⟨p * q⁻¹, x2, mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (inv_ne_zero q0), t2.val * eA (-(M / D.d)),
    t2.isUnit.mul (e_unit _), ?_, (eA (τ + M / D.d) * (p : R × B)) * c.val, .inr ⟨_, ⟨?_, ?_⟩, _, c1, rfl⟩,
    eA (M / D.d) * (D.φ x2 + (p : R × B) * (D.φ q⁻¹ * u * (t2⁻¹).val)), .inl ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [D.lg.1 _ _ t2.isUnit (e_unit _), D.Le]
    apply le_of_eq; field_simp; ring
  · rw [e_norm, Prod.fst_natCast, ← map_natCast (algebraMap ℝ R), norm_algebraMap', Real.norm_natCast]
    have : (p : ℝ) ≤ Real.exp N := by
      have : (p : ℝ) ≤ N := by exact_mod_cast p2
      linarith [Real.add_one_le_exp (N : ℝ)]
    refine (mul_le_mul (Real.exp_le_exp.2 l1) this (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; simp
  · rw [e_snd, Prod.snd_natCast]; exact natCast_mem _ _
  · rw [e_norm]
    refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans_eq ?_
    rw [← Real.exp_add]; simp
  · rw [e_snd]; exact a2
  · rw [map_mul, map_natCast, e_add]
    linear_combination (p * D.φ q⁻¹ * t2.val) * e - (p * D.φ q⁻¹ * t1.val) * h3 +
      (p * t2.val * eA τ * c.val) * h2 - (p * t2.val * eA τ * c.val) * h1
  · rw [map_mul, map_natCast]
    linear_combination (-(t2.val * (D.φ x2 + p * (D.φ q⁻¹ * u * (t2⁻¹).val)))) * h1 - (p * D.φ q⁻¹ * u) * h3
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
def eU (τ : ℝ) : (R × B)ˣ := ⟨eA τ, eA (-τ), by rw [mul_comm, e_neg], e_neg τ⟩
def aT (t : ι → ℝ) : GL ι (R × B) := dU fun i => eU (t i)
theorem aT_add (s t : ι → ℝ) : (aT (s + t) : GL ι (R × B)) = aT s * aT t := by
  rw [aT, aT, aT, ← dU_map_mul]; congr 1; funext i; exact Units.ext (e_add _ _)
theorem aT_cont : Continuous (aT : (ι → ℝ) → GL ι (R × B)) :=
  continuous_dU.comp (continuous_pi fun i => Units.continuous_iff.2
    ⟨e_cont.comp (continuous_apply i), e_cont.comp (continuous_apply i).neg⟩)
theorem aT_conj (t : ι → ℝ) (u : GL ι (R × B)) (i j) : ((aT t)⁻¹ * u * aT t).val i j = eA (t j - t i) * u.val i j := by
  rw [aT, dU_conj_apply, mul_right_comm]
  congr 1
  exact (e_add _ _).symm.trans (congrArg _ (by ring))
abbrev AD.rat : GL ι F →* GL ι (R × B) := GeneralLinearGroup.map D.φ
theorem AD.uni_red : ∃ ω : Set (GL ι (R × B)), IsCompact ω ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ u : GL ι (R × B), IsUpperUnitriangularGL u →
    ∃ γ : GL ι F, D.rat γ * u ∈ ω := by
  obtain ⟨C, c1, c3⟩ := D.cocpt
  obtain ⟨K, k1, l1⟩ := cpt_GL (ι := ι) ((c1.insert 0).insert 1)
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  refine ⟨_, k1.inter_right ((rad_closed wt).preimage Units.continuous_val), fun u hu => (isUpperUnitriangular_iff_rad hw).2 hu.2,
    fun u hu => ?_⟩
  have rg := (isUpperUnitriangular_iff_rad hw).1 hu
  obtain ⟨γ, h1, h2⟩ := rad_reduce D.φ c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  have r2 := (h1.map D.φ).mul rg
  refine ⟨GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero), l1 _ r2.det fun a b => ?_, r2⟩
  show (γ.map D.φ * u.val) a b ∈ _
  by_cases h : wt b < wt a
  · refine .inr (.inr (h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))))
    exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · rw [r2 a b (not_lt.1 h), one_apply]; split_ifs <;> simp
def AD.χ' : R × B →+* ℂ := D.χ.toRingHom.comp (RingHom.fst _ _)
variable (ι) in
structure KD where
  K : Subgroup (GL ι (R × B))
  cpt : IsCompact (K : Set (GL ι (R × B)))
  iwa : ∀ g : GL ι (R × B), ∃ b, ∃ k ∈ K, b.val.IsUpperTriangular ∧ g = b * k
  uni : ∀ k ∈ K, k.val.map D.χ' * (k.val.map D.χ')ᴴ = 1
variable {D}
theorem siegel (P : KD D ι) : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c : ℝ), IsCompact ω ∧ IsCompact E ∧
    (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : GL ι (R × B), ∃ γ : GL ι F, ∃ u ∈ ω, ∃ t, ∃ d ∈ E, ∃ k ∈ P.K,
      (∀ i j, i ⋖ j → -c ≤ t i - t j) ∧ D.rat γ * g = u * aT t * (dU d * k) := by
  obtain ⟨c, hc⟩ := red D.lg D.minkowskiRankTwo_data P.K (isCompact_iUnion fun i => isCompact_iUnion fun j =>
    P.cpt.image (gl_entry_cont i j)) (fun k hk a c => mem_iUnion₂.2 ⟨a, c, k, hk, rfl⟩) P.iwa
  obtain ⟨C, hC, h⟩ := D.idele
  obtain ⟨B', hB⟩ := D.lg.2.2 C hC
  obtain ⟨ω, w1, w2, w3⟩ := D.uni_red (ι := ι)
  have d0 : 0 < D.d := one_pos.trans_le D.d1
  refine ⟨ω, _, (c + 2 * B') / D.d, w1, isCompact_univ_pi fun _ => cpt_units hC, w2, fun g => ?_⟩
  obtain ⟨γ, b, k, hk, hb, e, hl⟩ := hc g
  choose q τ d q0 d1 d2 e1 using fun i => h (up_unit hb i).unit
  simp only [IsUnit.unit_spec] at e1
  let Q : GL ι F := dU fun i => Units.mk0 (q i) (q0 i)
  let u := (D.rat Q)⁻¹ * b * (aT τ * dU d)⁻¹
  have hu : IsUpperUnitriangularGL u := fun i j hij => by
    have : u.val i j = D.φ (q i)⁻¹ * b.val i j * (((d j)⁻¹).val * eA (-τ j)) := by
      simp only [u, _root_.mul_inv_rev, ← map_inv]
      show (((Matrix.diagonal fun i => (q i)⁻¹).map D.φ) * b.val * ((Matrix.diagonal fun i => ((d i)⁻¹).val) *
        Matrix.diagonal fun i => (eA (-τ i) : R × B))) i j = _
      rw [diagonal_map (map_zero _), diagonal_mul_diagonal, mul_diagonal, diagonal_mul]
    rw [this]
    rcases hij.eq_or_lt with rfl | h
    · have h2 : D.φ (q j)⁻¹ * D.φ (q j) = 1 := by rw [← map_mul, inv_mul_cancel₀ (q0 j), map_one]
      rw [e1, one_apply_eq]
      linear_combination (eA (τ j) * (d j).val * ((d j)⁻¹).val * eA (-τ j)) * h2 +
        (eA (τ j) * eA (-τ j)) * (d j).inv_mul + e_neg (R := R) (B := B) (τ j)
    · rw [hb h, one_apply_ne h.ne']; simp
  obtain ⟨γ', h'⟩ := w3 u hu
  refine ⟨γ' * Q⁻¹ * γ, _, h', τ, d, fun i _ => ⟨d1 i, d2 i⟩, k, hk, fun i j hij => ?_, ?_⟩
  · have k : ∀ i, D.L (b.val i i) = D.d * τ i + D.L (d i).val := fun i => by
      have uq : IsUnit (D.φ (q i)) := (IsUnit.mk0 _ (q0 i)).map _
      rw [e1, D.lg.1 _ _ (uq.mul (e_unit _)) (d i).isUnit, D.lg.1 _ _ uq (e_unit _), D.lg.2.1 _ (q0 i), D.Le, zero_add]
    have a := hl i j hij
    have a1 := hB _ (d1 i) (d i).isUnit
    have a2 := hB _ (d2 j) ((d j)⁻¹).isUnit
    rw [D.L_inv] at a2
    rw [k, k] at a
    rw [← neg_div, div_le_iff₀ d0]
    linarith
  · rw [map_mul, map_mul, mul_assoc, e, map_inv]
    simp only [u]; group
variable (D)
def AD.LogDet₂ (g : GL ι (R × B)) : ℝ := D.L g.val.det
theorem AD.Ld_mul_eq_add (a b : GL ι (R × B)) : D.LogDet₂ (a * b) = D.LogDet₂ a + D.LogDet₂ b := by
  rw [AD.LogDet₂, Units.val_mul, det_mul, D.lg.1 _ _ (gl_det_isUnit a) (gl_det_isUnit b)]; rfl
theorem AD.Ld_eq_zero_of_det_eq_one {g : GL ι (R × B)} (h : g.val.det = 1) : D.LogDet₂ g = 0 := by rw [AD.LogDet₂, h, D.lg.one]
theorem AD.Ld_aT_eq_mul_sum (t : ι → ℝ) : D.LogDet₂ (aT t) = D.d * ∑ i, t i := by
  rw [AD.LogDet₂, aT, dU, det_diagonal, D.lg.prod _ fun i => (eU (t i)).isUnit, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => D.Le _
theorem AD.Ld_rat_eq_zero (γ : GL ι F) : D.LogDet₂ (D.rat γ) = 0 := by
  rw [AD.LogDet₂, show (D.rat γ).val.det = D.φ γ.val.det from (RingHom.map_det D.φ γ.val).symm]
  exact D.lg.2.1 _ γ.det_ne_zero
theorem AD.logDet₂_bd {S : Set (GL ι (R × B))} (h : IsCompact S) : ∃ b, ∀ g ∈ S, |D.LogDet₂ g| ≤ b := by
  obtain ⟨b, hb⟩ := D.lg.2.2 _ ((h.union h.inv).image Units.continuous_val.matrix_det)
  refine ⟨b, fun g hg => abs_le.2 ⟨?_, hb _ ⟨g, .inl hg, rfl⟩ (gl_det_isUnit g)⟩⟩
  have := D.Ld_mul_eq_add g⁻¹ g
  rw [inv_mul_cancel, D.Ld_eq_zero_of_det_eq_one (by simp)] at this
  have : D.LogDet₂ g⁻¹ ≤ b := hb _ ⟨g⁻¹, .inr (by simpa using hg), rfl⟩ (gl_det_isUnit _)
  linarith
variable {D}
theorem siegel1 (P : KD D ι) : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c r : ℝ), IsCompact ω ∧
    IsCompact E ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : GL ι (R × B), D.LogDet₂ g = 0 → ∃ γ : GL ι F, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ D.rat γ * g = u * aT t * (dU d * k) := by
  obtain ⟨ω, E, c, h1, h2, h3, h4⟩ := siegel P
  obtain ⟨c', hc⟩ := chain (ι := ι) c
  obtain ⟨b, hB⟩ := D.logDet₂_bd ((h2.image continuous_dU).mul P.cpt)
  refine ⟨ω, E, c', b, h1, h2, h3, fun g hg => ?_⟩
  obtain ⟨γ, u, hu, t, d, hd, k, hk, h, e⟩ := h4 g
  refine ⟨γ, u, hu, t, d, hd, k, hk, hc t h, ?_, e⟩
  have a := congrArg D.LogDet₂ e
  rw [D.Ld_mul_eq_add, D.Ld_rat_eq_zero, hg, D.Ld_mul_eq_add, D.Ld_mul_eq_add, D.Ld_eq_zero_of_det_eq_one (h3 u hu).det, D.Ld_aT_eq_mul_sum] at a
  have b := hB _ ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩
  rw [show D.LogDet₂ (dU d * k) = -(D.d * ∑ i, t i) by linarith, abs_neg, abs_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (D.d1.trans (le_abs_self _))).trans b
end LocalHarmonicAnalysis.FlathNumberField
end
end
section
open Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FlathNumberField
open SymplecticTransfer Red WhittakerFunctionals
variable {F R B : Type} [Field F] [CharZero F] [Countable F] [NormedCommRing R] [NormedAlgebra ℝ R] [NormOneClass R]
  [FiniteDimensional ℝ R] [Nontrivial R] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
variable {D : AD F R B} {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {j : H →* GL ι (R × B)} {Γ : Subgroup H}
def lm : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by ext a b; fin_cases a <;> fin_cases b <;> simp
  map_zero' := by ext a b; fin_cases a <;> fin_cases b <;> simp
  map_add' x y := by ext a b; fin_cases a <;> fin_cases b <;> simp [add_comm]
  map_mul' x y := by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
def rl : Matrix ι ι ℂ →+* Matrix (ι × Fin 2) (ι × Fin 2) ℝ := (compRingEquiv ι (Fin 2) ℝ).toRingHom.comp lm.mapMatrix
theorem rl_apply₂ (M : Matrix ι ι ℂ) (a b) : rl M a b = lm (M a.1 b.1) a.2 b.2 := rfl
theorem rl_conjTranspose (M : Matrix ι ι ℂ) : rl Mᴴ = (rl M)ᵀ := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [transpose_apply, rl_apply₂, rl_apply₂]
  fin_cases x <;> fin_cases y <;> simp [lm]
theorem rad_rl {wt : ι → ℤ} {M : Matrix ι ι ℂ} (h : Rad wt M) : Rad (fun a : ι × Fin 2 => wt a.1) (rl M) :=
  fun a b hab => by rw [rl_apply₂, h _ _ hab, ← rl_apply₂, map_one]
theorem isDiag_rl_diagonal (f : ι → ℝ) : (rl (diagonal fun i => (f i : ℂ))).IsDiag := by
  rintro ⟨a, x⟩ ⟨b, y⟩ h
  rw [rl_apply₂]
  by_cases e : a = b
  · subst e
    fin_cases x <;> fin_cases y <;> simp [lm] at h ⊢
  · simp [diagonal_apply_ne _ e]
theorem continuous_rl : Continuous (rl : Matrix ι ι ℂ → _) := continuous_matrix fun a b => by
  have := continuous_id.matrix_elem (R := ℂ) a.1 b.1
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  simp only [rl_apply₂]
  fin_cases x <;> fin_cases y <;> simp [lm] <;> fun_prop
theorem χ_cont : Continuous D.χ' := D.χ.toLinearMap.continuous_of_finiteDimensional.comp continuous_fst
theorem χ_e (τ : ℝ) : D.χ' (eA τ) = Real.exp τ := D.χ.commutes _
variable (D j Γ) in
structure IsNormOneEmbedding : Prop where
  emb : IsClosedEmbedding j
  rng : ∀ g, (∃ h, j h = g) ↔ D.LogDet₂ g = 0
  gam : ∀ h, h ∈ Γ ↔ ∃ γ, D.rat γ = j h
def IsNormOneEmbedding.mk1 (X : IsNormOneEmbedding D j Γ) (g : GL ι (R × B)) (h : D.LogDet₂ g = 0) : H := ((X.rng g).2 h).choose
theorem IsNormOneEmbedding.j_mk (X : IsNormOneEmbedding D j Γ) (g h) : j (X.mk1 g h) = g := ((X.rng g).2 h).choose_spec
theorem IsNormOneEmbedding.mk_cont (X : IsNormOneEmbedding D j Γ) {Y : Type} [TopologicalSpace Y] {f : Y → GL ι (R × B)} (c : Continuous f)
    (h : ∀ y, D.LogDet₂ (f y) = 0) :
    Continuous fun y => X.mk1 (f y) (h y) := X.emb.isInducing.continuous_iff.2 (c.congr fun y => (X.j_mk _ _).symm)
theorem IsNormOneEmbedding.sieg (X : IsNormOneEmbedding D j Γ) (P : KD D ι) : ∃ (ω : Set (GL ι (R × B))) (E : Set (ι → (R × B)ˣ)) (c r : ℝ),
    IsCompact ω ∧ IsCompact E ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : H, ∃ γ ∈ Γ, ∃ u ∈ ω, ∃ t, ∃ d ∈ E,
      ∃ k ∈ P.K, (∀ i j, i ≤ j → -c ≤ t i - t j) ∧ |∑ i, t i| ≤ r ∧ j (γ * g) = u * aT t * (dU d * k) := by
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := siegel1 P
  refine ⟨ω, E, c, r, h1, h2, h3, fun g => ?_⟩
  obtain ⟨γ, h⟩ := h4 (j g) ((X.rng _).1 ⟨g, rfl⟩)
  refine ⟨X.mk1 _ (D.Ld_rat_eq_zero γ), (X.gam _).2 ⟨γ, (X.j_mk _ _).symm⟩, ?_⟩
  rwa [map_mul, X.j_mk]
variable (D j) in
def ρL : H →* Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  rl.toMonoidHom.comp (D.χ'.mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp j))
theorem ρL_eq (g : H) : ρL D j g = rl ((j g).val.map D.χ') := rfl
theorem vol (X : IsNormOneEmbedding D j Γ) (P : KD D ι) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] {S : Set H}
    (hS : IsFundamentalDomain Γ S μ) : μ S < ⊤ := by
  obtain ⟨ω, E, c, r, h1, h2, h3, h4⟩ := X.sieg P
  have pc := fun {S} => X.emb.isCompact_preimage (K := S)
  have hY := (h2.image continuous_dU).mul P.cpt
  have hB : IsCompact (univ.pi fun _ : ι => Icc (-r) r) := isCompact_univ_pi fun _ => isCompact_Icc
  rcases subsingleton_or_nontrivial ι with hι | hι
  · refine (fd_le μ hS fun g => ?_).trans_lt (pc ((h1.mul (hB.image aT_cont)).mul hY)).measure_lt_top
    obtain ⟨γ, hγ, u, hu, t, d, hd, k, hk, -, h, e⟩ := h4 g
    refine ⟨γ, hγ, _, ⟨u, hu, _, ⟨t, fun i _ => abs_le.1 ?_, rfl⟩, rfl⟩, _, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, e.symm⟩
    rwa [Fintype.sum_subsingleton _ i] at h
  obtain ⟨a, ha⟩ := Finite.exists_min (id : ι → ι)
  obtain ⟨b, hb⟩ := Finite.exists_max (id : ι → ι)
  have hab : a < b := lt_of_le_of_ne (ha b) fun e => by
    obtain ⟨x, y, h⟩ := exists_pair_ne ι
    exact h ((le_antisymm (hb x) (e ▸ ha x)).trans (le_antisymm (hb y) (e ▸ ha y)).symm)
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  have hC : IsCompact (⋃ i, ⋃ j, (fun u : GL ι (R × B) => u.val i j) '' ω) :=
    isCompact_iUnion fun i => isCompact_iUnion fun j => h1.image (gl_entry_cont i j)
  obtain ⟨K, k1, l1⟩ := cpt_GL (ι := ι) (((D.box_cpt (Real.exp c)).mul hC).insert 0)
  obtain ⟨B', hB'⟩ := h1.bddAbove_image (f := fun u => ‖D.χ' (u.val a b)‖)
    (χ_cont.comp (gl_entry_cont a b)).norm.continuousOn
  let q : ℝ → R × B := fun s => (algebraMap ℝ R s, 0)
  let x' : ℝ → GL ι (R × B) := fun s => ⟨transvection a b (q s), transvection a b (-q s),
    by rw [transvection_mul_transvection_same _ _ hab.ne]; simp, by rw [transvection_mul_transvection_same _ _ hab.ne]; simp⟩
  have tc : Continuous fun s : R × B => transvection a b s := continuous_matrix fun i j => by
    simp only [transvection, Matrix.add_apply, single, of_apply]; split_ifs <;> fun_prop
  have rc : Continuous q := by fun_prop
  have xc : Continuous x' := Units.continuous_iff.2 ⟨tc.comp rc, tc.comp rc.neg⟩
  have x0 : ∀ s, D.LogDet₂ (x' s) = 0 := fun s => D.Ld_eq_zero_of_det_eq_one (det_transvection_of_ne a b hab.ne _)
  have xr : ∀ s, ρL D j (X.mk1 (x' s) (x0 s)) = rl (transvection a b (s : ℂ)) := fun s => by
    rw [ρL_eq, X.j_mk]
    congr 1
    ext i j
    have : D.χ' (q s) = s := D.χ.commutes _
    simp only [x', transvection, Matrix.map_apply, Matrix.add_apply, map_add, single, of_apply, one_apply,
      apply_ite D.χ', map_one, map_zero, this]
  have n0 : (0 : ℝ) < Fintype.card ι := by positivity
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let mn : (ι → ℝ) → ι → ℝ := fun t _ => (∑ i, t i) / Fintype.card ι
  have A0 : ∀ t, D.LogDet₂ (aT (t - mn t)) = 0 := fun t => by
    rw [D.Ld_aT_eq_mul_sum]; simp [mn, Finset.sum_sub_distrib]; right; field_simp; ring
  have ad : ∀ t : ι → ℝ, (aT t : GL ι (R × B)).val.map D.χ' = diagonal fun i => (Real.exp (t i) : ℂ) := fun t => by
    simp only [aT, dU, diagonal_map (map_zero D.χ'), eU, χ_e]
  refine vol_fin μ (ρ := ρL D j) (wt := fun a => wt a.1) ?_
    (pc (k1.inter_right ((rad_closed wt).preimage Units.continuous_val)))
    (pc ((hB.image aT_cont).mul hY)) ?_ ?_ (x := fun s => X.mk1 (x' s) (x0 s)) (X.mk_cont xc _)
    (fun s => ?_) (a := (a, 0)) (b := (b, 0)) (fun s M h => ?_) (A := fun t => X.mk1 _ (A0 t))
    (X.mk_cont (aT_cont.comp (by fun_prop)) _) (fun s t => X.emb.injective ?_) (fun t => ?_) hS
    (C := |B'| * Real.exp (2 * c + r)) (k := (Fintype.card ι : ℝ)⁻¹) (by positivity) fun g => ?_
  · exact continuous_rl.comp ((Units.continuous_val.comp X.emb.continuous).matrix_map χ_cont)
  · exact fun u h => by rw [ρL_eq]; exact rad_rl (Rad.map h.2 _)
  · rintro y ⟨_, ⟨t, -, rfl⟩, _, ⟨_, ⟨d, -, rfl⟩, k, hk, rfl⟩, e⟩
    rw [ρL_eq, ← e, ← rl_conjTranspose, ← map_mul]
    simp only [Units.val_mul, Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k.val.map _), P.uni k hk, ad]
    simp only [dU, diagonal_map (map_zero D.χ'), diagonal_conjTranspose, Matrix.one_mul, diagonal_mul_diagonal]
    refine (congrArg (fun f => (rl (Matrix.diagonal f)).IsDiag) (funext fun i => ?_)).mpr
      (isDiag_rl_diagonal fun i => Real.exp (t i) ^ 2 * Complex.normSq (D.χ' (d i).val))
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    push_cast; rw [← Complex.mul_conj]; ring
  · rw [xr]
    refine rad_rl fun i j h => ?_
    rw [transvection, Matrix.add_apply, single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact (hw hab).not_ge h
  · rw [xr, mul_apply, Fintype.sum_prod_type, Finset.sum_eq_add a b hab.ne _ (by simp) (by simp)]
    · simp [rl_apply₂, transvection, lm, hab.ne, hab.ne', h (b, 0) (b, 0) le_rfl, add_comm]
    · intro c _ hc
      simp [rl_apply₂, transvection, hc.1.symm, hc.2.symm]
  · rw [map_mul, X.j_mk, X.j_mk, X.j_mk, ← aT_add]; congr 1; funext i; simp [mn, Finset.sum_add_distrib]; ring
  · rw [ρL_eq, X.j_mk, ad]; exact isDiag_rl_diagonal _
  obtain ⟨γ, hγ, u, hu, t, d, hd, k, hk, ht, hR, e⟩ := h4 g
  have ent : ∀ i j, ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val i j = eA (t j - t i) * u.val i j := fun i j => by
    rw [aT_conj]; simp [mn]
  have ru : Rad wt ((aT (t - mn t))⁻¹ * u * aT (t - mn t)).val := fun i j h => by
    rw [ent, (isUpperUnitriangular_iff_rad hw).1 (h3 u hu) i j h, one_apply]
    split_ifs with o
    · simp [o, e_zero]
    · simp
  have u0 := D.Ld_eq_zero_of_det_eq_one ru.det
  have m1 : |(∑ i, t i) / Fintype.card ι| ≤ r := by
    rw [abs_div, abs_of_pos n0]; exact (div_le_self (abs_nonneg _) n1).trans hR
  have e2 : γ * g = X.mk1 _ (A0 t) * X.mk1 _ u0 * ((X.mk1 _ (A0 t) * X.mk1 _ u0)⁻¹ * (γ * g)) := by group
  refine ⟨γ, hγ, t, X.mk1 _ u0, ?_, _, ⟨aT (mn t), ⟨mn t, fun i _ => abs_le.1 m1, rfl⟩, _,
    ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, ?_⟩, e2, ?_⟩
  · rw [mem_preimage, X.j_mk]
    refine ⟨l1 _ ru.det fun i j => ?_, ru⟩
    rw [ent]
    rcases le_or_gt i j with o | o
    · refine .inr ⟨_, ⟨?_, one_mem _⟩, _, mem_iUnion₂.2 ⟨i, j, u, hu, rfl⟩, rfl⟩
      simpa [eA] using by linarith [ht i j o]
    · rw [h3 u hu i j o.le, one_apply_ne o.ne', mul_zero]; exact .inl rfl
  · have : (aT t : GL ι (R × B)) = aT (t - mn t) * aT (mn t) := by rw [← aT_add, sub_add_cancel]
    rw [map_mul j _ (γ * g), map_inv, map_mul j (X.mk1 _ _), X.j_mk, X.j_mk, e, this]; group
  · rw [ρL_eq, X.j_mk, rl_apply₂, Matrix.map_apply, ent, map_mul, χ_e]
    refine le_trans (Complex.abs_re_le_norm _) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, mul_assoc, ← Real.exp_add]
    refine mul_le_mul ((hB' ⟨u, hu, rfl⟩).trans (le_abs_self B')) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg _)
    have k1 : ∀ i j, t i - t j ≤ t a - t b + 2 * c := fun i j => by linarith [ht a i (ha i), ht j b (hb j)]
    have k2 : ∀ i, |t i| ≤ t a - t b + 2 * c + r := fun i => by
      have p1 := Finset.sum_le_card_nsmul Finset.univ (fun j => t i - t j) _ fun j _ => k1 i j
      have p2 := Finset.sum_le_card_nsmul Finset.univ (fun j => t j - t i) _ fun j _ => k1 j i
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p1 p2
      obtain ⟨q1, q2⟩ := abs_le.1 m1
      rw [le_div_iff₀ n0] at q1
      rw [div_le_iff₀ n0] at q2
      exact abs_le.2 ⟨le_of_mul_le_mul_left (by nlinarith) n0, le_of_mul_le_mul_left (by nlinarith) n0⟩
    have p := Finset.sum_le_card_nsmul Finset.univ (fun i => |t i|) _ fun i _ => k2 i
    rw [Finset.card_univ, nsmul_eq_mul, ← inv_mul_le_iff₀ n0] at p
    linarith
end LocalHarmonicAnalysis.FlathNumberField
end
end
