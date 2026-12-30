import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace SimpleTraceFormula
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem lGrp_GLv : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin n) v) := LocalHarmonicAnalysis.GelfandKazhdan.small_GL
theorem locallyCompactGroup_generalLinear [m : MeasurableSpace (GLv (Fin n) v)] [b : BorelSpace (GLv (Fin n) v)] : LG (GLv (Fin n) v) :=
  { toBorelSpace := b }
theorem gl_borel : @LG (GLv (Fin n) v) _ _ (borel _) := @locallyCompactGroup_generalLinear _ _ _ _ _ (borel _) ⟨rfl⟩
theorem isTwoSidedHaarMeasure_generalLinear [m : MeasurableSpace (GLv (Fin n) v)] [b : BorelSpace (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v))
    [h : μ.IsHaarMeasure] : IsTwoSidedHaarMeasure μ := by
  obtain ⟨rfl⟩ := b
  exact { toIsHaarMeasure := h, toIsMulRightInvariant := SymplecticTransfer.haar_right_GL μ, toIsInvInvariant := SymplecticTransfer.haar_inv_GL μ }
theorem exists_isTwoSidedHaarMeasure_generalLinear [MeasurableSpace (GLv (Fin n) v)] [BorelSpace (GLv (Fin n) v)] :
    ∃ μ : Measure (GLv (Fin n) v), IsTwoSidedHaarMeasure μ := ⟨Measure.haar, isTwoSidedHaarMeasure_generalLinear _⟩
theorem adm_gl {ρ : Rp (GLv (Fin n) v)} (h : ρ.Good) : SymplecticTransfer.Admis ρ.π := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π h.1 h.2
end SimpleTraceFormula
end
end
section
open scoped Topology Classical Pointwise
open MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.Jac SymplecticTransfer
noncomputable section
namespace SimpleTraceFormula.SupercuspidalOrbitalVanishing
theorem ex_mat {K : Type} [Field K] {a : K[X]} (ha : a.Monic) :
    ∃ M : Matrix (Fin a.natDegree) (Fin a.natDegree) K, M.charpoly = a :=
  ⟨_, (charpoly_leftMulMatrix (AdjoinRoot.powerBasis ha.ne_zero)).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic ha)⟩
theorem ex_blk {K : Type} [Field K] {n : ℕ} {P : K[X]} (hP : P.Monic) (hd : P.natDegree = n) (hn : 0 < n)
    (h : ¬ Irreducible P) : ∃ (c : Fin n) (M : Matrix (Fin n) (Fin n) K), (∃ b, c < b) ∧ M.charpoly = P ∧
      ∀ a b, ¬ (a ≤ c ↔ b ≤ c) → M a b = 0 := by
  rw [hP.irreducible_iff_natDegree, not_and] at h
  have := h (by rintro rfl; simp at hd; omega)
  push Not at this
  obtain ⟨a, b, ha, hb, rfl, a0, b0⟩ := this
  rw [ha.natDegree_mul hb] at hd
  subst hd
  obtain ⟨A, hA⟩ := ex_mat ha
  obtain ⟨B, hB⟩ := ex_mat hb
  refine ⟨⟨a.natDegree - 1, by omega⟩, reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B),
    ⟨⟨a.natDegree, by omega⟩, by rw [Fin.lt_def]; simp only; omega⟩,
    by rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂, hA, hB], fun x y e => ?_⟩
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective y
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with x | x <;> rcases y with y | y <;> first | rfl | skip
  all_goals
    refine absurd ?_ e
    have := x.2; have := y.2
    simp [Fin.le_def]; omega
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem mem_levGL_of_mem_centralizer (hn : 0 < n) {g : GLv (Fin n) v} (h : g.val.charpoly.Separable) {wt : Fin n → ℤ} (hg : g ∈ weightLeviGL v wt)
    {t} (ht : t ∈ ElementCentralizer g) : t ∈ weightLeviGL v wt := mem_weightLeviGL.2 fun a b e => by
  have c : Commute (diagonal fun a => (wt a : Fv F v)) g.val := by
    refine Matrix.ext fun a b => ?_
    simp only [diagonal_mul, mul_diagonal]
    by_cases e : wt a = wt b
    · rw [e, mul_comm]
    · simp [mem_weightLeviGL.1 hg a b e]
  have := congrFun (congrFun (Algebra.commute_of_mem_adjoin_singleton_of_commute ((mem_elementCentralizer_iff_adjoin_local hn h t).1 ht) c).eq a) b
  simp only [diagonal_mul, mul_diagonal] at this
  by_contra h0
  rw [mul_comm] at this
  exact e (Int.cast_injective (mul_left_cancel₀ h0 this))
abbrev weightAux (c : Fin n) : Fin n → ℤ := fun a => if a ≤ c then 1 else 0
variable (v) in
def WeightDecreasingMatrices (c : Fin n) : Submodule (Fv F v) (Matrix (Fin n) (Fin n) (Fv F v)) where
  carrier := {X | ∀ a b, weightAux c a ≤ weightAux c b → X a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' h h' a b e := by simp [h a b e, h' a b e]
  smul_mem' _ _ h a b e := by simp [h a b e]
variable {c : Fin n}
theorem mul_eq_zero_of_mem_WN {X Y} (hX : X ∈ WeightDecreasingMatrices v c) (hY : Y ∈ WeightDecreasingMatrices v c) : X * Y = 0 := Matrix.ext fun a b => by
  show ∑ d, X a d * Y d b = 0
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases e : d ≤ c
  · rw [hX a d (by simp only [weightAux, if_pos e]; split_ifs <;> simp), zero_mul]
  · rw [hY d b (by simp only [weightAux, if_neg e]; split_ifs <;> simp), mul_zero]
theorem mem_maximalUnipotentRadical {u : GLv (Fin n) v} : u ∈ MaximalUnipotentRadical v c ↔ u.val - 1 ∈ WeightDecreasingMatrices v c :=
  mem_unipotentRadicalGL.trans (forall₃_congr fun _ _ _ => sub_eq_zero.symm)
theorem mul_comm_of_mem_Nc {u w : GLv (Fin n) v} (hu : u ∈ MaximalUnipotentRadical v c) (hw : w ∈ MaximalUnipotentRadical v c) : u * w = w * u := Units.ext (by
  have a := mul_eq_zero_of_mem_WN (mem_maximalUnipotentRadical.1 hu) (mem_maximalUnipotentRadical.1 hw)
  have b := mul_eq_zero_of_mem_WN (mem_maximalUnipotentRadical.1 hw) (mem_maximalUnipotentRadical.1 hu)
  rw [Units.val_mul, Units.val_mul, ← sub_eq_zero, ← sub_self (0 : Matrix _ _ _)]
  nth_rw 1 [← a, ← b]; noncomm_ring)
def uX (X : WeightDecreasingMatrices v c) : GLv (Fin n) v := ⟨1 + X.1, 1 - X.1,
  by have := mul_eq_zero_of_mem_WN X.2 X.2; noncomm_ring [this], by have := mul_eq_zero_of_mem_WN X.2 X.2; noncomm_ring [this]⟩
theorem uX_mem_Nc (X : WeightDecreasingMatrices v c) : uX X ∈ MaximalUnipotentRadical v c := mem_maximalUnipotentRadical.2 (by simp [uX])
theorem conj_mem_maximalUnipotentRadical {g u : GLv (Fin n) v} (hg : g ∈ weightLeviGL v (weightAux c)) (hu : u ∈ MaximalUnipotentRadical v c) : g⁻¹ * u * g ∈ MaximalUnipotentRadical v c := by
  simpa using par_norm (inv_mem hg.1) hu
def φN {g : GLv (Fin n) v} (hg : g ∈ weightLeviGL v (weightAux c)) : MaximalUnipotentRadical v c →* MaximalUnipotentRadical v c :=
  MonoidHom.mk' (fun u => ⟨g⁻¹ * u.1⁻¹ * g * u.1, mul_mem (conj_mem_maximalUnipotentRadical hg (inv_mem u.2)) u.2⟩) fun u w => Subtype.ext (by
    have := mul_comm_of_mem_Nc (mul_mem (conj_mem_maximalUnipotentRadical hg (inv_mem u.2)) u.2) (conj_mem_maximalUnipotentRadical hg (inv_mem w.2))
    show g⁻¹ * (u.1 * w.1)⁻¹ * g * (u.1 * w.1) = g⁻¹ * u.1⁻¹ * g * u.1 * (g⁻¹ * w.1⁻¹ * g * w.1)
    rw [← mul_assoc _ _ w.1, ← mul_assoc _ _ w.1, this]; group)
theorem φN_bij (hn : 0 < n) {g : GLv (Fin n) v} (h : g.val.charpoly.Separable) (hg : g ∈ weightLeviGL v (weightAux c)) :
    Function.Bijective (φN hg) := by
  have k : ∀ u ∈ MaximalUnipotentRadical v c, u * g = g * u → u = 1 := fun u hu e =>
    rad_opp hu (mem_levGL_of_mem_centralizer hn h hg (Subgroup.mem_centralizer_singleton_iff.2 e)).2
  have m : ∀ X : WeightDecreasingMatrices v c, (g⁻¹).val * X.1 * g.val ∈ WeightDecreasingMatrices v c := fun X => by
    have := mem_maximalUnipotentRadical.1 (conj_mem_maximalUnipotentRadical hg (uX_mem_Nc X))
    rwa [Units.val_mul, Units.val_mul, show (uX X).val = 1 + X.1 from rfl, mul_add, add_mul, mul_one, g.inv_mul,
      add_sub_cancel_left] at this
  refine ⟨(injective_iff_map_eq_one _).2 fun u e => Subtype.ext (k _ u.2 ?_), fun u => ?_⟩
  · have e : g⁻¹ * u.1⁻¹ * g * u.1 = 1 := congrArg Subtype.val e
    calc _ = u.1 * g * (g⁻¹ * u.1⁻¹ * g * u.1) := by rw [e, mul_one]
      _ = _ := by group
  let L : WeightDecreasingMatrices v c →ₗ[Fv F v] WeightDecreasingMatrices v c := LinearMap.id - (LinearMap.mulLeftRight _ ((g⁻¹).val, g.val)).restrict fun X h => m ⟨X, h⟩
  have eL : ∀ X, (L X).1 = X.1 - (g⁻¹).val * X.1 * g.val := fun _ => rfl
  have : Function.Injective L := (injective_iff_map_eq_zero _).2 fun X e => by
    have e := (eL X).symm.trans (congrArg Subtype.val e)
    have e2 : g.val * X.1 = X.1 * g.val := by
      nth_rw 1 [sub_eq_zero.1 e]; rw [← mul_assoc, ← mul_assoc, g.mul_inv, one_mul]
    have := congrArg Units.val (k _ (uX_mem_Nc X) (Units.ext (by simp [uX, mul_add, add_mul, e2])))
    simpa [uX] using this
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective this ⟨_, mem_maximalUnipotentRadical.1 u.2⟩
  refine ⟨⟨_, uX_mem_Nc X⟩, Subtype.ext (Units.ext ?_)⟩
  have e := (eL X).symm.trans (congrArg Subtype.val hX)
  show (g⁻¹).val * (1 - X.1) * g.val * (1 + X.1) = _
  rw [mul_sub, sub_mul, mul_one, g.inv_mul, eq_add_of_sub_eq e.symm, sub_mul, one_mul, mul_add _ 1, mul_eq_zero_of_mem_WN (m X) X.2]
  noncomm_ring
theorem ex_lev (hn : 0 < n) {g : GLv (Fin n) v} (hs : g.val.charpoly.Separable) (he : ¬ Ell g) :
    ∃ (c : Fin n) (γ h : GLv (Fin n) v), (∃ b, c < b) ∧ γ ∈ weightLeviGL v (weightAux c) ∧ γ.val.charpoly.Separable ∧
      h * γ * h⁻¹ = g := by
  obtain ⟨c, M, hcb, hM, hb⟩ := ex_blk g.val.charpoly_monic (by simp) hn he
  have hd : M.det ≠ 0 := by rw [det_eq_sign_charpoly_coeff, hM, ← det_eq_sign_charpoly_coeff]; exact det_ne g
  rw [← unitOfDetNeZero_val_local _ hd] at hM hb
  have sγ : (un M hd).val.charpoly.Separable := by rwa [hM]
  obtain ⟨h, e⟩ := isConj_iff.1 (isConj hn sγ hM.symm)
  exact ⟨c, _, h, hcb, mem_weightLeviGL.2 fun a b e => hb a b fun e' => e (by simp only [weightAux, e']), sγ, e⟩
theorem lev_cpt {C : Set (GLv (Fin n) v)} (hC : IsCompact C) : ∃ L, IsCompact L ∧
    ∀ u ∈ MaximalUnipotentRadical v c, ∀ t ∈ weightLeviGL v (weightAux c), u * t ∈ C → t ∈ L := by
  have c1 := hC.inter_right (isClosed_weightParabolicGL (μ := weightAux c))
  refine ⟨_, cpt_val (c1.image (f := fun x => leviPartMatrix (weightAux c) x.val) (continuous_matrix fun a b => ?_)) ?_,
    fun u hu t ht h => ⟨_, ⟨h, mul_mem (rad_le_par hu) ht.1⟩, ?_⟩⟩
  · simp only [leviPartMatrix, of_apply]; split_ifs
    exacts [Units.continuous_val.matrix_elem a b, continuous_const]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨l, -, e, -⟩ := exists_lev hp.2
    show (leviPartMatrix _ _).det ≠ 0
    rw [← e]; exact det_ne l
  · simp only; rw [leviPartMatrix_mul (rad_le_par hu) ht.1, (rad_iff.1 hu).2, one_mul, leviPartMatrix_of_mem_levi ht]
theorem van (hn : 0 < n) [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
    {f : GLv (Fin n) v → ℂ} (hf : Continuous f) (hc : CuspLoc f) : Van μ f := by
  intro g hs he ν hν
  obtain ⟨c, γ, h, hcb, hγ, sγ, e⟩ := ex_lev hn hs he
  exact orbitalIntegral_centralizer_eq_zero e (isClosed_unipotentRadicalGL _) (fun _ a _ b => mul_comm_of_mem_Nc a b) (elementCentralizer_comm_local hn hs) (fun _ => mem_levGL_of_mem_centralizer hn sγ hγ)
    (fun _ a _ b => par_norm a.1 b) (fun _ => lev_cpt) (φN_bij hn sγ hγ) (fun _ => rfl) hf (hc c hcb) ν
end SimpleTraceFormula.SupercuspidalOrbitalVanishing
end
end
