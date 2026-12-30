import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
def rx {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R] (e : ι ≃ κ) :
    GL ι R →* GL κ R := Units.map (reindexAlgEquiv R R e).toAlgHom.toRingHom.toMonoidHom
theorem rx_val_eq_submatrix {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R] (e : ι ≃ κ)
    (g : GL ι R) : (rx e g).val = g.val.submatrix e.symm e.symm := rfl
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
theorem transfer {R : Type} [CommRing R] (g : GL ι R) (e : Fin (Fintype.card ι) ≃o ι) {k}
    (h : (rx e.toEquiv.symm g * k).val.IsUpperTriangular) : (g * rx e.toEquiv k).val.IsUpperTriangular := by
  have : g * rx e.toEquiv k = rx e.toEquiv (rx e.toEquiv.symm g * k) := by
    rw [map_mul]; congr 1; ext a b; simp [rx_val_eq_submatrix]
  rw [this]
  exact fun a b hab => h (e.symm.strictMono hab)
theorem iwasawa_exists_orthogonal_mul_isUpperTriangular (g : GL ι ℝ) : ∃ k : GL ι ℝ, k.val * k.valᵀ = 1 ∧ (g * k).val.IsUpperTriangular := by
  let e := monoEquivOfFin ι rfl
  set g' := rx e.toEquiv.symm g
  have hG : ((g'⁻¹).valᵀ * (g'⁻¹).val).PosDef := by
    have := PosDef.conjTranspose_mul_self (g'⁻¹).val (mulVec_injective_of_isUnit (g'⁻¹).isUnit)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨A, hA, h⟩ := exists_upperTriangular_cholesky_of_posDef hG
  have hd : A.det ≠ 0 := fun h0 => by
    have := congrArg det h
    rw [det_mul, h0] at this; simp at this
  refine ⟨rx e.toEquiv (g'⁻¹ * GeneralLinearGroup.mkOfDetNeZero A hd), ?_, transfer g e ?_⟩
  · have : ((g'⁻¹).val * A) * ((g'⁻¹).val * A)ᵀ = 1 :=
      mul_eq_one_comm.1 (by rw [← h, transpose_mul]; simp only [Matrix.mul_assoc])
    rw [rx_val_eq_submatrix, transpose_submatrix, submatrix_mul_equiv]
    exact (congrArg (fun M => submatrix M _ _) this).trans (submatrix_one_equiv _)
  · rw [mul_inv_cancel_left]; exact fun a b h => hA a b h
theorem exists_integral_mul_isUpperTriangular {v : Pl F} (g : GL ι (Fv F v)) : ∃ k ∈ IntegralGLSubgroup v ι, (g * k).val.IsUpperTriangular := by
  let e := monoEquivOfFin ι rfl
  obtain ⟨u, μ, k, hk, hu, h⟩ := iwasawa_GL (rx e.toEquiv.symm g)
  refine ⟨rx e.toEquiv k⁻¹, ?_, transfer g e ?_⟩
  · obtain ⟨a, b⟩ := mem_integralGLSubgroup.1 hk
    exact mem_integralGLSubgroup.2 ⟨fun i j => b _ _, fun i j => a _ _⟩
  · rw [h, mul_inv_cancel_right]
    exact BlockTriangular.mul (fun a b (h : b < a) => (hu a b h.le).trans (one_apply_ne h.ne'))
      (blockTriangular_diagonal _)
variable (F S0 ι) in
def AdelicMaximalCompact₃ : Subgroup (GL ι (AA F S0)) where
  carrier := {k | (∀ w, k.val.map (evW w) * (k.val.map (evW w))ᵀ = 1) ∧
    ∀ v, GeneralLinearGroup.map (evA v) k ∈ IntegralGLSubgroup v ι}
  one_mem' := ⟨fun w => by simp, fun v => by rw [map_one]; exact one_mem _⟩
  mul_mem' := fun {a b} ha hb => ⟨fun w => by
    rw [Units.val_mul, Matrix.map_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (b.val.map _), hb.1, Matrix.one_mul,
      ha.1], fun v => by rw [map_mul]; exact mul_mem (ha.2 v) (hb.2 v)⟩
  inv_mem' := fun {a} ha => ⟨fun w => by
    have e : (a⁻¹).val.map (evW w) * a.val.map (evW w) = 1 := by rw [← Matrix.map_mul, Units.inv_mul]; simp
    rw [left_inv_eq_right_inv e (ha.1 w), transpose_transpose]
    exact mul_eq_one_comm.1 (ha.1 w), fun v => by rw [map_inv]; exact inv_mem (ha.2 v)⟩
theorem entry_mem_box_of_mem_KK {k} (hk : k ∈ AdelicMaximalCompact₃ F S0 ι) (a c) : k.val a c ∈ box 1 := by
  refine ⟨fun w => ?_, fun v => (mem_integralGLSubgroup.1 (hk.2 v)).1 a c⟩
  have := congrFun (congrFun (hk.1 w) a) a
  rw [mul_apply, one_apply_eq] at this
  rw [← sq_le_one_iff_abs_le_one, ← this, sq]
  exact Finset.single_le_sum (f := fun j => (k.val.map (evW w)) a j * (k.val.map (evW w))ᵀ j a)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ c)
theorem isCompact_adelicMaximalCompact₃ : IsCompact (AdelicMaximalCompact₃ F S0 ι : Set (GL ι (AA F S0))) := by
  refine (gl_closedEmb.isCompact_preimage ((ent_cpt (box_cpt 1)).prod (ent_cpt (box_cpt 1)))).of_isClosed_subset ?_
    fun k hk => ⟨entry_mem_box_of_mem_KK hk, entry_mem_box_of_mem_KK (inv_mem hk)⟩
  refine IsClosed.inter (s₁ := {k : GL ι (AA F S0) | ∀ w, k.val.map (evW w) * (k.val.map (evW w))ᵀ = 1}) ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    exact (Units.continuous_val.matrix_map (continuous_evW w)).matrix_mul
      (Units.continuous_val.matrix_map (continuous_evW w)).matrix_transpose
  · show IsClosed {k : GL ι (AA F S0) | ∀ v, GeneralLinearGroup.map (evA v) k ∈ IntegralGLSubgroup v ι}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => integralGLSubgroup_compact.isClosed.preimage (glMap_cont (continuous_evA v))
theorem exists_mat (x : InfinitePlace F → Matrix ι ι ℝ) (y : (v : Pl F) → Matrix ι ι (Fv F v)) (h : ∀ v, IsIntegralMatrix₃ v (y v)) :
    ∃ M : Matrix ι ι (AA F S0), (∀ w, M.map (evW w) = x w) ∧ ∀ v, M.map (evA v) = y v :=
  ⟨fun a b => ((fun w => x w a b, fun v => y v.1 a b), Af.mk' (fun v => y v.1 a b) (.of_forall fun v => h v.1 a b)),
    fun _ => rfl, place_induction (S0 := S0) (fun v => Matrix.ext fun _ _ => evA_of_mem_finset v _) fun v => Matrix.ext fun _ _ => evA_eq_evf v _⟩
theorem mat_ext {M N : Matrix ι ι (AA F S0)} (h1 : ∀ w, M.map (evW w) = N.map (evW w))
    (h2 : ∀ v, M.map (evA v) = N.map (evA v)) : M = N :=
  Matrix.ext fun a b => AA_ext_evW_evA (fun w => congrFun (congrFun (h1 w) a) b) fun v => congrFun (congrFun (h2 v) a) b
theorem exists_adelic_iwasawa_decomposition (g : GL ι (AA F S0)) : ∃ b, ∃ k ∈ AdelicMaximalCompact₃ F S0 ι, b.val.IsUpperTriangular ∧ g = b * k := by
  choose x x1 x2 using fun w => iwasawa_exists_orthogonal_mul_isUpperTriangular (GeneralLinearGroup.map (evW w) g)
  choose y y1 y2 using fun v => exists_integral_mul_isUpperTriangular (GeneralLinearGroup.map (evA v) g)
  obtain ⟨M, m1, m2⟩ := exists_mat (S0 := S0) (fun w => (x w).val) (fun v => (y v).val) fun v => (mem_integralGLSubgroup.1 (y1 v)).1
  obtain ⟨N, n1, n2⟩ := exists_mat (S0 := S0) (fun w => ((x w)⁻¹).val) (fun v => ((y v)⁻¹).val)
    fun v => (mem_integralGLSubgroup.1 (y1 v)).2
  have e : M * N = 1 := mat_ext (fun w => by rw [Matrix.map_mul, m1, n1]; simp) fun v => by
    rw [Matrix.map_mul, m2, n2]; simp
  let k : GL ι (AA F S0) := ⟨M, N, e, mul_eq_one_comm.1 e⟩
  have hk : k ∈ AdelicMaximalCompact₃ F S0 ι := ⟨fun w => by rw [m1]; exact x1 w, fun v => by
    rw [show GeneralLinearGroup.map (evA v) k = y v from Units.ext (m2 v)]; exact y1 v⟩
  refine ⟨g * k, k⁻¹, inv_mem hk, fun a b h => AA_ext_evW_evA (fun w => ?_) fun v => ?_, by simp⟩
  · have := x2 w h
    rw [Units.val_mul, ← m1] at this
    rw [map_zero, ← this, ← Matrix.map_apply (f := evW w), Units.val_mul, Matrix.map_mul]; rfl
  · have := y2 v h
    rw [Units.val_mul, ← m2] at this
    rw [map_zero, ← this, ← Matrix.map_apply (f := evA v), Units.val_mul, Matrix.map_mul]; rfl
end LocalHarmonicAnalysis.Red
end
end
section
open NumberField IsDedekindDomain Matrix Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Red
open SymplecticTransfer AdelicSymplecticBasics
section
variable {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι]
def dU (t : ι → Aˣ) : GL ι A :=
  ⟨diagonal fun i => (t i).val, diagonal fun i => ((t i)⁻¹).val, by simp, by simp⟩
theorem dU_map_mul (s t : ι → Aˣ) : dU (s * t) = dU s * dU t := Units.ext (by simp [dU])
theorem continuous_dU [TopologicalSpace A] [IsTopologicalRing A] : Continuous (dU : (ι → Aˣ) → GL ι A) :=
  Units.continuous_iff.2 ⟨(continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal,
    (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i)).matrix_diagonal⟩
theorem dU_conj_apply (t : ι → Aˣ) (u : GL ι A) (a b) :
    ((dU t)⁻¹ * u * dU t).val a b = ((t a)⁻¹).val * u.val a b * (t b).val := by
  show ((diagonal fun i => ((t i)⁻¹).val) * u.val * diagonal fun i => (t i).val) a b = _
  rw [mul_diagonal, diagonal_mul]
def IsUpperUnitriangularGL [LinearOrder ι] (u : GL ι A) : Prop := ∀ i j, j ≤ i → u.val i j = (1 : Matrix ι ι A) i j
theorem isUpperUnitriangular_iff_rad [LinearOrder ι] {wt : ι → ℤ} (hw : StrictAnti wt) {u : GL ι A} : IsUpperUnitriangularGL u ↔ Rad wt u.val :=
  ⟨fun h a b hab => h a b (hw.le_iff_ge.1 hab), fun h a b hab => h a b (hw.le_iff_ge.2 hab)⟩
theorem IsUpperUnitriangularGL.det [LinearOrder ι] {u : GL ι A} (h : IsUpperUnitriangularGL u) : u.val.det = 1 := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact ((isUpperUnitriangular_iff_rad hw).1 h).det
theorem IsUpperUnitriangularGL.map [LinearOrder ι] {B : Type} [CommRing B] {u : GL ι A} (h : IsUpperUnitriangularGL u) (f : A →+* B) :
    IsUpperUnitriangularGL (GeneralLinearGroup.map f u) := by
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  exact (isUpperUnitriangular_iff_rad hw).2 (((isUpperUnitriangular_iff_rad hw).1 h).map f)
theorem cpt_units [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {C : Set A} (hC : IsCompact C) :
    IsCompact {c : Aˣ | c.val ∈ C ∧ (c⁻¹).val ∈ C} :=
  (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
    Units.isClosedEmbedding_embedProduct).isCompact_preimage (hC.prod hC)
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
open WhittakerFunctionals
def eU (τ : ℝ) : (AA F S0)ˣ := ⟨eA' τ, eA' (-τ), by rw [mul_comm, e_neg], e_neg τ⟩
def aT (t : ι → ℝ) : GL ι (AA F S0) := dU fun i => eU (t i)
theorem aT_add (s t : ι → ℝ) : (aT (s + t) : GL ι (AA F S0)) = aT s * aT t := by
  rw [aT, aT, aT, ← dU_map_mul]; congr 1; funext i; exact Units.ext (e_add _ _)
theorem e_cont : Continuous (eA' : ℝ → AA F S0) := by unfold eA'; fun_prop
theorem aT_cont : Continuous (aT : (ι → ℝ) → GL ι (AA F S0)) :=
  continuous_dU.comp (continuous_pi fun i => Units.continuous_iff.2
    ⟨e_cont.comp (continuous_apply i), e_cont.comp (continuous_apply i).neg⟩)
theorem uni_red : ∃ ω : Set (GL ι (AA F S0)), IsCompact ω ∧ (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ u : GL ι (AA F S0), IsUpperUnitriangularGL u →
    ∃ γ : GL ι F, GeneralLinearGroup.map (toA F S0) γ * u ∈ ω := by
  obtain ⟨C, c1, c0, c2, c3⟩ := cocompact_A (F := F) (S0 := S0)
  obtain ⟨K, k1, l1⟩ := cpt_GL (ι := ι) c1
  obtain ⟨wt, hw⟩ := exists_strictAnti ι
  refine ⟨_, k1.inter_right ((rad_closed wt).preimage Units.continuous_val), fun u hu => (isUpperUnitriangular_iff_rad hw).2 hu.2,
    fun u hu => ?_⟩
  have rg := (isUpperUnitriangular_iff_rad hw).1 hu
  obtain ⟨γ, h1, h2⟩ := rad_reduce (toA F S0) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  have r2 := (h1.map (toA F S0)).mul rg
  refine ⟨GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero), l1 _ r2.det fun a b => ?_, r2⟩
  show (γ.map (toA F S0) * u.val) a b ∈ C
  by_cases h : wt b < wt a
  · refine h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))
    exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · rw [r2 a b (not_lt.1 h), one_apply]; split_ifs <;> assumption
theorem siegel : ∃ (ω : Set (GL ι (AA F S0))) (D : Set (ι → (AA F S0)ˣ)) (c : ℝ), IsCompact ω ∧ IsCompact D ∧
    (∀ u ∈ ω, IsUpperUnitriangularGL u) ∧ ∀ g : GL ι (AA F S0), ∃ γ : GL ι F, ∃ u ∈ ω, ∃ t, ∃ d ∈ D, ∃ k ∈ AdelicMaximalCompact₃ F S0 ι,
      (∀ i j, i ⋖ j → -c ≤ t i - t j) ∧ GeneralLinearGroup.map (toA F S0) γ * g = u * aT t * (dU d * k) := by
  obtain ⟨c, hc⟩ := red lg minkowskiRankTwo_toA (AdelicMaximalCompact₃ F S0 ι) (box_cpt 1) (fun k => entry_mem_box_of_mem_KK) exists_adelic_iwasawa_decomposition
  obtain ⟨C, hC, h⟩ := idele (F := F) (S0 := S0)
  obtain ⟨B, hB⟩ := lg.2.2 C hC
  obtain ⟨ω, w1, w2, w3⟩ := uni_red (F := F) (S0 := S0) (ι := ι)
  have d0 := dpos (F := F)
  refine ⟨ω, _, (c + 2 * B) / Fintype.card (InfinitePlace F), w1, isCompact_univ_pi fun _ => cpt_units hC, w2, fun g => ?_⟩
  obtain ⟨γ, b, k, hk, hb, e, hl⟩ := hc g
  choose q τ d q0 d1 d2 e1 using fun i => h (up_unit hb i).unit
  simp only [IsUnit.unit_spec] at e1
  let Q : GL ι F := dU fun i => Units.mk0 (q i) (q0 i)
  let u := (GeneralLinearGroup.map (toA F S0) Q)⁻¹ * b * (aT τ * dU d)⁻¹
  have hu : IsUpperUnitriangularGL u := fun i j hij => by
    have : u.val i j = toA F S0 (q i)⁻¹ * b.val i j * (((d j)⁻¹).val * eA' (-τ j)) := by
      simp only [u, _root_.mul_inv_rev, ← map_inv]
      show (((Matrix.diagonal fun i => (q i)⁻¹).map (toA F S0)) * b.val * ((Matrix.diagonal fun i => ((d i)⁻¹).val) *
        Matrix.diagonal fun i => (eA' (-τ i) : AA F S0))) i j = _
      rw [diagonal_map (map_zero _), diagonal_mul_diagonal, mul_diagonal, diagonal_mul]
    rw [this]
    rcases hij.eq_or_lt with rfl | h
    · have h2 : toA F S0 (q j)⁻¹ * toA F S0 (q j) = 1 := by rw [← map_mul, inv_mul_cancel₀ (q0 j), map_one]
      rw [e1, one_apply_eq]
      linear_combination (eA' (τ j) * (d j).val * ((d j)⁻¹).val * eA' (-τ j)) * h2 +
        (eA' (τ j) * eA' (-τ j)) * (d j).inv_mul + e_neg (F := F) (S0 := S0) (τ j)
    · rw [hb h, one_apply_ne h.ne']; simp
  obtain ⟨γ', h'⟩ := w3 u hu
  refine ⟨γ' * Q⁻¹ * γ, _, h', τ, d, fun i _ => ⟨d1 i, d2 i⟩, k, hk, fun i j hij => ?_, ?_⟩
  · have k : ∀ i, LA (b.val i i) = Fintype.card (InfinitePlace F) * τ i + LA (d i).val := fun i => by
      have uq : IsUnit (toA F S0 (q i)) := (IsUnit.mk0 _ (q0 i)).map _
      rw [e1, lg.1 _ _ (uq.mul (e_unit _)) (d i).isUnit, lg.1 _ _ uq (e_unit _), lg.2.1 _ (q0 i), LA_eA_eq_card_mul, zero_add]
    have a := hl i j hij
    have a1 := hB _ (d1 i) (d i).isUnit
    have a2 := hB _ (d2 j) ((d j)⁻¹).isUnit
    rw [logModule_inv] at a2
    rw [k, k] at a
    rw [← neg_div, div_le_iff₀ d0]
    linarith
  · rw [map_mul, map_mul, mul_assoc, e, map_inv]
    simp only [u]; group
def toG : GL ι (AA F S0) →* AdelicGL F S0 ι :=
  (GeneralLinearGroup.map (RingHom.fst _ _)).prod (GeneralLinearGroup.map (RingHom.snd _ _))
theorem continuous_toG₂ : Continuous (toG : GL ι (AA F S0) → _) :=
  (glMap_cont continuous_fst).prodMk (glMap_cont continuous_snd)
theorem toG_surjective₂ (g : AdelicGL F S0 ι) : ∃ g', toG g' = g := by
  have k : ∀ (a a' : Matrix ι ι (RR F S0)) (b b' : Matrix ι ι (Af F S0)), a * a' = 1 → b * b' = 1 →
      (of fun i j => ((a i j, b i j) : AA F S0)) * (of fun i j => ((a' i j, b' i j) : AA F S0)) = 1 := by
    intro a a' b b' h1 h2
    ext1 i j
    refine Prod.ext ?_ ?_
    · rw [mul_apply, Prod.fst_sum]
      refine (congrFun (congrFun h1 i) j).trans ?_
      by_cases e : i = j <;> simp [one_apply, e]
    · rw [mul_apply, Prod.snd_sum]
      refine (congrFun (congrFun h2 i) j).trans ?_
      by_cases e : i = j <;> simp [one_apply, e]
  exact ⟨⟨_, _, k _ _ _ _ g.1.mul_inv g.2.mul_inv, k _ _ _ _ g.1.inv_mul g.2.inv_mul⟩, rfl⟩
theorem toG_map_eq_ratGL (γ : GL ι F) : toG (GeneralLinearGroup.map (toA F S0) γ) = rationalToAdelicGL₃ γ := rfl
theorem isArchimedeanDiagonal_toG_aT (t : ι → ℝ) : IsArchimedeanDiagonal t (toG (aT t) : AdelicGL F S0 ι) :=
  ⟨Units.ext ((diagonal_map (map_zero (RingHom.snd (RR F S0) (Af F S0)))).trans diagonal_one),
    diagonal_map (map_zero (RingHom.fst (RR F S0) (Af F S0)))⟩
theorem abDet_toG (g : GL ι (AA F S0)) : abDet (toG g) = Real.exp (LA g.val.det) := by
  rw [LA, Real.exp_log (ab_pos (gl_det_isUnit g))]
  exact congrArg₂ (fun a b => semilocalAbs F S0 a * finiteAdelicAbs F S0 b) (RingHom.map_det (RingHom.fst (RR F S0) (Af F S0)) g.val).symm
    (RingHom.map_det (RingHom.snd (RR F S0) (Af F S0)) g.val).symm
theorem e2Siegel (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) : E2Siegel F S0 := by
  intro ι _ _ _
  obtain ⟨ω, D, c, h1, h2, h3, h4⟩ := siegel (F := F) (S0 := S0) (ι := ι)
  refine ⟨_, _, c, h1.image continuous_toG₂, ((h2.image continuous_dU).mul isCompact_adelicMaximalCompact₃).image continuous_toG₂, ?_, fun g => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ i j h
    exact ⟨(h3 u hu).map _ i j h, (h3 u hu).map _ i j h⟩
  · obtain ⟨g, rfl⟩ := toG_surjective₂ g
    obtain ⟨γ, u, hu, t, d, hd, k, hk, h, e⟩ := h4 g
    exact ⟨γ, _, ⟨u, hu, rfl⟩, t, _, _, ⟨_, ⟨_, ⟨d, hd, rfl⟩, k, hk, rfl⟩, rfl⟩, isArchimedeanDiagonal_toG_aT t, h, by
      rw [← toG_map_eq_ratGL, ← map_mul, e, map_mul, map_mul]⟩
end LocalHarmonicAnalysis.Red
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
structure IsNondegenerateAdeleCharacter₂ (χ : AddChar (AA F S0) ℂ) : Prop where
  cont : Continuous χ
  nrm : ∀ x, ‖χ x‖ = 1
  rat : ∀ q, χ (toA F S0 q) = 1
  nd : ∀ x, (∀ y, χ (y * x) = 1) → x = 0
variable {χ : AddChar (AA F S0) ℂ}
theorem IsNondegenerateAdeleCharacter₂.ne (h : IsNondegenerateAdeleCharacter₂ χ) (x) : χ x ≠ 0 := fun e => by simpa [e] using h.nrm x
theorem IsNondegenerateAdeleCharacter₂.neg (h : IsNondegenerateAdeleCharacter₂ χ) (x) : χ (-x) = conj (χ x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (h.nrm x)]
theorem IsNondegenerateAdeleCharacter₂.inv (h : IsNondegenerateAdeleCharacter₂ χ) : IsNondegenerateAdeleCharacter₂ χ⁻¹ :=
  ⟨h.cont.comp continuous_neg, fun x => h.nrm _, fun q => by rw [AddChar.inv_apply, ← map_neg, h.rat],
    fun x e => h.nd x fun y => by simpa using e (-y)⟩
theorem IsNondegenerateAdeleCharacter₂.perp (h : IsNondegenerateAdeleCharacter₂ χ) {x : AA F S0} (hx : ∀ q, χ (toA F S0 q * x) = 1) : ∃ q, x = toA F S0 q := by
  obtain ⟨C, c1, -, -, c3⟩ := cocompact_A (F := F) (S0 := S0)
  let P : Set (AA F S0) := {x | ∀ q, χ (toA F S0 q * x) = 1}
  have Pc : IsClosed P := by
    simp only [P, Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_eq (h.cont.comp (continuous_const_mul _)) continuous_const
  have U : ∀ᶠ x in 𝓝 (0 : AA F S0), ∀ y ∈ C, ‖χ (y * x) - 1‖ < 1 :=
    c1.eventually_forall_of_forall_eventually fun y _ =>
      (show Continuous fun p : AA F S0 × AA F S0 => ‖χ (p.2 * p.1) - 1‖ from
        ((h.cont.comp (continuous_snd.mul continuous_fst)).sub continuous_const).norm).continuousAt.eventually_lt
        continuousAt_const (by simp)
  have iso : ∀ᶠ x in 𝓝 (0 : AA F S0), x ∈ P → x = 0 := U.mono fun x hx hP => h.nd x fun y =>
    no_small (h.nrm _) fun k => by
      obtain ⟨q, hq⟩ := c3 (k • y)
      have := hx _ hq
      rwa [add_mul, AddChar.map_add_eq_mul, hP q, mul_one, smul_mul_assoc, AddChar.map_nsmul_eq_pow] at this
  have sub : ∀ x ∈ P, ∀ y ∈ P, x - y ∈ P := fun x a y b q => by
    rw [mul_sub, AddChar.map_sub_eq_div, a q, b q, div_one]
  obtain ⟨t, t1, t2⟩ := (c1.inter_right Pc).elim_nhds_subcover (fun x => {y | y - x ∈ P → y - x = 0}) fun x _ =>
    ((continuous_sub_right x).tendsto' x 0 (sub_self x)).eventually iso
  have fin : (C ∩ P).Finite := t.finite_toSet.subset fun y hy => by
    obtain ⟨z, a, b⟩ := Set.mem_iUnion₂.1 (t2 hy)
    rwa [sub_eq_zero.1 (b (sub _ hy.2 _ (t1 z a).2))]
  choose r hr using c3
  have := fin.to_subtype
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun a : F =>
    (⟨toA F S0 a * x + toA F S0 (r (toA F S0 a * x)), hr _, fun q => by
      rw [mul_add, AddChar.map_add_eq_mul, ← mul_assoc, ← map_mul (toA F S0), ← map_mul (toA F S0), hx, h.rat, one_mul]⟩ : ↥(C ∩ P))
  have e' := congrArg Subtype.val e
  refine ⟨(a - b)⁻¹ * (r (toA F S0 b * x) - r (toA F S0 a * x)), ?_⟩
  have : toA F S0 (a - b)⁻¹ * toA F S0 (a - b) = 1 := by rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.2 hab), map_one]
  rw [map_sub] at this
  simp only at e'
  rw [map_mul, map_sub]
  linear_combination toA F S0 (a - b)⁻¹ * e' - x * this
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def ch (χ : AddChar (AA F S0) ℂ) (ξ : κ → F) (x : κ → AA F S0) : ℂ := χ (∑ i, toA F S0 (ξ i) * x i)
theorem ch_add_right (ξ : κ → F) (x y) : ch χ ξ (x + y) = ch χ ξ x * ch χ ξ y := by
  simp only [ch, Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem ch_add_left (ξ η : κ → F) (x) : ch χ (ξ + η) x = ch χ ξ x * ch χ η x := by
  simp only [ch, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
theorem ch_zero_left (x : κ → AA F S0) : ch χ 0 x = 1 := by simp [ch]
theorem IsNondegenerateAdeleCharacter₂.ch_neg_eq_conj (h : IsNondegenerateAdeleCharacter₂ χ) (ξ : κ → F) (x) : ch χ (-ξ) x = conj (ch χ ξ x) := by
  simp only [ch, ← h.neg, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
theorem IsNondegenerateAdeleCharacter₂.ch_toA_eq_one (h : IsNondegenerateAdeleCharacter₂ χ) (ξ q : κ → F) : ch χ ξ (fun i => toA F S0 (q i)) = 1 := by
  simp only [ch, ← map_mul, ← map_sum, h.rat]
theorem IsNondegenerateAdeleCharacter₂.continuous_ch₄ (h : IsNondegenerateAdeleCharacter₂ χ) (ξ : κ → F) : Continuous (ch χ ξ) := h.cont.comp (by fun_prop)
theorem IsNondegenerateAdeleCharacter₂.norm_ch₂ (h : IsNondegenerateAdeleCharacter₂ χ) (ξ : κ → F) (x) : ‖ch χ ξ x‖ = 1 := h.nrm _
theorem IsNondegenerateAdeleCharacter₂.exists_ch_ne_one (h : IsNondegenerateAdeleCharacter₂ χ) {ξ : κ → F} (h0 : ξ ≠ 0) : ∃ x, ch χ ξ x ≠ 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  by_contra! e
  have := h.nd (toA F S0 (ξ i)) fun y => by
    have := e (Pi.single i y)
    rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      mul_comm] at this
  exact hi ((map_eq_zero_iff _ (fun a b e => toSemilocalRing_injective (congrArg Prod.fst e))).1 this)
set_option maxHeartbeats 800000 in
theorem IsNondegenerateAdeleCharacter₂.complete (h : IsNondegenerateAdeleCharacter₂ χ) {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {p : X → κ → AA F S0} (hp : ∀ g : (κ → AA F S0) → ℂ, Continuous g → AEStronglyMeasurable (fun u => g (p u)) μ)
    {f : (κ → AA F S0) → ℂ} (fc : Continuous f) (fp : ∀ (q : κ → F) x, f ((fun i => toA F S0 (q i)) + x) = f x)
    (h0 : ∀ ξ, ∫ u, f (p u) * ch χ ξ (p u) ∂μ = 0) : ∫ u, f (p u) * conj (f (p u)) ∂μ = 0 := by
  let L : AddSubgroup (κ → AA F S0) :=
    { carrier := {x | ∀ ξ, ch χ ξ x = 1}
      zero_mem' := fun ξ => by simp [ch]
      add_mem' := fun a b ξ => by rw [ch_add_right, a ξ, b ξ, one_mul]
      neg_mem' := fun {x} a ξ => by simpa [ch] using a (-ξ) }
  have Lr : ∀ x ∈ L, ∃ q : κ → F, x = fun i => toA F S0 (q i) := fun x hx => by
    choose q hq using fun i => h.perp (x := x i) fun a => by
      have := hx (Pi.single i a)
      rwa [ch, Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same] at this
    exact ⟨q, funext hq⟩
  have : IsClosed (L : Set (κ → AA F S0)) := by
    show IsClosed {x | ∀ ξ, ch χ ξ x = 1}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ξ => isClosed_eq (h.continuous_ch₄ ξ) continuous_const
  let Q := (κ → AA F S0) ⧸ L
  have : CompactSpace Q := by
    obtain ⟨C, c1, -, -, c3⟩ := cocompact_A (F := F) (S0 := S0)
    choose r hr using c3
    refine ⟨((isCompact_univ_pi fun _ : κ => c1).image QuotientAddGroup.continuous_mk).of_isClosed_subset
      isClosed_univ fun y _ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨x + fun i => toA F S0 (r (x i)), fun i _ => hr _, QuotientAddGroup.mk_add_of_mem _ fun ξ => h.ch_toA_eq_one _ _⟩
  have lift : ∀ g : (κ → AA F S0) → ℂ, Continuous g → (∀ (q : κ → F) x, g ((fun i => toA F S0 (q i)) + x) = g x) →
      ∃ G : C(Q, ℂ), ∀ x, G (QuotientAddGroup.mk x) = g x := fun g gc gp =>
    ⟨⟨Quotient.lift g fun a b e => by
      obtain ⟨q, hq⟩ := Lr _ (QuotientAddGroup.leftRel_apply.1 e)
      rw [← gp q a, ← hq]; congr 1; abel, gc.quotient_lift _⟩, fun _ => rfl⟩
  choose e he using fun ξ : κ → F => lift (ch χ ξ) (h.continuous_ch₄ ξ) fun q x => by rw [ch_add_right, h.ch_toA_eq_one, one_mul]
  obtain ⟨G, hG⟩ := lift f fc fp
  have ext : ∀ a b : C(Q, ℂ), (∀ x, a (QuotientAddGroup.mk x) = b (QuotientAddGroup.mk x)) → a = b := fun a b k =>
    ContinuousMap.ext fun y => by obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y; exact k x
  have em : ∀ a b, e a * e b = e (a + b) := fun a b => ext _ _ fun x => by simp [he, ch_add_left]
  have es : ∀ a, star (e a) = e (-a) := fun a => ext _ _ fun x => by simp [he, h.ch_neg_eq_conj]
  let A : StarSubalgebra ℂ C(Q, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range e)
      star_mem' := by
        show Algebra.adjoin ℂ (Set.range e) ≤ star (Algebra.adjoin ℂ (Set.range e))
        refine Algebra.adjoin_le ?_
        rintro - ⟨a, rfl⟩
        exact Algebra.subset_adjoin ⟨-a, (es a).symm⟩ }
  have sp : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range e) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, ext _ _ fun x => by simp [he, ch_zero_left]⟩ ?_ hx
    rintro - - - - ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (em a b).symm⟩
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y hxy => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    by_contra! k
    refine hxy (QuotientAddGroup.eq.2 fun ξ => ?_)
    have := k _ ⟨e ξ, Algebra.subset_adjoin ⟨ξ, rfl⟩, rfl⟩
    simp only [he] at this
    have h2 := ch_add_right (χ := χ) ξ x (-x + y)
    rw [add_neg_cancel_left, ← this] at h2
    exact (mul_left_cancel₀ (h.ne _) (h2.symm.trans (mul_one _).symm))
  have ig : ∀ a : C(Q, ℂ), Integrable (fun u => a (QuotientAddGroup.mk (p u))) μ := fun a =>
    Integrable.of_bound (hp _ (a.continuous.comp QuotientAddGroup.continuous_mk)) ‖a‖
      (.of_forall fun _ => a.norm_coe_le_norm _)
  let T : C(Q, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun a => ∫ u, (G * a) (QuotientAddGroup.mk (p u)) ∂μ
      map_add' := fun a b => by rw [← integral_add (ig _) (ig _)]; simp [mul_add]
      map_smul' := fun c a => by
        rw [mul_smul_comm, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; rfl }
  have Tc : Continuous T := (T.mkContinuous (‖G‖ * μ.real Set.univ) fun a =>
    (norm_integral_le_of_norm_le_const (.of_forall fun u => ((G * a).norm_coe_le_norm _).trans
      (norm_mul_le _ _))).trans_eq (by ring)).continuous
  have z : ∀ a ∈ closure (A : Set C(Q, ℂ)), T a = 0 := fun a ha =>
    closure_minimal (t := {a | T a = 0}) (fun a ha => by
      have : a ∈ Submodule.span ℂ (Set.range e) := sp ▸ ha
      exact Submodule.span_le (p := LinearMap.ker T) |>.2 (by
        rintro - ⟨ξ, rfl⟩; simpa [T, hG, he] using h0 ξ) this) (isClosed_eq Tc continuous_const) ha
  simpa [T, hG] using z (star G) (show star G ∈ A.topologicalClosure by rw [top]; trivial)
theorem bessel {X ι : Type} [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] {e : ι → X → ℂ}
    (he : ∀ i, MemLp (e i) 2 μ) (ho : ∀ i j, ∫ x, conj (e i x) * e j x ∂μ = if i = j then 1 else 0) {f : X → ℂ}
    (hf : MemLp f 2 μ) (s : Finset ι) : ∑ i ∈ s, ‖∫ x, conj (e i x) * f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have k : ∀ {a b : X → ℂ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      inner ℂ (ha.toLp a) (hb.toLp b) = ∫ x, conj (a x) * b x ∂μ := fun ha hb => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have o : Orthonormal ℂ fun i => (he i).toLp (e i) := orthonormal_iff_ite.2 fun i j => by rw [k, ho]
  have := o.sum_inner_products_le (hf.toLp f) (s := s)
  simp only [k] at this
  refine this.trans_eq ?_
  have h2 := k hf hf
  rw [inner_self_eq_norm_sq_to_K] at h2
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.conj_mul'] at h2
  push_cast
  exact h2
theorem ps0 (ψ : GlobalAddCharacter F S0) : IsNondegenerateAdeleCharacter₂ (x1psi0 ψ) := by
  classical
  obtain ⟨-, a, b, c⟩ := isPsi_standard_character ψ
  refine ⟨a, b, c, fun x hx => Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_)) (finiteAdelesAway_ext fun v => ?_)⟩
  · by_contra h
    have := hx ((Pi.single w (2 * ψ.α w * x.1.1 w)⁻¹, 0), 0)
    change ψ.rr _ * ψ.af _ = 1 at this
    rw [Prod.snd_mul, zero_mul, GlobalAddCharacter.finiteAdelicChar_zero, mul_one, GlobalAddCharacter.rr, Finset.prod_eq_single w (fun w' _ h => by
      simp [Pi.single_eq_of_ne h]) (by simp)] at this
    have e : ψ.α w * ((2 * ψ.α w * x.1.1 w)⁻¹ * x.1.1 w) = 2⁻¹ := by
      have := ψ.neR w
      have : x.1.1 w ≠ 0 := h
      field_simp
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, zero_mul, Pi.single_eq_same, GlobalAddCharacter.re, e, Pi.zero_apply,
      AddChar.map_zero_eq_one, Circle.coe_one, Finset.prod_const_one, mul_one] at this
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((2⁻¹ : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I] at this
    norm_num at this
  · by_contra h
    refine ψ.neS v (AddChar.ext _ _ fun y => Circle.ext ?_)
    have := hx ((0, Pi.single v (y * (x.1.2 v)⁻¹)), 0)
    change ψ.rr _ * ψ.af _ = 1 at this
    rw [Prod.snd_mul, zero_mul, GlobalAddCharacter.finiteAdelicChar_zero, mul_one, GlobalAddCharacter.rr, Finset.prod_eq_single v (fun w' _ h => by
      simp [Pi.single_eq_of_ne h]) (by simp)] at this
    have h' : x.1.2 v ≠ 0 := h
    simpa [h'] using this
  · by_contra h
    refine ψ.ne v (AddChar.ext _ _ fun y => Circle.ext ?_)
    have := hx (0, Af.mk' (fun u => Pi.single (M := fun u : Pf F S0 => Fv F u.1) v (y * (finiteAdeleEval v x.2)⁻¹) u)
      ((eventually_cofinite_ne v).mono fun u hu => by simp [Pi.single_eq_of_ne hu]))
    change ψ.rr _ * ψ.af _ = 1 at this
    rw [Prod.fst_mul, zero_mul, GlobalAddCharacter.semilocalChar_zero, one_mul, GlobalAddCharacter.af, finprod_eq_single _ v (fun u hu => by
      simp [finiteAdeleEval_mk, Pi.single_eq_of_ne hu])] at this
    have h' : finiteAdeleEval v x.2 ≠ 0 := by simpa using h
    simpa [finiteAdeleEval_mk, h'] using this
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals EisensteinContinuation.L
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ U U' : Subgroup H} [Countable Γ]
theorem exists_isQ_subgroupOf [LocallyCompactSpace U] {ν E} (q : IsQ Γ U ν E) (hle : U ≤ U') :
    ∃ ν' E', IsQ (Γ.subgroupOf U') (U.subgroupOf U') ν' E' ∧
      ∀ f : H → ℂ, ∫ e in E', f e.1.1 ∂ν' = ∫ e in E, f e.1 ∂ν := by
  let φ : U ≃ₜ* U.subgroupOf U' :=
    { (Subgroup.subgroupOfEquivOfLe hle).symm with
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have := q.1
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  refine ⟨ν.map φ.toHomeomorph, φ.toHomeomorph '' E, ⟨φ.isHaarMeasure_map ν,
    q.2.1.image_of_equiv φ.toHomeomorph.toEquiv ?_
    ⟨fun γ => ⟨φ.symm γ.1, γ.2⟩, fun γ => ⟨φ γ.1, γ.2⟩, fun γ => rfl, fun γ => rfl⟩ (fun γ u => rfl), ?_,
    φ '' K, hK.image φ.continuous, Set.image_mono hE⟩, fun f => ?_⟩
  · exact (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv
      ⟨φ.toHomeomorph.measurable, rfl⟩).quasiMeasurePreserving
  · rw [φ.toHomeomorph.measurableEmbedding.map_apply, φ.toHomeomorph.injective.preimage_image, q.2.2.1]
  · rw [φ.toHomeomorph.measurableEmbedding.setIntegral_map, φ.toHomeomorph.injective.preimage_image]; rfl
theorem zf (c1 : IsClosed (U : Set H)) (c2 : IsClosed (U' : Set H)) (hle : U ≤ U')
    (hn : ∀ x ∈ U', ∀ u ∈ U, x * u * x⁻¹ ∈ U) {ν E ν' E'} (q : IsQ Γ U ν E) (q' : IsQ Γ U' ν' E') {D : H → ℂ}
    (c : Continuous D) (hD : ∀ γ ∈ Γ, γ ∈ U' → ∀ z ∈ U', D (γ * z) = D z)
    (h0 : ∀ y ∈ U', ∫ e in E, D (e.1 * y) ∂ν = 0) : ∫ z in E', D z.1 ∂ν' = 0 := by
  have := locallyCompactSpace_closed_subgroup c1
  have := locallyCompactSpace_closed_subgroup c2
  have := locallyCompactSpace_closed_subgroup (H := U.subgroupOf U') (c1.preimage continuous_subtype_val)
  have := q'.1
  obtain ⟨ν2, E2, q2, e⟩ := exists_isQ_subgroupOf q hle
  have cc : Continuous fun z : U' => D z.1 := by fun_prop
  refine zero_fd q'.2.1 q2 (fun δ _ u => ⟨fun h => hn _ δ.2 _ h, fun h => ?_⟩)
    cc.measurable (fun δ h z => hD _ h δ.2 _ z.2) (q'.integrableOn cc) fun y => ?_
  · simpa [mul_assoc, Subgroup.mem_subgroupOf] using hn _ (inv_mem δ.2) _ h
  · exact (e fun x => D (x * y.1)).trans (h0 _ y.2)
theorem avg (c1 : IsClosed (U : Set H)) (c2 : IsClosed (U' : Set H)) (hle : U ≤ U')
    (hn : ∀ x ∈ U', ∀ u ∈ U, x * u * x⁻¹ ∈ U) {ν E ν' E'} (q : IsQ Γ U ν E) (q' : IsQ Γ U' ν' E') {D : H → ℂ}
    (c : Continuous D) (hD : ∀ γ ∈ Γ, γ ∈ U' → ∀ z ∈ U', D (γ * z) = D z) :
    ∫ z in E', D z.1 ∂ν' = ∫ z in E', ∫ e in E, D (e.1 * z.1) ∂ν ∂ν' := by
  have := locallyCompactSpace_closed_subgroup c1
  have := locallyCompactSpace_closed_subgroup c2
  have := q.prob
  have cA : Continuous fun z : H => ∫ e in E, D (e.1 * z) ∂ν :=
    ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (c.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst))
  rw [← sub_eq_zero, ← integral_sub (q'.integrableOn (by fun_prop)) (q'.integrableOn (f := fun z => ∫ e in E, D (e.1 * z.1) ∂ν)
    (cA.comp continuous_subtype_val))]
  refine zf c1 c2 hle hn q q' (D := fun z => D z - ∫ e in E, D (e.1 * z) ∂ν) (c.sub cA) (fun γ a b z hz => ?_)
    fun y hy => ?_
  · have := q.integral_conj q (g := γ) (fun u => ⟨hn _ b u, fun h => by
      simpa [mul_assoc] using hn _ (inv_mem b) _ h⟩) (fun u _ => conj_mem_iff a u) (f := fun u => D (u * (γ * z)))
      fun δ d1 d2 u hu => by rw [mul_assoc, hD _ d1 (hle d2) _ (mul_mem (hle hu) (mul_mem b hz))]
    rw [hD _ a b _ hz, ← this]
    congr 1
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [mul_assoc, inv_mul_cancel_left]
    exact hD _ a b _ (mul_mem (hle u.2) hz)
  · have k : ∀ x : U, ∫ e in E, D (e.1 * (x.1 * y)) ∂ν = ∫ e in E, D (e.1 * y) ∂ν := fun x => by
      simpa [mul_assoc] using q.integral_mul_right (f := fun e => D (e.1 * y))
        (fun γ a u => by simpa [mul_assoc] using hD _ a (hle γ.2) _ (mul_mem (hle u.2) hy)) x
    rw [integral_sub (q.integrableOn (by fun_prop)) (q.integrableOn
      (f := fun z => ∫ e in E, D (e.1 * (z.1 * y)) ∂ν) (cA.comp (by fun_prop)))]
    simp [k]
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {χ : AddChar (AA F S0) ℂ}
  {κ : Type} [Fintype κ] [DecidableEq κ]
structure IsRationalAdditiveSurjection₂ (Γ U : Subgroup H) (p : U → κ → AA F S0) : Prop where
  cont : Continuous p
  add : ∀ u v, p (u * v) = p u + p v
  rat : ∀ γ : U, γ.1 ∈ Γ → ∃ q : κ → F, p γ = fun i => toA F S0 (q i)
  surj : Function.Surjective p
def Per (f : (κ → AA F S0) → ℂ) : Prop :=
  Continuous f ∧ ∀ (q : κ → F) x, f ((fun i => toA F S0 (q i)) + x) = f x
variable [LocallyCompactSpace U] {ν : Measure U} {E : Set U} {p : U → κ → AA F S0} {f : (κ → AA F S0) → ℂ}
theorem IsRationalAdditiveSurjection₂.inv (P : IsRationalAdditiveSurjection₂ Γ U p) (hf : Per f) (γ : U) (h : γ.1 ∈ Γ) (u) : f (p (γ * u)) = f (p u) := by
  obtain ⟨q, e⟩ := P.rat γ h
  rw [P.add, e, hf.2]
theorem IsNondegenerateAdeleCharacter₂.per (h : IsNondegenerateAdeleCharacter₂ χ) (ξ : κ → F) : Per (ch χ ξ) := ⟨h.continuous_ch₄ ξ, fun q x => by rw [ch_add_right, h.ch_toA_eq_one, one_mul]⟩
open Classical in
theorem orth (h : IsNondegenerateAdeleCharacter₂ χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection₂ Γ U p) (ξ η : κ → F) :
    ∫ u in E, conj (ch χ ξ (p u)) * ch χ η (p u) ∂ν = if ξ = η then 1 else 0 := by
  have := q.prob
  simp only [← h.ch_neg_eq_conj, ← ch_add_left]
  split_ifs with e
  · simp [e, ch_zero_left]
  · obtain ⟨x, hx⟩ := h.exists_ch_ne_one (ξ := -ξ + η) fun k => e (neg_add_eq_zero.1 k)
    obtain ⟨y, rfl⟩ := P.surj x
    exact q.integral_eq_zero (P.inv (h.per _)) hx fun u => by rw [P.add, ch_add_right, mul_comm]
theorem inj (h : IsNondegenerateAdeleCharacter₂ χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection₂ Γ U p) (hf : Per f)
    (h0 : ∀ ξ, ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν = 0) (x) : f x = 0 := by
  have := q.prob; have := q.1; have := q.isRight
  have c := hf.1.comp P.cont
  have k := h.complete (ν.restrict E) (p := p) (fun g hg => (hg.comp P.cont).aestronglyMeasurable) hf.1 hf.2
    fun ξ => by simpa only [h.ch_neg_eq_conj, Complex.conj_conj, mul_comm] using h0 (-ξ)
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at k
  obtain ⟨y, rfl⟩ := P.surj x
  refine congrFun (WhittakerL2Bounds.zero_of_norm q.2.1 c (fun γ a u => P.inv hf γ a u) ?_) y
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (q.integrableOn (f := fun x => ‖f (p x)‖ ^ 2) (c.norm.pow 2))] at k
  refine (lintegral_congr_ae (k.mono fun u hu => ?_)).trans lintegral_zero
  simpa using hu
theorem bessel' (h : IsNondegenerateAdeleCharacter₂ χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection₂ Γ U p) (hf : Continuous f) (s : Finset (κ → F)) :
    ∑ ξ ∈ s, ‖∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν‖ ^ 2 ≤ ∫ u in E, ‖f (p u)‖ ^ 2 ∂ν := by
  classical
  have k : ∀ g : (κ → AA F S0) → ℂ, Continuous g → MemLp (fun u => g (p u)) 2 (ν.restrict E) := fun g hg =>
    (memLp_two_iff_integrable_sq_norm (hg.comp P.cont).aestronglyMeasurable).2
      (q.integrableOn ((hg.comp P.cont).norm.pow 2))
  convert bessel (fun ξ => k _ (h.continuous_ch₄ ξ)) (fun a b => by convert orth h q P a b) (k f hf) s
theorem inversion (h : IsNondegenerateAdeleCharacter₂ χ) (q : IsQ Γ U ν E) (P : IsRationalAdditiveSurjection₂ Γ U p) (hf : Per f)
    (hs : Summable fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν) :
    HasSum (fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν) (f 0) := by
  classical
  have := q.prob
  set a : (κ → F) → ℂ := fun ξ => ∫ u in E, conj (ch χ ξ (p u)) * f (p u) ∂ν with ha
  have c : Continuous fun x => ∑' ξ, a ξ * ch χ ξ x :=
    continuous_tsum (fun ξ => continuous_const.mul (h.continuous_ch₄ ξ)) hs.norm fun ξ x => by
      rw [norm_mul, h.norm_ch₂, mul_one]
  have cc := fun ξ => Complex.continuous_conj.comp ((h.continuous_ch₄ ξ).comp P.cont)
  have := inj h q P (f := fun x => f x - ∑' ξ, a ξ * ch χ ξ x)
    ⟨hf.1.sub c, fun r x => by simp only [hf.2, (h.per _).2]⟩ (fun η => by
      simp only [mul_sub]
      refine (integral_sub (q.integrableOn ((cc η).mul (hf.1.comp P.cont)))
        (q.integrableOn ((cc η).mul (c.comp P.cont)))).trans (sub_eq_zero.2 ?_)
      simp only [Pi.mul_apply, Function.comp]
      simp only [← tsum_mul_left]
      have := hasSum_integral_of_summable_integral_norm (μ := ν.restrict E)
        (F := fun ξ u => conj (ch χ η (p u)) * (a ξ * ch χ ξ (p u)))
        (fun ξ => q.integrableOn ((cc η).mul (continuous_const.mul ((h.continuous_ch₄ ξ).comp P.cont))))
        (by simpa [h.norm_ch₂] using hs.norm)
      rw [← this.tsum_eq]
      simp only [mul_left_comm _ (a _), integral_const_mul, orth h q P]
      rw [tsum_eq_single η fun ξ e => by simp [e.symm]]
      simp [ha]) 0
  have e : ∀ ξ : κ → F, ch χ ξ 0 = 1 := fun ξ => by simp [ch]
  simp only [e, mul_one, sub_eq_zero] at this
  exact this ▸ hs.hasSum
end LocalHarmonicAnalysis.Four
end
end
