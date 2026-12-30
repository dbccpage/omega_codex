import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
open NumberField Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJac0
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (μ₀ : Measure 𝕜) [μ₀.IsAddHaarMeasure]

abbrev pv {ι : Type} [Fintype ι] : Measure (ι → 𝕜) := Measure.pi fun _ => μ₀

abbrev OppositeRadicalPosition₂ (a : Fin n → ℝ) := {p : Fin n × Fin n // a p.1 < a p.2}
def nMQ (a : Fin n → ℝ) (Y : OppositeRadicalPosition₂ a → 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun r c => if h : a r < a c then Y ⟨(r, c), h⟩ else 0
def oppositeRadicalElement (a : Fin n → ℝ) (Y : OppositeRadicalPosition₂ a → 𝕜) : GL (Fin n) 𝕜 :=
  if h : (1 + nMQ a Y).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

abbrev nu (a : Fin n → ℝ) : Fin n → ℝ := a

theorem low {a : Fin n → ℝ} (h : Antitone (nu a)) (Y : OppositeRadicalPosition₂ a → 𝕜) {r c : Fin n} (e : r ≤ c) : nMQ a Y r c = 0 := by
  unfold nMQ; rw [dif_neg (not_lt.2 (h e))]

theorem tri {a : Fin n → ℝ} (h : Antitone (nu a)) (Y : OppositeRadicalPosition₂ a → 𝕜) : (1 + nMQ a Y).BlockTriangular OrderDual.toDual := fun r c e => by
  have e' : r < c := e
  simp [low h Y e'.le, Matrix.one_apply_ne e'.ne]

theorem det_one_add_nMQ {a : Fin n → ℝ} (h : Antitone (nu a)) (Y : OppositeRadicalPosition₂ a → 𝕜) : (1 + nMQ a Y).det = 1 := by
  rw [det_of_isLowerTriangular _ (tri h Y)]
  simp [low h Y le_rfl]

theorem nQ_val_eq_one_add_nMQ {a : Fin n → ℝ} (h : Antitone (nu a)) (Y : OppositeRadicalPosition₂ a → 𝕜) : (oppositeRadicalElement a Y).val = 1 + nMQ a Y := by
  unfold oppositeRadicalElement; rw [dif_pos (by rw [det_one_add_nMQ h]; exact one_ne_zero)]; rfl

theorem continuous_nQ {a : Fin n → ℝ} (h : Antitone (nu a)) : Continuous (oppositeRadicalElement a : (OppositeRadicalPosition₂ a → 𝕜) → _) := val_emb.continuous_iff.2 (by
  have : (Units.val ∘ (oppositeRadicalElement a : (OppositeRadicalPosition₂ a → 𝕜) → GL (Fin n) 𝕜)) = fun Y => (1 : Matrix (Fin n) (Fin n) 𝕜) + nMQ a Y := funext fun Y => nQ_val_eq_one_add_nMQ h Y
  rw [this]
  refine continuous_const.add (continuous_matrix fun r c => ?_)
  unfold nMQ
  split_ifs <;> fun_prop)

theorem last {a : Fin n → ℝ} (h : Antitone (nu a)) (e : ¬ ∀ r c, nu a r = nu a c) :
    ∃ j, j < n ∧ Brk (nu a) j ∧ ∀ r c : Fin n, j ≤ r.val → j ≤ c.val → nu a r = nu a c := by
  classical
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact absurd (fun r => r.elim0) e
    · exact p
  let la : Fin n := ⟨n - 1, by omega⟩
  have P : ∃ i, ∃ h : i < n, nu a ⟨i, h⟩ = nu a la := ⟨n - 1, la.2, rfl⟩
  have hj := Nat.find_spec P
  obtain ⟨jl, hv⟩ := hj
  have lo : ∀ r : Fin n, nu a la ≤ nu a r := fun r => h (Fin.le_def.2 (by simp [la]; omega))
  have up : ∀ r : Fin n, Nat.find P ≤ r.val → nu a r = nu a la := fun r hr =>
    le_antisymm ((h (Fin.le_def.2 hr)).trans hv.le) (lo r)
  refine ⟨Nat.find P, jl, ⟨jl.le, fun r c hr hc => ?_⟩, fun r c hr hc => (up r hr).trans (up c hc).symm⟩
  rw [up c hc]
  refine lt_of_le_of_ne (lo r) fun q => Nat.find_min P hr ⟨r.2, ?_⟩
  exact q.symm

variable {j l : ℕ}
structure Sp (a : Fin (j + l) → ℝ) : Prop where
  anti : Antitone (nu a)
  isBreak : Brk (nu a) j
  cst : ∀ r c : Fin (j + l), j ≤ r.val → j ≤ c.val → nu a r = nu a c

abbrev rs (a : Fin (j + l) → ℝ) : Fin j → ℝ := fun i => a (Fin.castAdd l i)

theorem Sp.anti' {a : Fin (j + l) → ℝ} (s : Sp a) : Antitone (nu (rs a)) := fun x y h =>
  s.anti (Fin.le_def.2 (by simpa using h))

def eF {a : Fin (j + l) → ℝ} (s : Sp a) : OppositeRadicalPosition₂ (rs a) ⊕ LowerLeftBlockIndex (j + l) j → OppositeRadicalPosition₂ a :=
  Sum.elim (fun p => ⟨(Fin.castAdd l p.1.1, Fin.castAdd l p.1.2), p.2⟩)
    fun p => ⟨p.1, s.isBreak.2 _ _ p.2.1 p.2.2⟩

theorem eF_bijective {a : Fin (j + l) → ℝ} (s : Sp a) : Function.Bijective (eF s) := by
  constructor
  · rintro (⟨⟨p, q⟩, h⟩ | ⟨⟨p, q⟩, h⟩) (⟨⟨p', q'⟩, h'⟩ | ⟨⟨p', q'⟩, h'⟩) e
    · simp only [eF, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq] at e
      congr 3
      · exact Fin.castAdd_injective _ _ e.1
      · exact Fin.castAdd_injective _ _ e.2
    · simp only [eF, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at e
      have := h'.2; have := p.2
      rw [← e.1] at h'
      simp at h'; omega
    · simp only [eF, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at e
      have := h.2; have := p'.2
      rw [e.1] at h
      simp at h; omega
    · simp only [eF, Sum.elim_inr, Subtype.mk.injEq] at e
      simp only [Sum.inr.injEq, Subtype.mk.injEq]
      exact e
  · rintro ⟨⟨r, c⟩, h⟩
    by_cases hr : r.val < j
    · have hc : c.val < j := by
        by_contra q
        have : r ≤ c := Fin.le_def.2 (by omega)
        exact absurd h (not_lt.2 (s.anti this))
      refine ⟨.inl ⟨(⟨r, hr⟩, ⟨c, hc⟩), ?_⟩, ?_⟩
      · have e1 : Fin.castAdd l (⟨r, hr⟩ : Fin j) = r := Fin.ext rfl
        have e2 : Fin.castAdd l (⟨c, hc⟩ : Fin j) = c := Fin.ext rfl
        show (a (Fin.castAdd l _)) < (a (Fin.castAdd l _))
        rw [e1, e2]; exact h
      · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · have hc : c.val < j := by
        by_contra q
        exact h.ne (s.cst _ _ (not_lt.1 hr) (not_lt.1 q))
      exact ⟨.inr ⟨(r, c), hc, not_lt.1 hr⟩, rfl⟩

def eQ {a : Fin (j + l) → ℝ} (s : Sp a) : OppositeRadicalPosition₂ (rs a) ⊕ LowerLeftBlockIndex (j + l) j ≃ OppositeRadicalPosition₂ a := Equiv.ofBijective _ (eF_bijective s)

theorem bm_one_mul_nM (A : Matrix (Fin j) (Fin j) 𝕜) (X : LowerLeftBlockIndex (j + l) j → 𝕜) :
    bm A (1 : Matrix (Fin l) (Fin l) 𝕜) * nM j X = nM j X := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have z : ∀ i : Fin j, nM j X (Fin.castAdd l i) c = 0 := fun i => by
    unfold nM; rw [dif_neg]; simp
  simp only [z, mul_zero, Finset.sum_const_zero, zero_add]
  induction r using Fin.addCases with
  | left r => simp [bm, z]
  | right r =>
    simp [bm, Matrix.one_apply]

theorem bm_castAdd_castAdd (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) (r c) :
    bm A D (Fin.castAdd l r) (Fin.castAdd l c) = A r c := by simp [bm]
theorem bm_castAdd_natAdd₂ (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) (r c) :
    bm A D (Fin.castAdd l r) (Fin.natAdd j c) = 0 := by simp [bm]
theorem bm_natAdd_castAdd₂ (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) (r c) :
    bm A D (Fin.natAdd j r) (Fin.castAdd l c) = 0 := by simp [bm]
theorem bm_natAdd_natAdd₂ (A : Matrix (Fin j) (Fin j) 𝕜) (D : Matrix (Fin l) (Fin l) 𝕜) (r c) :
    bm A D (Fin.natAdd j r) (Fin.natAdd j c) = D r c := by simp [bm]

theorem nQ_eq_emb_mul_nb {a : Fin (j + l) → ℝ} (s : Sp a) (Y : OppositeRadicalPosition₂ a → 𝕜) (m : OppositeRadicalPosition₂ (rs a) → 𝕜) (X : LowerLeftBlockIndex (j + l) j → 𝕜) (h1 : ∀ p, Y (eQ s (.inl p)) = m p)
    (h2 : ∀ p, Y (eQ s (.inr p)) = X p) : oppositeRadicalElement a Y = emb l (oppositeRadicalElement (rs a) m) * nb j X := by
  refine Units.ext ?_
  rw [nQ_val_eq_one_add_nMQ s.anti]
  show _ = bm (oppositeRadicalElement (rs a) m).val 1 * (1 + nM j X)
  rw [nQ_val_eq_one_add_nMQ s.anti', mul_add, mul_one, bm_one_mul_nM]
  ext r c
  rw [Matrix.add_apply, Matrix.add_apply]
  induction r using Fin.addCases with
  | left r =>
    have z : ∀ c, nM j X (Fin.castAdd l r) c = 0 := fun c => by unfold nM; rw [dif_neg]; simp
    rw [z, add_zero]
    induction c using Fin.addCases with
    | left c =>
      rw [bm_castAdd_castAdd, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.castAdd_inj]
      congr 1
      unfold nMQ
      by_cases q : (a (Fin.castAdd l r)) < (a (Fin.castAdd l c))
      · rw [dif_pos q, dif_pos q]; exact h1 ⟨(r, c), q⟩
      · rw [dif_neg q, dif_neg q]
    | right c =>
      have lt : Fin.castAdd l r < Fin.natAdd j c := Fin.lt_def.2 (by simp; omega)
      rw [bm_castAdd_natAdd₂, low s.anti _ lt.le, Matrix.one_apply_ne lt.ne, add_zero]
  | right r =>
    induction c using Fin.addCases with
    | left c =>
      have lt : Fin.castAdd l c < Fin.natAdd j r := Fin.lt_def.2 (by simp; omega)
      have b := s.isBreak.2 (Fin.castAdd l c) (Fin.natAdd j r) (by simp) (by simp)
      rw [bm_natAdd_castAdd₂, Matrix.one_apply_ne lt.ne', zero_add, zero_add]
      unfold nMQ nM
      rw [dif_pos b, dif_pos (by simp)]
      exact h2 ⟨(Fin.natAdd j r, Fin.castAdd l c), by simp, by simp⟩
    | right c =>
      have z : nM j X (Fin.natAdd j r) (Fin.natAdd j c) = 0 := by unfold nM; rw [dif_neg]; simp
      have w : nMQ a Y (Fin.natAdd j r) (Fin.natAdd j c) = 0 := by
        unfold nMQ
        rw [dif_neg (not_lt.2 (s.cst _ _ (by simp) (by simp)).ge)]
      rw [bm_natAdd_natAdd₂, z, w, Matrix.one_apply, Matrix.one_apply]
      simp

theorem norm_det_of_mem_KK {k : G 𝕜 j} (hk : k ∈ MaximalCompactGL 𝕜 j) : ‖k.val.det‖ = 1 := by
  have := congrArg Matrix.det (mem_unitaryMaximalCompact.1 hk)
  rw [det_mul, det_conjTranspose, det_one] at this
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by
    have := congrArg norm this
    rw [norm_mul, norm_star, norm_one] at this
    rw [sq]; exact this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem exists_ph_emb_mul (ν : Fin (j + l) → ℝ) (h : G 𝕜 j) (hd : ‖h.val.det‖ = 1) : ∃ k ∈ MaximalCompactGL 𝕜 j, ∀ g : G 𝕜 (j + l),
    ph ν (emb l h * g) = ph (fun i => ν (Fin.castAdd l i)) h * ph ν (emb l k * g) := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  refine ⟨k, hk, fun g => ?_⟩
  have pb : ∏ i, ‖b.val i i‖ = 1 := by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_of_mem_KK hk, mul_one, det_of_isUpperTriangular hb, norm_prod] at hd
    exact hd
  have e : ph (fun i => ν (Fin.castAdd l i)) (b * k) =
      ∏ i, ‖b.val i i‖ ^ (dk 𝕜 * (ν (Fin.castAdd l i) + (rhoB j i).re)) := by
    rw [ph_blockTriangular_mul ext _ hb, ← one_mul k, ph_mul_maximalCompact ext _ _ hk, sphericalFunction_one ext, mul_one]
  rw [map_mul, mul_assoc, ph_blockTriangular_mul ext _ (emb_tri hb), e]
  congr 1
  rw [Fin.prod_univ_add]
  have z : ∀ i : Fin l, ‖(emb l b).val (Fin.natAdd j i) (Fin.natAdd j i)‖ = 1 := fun i => by
    show ‖bm _ _ _ _‖ = 1
    rw [bm_natAdd_natAdd₂]; simp
  simp only [z, Real.one_rpow, Finset.prod_const_one, mul_one]
  have w : ∀ i : Fin j, (emb l b).val (Fin.castAdd l i) (Fin.castAdd l i) = b.val i i := fun i => bm_castAdd_castAdd _ _ _ _
  simp only [w]
  have p0 := fun i => norm_pos_iff.2 (tri_ne hb i)
  have : ∀ i : Fin j, ‖b.val i i‖ ^ (dk 𝕜 * (ν (Fin.castAdd l i) + (rhoB (j + l) (Fin.castAdd l i)).re)) =
      ‖b.val i i‖ ^ (dk 𝕜 * (ν (Fin.castAdd l i) + (rhoB j i).re)) * ‖b.val i i‖ ^ (dk 𝕜 * (l / 2 : ℝ)) := fun i => by
    rw [← Real.rpow_add (p0 i), rho_re, rho_re]
    congr 1; simp; ring
  simp only [this, Finset.prod_mul_distrib]
  rw [Real.finsetProd_rpow _ _ fun i _ => norm_nonneg _, pb, Real.one_rpow, mul_one]

def OppositeRadicalCoordinates {a : Fin (j + l) → ℝ} (s : Sp a) : ((OppositeRadicalPosition₂ (rs a) → 𝕜) × (LowerLeftBlockIndex (j + l) j → 𝕜)) ≃ᵐ (OppositeRadicalPosition₂ a → 𝕜) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : OppositeRadicalPosition₂ (rs a) ⊕ LowerLeftBlockIndex (j + l) j => 𝕜).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition₂ a => 𝕜) (eQ s))

theorem measurePreserving_oppositeRadicalCoordinates {a : Fin (j + l) → ℝ} (s : Sp a) : MeasurePreserving (OppositeRadicalCoordinates (𝕜 := 𝕜) s) ((pv μ₀).prod (pv μ₀)) (pv μ₀) :=
  (measurePreserving_sumPiEquivProdPi_symm (fun _ : OppositeRadicalPosition₂ (rs a) ⊕ LowerLeftBlockIndex (j + l) j => μ₀)).trans
    (measurePreserving_piCongrLeft (fun _ : OppositeRadicalPosition₂ a => μ₀) (eQ s))

theorem oppositeRadicalCoordinates_inl {a : Fin (j + l) → ℝ} (s : Sp a) (m : OppositeRadicalPosition₂ (rs a) → 𝕜) (X : LowerLeftBlockIndex (j + l) j → 𝕜) (p) : OppositeRadicalCoordinates s (m, X) (eQ s (.inl p)) = m p := by
  simp [OppositeRadicalCoordinates, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl
theorem oppositeRadicalCoordinates_inr {a : Fin (j + l) → ℝ} (s : Sp a) (m : OppositeRadicalPosition₂ (rs a) → 𝕜) (X : LowerLeftBlockIndex (j + l) j → 𝕜) (p) : OppositeRadicalCoordinates s (m, X) (eQ s (.inr p)) = X p := by
  simp [OppositeRadicalCoordinates, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

theorem w_int {ν : Fin (j + l) → ℝ} (hi : Integrable (fun X : LowerLeftBlockIndex (j + l) j → 𝕜 => ph ν (nb j X)) (pv μ₀))
    {k : G 𝕜 (j + l)} (hk : k ∈ MaximalCompactInterLevi 𝕜 (j + l) j) : Integrable (fun X : LowerLeftBlockIndex (j + l) j → 𝕜 => ph ν (nb j (cj k X))) (pv μ₀) ∧
      ∫ X : LowerLeftBlockIndex (j + l) j → 𝕜, ph ν (nb j (cj k X)) ∂(pv μ₀) = ∫ X : LowerLeftBlockIndex (j + l) j → 𝕜, ph ν (nb j X) ∂(pv μ₀) := by
  have mc := (cj (𝕜 := 𝕜) (n := j + l) (j := j) k).continuous_of_finiteDimensional.measurable.aemeasurable (μ := (pv μ₀ : Measure (LowerLeftBlockIndex (j + l) j → 𝕜)))
  have ce : Continuous fun X : LowerLeftBlockIndex (j + l) j → 𝕜 => ph ν (nb j X) := (continuous_ph ext ν).comp continuous_nb
  constructor
  · have := map_cj_eq_self (pv μ₀ : Measure (LowerLeftBlockIndex (j + l) j → 𝕜)) hk
    exact (integrable_map_measure ce.aestronglyMeasurable mc).1 (this.symm ▸ hi)
  · conv_rhs => rw [← map_cj_eq_self (pv μ₀ : Measure (LowerLeftBlockIndex (j + l) j → 𝕜)) hk]
    rw [integral_map mc ce.aestronglyMeasurable]

theorem int_step {a : Fin (j + l) → ℝ} (s : Sp a) (ih : Integrable (fun m => ph (nu (rs a)) (oppositeRadicalElement (rs a) m)) (pv μ₀)) :
    Integrable (fun Y => ph (nu a) (oppositeRadicalElement a Y)) (pv μ₀) := by
  rw [← (measurePreserving_oppositeRadicalCoordinates μ₀ s).integrable_comp_emb (OppositeRadicalCoordinates s).measurableEmbedding]
  have hF : ((fun Y => ph (nu a) (oppositeRadicalElement a Y)) ∘ OppositeRadicalCoordinates (𝕜 := 𝕜) s) = fun p => ph (nu a) (emb l (oppositeRadicalElement (rs a) p.1) * nb j p.2) := by
    funext ⟨m, X⟩
    simp only [Function.comp]
    rw [nQ_eq_emb_mul_nb s _ m X (oppositeRadicalCoordinates_inl s m X) (oppositeRadicalCoordinates_inr s m X)]
  rw [hF]
  have c1 := continuous_nQ (𝕜 := 𝕜) s.anti'
  have c2 := continuous_nb (𝕜 := 𝕜) (n := j + l) (j := j)
  have c3 := emb_cont (𝕜 := 𝕜) (j := j) (l := l)
  have c4 := continuous_ph (n := j + l) (𝕜 := 𝕜) ext (nu a)
  have cF : Continuous fun p : (OppositeRadicalPosition₂ (rs a) → 𝕜) × (LowerLeftBlockIndex (j + l) j → 𝕜) =>
      ph (nu a) (emb l (oppositeRadicalElement (rs a) p.1) * nb j p.2) := by fun_prop
  rw [integrable_prod_iff cF.aestronglyMeasurable]
  have hw := integrable_ph_nb (n := j + l) ext mon gk (pv μ₀ : Measure (LowerLeftBlockIndex (j + l) j → 𝕜)) s.anti s.isBreak
  have key : ∀ m, ∃ k, k ∈ MaximalCompactInterLevi 𝕜 (j + l) j ∧ ∀ X, ph (nu a) (emb l (oppositeRadicalElement (rs a) m) * nb j X) =
      ph (nu (rs a)) (oppositeRadicalElement (rs a) m) * ph (nu a) (nb j (cj k X)) := fun m => by
    obtain ⟨k, hk, e⟩ := exists_ph_emb_mul (nu a) (oppositeRadicalElement (rs a) m) (by rw [nQ_val_eq_one_add_nMQ s.anti', det_one_add_nMQ s.anti']; simp)
    have hk' := emb_K (l := l) hk
    refine ⟨_, hk', fun X => ?_⟩
    rw [e, mul_nb_eq_nb_cj_mul hk', ph_mul_maximalCompact ext _ _ hk'.1]
  constructor
  · refine .of_forall fun m => ?_
    obtain ⟨k, hk, e⟩ := key m
    simp only [e]
    exact (w_int μ₀ hw hk).1.const_mul _
  · refine (ih.mul_const (∫ X : LowerLeftBlockIndex (j + l) j → 𝕜, ph (nu a) (nb j X) ∂(pv μ₀))).congr (.of_forall fun m => ?_)
    obtain ⟨k, hk, e⟩ := key m
    simp only [e, Real.norm_of_nonneg (mul_pos (sphericalFunction_pos _ _) (sphericalFunction_pos _ _)).le]
    rw [integral_const_mul, (w_int μ₀ hw hk).2]

theorem integrable_ph_nQ (n : ℕ) : ∀ a : Fin n → ℝ, Antitone (nu a) → Integrable (fun Y => ph (nu a) (oppositeRadicalElement a Y)) (pv μ₀) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h
    by_cases e : ∀ r c, nu a r = nu a c
    · have : IsEmpty (OppositeRadicalPosition₂ a) := ⟨fun p => p.2.ne (e _ _)⟩
      rw [pv, Measure.pi_of_empty _ 0]
      exact integrable_dirac (by simp)
    · obtain ⟨j, jn, b, c⟩ := last h e
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le jn.le
      have s : Sp a := ⟨h, b, c⟩
      exact int_step μ₀ s (ih j jn _ s.anti')

end UnitaryWhittaker.AJac0
