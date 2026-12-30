import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.Hypotheses
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.WhittakerFunctional
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness AdelicSymplecticBasics
open SymplecticTransfer.G1 (sg symplectic_inv_apply)
open GelfandKazhdan (ρ ρ_l ρ_r ρ_swap ρ_lt borelWeight_swap)
variable {W : Type} [Fintype W] {n : ℕ}
theorem sg2 (a : Fin n ⊕ Fin n) : sg ℝ a * sg ℝ a = 1 := by cases a <;> simp [sg]
def th (x : Mat n ℝ) : Mat n ℝ := of fun a b => sg ℝ a * sg ℝ b * x b.swap a.swap
theorem th_eq (x : Mat n ℝ) : th x = -J (Fin n) ℝ * xᵀ * J (Fin n) ℝ := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
theorem th_inv (g : Sp n ℝ) : th g.val = (g⁻¹).val := Matrix.ext fun a b => (symplectic_inv_apply g a b).symm
theorem th_th (x : Mat n ℝ) : th (th x) = x := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, sg]
theorem mem_Sp_of_th_mul_eq_one {x : Mat n ℝ} (h : th x * x = 1) : x ∈ Sp n ℝ := SymplecticGroup.mem_iff'.2 (by
  have := congrArg (J (Fin n) ℝ * ·) h
  simpa only [th_eq, ← Matrix.mul_assoc, Matrix.mul_neg, J_squared, neg_neg, Matrix.one_mul, Matrix.mul_one] using this)
theorem lie {x : Mat n ℝ} : x * J (Fin n) ℝ + J (Fin n) ℝ * xᵀ = 0 ↔ th x = -x := by
  rw [th_eq, Matrix.neg_mul, Matrix.neg_mul, _root_.neg_inj]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_neg_of_add_eq_zero_right h, Matrix.neg_mul, Matrix.mul_assoc, J_squared]; simp
  · conv_lhs => rw [← h, Matrix.mul_assoc, J_squared]
    rw [h]; simp
theorem mem_g {X : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n} : X ∈ (spL W n).g ↔ ∀ w, th (X w) = -X w := forall_congr' fun _ => lie
def ee : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => (-1) ^ (i : ℕ)) fun i => (-1) ^ (i : ℕ)
theorem ee2 (a : Fin n ⊕ Fin n) : ee a * ee a = 1 := by cases a <;> simp [ee, ← mul_pow]
theorem indexFunction_swap (a : Fin n ⊕ Fin n) : ee a.swap = ee a := by cases a <;> rfl
def cc (x : Mat n ℝ) : Mat n ℝ := diagonal (fun a => ee a * sg ℝ a) * x * diagonal fun a => ee a * sg ℝ a
theorem dd2 : diagonal (fun a : Fin n ⊕ Fin n => ee a * sg ℝ a) * diagonal (fun a => ee a * sg ℝ a) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext a
  rw [mul_mul_mul_comm, ee2, sg2, one_mul]
theorem cc_mul (x y : Mat n ℝ) : cc x * cc y = cc (x * y) := by
  simp only [cc, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (diagonal _) (diagonal _), dd2, Matrix.one_mul]
theorem th_cc (x : Mat n ℝ) : th (cc x) = cc (th x) := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, cc, sg, ee] <;> ring
theorem cc_th (x : Mat n ℝ) (a b) : cc (th x) a b = ee a * x b.swap a.swap * ee b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, cc, sg]
def thL : Mat n ℝ →ₗ[ℝ] Mat n ℝ where
  toFun := th
  map_add' x y := by simp [th_eq, Matrix.mul_add, Matrix.add_mul, add_comm]
  map_smul' c x := by simp [th_eq]
theorem graph : RealWhittakerUniqueness.Graph (spL W n) := by
  let κ : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n →ₗ[ℝ] (spL W n).g := (LinearMap.id - thL.compLeft W).codRestrict _ fun a => mem_g.2 fun w => by
    show thL (a w - thL (a w)) = -(a w - thL (a w))
    rw [map_sub, neg_sub]; exact congrArg _ (th_th _)
  let r := (spL W n).r
  have rc : Continuous r := (spL W n).emb.continuous
  have c : Continuous fun p : LocalHarmonicAnalysis.SymplecticRealProduct W n × LocalHarmonicAnalysis.SymplecticRealProduct W n => ‖r p.1⁻¹ - 1‖ * ‖r p.2⁻¹‖ + ‖r p.2⁻¹ - 1‖ := by fun_prop
  refine ⟨κ.toContinuousLinearMap, 1, (c.continuousAt.eventually_lt continuousAt_const (g := fun _ => 1) (by simp)).mono
    fun p hp => ?_⟩
  have e : (κ (r p.1 - r p.2)).1 = r p.1 - r p.2 - (r p.1⁻¹ - r p.2⁻¹) := funext fun w =>
    congrArg (_ - ·) ((map_sub thL _ _).trans (congrArg₂ (· - ·) (th_inv _) (th_inv _)))
  rw [NNReal.coe_one, one_mul]
  show ‖r p.1 - r p.2‖ ≤ ‖(κ (r p.1 - r p.2)).1‖
  have e2 : r p.1⁻¹ - r p.2⁻¹ = -(r p.1⁻¹ * (r p.1 - r p.2) * r p.2⁻¹) := by
    rw [mul_sub, sub_mul, mul_assoc _ (r p.2)]; simp [← map_mul]
  rw [e, e2]
  generalize r p.1 - r p.2 = D
  generalize r p.1⁻¹ = a at hp
  generalize r p.2⁻¹ = b at hp
  have h1 : ‖(a - 1) * D * b + D * (b - 1)‖ ≤ ‖D‖ := (norm_add_le _ _).trans (by
    have := (norm_mul_le ((a - 1) * D) b).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have := norm_mul_le D (b - 1)
    nlinarith [norm_nonneg D])
  have h2 := norm_sub_le (D - -(a * D * b)) ((a - 1) * D * b + D * (b - 1))
  rw [show D - -(a * D * b) - ((a - 1) * D * b + D * (b - 1)) = (2 : ℝ) • D by rw [two_smul]; noncomm_ring,
    norm_smul, Real.norm_two] at h2
  linarith
def symplecticMatrixComponent (w : W) : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n →ₐ[ℝ] Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  ((reindexAlgEquiv ℝ ℂ (ρ n)).toAlgHom.comp (Algebra.ofId ℝ ℂ).mapMatrix).comp (Pi.evalAlgHom ℝ _ w)
theorem rho_ap (w : W) (a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n) (i j) : symplecticMatrixComponent w a i j = (a w ((ρ n).symm i) ((ρ n).symm j) : ℂ) := rfl
theorem rho_inj {w : W} {a b : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n} (h : symplecticMatrixComponent w a = symplecticMatrixComponent w b) : a w = b w := Matrix.ext fun i j => by
  simpa [rho_ap] using congrFun (congrFun h (ρ n i)) (ρ n j)
theorem sw (i : Fin (n + n)) : ((ρ n).symm i).swap = (ρ n).symm i.rev := (ρ n).injective (by simp [ρ_swap])
def Th (x : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) : Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  of fun i j => (sg ℝ ((ρ n).symm i) * sg ℝ ((ρ n).symm j) : ℝ) * x j.rev i.rev
theorem rho_th (w : W) (a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n) : symplecticMatrixComponent w (fun w => th (a w)) = Th (symplecticMatrixComponent w a) := Matrix.ext fun i j => by
  simp [rho_ap, th, Th, sw]
theorem Th_mul (x y : Matrix (Fin (n + n)) (Fin (n + n)) ℂ) : Th (x * y) = Th y * Th x := Matrix.ext fun i j => by
  simp only [Th, of_apply, mul_apply, Finset.mul_sum]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_).symm
  have := congrArg Complex.ofReal (sg2 ((ρ n).symm k))
  push_cast at this ⊢
  simp only [Fin.revPerm_apply]
  linear_combination (sg ℝ ((ρ n).symm i) * y k.rev i.rev * sg ℝ ((ρ n).symm j) * x j.rev k.rev : ℂ) * this
theorem Th_uni {x : Matrix (Fin (n + n)) (Fin (n + n)) ℂ} (h : Uni x) : Uni (Th x) := fun i j l => by
  rw [Th, of_apply, h _ _ (Fin.rev_le_rev.2 l)]
  by_cases e : i = j
  · subst e; simp only [sg2, one_apply_eq]; simp
  · rw [one_apply_ne e, one_apply_ne (Fin.rev_injective.ne (Ne.symm e)), mul_zero]
theorem uni_mul {N : ℕ} {x y : Matrix (Fin N) (Fin N) ℂ} (h : Uni x) (h' : Uni y) : Uni (x * y) :=
  UniT.mul (u := GeneralLinearGroup.mkOfDetNeZero x (det_uni h)) (u' := GeneralLinearGroup.mkOfDetNeZero y (det_uni h')) h h'
theorem sympl {u s u' : Matrix (Fin (n + n)) (Fin (n + n)) ℂ} (h : Uni u) (hs : Anti s) (h' : Uni u')
    (e : Th (u * s * u') * (u * s * u') = 1) : Th u * u = 1 ∧ Th u' * u' = 1 := by
  have t : Anti (Th s) := fun i j l => by rw [Th, of_apply, hs _ _ fun c => l (by rw [c, Fin.rev_rev]), mul_zero]
  have e1 : Th u * u * s * (u' * Th u') * Th s = 1 := by
    rw [Th_mul, Th_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc, mul_eq_one_comm] at e
    simpa only [Matrix.mul_assoc] using e
  have d : (Th s).det ≠ 0 := right_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det e1).trans det_one))
  have a : Anti (Th u * u * s * (u' * Th u')) := fun i j l => by
    have := congrFun (congrFun e1 i) j.rev
    rw [mul_apply, Finset.sum_eq_single j (fun k _ c => by
      rw [t k _ fun z => c (Fin.rev_injective z).symm, mul_zero]) (by simp),
      one_apply_ne fun z => l (by rw [z, Fin.rev_rev])] at this
    exact (mul_eq_zero.1 this).resolve_right (anti_ne t d j)
  have := bigCell_unipotent_unique₂ (uni_mul (Th_uni h) h) (uni_mul h' (Th_uni h')) (v := 1) (v' := 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hs a
    (by simp) (left_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det e1).trans det_one)))
  exact ⟨this.1, mul_eq_one_comm.1 this.2⟩
theorem lift {u : W → Matrix (Fin (n + n)) (Fin (n + n)) ℂ} (re : ∀ w, u w = (u w).map conj) (h : ∀ w, Th (u w) * u w = 1) :
    ∃ a, ∀ w, symplecticMatrixComponent w ((spL W n).r a) = u w := by
  let a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n := fun w => of fun i j => (u w (ρ n i) (ρ n j)).re
  have e : ∀ w, symplecticMatrixComponent w a = u w := fun w => Matrix.ext fun i j => by
    simpa [rho_ap, a] using Complex.conj_eq_iff_re.1 (congrFun (congrFun (re w) i) j).symm
  exact ⟨fun w => ⟨a w, mem_Sp_of_th_mul_eq_one (rho_inj (a := (fun w => th (a w)) * a) (b := 1) (by
    rw [map_mul, rho_th, e, h, map_one]))⟩, e⟩
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer IntertwinerWhittakerLemmas RealWhittakerUniqueness AdelicSymplecticBasics
open SymplecticTransfer.G1 (sg symplectic_inv_apply)
open GelfandKazhdan (ρ ρ_l ρ_r ρ_swap ρ_lt borelWeight_swap)
variable {W : Type} [Fintype W] {n : ℕ}
def Y0 (n : ℕ) : Mat n ℝ := fromBlocks (of fun i j => if (i : ℕ) = j + 1 then 1 else 0) 0
  (of fun i j => if (j : ℕ) + 1 = n ∧ (i : ℕ) + 1 = n then 1 else 0) (of fun i j => if (j : ℕ) = i + 1 then -1 else 0)
theorem th_Y0₂ : th (Y0 n) = -Y0 n := Matrix.ext fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp [th, Y0, sg, and_comm] <;> split_ifs <;> simp
theorem Y0_ne_zero_iff (a b) : Y0 n a b ≠ 0 ↔ (ρ n a : ℕ) = ρ n b + 1 := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;> simp [Y0, ρ_l, ρ_r] <;> omega
theorem ee_mul_Y0_swap_mul_ee (a b) : ee a * Y0 n b.swap a.swap * ee b = Y0 n a b := by
  rcases a with a | a <;> rcases b with b | b <;> simp [Y0, ee, and_comm] <;> split_ifs with h
  · simp [h, pow_succ, ← mul_pow]
  · rfl
  · rw [show (a : ℕ) = b by omega, ← mul_pow]; simp
  · rfl
  · simp [h, pow_succ, ← mul_pow]
  · rfl
theorem uni_iff {w : W} {a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n} : Uni (symplecticMatrixComponent w a) ↔ Rad (wtB n) (a w) := by
  refine ((ρ n).forall_congr_right.symm).trans (forall_congr' fun i => ((ρ n).forall_congr_right.symm).trans
    (forall_congr' fun j => imp_congr (by rw [← not_lt, ρ_lt, not_lt]) ?_))
  rw [rho_ap, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Complex.ofReal_inj, one_apply, one_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]; split_ifs <;> simp
variable (n) in
def spM (α : W → ℝ) (hα : ∀ w, α w ≠ 0) : QuasiSplitMatrixData (spL W n) W (n + n) where
  ρ := symplecticMatrixComponent
  inj a h := funext fun w => rho_inj (b := 0) ((h w).trans (map_zero _).symm)
  graph := graph
  cl := by
    refine (IsClosedEmbedding.piMap fun _ => isClosedEmbedding_symplectic_val).isClosedMap _ ?_
    simp only [Uni, ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (((symplecticMatrixComponent w).toLinearMap.continuous_of_finiteDimensional.comp (spL W n).emb.continuous).matrix_elem i j)
        continuous_const
  star X h := ⟨fun w => (X w)ᵀ, mem_g.2 fun w => Matrix.ext fun a b => by
    have := congrFun (congrFun (mem_g.1 h w) b) a
    simpa [th, mul_comm] using this, fun w => by ext i j; simp [rho_ap]⟩
  up X h := ⟨fun w => of fun a b => if ρ n a < ρ n b then X w a b else 0, mem_g.2 fun w => Matrix.ext fun a b => by
    have := congrFun (congrFun (mem_g.1 h w) a) b
    simp only [th, of_apply, Matrix.neg_apply, ρ_swap, Fin.rev_lt_rev] at this ⊢
    split_ifs <;> simp [this], fun w i j => by by_cases h : i < j <;> simp [rho_ap, h]⟩
  H := ⟨fun _ => diagonal fun a => (wtB n a : ℝ), mem_g.2 fun w => Matrix.ext fun a b => by
    by_cases e : a = b
    · subst e; simp [th, sg2, borelWeight_swap]
    · rw [th, of_apply, Matrix.neg_apply, diagonal_apply_ne _ e, diagonal_apply_ne _ fun c => e (by
        simpa using (congrArg Sum.swap c).symm)]; simp⟩
  d _ i := wtB n ((ρ n).symm i)
  anti _ i j h := Int.cast_lt.2 (ρ_lt.1 (by simpa using h))
  ρH w := by ext i j; by_cases h : i = j <;> simp [rho_ap, h]
  Y := ⟨fun w => (Real.pi * α w) • Y0 n, mem_g.2 fun w => (thL.map_smul _ _).trans (by
    rw [show thL (Y0 n) = _ from th_Y0₂, smul_neg])⟩
  ρY w i j := by
    have := Y0_ne_zero_iff ((ρ n).symm i) ((ρ n).symm j)
    simpa [rho_ap, hα w] using this
  τ := { toFun := fun a w => cc (th (a w))
         map_add' := fun a b => funext fun w => Matrix.ext fun i j => by simp [cc_th]; ring
         map_smul' := fun c a => funext fun w => Matrix.ext fun i j => by simp [cc_th]; ring }
  e _ i := ee ((ρ n).symm i)
  e0 _ i := Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul_eq_one (ee2 _))
  sign_rev _ i := by rw [← sw, indexFunction_swap]
  ρτ w a i j := by
    have := congrArg Complex.ofReal (ee2 ((ρ n).symm j))
    push_cast at this
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left this, rho_ap, rho_ap, ← sw, ← sw]
    exact_mod_cast cc_th _ _ _
  τg X h := mem_g.2 fun w => by
    show th (cc (th (X w))) = -cc (th (X w))
    rw [th_cc, th_th, mem_g.1 h w]; simp [cc]
  τG g := ⟨fun w => ⟨cc (th (g w).val), mem_Sp_of_th_mul_eq_one (by
    rw [th_cc, th_th, cc_mul, th_inv, show (g w).val * ((g w)⁻¹).val = 1 from congrArg Subtype.val (mul_inv_cancel (g w)),
      cc, Matrix.mul_one, dd2])⟩, rfl⟩
  τY := funext fun w => Matrix.ext fun a b => (cc_th _ a b).trans (by
    show _ * ((Real.pi * α w) * _) * _ = (Real.pi * α w) * _
    rw [← ee_mul_Y0_swap_mul_ee a b]; ring)
  big g u s u' h := by
    have c : ∀ {x : Matrix (Fin (n + n)) (Fin (n + n)) ℂ}, Uni x → Uni (x.map conj) := fun h i j l => by
      rw [Matrix.map_apply, h i j l, one_apply]; split_ifs <;> simp
    have o : ∀ w, Th (u w * s w * u' w) * (u w * s w * u' w) = 1 := fun w => by
      rw [← (h w).2.2.2, ← rho_th, ← map_mul, ← map_one (symplecticMatrixComponent w)]
      congr 1; funext w
      exact (congrArg (· * _) (th_inv (g w))).trans (congrArg Subtype.val (inv_mul_cancel (g w)))
    have k := fun w => let ⟨a, b, c', d⟩ := h w
      bigCell_unipotent_unique₂ a c' (c a) (c c') b (t := (s w).map conj) (fun i j l => by rw [Matrix.map_apply, b i j l, map_zero]) (by
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← d]; ext i j; simp [rho_ap])
        (right_ne_zero_of_mul_eq_one ((det_mul _ _).symm.trans ((congrArg det (o w)).trans det_one)))
    have y := fun w => sympl (h w).1 (h w).2.1 (h w).2.2.1 (o w)
    exact ⟨lift (fun w => (k w).1) fun w => (y w).1, lift (fun w => (k w).2) fun w => (y w).2⟩
variable {α : W → ℝ} {hα : ∀ w, α w ≠ 0} {u : LocalHarmonicAnalysis.SymplecticRealProduct W n}
theorem unitriangular_iff_mem_unipotentRadicalSp : (spM n α hα).InUnipotentRadical u ↔ ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ := forall_congr' fun w => (uni_iff (w := w) (a := (spL W n).r u)).trans mem_unipotentRadicalSp.symm
theorem argN_eq_sum (h : ℝ) (x : Sp n ℝ) : genericCharacterArg h x = (∑ i : Fin n, ∑ j : Fin n,
    if (j : ℕ) = i + 1 then x.val (.inl i) (.inl j) else 0) + (∑ i : Fin n, ∑ j : Fin n,
      if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 = n then x.val (.inl i) (.inr j) else 0) * h := by
  simp only [genericCharacterArg, superdiagonalSum_fin, dotProduct, vecMul, SymplecticTransfer.eA, Finset.sum_mul, toBlocks₁₁, toBlocks₁₂, of_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all
theorem tr_Y {x : Sp n ℝ} (h : x ∈ unipotentRadicalSp (wtB n) ℝ) : (x.val * Y0 n).trace = 2 * genericCharacterArg 2⁻¹ x := by
  have := genericCharacterArg_inv 0 h
  simp only [argN_eq_sum, mul_zero, add_zero, symplectic_inv_apply, sg, Sum.elim_inl, one_mul, Sum.swap_inl] at this
  rw [Finset.sum_comm] at this
  simp only [argN_eq_sum, trace, diag_apply, mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib, Y0, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_const_zero, mul_neg]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) = j + 1 then -x.val (.inr i) (.inr j) else 0) =
    -∑ i : Fin n, ∑ j : Fin n, if (i : ℕ) = j + 1 then x.val (.inr i) (.inr j) else 0 by
      simp only [← Finset.sum_neg_distrib, neg_ite, neg_zero], this]
  ring
theorem chi_eq (h : ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) : (spM n α hα).χ u = symplecticGenericCharacter α u := by
  rw [QuasiSplitMatrixData.χ, QuasiSplitMatrixData.B, symplecticGenericCharacter, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  have : ∀ a : IntertwinerWhittakerLemmas.SymplecticProductMatrixAlgebra W n, (symplecticMatrixComponent w a).trace = ((a w).trace : ℝ) := fun a => by
    simp only [trace, diag_apply, rho_ap, Complex.ofReal_sum]
    exact (ρ n).symm.sum_comp fun i => (a w i i : ℂ)
  show _ * ((symplecticMatrixComponent w (fun w => (Real.pi * α w) • Y0 n) * symplecticMatrixComponent w (fun w => (u w).val)).trace.re : ℂ) = _
  rw [← map_mul, this, Complex.ofReal_re]
  show _ * ((((Real.pi * α w) • Y0 n * (u w).val).trace : ℝ) : ℂ) = _
  rw [Matrix.smul_mul, trace_smul, trace_mul_comm, tr_Y (h w), smul_eq_mul]
  push_cast; ring
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
open SymplecticTransfer NumberField AdelicSymplecticBasics EisensteinContinuation.N GlobalFlathSymplectic
open IntertwinerWhittakerLemmas hiding hasProportionalFunctionals_whittakerFunctional exists_whittakerFunctional_semilocal_proportional exists_whittakerFunctional_archimedean_proportional
def RealSymplecticWhittakerUnique : Prop := ∀ (W : Type) [Fintype W] (n : ℕ) (α : W → ℝ), (∀ w, α w ≠ 0) → ∀ (E : URep (LocalHarmonicAnalysis.SymplecticRealProduct W n)) (Λ Λ'),
  IsWhittakerFunctionalForm (fun u => ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) (symplecticGenericCharacter α) E Λ → IsWhittakerFunctionalForm (fun u => ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) (symplecticGenericCharacter α) E Λ' →
  ∀ a0 x0, (spL W n).Test a0 → Λ (fun g => a0 ((spL W n).r g)) x0 ≠ 0 → ∃ c : ℂ, ∀ a, (spL W n).Test a →
    ∀ x, Λ' (fun g => a ((spL W n).r g)) x = c * Λ (fun g => a ((spL W n).r g)) x
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {n : ℕ} {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ σ' : Submodule ℂ (GA F S0 n → ℂ)}
variable (S0 n) in
def eS : (Fin 0 → Multiplicative ℝ) × GA F S0 n ≃ₜ* ArchimedeanSymplecticGroup F n × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) where
  toFun z := (z.2.1.1, z.2.1.2, z.2.2)
  invFun z := (1, (z.1, z.2.1), z.2.2)
  left_inv z := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv z := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable (S0 n) in
def pS : ArchimedeanSymplecticGroup F n × (GS F S0 n × FiniteAdelicSymplecticGroup F S0 n) →* GA F S0 n where
  toFun z := ((z.1, z.2.1), z.2.2)
  map_one' := rfl
  map_mul' _ _ := rfl
theorem exS (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) : ∃ W, WhittakerFunctionalData₂ m.fd (eS S0 n) (pS S0 n) W (· ∈ adelicUnipotentRadicalSp S0 (wtB n)) (fun u => (ψ.N u)⁻¹) ∧
    ∀ g φ, W ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = Wφ ψ m φ.1 g := by
  let w : C2S (ΓG S0 n) m.μ m.D ∅ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => Wφ ψ m φ.1 1
      map_add' := fun a b => WhittakerL2Bounds.W_add ψ m a.2.1 b.2.1 1
      map_smul' := fun c a => WhittakerL2Bounds.W_smul ψ m c 1 }
  obtain ⟨l, hl⟩ := (ambientHilbertEmbedding m.fd).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (EisensteinContinuation.N.hilbertEmbedding_injective _ m.fd))
  have e : ∀ φ, (w ∘ₗ l) (ambientHilbertEmbedding m.fd φ) = Wφ ψ m φ.1 1 := fun φ => congrArg w (LinearMap.congr_fun hl φ)
  have e' : ∀ g φ, (w ∘ₗ l) ((πB m.fd).ρ g (ambientHilbertEmbedding m.fd φ)) = Wφ ψ m φ.1 g := fun g φ =>
    (congrArg _ (π0_j _ m.fd g φ)).trans ((e _).trans (by simp only [Wφ, mul_one]; rfl))
  refine ⟨w ∘ₗ l, ⟨fun _ => ΓG_inter, fun _ => rfl, LGrp.prod lgS lgf, ?_, fun u hu φ => by
    rw [e', e, ← WhittakerL2Bounds.W_left ψ m (WhittakerFunctionals.inMeas_of m (inVol hn m)) φ.2.2.1 hu, mul_one]⟩, e'⟩
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  refine ⟨_, hK.image continuous_subtype_val, fun φ C h => ?_⟩
  rw [e]
  exact WhittakerL2Bounds.W_le ψ m fun u hu => by rw [mul_one]; exact h _ ⟨u, hE hu, rfl⟩
variable {E : URep (ArchimedeanSymplecticGroup F n)}
theorem lam (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) :
    ∃ Λ, IsWhittakerFunctionalForm (fun u => ∀ w, u w ∈ unipotentRadicalSp (wtB n) ℝ) (symplecticGenericCharacter (-ψ.α)) E Λ ∧ ∀ x, E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x → ∀ a : ArchimedeanSymplecticGroup F n → ℂ, Cc a →
      ∫ g, a g • E.ρ g x ∂(Measure.pi fun _ => Measure.haar) = x → ∀ g,
      Λ (fun y => a (g⁻¹ * y)) x = W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) := by
  let ν : Measure (ArchimedeanSymplecticGroup F n) := Measure.pi fun _ => Measure.haar
  obtain ⟨W, S, hW⟩ := exS (m := m) hn ψ
  obtain ⟨T, t1, t2⟩ := exists_intertwiner_automorphicHilbertSpace hσ
  have q : ∀ g x, (T.comp ι.1) (E.ρ g x) = (πB m.fd).ρ (pS S0 n (g, 1)) ((T.comp ι.1) x) := fun g x =>
    (congrArg T (ι.2.1 g x)).trans (t2 _ _)
  refine ⟨_, S.wf ν (T.comp ι.1) q (ι.2.2.mono fun k h x => (t2 _ _).symm.trans (congrArg T (h x)))
    fun u hu => ⟨mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨hu, fun _ => one_mem _, one_mem _⟩, unipotentCharacter_archimedean_inv ψ u⟩, fun x hx a ha e g => ?_⟩
  obtain ⟨φ, r⟩ := kf_rep hn hσ ι hx
  obtain ⟨h, r'⟩ := t1 φ
  have : opG ν (pS S0 n) (πB m.fd) a ((T.comp ι.1) x) = (T.comp ι.1) x := by
    refine Eq.trans ?_ (((T.comp ι.1).integral_comp_comm (μ := ν) (φ := fun g => a g • E.ρ g x)
      ((ha.1.smul (E.cont x)).integrable_of_hasCompactSupport ha.2.smul_right)).trans (congrArg _ e))
    exact integral_congr_ae (.of_forall fun g => ((map_smul _ _ _).trans (congrArg _ (q g x))).symm)
  refine (congrArg W ((op_l ν (πB m.fd) a g _ (S.int ν _ ha _)).trans (congrArg _ this))).trans ?_
  rw [show W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) = _ from r ▸ whittakerFunctional_translate_cuspEmbedding hσ ψ φ (archimedeanInclusionSp g)]
  exact (congrArg (fun v => W ((πB m.fd).ρ _ v)) ((congrArg T r.symm).trans r')).trans (hW _ _)
theorem exists_W0_jI_eq_const_mul (hJ : RealSymplecticWhittakerUnique) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ')
    (ι : JSp E (ur (piS hσ)) archimedeanInclusionSp nonarchimedeanInclusionSp) (ι' : JSp E (ur (piS hσ')) archimedeanInclusionSp nonarchimedeanInclusionSp) {x0 g0} (k0 : E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x0)
    (n0 : W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g0) (ι.1 x0)) ≠ 0) : ∃ c : ℂ, ∀ x, E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x → ∀ g,
      W0 hσ' ψ ((ur (piS hσ')).ρ (archimedeanInclusionSp g) (ι'.1 x)) = c * W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) := by
  obtain ⟨Λ, w, h⟩ := lam hn ψ hσ ι
  obtain ⟨Λ', w', h'⟩ := lam hn ψ hσ' ι'
  have k : ∀ x, E.IsKFiniteVector (ArchimedeanCompactSetSp F n) x → ∀ g, ∃ b, (spL _ n).Test b ∧
      Λ (fun y => b ((spL _ n).r y)) x = W0 hσ ψ ((ur (piS hσ)).ρ (archimedeanInclusionSp g) (ι.1 x)) ∧
      Λ' (fun y => b ((spL _ n).r y)) x = W0 hσ' ψ ((ur (piS hσ')).ρ (archimedeanInclusionSp g) (ι'.1 x)) := fun x hx g => by
    obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := fixed_symplectic_real_pi _ n (Measure.pi fun _ => Measure.haar) inferInstance E Unit
      (fun _ => x) (fun _ => hx) _ univ_mem
    obtain rfl : α = _ := funext a2
    have t : (spL _ n).Test (a ∘ eA.symm) := ⟨a1.comp contDiff_eA_variant, a3⟩
    refine ⟨fun M => (a ∘ eA.symm) ((spL _ n).r g⁻¹ * M), ⟨t.1.comp (contDiff_const.mul contDiff_id), by
      simpa only [← map_mul] using! t.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩, ?_⟩
    simp only [← map_mul]
    exact ⟨h x hx _ ⟨t.cont, t.2⟩ (a4 ()) g, h' x hx _ ⟨t.cont, t.2⟩ (a4 ()) g⟩
  obtain ⟨b0, t0, e0, -⟩ := k x0 k0 g0
  obtain ⟨c, hc⟩ := hJ _ n _ (fun w => neg_ne_zero.2 (ψ.neR w)) E Λ Λ' w w' b0 x0 t0 (e0 ▸ n0)
  refine ⟨c, fun x hx g => ?_⟩
  obtain ⟨b, t, e, e'⟩ := k x hx g
  rw [← e, ← e', hc b t]
section
variable {E : URep (SAdicSymplecticGroup F S0 n)} {E1 : URep (ArchimedeanSymplecticGroup F n)}
theorem pairP_W0_of_whittakerUnique (hJ : RealSymplecticWhittakerUnique) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ') :
    HasProportionalFunctionals archimedeanInclusionSp nonarchimedeanInclusionSp {x : E1.E | E1.IsKFiniteVector (ArchimedeanCompactSetSp F n) x} (W0 hσ ψ) (W0 hσ' ψ) := fun ι ι' x0 k0 g0 => exists_W0_jI_eq_const_mul hJ hn ψ hσ hσ' ι ι' k0
theorem exists_W0_jR_eq_const_mul (hJ : RealSymplecticWhittakerUnique) (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (hσ : IsCusp m σ) (hσ' : IsCusp m σ')
    (hE : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp ≠ ⊥) (j : JSp E (ur (piS hσ)) jR finiteAdelicInclusionSp) {u0 g0} (k0 : E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u0)
    (n0 : W0 hσ ψ ((ur (piS hσ)).ρ (jR g0) (j.1 u0)) ≠ 0) (j' : JSp E (ur (piS hσ')) jR finiteAdelicInclusionSp) :
    ∃ d : ℂ, ∀ u, E.IsKFiniteVector (WhittakerFunctionals.SemilocalMaximalCompact S0 n) u → ∀ g,
      W0 hσ' ψ ((ur (piS hσ')).ρ (jR g) (j'.1 u)) = d * W0 hσ ψ ((ur (piS hσ)).ρ (jR g) (j.1 u)) := by
  obtain ⟨E1, ip, P⟩ := exK (compactApproximateIdentity₂ hn hσ) hE
  obtain ⟨d, hd⟩ := exists_proportional_on_sumOfIntertwinerImages cp (isLeftUnipotentEquivariant_whittakerFunctional hn ψ hσ) (isLeftUnipotentEquivariant_whittakerFunctional hn ψ hσ') (pairP_W0_of_whittakerUnique hJ hn ψ hσ hσ) (pairP_W0_of_whittakerUnique hJ hn ψ hσ hσ')
    (hasUniqueEquivariantFunctional_of_admissible ψ P.adm P.irr ⟨ip, P.pd.1, P.pd.2, P.inv⟩) j (isSumOfIntertwinerImages_of_semilocal_kFinite P k0) n0 j'
  exact ⟨d, fun u hu => hd u (isSumOfIntertwinerImages_of_semilocal_kFinite P hu)⟩
end
omit [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] in
theorem real_whittaker_of_unique {κ} (hJ : RealSymplecticWhittakerUnique) (hn : 1 ≤ n) {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} (σ0 : Sigma0 F S0 n κ)
    (I : InputsAB ψ m) : WhittakerUniquenessSemilocal ψ m σ0 := by
  classical
  intro σ 𝒲 h1 h2
  refine ⟨fun σ' h1' WR ⟨φ', p1, p2, h', e⟩ => ?_, whittakerFactorisation_symplectic hn ψ m σ0 σ 𝒲 h1 h2⟩
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd (inVol hn m)
  obtain ⟨E, hE⟩ := (exR hn h1.1).1
  obtain ⟨E', hE'⟩ := (exR hn h1'.1).1
  have hE2 := hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_forall_factor_hom_ne_bot pG surjective_pG (LocalRepresentationFamily σ0) E E' (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h1 hE) (factor_hom_ne_bot_of_multiplicitySpace_ne_bot h1' hE')) (hom_ne_bot_of_multiplicitySpace_ne_bot hE')
  obtain ⟨φ0, q1, q2, g0, h0, q3⟩ := ex_kf σ0 hn I h1.1 h1.2.1
  obtain ⟨N, j, u, r1, r2⟩ := whittaker_eq_sum_whittakerFunctional_kFinite hn ψ h1.1 (hom_ne_bot_of_multiplicitySpace_ne_bot hE) q1 q2 h0
  rw [r2] at q3
  obtain ⟨a, -, na⟩ := Finset.exists_ne_zero_of_sum_ne_zero q3
  obtain ⟨N', j', u', s1, s2⟩ := whittaker_eq_sum_whittakerFunctional_kFinite hn ψ h1'.1 hE2 p1 p2 h'
  choose d hd using fun b => exists_W0_jR_eq_const_mul hJ hn ψ h1.1 h1'.1 hE (j a) (r1 a) na (j' b)
  have ks := isKFiniteAndSmooth_sum h1.1 _ fun b => isKFiniteAndSmooth_smul h1.1 (d b) (isKFiniteAndSmooth_intertwiner_apply h1.1 (j a) (s1 b))
  obtain ⟨φ, eφ, -⟩ := ks.smooth hn h1.1
  refine ⟨φ.1, φ.2, (isKFiniteAndSmooth_cuspEmbedding_iff h1.1 φ).1 (eφ ▸ ks), 1, e.trans (funext fun g => ?_)⟩
  refine (s2 g).trans (Eq.trans ?_ (whittakerFunctional_translate_cuspEmbedding h1.1 ψ φ (jR g)))
  rw [eφ]
  exact (Finset.sum_congr rfl fun b _ => hd b _ (s1 b) g).trans (functional_translate_sum_smul (π := ur (piS h1.1)) d (fun b => (j a).1 (u' b)) _).symm
end LocalHarmonicAnalysis.StrongMultiplicityOne₂.X
end
end
section
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer IntertwinerWhittakerLemmas AdelicSymplecticBasics
def MatrixDatumUniqueness : Prop := ∀ (G A : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] (L : LG G A) (W : Type) [Fintype W] (n : ℕ) (M : RealWhittakerUniqueness.QuasiSplitMatrixData L W n) (μ : Measure G)
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (E : URep G) (P P' : (G → ℂ) →ₗ[ℂ] E.E), RealWhittakerUniqueness.IsBoundedIntertwiner P → RealWhittakerUniqueness.IsBoundedIntertwiner P' →
  (∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P (fun g => a (u * g)) = M.χ u • P a) →
  (∀ a, RealWhittakerUniqueness.IsContinuousCompactSupport₂ a → ∀ u, M.InUnipotentRadical u → P' (fun g => a (u * g)) = M.χ u • P' a) → (∃ a ∈ RealWhittakerUniqueness.SmoothTestFunctions L, P a ≠ 0) →
  ∃ c : ℂ, ∀ a ∈ RealWhittakerUniqueness.SmoothTestFunctions L, P' a = c • P a
theorem bridge (U : MatrixDatumUniqueness) {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {L : LG G A} {W : Type} [Fintype W] {n : ℕ} (M : RealWhittakerUniqueness.QuasiSplitMatrixData L W n) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {N : G → Prop} {χ : G → ℂ}
    (h : ∀ u, M.InUnipotentRadical u → N u⁻¹ ∧ conj (χ u⁻¹) = M.χ u) (E : URep G) (Λ Λ') (w : IsWhittakerFunctionalForm N χ E Λ) (w' : IsWhittakerFunctionalForm N χ E Λ')
    (a0 x0) (t0 : L.Test a0) (n0 : Λ (fun g => a0 (L.r g)) x0 ≠ 0) :
    ∃ c : ℂ, ∀ a, L.Test a → ∀ x, Λ' (fun g => a (L.r g)) x = c * Λ (fun g => a (L.r g)) x := by
  obtain ⟨P, p1, p2, p3⟩ := riesz w
  obtain ⟨P', p1', p2', p3'⟩ := riesz w'
  have t : ∀ a, L.Test a → (fun g => conj (a (L.r g))) ∈ RealWhittakerUniqueness.SmoothTestFunctions L := fun a t =>
    RealWhittakerUniqueness.comp_mem_smoothTestFunctions (a := fun M => conj (a M)) ⟨Complex.conjCLE.contDiff.comp t.1, (Cc.cj ⟨t.cont, t.2⟩).2⟩
  obtain ⟨c, hc⟩ := U G A L W n M μ E P P' p1 p1' (fun a ha u hu => (h u hu).2 ▸ p3 a ha u (h u hu).1)
    (fun a ha u hu => (h u hu).2 ▸ p3' a ha u (h u hu).1) ⟨_, t a0 t0, fun z => n0 (by
      simpa [z] using (p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a0 t0)) x0).symm)⟩
  refine ⟨conj c, fun a ta x => ?_⟩
  have := p2' _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta)) x
  rw [hc _ (t a ta), inner_smul_left, p2 _ (RealWhittakerUniqueness.isContinuousCompactSupport_of_smoothTest (t a ta))] at this
  simpa using this.symm
theorem du (U : MatrixDatumUniqueness) (W W' : Type) [Fintype W] [Fintype W'] (n : ℕ) : WhittakerFunctionalUniqueness₃ W W' n := by
  borelize (ArchimedeanGL₂ W W' n)
  have := isMulRightInvariant_archimedeanGL (Measure.haar : Measure (ArchimedeanGL₂ W W' n))
  exact bridge U (archimedeanGLMatrixData W W' n) Measure.haar fun u hu =>
    ⟨(matrixData_unitriangular_iff.1 hu).inv, (chi_inv (matrixData_unitriangular_iff.1 hu)).trans (chi_eq u).symm⟩
theorem realSymplecticWhittakerUnique_of_matrixDatum (U : MatrixDatumUniqueness) : X.RealSymplecticWhittakerUnique := fun W _ n α hα => by
  have : (Measure.haar : Measure (Sp n ℝ)).IsMulRightInvariant := WhittakerFunctionals.symplecticReal_haar_isMulRightInvariant _ inferInstance
  refine bridge U (X.spM n α hα) (Measure.pi fun _ => Measure.haar) fun u hu => ?_
  have h := X.unitriangular_iff_mem_unipotentRadicalSp.1 hu
  refine ⟨fun w => inv_mem (h w), ?_⟩
  rw [X.chi_eq h, symplecticGenericCharacter, symplecticGenericCharacter, map_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← Complex.exp_conj, Pi.inv_apply, genericCharacterArg_inv _ (h w)]
  simp [map_ofNat]
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
