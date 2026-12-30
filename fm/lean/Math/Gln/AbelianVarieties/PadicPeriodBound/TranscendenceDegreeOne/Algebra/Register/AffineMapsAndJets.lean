import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.AlgebraMaps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ReadingAtLargePrimes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Lg BoxFamily MumfordTateTateForms.AW
open scoped TensorProduct
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {r : ℕ} {σ : Type} [Fintype σ] {e e' : c.Fm σ} {f f' : ℕ → σ → NameSampleSpace → ℤ}
theorem grid {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {ι ν : ExponentialSizeIndexSets c.b} (a : IsSmallAgainst c.UU (fun j => card (V j)) c.τ) {d : ℕ → ℕ} {i : ℕ}
    (b : ∀ᶠ j in c.UU, d j * c.τ j < c.Q j ^ i) (θ : Mat (fun j => MvPolynomial (V j) (c.F.L j)) ι ι) (D : ∀ j y z u, (θ j y z).degreeOf u ≤ d j) {y : c.K.S.X ι}
    (h : ∀ z : ∀ j, V j → ℕ, (∀ᶠ j in c.UU, ∀ u, z j u < c.Q j ^ i) → IsQuasiIsomorphism₂ (fun j => (θ j).map (aeval fun u => (z j u : c.F.L j))) →
      c.K.S.op (fun j => (θ j).map (aeval fun u => (z j u : c.F.L j))) y = y)
    (ψ : ∀ j, JetModuleSystems.PolynomialModuleStructure (V j) (c.F.L j) (ν.ι j)) {t : Mat c.F.L (ι.mul ν) (ι.mul ν)} (q : IsQuasiIsomorphism₂ t) (e : ∀ᶠ j in c.UU, t j = atM (ψ j) (θ j)) :
    c.K.S.op t (c.K.S.cp 1 y) = c.K.S.cp 1 y := by
  let B : BoxFamily c.b V := c.ofEventuallyLtPow (fun j => d j * c.τ j) i (a.lt.mono fun _ => le_of_lt) b
  let ψ' : ∀ j, JetModuleSystems.PolynomialModuleStructure (V j) (c.F.L j) (B.ix.ι j) := fun j => (diagonalAlgHom _).comp (aeval fun u s => ((s u : ℕ) : c.F.L j))
  have p : ∀ j P, ψ' j P = diagonal fun s => aeval (fun u => ((s u : ℕ) : c.F.L j)) P := fun j P => congrArg diagonal (funext fun s =>
    (DFunLike.congr_fun (comp_aeval (fun u (s : B.ix.ι j) => ((s u : ℕ) : c.F.L j)) (Pi.evalAlgHom _ _ s)) P))
  have L := moduleSystemLawsStatement_holds _ _ _ c.g.m.ms
  have P := piecesStatement_holds _ _ _ c.g.m.ms
  obtain ⟨s, -, g⟩ := (module_systems_all_laws_hold _ _ _ c.g.m.ms).gen (ν' := B.ix) (fun j _ => d j) ψ ψ' θ (fun _ => 1) t (fun _ => 1)
    (blockDiagonalFamily fun j (s : B.ix.ι j) => (θ j).map (aeval fun u => ((s u : ℕ) : c.F.L j))) (fun _ => 1) (e.mono fun j e => ⟨fun y u => ⟨fun z => D j y z u, fun z => by
      rw [one_apply]; split_ifs <;> simp⟩, e, (atM_one _).symm, Matrix.ext fun y z => by simp only [atM, p, blockDiagonal_apply, diagonal_apply, Matrix.map_apply], (atM_one _).symm⟩)
    ⟨fun j _ => d j * c.τ j + 1 - d j, 1, fun _ _ _ => 1, squeeze_zero' (c.τ_pos.mono fun j _ => div_nonneg (sub_nonneg.2 (by
      simp only [B, ofEventuallyLtPow, card_pi, card_fin, Pi.one_apply, mul_one]; exact_mod_cast Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _)) (B.ix.pos j).le) (c.τ_pos.mono fun j o => by
        have l : d j ≤ d j * c.τ j + 1 := (Nat.le_mul_of_pos_right _ o).trans (Nat.le_succ _)
        have N : (0 : ℝ) < (d j * c.τ j + 1 : ℕ) := by positivity
        have := one_add_mul_le_pow (a := -((d j : ℝ) / (d j * c.τ j + 1 : ℕ))) (by linarith [(div_le_one N).2 (Nat.cast_le.2 l)]) (card (V j))
        simp only [B, ofEventuallyLtPow, card_pi, card_fin, Pi.one_apply, mul_one, Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_pow, Nat.cast_sub l]
        rw [sub_div, div_self (pow_pos N _).ne', ← div_pow, sub_div, div_self N.ne', sub_eq_add_neg 1 (_ / _)]
        linarith) (sum_lim a (e := d) (.of_forall fun _ => le_rfl)), ExponentialSizeIndexSets.Lil.zero.abs_le (c.τ_pos.mono fun j o => by
      have l : d j * c.τ j + 1 - d j + d j = d j * c.τ j + 1 := Nat.sub_add_cancel ((Nat.le_mul_of_pos_right _ o).trans (Nat.le_succ _))
      have u := rank_of_isUnit _ (isUnit_boxValueMatrix_zero (K := c.F.L j) (B.n j) fun _ _ p _ => Nat.cast_ne_zero.2 p.ne')
      have z : cyc Unit (B.n j) (ψ' j) (fun _ (_ : Fin 1) => 1) = (BoxValueMatrix (B.n j) 0).submatrix (Equiv.uniqueProd _ Unit) ((Equiv.prodUnique _ _).trans (Equiv.uniqueProd _ Unit)) := by
        ext; simp [cyc, p, BoxValueMatrix, aeval_monomial, Finsupp.prod_fintype, mul_apply, diagonal_apply]
      rw [show ((fun _ => d j * c.τ j + 1 - d j) + fun _ => d j : V j → ℕ) = B.n j from funext fun _ => l]
      change |(((∏ _v : V j, (d j * c.τ j + 1 - d j + d j)) * 1 : ℕ) : ℝ) - (Matrix.rank (cyc Unit (B.n j) (ψ' j) fun _ (_ : Fin 1) => 1) : ℝ)| ≤ _
      rw [l, z, rank_submatrix, u]; simp [B, ofEventuallyLtPow])⟩ q .one
  have := (g y y).trans ((congrArg _ (L.op_one _)).trans_le ((P.le _ _ _ _ 0 (P.op _ _ _ (P.cp 1 y) s) (P.cp 1 y)).1 (((L.qi_bd _).1 s).mono fun z s => ?_)))
  · exact (dist_le_zero.1 this).trans (L.op_one _)
  have o := L.rename_one₂ (ι := ι) (fun _ => 1) (.of_forall fun _ => rfl) y
  exact dist_le_zero.2 (((congrArg _ o).trans (h (fun j u => z j u) (b.mono fun j b u => (z j u).2.trans_le b) s)).trans o.symm)
theorem Sm'.fs (s : c.Sm' e f) : ∃ 𝓘, ∀ α, c.StarredFamilyCondition 𝓘 (f · α) := by
  obtain ⟨b, I, h⟩ := s.1
  obtain ⟨𝓘, h⟩ := h.choice
  refine ⟨fun j => 𝓘 j ∪ Finset.univ.image fun s : c.Co j => nm (c.μ s.1 j) (c.nc j s), fun α => (h.and s.2).mono fun j h => ?_⟩
  have a := fun s : c.Co j => Finset.mem_union_right (𝓘 j) (Finset.mem_image_of_mem (fun s : c.Co j => nm (c.μ s.1 j) (c.nc j s)) (Finset.mem_univ s))
  refine ⟨fun ω ω' z => sub_left_inj.1 ((h.1.1 α fun u p => z u (Finset.mem_union_left _ p)).trans (congrArg (f j α ω' - ·) ?_)), (h.2.2 α).2, a⟩
  exact (lin_dep (𝓘 := fun _ => _) a _ z).symm
theorem le_τ : IsSmallAgainst c.UU (fun j => card (c.LevelRowIndex j)) c.τ := by simpa using (c.J_τ' 1).const (card ℛ)
variable (h : c.WindowInRange v)
include h
theorem Sm'.bw (s : c.Sm' e f) (α) {u : ∀ j, (WindowMonomialIndex v).ι j → c.LevelEntryIndex j → ℤ} (b : ∀ j s y, |u j s y| ≤ c.wt (fun j => (v j).p.1) j) : VectorDataBound (ι := WindowMonomialIndex v) l fun j s => rw₀ (e j α) (u j s) := by
  filter_upwards [lin_bd, s.2, le_τ.lt, h.wt, h.wt_lt 1, c.Q_top.eventually_gt_atTop 0] with j a s t w w' o z ω
  refine a _ ω fun y => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y' _ => (abs_mul _ _).trans_le
    (mul_le_mul ((s.2 α).1 y') (b j z _) (abs_nonneg _) (by positivity))).trans ?_)
  rw [w.1, ← w.2, pow_one] at w'
  rw [nsmul_eq_mul, mul_left_comm, mul_comm (Finset.card _ : ℤ)]
  exact_mod_cast (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ t.le).trans w'.le)).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right o (by first | omega | (have := c.lam_ge; omega))))
omit h in
theorem abs_auxEntry_le_weight (j s y) : |ur v r j s y| ≤ c.wt (fun j => (v j).p.1) j := by
  unfold ur; split_ifs
  exacts [by rw [Nat.abs_cast]; exact_mod_cast Nat.le_of_lt_succ (s.1 _).2, Nat.cast_nonneg (α := ℤ) _]
omit h in
theorem node_le (j s y) : |node v j s y| ≤ c.wt (fun j => (v j).p.1) j := by
  have := s.2
  rw [Fintype.sum_prod_type] at this
  have := (Finset.sum_le_sum fun (i : Fin (2 * k)) _ => (Nat.mul_le_mul_right _ (Nat.div_le_self (s.1 (y, i)) (pw v (2 * k - 1 - i) j))).trans_eq (mul_comm _ _)).trans
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans this)
  refine le_trans (le_of_eq ((congrArg abs ?_).trans (Nat.abs_cast _))) (Int.ofNat_le.2 this)
  unfold node MumfordTateTateForms.AW.node
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Nat.cast_mul, Nat.cast_pow]
variable (hr : r < 2 * k) (κ : c.Kit) (S : StarS κ) (H : c.AllK fun v _ _ r e f => PartsDef9 v r e f) (s : c.Sm' e f)
include hr S H s
theorem mvs {o : c.CommutativeCoefficients₂ c.K.K} (p : Prs v o) (q : IsQuasiIsomorphism₂ p.InducedMatrix₃) {w : σ → IntegerVectorData (WindowMonomialIndex v)} {i y} {V : σ → U.IndexedVariables (WindowMonomialIndex v)} (b : ∀ α, VectorDataBound i (w α)) (a : ∀ α, At (2 * k - 1 - r) (V α) (y α))
    (a' : ∀ α, Has (V α)) (E : ∀ᶠ j in c.UU, ∀ α, (V α j = fun s => c.lin j (w α j s) + f j α) ∧ ∀ u, ∃ t, (p j).r t = diagonal (fun s => (w α j s u : o.𝔞 j)) ∧
      (p j).r (((p j).ρ (γ _ hr (e j α) u) - t) ^ (c.Q j ^ (2 * k - 1 - r) * c.τ j ^ (c.C + 1))) = 0) :
    c.K.S.op p.InducedMatrix₃ (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (finsetBoxSum Finset.univ y) := by
  obtain ⟨-, h₀, ⟨y₀, a₀, e₀⟩, -⟩ := H v h σ r hr e f s
  obtain ⟨𝓘, F⟩ := s.fs
  simp only [form_eq] at h₀ a₀
  rw [← p.F_ev h, e₀, iso_map_finsetBoxSum (p.F_iso h q), iso_map_finsetBoxSum (c.K.S.cp_iso _)]
  exact congrArg _ (funext fun α => p.mv hr h (e · α) q κ (F α) (s.bw h α abs_auxEntry_le_weight) S (a₀ α) (h₀ α).1 (b α) ((a α).congr (E.mono fun _ E => (E α).1))
    (has_iff.2 ((has_iff.1 (a' α)).mono fun _ z => (z.and (U.ae_lev E)).mono fun _ z => by simpa only [(z.2 α).1] using z.1)) (E.mono fun _ E => (E α).2))
theorem aff' (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (b : ∀ j, σ → c.Co j → ℤ) (e' f') (s' : c.Sm' e' f') (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)))
    (N : ∀ᶠ j in c.UU, ∀ α, f' j α = f j α + c.lin j (b j α) ∧ ∀ y, (((fun y => (e j α y : o.𝔞 j)) ᵥ* fromCols (g j r).a (g j r).b) y -
      (Sum.elim (e' j α) (b j α) y : ℤ)) ^ (c.Q j ^ (2 * k - 1 - r) * c.D₁ j) = 0) :
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e' f') := by
  obtain ⟨-, h₀, ⟨y, a, e₀⟩, -⟩ := H v h σ r hr e' f' s'
  let p : Prs v o := fun j => (prE v j _).comp (aff (2 * k) (fun r => big (g j r)) fun r e => (g j r).b e.1 e.2)
  have q₀ := (q_ev h).kron (IsQuasiIsomorphism₂.one (ι := o.ν))
  have E : p.InducedMatrix₃ = fun j => evM v j (c.F.L j) ⊗ₖ (1 : Matrix (o.ν.ι j) (o.ν.ι j) (c.F.L j)) * o.on (M := WindowMonomialIndex v) (fun j => affM v j (g j)) j := funext fun j =>
    (congrArg _ (InducedPolynomialMap.M_comp _ (weightPreserving_affine _ _))).trans ((blockSubst_mul _ _ _).trans (congr_left_arg HMul.hMul (congrFun on_ev j)))
  refine (op_bij _ q₀).1 ?_
  rw [← c.K.S.op_mul _ _ q₀ q, ← E, operator_kronecker_copies _ (q_ev h), e₀]
  refine mvs h hr κ S H s p (E ▸ q₀.mul q) (w := fun α j s => rw₀ (e' j α) (ur v r j s) + b j α) (i := l + 2) (fun α => ?_) a (fun α => (h₀ α).1) ?_
  · filter_upwards [s'.bw h α (abs_auxEntry_le_weight (r := r)), N, s.2, s'.2, c.τ_pos] with j u N t t' o z ω
    have := (abs_sub _ _).trans (add_le_add ((t'.2 α).2 ω) ((t.2 α).2 ω))
    rw [(N α).1, Pi.add_apply, add_sub_cancel_left] at this
    rw [lin_add]
    refine (abs_add_le _ _).trans ((add_le_add (u z ω) this).trans ?_)
    exact_mod_cast (by nlinarith [Nat.le_mul_of_pos_left (c.LP 8 j) o] : c.τ j * l * c.LP 8 j + (c.LP 8 j + c.LP 8 j) ≤ c.τ j * (l + 2) * c.LP 8 j)
  filter_upwards [N, le_τ 2, c.Q_top.eventually_gt_atTop 0] with j N t o' α
  refine ⟨funext fun z => by rw [form_eq, lin_add, (N α).1]; abel, fun u => ⟨_, rfl, (congrArg _ (funext fun z => ?_)).trans (map_zero _)⟩⟩
  change (aeval (fun y => ((z.1 y : ℕ) : o.𝔞 j)) (aff (2 * k) (fun r => big (g j r)) (fun r e => (g j r).b e.1 e.2) (γ _ hr (e j α) u)) -
    ((rw₀ (e' j α) (ur v r j z) u + b j α u : ℤ) : o.𝔞 j)) ^ _ = 0
  refine Eq.trans (congr_left_arg HPow.hPow ?_) (Ideal.mem_bot.1 (sum_pow_mem (R := o.𝔞 j) (fun y : Option (c.LevelRowIndex j) => y.elim 1 fun y => ((ur v r j z (y, u) : ℤ) : o.𝔞 j)) _
    (fun y => Ideal.mem_bot.2 ((N α).2 (y.elim (.inr u) .inl))) ?_))
  · clear * -
    simp [γ, rw₀, ur, hr, aff, big, vecMul, dotProduct, Fintype.sum_prod_type (α₂ := c.Co j), one_apply, mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm]; simp only [mul_comm, mul_left_comm]; ring
  · rw [mul_comm, pow_succ, D₁, mul_assoc]
    exact (Nat.mul_lt_mul_left (pow_pos o' _)).2 ((Nat.mul_lt_mul_left (pow_pos (by first | omega | (have := c.lam_ge; omega)) _)).2 (by rw [card_option]; omega))
omit hr S H s in
theorem admissible_jetMap_register : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => jet v j (c.F.L j) * gamM v j _ := (alg h).jetK.mul (.unit (alg h).gam)
omit h hr S H s in
variable (v) in
def prG (j : ℕ) (R : Type) [CommRing R] : InducedPolynomialMap v j R := (prJ v j R).comp (gam (v j).p.1 _ _ _)
omit h hr S H s in
theorem prG_M (j : ℕ) (R : Type) [CommRing R] : (prG v j R).M = jet v j R * gamM v j R := InducedPolynomialMap.M_comp (prJ v j R) weightPreserving_gamma
omit h hr S H s in
theorem prG_ne {j : ℕ} {R : Type} [CommRing R] (t) {y z} (n : (prG v j R).r t y z ≠ 0) : node v j y = node v j z :=
  congrArg (MumfordTateTateForms.AW.node (v j).p.1 (2 * k) fun _ d => d) (by_contra fun a : ¬indexDigit y = indexDigit z => n (if_neg a))
omit h hr S H s in
theorem prG_zero {j N : ℕ} {R : Type} [CommRing R] (x) (t : c.Dg j → c.LevelPolynomialType j R) (m : ∀ d, (digitShift₂ v j R d (gam (v j).p.1 _ _ _ x) - t d) ^ N ∈ a0 (v j).p.1 (2 * k) (c.LevelEntryIndex j) R) :
    (prG v j R).r (((prG v j R).ρ x - @id (prG v j R).𝔟 t) ^ N) = 0 := by
  have a : ∀ b : c.Dg j → c.LevelPolynomialType j R, (∀ d, b d ∈ a0 (v j).p.1 (2 * k) (c.LevelEntryIndex j) R) → (prG v j R).r b = 0 := fun b m => Matrix.ext fun z z' =>
    ite_eq_right_iff.2 fun _ => (mem_powerIdeal_iff_coeff_eq_zero _).1 (Ideal.mul_mem_right (monomial (res z') 1) _ (m (indexDigit z))) _ (res_lt z)
  have e : ∀ d, (prG v j R).ρ x d = digitShift₂ v j R d (gam (v j).p.1 _ _ _ x) := fun _ => rfl
  simp only [← e] at m
  generalize (prG v j R).ρ x = y at m ⊢
  exact a _ m
omit h S H s in
theorem sh_nil {j N q : ℕ} [Fact q.Prime] {R : Type} [CommRing R] (e : c.LevelRowIndex j → ℤ) (u) (l : card (c.LevelRowIndex j) * (2 * k * q ^ (2 * k - 1 - r)) < N) (t : c.LevelEntryIndex j → ℤ) :
    (MumfordTateTateForms.AW.sh q (2 * k) R t (gam q _ _ _ (γ R hr e u)) - MvPolynomial.C ((rw₀ e t u : ℤ) : R)) ^ N ∈ a0 q (2 * k) (c.LevelEntryIndex j) R := by
  have G : ∀ y, MumfordTateTateForms.AW.sh q (2 * k) R t (gam q _ _ _ (X (y, ⟨r, hr⟩))) = WittVector.ghostComponent r (MumfordTateTateForms.AW.UU q (2 * k) R y) + (t y : c.LevelPolynomialType j R) := fun y => by
    rw [← AlgHom.comp_apply, MumfordTateTateForms.AW.sh, tau_gam]; simp [aff, gam, one_apply, apply_ite MvPolynomial.C, apply_ite (WittVector.ghostComponent r)]
  have a : MumfordTateTateForms.AW.sh q (2 * k) R t (gam q _ _ _ (γ R hr e u)) - MvPolynomial.C ((rw₀ e t u : ℤ) : R) =
      ∑ y, (e y : c.LevelPolynomialType j R) * WittVector.ghostComponent r (MumfordTateTateForms.AW.UU q (2 * k) R (y, u)) := by simp [γ, rw₀, G, mul_add, Finset.sum_add_distrib]
  rw [a]
  exact sum_pow_mem (fun y => (e y : c.LevelPolynomialType j R)) (fun y => WittVector.ghostComponent r (MumfordTateTateForms.AW.UU q (2 * k) R (y, u))) (fun y => gh_nil (y, u) r hr) l
omit h S H s in
theorem prG_nil {j N : ℕ} {R : Type} [CommRing R] (e : c.LevelRowIndex j → ℤ) (u) (l : card (c.LevelRowIndex j) * (2 * k * (v j).p.1 ^ (2 * k - 1 - r)) < N) :
    ∃ t, (prG v j R).r t = diagonal (fun s => ((rw₀ e (node v j s) u : ℤ) : R)) ∧ (prG v j R).r (((prG v j R).ρ (γ _ hr e u) - t) ^ N) = 0 := by
  have e₀ : ∀ b : c.Dg j → c.LevelPolynomialType j R, (prG v j R).r (@id (prG v j R).𝔟 b) = jmR b := fun _ => rfl
  refine ⟨_, (e₀ _).trans ((jetMulMatrix_C (v := v) fun d => ((rw₀ e (MumfordTateTateForms.AW.node (v j).p.1 (2 * k) (fun _ d => d) d) u : ℤ) : R)).trans
    (congrArg diagonal (funext fun s => congrArg (fun t => ((rw₀ e t u : ℤ) : R)) (rfl : _ = node v j s)))), prG_zero _ _ fun d => ?_⟩
  exact sh_nil hr e u l _
omit h hr S H s in
theorem prG_ex {j : ℕ} {R : Type} [CommRing R] (g : ℕ → c.LevelAffineMap j R) : ∃ p : InducedPolynomialMap v j R, p.M = jet v j R * gamM v j R * affM v j g ∧ ∀ t y z, p.r t y z ≠ 0 → node v j y = node v j z := by
  have M := prG_M (v := v) j R
  have ne := fun t y z => prG_ne (v := v) (j := j) (R := R) t (y := y) (z := z)
  generalize prG v j R = p at M ne
  rw [← M]
  exact ⟨_, p.M_comp (weightPreserving_affine _ _), ne⟩
omit h hr S H s in
theorem on_mul {o : c.CommutativeCoefficients₂ c.K.K} {M : ExponentialSizeIndexSets c.b} {t t' : Mat o.𝔞 M M} (q : IsQuasiIsomorphism₂ (o.on t)) (q' : IsQuasiIsomorphism₂ (o.on t')) : IsQuasiIsomorphism₂ (o.on fun j => t j * t' j) := by
  rw [show (o.on fun j => t j * t' j) = _ from funext fun j => blockSubst_mul (o.r j) (t j) (t' j)]; exact q.mul q'
theorem spl' (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (d : ∀ j, (c.LevelEntryIndex j → ℤ) → ℕ) (y) (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)))
    (E : y = c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _ * affM v j (g j)) (c.K.S.cp 1 (hon v r e f))) :
    c.K.S.gr (ι := (WindowMonomialIndex v).mul o.ν) (fun j z => d j (node v j z.1)) 1 y = y := by
  obtain ⟨-, h₀, ⟨y₀, a₀, e₀⟩, -⟩ := H v h σ r hr e f s
  obtain ⟨𝓘, F⟩ := s.fs
  simp only [form_eq] at h₀ a₀
  obtain ⟨p, M, ne⟩ : ∃ p : Prs v o, (∀ j, (p j).M = jet v j _ * gamM v j _ * affM v j (g j)) ∧ ∀ j t y z, (p j).r t y z ≠ 0 → node v j y = node v j z := by
    choose p M ne using fun j => prG_ex (v := v) (g j)
    exact ⟨p, M, ne⟩
  have E' : (o.on (M := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _ * affM v j (g j)) = p.InducedMatrix₃ := congrArg (o.on (M := WindowMonomialIndex v)) (funext M).symm
  have q' : IsQuasiIsomorphism₂ p.InducedMatrix₃ := by
    have := ((admissible_jetMap_register h).kron (IsQuasiIsomorphism₂.one (ι := o.ν)))
    rw [← on_int (o := o) (t := fun j R _ => jet v j R * gamM v j R) fun j _ _ => by rw [Matrix.map_mul, jet_map, gamM_map]] at this
    rw [← E']; exact on_mul this q
  have K := (cone_and_isClosed_fixedPoints (Γ := {c.K.S.gr (ι := (WindowMonomialIndex v).mul o.ν) (fun j z => d j (node v j z.1)) 1}) fun _ e => e ▸ (moduleSystemLawsStatement_holds _ _ _ c.g.m.ms).gr_lip _ 1).1
  rw [E, E', ← p.F_ev h, e₀, iso_map_finsetBoxSum (p.F_iso h q')]
  refine JetTheory.IsCone.finsetBoxSum₂ ⟨K.1, K.2.1, K.2.2⟩ (fun α _ _ z => z ▸ p.gr hr h (e · α) q' κ (F α) (s.bw h α abs_auxEntry_le_weight) S (a₀ α) (h₀ α).1 _ fun j t y z n => ?_) _ rfl
  exact congrArg (d j) (ne j t _ _ fun a => n (congrFun₂ ((congrArg (o.r j) a).trans (map_zero _)) y.2 z.2))
omit h hr S H s in
variable (c) in
abbrev o₁ : c.CommutativeCoefficients₂ c.K.K := { ν := one c.b, 𝔞 := c.F.L, r := fun _ => scalar _ }
omit h hr S H s in
theorem o₁_op {t : Mat c.F.L (WindowMonomialIndex v) (WindowMonomialIndex v)} (q : IsQuasiIsomorphism₂ t) : IsQuasiIsomorphism₂ (c.o₁.on t) ∧ ∀ y y', c.K.S.op (c.o₁.on t) (c.K.S.cp 1 y) = c.K.S.cp 1 y' → c.K.S.op t y = y' := by
  rw [show c.o₁.on t = _ from funext fun j => blockSubst_scalar_eq_kronecker (t j)]
  exact ⟨q.kron .one, fun y y' e => (c.K.S.cp_iso _).1.injective ((operator_kronecker_copies _ q _ _).symm.trans e)⟩
theorem jet' : ∃ y, (∀ α, At (2 * k - 1 - r) (fun j s => form j (node v j s) (e j α) + f j α) (y α)) ∧
    c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => jet v j _ * gamM v j _) (hon v r e f) = finsetBoxSum Finset.univ y := by
  have h₀ := (H v h σ r hr e f s).has
  obtain ⟨𝓘, F⟩ := s.fs
  choose y _ a _ using fun α => S (2 * k - 1 - r) (by first | omega | (have := c.lam_ge; omega)) _ _ 𝓘 _ (h₀ α).2 (by simpa only [form_eq] using (F α).bdd (s.bw h α node_le)) (fresh 𝓘)
  have E : Prs.InducedMatrix₃ (o := c.o₁) (fun j => prG v j _) = c.o₁.on (M := WindowMonomialIndex v) fun j => jet v j _ * gamM v j _ := funext fun j => congrArg (thr (c.o₁.r j)) (prG_M j _)
  have := mvs h hr κ S H s (o := c.o₁) (fun j => prG v j _) (by rw [E]; exact (o₁_op (admissible_jetMap_register h)).1) (fun α => s.bw h α node_le) a (fun α => (h₀ α).2) (by
    filter_upwards [(le_τ.const (2 * k * 2 ^ (2 * k - 1 - r))).lt, h.eventually_windowPower_bounds₂ (2 * k - 1 - r), c.Q_top.eventually_gt_atTop 0] with j t w o α
    exact ⟨funext fun z => by rw [form_eq], fun u => prG_nil hr _ u (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w.2.1)).trans_eq (by ring)).trans_lt
      ((Nat.mul_lt_mul_left (pow_pos o _)).2 (t.trans_le (Nat.le_self_pow (Nat.succ_ne_zero _) _))))⟩)
  rw [E] at this
  exact ⟨y, a, (o₁_op (admissible_jetMap_register h)).2 _ _ this⟩
end Rc

end TranscendenceDegreeOne.E
