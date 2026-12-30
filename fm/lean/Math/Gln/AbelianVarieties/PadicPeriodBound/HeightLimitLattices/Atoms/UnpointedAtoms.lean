import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.Atom

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {Z : Zero A S.reg} {B : Bar Z}

abbrev ix (i : S.reg.PrimePointIndex) : S.LevelPrimeIndex := ⟨i.1, i.2.1⟩
theorem tendsto_index₂ : Tendsto ix S.reg.most S.F := tendsto_comap_iff.2 (fst_most S.reg)
def ptI (B : Bar Z) (Y : S.Var) : B.Y := ptB B fun i => (Y (ix i)).comap (toId i)
theorem fewClasses_comap {Y : S.Var} : Sml Y → SmB fun i => (Y (ix i)).comap (toId i)
  | ⟨C, h⟩ => ⟨C, (tendsto_index₂.eventually h).mono fun i ⟨m, a, b⟩ => ⟨m, a, (det_comap b (toId i)).mono_left fun _ _ _ => trivial⟩⟩
theorem nu_pull (h : BarLaws B) {Γ : S.LevelPrimeIndex → Type} {_ : ∀ i, Fintype (Γ i)} {f : ∀ i, S.RowsResiduesBoxes i → Γ i} (hf : ∀ ε > 0, ∀ᶠ i in S.F, IsNearUniform ε (f i)) :
    ∀ ε > 0, ∀ᶠ i in S.reg.most, IsNearUniform ε fun ω => f (ix i) (toId i ω) := fun ε hε =>
  ((h.unif _ (half_pos hε)).and (tendsto_index₂.eventually (hf _ (half_pos hε)))).mono fun i e =>
    nu_of (nu_comp (nu_comp e.1 (nu_unif unif_fst)) e.2) (by linarith) fun _ => rfl
theorem pointSystem_of_laws_at_primes (h : BarLaws B) : PtSys S.F (fun i => S.LevelLogScale i.1) (ptI B) where
  det y y' m s t e := h.sys.det _ _ (fun i => m (ix i)) (fewClasses_comap s) (t.comp tendsto_index₂)
    ((tendsto_index₂.eventually e).mono fun i a => ⟨det_comap a.1 _, det_comap a.2 _⟩)
  ip_le y Γ _ f c s n t e := h.sys.ip_le _ (Γ := fun i => Γ (ix i)) (fun i ω => f (ix i) (toId i ω)) c (fewClasses_comap s) (nu_pull h n)
    (t.comp tendsto_index₂) ((tendsto_index₂.eventually e).mono fun i a _ _ r => a r)
  flat := fun {_ _ Γ _} f c n t => h.sys.flat (Γ := fun k i => Γ k (ix i)) (fun k i ω => f k (ix i) (toId i ω)) c
    (nu_pull h n) fun k => (t k).comp tendsto_index₂

abbrev UnpointedAtomIndex (S : Setup R Kd) := ∀ i : S.LevelPrimeIndex, S.RowsResiduesBoxes i → ZMod i.2.1.1
def sa (B : Bar Z) (ε : ℤˣ) (a : ℕ) (u : UnpointedAtomIndex S) : B.Y :=
  kv B fun i ω => ((ε.1 * ω.2.2 (Fin.ofNat _ a) : ZMod (β S i.1)).val : ZMod (pr i)) + u (ix i) (toId i ω)
def s0 (B : Bar Z) (u : UnpointedAtomIndex S) : B.Y := kv B fun i ω => ((ω.2.2 0).val : ZMod (pr i)) + u (ix i) (toId i ω)
theorem sa_eq (h : BarLaws B) (ε a u) :
    sa B ε a u = B.act (fun j _ => (S.ν j).π (stp ε (Fin.ofNat _ a) 0).symm) 1 (s0 B u) :=
  ((act_residuePoint h (fun j _ => stp ε (Fin.ofNat _ a) 0) _).trans (congrArg (kv B) (funext fun i => funext fun ω => by
    refine congrArg₂ (· + ·) (congrArg (fun z : ZMod (β S i.1) => (z.val : ZMod (pr i))) ?_) rfl
    simp [stp]))).symm
theorem nu_star (h : BarLaws B) {u : UnpointedAtomIndex S} (hu : ∀ i, Unif (u i)) {n : ℕ} (e : Fin n → ℕ)
    (he : ∀ j, n ≤ S.J j → Function.Injective fun a => Fin.ofNat (S.J j) (e a)) : ∀ ε > 0, ∀ᶠ i in S.reg.most,
      IsNearUniform ε fun ω => (u (ix i) (toId i ω), fun a => ((ω.2.2 (Fin.ofNat _ (e a))).val : ZMod (pr i))) := fun ε hε =>
  ((h.unif _ (half_pos hε)).and (ev_small n (half_pos hε))).mono fun i ⟨a, b, c⟩ => by
    have v : Unif fun (G : Fin (S.J i.1) → ZMod (β S i.1)) a => G (Fin.ofNat _ (e a)) :=
      unif_add fun x => ⟨Equiv.addRight (Function.extend (fun a => Fin.ofNat (S.J i.1) (e a)) x 0), fun G => funext fun a => by
        simp only [Equiv.coe_addRight, Pi.add_apply]
        rw [(he _ c).extend_apply]⟩
    exact nu_of (nu_comp a (nu_prod (nu_unif (hu (ix i))) (nu_comp (nu_unif v) (nu_pi (nu_mod _ (pr i)) n))))
      (by linarith) fun _ => rfl
theorem two_ne (i : S.reg.PrimePointIndex) : (2 : ZMod (pr i)) ≠ 0 := fun e => by
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 _).1 (by exact_mod_cast e))
  have := (pr_in i).1
  have := S.P₀_ge i.1
  omega
def unpointedAtomPoint (B : Bar Z) (u : UnpointedAtomIndex S) (n : ℕ) : B.Y := (n : ℝ≥0)⁻¹ • boxSum (fun a => sa B 1 a u ⊞₂ sa B (-1) a u) n
theorem pair (h : BarLaws B) {u : UnpointedAtomIndex S} (hu : ∀ i, Unif (u i)) (a : ℕ) : sa B 1 a u ⊞₂ sa B (-1) a u =
    ptB B fun i => Setoid.ker fun ω => (u (ix i) (toId i ω), ((ω.2.2 (Fin.ofNat _ a)).val : ZMod (pr i))) := by
  have inj : ∀ i : S.reg.PrimePointIndex, ∀ x y x' y' : ZMod (pr i), y + x = y' + x' → x - y = x' - y' → x = x' ∧ y = y' :=
    fun i x y x' y' e e' => ⟨mul_left_cancel₀ (two_ne i) (by linear_combination e + e'),
      mul_left_cancel₀ (two_ne i) (by linear_combination e - e')⟩
  have := (flat2 h.sys 1 (fun i ω => ((ω.2.2 (Fin.ofNat _ a)).val : ZMod (pr i)) + u (ix i) (toId i ω))
    (fun _ i ω => u (ix i) (toId i ω) - ((ω.2.2 (Fin.ofNat _ a)).val : ZMod (pr i))) (fun ε hε =>
      (nu_star h hu (n := 1) (fun _ => a) (fun _ _ => Function.injective_of_subsingleton _) ε hε).mono fun i e =>
        nu_of (nu_comp e (nu_unif (unif_of_bijective (f := fun p : ZMod (pr i) × (Fin 1 → ZMod (pr i)) =>
          (p.2 0 + p.1, fun _ : Fin 1 => p.1 - p.2 0)) (Finite.injective_iff_bijective.1 fun p q e => by
            obtain ⟨b, c⟩ := inj i _ _ _ _ (congrArg Prod.fst e) (congrFun (congrArg Prod.snd e) 0)
            exact Prod.ext b (funext fun k => Subsingleton.elim 0 k ▸ c))))) (add_zero _).le fun _ => rfl) tendsto_log_card_zmod_div tendsto_log_card_zmod_div).2.2 0 one_pos
  refine Eq.trans ?_ (this.symm.trans (congrArg (ptB B) (funext fun i => Setoid.ext fun x y => ⟨fun e => ?_, fun e => ?_⟩)))
  · congr 1
    · exact congrArg (kv B) (funext fun i => funext fun ω => by rw [Units.val_one, Int.cast_one, one_mul])
    · refine residuePoint_eq_of_carry h (fun i ω => -(ω.2.2 (Fin.ofNat _ a)).val) (fun i ω => ?_) fun i ω => ?_
      · have := ZMod.val_lt (ω.2.2 (Fin.ofNat _ a))
        rw [abs_neg, Nat.abs_cast]
        exact_mod_cast this.le.trans (Nat.le_mul_of_pos_left _ three_pos)
      · simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one, Int.cast_one, neg_one_mul]
        ring
  · obtain ⟨b, c⟩ := inj i _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
    exact Prod.ext b c
  · exact congrArg (fun p : ZMod (pr i) × ZMod (pr i) => (p.2 + p.1, p.1 - p.2)) e
theorem tendsto_unpointed_atom (h : BarLaws B) {u : UnpointedAtomIndex S} (hu : ∀ i, Unif (u i)) :
    Tendsto (unpointedAtomPoint B u) atTop (𝓝 (ptI B fun i => Setoid.ker (u i))) := by
  have t := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  rw [Real.sqrt_zero] at t
  refine tendsto_iff_dist_tendsto_zero.2 (t.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_))
  have := (flat2 h.sys n (fun i ω => u (ix i) (toId i ω)) (fun a i ω => ((ω.2.2 (Fin.ofNat _ a)).val : ZMod (pr i)))
    (nu_star h hu Fin.val fun _ => ofNat_inj) tendsto_log_card_zmod_div tendsto_log_card_zmod_div).1
  have n0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have n1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) dist_nonneg).2 ?_
  rw [← one_smul ℝ≥0 (ptI B _), ← inv_mul_cancel₀ n0, mul_smul, unpointedAtomPoint, HCone.dist_smul, mul_pow, boxSum_congr fun a _ => pair h hu a]
  refine Eq.trans ?_ (congrArg _ this.symm)
  push_cast
  field_simp

abbrev UnpointedAtomParameter (S : Setup R Kd) := ∀ j, (S.Ω j → ℤ) × (R → ℤ)
def af (p : UnpointedAtomParameter S) : UnpointedAtomIndex S := fun i w => ((p i.1).1 w.2 : ℤ) + (fun r => ((p i.1).2 r : ZMod i.2.1.1)) ⬝ᵥ w.1
def tf (h : S.IntegralAffineSequences) (p : UnpointedAtomParameter S) : UnpointedAtomParameter S := fun j => (fun ω => (p j).1 ω + (p j).2 ⬝ᵥ ((h j).1.b *ᵥ ω.ξ ℤ), (p j).2 ᵥ* (h j).1.a)
theorem atomParameterAction_one (p : UnpointedAtomParameter S) : tf 1 p = p := funext fun j => by simp [tf]
theorem atomParameterAction_mul (h k) (p : UnpointedAtomParameter S) : tf (h * k) p = tf k (tf h p) := funext fun j => Prod.ext (funext fun ω => by
  simp only [tf, Pi.mul_apply, Units.val_mul, Aff.mul_b, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec]
  ring) (by simp [tf])
abbrev tB (h : S.IntegralAffineSequences) : S.reg.OperatorFamilyAtPrimes := fun j _ => intCastMatrix₂ _ (S.τ j (h j).1)
theorem inducedAtomMap_mul_rev (hT : MonomialMatrixTauStatement) (h k : S.IntegralAffineSequences) : tB (h * k) = tB k * tB h := funext fun j => funext fun _ =>
  (congrArg _ ((hT.1 _ _ _ _).mul (h j).1 (k j).1)).trans (cast_mul _ _ _)
theorem inducedAtomMap_one (hT : MonomialMatrixTauStatement) : tB (1 : S.IntegralAffineSequences) = 1 := funext fun _ => funext fun _ =>
  (congrArg _ ((hT.1 _ _ _ _).one ℤ)).trans (cast_one _)
theorem isUnitAtPrimes_tau (hT : MonomialMatrixTauStatement) (h : S.IntegralAffineSequences) : Reg.UnB (tB h) := .of_forall fun j P =>
  IsUnit.of_mul_eq_one _ (congrFun (congrFun ((inducedAtomMap_mul_rev hT h⁻¹ h).symm.trans ((inv_mul_cancel h).symm ▸ inducedAtomMap_one hT)) j) P)
theorem point_affineForm_eq_point_linear (p : UnpointedAtomParameter S) : s0 B (af p) = ptB B (lin (fun j ω => (ω.2.2 0).val + (p j).1 ω.1)
    (fun j P r => ((p j).2 r : ZMod P.1.1)) fun i => ptM _ i.2.2) :=
  congrArg (kv B) (funext fun i => funext fun ω => by rw [Int.cast_add, Int.cast_natCast, add_assoc]; rfl)
theorem move0 (hT : MonomialMatrixTauStatement) (h : BarLaws B) {g : S.IntegralAffineSequences} (hg : g ∈ S.BoundedTranslationShearSubgroup) : ∀ p, B.act 1 (tB g) (s0 B (af p)) = s0 B (af (tf g p)) := by
  have one : ∀ y, B.act 1 (tB 1) y = y := B.act_one _ _ (.of_forall fun j => ⟨rfl, congrFun (inducedAtomMap_one hT) j⟩)
  have mul : ∀ g k y, B.act 1 (tB (g * k)) y = B.act 1 (tB k) (B.act 1 (tB g) y) := fun g k y => by
    rw [inducedAtomMap_mul_rev hT, ← B.act_mul _ _ _ _ (isUnitAtPrimes_tau hT k) (isUnitAtPrimes_tau hT g), one_mul]
  induction hg using Subgroup.closure_induction with
  | one => intro p; rw [one, atomParameterAction_one]
  | mul g k _ _ a b => intro p; rw [mul, a, b, atomParameterAction_mul]
  | inv g _ a =>
    intro p
    have := a (tf g⁻¹ p)
    rw [← atomParameterAction_mul, inv_mul_cancel, atomParameterAction_one] at this
    rw [← this, ← mul, mul_inv_cancel, one]
  | mem g hg =>
    intro p
    rw [point_affineForm_eq_point_linear, point_affineForm_eq_point_linear]
    rcases hg with ⟨b, -, rfl⟩ | ⟨r, r', e, c, -, rfl⟩
    · have : tB (S := S) (fun j => Aff.tr (b j)) = fun j _ => intCastMatrix₂ _ (shift (S.T j) fun v : S.V j => Sum.elim (b j v.1) 0 v.2) := by
        funext j P
        refine congrArg _ (Matrix.ext fun d e => ?_)
        simp [Setup.τ, Aff.tau, shift, Aff.tr, Matrix.one_apply]
      rw [this, h.shift _ _ _ (star_zero (fun j => (p j).1) fun _ => 0)]
      refine congrArg (kv B) (funext fun i => funext fun ω => ?_)
      simp only [tf, Aff.tr, vecMul_one, dotProduct, row_add, mul_add, Finset.sum_add_distrib, Int.cast_add, Int.cast_sum,
        Int.cast_mul, row_cast]
      simp only [Setup.row, Fintype.sum_sum_type, Setup.col, mulVec, dotProduct, ResiduesAndBoxes.ξ, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      ring
    · rw [h.shear _ _ _ _ e c (star_zero (fun j => (p j).1) fun _ => 0)]
      congr 2
      · simp [tf, Aff.sh, Aff.nil]
      · funext j P x
        simp only [tf, Aff.sh, Aff.nil, vecMul_add, vecMul_one, Pi.add_apply, Int.cast_add]
        congr 1
        by_cases k : x = r'
        · simp [k, vecMul, dotProduct, Matrix.single_apply, mul_comm]
        · simp [k, Ne.symm k, vecMul, dotProduct, Matrix.single_apply]

def mvB (B : Bar Z) (k : ∀ j, S.G j) (t : ∀ j, Matrix (S.σ j) (S.σ j) ℤ) : B.Y → B.Y :=
  B.act (fun j _ => S.reg.π j (k j)⁻¹) fun j _ => intCastMatrix₂ _ (t j)
theorem π_inv (k : ∀ j, S.G j) : (fun j (_ : S.Pm j) => S.reg.π j (k j)⁻¹) = fun j _ => (S.ν j).π (ResiduesAndBoxes.perm _ (k j)).symm :=
  funext fun j => funext fun _ => congrArg (S.ν j).π (map_inv _ _)
theorem move (hT : MonomialMatrixTauStatement) (h : BarLaws B) (k) {g : S.IntegralAffineSequences} (hg : g ∈ S.BoundedTranslationShearSubgroup) (ε a p) :
    mvB B k (fun j => S.τ j (g j).1) (sa B ε a (af p)) = sa B ε a fun i w => af (tf g p) i (w.1, w.2.mv (k i.1).1) := by
  rw [mvB, (act_split _ (isUnitAtPrimes_tau hT g) _).1, sa_eq h, ← (act_split _ (isUnitAtPrimes_tau hT g) _).2, (act_split _ (isUnitAtPrimes_tau hT g) _).1,
    move0 hT h hg, ← sa_eq h, π_inv]
  exact act_residuePoint h (fun j _ => ResiduesAndBoxes.perm _ (k j)) _
theorem sa_mem (hT : MonomialMatrixTauStatement) (h : BarLaws B) (r) {f : ∀ j, S.Ω j → ℤ} (hf : ∀ j ω, |f j ω| ≤ S.N j) (ε a) :
    sa B ε a (af fun j => (f j, Pi.single r 1)) ∈ bar B '' Z.K := by
  convert rename_mem₂ (fun j => (S.ν j).π (stp ε (Fin.ofNat _ a) fun p => f j p.1).symm) (atomStatement_of_tau hT A S Z B h r) using 1
  refine ((act_residuePoint h (fun j _ => stp ε (Fin.ofNat _ a) fun p => f j p.1) _).trans (residuePoint_eq_of_carry h
    (fun i ω => (ε.1 * ω.2.2 (Fin.ofNat _ a) : ZMod (β S i.1)).val + f i.1 ω.1) (fun i ω => ?_) fun i ω => ?_)).symm
  · have c := ZMod.val_lt (ε.1 * ω.2.2 (Fin.ofNat _ a) : ZMod (β S i.1))
    have d := abs_le.1 (hf i.1 ω.1)
    have e : S.N i.1 ≤ β S i.1 := Nat.le_mul_of_pos_right _ (by have := S.P₀_ge i.1; omega)
    change _ < β S i.1 at c
    rw [abs_le]
    omega
  · rw [show ((((ε.1 * ω.2.2 (Fin.ofNat _ a) : ZMod (β S i.1)).val : ℤ) + f i.1 ω.1 : ℤ) : ZMod (β S i.1)) =
      (stp ε (Fin.ofNat _ a) (fun p => f i.1 p.1) ω).2.2 0 by simp [stp], single_dotProduct]
    have : (fun x => ((Pi.single r 1 : R → ℤ) x : ZMod (pr i))) = Pi.single r 1 := by
      funext x; simp [Pi.single_apply]
    simp only [af, this, single_dotProduct, Int.cast_add, Int.cast_natCast]
    change _ + 1 * Setup.row _ ω r - _ = _ + ((f i.1 ω.1 : ZMod (pr i)) + 1 * Setup.row _ ω r) - _
    ring

end At
end HeightLimitLattices
