import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.StarredAtomFamily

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
open Lg JetTheory.FiniteVariables BoxFamily
open JetTheory (variableMap₂ pr CoordinateRestriction₂)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι μ : ExponentialSizeIndexSets c.b} {G : ℕ → ℕ} {𝓘 : ℕ → Finset Name} {f : ℕ → NameSampleSpace → ℤ} {i r : ℕ} {w : IntegerVectorData ι} {φ : PolynomialHomFamily (fun j => c.Co j) (fun _ => ℤ) ι}
theorem WindowInRange.wt_lt {v} (h : c.WindowInRange v) (t) : ∀ᶠ j in c.UU, c.wt (pw v 1) j * c.τ j ^ t < c.Q j ^ (2 * k + 1) := by
  filter_upwards [(h.weight_littleO t).lt, h.eventually_windowPower_bounds₂ (2 * k - 1), D_Q'.lt] with j a b d
  exact a.trans_le (Nat.mul_le_mul (b.2.2.trans_eq (by have := c.pos; congr 1; omega)) d.le)
theorem hiP : c.mostP ≤ Most c.b c.F (c.hb (c.Q · ^ (2 * k + 1))) := mostP_le ((c.Q_top.eventually_gt_atTop 0).mono fun _ p => Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega)))
theorem prod_bd : ∀ᶠ j in c.UU, ∀ g : c.Co j → ℕ, (∀ v, g v ≤ c.LP 10 j ^ c.Q j ^ (2 * k)) → ∏ v, g v ≤ 2 ^ c.Q j ^ (2 * k + 1) := by
  filter_upwards [c.two_pow, co_τ.lt, (c.τ_Q 2).le (4 * (10 * c.lam)), c.τ_pos] with j a b d p g h
  have q : c.Q j ≤ 2 ^ (4 * c.τ j) := a.2.trans ((Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by omega) _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by first | omega | (have := c.lam_ge; omega)))))
  refine (Finset.prod_le_pow_card _ _ _ fun v _ => (h v).trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left q _) _)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, pow_succ]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.mul_le_mul_left _ d))
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b.le))).trans_eq (by ring)
variable (r φ w) in
def IntegralModuleCondition : Prop := ∀ᶠ j in c.UU, (∀ v y z, φ j (X v) y z ≠ 0 → w j y = w j z) ∧ (∀ v, (φ j (X v) - diagonal fun y => w j y v) ^ c.ord r j = 0) ∧
  ∀ s y z, (φ j (monomial s 1) y z).natAbs ≤ ∏ v, c.LP 9 j ^ s v
def IntegralModuleCondition.md (h : IntegralModuleCondition r w φ) (K : ℕ → Type) [∀ j, Field (K j)] : U.IndexedModules K (fun j => c.Co j) (c.ord r) ι where
  w := w
  φ j := (Int.castRingHom _).mapMatrix.comp (φ j)
  blk := h.mono fun j h => ⟨fun v y z n u => by rw [h.1 v y z fun e => n ((congrArg Int.cast e).trans Int.cast_zero)], fun v => by
    have := congrArg (Int.castRingHom (K j)).mapMatrix (h.2.1 v)
    rwa [map_pow, map_sub, map_zero, RingHom.mapMatrix_apply _ (diagonal _), diagonal_map (map_zero _)] at this⟩
abbrev vectorDataHom (K : ℕ → Type) [∀ j, CommRing (K j)] (w : IntegerVectorData ι) : PolynomialHomFamily (fun j => c.Co j) K ι := fun j => (diagonalRingHom _ _).comp (av fun v s => (w j s v : K j))
theorem VectorDataBound.zm (b : VectorDataBound i w) : IntegralModuleCondition r w (vectorDataHom _ w) := by
  filter_upwards [b, lin_co, scalePower_mul_lt i 1 (show 8 < 9 by omega)] with j b a u
  refine ⟨fun v y z n => by rw [show y = z from by_contra fun e => n (diagonal_apply_ne _ e)], fun v => by simp [ord], fun s y z => ?_⟩
  by_cases e : y = z
  · subst e
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod' (f := fun v => (w j y v).natAbs ^ s v) fun v _ => Nat.pow_le_pow_left ?_ _)
    · simp [evalAt_monomial₂, ← Int.natAbsHom_apply]
    · obtain ⟨ω, e⟩ := a (w j y) v
      have := b y ω
      rw [e, ← Int.natCast_natAbs] at this
      exact le_trans (Int.ofNat_le.1 (this.trans_eq (by push_cast; ring))) u.le
  · exact (congrArg Int.natAbs (diagonal_apply_ne _ e)).trans_le (Nat.zero_le _)
variable (κ : c.Kit) (hr : r < 2 * k) (h : c.StarredFamilyCondition 𝓘 f) (g : ∀ j, nm (c.LP 10 j) (G j) ∉ 𝓘 j)
include hr
theorem st_mem (V : U.IndexedVariables ι) : κ.st r V ∈ c.BoundedElements₂ (c.Q · ^ (2 * k + 1)) ι := let ⟨v, p⟩ := (most_in (c := c)).exists
  boundedElements_mono 1 ((p.wt_lt 0).mono fun _ a => by simpa using a.le) _ (κ.H_le r hr v ι p ((κ.y r).mem ι V))
include h g
theorem val_z {X₀} (e : c.K.S.op (ι := (c.bo r).ix) (κ := (c.bo r).ix) (fun j => BoxValueMatrix _ 0) X₀ = κ.st r (FamilyOfVectorData (ι := (c.bo r).ix) G f fun j s v => (s v : ℕ))) (z : IntegralModuleCondition r w φ) (b : VectorDataBound i w) :
    c.K.S.op ((c.bo r).tr (z.md c.F.L).φ) (c.K.S.cp 1 X₀) = κ.st r (FamilyOfVectorData G f ((c.bo r).sh (z.md c.F.L)).w) := by
  have e₀ : ∀ (K : ℕ → Type) [∀ j, CommRing (K j)], (fun j => BoxValueMatrix _ 0) = intCastMatrix (ι := (c.bo r).ix) (μ := (c.bo r).ix) K fun j => BoxValueMatrix _ 0 := fun K _ => by ext; simp [BoxValueMatrix]
  have e₁ : (fun j => BoxValueMatrix ((c.bo r).n j) (0 : c.Co j → c.F.L j) ⊗ₖ (1 : Matrix (ι.ι j) (ι.ι j) (c.F.L j))) = intCastMatrix (ι := (c.bo r).ix.mul ι) (μ := (c.bo r).ix.mul ι) c.F.L
    fun j => BoxValueMatrix ((c.bo r).n j) (0 : c.Co j → ℤ) ⊗ₖ (1 : Matrix (ι.ι j) (ι.ι j) ℤ) := by ext; simp [BoxValueMatrix, one_apply]
  have n : ∀ᶠ j in c.UU, (∀ y z, |BoxValueMatrix ((c.bo r).n j) (0 : c.Co j → ℤ) y z| ≤ 2 ^ c.Q j ^ (2 * k + 1)) ∧
      ∀ y z, |thr (φ j) (bin ℤ ((c.bo r).n j) ((c.bo r).n j)) y z| ≤ 2 ^ c.Q j ^ (2 * k + 1) := by
    filter_upwards [prod_bd, eventually_box_le_pow hr, z, scalePower_mul_lt 2 0 (show 9 < 10 by omega), c.Q_top.eventually_gt_atTop 0] with j p b z u o
    have s : ∀ (a : ExponentBox₅ ((c.bo r).n j)) v, c.LP 10 j ^ (a v : ℕ) ≤ c.LP 10 j ^ c.Q j ^ (2 * k) := fun a v => Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) ((a v).2.le.trans (b v))
    refine ⟨fun y a => ?_, fun y a => ?_⟩
    · have := p (fun v => y v ^ (a v : ℕ)) fun v => (Nat.pow_le_pow_left ((y v).2.le.trans ((b v).trans (Nat.pow_le_pow_right o (by first | omega | (have := c.lam_ge; omega))))) _).trans (s a v)
      simp only [BoxValueMatrix, Pi.zero_apply, zero_add]
      exact_mod_cast this
    · have := p (fun v => (a.1 v : ℕ).choose (y.1 v) * c.LP 9 j ^ (mon a.1 - mon y.1) v) fun v => (Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
        (Nat.pow_le_pow_right (pow_pos o _) (Nat.sub_le (a.1 v) _))).trans ((mul_pow _ _ _).ge.trans ((Nat.pow_le_pow_left (by simpa using u.le) _).trans (s a.1 v)))
      rw [Finset.prod_mul_distrib] at this
      rw [thr, bin, sh_mon, ← mul_one (∏ _, _), ← smul_eq_mul, ← smul_monomial, map_zsmul, Matrix.smul_apply, smul_eq_mul, ← Int.natCast_natAbs, Int.natAbs_mul,
        ← Nat.cast_prod, Int.natAbs_natCast]
      exact_mod_cast (Nat.mul_le_mul_left _ (z.2.2 _ _ _)).trans this
  have q := IsQuasiIsomorphism₂.unit (ι := (c.bo r).ix) (eventually_isUnit_boxValueMatrix (r := r))
  have m₀ := (zmem (n.mono fun _ a => a.1) (e₀ c.F.L ▸ q) X₀).1 (by rw [← e₀, e]; exact st_mem κ hr _)
  have e₂ : ∀ (K : ℕ → Type) [∀ j, Field (K j)] (t : Mat (fun j => MvPolynomial (c.Co j) ℤ) (c.bo r).ix (c.bo r).ix), (fun j => thr ((z.md K).φ j) (t j)) =
    intCastMatrix (ι := (c.bo r).ix.mul ι) (μ := (c.bo r).ix.mul ι) K fun j => thr (φ j) (t j) := fun _ _ _ => rfl
  refine eq_of_red hiP ?_ (st_mem κ hr _) ((st_red κ hr h g).mono fun P ⟨u, ζ, a, a'⟩ => ?_)
  · have q₁ := q.kron (IsQuasiIsomorphism₂.one (ι := ι))
    have q₂ := q_bin (B := c.bo r) (φ := (z.md c.F.L).φ)
    rw [funext tr_eq, c.K.S.op_mul _ _ q₁ q₂]
    rw [e₁] at q₁ ⊢
    rw [e₂] at q₂ ⊢
    exact (zmem (n.mono fun j a y z => by
      rw [kroneckerMap_apply, one_apply]; split_ifs; exacts [by rw [mul_one]; exact a.1 _ _, by simp]) q₁ _).2
      ((zmem (n.mono fun _ a => a.2) q₂ _).2 (c.g.toGlobalLocalConeSystem.cp_mem _ _ _ _ (c.heightBound_admissible _) _ m₀))
  have q₁ := q_tr u (z.md fun j => (P j).k).φ
  have q₂ := IsQuasiIsomorphism₂.unit (ι := (c.bo r).ix) u
  have := value_of_eventually_isUnit_of_tendsto (S := (c.pl P).S) (X₀ := c.red P X₀) (.of_forall fun _ => Nat.succ_pos _) u (sum_lim co_τ (e := c.ν₁ r 0) (s := c.ν₁ r 1) (.of_forall fun j => le_of_eq (by simp only [ν₁]; ring))) (a (c.bo r).ix _).1 a'
    (by rw [e₀] at q₂ ⊢; rw [← reduction_op_intCastMatrix q₂, ← e₀, e]; exact (a _ _).2 _ (starredAtom_family_condition hr)) (z.md fun j => (P j).k)
  rw [show (c.bo r).tr _ = _ from e₂ (fun j => (P j).k) _] at q₁ this
  rw [show (c.bo r).tr _ = _ from e₂ c.F.L _, reduction_op_intCastMatrix q₁]
  exact ((congrArg _ (c.g.toGlobalLocalConeSystem.red_cp _ _ _ _ _)).trans this).trans ((a _ _).2 _ (b.sh hr)).symm
theorem fam : ∃ (X₀ : c.K.S.X (c.bo r).ix) (t : RenamingFamily _), Uni c.K.S (fun j _ => c.Q j ^ r * c.τ j ^ (c.C + 1)) (fun _ => bin ℤ _ _) X₀ ∧
    ∀ ι (w : IntegerVectorData ι) i, VectorDataBound i w → Val X₀ t (vectorDataHom _ w) (κ.st r (FamilyOfVectorData G f w)) := by
  have q := IsQuasiIsomorphism₂.unit (ι := (c.bo r).ix) (eventually_isUnit_boxValueMatrix (r := r))
  obtain ⟨X₀, e⟩ := (op_bij c.K.S q).2 (κ.st r (FamilyOfVectorData (ι := (c.bo r).ix) G f fun j s v => (s v : ℕ)))
  have h₀ : c.StarredFamilyCondition 𝓘 0 := h.mono fun _ h => ⟨fun _ _ _ => rfl, fun _ => by simp, h.2.2⟩
  obtain ⟨t, ht⟩ := eventually_dependent_choice (((h₀.bdd (starredAtom_family_condition hr)).and (two_le_scalePower (show 0 < 10 by omega))).mono fun j a => Classical.skolem.1 fun s =>
    auxiliaryTransform (r := c.LP 9 j) a.2 (g j) (a.1 s).1 fun ω => by exact_mod_cast (a.1 s).2 ω)
  refine ⟨X₀, t, ?_, fun ι w i b => Val.congr eventually_isUnit_boxValueMatrix (φ := (b.zm.md c.F.L).φ) ((val_z κ hr h g e b.zm b).trans ?_) (.of_forall fun j v => by simp [IntegralModuleCondition.md, diagonal_map])⟩
  · let M : BoxFamily c.b fun j => c.Co j := c.ofEventuallyLtPow (fun j => c.Q j ^ r * c.τ j ^ (2 * c.C)) (r + 1) (co_τ.lt.mono fun _ => le_of_lt)
      ((c.τ_Q _).lt.mono fun j a => (Nat.mul_lt_mul_left (pow_pos (by first | omega | (have := c.lam_ge; omega)) _)).2 a)
    have z : IntegralModuleCondition (ι := M.ix) r 0 fun j => (Vl.J ℤ (M.n j)).toRingHom := (c.Q_top.eventually_gt_atTop 0).mono fun j o => ⟨fun _ _ _ _ => rfl, fun v => by
      refine Eq.trans (congr_left_arg HPow.hPow (by simp)) ((map_pow (Vl.J ℤ (M.n j)) (X v) _).symm.trans (Matrix.ext fun y a => ?_))
      rw [J_apply, X_pow_eq_monomial, mul_comm]
      exact by_contra fun n => (y v).2.not_ge (Nat.succ_le_of_lt (by simpa using (le_of_coeff n).1 v)), fun s y a => by
      refine le_trans ?_ (Finset.one_le_prod' fun _ _ => Nat.one_le_pow _ _ (pow_pos o _))
      change ((monomial s (1 : ℤ) * monomial (mon a) 1).coeff (mon y)).natAbs ≤ 1
      rw [monomial_mul, coeff_monomial]; split_ifs <;> simp⟩
    have := val_z κ hr h g e z (i := 0) (.of_forall fun _ _ _ => by simp [lin])
    rw [funext tr_eq, c.K.S.op_mul _ _ (q.kron .one) q_bin] at this
    have f' := (op_bij c.K.S (q.kron .one)).1 (this.trans (by
      rw [operator_kronecker_copies _ q, e, Kit.st, Kit.st, par_cp1 ((κ.y r).tight _ _)]; simp [FamilyOfVectorData, BoxFamily.sh, IntegralModuleCondition.md]))
    refine ⟨M.n, M.ix, fun _ => .refl _, _, sum_lim co_τ (c.τ_pos.mono fun j p => ?_), .of_forall fun j y a => ?_, q_bin, f'⟩
    · have := κ.C_le
      rw [mul_assoc, ← pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega)))
    · rfl
  have p : ∀ ε > 0, ∀ᶠ j in c.UU, ∀ a : ι.ι j × (c.bo r).ix.ι j, dist ((κ.y r).y j (FamilyOfVectorData (ι := (c.bo r).ix.mul ι) G f (fun j y v => w j y.2 v + (y.1 v : ℕ)) j a.swap))
      (t j a.2 • (κ.y r).y j (FamilyOfVectorData G f w j a.1)) ≤ ε := fun ε p => by
    filter_upwards [(κ.y r).ren ε p, ht, adm g (h.bdd b), adm g (h.bdd (b.sh hr)), h.bdd b, t9] with j s ht u u' d t9 a
    refine (dist_comm _ _).trans_le (s _ _ _ (u _) (u' _).1 ((le_of_eq (prob_congr₂ fun ω => not_congr ?_)).trans ((ht a.2).2.trans t9)) (u' a.swap))
    have := congrFun ((ht a.2).1 (d a.1).1) ω
    have e := congrFun (lin_add j (w j a.1) fun v => (a.2 v : ℕ)) ω
    simp only [FamilyOfVectorData, star, Function.comp, Pi.add_def, Prod.fst_swap, Prod.snd_swap, Pi.zero_apply] at this e ⊢
    omega
  have s := (κ.y r).tight (ι.mul (c.bo r).ix) fun j a => FamilyOfVectorData (ι := (c.bo r).ix.mul ι) G f (fun j y v => w j y.2 v + (y.1 v : ℕ)) j a.swap
  rw [Kit.st, Kit.st, c.K.S.partition_copy _ _ ((κ.y r).tight _ _)]
  exact ((congrArg _ (par_nr c.K.S s p)).symm.trans (c.K.S.par_op _ _ _ quasiInvertible_swap s ((κ.y r).tight _ _) (.of_forall fun j y a n => by
    rw [show y = a.swap by simpa [mx] using n]; rfl))).symm
end Rc

end TranscendenceDegreeOne.E
