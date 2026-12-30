import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.StarredAtoms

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
theorem eventually_dependent_choice {α : Type} {β : α → Type} [∀ a, Nonempty (β a)] {l : Filter α} {p : ∀ a, β a → Prop} (h : ∀ᶠ a in l, ∃ y, p a y) : ∃ f : ∀ a, β a, ∀ᶠ a in l, p a (f a) :=
  ⟨fun a => epsilon (p a), h.mono fun _ => epsilon_spec⟩
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι μ : ExponentialSizeIndexSets c.b}
abbrev intCastMatrix (K : ℕ → Type) [∀ j, CommRing (K j)] (t : Mat (fun _ => ℤ) μ ι) : Mat K μ ι := fun j => (t j).map (Int.castRingHom _)
theorem intCastMatrix_map {K K' : ℕ → Type} [∀ j, CommRing (K j)] [∀ j, CommRing (K' j)] (f : ∀ j, K j →+* K' j) (t : Mat (fun _ => ℤ) μ ι) :
    (fun j => (intCastMatrix K t j).map (f j)) = intCastMatrix K' t := by ext; simp
theorem zmem {t : Mat (fun _ => ℤ) μ ι} {H : ℕ → ℕ} (h : ∀ᶠ j in c.UU, ∀ y z, |t j y z| ≤ 2 ^ H j) (q : IsQuasiIsomorphism₂ (intCastMatrix c.F.L t)) (y) :
    c.K.S.op (intCastMatrix c.F.L t) y ∈ c.BoundedElements₂ H μ ↔ y ∈ c.BoundedElements₂ H ι := by
  rw [← intCastMatrix_map fun j => algebraMap (𝓞 (c.F.L j)) _] at q ⊢
  refine c.g.toGlobalLocalConeSystem.int_mem _ _ _ _ 1 (c.heightBound_admissible H) q (h.mono fun j h y z σ => ?_) y
  have : (2 : ℝ) ^ H j ≤ Real.exp (H j) := by
    rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
  refine le_trans ?_ (this.trans (Real.exp_le_exp.2 (by simp)))
  simpa using (show |(t j y z : ℝ)| ≤ 2 ^ H j by exact_mod_cast h y z)
theorem reduction_op_intCastMatrix {t : Mat (fun _ => ℤ) μ ι} {P : Win c.F} (q : IsQuasiIsomorphism₂ (intCastMatrix (fun j => (P j).k) t)) (y) :
    c.red P (c.K.S.op (intCastMatrix c.F.L t) y) = (c.pl P).S.op (intCastMatrix _ t) (c.red P y) := by
  rw [← intCastMatrix_map fun j => (P j).ρ] at q ⊢
  rw [← intCastMatrix_map fun j => algebraMap (𝓞 (c.F.L j)) _]
  exact c.g.toGlobalLocalConeSystem.red_int _ _ _ _ q y
theorem res_ne {j} (P : Plc (c.F.L j)) {a : ℕ} (p : 0 < a) (l : a < P.p.1) : (a : P.k) ≠ 0 := fun z =>
  have := (CharP.charP_iff_prime_eq_zero P.p.2).2 ((map_natCast P.ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 P.mem))
  (Nat.le_of_dvd p ((CharP.cast_eq_zero_iff _ _ _).1 z)).not_gt l
variable (c) in
def ofEventuallyLtPow {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (s : ℕ → ℕ) (i : ℕ) (h : ∀ᶠ j in c.UU, card (V j) ≤ c.τ j) (h' : ∀ᶠ j in c.UU, s j < c.Q j ^ i) : BoxFamily c.b V where
  n j _ := s j + 1
  pos _ _ := Nat.succ_pos _
  small := ⟨2 * i, by
    filter_upwards [h, h', c.H₀_ge, c.eventually_logScale_le₂] with j h h' e t
    have a : Real.log (s j + 1) ≤ i * (2 * c.τ j) := (Real.log_le_log (by positivity) (by exact_mod_cast h')).trans
      ((Real.log_pow _ _).trans_le (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)))
    have := mul_le_mul (Nat.cast_le.2 h) a (Real.log_nonneg (by simp)) (Nat.cast_nonneg _)
    simp; nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) i)]⟩
theorem sum_lim {V : ℕ → Type} [∀ j, Fintype (V j)] (h : IsSmallAgainst c.UU (fun j => card (V j)) c.τ) {e s : ℕ → ℕ} (l : ∀ᶠ j in c.UU, e j * c.τ j ≤ s j) :
    Tendsto (fun j => ∑ _v : V j, (e j : ℝ) / (s j + 1 : ℕ)) c.UU (𝓝 0) := squeeze_zero' (.of_forall fun _ => by positivity) (by
  filter_upwards [l, c.τ_pos] with j l p
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_one_div _ (c.τ j : ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by exact_mod_cast by omega)) (by positivity)) h.lim
theorem co_τ : IsSmallAgainst c.UU (fun j => card (c.Co j)) c.τ := by simpa using (c.J_τ' 1).const (card 𝒞)
theorem sτ_Q (t r) : ∀ᶠ j in c.UU, c.Q j ^ r * (c.sc 4 j * c.τ j ^ t) < c.Q j ^ (r + 1) :=
  (c.sc_Q t (r := 0) (i := 4) (by first | omega | (have := c.lam_ge; omega)) (by have := c.E_pos; omega)).lt.mono fun j h => (Nat.mul_lt_mul_left (pow_pos (by first | omega | (have := c.lam_ge; omega)) _)).2 (by simpa using h)
theorem inv_t {u u' : ℕ → ℕ} (h : ∀ᶠ j in c.UU, u j * c.τ j ^ 6 < u' j) : ∀ᶠ j in c.UU, (u j : ℝ) / u' j ≤ (c.lg j)⁻¹ ^ 5 := by
  filter_upwards [h, c.eventually_logScale_le₂, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0, c.τ_top.eventually_ge_atTop 32] with j h t p a
  rw [inv_pow, ← one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by first | omega | (have := c.lam_ge; omega))) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le t 5) (by positivity)).trans ?_
  exact_mod_cast (Nat.mul_le_mul_left _ (by rw [mul_pow, pow_succ' _ 5]; exact Nat.mul_le_mul_right _ a)).trans h.le
theorem scalePower_mul_lt (a t : ℕ) {i i' : ℕ} (h : i < i') : ∀ᶠ j in c.UU, a * c.LP i j * c.τ j ^ t < c.LP i' j := ((c.τ_Q t).const a).lt.mono fun j u => by
  have p : 0 < c.Q j := by omega
  rw [mul_right_comm]
  exact ((Nat.mul_lt_mul_right (pow_pos p _)).2 u).trans_le ((pow_succ' _ _).ge.trans (Nat.pow_le_pow_right p (by nlinarith [c.lam_ge])))
theorem two_le_scalePower {i} (h : 0 < i) : ∀ᶠ j in c.UU, 2 ≤ c.LP i j := (scalePower_mul_lt 1 0 h).mono fun j h => Nat.succ_le_of_lt (by simpa [LP] using h)
theorem lin_add (j) (b b' : c.Co j → ℤ) : c.lin j (b + b') = c.lin j b + c.lin j b' := by ext; simp [lin, add_mul, Finset.sum_add_distrib]
theorem lin_bd : ∀ᶠ j in c.UU, ∀ (b : c.Co j → ℤ) ω, (∀ s, |b s| ≤ c.LP 4 j) → |c.lin j b ω| ≤ (c.τ j * l : ℕ) * c.LP 8 j := by
  filter_upwards [μ_LP, co_τ.lt] with j u t b ω h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (c.LP 4 j * (l * c.LP 4 j : ℕ) : ℤ) fun s _ => ?_).trans ?_)
  · have : NeZero (c.μ s.1 j) := ⟨(c.μ_pos _ _).ne'⟩
    rw [abs_mul]
    exact mul_le_mul (h s) (by rw [ξ, iv, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le.trans (u _).2) (abs_nonneg _) (by positivity)
  · rw [nsmul_eq_mul]
    exact_mod_cast (Nat.mul_le_mul_right _ t.le).trans_eq (by unfold LP; ring)
theorem lin_co : ∀ᶠ j in c.UU, ∀ b s, ∃ ω, c.lin j b ω = b s := by
  filter_upwards [μ_LP, two_le_scalePower two_pos] with j u t b s
  have : ∀ s : c.Co j, Fact (1 < c.μ s.1 j) := fun s => ⟨t.trans (u _).1⟩
  have := (U.unif_coords (β := fun s : c.Co j => c.μ s.1 j) (fun s => (this s).1) (l := fun s => c.nc j s) fun _ _ z => by
    simpa using (c.nc j).2 (congrArg Prod.snd z)).2 (Pi.single s 1)
  obtain ⟨ω, e⟩ := not_forall.1 fun z => absurd ((prob_eq_zero_of_forall_not z).symm.trans this) (by positivity)
  refine ⟨ω, (Finset.sum_eq_single s (fun s' _ z => ?_) (by simp)).trans ?_⟩ <;> simp [ξ, iv, congrFun (not_not.1 e), ZMod.val_one, *]
abbrev IntegerVectorData (ι : ExponentialSizeIndexSets c.b) := ∀ j, ι.ι j → c.Co j → ℤ
def VectorDataBound (i : ℕ) (w : IntegerVectorData ι) : Prop := ∀ᶠ j in c.UU, ∀ s ω, |c.lin j (w j s) ω| ≤ (c.τ j * i : ℕ) * c.LP 8 j
variable (G : ℕ → ℕ) (𝓘 : ℕ → Finset Name) (f : ℕ → NameSampleSpace → ℤ)
def FamilyOfVectorData (w : IntegerVectorData ι) : U.IndexedVariables ι := fun j s => c.star G j + (c.lin j (w j s) + f j)
variable (c) in
def StarredFamilyCondition : Prop := ∀ᶠ j in c.UU, DependsOn (f j) (𝓘 j : Set Name) ∧ (∀ ω, |f j ω| ≤ c.LP 8 j) ∧ ∀ s : c.Co j, nm (c.μ s.1 j) (c.nc j s) ∈ 𝓘 j
variable {G 𝓘 f} {i : ℕ} {w : IntegerVectorData ι}
theorem lin_dep {j} (h : ∀ s : c.Co j, nm (c.μ s.1 j) (c.nc j s) ∈ 𝓘 j) (b) : DependsOn (c.lin j b) (𝓘 j : Set Name) := fun _ _ e =>
  Finset.sum_congr rfl fun s _ => by simp only [ξ, iv, coord, e _ (h s)]
theorem StarredFamilyCondition.bdd (h : c.StarredFamilyCondition 𝓘 f) (b : VectorDataBound i w) : Bdd 𝓘 fun j s => c.lin j (w j s) + f j := by
  filter_upwards [h, b, scalePower_mul_lt (i + 1) 1 (show 8 < 9 by omega), c.τ_pos] with j h b u p s
  refine ⟨fun _ _ e => congrArg₂ (· + ·) (lin_dep h.2.2 _ e) (h.1 e), fun ω => (abs_add_le _ _).trans ((add_le_add (b s ω) (h.2.1 ω)).trans ?_)⟩
  exact_mod_cast le_trans (by nlinarith [Nat.le_mul_of_pos_left (c.LP 8 j) p]) u.le
theorem t9 : ∀ᶠ j in c.UU, (c.LP 9 j : ℝ) / c.LP 10 j ≤ (c.lg j)⁻¹ ^ 5 := inv_t (by simpa using scalePower_mul_lt 1 6 (show 9 < 10 by omega))
variable (κ : c.Kit) {r : ℕ} (hr : r < 2 * k) (h : c.StarredFamilyCondition 𝓘 f) (g : ∀ j, nm (c.LP 10 j) (G j) ∉ 𝓘 j)
variable (c r) in
abbrev ν₁ (t j : ℕ) : ℕ := c.Q j ^ r * (c.sc 4 j * c.τ j ^ (c.C + t))
variable (c r) in
def bo : BoxFamily c.b fun j => c.Co j := c.ofEventuallyLtPow (c.ν₁ r 1) _ (co_τ.lt.mono fun _ => le_of_lt) (sτ_Q _ r)
theorem eventually_isUnit_boxValueMatrix : ∀ᶠ j in c.UU, IsUnit (BoxValueMatrix ((c.bo r).n j) (0 : c.Co j → c.F.L j)) := .of_forall fun _ => isUnit_boxValueMatrix_zero _ fun _ _ p _ => Nat.cast_ne_zero.2 p.ne'
include g in
theorem adm {V : U.IndexedVariables ι} (b : Bdd 𝓘 V) : U.AdmI c.lg (c.LP 10) (ι := ι) fun j s => c.star G j + V j s := by
  filter_upwards [b, t9, two_le_scalePower (show 0 < 10 by omega)] with j b t u s
  exact adm_star u (g j) (b s).1 (fun ω => by exact_mod_cast (b s).2 ω) t
include hr
theorem eventually_box_le_pow : ∀ᶠ j in c.UU, ∀ v, (c.bo r).n j v ≤ c.Q j ^ (2 * k) := (sτ_Q (c.C + 1) r).mono fun j h _ =>
  le_trans h (Nat.pow_le_pow_right (Nat.pos_of_ne_zero fun z => by simp [z] at h) hr)
theorem starredAtom_family_condition : VectorDataBound (ι := (c.bo r).ix) l fun j s v => (s v : ℕ) := by
  filter_upwards [lin_bd, eventually_box_le_pow hr, c.Q_top.eventually_gt_atTop 0] with j a b p s ω
  exact a _ ω fun v => by rw [Nat.abs_cast]; exact_mod_cast (s v).2.le.trans ((b v).trans (Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega))))
theorem VectorDataBound.sh (b : VectorDataBound i w) : VectorDataBound (ι := (c.bo r).ix.mul ι) (i + l) fun j y v => w j y.2 v + (y.1 v : ℕ) := by
  filter_upwards [b, starredAtom_family_condition hr] with j b b' y ω
  exact (congrArg abs (congrFun (lin_add j (w j y.2) fun v => (y.1 v : ℕ)) ω)).trans_le ((abs_add_le _ _).trans ((add_le_add (b _ ω) (b' _ ω)).trans_eq (by push_cast; ring)))
omit hr in
abbrev ord (c : Rc A 𝕂 k ℛ 𝒞) (r j : ℕ) : ℕ := c.Q j ^ r * c.τ j ^ (2 * c.C) + 1
omit hr in
def mdD (K : ℕ → Type) [∀ j, Field (K j)] (w : IntegerVectorData ι) (r : ℕ) : U.IndexedModules K (fun j => c.Co j) (c.ord r) ι where
  w := w
  φ j := (diagonalRingHom _ _).comp (av fun v s => (w j s v : K j))
  blk := .of_forall fun j => ⟨fun v y z n _ => by rw [show y = z from by_contra fun e => n (diagonal_apply_ne _ e)], fun v => by
    rw [RingHom.comp_apply, evalAt_X₂]; exact (congr_left_arg HPow.hPow (sub_self _)).trans (zero_pow (Nat.succ_ne_zero _))⟩
omit hr in
theorem twI_one {K τ : ℕ → Type} [∀ j, Field (K j)] {i} (m : U.IndexedModules K τ i ι) (D) : U.TwI m m (fun _ => 1) D := fun η e => .of_forall fun j =>
  ⟨⊤, by rw [finrank_top, Module.finrank_fintype_fun_eq_card]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith), fun _ _ _ _ => by rw [one_mulVec, one_mulVec]⟩
include h g
theorem st_red : ∀ᶠ P in c.mostP, (∀ᶠ j in c.UU, IsUnit (BoxValueMatrix ((c.bo r).n j) (0 : c.Co j → (P j).k))) ∧ ∃ ζ : ∀ j, (c.Co j → ℤ) → (A.res (P j).p).M.F,
    (∀ ι (w : IntegerVectorData ι), (Tight _ fun j s => ζ j (w j s)) ∧ ∀ i, VectorDataBound i w → c.red P (κ.st r (FamilyOfVectorData G f w)) = (c.pl P).S.par fun j s => ζ j (w j s)) ∧
    ∀ ι (m m' : U.IndexedModules (fun j => (P j).k) _ (c.ord r) ι) θ, IsQuasiIsomorphism₂ θ → U.TwI m m' θ (c.ν₁ r 0) →
      (c.pl P).S.op θ ((c.pl P).S.par fun j y => ζ j (m.w j y)) = (c.pl P).S.par fun j y => ζ j (m'.w j y) := by
  filter_upwards [κ.atP r hr, inP] with P a p
  have s : U.IsLogPrimeScale c.b (fun j => (P j).p) c.lg := ⟨c.tendsto_logScale_atTop₃, (2 * c.lam : ℕ), by
    filter_upwards [p, scalePower_mul_lt 7 0 one_pos, scalePower_mul_lt 2 0 one_lt_two] with j p u u'
    exact ⟨le_trans (by simpa [LP] using u.le) p.1, (Real.log_le_log (Nat.cast_pos.2 (P j).p.2.pos) (by exact_mod_cast p.2.trans (by simpa using u'.le))).trans_eq (Real.log_pow _ _)⟩⟩
  have q : ∀ᶠ j in c.UU, c.Q j ^ (2 * k) ≤ (P j).p.1 := (p.and (c.Q_top.eventually_gt_atTop 0)).mono fun j p => (Nat.pow_le_pow_right p.2 (by first | omega | (have := c.lam_ge; omega))).trans p.1.1
  refine ⟨(q.and (eventually_box_le_pow hr)).mono fun j q => isUnit_boxValueMatrix_zero _ fun v a p l => res_ne _ p (l.trans_le ((q.2 v).trans q.1)), ?_⟩
  have e : ∀ᶠ j in c.UU, ∃ E : NameSampleSpace → M1 (c.Co j) → ZMod ((P j).p.1 ^ 1), JetTheory.Unif E ∧
      ∀ w, U.Hat (c.lg j) (fun (_ : Unit) ω => U.tay (E ω) w (eM _ none)) fun _ => c.star G j + (c.lin j w + f j) := by
    filter_upwards [h, p, μ_LP, two_le_scalePower (show 0 < 10 by omega), inv_t (show ∀ᶠ j in c.UU, c.LP 8 j * _ < _ by simpa using scalePower_mul_lt 1 6 (show 8 < 10 by omega)),
      inv_t (u := fun j => card (c.Co j) + 1) (u' := (c.τ · ^ 8)) ((co_τ.lt.and (c.τ_top.eventually_gt_atTop 1)).mono fun j a =>
        (Nat.mul_le_mul_right _ a.1).trans_lt ((pow_succ' _ _).ge.trans_lt (Nat.pow_lt_pow_right a.2 (by first | omega | (have := c.lam_ge; omega))))),
      scalePower_mul_lt 2 8 one_lt_two, scalePower_mul_lt 1 0 (show 2 < 10 by omega), c.τ_pos, c.tendsto_logScale_atTop₃.eventually_ge_atTop 2, s.2.choose_spec] with j h p u t t₁ t₂ b b' o o' s
    have b : (P j).p.1 ^ 1 * c.τ j ^ 8 ≤ c.LP 2 j := (Nat.mul_le_mul_right _ (by simpa using p.2)).trans b.le
    obtain ⟨E, a, a'⟩ := hat_star t (g j) h.1 (r := c.LP 8 j) (fun ω => by exact_mod_cast h.2.1 ω) ((P j).p.1 ^ 1) (by simpa using (P j).p.2.two_le)
      (b.trans (by simpa using b'.le)) (fun v => ⟨b.trans (u v.1).1, h.2.2 v⟩) (fun _ _ z => by simpa using (c.nc j).2 z) (pow_pos o _)
    refine ⟨E, a, fun w => ⟨U.unif_inst (U.unif_unit (starredAtom_degreeOne_eq c.𝒮₁ s.1 0 0 0 a w).1), fun _ => ⟨JetTheory.Vars.loc₂ (U.loc_iv _ _)
      (JetTheory.Vars.loc₂ ⟨_, lin_dep h.2.2 w⟩ ⟨_, h.1⟩ (· + ·)) (· + ·), (a' w).trans ((add_le_add (by exact_mod_cast t₂) t₁).trans ?_)⟩⟩⟩
    rw [← two_mul, pow_succ' _ 4, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).2 o')
  obtain ⟨E, e⟩ := eventually_dependent_choice e
  have cv := fun ι (m m' : U.IndexedModules (fun j => (P j).k) _ (c.ord r) ι) θ q' t => κ.cv P c.lg (c.wa r) (c.wb r) _ (fun _ => M1 _) 1 (c.ν₁ r 0) _ 1 1 E ι ι m m' θ _ s le_rfl (by
    filter_upwards [e, q, sτ_Q c.C r, co_τ.lt, c.tau_le_log_and_log_lt_tau_add_one, c.eventually_logScale_le₂, c.τ_top.eventually_ge_atTop (2 ^ κ.C + 2), c.Q_top.eventually_gt_atTop 0] with j e q u b t t' o o'
    have C := κ.C_le
    have p : 0 < c.τ j := by omega
    have y : c.lg j ^ κ.C ≤ (c.τ j ^ (c.C - 1) : ℕ) := (pow_le_pow_left₀ (le_trans (Nat.cast_nonneg _) t.1) t' _).trans (by
      exact_mod_cast (mul_pow _ _ _).trans_le ((Nat.mul_le_mul_right _ (by first | omega | (have := c.lam_ge; omega))).trans ((pow_succ' _ _).ge.trans (Nat.pow_le_pow_right p (by first | omega | (have := c.lam_ge; omega))))))
    have z : (c.ord r j : ℝ) * c.lg j ^ κ.C ≤ c.wa r j := (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)).trans (by
      have : c.ord r j ≤ c.Q j ^ r * c.τ j ^ (2 * c.C) * c.τ j := by unfold ord; nlinarith [Nat.mul_pos (pow_pos o' r) (pow_pos p (2 * c.C)), Nat.zero_le (2 ^ κ.C)]
      unfold wa a₀
      exact_mod_cast (Nat.mul_le_mul_right _ this).trans_eq (by rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add]; congr 2; omega))
    refine ⟨(Nat.cast_le.2 b.le).trans t.1, by simp, (le_mul_of_one_le_left (pow_nonneg (le_trans (Nat.cast_nonneg _) t.1) _) (by simp [ord]; positivity)).trans z, isLowerSet_degreeOneMonomials.1, isLowerSet_degreeOneMonomials.2,
      (mul_le_mul_of_nonneg_left (y.trans (Nat.cast_le.2 (Nat.pow_le_pow_right p (Nat.sub_le _ _)))) (by positivity)).trans_eq (by simp [mul_assoc]),
      u.trans_le ((Nat.pow_le_pow_right o' hr).trans q), z, U.unif_inst e.1⟩) q' t fun _ _ => rfl
  refine ⟨fun j s => U.zs c.𝒮₁ (P j).p (c.lg j) (c.wa r j) (c.wb r j) (fun α : M1 (c.Co j) => 1 - ∑ v, α.1 v) fun α ω => U.tay (E j ω) s α,
    fun ι w => ?_, fun ι m m' θ q t => (cv ι m m' θ q t).2⟩
  have t := (cv ι (mdD (fun j => (P j).k) w r) _ _ .one (twI_one _ _)).1
  refine ⟨t, fun i b => (a _ _ (adm g (h.bdd b))).trans (par_nr (c.pl P).S t fun ε p => ?_).symm⟩
  filter_upwards [e, s.2.choose_spec, (U.atomSumsOnJointHats_holds c.𝒮₁ c.b _ c.lg Unit (fun _ => 1) s).2 ε p] with j e s z y
  rw [(starredAtom_degreeOne_eq c.𝒮₁ s.1 _ _ _ e.1 _).2, dist_comm]
  simpa [finsetBoxSum, mdD] using z _ _ _ _ (e.2 (w j y))
end Rc

end TranscendenceDegreeOne.E
