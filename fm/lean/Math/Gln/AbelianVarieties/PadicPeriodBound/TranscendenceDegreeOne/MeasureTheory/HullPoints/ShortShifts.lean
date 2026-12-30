import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.AtomsAtSmallPrime
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.JetsAsFamilies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsInReading

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
open JetTheory.FiniteVariables U TE
open JetTheory (rs)
variable {σ : Type} [Fintype σ]
theorem point_unit_mul_eq_of_uniform {w : ℕ} {𝒮 : PrimeJetSystems A w} {q : Nat.Primes} {t a b : ℝ} {E : σ → NameSampleSpace → ZMod (q.1 ^ w)} {d : σ → ℕ} (h : 7 ≤ q.1) (u : U.JointlyUniform E) (l : ∀ α, d α ≤ w) (n : (ZMod (q.1 ^ w))ˣ) :
    U.zc 𝒮 q t (cf _ w a b d) (fun α ω => n * E α ω) = U.zc 𝒮 q t (cf _ w a b d) E := by
  have := (depthJetSum_laws (𝒮 q h).1 (a := a) (b := b)).tri d E 0 (fun _ => n) 0 u l (by simp)
  have e : (fun α ω => n * E α ω + ∑ γ, (0 : Matrix σ σ _) α γ * E γ ω) = fun α ω => n * E α ω := funext₂ fun _ _ => add_eq_left.2 (Finset.sum_eq_zero fun _ _ => zero_mul _)
  exact (congrArg _ e).symm.trans ((scaledJetSum_eq_smul_comb h this.1).trans ((congrArg _ this.2).trans (scaledJetSum_eq_smul_comb h u).symm))
theorem norm_boxSum_renaming_smul {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (g : Ren) (z : ℕ → W.M.F) (M) : nrm (boxSum (fun i => g • z i) M) = nrm (boxSum z M) := by
  have : boxSum (fun i => g • z i) M = g • boxSum z M := by
    induction M with
    | zero => exact (W.mv_zero _).symm
    | succ M ih => exact (congrArg (· ⊞₂ _) ih).trans (W.mv_box _ _ _).symm
  rw [this, nrm, nrm, ← _root_.dist_smul g (boxSum z M)]; exact congrArg _ (W.mv_zero _).symm
def xi {M : ℕ} (r : ℕ) (z : Fin M × σ → ℤ) (α : σ) : ℤ := if h : r < M then z (⟨r, h⟩, α) else 0
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {σ' : Type} [Fintype σ'] {ι : ExponentialSizeIndexSets c.b} {D : σ → ℕ} {Γ : ℕ → Type} {Y : ∀ j, NameSampleSpace → Γ j} {E E' : Hwq v ι σ}
theorem inner_residuePoint_nonneg (I : c.WindowInRange v) (u : JetFamilyCondition E) : 0 ≤ ip (jetPointAtPlace D E) (jetPointAtPlace D E') := le_inner_limit_of_eventually_le _ (tight_jetPoint_at_place I) (tight_jetPoint_at_place I) (u.mono fun _ u => inner_scaledJetSum_nonneg u.1 scaledJetSum_fixed)
theorem norm_sq_boxSum_residuePoint_shift_le (I : c.WindowInRange v) (l : ∀ α, D α ≤ 2 * k) (u : ∀ᶠ a in ae ι, U.JointlyUniform (E a.1 a.2) ∧ Indep (tup E a.1 a.2) (Y a.1)) (u' : ∀ᶠ a in ae ι, U.JointlyUniform (E' a.1 a.2) ∧ Indep (tup E' a.1 a.2) (Y a.1))
    {n : ∀ j, ZMod (pw v (2 * k) j)} (hn : ∀ᶠ j in c.UU, IsUnit (n j)) (f : ℕ → ∀ j, Γ j → σ → ZMod (pw v (2 * k) j)) (M) :
    nrm (boxSum (fun i => jetPointAtPlace D fun j s α ω => E j s α ω + n j * f i j (Y j ω) α) M) ^ 2 ≤ nrm (boxSum (fun i => jetPointAtPlace D fun j s α ω => E' j s α ω + f i j (Y j ω) α) M) ^ 2 := by
  have p := fun F : ℕ → Hwq v ι σ => limit_boxSum_of_tight (c.pl v).S M fun i _ => tight_jetPoint_at_place I (D := D) (E := F i)
  simp only [jetPointAtPlace]
  rw [← (p _).2, ← (p _).2, ← coneInner_self, ← coneInner_self]
  refine inner_limit_le_of_pointwise_le _ _ (p _).1 (p _).1 (p _).1 (p _).1 fun ε e => ?_
  filter_upwards [u, u', ae_lev hn, p7 I] with a u u' ⟨w, hw⟩ q
  have s := u.2.shear u.1 fun _ => MulAction.toPerm w⁻¹
  obtain ⟨g, o, o'⟩ := JetTheory.ShiftOrder.exists_conj u'.1 s.1 u'.2 s.2
  rw [coneInner_self, coneInner_self, ← norm_boxSum_renaming_smul g fun i => zl D (fun j s α ω => E' j s α ω + _) _ _]
  refine le_add_of_le_of_nonneg (le_of_eq (congrArg (nrm · ^ 2) (congrArg (boxSum · M) (funext fun i => ?_)))) e.le
  have t := (JetTheory.ShiftOrder.shift u'.1 u'.2 (f i a.1)).1
  refine Eq.symm ((renaming_smul_scaledJetSum q t g).trans ((point_unit_mul_eq_of_uniform q (t.variableMap₃ g) l w).symm.trans (congrArg _ (funext₂ fun α ω => ?_))))
  change (w : ZMod (pw v (2 * k) a.1)) * (E' a.1 a.2 α _ + f i a.1 (Y a.1 _) α) = _
  rw [show E' a.1 a.2 α _ = _ from congrFun (congrFun o ω) α, show Y a.1 _ = _ from congrFun o' ω, mul_add, hw]
  exact congrArg (· + _) (hw ▸ w.mul_inv_cancel_left _)
theorem norm_sq_boxSum_extension_bound (I : c.WindowInRange v) (e : σ' ↪ σ) [DecidablePred (· ∈ Set.range e)] {X : IntegerVariableFamily ι σ} {X' : ℕ → IntegerVariableFamily ι σ} (h : IntegerFamilyCondition v X) (h' : ∀ r, IntegerFamilyCondition v (X' r)) (w : IsUniformHatOf c.lg E X) (i : ∀ᶠ a in ae ι, Indep (tup E a.1 a.2) (Y a.1))
    (f : ℕ → ∀ j, Γ j → σ' → ZMod (pw v (2 * k) j)) {M} (l : ∀ r < M, ∀ α, Sml c.lg fun j s ω => (X j s α ω : ZMod (pw v (2 * k) j)) + Function.extend e (f r j (Y j ω)) 0 α - X' r j s α ω) :
    nrm (boxSum (fun r => zp v D (X' r)) M) ^ 2 = M ^ 2 * nrm (zp v (fun α => if α ∈ Set.range e then 0 else D α) X) ^ 2 +
      nrm (boxSum (fun r => jetPointAtPlace (D ∘ e) fun j s α ω => E j s (e α) ω + f r j (Y j ω) α) M) ^ 2 := by
  refine (congrArg (nrm · ^ 2) (boxSum_congr_of_lt₂ fun r m => integerPoint_eq_box_residuePoint_shift I e (h' r) w i (f r) (l r m))).trans ((sum_prod convex_firstJetSet convex_secondJetSet (orth (E := fun j s (α : {α // α ∉ Set.range e}) => E j s α.1)
    (Z := fun j s => pair (Y j) fun ω α => E j s (e α) ω) ((w.1.and i).mono fun a u => ?_)) M fun r _ => ⟨?_, subset_of_funOf ?_ (jetPoint_mem_firstJetSet I)⟩).trans
    (congrArg (· + _) ((sum_const _ _).trans (congrArg (_ * nrm · ^ 2) (integerPoint_eq_residuePoint I h w).symm))))
  · exact ((u.2.symm.mono (funOf_refl _) fun _ _ z => Prod.ext (funext fun _ => congrFun z _) (funext fun _ => congrFun z _)).assoc
      (indep_of_uniform u.1 (e := fun α : {α // α ∉ Set.range e} => α.1) (e' := e) (Subtype.val_injective.sumElim e.injective fun a a' z => a.2 ⟨a', z.symm⟩))).2
  · exact Set.mem_of_eq_of_mem (residuePoint_eq_comp_embedding I (jetFamilyCondition_of_whole w) (.subtype (· ∉ Set.range e)) fun α n => ⟨⟨α, fun z => n (if_pos z)⟩, rfl⟩) (jetPoint_mem_firstJetSet I)
  · exact fun j _ _ _ z => funext fun α => congrArg₂ (· + ·) (congrFun (Prod.mk.inj z).2 α) (congrArg (f r j · α) (Prod.mk.inj z).1)
theorem reduction_boxSum {y : ℕ → c.K.S.X ι} {z : ℕ → ∀ v, (c.pl v).S.X ι} (h : ∀ i, y i ∈ c.BoundedElements₂ (c.sc 1) ι ∧ ∀ᶠ v in c.most, c.red v (y i) = z i v) (M) :
    boxSum y M ∈ c.BoundedElements₂ (c.sc 1) ι ∧ ∀ᶠ v in c.most, c.red v (boxSum y M) = boxSum (z · v) M := by
  induction M with
  | zero => exact ⟨(c.isCone_boundCone _ _).zero, .of_forall fun v => nrm_eq_zero.1 (((c.red_sh v ι).2.1 _).trans nrm_zero)⟩
  | succ M ih => exact ⟨(c.isCone_boundCone _ _).box ih.1 (h M).1, ((red_box (most_le 1 c.sc_D') ih.1 (h M).1).and (ih.2.and (h M).2)).mono fun _ e => e.1.trans (congrArg₂ _ e.2.1 e.2.2)⟩
theorem fz_t {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) {C} (h : c.HasLogEntropyBound C Y) : Tight W (ι := ι) fun j _ => U.sc (c.lg j) • FZ (W j) (Y j) :=
  tight_of (C := √C) (by
    filter_upwards [h.2, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j a o _
    rw [nrm_smul, JetModuleSystems.S.Cx.sc_mul o, div_le_iff₀ (Real.sqrt_pos.2 o), ← Real.sqrt_mul' _ o.le]
    exact Real.le_sqrt_of_sq_le ((JetTheory.norm_sq_varFiltration (h.1 j)).trans_le a)) fun j _ => ⟨_, _, JetTheory.plus_F (h.1 j), rfl⟩
def BoxesWithCopies.Ξ (ξ : c.BoxesWithCopies σ) (M j : ℕ) (ω : NameSampleSpace) (a : Fin M × σ) : ℤ := iv (coord (ξ.m j) (ξ.e j (a.1, a.2))) ω
variable (ξ : c.BoxesWithCopies σ) (M : ℕ)
theorem BoxesWithCopies.Ξ_dep (j) : DependsOn (ξ.Ξ M j) ((Finset.univ.biUnion fun i : Fin M => ξ.I i j : Finset Name) : Set Name) := fun _ _ z => funext fun a => by
  simp only [BoxesWithCopies.Ξ, iv, coord, z _ (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨a.1, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ a.2)⟩))]
theorem BoxesWithCopies.hat : ∀ᶠ j in c.UU, ∀ (N : ℕ) [NeZero N] (B : σ → NameSampleSpace → ℤ), N * c.τ j ^ 4 ≤ ξ.m j → Indep (fun ω α => B α ω) (ξ.Ξ M j) → ∃ F : Fin M × σ → NameSampleSpace → ZMod N, U.JointlyUniform F ∧
    ∀ a, JetTheory.pr (fun ω => F a ω ≠ rs N (fun ω => B a.2 ω + xi a.1 (ξ.Ξ M j ω) a.2) ω) ≤ (c.lg j)⁻¹ ^ 2 := by
  filter_upwards [ξ.ok, c.eventually_log_le_tau_sq, c.τ_pos, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j two g p o N _ B l i
  have : NeZero (ξ.m j) := ⟨by omega⟩
  obtain ⟨F, u, i, b⟩ := hats (β := fun _ => ξ.m j) N (unif_coords (l := fun a : Fin M × σ => ξ.e j (a.1, a.2)) (fun _ => two) fun a a' z =>
      have := Prod.mk.inj ((ξ.e j).injective (congrArg Prod.snd z)); Prod.ext (Fin.ext this.1) this.2)
    (i.symm.mono (fun _ _ z => funext fun a => ZMod.val_injective _ (Nat.cast_injective (congrFun z a))) (funOf_refl _)) fun _ => (Nat.le_mul_of_pos_right _ (pow_pos p _)).trans l
  refine ⟨fun a ω => F a ω + B a.2 ω, unif_inst (JetTheory.ShiftOrder.shift u i fun z a => z a.2).1, fun a => (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => by
    simp [z, JetTheory.rs, xi, BoxesWithCopies.Ξ, add_comm]).trans ((b a).trans ?_)⟩
  rw [inv_pow, div_le_iff₀ (by positivity), le_inv_mul_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ o.le g 2).trans_eq (pow_mul _ _ _).symm) (Nat.cast_nonneg _)).trans (by exact_mod_cast l)
theorem BoxesWithCopies.star {C : ℕ} (h : ∀ᶠ j in c.UU, ξ.m j ≤ c.Q j ^ C) : ∀ᶠ j in c.UU, ∃ B : σ → NameSampleSpace → ℤ, Indep (fun ω α => B α ω) (ξ.Ξ M j) ∧
    (∀ r α, U.Adm (c.lg j) (c.Q j ^ (C + (8 * k + 5))) fun ω => B α ω + xi r (ξ.Ξ M j ω) α) ∧ ∀ (N : ℕ) [NeZero N], N ≤ c.Q j ^ (2 * k + 1) → ∃ E : σ → NameSampleSpace → ZMod N,
      (U.JointlyUniform E ∧ Indep (fun ω α => E α ω) (ξ.Ξ M j)) ∧ ∀ r, U.Hat (c.lg j) (fun α ω => E α ω + (xi r (ξ.Ξ M j ω) α : ZMod N)) fun α ω => B α ω + xi r (ξ.Ξ M j ω) α := by
  filter_upwards [h, ξ.ok, c.Q_top.eventually_ge_atTop 2, c.tendsto_logScale_atTop₃.eventually_gt_atTop 0] with j h two q o
  have t : c.lg j ≤ c.Q j := Real.log_le_self (Nat.cast_nonneg _)
  have β2 : 2 ≤ c.Q j ^ (C + (8 * k + 5)) := q.trans (Nat.le_self_pow (by omega) _)
  have : NeZero (c.Q j ^ (C + (8 * k + 5))) := ⟨by omega⟩
  obtain ⟨X, x⟩ := new_X (σ := σ) β2 ⟨_, ξ.Ξ_dep M j⟩
  have u : U.JointlyUniform (X 0) := (x 1).1.sub (Prod.mk_right_injective 0)
  have i : Indep (fun ω α => X 0 α ω) (ξ.Ξ M j) := (x 1).2.symm.mono (fun _ _ z => funext fun α => congrFun z (0, α)) (funOf_refl _)
  have i' := fun r α => i.mono (funOf_comp _ (· α)) (funOf_comp _ (xi r · α))
  have l := fun r α => JetTheory.Vars.loc₂ (u.row α).1 (i' r α).2.1 fun x y => (x.val : ℤ) + y
  refine ⟨fun α => iv (X 0 α), i.mono (fun _ _ z => funext fun α => congrArg (fun x : ZMod _ => (x.val : ℤ)) (congrFun z α)) (funOf_refl _), fun r α => adm_of_near β2 (JetTheory.ShiftOrder.shift (u.row α) (i' r α) Int.cast).1 (l r α)
    ((JetTheory.prob_wrap_le (u.row α) (i' r α) (m := (c.Q j ^ C : ℕ)) fun ω => ?_).trans (U.inv_le o t (by positivity) (by positivity) ?_)), fun N _ b => ?_⟩
  · simp only [Function.comp, xi]; split_ifs
    · exact_mod_cast (abs_of_nonneg (intValue_coord_nonneg_and_lt two ω).1).trans_le ((intValue_coord_nonneg_and_lt two ω).2.le.trans (Nat.cast_le.2 h))
    · simp
  · exact_mod_cast (pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨E, a, a', e⟩ := hats (β := fun _ => _) N (unif_inst u) i fun _ => b.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨E, ⟨unif_inst a, a'⟩, fun r => ⟨unif_inst (JetTheory.ShiftOrder.shift a a' fun z α => (xi r z α : ZMod N)).1, fun α => ⟨l r α, (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => by
    simp [z, JetTheory.rs]).trans ((e α).trans (U.inv_le o t (by positivity) (by positivity) ?_))⟩⟩⟩
  exact_mod_cast (Nat.mul_le_mul_right _ b).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
theorem BoxesWithCopies.sum (S : c.Sha) (h : HullContext c V) {d n} (d0 : d ≠ 0) (s : HullContext.ShortBoxesTimesUnit c d ξ.m n) : ∀ᶠ v in c.most, ∃ E : Hwq v ι σ, (∀ᶠ a in ae ι, U.JointlyUniform (E a.1 a.2) ∧ Indep (tup E a.1 a.2) (ξ.Ξ M a.1)) ∧
    nrm (boxSum (fun r => jetPointAtPlace (fun _ => d) fun j s α ω => E j s α ω + (xi r (ξ.Ξ M j ω) α : ZMod (pw v (2 * k) j))) M) ^ 2 ≤ card σ * d * h.s2 * M := by
  obtain ⟨l, C, s⟩ := s
  obtain ⟨x, p, sh, pb, px⟩ := S d l (C + (8 * k + 5)) (by omega)
  obtain ⟨B, b⟩ := (ξ.star M (s.mono fun _ a => a.2.1)).choice
  obtain ⟨w, rfl⟩ : ∃ w : Win PeriodBoundConeSystems.Rat, (fun j => (w j).p) = p := let ⟨w, e⟩ := skolem.1 fun j => exists_rat_place_over_prime₂ (p j); ⟨w, funext e⟩
  let Z (r : ℕ) : IntegerVariableFamily ι σ := fun j _ α ω => B j α ω + xi r (ξ.Ξ M j ω) α
  have hE : ∀ v, c.WindowInRange v → ∃ E : Hwq v ι σ, (∀ᶠ a in ae ι, U.JointlyUniform (E a.1 a.2) ∧ Indep (tup E a.1 a.2) (ξ.Ξ M a.1)) ∧ ∀ r, IntegerFamilyCondition v (Z r) ∧
      IsUniformHatOf c.lg (fun j s α ω => E j s α ω + (xi r (ξ.Ξ M j ω) α : ZMod (pw v (2 * k) j))) (Z r) := fun v I =>
    let ⟨E, e⟩ := Filter.skolem.1 ((b.and (I.eventually_windowPower_bounds₂ (2 * k))).mono fun j a => a.1.2.2 (pw v (2 * k) j) a.2.2.2)
    ⟨fun j _ => E j, ae_all (e.mono fun _ a _ => a.1), fun r => ⟨ae_all (e.mono fun _ a _ => ⟨_, a.2 r⟩), .of I.sc (ae_all (e.mono fun _ a _ => a.2 r))⟩⟩
  have t := fun a : ℕ × σ => x.tight ι fun j s => Z a.1 j s a.2
  have m := fun a : ℕ × σ => x.mem ι fun j s => Z a.1 j s a.2
  have ry : ∀ᶠ v in c.most, ∀ a : ℕ × σ, c.red v (c.K.S.par fun j s => x.y j (Z a.1 j s a.2)) = zp v (fun _ : Unit => d) fun j s _ => Z a.1 j s a.2 :=
    sh.mono fun v e a => e ι _ (b.mono fun _ z _ => z.2.1 _ _)
  have rY : ∀ r, _ ∧ ∀ᶠ v in c.most, c.red v (finsetBoxSum Finset.univ fun α => c.K.S.par fun j s => x.y j (Z r j s α)) = zp v (fun _ => d) (Z r) := fun r => (red_boxF (most_le 1 c.sc_D') Finset.univ fun α => m (r, α)).imp_right fun e => by
    filter_upwards [e, ry, most_in] with v e e' I
    simp only [zp, zq, jetSum_eq_of_coefficients] at e' ⊢
    exact ((limit_intJetSum_eq_finsetBoxSum I.sc (fun _ => sum_jetCoeff_le_one _) _ ((hE v I).choose_spec.2 r).1).trans (e.trans (JetTheory.finsetBoxSum_congr₃ fun α _ => e' (r, α))).symm).symm
  let W := c.g.K₀.globalLocalSystemOfLaws c.g.hK₀ c.g.w₀
  have tr : ∀ {z z'}, Tight _ (ι := ι) z → Tight _ z' → ip (W.S.par z) (W.S.par z') = ip (c.K.S.par z) (c.K.S.par z') := fun a a' =>
    le_antisymm (inner_limit_le_of_pointwise_le _ _ a a' a a' fun _ e => .of_forall fun _ => le_add_of_nonneg_right e.le) (inner_limit_le_of_pointwise_le _ _ a a' a a' fun _ e => .of_forall fun _ => le_add_of_nonneg_right e.le)
  have tr' : ∀ {z y y'}, Tight _ (ι := ι) z → W.S.par z = y → c.K.S.par z = y' → nrm y' ^ 2 = nrm y ^ 2 := fun a e e' => by rw [← e, ← e', ← coneInner_self, ← coneInner_self, tr a a]
  have : ∀ j, Nonempty {F : Fin M × σ → NameSampleSpace → ZMod ((w j).p.1 ^ d) // Loc fun ω a => F a ω} := fun _ => ⟨0, ∅, fun _ _ _ => rfl⟩
  obtain ⟨F, hF⟩ := Filter.skolem.1 (show ∀ᶠ j in c.UU, ∃ F : {F : Fin M × σ → NameSampleSpace → ZMod ((w j).p.1 ^ d) // Loc fun ω a => F a ω}, U.JointlyUniform F.1 ∧
      ∀ a, JetTheory.pr (fun ω => F.1 a ω ≠ rs _ (fun ω => B j a.2 ω + xi a.1 (ξ.Ξ M j ω) a.2) ω) ≤ (c.lg j)⁻¹ ^ 2 by
    filter_upwards [ξ.hat M, b, pb, s] with j a b q s
    obtain ⟨F, u⟩ := a ((w j).p.1 ^ d) _ (((Nat.mul_le_mul_left _ (Nat.le_self_pow d0 _)).trans ((mul_pow _ _ _).ge.trans (Nat.pow_le_pow_left q.1 _))).trans s.1) b.1
    exact ⟨⟨F, u.1.1⟩, u⟩)
  let T (s : Set (ℕ × σ)) (j) (ω : NameSampleSpace) (a : Fin M × σ) := if (a.1.1, a.2) ∈ s then (F j).1 a ω else 0
  have kT : ∀ {s j ω ω'}, T s j ω = T s j ω' ↔ ∀ a : Fin M × σ, (a.1.1, a.2) ∈ s → (F j).1 a ω = (F j).1 a ω' :=
    ⟨fun z a m => (if_pos m).symm.trans ((congrFun z a).trans (if_pos m)), fun z => funext fun a => if_ctx_congr .rfl (z a) fun _ => rfl⟩
  have tT := fun s => fz_t (ι := ι) (Y := T s) (fun j => A.res (w j).p) (C := 1 + card (Fin M × σ) * d) ⟨fun j => (F j).2.funOf fun _ _ z => funext fun a => by simp only [T, congrFun z a], by
    filter_upwards [pb, c.tendsto_logScale_atTop₃.eventually_ge_atTop 1] with j q o
    refine (JetTheory.H_mono (F j).2 fun _ _ z => funext fun a => by simp only [T, congrFun z a]).trans ((H_le (F j).2).trans ?_)
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, add_mul, one_mul, mul_assoc]
    gcongr
    exact Real.log_le_log (Nat.cast_pos.2 (w j).p.2.pos) (Nat.cast_le.2 q.2)⟩
  have key := sum_short (r := W.red w) ⟨(W.red_lip w ι).1, (W.red_lip w ι).2.1⟩ (y := fun a => W.S.par fun j s => x.y j (Z a.1 j s a.2)) (M := M) (K := card σ * d * h.s2)
    (P := fun s => (W.Z w).par fun j _ => U.sc (c.lg j) • FZ _ (T s j)) (fun a a' => ?_) (fun s s' o => ?_) (fun a r => ?_) fun r => ?_
  · have q := fun {F} (W : GlobalLocalConeSystem A c.b F) r => limit_finsetBoxSum_of_tight W.S Finset.univ fun α => t (r, α)
    have q' := fun {F} (W : GlobalLocalConeSystem A c.b F) => limit_boxSum_of_tight W.S M fun r _ => (q W r).1
    have o := fun {F} (W : GlobalLocalConeSystem A c.b F) => (q' W).2.trans (boxSum_congr_of_lt₂ fun r _ => (q W r).2)
    replace key := (tr' (q' W).1 (o W) (o c.g.toGlobalLocalConeSystem)).trans_le key
    filter_upwards [(reduction_boxSum rY M).2, most_in] with v e I
    obtain ⟨E, a, a'⟩ := hE v I
    exact ⟨E, a, le_of_eq_of_le (congrArg (· ^ 2) ((congrArg nrm (e.trans (boxSum_congr_of_lt₂ fun r _ => integerPoint_eq_residuePoint I (a' r).1 (a' r).2)).symm).trans ((c.red_sh v ι).2.1 _))) key⟩
  · obtain ⟨v, ⟨e, e'⟩, I⟩ := ((ry.and (red_iso (most_le 1 c.sc_D') (m a) (m a'))).and most_in).exists
    obtain ⟨E, -, u⟩ := hE v I
    have i := fun α : σ => Function.injective_of_subsingleton fun _ : Unit => α
    have z := fun a : ℕ × σ => (e a).trans (integerPoint_eq_residuePoint I (Eventually.mono (u a.1).1 fun _ ⟨_, k⟩ => ⟨_, k.sub (i a.2)⟩) ((u a.1).2.sub (i a.2)))
    have k : ∀ y y' : c.K.S.X ι, dist (c.red v y) (c.red v y') = dist y y' → ip (c.red v y) (c.red v y') = ip y y' := fun y y' q => by
      rw [HCone.ip, HCone.ip, q, (c.red_sh v ι).2.1, (c.red_sh v ι).2.1]
    exact (inner_residuePoint_nonneg I (jetFamilyCondition_of_whole ((u a.1).2.sub (i a.2)))).trans_eq ((congrArg₂ _ (z a) (z a')).symm.trans ((k _ _ e').trans (tr (t a) (t a')).symm))
  · have f : ∀ᶠ j in c.UU, _ := hF.mono fun j u => JetTheory.varFiltration_pair (W := A.res (w j).p) (show Indep (T s j) (T s' j) from
      (indep_of_uniform u.1 (e := fun a : {a : Fin M × σ // (a.1.1, a.2) ∈ s} => a.1) (e' := fun a : {a : Fin M × σ // (a.1.1, a.2) ∈ s'} => a.1) (Subtype.val_injective.sumElim Subtype.val_injective
        fun a a' e => Set.disjoint_left.1 o a.2 (e ▸ a'.2))).mono (fun _ _ z => funext fun a => if_ctx_congr .rfl (fun m => congrFun z ⟨a, m⟩) fun _ => rfl)
        fun _ _ z => funext fun a => if_ctx_congr .rfl (fun m => congrFun z ⟨a, m⟩) fun _ => rfl)
    refine ⟨(par_ae _ (tT _) ((tT _).box (tT _)) (ae_all (f.mono fun j f _ => ?_))).trans (Sys.par_box _ _ _ (tT _) (tT _)),
      inner_limit_eq_of_tendsto _ (tT _) (tT _) (tendsto_const_nhds.congr' (ae_all (f.mono fun j f _ => ((coneInner_smul_smul _ _ _ _).trans (mul_eq_zero_of_right _ f.2)).symm)))⟩
    exact (congrArg _ ((show FZ _ (T (s ∪ s') j) = FZ _ (pair (T s j) (T s' j)) from JetTheory.varFiltration_congr (fun _ _ z => kT.2 fun a m =>
      m.elim (kT.1 (Prod.mk.inj z).1 a) (kT.1 (Prod.mk.inj z).2 a)) fun _ _ z => Prod.ext (kT.2 fun a m => kT.1 z a (.inl m)) (kT.2 fun a m => kT.1 z a (.inr m))).trans f.1)).trans (smul_box _ _ _)
  · refine (W.red_par w ι _ (t a)).trans (par_nr _ (tT _) fun ε e => ?_).symm
    filter_upwards [px ε e, hF, b] with j q u b _
    refine (dist_comm _ _).trans_le (le_of_eq_of_le (congrArg (dist _ <| _ • ·) (show FZ _ (T {a} j) = FZ _ ((F j).1 (⟨_, r⟩, a.2)) from JetTheory.varFiltration_congr (fun _ _ z => kT.2 fun a' m => ?_)
      fun _ _ z => kT.1 z _ rfl)) (q _ _ (b.2.1 _ _) (u.1.row (⟨_, r⟩, a.2)).1 (u.2 _)))
    obtain rfl : _ = a := m
    exact z
  · obtain ⟨v, e, I⟩ := ((rY r).2.and most_in).exists
    have q := fun {F} (W : GlobalLocalConeSystem A c.b F) => limit_finsetBoxSum_of_tight W.S Finset.univ fun α => t (r, α)
    refine (tr' (q W).1 (q W).2 (q c.g.toGlobalLocalConeSystem).2).ge.trans <| ((congrArg (· ^ 2) (((c.red_sh v ι).2.1 _).symm.trans (congrArg nrm e))).trans ((coneInner_self _).symm.trans
      (gram_limit_eq_sum_min I ((hE v I).choose_spec.2 r).1 h.s2_eq fun _ => ⟨l, l⟩))).trans_le (by simp)
end Rc
open Rc
theorem shortShift_of_hull {c : Rc A 𝕂 k ℛ 𝒞} (h : HullContext c V) (S : c.Sha) (L : c.Nms V) (H : h.Hul) : h.Sho := fun σ _ N ξ d n z s o f => by
  obtain rfl | d0 := eq_or_ne d 0
  · simp
  have l : HullContext.DepthCondition k fun _ : σ => d := fun _ => s.1
  have g := fun i => (L.gd N _ (fit_of_off_of_low L o (lo_x (TE.big N) ξ (s.2.choose_spec.mono fun _ a => ⟨a.2.1, a.2.2.1⟩) 0) i)).1
  have g₀ := gd_G L N
  refine le_of_eq_of_le ?_ (var_le (x := fun i => h.hp false (fun _ => d) (N.G + ξ.x V n i)) (m := nrm (h.hp true (fun _ => d) N.G) ^ 2) (K := card σ * d * h.s2) (fun i => ?_) fun M => ?_)
  · have : ∑ y : TaylorIndex₂ k V σ, dp false (fun _ => d) y = ∑ y : TaylorIndex₂ k V σ, dp true (fun _ => d) y + ∑ _p : σ, d := by
      rw [Fintype.sum_of_injective _ (e₀ V σ c.pos).injective _ (Function.extend (e₀ V σ c.pos) (fun _ => d) 0) (fun _ m => Function.extend_apply' _ _ _ m)
        fun _ => ((e₀ V σ c.pos).injective.extend_apply _ _ _).symm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [ext_e₀]; unfold dp; split_ifs <;> simp_all
    simp only [← coneInner_self, H.gram _ _ _ _ _ l l (g 0), H.gram _ _ _ _ _ l l g₀, min_self, this]
    simp [add_mul]
  · refine (congrArg₂ _ (f 0 i).symm (H.ren _ _ _ _ (ξ.sw 0 i) l (g 0) (g i) (ae_eq ?_)).symm).trans ((c.K.S.rename_iso (ξ.sw 0 i)).cone_inner_map_map _ _)
    filter_upwards [(g 0).ae 1 one_pos, rename_eq_of_keeps (swap_keeps_of_off L o 0 i) (dep_G L N), L.sw ξ 0 i] with j a e e'
    exact ⟨a.1.variableMap₅ _, (congrArg₂ (· + ·) e (e'.2.1 n 0)).trans (by rw [Equiv.swap_apply_left]; rfl)⟩
  obtain ⟨v, ⟨⟨a, a'⟩, E', u', b⟩, I⟩ := (((((IsLocalReading.bS h.sq (fun i => H.rq false l (g i)) M).nrm h.sq).and ((H.rq true l g₀).nrm h.sq)).and (ξ.sum (ι := c.O h.e) M S h d0 s)).and most_in).exists
  obtain ⟨E, w, i⟩ := (g₀.hq I (associatedPoint _ h.e)).exists_residue_family_indep I (Z := fun j _ => ξ.Ξ M j) (ae_all ((eventually_all.2 fun r : Fin M => o r).mono fun j o r =>
    (JetTheory.indep_of_disjoint ((L.lo N).2 j) (ξ.Ξ_dep M j) ((Finset.disjoint_biUnion_right _ _ _).2 fun r _ => (o r).symm)).mono (fun _ _ z => by simp only [Vsn, taylorCoeffAt₂, z]) (funOf_refl _)))
  rw [a, a', dp_t c.pos, norm_sq_boxSum_extension_bound I (e₀ V σ c.pos) (g₀.hq I _) (fun i => (g i).hq I _) w i (fun r j x α => n j * xi r x α) fun r m α => (Sml.const c.tendsto_logScale_atTop₃ fun _ _ => ()).mono
    (.of_forall fun a ω ω' _ => (taylorCoeff_add_extend_sub_eq_zero _ _ _ _ _ _ fun _ => by simp [xi, m, BoxesWithCopies.Ξ]).trans (taylorCoeff_add_extend_sub_eq_zero _ _ _ _ _ _ fun _ => by simp [xi, m, BoxesWithCopies.Ξ]).symm)]
  refine add_le_add_right (le_trans ?_ b) _
  rw [show dp false (fun _ => d) ∘ e₀ V σ c.pos = fun _ => d from funext fun _ => by simp [dp, e₀]]
  refine norm_sq_boxSum_residuePoint_shift_le I l (((w.sub (e₀ V σ c.pos).injective).1.and i).mono fun _ a => ⟨a.1, a.2.mono (fun _ _ z => funext fun _ => congrFun z _) (funOf_refl _)⟩) u' ?_ (fun r j x α => xi r x α) M
  filter_upwards [s.2.choose_spec, I] with j s I
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.1 (v j).p.2).coprime_iff_not_dvd.2 (s.2.2.2 _ I)).pow_left
theorem hull_short_shifts : HullShortStatement := fun k A dg 𝒮 𝒮₁ => (atoms_at_small_prime k A dg 𝒮 𝒮₁).mono fun _ a 𝕂 ℛ 𝒞 _ _ _ _ c e₁ e₂ e₃ e₄ _ _ h L _ H => shortShift_of_hull h (a 𝕂 ℛ 𝒞 c e₁ e₂ e₃ e₄) L H

end TranscendenceDegreeOne.E
