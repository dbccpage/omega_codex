import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.JetEstimates
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Vb
open Cu FiniteVariables
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {n l : ℕ}
def md (n l : ℕ) (g : ℕ → Ren) (u : W.M.F) : ℝ := DD (th K n l) (fun x => g (x.1 + (x.2 + 1)) • u) fun x => g x.1 • u
variable (T : OneLevelFiltrationLaws W)
include T
theorem inner_directSum_renaming_smul {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → Ren) (u v : W.M.F) : ip (ds fun x => g x • u) (ds fun x => g x • v) = ip u v := by
  simp only [T.directSum_inner, inner_smul_invariant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 card_ne_zero)
theorem norm_directSum_renaming_smul {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → Ren) (u : W.M.F) : nrm (ds fun x => g x • u) = nrm u :=
  (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 (by rw [← coneInner_self, ← coneInner_self, inner_directSum_renaming_smul T])
variable (hK : ∀ c : ℕ, 0 < c → c ≤ n + l → (c : K) ≠ 0) {z : ℤ → W.M.F} {ν : ℕ} {ε R η e : ℝ} {g : ℕ → Ren}
  (hz : ∀ s d : ℕ, s ≤ n + l + 1 → dist (g s • z d) (z (s + d : ℕ)) ≤ e)
include hK hz
theorem meanDeviation_le (h : Cv1 z ν (l + 1) ε R) (k : 2 * ν ≤ η * (n + 1)) : md n l g (z 0) ≤ ε + R * √η + 2 * e :=
  (familyDist_le_add_two_mul T (bij_unit (th_unit hK)) (fun x => hz _ 0 (by have := x.1.2; have := x.2.2; omega))
    fun x => (dist_comm _ _).trans_le (hz _ 0 (by have := x.1.2; omega))).trans (add_le_add_left (jet₁ hK h k) _)
theorem inner_le_mean_add_deviation (h : Cv1 z ν 1 ε R) (ln : l ≤ n) (k : 3 * ν ≤ η * (l + 1)) (u : W.M.F) :
    ip u (z 0) ≤ (∑ x : JetLineIndex n l, ip u (z (x.2 + 1 : ℕ))) / card (JetLineIndex n l) + md n l g u * nrm (z 0) + nrm u * (ε + R * √η + 2 * e) := by
  have v := bij_unit (isUnit_jetLineMatrix hK)
  have b := bij_unit ((isUnit_jetLineMatrix hK).mul (th_unit hK))
  have a₁ : DD _ (fun x : JetLineIndex n l => g (x.1 + (x.2 + 1)) • z 0) (fun x : JetLineIndex n l => g x.1 • z (x.2 + 1 : ℕ)) ≤ _ :=
    (familyDist_le_add_two_mul T b (fun x => hz _ 0 (by have := x.1.2; have := x.2.2; omega))
      fun x => (dist_comm _ _).trans_le (hz _ _ (by have := x.1.2; omega))).trans (add_le_add_left (jet₂ hK h ln k) _)
  have a₂ := matrixDistance_mul_le T (bij_unit (th_unit hK)) v (fun x => g (x.1 + (x.2 + 1)) • u) (fun x => g x.1 • u) fun x => g x.1 • u
  rw [DD, DD, DD, T.operator_directSum _ _ (fun x : JetLineIndex n l => g x.1 • u) v fun x y h => by
    rw [by_contra fun e : x.1 ≠ y.1 => h (mul_eq_zero_of_left (one_apply_ne e) _)], dist_self, add_zero] at a₂
  have i := T.op_iso _ b
  have a₃ := map_coneInner i.1 i.zero (ds fun x : JetLineIndex n l => g (x.1 + (x.2 + 1)) • u) (ds fun x => g (x.1 + (x.2 + 1)) • z 0)
  have a₄ : nrm (op (vb K n l * th K n l) (ds fun x : JetLineIndex n l => g (x.1 + (x.2 + 1)) • z 0)) = nrm (z 0) := by
    rw [nrm, ← i.zero, i.1.dist_eq]; exact norm_directSum_renaming_smul T _ _
  have a₅ := T.directSum_inner (fun x : JetLineIndex n l => g x.1 • u) fun x => g x.1 • z (x.2 + 1 : ℕ)
  simp only [inner_smul_invariant] at a₅
  rw [inner_directSum_renaming_smul T] at a₃
  rw [← a₃, ← a₅, ← a₄, ← norm_directSum_renaming_smul T (fun x : JetLineIndex n l => g x.1) u]
  have c₁ := (product_sub_product_le (ds fun x : JetLineIndex n l => g x.1 • u) _ _).trans (mul_le_mul_of_nonneg_left a₁ (nrm_nonneg _))
  have c₂ := (product_sub_product_le (op (vb K n l * th K n l) (ds fun x : JetLineIndex n l => g (x.1 + (x.2 + 1)) • z 0)) _ _).trans
    (mul_le_mul_of_nonneg_left a₂ (nrm_nonneg _))
  rw [coneInner_comm, coneInner_comm _ (ds _)] at c₂
  unfold md DD; linarith
end
theorem mv_d {𝒬 I H} (m : TwoPresentations 𝒬 I H) {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (T : OneLevelFiltrationLaws W) (h : ∀ e, IsUnit (intCastMatrix₂ K (m.t e))) (u : W.M.F) :
    m.d u = DD (intCastMatrix₂ K (m.t false) * (intCastMatrix₂ K (m.t true))⁻¹) (fun s => m.g true s • u) fun s => m.g false s • u := by
  have b := fun e => bij_unit (isUnit_nonsing_inv_iff.2 (h e))
  rw [TwoPresentations.d, ← (T.op_iso _ (bij_unit (h false))).1.dist_eq, ← T.op_mul _ _ (bij_unit (h false)) (b _), ← T.op_mul _ _ (bij_unit (h false)) (b _),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h _)), T.op_one]
theorem d_red (hT : BasicLawsStatement) {A : Arith} {dg : Degree A} {C} (k : HeightReductionLaws dg C) {𝒬 I H} (m : TwoPresentations 𝒬 I H) {q} (hq : q ∈ 𝒬) (u : A.M.F) :
    m.d (A.reduceFiltration q u) ≤ m.d (W := A.toLeveledPartitionPartyModel) u := by
  have : ∀ e, op (intCastMatrix₂ _ (m.t e))⁻¹ (ds fun s => m.g e s • A.reduceFiltration q u) = rd q (op (intCastMatrix₂ ℚ (m.t e))⁻¹ (ds fun s => m.g e s • u)) := fun e => by
    obtain ⟨a, b⟩ := k.rd_op q _ (m.bij e q hq)
    have u₁ := mulVec_injective_iff_isUnit.1 a.1
    have u₂ := mulVec_injective_iff_isUnit.1 (m.bij e q hq).1
    refine ((hT _ _).op_iso _ (m.bij e q hq)).1.injective ?_
    rw [← b, ← (hT _ _).op_mul _ _ a (bij_unit (isUnit_nonsing_inv_iff.2 u₁)), ← (hT _ _).op_mul _ _ (m.bij e q hq) (bij_unit (isUnit_nonsing_inv_iff.2 u₂)),
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u₁), mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u₂), (hT _ _).op_one, (hT _ _).op_one, k.reduction_directSum₂]
    simp only [k.red_rn]
  obtain ⟨e, -, r⟩ := k.reduction_eq_filtrationMap q (Fin (m.n + 1))
  rw [TwoPresentations.d, this, this, r]
  exact (e.lip.dist_le_mul _ _).trans_eq (one_mul _)
theorem kb {q : Nat.Primes} {m : ℕ} (h : m < q.1) (c : ℕ) (a : 0 < c) (b : c ≤ m) : (c : Kbar q) ≠ 0 := fun e =>
  Nat.not_dvd_of_pos_of_lt a (b.trans_lt h) ((CharP.cast_eq_zero_iff _ q.1 c).1 e)
theorem mk_mv (hT : BasicLawsStatement) (A : Arith) {𝒬 : Finset Nat.Primes} {I H} {n l : ℕ} {t : ℝ} (g : ℕ → Ren) (hg : ∀ s, Renaming (g s).1 I) (hq : ∀ q ∈ 𝒬, n + l < q.1)
    (h : Real.log (n + l + 1) ≤ t) (h₁ : (2 * n + l + 2) * t ≤ H) (h₂ : 4 * t ^ 2 ≤ H) :
    ∃ m : TwoPresentations 𝒬 I H, ∀ q ∈ 𝒬, ∀ u : (A.res q).M.F, m.d u = md n l g u := by
  let e : Fin (n * l + n + l + 1) ≃ JetLineIndex n l := equivOfCardEq (by simp; ring)
  have u := fun x q a => tt_unit (K := Kbar q) (kb (hq q a)) x
  have n0 := n.cast_nonneg (α := ℝ)
  have l0 := l.cast_nonneg (α := ℝ)
  refine ⟨⟨_, fun b s => g (if b then (e s).1 + ((e s).2 + 1) else (e s).1), fun b => (tt n l b).submatrix e e, fun _ _ => hg _, ⟨?_, fun b x y => ?_⟩,
    fun b q a => bij_sub (bij_unit (u b q a)) e e⟩, fun q a v => ?_⟩
  · have : Real.log ((n * l + n + l : ℕ) + 1) ≤ 2 * t := (Real.log_le_log (y := (n + l + 1) ^ 2) (by positivity) (by push_cast; nlinarith)).trans
      (by rw [Real.log_pow]; push_cast; linarith)
    exact (pow_le_pow_left₀ (Real.log_nonneg (by simp; positivity)) this 2).trans (by linarith)
  · have : |(tt n l b (e x) (e y) : ℝ)| ≤ (n + l + 1) ^ (2 * n + l + 2) := by exact_mod_cast ent_tt le_rfl b _ _
    refine this.trans ?_
    rw [← Real.exp_log (show (0 : ℝ) < n + l + 1 by positivity), ← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast; exact (mul_le_mul_of_nonneg_left h (by positivity)).trans h₁
  · refine (mv_d _ (hT _ _) (fun b => by exact mulVec_injective_iff_isUnit.1 (bij_sub (bij_unit (u b q a)) e e).1) v).trans ?_
    rw [md, ← matrixDistance_submatrix (hT _ _) (bij_unit (th_unit (kb (hq q a)))) e e,
      th, ← submatrix_mul_equiv _ _ _ e, ← inv_submatrix_equiv]
    rfl
theorem vars {β β' : ℕ} (h : 2 ≤ β') (h' : β' ≤ β) (l J M : ℕ) (I' : Finset Name) : ∃ (I : Finset Name) (g : Fin J → ℕ → Ren), Disjoint I I' ∧
    (∀ I'' ⊇ I, ∀ i s, Renaming (g i s).1 (insert (nm β l) I'')) ∧ ∀ (m : ℕ) [NeZero m], m ≤ β' → ∃ E : Option (Fin J) → NameSampleSpace → ZMod m,
      JetTheory.Unif (fun ω α => E α ω) ∧ pr (fun ω => E none ω ≠ JetTheory.rs m (iv (coord β l)) ω) ≤ m / β' ∧ ∀ i (s d : ℕ), s ≤ M →
        pr (fun ω => variableMap₂ (g i s) (fun ω => E none ω + (d : ℤ) * E (some i) ω) ω ≠ E none ω + ((s + d : ℕ) : ℤ) * E (some i) ω) ≤ 4 * (m / β') + M * β' / β := by
  haveI : NeZero β' := ⟨by omega⟩
  haveI : NeZero β := ⟨by omega⟩
  obtain ⟨k, k₁, k₂⟩ := fresh_names (Fin J) (fun _ => β') (insert (nm β l) I')
  have ne : ∀ i, nm β l ≠ nm β' (k i) := fun i e => k₁ i (e ▸ Finset.mem_insert_self _ _)
  choose g g₁ _ g₃ g₄ using fun i (s : ℕ) => shift_on (I := {nm β l, nm β' (k i)}) (Vars.unif_coord_one (h.trans h') l) (Vars.indep_coord (ne i))
    ((Vars.dependsOn_coord β l).mono (by simp)) ((Vars.dependsOn_coord β' _).mono (by simp)) (fun x => s * x.val) (m := s * β') fun ω => by
      push_cast; rw [abs_of_nonneg (by positivity)]; gcongr; exact (ZMod.val_lt _).le
  refine ⟨Finset.univ.image fun i => nm β' (k i), g, Finset.disjoint_left.2 fun x a b => ?_, fun I a i s => (g₁ i s).mono ?_, fun m _ hm => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a; exact k₁ i (Finset.mem_insert_of_mem b)
  · exact Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (a (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  haveI : ∀ α : Option (Fin J), NeZero (α.elim β fun _ => β') := fun α => by cases α <;> assumption
  have U := unif_coords (β := fun α : Option (Fin J) => α.elim β fun _ => β') (fun α => by cases α; exacts [h.trans h', h]) (l := fun α => α.elim l k)
    fun α γ e => by
      cases α <;> cases γ
      exacts [rfl, (ne _ e).elim, (ne _ e.symm).elim, congrArg _ (k₂ e)]
  obtain ⟨E, u, -, e⟩ := hats m U (Vars.indep_const U.1) fun α => by cases α; exacts [hm.trans h', hm]
  have β0 : (0 : ℝ) < β' := Nat.cast_pos.2 (by omega)
  have e₀ : pr (fun ω => E none ω ≠ JetTheory.rs m (iv (coord β l)) ω) ≤ m / β' := (e none).trans (by change (m : ℝ) / β ≤ _; gcongr)
  refine ⟨E, u, e₀, fun i s d hs => ?_⟩
  have e₁ : pr (fun ω => E (some i) ω ≠ JetTheory.rs m (iv (coord β' (k i))) ω) ≤ m / β' := e (some i)
  have lc := fun α => ((unif_pi_iff.1 u).1 α).1
  have e₂ := (parts_lemma122 (g i s) (lc none) ((loc_iv β l).comp (Int.cast : ℤ → ZMod m))).trans_le e₀
  have e₃ := (parts_lemma122 (g i s) (lc (some i)) ((loc_iv β' (k i)).comp (Int.cast : ℤ → ZMod m))).trans_le e₁
  have e₄ := (g₄ i s).trans (show _ ≤ (M : ℝ) * β' / β by gcongr)
  have o : ∀ {A B : NameSampleSpace → Prop} {a b : ℝ}, pr A ≤ a → pr B ≤ b → pr (fun ω => A ω ∨ B ω) ≤ a + b := fun x y =>
    (Vars.prob_le_add₃ fun _ a b => not_or.2 ⟨a, b⟩).trans (add_le_add x y)
  refine (Vars.prob_mono₄ fun ω n => ?_).trans ((o (o (o e₀ e₁) (o e₂ e₃)) e₄).trans_eq (by ring))
  by_contra! c
  obtain ⟨⟨⟨c₀, c₁⟩, c₂, c₃⟩, c₄⟩ := c
  have c₅ := congrFun (g₃ i s) ω
  simp only [Function.comp, JetTheory.rs, iv] at c₀ c₁ c₂ c₃ c₄ c₅ n
  rw [c₂, c₃, c₄, c₅, c₀, c₁] at n
  exact n (by push_cast; ring)
end Vb

end JetModuleSystems.U
