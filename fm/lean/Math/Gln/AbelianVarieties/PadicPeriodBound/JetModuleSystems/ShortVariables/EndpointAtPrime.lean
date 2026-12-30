import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.Mean
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07
import Gln.AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping
import Gln.AbcConjecture.Foundations.JetTheory.Order

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace Sh
variable {Γ Δ : Type} {K : Type} [Field K] {W : LeveledPartitionPartyModel K}
theorem H_card [Fintype Γ] {Z : NameSampleSpace → Γ} (h : Loc Z) : JetTheory.H Z ≤ Real.log (card Γ) := by
  obtain ⟨I, h⟩ := h
  rw [entropy_eq_finiteEntropy_extend h]; exact AbcFoundations.FiniteEntropy₂.H_le_log_card _
theorem cond_le {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {k : NameSampleSpace → ℕ} {n : ℕ} (l : Loc Z') (lk : Loc k) (b : ∀ ω, k ω < n) (f : FunOf Z (pair Z' k)) :
    JetTheory.H (pair Z Z') - JetTheory.H Z' ≤ Real.log n ∧ JetTheory.H (pair Z' Z) - JetTheory.H Z' ≤ Real.log n := by
  have l' : Loc fun ω => (⟨k ω, b ω⟩ : Fin n) := lk.funOf fun _ _ e => Fin.ext e
  have a := (H_mono l' (Z' := k) fun _ _ e => congrArg Fin.val e).trans (H_card l')
  rw [Fintype.card_fin] at a
  have := H_pair_le l lk
  have c := H_mono (l.pair lk) (Z' := pair Z Z') fun _ _ e => Prod.ext (f _ _ e) ((Prod.ext_iff.1 e).1)
  have d := H_mono (l.pair lk) (Z' := pair Z' Z) fun _ _ e => Prod.ext ((Prod.ext_iff.1 e).1) (f _ _ e)
  constructor <;> linarith
theorem fz_congr {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (a : FunOf Z Z') (b : FunOf Z' Z) : FZ W Z = FZ W Z' := by
  have : Setoid.ker Z = Setoid.ker Z' := Setoid.ext fun x y => ⟨b x y, a x y⟩
  unfold FZ; rw [this]
theorem mean_flat (z : FzLaws W) [Fintype Γ] {J : ℕ} (J0 : 0 < J) {Y : NameSampleSpace → Δ} {G : NameSampleSpace → Fin J → Γ} (u : JetTheory.Unif G) (i : Indep G Y) :
    ∃ m : W.M.F, nrm m ^ 2 = JetTheory.H Y + Real.log (card Γ) / J ∧ dist m (FZ W Y) ^ 2 = Real.log (card Γ) / J ∧
      ∀ x L, (∀ a, L ≤ ip x (FZ W (pair Y (G · a)))) → L ≤ ip x m := by
  obtain ⟨u1, u2⟩ := (unif_pi_iff (E := fun a ω => G ω a)).1 u
  let Γ' : Option (Fin J) → Type := fun o => o.elim Δ fun _ => Γ
  let Z : ∀ o, NameSampleSpace → Γ' o := fun o => match o with | none => Y | some a => (G · a)
  obtain ⟨𝒦, f, m, o, -⟩ := z.flat Z ⟨by rintro (_ | a); exacts [i.2.1, (u1 a).1], fun c => by
    rw [Fintype.prod_option, mul_comm]
    refine (prob_congr₂ fun ω => ?_).trans ((i.2.2 (fun a => c (some a)) (c none)).trans
      (congrArg (· * _) ((prob_congr₂ fun ω => funext_iff).trans (u2.2 fun a => c (some a)))))
    exact Option.forall.trans (and_comm.trans (and_congr_left' funext_iff.symm))⟩
  have e : ∀ a, FZ W (pair Y (G · a)) = FZ W (Z none) ⊞₂ FZ W (Z (some a)) := fun a =>
    (varFiltration_pair (i.symm.mono (funOf_refl _) (funOf_comp G (· a)))).1
  have n0 : ip (FZ W (Z none)) (FZ W (Z none)) = JetTheory.H Y := (coneInner_self _).trans (z.nrm Y i.2.1).1
  have n1 : ∀ a b, ip (FZ W (Z (some a))) (FZ W (Z (some b))) = if a = b then Real.log (card Γ) else 0 := fun a b => by
    split_ifs with k
    · subst k; exact (coneInner_self _).trans ((z.nrm _ (u1 a).1).1.trans (u1 a).H)
    · exact o (some a) (some b) (by simpa using k)
  have mb := fun a => f.box _ (m none) _ (m (some a))
  have J1 : (J : ℝ) ≠ 0 := by positivity
  have p0 : ∀ a, ip (FZ W (Z none)) (FZ W (Z none) ⊞₂ FZ W (Z (some a))) = JetTheory.H Y := fun a => by
    rw [f.add _ (m none) _ (m (some a)) _ (m none), n0, o none (some a) (by simp), add_zero]
  have p1 : nrm ((J : ℝ≥0)⁻¹ • finsetBoxSum Finset.univ fun a => FZ W (Z none) ⊞₂ FZ W (Z (some a))) ^ 2 = JetTheory.H Y + Real.log (card Γ) / J := by
    rw [← coneInner_self, coneInner_smul_smul, f.inner_boxF_boxF_eq_sum (fun a _ => mb a) fun a _ => mb a]
    have : ∀ a b, ip (FZ W (Z none) ⊞₂ FZ W (Z (some a))) (FZ W (Z none) ⊞₂ FZ W (Z (some b))) = JetTheory.H Y + if b = a then Real.log (card Γ) else 0 :=
      fun a b => by rw [f.add _ (m none) _ (m (some b)) _ (mb a), coneInner_comm, p0, coneInner_comm, f.add _ (m none) _ (m (some a)) _ (m (some b)), o (some b) none (by simp), zero_add, n1]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  refine ⟨_, p1, ?_, fun x L h => ?_⟩
  · rw [dist_sq_eq, p1, (z.nrm Y i.2.1).1, coneInner_comm, coneInner_smul_right, show FZ W Y = FZ W (Z none) from rfl, f.inner_finsetBoxSum (m none) fun a _ => mb a]
    simp only [p0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  · have := (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (h a).trans_eq (congrArg _ (e a))).trans (inner_finsetBoxSum x _ _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [coneInner_smul_right]; push_cast; rwa [le_inv_mul_iff₀ (by positivity)]
theorem dig (p P a x : ℕ) : a + p * x = a % (p * P) + p * (x % P) + p * P * (a / (p * P) + x / P) := by
  conv_lhs => rw [← Nat.mod_add_div a (p * P), ← Nat.mod_add_div x P]
  ring
theorem eq_of {M n n' : ℕ} (a : n % M = n' % M) (b : n / M = n' / M) : n = n' := by
  rw [← Nat.mod_add_div n M, a, b, Nat.mod_add_div]
theorem residue_eq_iff_val_mod_eq {q m : ℕ} (X : NameSampleSpace → ZMod q) (ω ω') : JetTheory.rs m (iv X) ω = JetTheory.rs m (iv X) ω' ↔ (X ω).val % m = (X ω').val % m := by
  simp only [JetTheory.rs, iv, Int.cast_natCast]; exact ZMod.natCast_eq_natCast_iff' _ _ _
end Sh
open Sh
namespace CompanionConfiguration
variable {β β' : ℕ} (c : CompanionConfiguration β β') (J : ℕ)
abbrev X : NameSampleSpace → ZMod β := coord β c.l
def lo (P : ℕ) : NameSampleSpace → Fin J → ZMod P := fun ω i => JetTheory.rs P (iv (c.B i).Y) ω
theorem dX : DependsOn c.X (c.I 0 : Set Name) := (dependsOn_coord _ _).mono (by simpa using c.mem₀)
theorem companion_dependsOn (i) : DependsOn (c.B i).Y (c.I (i + 1) : Set Name) := (dependsOn_coord _ _).mono (by simpa using c.mem i)
theorem sub {J i : ℕ} (h : i ≤ J) : c.I i ⊆ c.all J := Finset.subset_biUnion_of_mem c.I (Finset.mem_range.2 (Nat.lt_succ_of_le h))
theorem bI (i) : (c.B i).I ⊆ c.I 0 ∪ c.I (i + 1) :=
  Finset.insert_subset (Finset.mem_union_left _ (c.lX i ▸ c.mem₀)) (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (c.mem i)))
theorem shear_fixes_companion (i s k) : variableMap₂ ((c.B i).g s) (c.B k).Y = (c.B k).Y := by
  rcases eq_or_ne k i with rfl | n
  · exact (c.B k).shiftCoordSnd s
  · exact Renaming.varMove_eq_of_disjoint ((c.B i).ren s) ((Finset.disjoint_union_left.2 ⟨c.disj (by omega), c.disj (by omega)⟩).mono_left (c.bI i)) (c.companion_dependsOn k)
theorem shear_shifts_variable (i s) : variableMap₂ ((c.B i).g s) c.X = sh c.X fun ω => s * iv (c.B i).Y ω := by have := (c.B i).gX s; rwa [c.lX i] at this
theorem iXY : Indep c.X fun ω (i : Fin J) => (c.B i).Y ω :=
  indep_of_disjoint c.dX (I' := Finset.univ.biUnion fun i : Fin J => c.I (i + 1))
    (fun _ _ e => funext fun i => c.companion_dependsOn i fun n h => e n (by simpa using ⟨i, h⟩)) ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => c.disj (by omega))
theorem unif [NeZero β] [NeZero β'] (h : 2 ≤ β) (h' : 2 ≤ β') : JetTheory.Unif (pair c.X fun ω (i : Fin J) => (c.B i).Y ω) :=
  unif_pair_iff.2 ⟨Vars.unif_coord_one h _, unif_pi_iff.2 ⟨fun _ => Vars.unif_coord_one h' _,
    indepF_of_disjoint (fun i : Fin J => c.companion_dependsOn i) fun a b n => c.disj fun e => n (Fin.ext (by omega))⟩, c.iXY J⟩
end CompanionConfiguration
theorem Sh.endpoint_at_prime_inner_bound {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (z : FzLaws W) {p P b β κ J : ℕ} (c : CompanionConfiguration β (P * b)) (J0 : 0 < J) (p0 : 0 < p) (P0 : 0 < P) (b2 : 2 ≤ b)
    (h₁ : p * P * b ≤ β) (h₂ : β ≤ κ * (p * P * b)) : ∃ m : W.M.F, nrm m ^ 2 ≤ Real.log (p * P : ℕ) + J * Real.log P + Real.log β / J ∧
      dist (projLivesOn {nm β c.l} m) (FZ W (JetTheory.rs (p * P) (iv c.X))) ≤ √(Real.log β / J) ∧
      ∀ x L, (∀ a < J, L ≤ ip x ((c.B a).g p • FZ W (pair c.X (c.lo J P)))) → L - 2 * nrm x * √(Real.log (2 * κ)) ≤ ip x m := by
  have M0 : 0 < p * P := by positivity
  have b1 : b ≤ P * b := Nat.le_mul_of_pos_left _ P0
  have b3 : b ≤ β := (Nat.le_mul_of_pos_left _ M0).trans h₁
  have κ0 : 0 < κ := Nat.pos_of_ne_zero fun e => by rw [e] at h₂; omega
  haveI : NeZero β := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  haveI : NeZero P := ⟨by omega⟩
  haveI : NeZero (p * P) := ⟨by omega⟩
  have u := c.unif J (by omega) (by omega)
  have u' := unif_equiv u (Equiv.ofBijective (fun x => ((fun i => (((x.2 i).val / P : ℕ) : ZMod b)), x.1, fun i => (((x.2 i).val : ℤ) : ZMod P)))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => by
      simp only [Prod.mk.injEq, funext_iff, Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at e
      refine Prod.ext e.2.1 (funext fun i => ZMod.val_injective _ (eq_of (e.2.2 i) ?_))
      simpa only [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt _))] using e.1 i, by simp [mul_pow]; ring⟩))
  obtain ⟨u1, u2, u3⟩ := (unif_pair_iff (E := fun ω (i : Fin J) => ((((c.B i).Y ω).val / P : ℕ) : ZMod b)) (E' := pair c.X (c.lo J P))).1 u'
  obtain ⟨v1, v2⟩ := u3.shear u1 fun y => Equiv.addLeft fun _ => ((y.1.val / (p * P) : ℕ) : ZMod b)
  have fy : FunOf (pair (JetTheory.rs (p * P) (iv c.X)) (c.lo J P)) (pair c.X (c.lo J P)) := fun _ _ e =>
    Prod.ext ((residue_eq_iff_val_mod_eq _ _ _).2 (by rw [show c.X _ = c.X _ from (Prod.ext_iff.1 e).1])) (Prod.ext_iff.1 e).2
  obtain ⟨m, m1, m2, m3⟩ := mean_flat z J0 v1 (v2.mono (funOf_refl _) fy)
  have lb : Real.log (card (ZMod b)) / J ≤ Real.log β / J := by rw [ZMod.card]; gcongr
  have lY := u2.1.funOf fy
  refine ⟨m, ?_, ?_, fun x L h => m3 x _ fun a => ?_⟩
  · have := H_card lY
    rw [card_prod, card_fun, ZMod.card, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow] at this
    linarith
  · have := lipschitz_dist_projLivesOn_le {nm β c.l} m (FZ W (pair (JetTheory.rs (p * P) (iv c.X)) (c.lo J P)))
    rw [projLivesOn_eq_proj (I₁ := Finset.univ.biUnion fun i : Fin J => c.I (i + 1)) ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ =>
      (c.disj (by omega)).mono_left (Finset.singleton_subset_iff.2 c.mem₀)) (dependsOn_coord _ _) (Z₁ := c.lo J P)
      (fun _ _ e => funext fun i => (residue_eq_iff_val_mod_eq _ _ _).2 (by rw [c.companion_dependsOn i fun n h => e n (by simpa using ⟨i, h⟩)])) ((z.nrm _ lY).2.2.1.mono fy),
      z.proj _ _ _ (fun _ _ e => (residue_eq_iff_val_mod_eq _ _ _).2 (by rw [show c.X _ = c.X _ from e])) (unif_pair_iff.1 u2).2.2.symm] at this
    exact this.trans (Real.le_sqrt_of_sq_le (m2.trans_le lb))
  · let n : NameSampleSpace → ℕ := fun ω => (c.X ω).val + p * ((c.B a).Y ω).val
    have ln : Loc n := u.1.comp fun y => y.1.val + p * (y.2 a).val
    have n2 : ∀ ω, n ω < 2 * β := fun ω => by
      have := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt ((c.B a).Y ω)) p0
      have := ZMod.val_lt (c.X ω)
      rw [mul_assoc] at h₁; simp only [n]; omega
    have e1 : variableMap₂ ((c.B a).g p) (pair c.X (c.lo J P)) = pair (fun ω => (n ω : ZMod β)) (c.lo J P) := funext fun ω =>
      Prod.ext ((congrFun (c.shear_shifts_variable a p) ω).trans (by simp [sh, iv, n])) (funext fun i => congrArg (fun y : ZMod (P * b) => ((y.val : ℤ) : ZMod P)) (congrFun (c.shear_fixes_companion a p i) ω))
    have l1 := e1 ▸ u2.1.variableMap₅ ((c.B a).g p)
    have l2 := lY.pair (v1.1.comp (· a))
    have k := h a a.2
    rw [(z.nrm _ u2.1).2.2.2.2, e1] at k
    have d := z.det _ _ l1 l2
    have c1 := (cond_le l1 (ln.comp (· / β)) (n := 2 * κ) (fun ω => (Nat.div_lt_of_lt_mul (mul_comm 2 β ▸ n2 ω)).trans_le (by omega))
      (Z := pair (pair (JetTheory.rs (p * P) (iv c.X)) (c.lo J P)) fun ω => (((c.X ω).val / (p * P) : ℕ) : ZMod b) + (((c.B a).Y ω).val / P : ℕ)) fun ω ω' e => by
      simp only [Prod.mk.injEq, ZMod.natCast_eq_natCast_iff', Function.comp] at e
      have q := eq_of e.1.1 e.2
      simp only [n] at q
      rw [dig p P, dig p P (c.X ω').val, (residue_eq_iff_val_mod_eq _ _ _).1 (congrFun e.1.2 a), add_right_comm, add_right_comm ((c.X ω').val % _), add_left_inj] at q
      have q1 := congrArg (· % (p * P)) q
      simp only [Nat.add_mul_mod_self_left, Nat.mod_mod] at q1
      rw [q1, add_right_inj, mul_right_inj' M0.ne'] at q
      exact Prod.ext (Prod.ext ((residue_eq_iff_val_mod_eq _ _ _).2 q1) e.1.2) (by simp only [← Nat.cast_add, q])).2
    have c2 := (cond_le l2 (ln.comp (· / (p * P * b))) (n := 2 * κ) (fun ω => Nat.div_lt_of_lt_mul ((n2 ω).trans_le (by nlinarith)))
      (Z := pair (fun ω => (n ω : ZMod β)) (c.lo J P)) fun ω ω' e => by
      simp only [Prod.mk.injEq, Function.comp, Equiv.coe_addLeft, Pi.add_apply, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at e
      refine Prod.ext (congrArg Nat.cast (eq_of ?_ e.2)) e.1.1.2
      simp only [n]
      rw [dig p P, dig p P (c.X ω').val, (residue_eq_iff_val_mod_eq _ _ _).1 (congrFun e.1.1.2 a), (residue_eq_iff_val_mod_eq _ _ _).1 e.1.1.1]
      exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left' _ e.1.2)).1
    push_cast at c1 c2
    have := (product_sub_product_le x _ _).trans (mul_le_mul_of_nonneg_left (d.trans (add_le_add (Real.sqrt_le_sqrt c1) (Real.sqrt_le_sqrt c2))) (nrm_nonneg x))
    exact le_trans (by linarith) (sub_le_comm.1 this)

end JetModuleSystems.U
