import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Basic
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGradings

open Filter Topology MeasureTheory
noncomputable section
namespace HeightLimitLattices
open AbcFoundations

def FamT (_c : {c : ℝ // 0 < c}) (P L : Type) : Type := P → L

namespace FamT
variable {c : {c : ℝ // 0 < c}} {P L : Type} [Fintype P] [RkLat L]

instance : RkLat (FamT c P L) where
  toCompleteLattice := inferInstanceAs (CompleteLattice (P → L))
  val x := c.1 * ∑ p, val (x p)
  modular a b := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => ValLat.modular (a p) (b p))
  strict a b h := by
    obtain ⟨le, p, hp⟩ := Pi.lt_def.1 (show (show P → L from a) < b from h)
    exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun q _ => ValLat.val_mono (le q))
      ⟨p, Finset.mem_univ _, ValLat.strict hp⟩) c.2
  up a h _ := ⟨fun p => ⨆ n, a n p, fun n p => le_iSup (fun n => a n p) n,
    (tendsto_finset_sum _ fun p _ => RkLat.tendsto_val_iSup fun _ _ l => h l p).const_mul _⟩
  down a h _ := ⟨fun p => ⨅ n, a n p, fun n p => iInf_le (fun n => a n p) n,
    (tendsto_finset_sum _ fun p _ => RkLat.tendsto_val_iInf fun _ _ l => h l p).const_mul _⟩
  val_bot := by
    change c.1 * ∑ _p : P, val (⊥ : L) = 0
    simp [RkLat.val_bot]

theorem val_def (x : FamT c P L) : val x = c.1 * ∑ p, val (x p) := rfl
theorem iSup_app {J : Sort*} (x : J → FamT c P L) (p) : (⨆ j, x j) p = ⨆ j, x j p :=
  iSup_apply (f := (x : J → P → L))
theorem iInf_app {J : Sort*} (x : J → FamT c P L) (p) : (⨅ j, x j) p = ⨅ j, x j p :=
  iInf_apply (f := (x : J → P → L))
theorem val_sub (x y : FamT c P L) : val x - val y = c.1 * ∑ p, (val (x p) - val (y p)) := by
  rw [val_def, val_def, Finset.sum_sub_distrib, mul_sub]

def toFil (c : {c : ℝ // 0 < c}) (y : P → Fil L) : Fil (FamT c P L) where
  step a p := (y p).step a
  anti _ _ h p := (y p).anti h
  left a := funext fun p => by
    rw [iInf_app, (y p).left a]
    exact iInf_congr fun j => (iInf_app (c := c) (fun (_ : j ∈ Set.Iio a) p => (y p).step j) p).symm
  top := funext fun p => (iSup_app (c := c) _ p).trans (y p).top
  bot := funext fun p => (iInf_app (c := c) _ p).trans (y p).bot
  sqPos := by
    refine ((integrable_finset_sum Finset.univ fun p _ => (y p).sqPos).const_mul c.1).congr
      (.of_forall fun a => ?_)
    simp only [← Finset.mul_sum]
    exact mul_left_comm _ _ _
  sqNeg := by
    refine ((integrable_finset_sum Finset.univ fun p _ => (y p).sqNeg).const_mul c.1).congr
      (.of_forall fun a => ?_)
    simp only [← Finset.mul_sum]
    exact (mul_left_comm _ _ _).trans (congrArg _ (val_sub (c := c) ⊤ fun p => (y p).step a).symm)

def ev (p : P) : FamT c P L →o L := ⟨fun x => x p, fun _ _ h => h p⟩
theorem ev_lip (p : P) (x y : FamT c P L) (h : y ≤ x) : val (ev p x) - val (ev p y) ≤ c.1⁻¹ * (val x - val y) := by
  rw [val_sub, inv_mul_cancel_left₀ c.2.ne']
  exact Finset.single_le_sum (f := fun p => val (x p) - val (y p))
    (fun q _ => sub_nonneg.2 (ValLat.val_mono (h q))) (Finset.mem_univ p)

def filEquiv (c : {c : ℝ // 0 < c}) : (P → Fil L) ≃ Fil (FamT c P L) where
  toFun := toFil c
  invFun x p := Fil.mapLip (ev p) c.1⁻¹ (ev_lip p) rfl rfl x
  left_inv _ := rfl
  right_inv _ := rfl

theorem ell_toFil (y z : P → Fil L) {r : ℝ} (hr : 0 ≤ r) :
    Fil.ell (toFil c y) (toFil c z) r = c.1 * ∑ p, Fil.ell (y p) (z p) r := by
  simp only [Fil.ell]
  rw [← integral_finset_sum _ fun p _ => Fil.integrable_rel (y p) (z p) r hr, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun a => val_sub _ _)

theorem dist_sq' {L : Type} [RkLat L] (x y : Fil L) :
    dist x y ^ 2 = 2 * ∫ r in Set.Ioi (0 : ℝ), (Fil.ell x y r + Fil.ell y x r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun _ => add_nonneg
    (integral_nonneg fun _ => ValLat.rel_nonneg _ _) (integral_nonneg fun _ => ValLat.rel_nonneg _ _)))

theorem dist_toFil (y z : P → Fil L) :
    dist (toFil c y) (toFil c z) ^ 2 = c.1 * ∑ p, dist (y p) (z p) ^ 2 := by
  have e : ∑ p, ∫ r in Set.Ioi (0 : ℝ), (Fil.ell (y p) (z p) r + Fil.ell (z p) (y p) r) =
      ∫ r in Set.Ioi (0 : ℝ), ∑ p, (Fil.ell (y p) (z p) r + Fil.ell (z p) (y p) r) :=
    (integral_finset_sum _ fun p _ => (Fil.integrableOn_ell (y p) (z p)).add (Fil.integrableOn_ell (z p) (y p))).symm
  simp only [dist_sq', ← Finset.mul_sum]
  rw [e, mul_left_comm, ← integral_const_mul c.1]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  simp only [ell_toFil _ _ (le_of_lt hr), Finset.sum_add_distrib, mul_add]

theorem box_toFil (y z : P → Fil L) :
    toFil c (fun p => HCone.box (y p) (z p)) = HCone.box (toFil c y) (toFil c z) := by
  refine Fil.ext (funext fun a => funext fun p => ?_)
  rw [Fil.box_step]
  simp only [iInf_app, iSup_app]
  exact Fil.box_step (y p) (z p) a

theorem dense {D : Set L} (h : ValLat.cl D = Set.univ) :
    ValLat.cl {x : FamT c P L | ∀ p, x p ∈ D} = Set.univ := by
  refine Set.eq_univ_of_forall fun x ε hε => ?_
  have hc := c.2
  have hδ : 0 < ε / (c.1 * (Fintype.card P + 1)) := by positivity
  choose b hb hd using fun p => (h.ge (Set.mem_univ (x p))) _ hδ
  refine ⟨b, hb, ?_⟩
  refine (val_sub (c := c) _ _).trans_lt ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun p _ => (hd p).le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine (mul_le_mul_of_nonneg_left this hc.le).trans_lt ?_
  rw [← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hε hc]
end FamT

theorem famLat : FamLat := fun L _ P _ c hc =>
  ⟨FamT ⟨c, hc⟩ P L, inferInstance, OrderIso.refl _, FamT.filEquiv _, fun _ => rfl, fun _ _ _ => rfl,
    FamT.dist_toFil, FamT.box_toFil, fun _ => FamT.dense⟩

end HeightLimitLattices
