import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Balance
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.OrbitSumsPowerSums
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

def monR {ι : Type} [Fintype ι] (y : ι → ℂ) (e : ι → ℤ) : ℂ := ∏ i, y i ^ e i

theorem deg_add_le {ι : Type} [Fintype ι] (e e' : ι → ℤ) : deg (e + e') ≤ deg e + deg e' := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (e i) (e' i)

section
variable (n : ℕ) (sp : Prop)

def TrSpan (j : ℕ) : Submodule ℂ (grp n sp → ℂ) := Submodule.span ℂ
  {F : grp n sp → ℂ | ∃ s : Multiset ℤ, (s.map Int.natAbs).sum ≤ j ∧
    F = fun g => (s.map fun m => ((g ^ m).val.val).trace).prod}

theorem trSpan_mono : Monotone (TrSpan n sp) := by
  intro a b hab
  apply Submodule.span_mono
  rintro F ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans hab, rfl⟩

theorem trSpan_one : (1 : grp n sp → ℂ) ∈ TrSpan n sp 0 :=
  Submodule.subset_span ⟨0, by simp, by funext g; simp⟩

theorem trSpan_mul (a : ℕ) (m : ℤ) (F : grp n sp → ℂ) (hF : F ∈ TrSpan n sp a) :
    (fun g => F g * ((g ^ m).val.val).trace) ∈ TrSpan n sp (a + m.natAbs) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨s, hs, rfl⟩ := hF
    refine Submodule.subset_span ⟨m ::ₘ s, ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.sum_cons]; omega
    · funext g; simp only [Multiset.map_cons, Multiset.prod_cons]; ring
  | zero => convert (TrSpan n sp _).zero_mem using 1; funext g; simp
  | add F G _ _ hF hG =>
    convert (TrSpan n sp _).add_mem hF hG using 1; funext g; simp [add_mul]
  | smul c F _ hF =>
    convert (TrSpan n sp _).smul_mem c hF using 1; funext g; simp [mul_assoc]

theorem trSpan_class (j : ℕ) (F : grp n sp → ℂ) (hF : F ∈ TrSpan n sp j) : IsClass F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨s, -, rfl⟩ := hF
    intro a g
    simp only
    congr 1
    apply Multiset.map_congr rfl
    intro m _
    rw [conj_zpow]
    have h1 : ((a * g ^ m * a⁻¹ : grp n sp).val.val) = a.val.val * (g ^ m).val.val * (a⁻¹).val.val := rfl
    have h2 : (a⁻¹).val.val * a.val.val = 1 := by
      show ((a⁻¹ * a : grp n sp).val.val) = 1
      rw [inv_mul_cancel]; rfl
    rw [h1, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  | zero => intro a g; rfl
  | add F G _ _ hF hG => intro a g; simp [hF a g, hG a g]
  | smul c F _ hF => intro a g; simp [hF a g]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set (grp n sp)) (x : grp n sp → ι → ℂ)

def MonSpan (j : ℕ) : Submodule ℂ (grp n sp → ℂ) := Submodule.span ℂ
  {φ | ∃ e : ι → ℤ, deg e ≤ j ∧ φ = fun g => monR (x g) e}

omit [DecidableEq ι] in
theorem mon_mul (hnz : ∀ g ∈ T, ∀ i, x g i ≠ 0) (j : ℕ) (c : grp n sp → ℂ) (κ1 : ℂ) (e : ι → ℤ)
    (he : deg e ≤ 1) (hc : ∀ g ∈ T, c g = κ1 * monR (x g) e) (F : grp n sp → ℂ)
    (hF : F ∈ MonSpan n sp x j) : (fun g => F g * c g) ∈ Rep T (MonSpan n sp x (j + 1)) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨e', he', rfl⟩ := hF
    refine ⟨κ1 • fun g => monR (x g) (e' + e),
      (MonSpan n sp x _).smul_mem _ (Submodule.subset_span ⟨e' + e, ?_, rfl⟩), fun g hg => ?_⟩
    · exact (deg_add_le e' e).trans (by omega)
    · simp only [Pi.smul_apply, smul_eq_mul, hc g hg, monR, Pi.add_apply]
      rw [Finset.prod_congr rfl fun i _ => zpow_add₀ (hnz g hg i) _ _, Finset.prod_mul_distrib]
      ring
  | zero => exact rep_congr (Rep T _).zero_mem fun g _ => by simp
  | add F G _ _ hF hG => exact rep_congr ((Rep T _).add_mem hF hG) fun g _ => by simp [add_mul]
  | smul a F _ hF => exact rep_congr ((Rep T _).smul_mem a hF) fun g _ => by simp [mul_assoc]

theorem deg_rep (hnz : ∀ g ∈ T, ∀ i, x g i ≠ 0)
    (hent : ∀ a b, ∃ κ1 : ℂ, ∃ e : ι → ℤ, deg e ≤ 1 ∧ ∀ g ∈ T, g.val.val a b = κ1 * monR (x g) e)
    (hentc : ∀ a b, ∃ κ1 : ℂ, ∃ e : ι → ℤ, deg e ≤ 1 ∧ ∀ g ∈ T, conj (g.val.val a b) = κ1 * monR (x g) e) :
    ∀ j, Deg n sp j ≤ Rep T (MonSpan n sp x j) := by
  intro j
  induction j with
  | zero =>
    show Submodule.span ℂ {1} ≤ _
    rw [Submodule.span_le]
    rintro F rfl
    exact ⟨_, Submodule.subset_span ⟨0, by simp [deg], rfl⟩, fun g _ => by simp [monR]⟩
  | succ j ih =>
    show Deg n sp j ⊔ _ ≤ _
    refine sup_le (ih.trans (rep_mono (Submodule.span_mono ?_))) ?_
    · rintro φ ⟨e, he, rfl⟩; exact ⟨e, by omega, rfl⟩
    · rw [Submodule.span_le]
      rintro F ⟨f, hf, a, b, rfl | rfl⟩
      · obtain ⟨κ1, e, he, hc⟩ := hent a b
        obtain ⟨F0, hF0, e0⟩ := ih hf
        exact rep_congr (mon_mul n sp T x hnz j _ κ1 e he hc F0 hF0) fun g hg => by simp [e0 g hg]
      · obtain ⟨κ1, e, he, hc⟩ := hentc a b
        obtain ⟨F0, hF0, e0⟩ := ih hf
        exact rep_congr (mon_mul n sp T x hnz j _ κ1 e he hc F0 hF0) fun g hg => by simp [e0 g hg]

theorem classDeg_gen (S : Finset ℤˣ) (hS1 : (1 : ℤˣ) ∈ S) (hSm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (κ : ℂ)
    (hnz : ∀ g ∈ T, ∀ i, x g i ≠ 0)
    (hent : ∀ a b, ∃ κ1 : ℂ, ∃ e : ι → ℤ, deg e ≤ 1 ∧ ∀ g ∈ T, g.val.val a b = κ1 * monR (x g) e)
    (hentc : ∀ a b, ∃ κ1 : ℂ, ∃ e : ι → ℤ, deg e ≤ 1 ∧ ∀ g ∈ T, conj (g.val.val a b) = κ1 * monR (x g) e)
    (hw : ∀ (π : Equiv.Perm ι) (ε : ι → S), ∃ w : grp n sp, ∀ g ∈ T, w * g * w⁻¹ ∈ T ∧
      ∀ i, x (w * g * w⁻¹) i = x g (π i) ^ ((ε i : ℤˣ) : ℤ))
    (htr : ∀ g ∈ T, ∀ m : ℤ, ((g ^ m).val.val).trace = κ + psum S (x g) m)
    (htor : ∀ g, ∃ a : grp n sp, a * g * a⁻¹ ∈ T) :
    ∀ j, ∀ f ∈ Deg n sp j, IsClass f → f ∈ TrSpan n sp j := by
  intro j f hf hcl
  have h : Hyp T x S (TrSpan n sp) (fun m g => ((g ^ m).val.val).trace) κ :=
    ⟨hnz, hS1, hSm, trSpan_mono n sp, trSpan_one n sp, fun a m F hF => trSpan_mul n sp a m F hF, htr⟩
  choose w hw using hw
  let Avg : (grp n sp → ℂ) → grp n sp → ℂ := fun φ g => ∑ π, ∑ ε, φ (w π ε * g * (w π ε)⁻¹)
  have havg : ∀ F ∈ MonSpan n sp x j, Avg F ∈ Rep T (TrSpan n sp j) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨e, he, rfl⟩ := hF
      refine rep_mono (trSpan_mono n sp he) (rep_congr (orb_rep h _ e le_rfl) fun g hg => ?_)
      simp only [Avg, orb, monR]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ε _ =>
        Finset.prod_congr rfl fun i _ => ?_
      rw [(hw π ε g hg).2 i, ← zpow_mul]
    | zero => exact rep_congr (Rep T _).zero_mem fun g _ => by simp [Avg]
    | add F G _ _ hF hG =>
      exact rep_congr ((Rep T _).add_mem hF hG) fun g _ => by simp [Avg, Finset.sum_add_distrib]
    | smul c F _ hF => exact rep_congr ((Rep T _).smul_mem c hF) fun g _ => by simp [Avg, Finset.mul_sum]
  obtain ⟨F0, hF0, e0⟩ := deg_rep n sp T x hnz hent hentc j hf
  obtain ⟨G, hG, eG⟩ := havg F0 hF0
  set c : ℂ := ((Fintype.card (Equiv.Perm ι) * Fintype.card (ι → S) : ℕ) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    have h1 : 0 < Fintype.card (Equiv.Perm ι) := Fintype.card_pos
    have h2 : 0 < Fintype.card (ι → S) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨1, hS1⟩⟩
    simp only [c, ne_eq, Nat.cast_eq_zero]
    positivity
  have hT : ∀ g ∈ T, f g = c⁻¹ * G g := by
    intro g hg
    rw [eG g hg]
    have : Avg F0 g = c * f g := by
      simp only [Avg]
      rw [Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun ε _ =>
        ((e0 _ (hw π ε g hg).1).trans (hcl _ g))]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      push_cast
      ring
    rw [this]
    field_simp
  have hall : f = c⁻¹ • G := by
    funext g
    obtain ⟨a, ha⟩ := htor g
    rw [← hcl a g, hT _ ha, Pi.smul_apply, smul_eq_mul, trSpan_class n sp j G hG a g]
  rw [hall]
  exact (TrSpan n sp j).smul_mem _ hG

end
end ArtinGaloisProofs.ClassFunctionDegree
