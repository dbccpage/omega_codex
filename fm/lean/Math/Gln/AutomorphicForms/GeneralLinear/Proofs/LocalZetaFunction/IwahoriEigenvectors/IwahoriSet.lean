import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.RightTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def IwahoriSet₄ (v : Pl k) (n : ℕ) : Set (GL (Fin n) (v.adicCompletion k)) := {x | x ∈ KO v n ∧ ∀ a b, b < a → Valued.v (x.val a b) < 1}
def J (v : Pl k) (n : ℕ) : Subgroup (G k n) := Subgroup.closure (finitePlaceEmbedding v '' IwahoriSet₄ v n)
def OnG (v : Pl k) (n : ℕ) : Subgroup (G k n) where
  carrier := {y | IsTrivialOffPlaces {v} y}
  one_mem' := ⟨map_one _, fun w _ => map_one _⟩
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun w hw => by rw [map_mul, ha.2 w hw, hb.2 w hw, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one], fun w hw => by rw [map_inv, ha.2 w hw, inv_one]⟩

theorem on_j (C : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) : finitePlaceEmbedding v x ∈ OnG v n :=
  ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩

theorem J_le (C : AdelicGLComponentProperties k n) (v : Pl k) : J v n ≤ OnG v n := by
  rw [J, Subgroup.closure_le]
  rintro _ ⟨x, -, rfl⟩
  exact on_j C v x

theorem IwF_iff_right_invariant_J (v : Pl k) (F : G k n → ℂ) : IwahoriForms.IsIwahoriFixed v F ↔ ∀ y ∈ J v n, ∀ g, F (g * y) = F g := by
  constructor
  · intro h y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy => obtain ⟨x, hx, rfl⟩ := hy; exact fun g => h x hx.1 hx.2 g
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [← mul_assoc, hb, ha]
    | inv a _ ha => intro g; rw [← ha (g * a⁻¹)]; simp
  · intro h x hx hx' g
    exact h _ (Subgroup.subset_closure ⟨x, ⟨hx, hx'⟩, rfl⟩) g

theorem lt_one (Bs : AdeleComponentProperties k) {v : Pl k} {x : v.adicCompletion k} (h : ‖x‖ < 1) : Valued.v x < 1 := by
  by_contra h'
  have := (((Bs.nrm v 1).2.2 x).1).2 (by simpa using not_lt.1 h')
  rw [norm_one] at this
  exact absurd h (not_lt.2 this)

theorem congruenceSubgroup_subset_iwahoriSet (Bs : AdeleComponentProperties k) {v : Pl k} {t : v.adicCompletion k} (ht : ‖t‖ < 1) : PrincipalCongruenceSubgroup₉ v n t ⊆ IwahoriSet₄ v n := fun κ hκ =>
  ⟨hκ.1, fun a b hab => lt_one Bs (by
    have := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at this
    exact this.trans_lt ht)⟩

theorem mem_congruenceSubgroup_one_of_mem_integralGL (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {v : Pl k} {κ : GL (Fin n) (v.adicCompletion k)} (h : κ ∈ KO v n) : κ ∈ PrincipalCongruenceSubgroup₉ v n 1 :=
  ⟨h, fun a b => by
    rw [Matrix.sub_apply, sub_eq_add_neg, norm_one]
    refine norm_add_le_of_le_adicCompletion Bs _ _ (((C.ko v κ).1 h a b).1) ?_
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp⟩

def TruncatedTranslate (v : Pl k) (F : G k n → ℂ) (g : G k n) : G k n → ℂ := fun h => if h ∈ J v n then F (g * h) else 0

theorem truncatedTranslate_level (hlevj : LevelIffLocalLevel) (Bs : AdeleComponentProperties k) {v : Pl k} {M : (Ad k)ˣ} (hM : ‖pv v M.val‖ < 1) {F : G k n → ℂ} (hF : Lev {v} M F) (g : G k n) : Lev {v} M (TruncatedTranslate v F g) := by
  rw [hlevj] at hF ⊢
  intro κ hκ h
  have hj : finitePlaceEmbedding v κ ∈ J v n := Subgroup.subset_closure ⟨κ, congruenceSubgroup_subset_iwahoriSet Bs hM hκ, rfl⟩
  simp only [TruncatedTranslate, (J v n).mul_mem_cancel_right hj, ← mul_assoc, hF κ hκ]

theorem act_filter (v : Pl k) (ε : G k n →₀ ℂ) (F : G k n → ℂ) (g x : G k n) (hx : x ∈ J v n) :
    act ε (TruncatedTranslate v F g) x = act (ε.filter (· ∈ J v n)) F (g * x) := by
  simp only [act, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter, TruncatedTranslate, (J v n).mul_mem_cancel_left hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [Finsupp.filter_apply_pos _ _ h, mul_assoc]
  · simp

end GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector
