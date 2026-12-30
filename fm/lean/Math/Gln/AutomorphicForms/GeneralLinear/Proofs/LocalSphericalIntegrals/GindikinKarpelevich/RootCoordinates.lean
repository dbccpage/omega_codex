import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

section alg
variable {R : Type} [CommRing R] {n : ℕ} {d : Bool}

def psi (x : RadicalRoot d n → R) : List (RadicalRoot d n) → RadicalRoot d n → R
  | [] => 0
  | α :: l => Pi.single α (x α) + psi x l + br (Pi.single α (x α)) (psi x l)

def sS (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : RadicalRoot d n → R := (l.map fun β => Pi.single β (x β)).sum

def D (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : RadicalRoot d n → R := psi x l - sS x l

theorem oppositeUnipotent_mul (hn : St_nn) (x y : RadicalRoot d n → R) : nb x * nb y = nb (x + y + br x y) := by
  have := (hn R n d).mul.2 x y
  unfold nb; rw [← this]; group

theorem oppositeUnipotent_zero₂ (hn : St_nn) : nb (0 : RadicalRoot d n → R) = 1 := by
  unfold nb; rw [(hn R n d).mul.1]; group

theorem prod_eq (hn : St_nn) (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) :
    (l.map fun α => nb (Pi.single α (x α))).prod = nb (psi x l) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, psi, oppositeUnipotent_zero₂ hn]
  | cons α l ih => rw [List.map_cons, List.prod_cons, ih, oppositeUnipotent_mul hn]; rfl

theorem sh_zero : sh (0 : RadicalRoot d n → R) = 0 := by
  funext i; unfold sh; split_ifs <;> rfl

theorem sh_add (ha : St_act) (x y : RadicalRoot d n → R) : sh (x + y) = sh x + sh y := (((ha R n d).2.1 x).2.2.2.2 y).2.1

theorem shortPart_bracket (ha : St_act) (x y : RadicalRoot d n → R) : sh (br x y) = 0 := (((ha R n d).2.1 x).2.2.2.2 y).1

theorem shortPart_orderedProduct (ha : St_act) (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) :
    sh (sS x l) = (l.map fun β => sh (Pi.single β (x β))).sum := by
  induction l with
  | nil => simp only [sS, List.map_nil, List.sum_nil, sh_zero]
  | cons α l ih =>
    simp only [sS, List.map_cons, List.sum_cons] at ih ⊢
    rw [sh_add ha, ih]

theorem sh_psi (ha : St_act) (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) : sh (psi x l) = sh (sS x l) := by
  induction l with
  | nil => rfl
  | cons α l ih =>
    simp only [psi, sS, List.map_cons, List.sum_cons] at ih ⊢
    rw [sh_add ha, sh_add ha, shortPart_bracket ha, add_zero, ih, sh_add ha]

theorem br_apply_eq_zero_of_short (x y : RadicalRoot d n → R) (γ : RadicalRoot d n) (h : γ.1.1 = γ.1.2) : br x y γ = 0 := by
  unfold br; rw [h, sub_self]

theorem D_cons (x : RadicalRoot d n → R) (α : RadicalRoot d n) (l : List (RadicalRoot d n)) :
    D x (α :: l) = D x l + br (Pi.single α (x α)) (psi x l) := by
  simp only [D, psi, sS, List.map_cons, List.sum_cons]; abel

theorem D_short (x : RadicalRoot d n → R) (l : List (RadicalRoot d n)) (γ : RadicalRoot d n) (h : γ.1.1 = γ.1.2) : D x l γ = 0 := by
  induction l with
  | nil => simp [D, psi, sS]
  | cons α l ih => rw [D_cons, Pi.add_apply, ih, br_apply_eq_zero_of_short _ _ _ h, add_zero]

theorem sh_single_congr (x y : RadicalRoot d n → R) (hxy : ∀ α : RadicalRoot d n, α.1.1 = α.1.2 → x α = y α) (α : RadicalRoot d n) :
    sh (Pi.single α (x α)) = sh (Pi.single α (y α)) := by
  funext i; unfold sh; split_ifs with hd
  · simp only [Pi.single_apply]; split_ifs with he
    · subst he; exact hxy _ rfl
    · rfl
  · rfl

theorem shortPart_orderedProduct_congr (ha : St_act) (x y : RadicalRoot d n → R) (hxy : ∀ α : RadicalRoot d n, α.1.1 = α.1.2 → x α = y α)
    (l : List (RadicalRoot d n)) : sh (sS x l) = sh (sS y l) := by
  rw [shortPart_orderedProduct ha, shortPart_orderedProduct ha]; congr 1; exact List.map_congr_left fun β _ => sh_single_congr x y hxy β

theorem D_congr (ha : St_act) (x y : RadicalRoot d n → R) (hxy : ∀ α : RadicalRoot d n, α.1.1 = α.1.2 → x α = y α)
    (l : List (RadicalRoot d n)) : D x l = D y l := by
  induction l with
  | nil => simp [D, psi, sS]
  | cons α l ih =>
    rw [D_cons, D_cons, ih]
    have h1 := sh_single_congr x y hxy α
    have h2 : sh (psi x l) = sh (psi y l) := by rw [sh_psi ha, sh_psi ha, shortPart_orderedProduct_congr ha x y hxy]
    congr 1; unfold br; simp only [h1, h2]

theorem sS_ofFn_equiv_eq_self {m : ℕ} (L : Fin m ≃ RadicalRoot d n) (x : RadicalRoot d n → R) : sS x (List.ofFn L) = x := by
  unfold sS; rw [List.map_ofFn, List.sum_ofFn]
  exact (Equiv.sum_comp L (fun β => Pi.single β (x β))).trans (Finset.univ_sum_single x)

theorem psi_full {m : ℕ} (L : Fin m ≃ RadicalRoot d n) (x : RadicalRoot d n → R) : psi x (List.ofFn L) = x + D x (List.ofFn L) := by
  rw [D, sS_ofFn_equiv_eq_self]; abel

end alg

end GeneralLinearForms.Proofs₂.GindikinKarpelevichBorelVector
