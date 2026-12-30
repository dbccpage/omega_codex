import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open Z (Form)
open Polynomial Pointwise
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {k l : GQ → ℤ}
  {π π₁ : Form} {S : Set QPlace} {t : Bool} {per : ℤ → ℂ_[p]}

section
variable (hG : G ≤ B.E)
include hG
end

theorem Aut.of_isTwist (hG : π.G ≤ B.E) (h : HasWt B π.G χ k) (t : π.IsTwist B.ι χ π₁) :
    π₁.N = π.N ∧ ∀ g, π₁.wt g = (π.wt g).image (· + k g) := by
  obtain ⟨π', t', n, w⟩ := Z.PadicHeckeCharacter.exists_twist (B := B.toZ) π h
  obtain ⟨a, b, -⟩ := Partner.locWell.2.2.2 _ _ 1 (tc (t'.field.trans_le hG)) (Z.PartialLFunctionIdentity.isConj t' t ⟨by simp, by simp⟩ (by simp))
  exact ⟨b.trans n, fun g => by rw [a, mul_one, w]⟩

theorem Aut.critical (hπ : IsBasic B W π) (h : HasWt B π.G χ k) (hk : Crit B W t k) : (twist B π χ).Critical (type B t) := fun g => by
  simp only [(of_isTwist hπ.le_E h (isTwist h)).2, hπ.wt, Basic.weights, Finset.forall_mem_image, Basic.wt, ← Nat.cast_mul]
  intro j _
  have : j * W.κ ≤ 2 * W.top := (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2)).trans_eq (mul_assoc 2 W.b _)
  exact ⟨fun _ => by_contra fun n => by have := hk.2 g n; omega, fun m => by have := hk.1 g m; omega⟩

theorem Aut.entire (le : π₁.G ≤ π.G) (hπ : IsBasic B W π) (c : π₁.Critical (type B t)) (hS : IsLev p π.G S) :
    π₁.IsBracket S ∅ (π₁.bracket S ∅) :=
  (Partner.twEx p B.toZ IsIso.out π₁ (le.trans hπ.le_E)).2.1.elim fun _ d =>
    (Partner.functionalEquationInput_holds _ _ _ S (isType (le.trans hπ.le_E₀)) c d.1 { stable := fun g m => hS.1.stable g (le m), finite := hS.1.finite }).1

theorem Aut.isBracket (hπ : IsBasic B W π) (h : HasWt B π.G χ k) (hk : Crit B W t k) (hS : IsLev p π.G S) :
    (twist B π χ).IsBracket S ∅ ((twist B π χ).bracket S ∅) := entire (isTwist h).field.le hπ (critical hπ h hk) hS

section
variable (hG : π.G ≤ B.E) (h : HasWt B π.G χ k)
include hG h
theorem twist_N : (twist B π χ).N = π.N := (Aut.of_isTwist hG h (Aut.isTwist h)).1
theorem twist_wt (g : GQ) : (twist B π χ).wt g = (π.wt g).image (· + k g) := (Aut.of_isTwist hG h (Aut.isTwist h)).2 g
theorem twist_H {v : QPlace} (hv : v.char ≠ p) (u : ∀ i ∈ π.G, i ∈ v.I → χ i = 1) {φ : GQ} (hφ : Z.IsFrob π.G v φ) :
    (twist B π χ).H B.ι v = (π.H B.ι v).comp (C (χ φ) * X) := by
  obtain ⟨-, ν, -, -, e⟩ := (Z.PadicHeckeCharacter.isAlg_iff (B := B.toZ)).1 h
  obtain ⟨z, hz⟩ := (IsIso.out (B := B) (χ φ)).2 ⟨ν φ, (e φ hφ.1).symm⟩
  obtain ⟨_, _, -, -, c⟩ := Partner.cuspForm_hypothesis_holds Partner.locWell p B.toZ IsIso.out π v hG hv
  simp [Form.H, (c χ _ φ z (Aut.isTwist h) u hφ hz).1, Polynomial.map_comp, hz]
end

variable (hπ : IsBasic B W π)
include hπ

theorem IsBasic.coeff_zero (v : QPlace) : (π.H B.ι v).coeff 0 = 1 := by
  obtain ⟨_, _, _, -, -, -, e, -⟩ := Partner.locWell.1 π (π.pl v) (Aut.tc hπ.le_E)
  simp [Form.H, e]
theorem IsBasic.natDegree_le (v : QPlace) : (π.H B.ι v).natDegree ≤ W.N := natDegree_map_le.trans (hπ.rank ▸ Partner.locWell.2.1 π _)
variable (h : HasWt B π.G χ k) (hk : Crit B W t k) (hS : IsLev p π.G S)
include h hk hS

theorem normalizedLValue_insert {v : QPlace} (hv : v ∉ S) :
    NormalizedLValue B per (twist B π χ) (S ∪ Z.primeOf π.G v) = ((twist B π χ).H B.ι v).eval 1 * NormalizedLValue B per (twist B π χ) S := by
  have f := (Aut.isTwist h).field
  obtain ⟨_, _, _, -, -, -, e, -⟩ := Partner.locWell.1 _ ((twist B π χ).pl v) (Aut.tc (f.trans_le hπ.le_E))
  rw [NormalizedLValue, ← f, Z.PartialLFunctionIdentity.bracket_eq (Z.PartialLFunctionIdentity.isBracket_insert (Aut.isBracket hπ h hk hS) (f ▸ hS.1) hv e), NormalizedLValue, Form.H, eval_one_map]
  simp only [neg_zero, Complex.cpow_zero, map_mul]; exact mul_left_comm _ _ _

theorem normalizedLValue_conj {a : GQ} (e : π.IsConj a π₁) (hψ : ∀ g ∈ π.G, ψ (a * g * a⁻¹) = χ g) :
    NormalizedLValue B per (twist B π₁ ψ) (a • S) = NormalizedLValue B per (twist B π χ) S := by
  have f (g) : g ∈ π₁.G ↔ a⁻¹ * g * a⁻¹⁻¹ ∈ π.G := by rw [← e.field]; simp [mul_assoc]
  have h₁ := (h.conj hπ.le_E a⁻¹ f).congr (ψ := ψ) fun g m => by simpa [mul_assoc] using hψ _ ((f g).1 m)
  have c := Z.PartialLFunctionIdentity.isConj (Aut.isTwist h) (Aut.isTwist h₁) e hψ
  obtain ⟨w, -, eu⟩ := Partner.locWell.2.2.2 _ _ a (Aut.tc ((Aut.isTwist h).field.trans_le hπ.le_E)) c
  rw [NormalizedLValue, NormalizedLValue, Z.PartialLFunctionIdentity.bracket_conj c.field fun v => (eu v).1, Z.PartialLFunctionIdentity.per_conj per c.field w]

theorem normalizedLValue_twist_eq_prod (e : π.IsBC π₁) {I : Type} [Fintype I] (α : I → GQ → ℂ_[p]) (card : Fintype.card I = π₁.G.relIndex π.G)
    (hα : ∀ i, Z.IsChar π.G S (α i) ∧ ∀ g ∈ π₁.G, α i g = 1) (inj : Pairwise fun i j => ∃ g ∈ π.G, α i g ≠ α j g) :
    NormalizedLValue B per (twist B π₁ χ) S = ∏ i, NormalizedLValue B per (twist B π (α i * χ)) S := by
  have o := Z.PadicHeckeCharacter.open_grp (K := π₁.K)
  have := π₁.G.quotient_finite_of_isOpen o
  have z (i) : HasWt B π.G (α i) 0 := (hasWt_zero_iff hπ.le_E (Z.PadicHeckeCharacter.open_grp (K := π.K))).2 ⟨⟨(hα i).1.1, (hα i).1.2, (hα i).1.3, by simp⟩, _,
    π₁.G.index.factorial_pos, fun g m => (Z.PartialLFunctionIdentity.char_pow (hα i).1 m _).symm.trans ((hα i).2 _
      (Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero_of_finite g fun _ => Nat.dvd_factorial))⟩
  have hi (i) : HasWt B π.G (α i * χ) k := zero_add k ▸ (z i).mul hπ.le_E h
  have T := Aut.isTwist h
  have T₁ := Aut.isTwist (h.res hπ.le_E e.le o)
  have c := Z.PartialLFunctionIdentity.isBC T T₁ e
  choose s hs using Z.PartialLFunctionIdentity.exists_above (twist B π χ) (twist B π₁ χ)
  have x (v) := ((Partner.inductionBaseChangeExact₂ Partner.locWell Partner.twEx Partner.lamEx Partner.functionalEquationInput_holds p B.toZ IsIso.out _ _ v e.le hπ.le_E).choose_spec.2.2
    _ _ _ T.field T₁.field (hs v)).2 c I α (fun i => twist B π (α i * χ)) card (fun i => ⟨(z i).isChar, (hα i).2⟩) inj
      fun i => mul_comm χ (α i) ▸ twist_twist hπ.le_E h (z i)
  have w := (x B.v₀).1
  have b := Aut.entire (T₁.field.trans_le e.le) hπ (fun g => w g ▸ Aut.critical hπ h hk g) hS
  simp only [NormalizedLValue, Finset.prod_mul_distrib, w, twist_wt hπ.le_E h, twist_wt hπ.le_E (hi _)]
  rw [Z.PartialLFunctionIdentity.bracket_prod c.le (fun i => (Aut.isTwist (hi i)).field.trans T.field.symm) (T.field ▸ hS.1) hs (fun v => by rw [T.field, T₁.field]; exact (x v).2.1) b
    fun i => Aut.isBracket hπ (hi i) hk hS, Finset.prod_apply, map_prod, T₁.field,
    Z.PartialLFunctionIdentity.per_res (fun g => ∏ n ∈ (π.wt g).image (· + k g), per n) e.le o fun g a m => by rw [Z.PartialLFunctionIdentity.wt_mul g m, Aut.wt_mul h g a m], ← card]
  exact congrArg (· * _) (Finset.prod_eq_pow_card fun i _ => by rw [(Aut.isTwist (hi i)).field]).symm

theorem normalizedLValue_ind (hG : π₁.G ≤ π.G) (hψ : HasWt B π₁.G ψ l) (e : π.IsInd (twist B π₁ ψ)) :
    NormalizedLValue B per (twist B π₁ (ψ * χ)) S = NormalizedLValue B per (twist B π χ) S := by
  have E := hG.trans hπ.le_E
  have h₁ := h.res hπ.le_E hG (Z.PadicHeckeCharacter.open_grp (K := π₁.K))
  have T := Aut.isTwist h
  have T₁ := twist_twist E hψ h₁
  have f := (Aut.isTwist hψ).field
  have c := Z.PartialLFunctionIdentity.isInd T T₁ e (Aut.wt_mul h) (twist_wt hπ.le_E h) (Aut.of_isTwist (f.trans_le E) (f ▸ h₁) T₁).2
  generalize twist B π₁ (ψ * χ) = ρ at c
  have le := c.le.trans_eq T.field
  choose s hs using Z.PartialLFunctionIdentity.exists_above (twist B π χ) ρ
  have x (v) := (((Partner.inductionBaseChangeExact₂ Partner.locWell Partner.twEx Partner.lamEx Partner.functionalEquationInput_holds p B.toZ IsIso.out _ _ v c.le
    (T.field.trans_le hπ.le_E)).choose_spec.2.2 _ _ _ rfl rfl (hs v)).1 c).1
  have b := Aut.entire le hπ (fun g n m => Aut.critical hπ h hk g n ((c.wt g n).2 ⟨1, one_mem _, by rwa [mul_one]⟩)) hS
  obtain ⟨-, ω, cc, -⟩ := (Partner.twEx p B.toZ IsIso.out ρ (le.trans hπ.le_E)).2.2.2.1
  have r := Z.PartialLFunctionIdentity.rank_ind c (Partner.locWell.2.1 _) (cc.2.mono fun v k z => (Z.PartialLFunctionIdentity.exists_frob ρ v).elim fun φ f =>
    Z.PadicHeckeCharacter.char_ne cc.1 f.1 (by simp [k φ f, Form.H, z]))
  rw [NormalizedLValue, NormalizedLValue, Z.PartialLFunctionIdentity.per_ind per c r, Z.PartialLFunctionIdentity.bracket_prod (ρ := fun _ : Unit => twist B π χ) c.le (fun _ => rfl) (T.field ▸ hS.1) hs
    (fun v => (Fintype.prod_unique _).trans (x v)) b fun _ => Aut.isBracket hπ h hk hS, Fintype.prod_unique]

end ArtinSoluble.L.Fam
