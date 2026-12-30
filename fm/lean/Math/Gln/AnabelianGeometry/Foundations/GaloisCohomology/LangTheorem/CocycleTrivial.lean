import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.ConstantMap

noncomputable section

namespace PadicSections
namespace G
namespace LangConstantLemmas

theorem triv (hLift : FrobeniusPowerExtends₂) (hConst : AdjoinConstantsFiniteField) (hDvd : DvdOfFiniteSubfieldLe)
    {p : ℕ} [Fact p.Prime] {F K' : Type} [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K']
    (hK : B.IsFunField F K') (S : Finset (HE.Cl K')) (d : ℕ) (hd : 1 ≤ d)
    (hdS : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → ∀ y : HE.Cl K', y ^ (p ^ d) = y → g y = y)
    (Φ : HE.GK K') (hΦS : ∀ x ∈ S, Φ x = x) (hΦk : ∀ y ∈ HE.kSet (K := K') p, Φ y = y ^ (p ^ d))
    (κ : HE.GK K' → HE.Cl K')
    (hcoc : ∀ g h : HE.GK K', (∀ x ∈ S, g x = x) → (∀ x ∈ S, h x = x) → κ (g * h) = κ g * g (κ h))
    (hgeo : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → (∀ y ∈ HE.kSet (K := K') p, g y = y) → κ g = 1)
    (S0 : Finset (HE.Cl K'))
    (hopen : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → (∀ x ∈ S0, g x = x) → κ g = 1)
    (hκΦ : κ Φ = 1) : ∀ g : HE.GK K', (∀ x ∈ S, g x = x) → κ g = 1 := by
  classical
  intro g hg
  have hch : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  obtain ⟨m', hm', hm1, -⟩ := hConst p F K' hK (S ∪ S0)
  have hm : 1 ≤ d * m' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨e, he⟩ := automorphismDegreeExists_holds p K' g
  let mP : ℕ+ := ⟨d * m', by omega⟩
  have hgy : ∀ y : HE.Cl K', y ^ (p ^ (d * m')) = y → g y = y ^ (p ^ (e.1 mP).val) :=
    fun y hy => he mP y ⟨d * m', hm, hy⟩ hy
  have hyd : ∀ y : HE.Cl K', y ^ (p ^ d) = y → y ^ (p ^ (d * m')) = y :=
    fun y hy => ScalingByConstants.iter hy m'
  obtain ⟨k, hk⟩ := hDvd p K' d (e.1 mP).val hd
    (fun y hy => by rw [← hgy y (hyd y hy)]; exact hdS g hg y hy)
  have hΦpow : ∀ t : ℕ, ∀ y ∈ HE.kSet (K := K') p, (Φ ^ t) y = y ^ (p ^ (d * t)) := by
    intro t
    induction t with
    | zero => intro y _; simp
    | succ t ih =>
      intro y hy
      rw [pow_succ, AlgEquiv.mul_apply, hΦk y hy, ih _ (pow_mem_constants₂ hy _), ← pow_mul, ← pow_add]
      congr 2
      ring
  have hΦS' : ∀ t : ℕ, ∀ x ∈ S, (Φ ^ t) x = x := by
    intro t
    induction t with
    | zero => intro x _; simp
    | succ t ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply, hΦS x hx, ih x hx]
  have hκpow : ∀ t : ℕ, κ (Φ ^ t) = 1 := by
    intro t
    induction t with
    | zero => exact hgeo 1 (fun x _ => rfl) (fun y _ => rfl)
    | succ t ih => rw [pow_succ, hcoc _ _ (hΦS' t) hΦS, ih, hκΦ, map_one, one_mul]
  set h : HE.GK K' := (Φ ^ k)⁻¹ * g with hdef
  have hinv : ∀ (σ : HE.GK K') (x y : HE.Cl K'), σ⁻¹ x = y ↔ x = σ y := fun σ x y => by
    rw [AlgEquiv.aut_inv]; exact σ.symm_apply_eq
  have hhS : ∀ x ∈ S, h x = x := fun x hx => by
    rw [hdef, AlgEquiv.mul_apply, hg x hx, hinv, hΦS' k x hx]
  have hhk : ∀ y ∈ HE.kSet (K := K') p,
      y ∈ IntermediateField.adjoin K' ((S ∪ S0 : Finset (HE.Cl K')) : Set (HE.Cl K')) →
      h y = y ^ (p ^ 0) := fun y hy hyS => by
    have hy2 : y ^ (p ^ (d * m')) = y := by rw [mul_comm]; exact ScalingByConstants.iter (hm1 y hy hyS) d
    rw [pow_zero, pow_one, hdef, AlgEquiv.mul_apply, hinv, hgy y hy2, hΦpow k y hy, hk]
  obtain ⟨g', hg'S, hg'k⟩ := hLift p F K' hK (S ∪ S0) h 0 hhk
  have hg'geo : ∀ y ∈ HE.kSet (K := K') p, g' y = y := fun y hy => by
    rw [hg'k y hy, pow_zero, pow_one]
  have hg'SS : ∀ x ∈ S, g' x = x := fun x hx =>
    (hg'S x (Finset.mem_union_left _ hx)).trans (hhS x hx)
  set r : HE.GK K' := g'⁻¹ * h with hrdef
  have hrS : ∀ x ∈ S ∪ S0, r x = x := fun x hx => by
    rw [hrdef, AlgEquiv.mul_apply, hinv, hg'S x hx]
  have hκh : κ h = 1 := by
    have e1 : h = g' * r := by rw [hrdef, mul_inv_cancel_left]
    rw [e1, hcoc g' r hg'SS (fun x hx => hrS x (Finset.mem_union_left _ hx)),
      hgeo g' hg'SS hg'geo, hopen r (fun x hx => hrS x (Finset.mem_union_left _ hx))
        (fun x hx => hrS x (Finset.mem_union_right _ hx)), map_one, one_mul]
  have e2 : g = Φ ^ k * h := by rw [hdef, mul_inv_cancel_left]
  rw [e2, hcoc _ _ (hΦS' k) hhS, hκpow, hκh, map_one, mul_one]

end LangConstantLemmas
end G
end PadicSections
