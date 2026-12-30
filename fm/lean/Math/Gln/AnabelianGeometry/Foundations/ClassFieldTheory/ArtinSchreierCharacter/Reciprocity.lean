import Gln.AnabelianGeometry.Foundations.Parts.Reca

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
def TraceSumReciprocity : Prop := ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (φ : K) (e : B.HDiv ka K), 0 ≤ e → (∀ v, Og v φ (-e v)) →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
    (∀ v ∈ e.support, Og v (a - 1) (e v + 1)) →
  ∀ n : B.HPlace ka K → ℕ, (∀ x, e x = 0 → (n x : IsLocalRing.ResidueField x.1) = asTr p x φ) →
    (p : ℤ) ∣ ∑ x ∈ D.support.filter (fun x => x ∉ e.support), D x * (n x : ℤ)

def TraceSumNonvanishingAtPole : Prop := ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (φ : K) (e : B.HDiv ka K), 0 ≤ e →
    (∀ v, Og v φ (-e v) ∧ (0 < e v → ¬ (p : ℤ) ∣ e v ∧ ¬ Og v φ (1 - e v))) →
  ∀ v ∈ e.support, ∃ (a : K) (D : B.HDiv ka K), a ≠ 0 ∧ B.IsDivOf ka K a D ∧
    (∀ w ∈ e.support, Og w (a - 1) ((e + fD e.support - Finsupp.single v 1 : B.HDiv ka K) w)) ∧
    ∀ n : B.HPlace ka K → ℕ, (∀ x, e x = 0 → (n x : IsLocalRing.ResidueField x.1) = asTr p x φ) →
      ¬ (p : ℤ) ∣ ∑ x ∈ D.support.filter (fun x => x ∉ e.support), D x * (n x : ℤ)

theorem asRecCut_zpow_sum {G ι : Type} [CommGroup G] (ζ : G) (s : Finset ι) (f : ι → ℤ) :
    ζ ^ (∑ i ∈ s, f i) = ∏ i ∈ s, ζ ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

theorem artinSchreier_character_eq_zpow_sum_shift (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] {l : ℕ} [Fact l.Prime] (φ : K) (y : HE.Cl K)
    (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (ζ : (EllAdicAlgClosure l)ˣ) (hζ : ζ ^ p = 1) (e D : B.HDiv ka K) :
    asH p φ y hy ζ hζ e D = ζ ^ (∑ x ∈ D.support.filter (fun x => x ∉ e.support),
      D x * ((artinSchreierShift p φ y hy (frX x)).val : ℤ)) := by
  unfold asH
  rw [asRecCut_zpow_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  show (ζ ^ (artinSchreierShift p φ y hy (frX x)).val) ^ D x = _
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

theorem galois_apply_eq_add_artinSchreierShift (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (φ : K) (y : HE.Cl K)
    (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K) :
    g y = y + ((artinSchreierShift p φ y hy g).val : HE.Cl K) := by
  rw [artinSchreierShift_spec p φ y hy g]
  congr 1
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (HE.Cl K)), ZMod.natCast_zmod_val]

theorem asRec_of (hSh : PartsDef1) (hRs : TraceSumReciprocity) : ArtinSchreierReciprocity := by
  intro l p _ _ hlp ka K _ _ _ _ _ _ hK φ e y ζ hP a D ha hD hae
  rw [artinSchreier_character_eq_zpow_sum_shift]
  obtain ⟨k, hk⟩ := hRs p Fact.out ka K hK φ e hP.1 (fun v => (hP.2.2.1 v).1) a D ha hD hae
    (fun x => (artinSchreierShift p φ y hP.2.2.2.1 (frX x)).val) (fun x hx =>
      hSh p Fact.out ka K hK φ y hP.2.2.2.1 x (by simpa [hx] using (hP.2.2.1 x).1) (frX x)
        (isFrobeniusOverPlace_chosenFrobenius Fact.out hK x) _ (galois_apply_eq_add_artinSchreierShift p φ y hP.2.2.2.1 (frX x)))
  rw [hk, zpow_mul, zpow_natCast, hP.2.2.2.2.pow_eq_one, one_zpow]

theorem asLoc_of (hSh : PartsDef1) (hLs : TraceSumNonvanishingAtPole) : ArtinSchreierConductorExact := by
  intro l p _ _ hlp ka K _ _ _ _ _ _ hK φ e y ζ hP v hv
  obtain ⟨a, D, ha, hD, hae, hn⟩ := hLs p Fact.out ka K hK φ e hP.1 hP.2.2.1 v hv
  refine ⟨a, D, ha, hD, hae, ?_⟩
  rw [artinSchreier_character_eq_zpow_sum_shift]
  intro h1
  refine hn (fun x => (artinSchreierShift p φ y hP.2.2.2.1 (frX x)).val) (fun x hx =>
      hSh p Fact.out ka K hK φ y hP.2.2.2.1 x (by simpa [hx] using (hP.2.2.1 x).1) (frX x)
        (isFrobeniusOverPlace_chosenFrobenius Fact.out hK x) _ (galois_apply_eq_add_artinSchreierShift p φ y hP.2.2.2.1 (frX x))) ?_
  exact_mod_cast (hP.2.2.2.2.zpow_eq_one_iff_dvd _).1 h1

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
