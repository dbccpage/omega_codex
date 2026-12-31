import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

namespace EulerProductCoefficients

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def phi {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (D : I →₀ ℕ) : B.HDiv ka K :=
  Finsupp.mapDomain (fun i => (e i).1) (Finsupp.mapRange (fun m : ℕ => (m : ℤ)) (by simp) D)

theorem phi_inj {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) :
    Function.Injective fun i => (e i).1 := Subtype.val_injective.comp e.injective

theorem phi_apply {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (D : I →₀ ℕ) (i : I) :
    phi Z e D (e i).1 = D i := by
  unfold phi
  rw [Finsupp.mapDomain_apply_of_injective (phi_inj Z e), Finsupp.mapRange_apply]

theorem phi_Z {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (D : I →₀ ℕ)
    (v : B.HPlace ka K) (hv : v ∈ Z) : phi Z e D v = 0 := by
  unfold phi
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨i, hi⟩
  exact (e i).2 (by simp only at hi; rw [hi]; exact hv)


theorem phi_deg {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (dg : I → ℕ)
    (hdg : ∀ i, (e i).1.deg = dg i) (D : I →₀ ℕ) :
    (phi Z e D).deg = ((D.sum fun i m => m * dg i : ℕ) : ℤ) := by
  unfold phi B.HDiv.deg
  rw [Finsupp.sum_mapDomain_index_inj (phi_inj Z e), Finsupp.sum_mapRange_index (fun _ => by simp)]
  unfold Finsupp.sum; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdg i]

theorem phi_prod {I R : Type} [CommMonoid R] (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z})
    (c : B.HPlace ka K → R) (D : I →₀ ℕ) :
    ∏ v ∈ (phi Z e D).support, c v ^ (phi Z e D v).toNat = D.prod fun i m => c (e i).1 ^ m := by
  have h1 : ∏ v ∈ (phi Z e D).support, c v ^ (phi Z e D v).toNat = (phi Z e D).prod fun v z => c v ^ z.toNat := rfl
  rw [h1]
  unfold phi
  rw [Finsupp.prod_mapDomain_index_inj (phi_inj Z e), Finsupp.prod_mapRange_index (fun _ => by simp)]
  simp

theorem phi_bij {I : Type} (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z}) (dg : I → ℕ)
    (hdg : ∀ i, (e i).1.deg = dg i) (n : ℕ) :
    Set.BijOn (phi Z e) {D : I →₀ ℕ | (D.sum fun i m => m * dg i) = n}
      {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = (n : ℤ) ∧ ∀ v ∈ Z, E v = 0} := by
  refine ⟨fun D hD => ⟨Finsupp.le_def.2 fun v => ?_, ?_, fun v hv => phi_Z Z e D v hv⟩, fun D _ D' _ h => ?_, fun E hE => ?_⟩
  · by_cases hv : v ∈ Z
    · simp [phi_Z Z e D v hv]
    · have : v = (e (e.symm ⟨v, hv⟩)).1 := by simp
      rw [this, phi_apply]; simp
  · rw [phi_deg Z e dg hdg, show (D.sum fun i m => m * dg i) = n from hD]
  · ext i
    have := congrArg (fun E : B.HDiv ka K => E (e i).1) h
    simp only [phi_apply] at this
    exact_mod_cast this
  · obtain ⟨h0, hdeg, hZ⟩ := hE
    have hnn : ∀ v, 0 ≤ E v := fun v => by simpa using Finsupp.le_def.1 h0 v
    have hfin : (Function.support fun i : I => (E (e i).1).toNat).Finite := by
      refine (E.finite_support.preimage (phi_inj Z e).injOn).subset fun i hi => ?_
      simp only [Function.mem_support, ne_eq] at hi ⊢
      intro h; apply hi; rw [h]; rfl
    let D : I →₀ ℕ := Finsupp.ofSupportFinite _ hfin
    have hDE : phi Z e D = E := by
      ext v
      by_cases hv : v ∈ Z
      · rw [phi_Z Z e D v hv, hZ v hv]
      · have : v = (e (e.symm ⟨v, hv⟩)).1 := by simp
        rw [this, phi_apply]
        simp only [D, Finsupp.ofSupportFinite_coe]
        exact Int.toNat_of_nonneg (hnn _)
    refine ⟨D, ?_, hDE⟩
    show (D.sum fun i m => m * dg i) = n
    have := phi_deg Z e dg hdg D
    rw [hDE, hdeg] at this
    exact_mod_cast this.symm

theorem coeff_eulerProduct_eq_sum_effective {I R : Type} [CommRing R] (Z : Finset (B.HPlace ka K)) (e : I ≃ {x : B.HPlace ka K // x ∉ Z})
    (dg : I → ℕ) (hdg : ∀ i, (e i).1.deg = dg i) (c : B.HPlace ka K → R) (n : ℕ) :
    PowerSeries.coeff n (EulerProductAndPowerSums.EulerProductSeries dg fun i => c (e i).1) =
      ∑ᶠ (E : B.HDiv ka K) (_ : 0 ≤ E ∧ E.deg = (n : ℤ) ∧ ∀ v ∈ Z, E v = 0), ∏ v ∈ E.support, c v ^ (E v).toNat := by
  unfold EulerProductAndPowerSums.EulerProductSeries
  rw [PowerSeries.coeff_mk]
  refine finsum_mem_eq_of_bijOn (phi Z e) (phi_bij Z e dg hdg n) fun D _ => ?_
  rw [phi_prod]

end EulerProductCoefficients
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
