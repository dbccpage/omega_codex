import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def effectiveDivisorOff (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) :
    B.HDiv ka K :=
  Finsupp.mapDomain Subtype.val (E.mapRange (fun k : ℕ => (k : ℤ)) Nat.cast_zero)

theorem effectiveDivisorOff_apply (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ)
    (v : B.HPlace ka K) : effectiveDivisorOff f E v = if h : v ∈ f then 0 else (E ⟨v, h⟩ : ℤ) := by
  unfold effectiveDivisorOff
  split_ifs with h
  · apply Finsupp.mapDomain_of_notMem_range; rintro ⟨x, rfl⟩; exact x.2 h
  · have := Finsupp.mapDomain_apply_of_injective Subtype.val_injective
      (E.mapRange (fun k : ℕ => (k : ℤ)) Nat.cast_zero) ⟨v, h⟩
    simpa using this

theorem effectiveDivisorOff_deg (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) :
    (effectiveDivisorOff f E).deg = ((E.sum fun x k => k * x.1.deg : ℕ) : ℤ) := by
  unfold effectiveDivisorOff B.HDiv.deg
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
    Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

theorem effectiveDivisorOff_prod (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ)
    {M : Type} [CommMonoid M] (h : B.HPlace ka K → ℤ → M) (h0 : ∀ v, h v 0 = 1) :
    (effectiveDivisorOff f E).prod h = E.prod fun x k => h x.1 (k : ℤ) := by
  unfold effectiveDivisorOff
  rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
  exact Finsupp.prod_mapRange_index (fun a => h0 a.1)

theorem effectiveDivisorOff_nonneg (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) :
    0 ≤ effectiveDivisorOff f E := by
  intro v
  rw [effectiveDivisorOff_apply]
  split_ifs <;> simp

theorem effectiveDivisorOff_eq_zero_of_mem (f : Finset (B.HPlace ka K)) (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) :
    ∀ v ∈ f, effectiveDivisorOff f E v = 0 := by
  intro v hv
  rw [effectiveDivisorOff_apply, dif_pos hv]

theorem finsum_prod_completeHomogeneous_eq_lSeriesCoeff {R : Type} [CommRing R] (pi : B.HPlace ka K → Kˣ)
    (f : Finset (B.HPlace ka K)) (la : B.HDiv ka K → R) (ch : Ide ka K →* Rˣ)
    (A : B.HPlace ka K → Multiset R)
    (hla : ∀ E : B.HDiv ka K, 0 ≤ E → (∀ v ∈ f, E v = 0) →
      la E = ∏ x ∈ E.support, hC (A x) (E x).toNat) (n : ℕ) :
    ∑ᶠ (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) (_ : (E.sum fun x k => k * x.1.deg) = n),
        E.prod (fun x k => hC ((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : R)) k) =
      cf pi la ch f (n : ℤ) := by
  unfold cf
  have hbij : Set.BijOn (effectiveDivisorOff f)
      {E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ | (E.sum fun x k => k * x.1.deg) = n}
      {D : B.HDiv ka K | 0 ≤ D ∧ D.deg = (n : ℤ) ∧ ∀ v ∈ f, D v = 0} := by
    refine ⟨?_, ?_, ?_⟩
    · intro E hE
      refine ⟨effectiveDivisorOff_nonneg f E, ?_, effectiveDivisorOff_eq_zero_of_mem f E⟩
      rw [effectiveDivisorOff_deg]
      exact_mod_cast hE
    · intro E1 _ E2 _ h
      ext x
      have := congrArg (fun D : B.HDiv ka K => D x.1) h
      simp only [effectiveDivisorOff_apply, dif_neg x.2] at this
      exact_mod_cast this
    · rintro D ⟨hD0, hDd, hDf⟩
      let E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ :=
        (D.subtypeDomain (fun v => v ∉ f)).mapRange Int.toNat (by simp)
      have hφ : effectiveDivisorOff f E = D := by
        ext v
        rw [effectiveDivisorOff_apply]
        split_ifs with h
        · exact (hDf v h).symm
        · simp [E, Int.toNat_of_nonneg (hD0 v)]
      refine ⟨E, ?_, hφ⟩
      have := effectiveDivisorOff_deg f E
      rw [hφ, hDd] at this
      exact_mod_cast this.symm
  have key := finsum_mem_eq_of_bijOn (effectiveDivisorOff f) hbij
    (f := fun E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ =>
      E.prod (fun x k => hC ((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : R)) k))
    (g := fun D : B.HDiv ka K => la D * (ch (piE pi D) : R)) (by
      intro E _
      rw [hla _ (effectiveDivisorOff_nonneg f E) (effectiveDivisorOff_eq_zero_of_mem f E), character_piE_eq_finsupp_prod]
      have e1 : (∏ x ∈ (effectiveDivisorOff f E).support, hC (A x) ((effectiveDivisorOff f E) x).toNat) =
          E.prod fun x k => hC (A x.1) k := by
        have := effectiveDivisorOff_prod f E (fun v k => hC (A v) k.toNat) (fun v => by
          simp [completeHomogeneous_zero])
        simpa [Finsupp.prod] using this
      have e2 : (((effectiveDivisorOff f E).prod fun v k => ch (piE pi (Finsupp.single v 1)) ^ k : Rˣ) : R) =
          E.prod fun x k => (ch (piE pi (Finsupp.single x.1 1)) : R) ^ k := by
        rw [effectiveDivisorOff_prod f E _ (fun v => zpow_zero _)]
        simp [Finsupp.prod, Units.coe_prod]
      rw [e1, e2, ← Finsupp.prod_mul]
      apply Finsupp.prod_congr
      intro x _
      rw [hC_scale]; ring)
  simpa only [Set.mem_ofPred_eq] using key

end FunctionFieldLFunctionRoots
end G
end PadicSections
