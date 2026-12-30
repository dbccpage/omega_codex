import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.FamilyAtLevel
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem lev_large (b : FiniteOrderDiamondBase D c) : ∃ a : ℕ, ∀ n, a ≤ n →
    ∀ x : Fin D.r → ℤ_[B.p], b.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1 := by
  obtain ⟨k, hk, hδk⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' B.p (Fact.out : B.p.Prime).one_lt.ne'
  have hu : IsUnit (m : ℤ_[B.p]) := by
    by_contra h
    have h1 := PadicInt.not_isUnit_iff.1 h
    have h2 : ‖((m : ℤ) : ℤ_[B.p])‖ < 1 := by simpa using h1
    rw [PadicInt.norm_int_lt_one_iff_dvd] at h2
    exact hm (Int.natCast_dvd_natCast.1 h2)
  obtain ⟨u, hu'⟩ := hu
  refine ⟨a, fun n hn x => ?_⟩
  set z : Fin D.r → ℤ_[B.p] := ((B.p : ℤ_[B.p]) ^ (n - a) * ((u⁻¹ : ℤ_[B.p]ˣ) : ℤ_[B.p])) • x with hz
  have hx : (B.p : ℤ_[B.p]) ^ n • x = (B.p ^ a * m) • z := by
    rw [hz, ← Nat.cast_smul_eq_nsmul ℤ_[B.p], smul_smul]
    congr 1
    have h1 : (u : ℤ_[B.p]) * ((u⁻¹ : ℤ_[B.p]ˣ) : ℤ_[B.p]) = 1 := by simp
    rw [hu'] at h1
    push_cast
    calc (B.p : ℤ_[B.p]) ^ n = (B.p : ℤ_[B.p]) ^ a * (B.p : ℤ_[B.p]) ^ (n - a) * 1 := by
          rw [mul_one, ← pow_add, Nat.add_sub_cancel' hn]
      _ = _ := by rw [← h1]; ring
  rw [hx, ofAdd_nsmul, map_pow, ← MonoidHom.pow_apply, hδk, MonoidHom.one_apply]

section triv
variable (b : FiniteOrderDiamondBase D c) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (n : ℕ)

def sTriv : LevelWeightDiamondAlgebra D c n →+* WeightIwasawaAlgebra D b.c' :=
  MonoidAlgebra.liftNCRingHom (f.comp (inW D c)) 1 fun _ _ => Commute.all _ _

def ρTriv : AbstractLevelHeckeAlgebra D c n →+* WeightIwasawaAlgebra D b.c' :=
  Ideal.Quotient.lift (heckeRelationIdeal D c n) (MvPolynomial.eval₂Hom (sTriv b f n) fun _ => 1) fun a ha => by
    have : heckeRelationIdeal D c n ≤ RingHom.ker (MvPolynomial.eval₂Hom (sTriv b f n) fun _ => (1 : WeightIwasawaAlgebra D b.c')) := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨w, rfl⟩
      simp [RingHom.mem_ker]
    exact this ha

def overDef : Over b (AbstractLevelHeckeAlgebra D c n) where
  Z := WeightIwasawaAlgebra D b.c'
  dom := (ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) b.c').1
  ρ := ρTriv b f n
  inj := fun _ _ h => h
  fin := Module.Finite.self _
  gen := by
    rw [eq_top_iff]
    intro z _
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range (ρTriv b f n))) z

end triv

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
