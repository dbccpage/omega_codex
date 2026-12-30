import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.OccurringPoints
import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.GenericFibre
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63v

section
variable {A R B' : Type} [CommRing A] [CommRing R] [CommRing B'] [Algebra A R] [Algebra A B']

theorem tensorProduct_comm_includeRight (r : R) :
    Algebra.TensorProduct.comm A B' R (Algebra.TensorProduct.includeRight r) = algebraMap R (R ⊗[A] B') r := by
  show Algebra.TensorProduct.comm A B' R (1 ⊗ₜ r) = r ⊗ₜ 1
  rw [Algebra.TensorProduct.comm_tmul]

theorem down [Algebra.Etale A B'] (Q : Ideal R) [Q.IsPrime] (𝔔 : Ideal (B' ⊗[A] R)) [𝔔.IsPrime]
    (hQ : ∀ r ∈ Q, Algebra.TensorProduct.includeRight (R := A) (A := B') r ∈ 𝔔) :
    ∃ P : Ideal (B' ⊗[A] R), P.IsPrime ∧ P ≤ 𝔔 ∧
      ∀ r, Algebra.TensorProduct.includeRight (R := A) (A := B') r ∈ P ↔ r ∈ Q := by
  set eq := Algebra.TensorProduct.comm A B' R
  set Q' : Ideal (R ⊗[A] B') := 𝔔.comap eq.symm
  haveI : Q'.IsPrime := Ideal.comap_isPrime _ _
  set q : Ideal R := Q'.comap (algebraMap R (R ⊗[A] B'))
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : Q'.LiesOver q := ⟨rfl⟩
  have hqd : ∀ r, algebraMap R (R ⊗[A] B') r ∈ Q' ↔ Algebra.TensorProduct.includeRight (R := A) (A := B') r ∈ 𝔔 := by
    intro r
    show (eq.symm (algebraMap R (R ⊗[A] B') r)) ∈ 𝔔 ↔ _
    rw [← tensorProduct_comm_includeRight, AlgEquiv.symm_apply_apply]
  have hle : Q ≤ q := fun r hr => (hqd r).2 (hQ r hr)
  obtain ⟨P', hP'le, hP', hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Q) Q' hle
  refine ⟨P'.comap eq, Ideal.comap_isPrime _ _, ?_, ?_⟩
  · intro x hx
    have h1 : eq x ∈ Q' := hP'le hx
    have h2 : eq.symm (eq x) ∈ 𝔔 := h1
    simpa using h2
  · intro r
    rw [Ideal.mem_comap, tensorProduct_comm_includeRight, hlies.over (p := Q)]
    rfl

theorem I0_dom [Algebra.Etale A B'] [IsDomain B'] (Q : Ideal R) [Q.IsPrime]
    (hQ : ∀ a : A, algebraMap A R a ∈ Q → a = 0) {F : Type} [Field F] (Φ : B' ⊗[A] R →+* F)
    (hQΦ : ∀ r ∈ Q, Φ (Algebra.TensorProduct.includeRight r) = 0) (E : B' ⊗[A] R) (hE : Φ E ≠ 0) (x : B')
    (hfac : ∀ P : Ideal (B' ⊗[A] R), P.IsPrime → E ∉ P →
      Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B') (B := R) x ∈ P) :
    x = 0 := by
  haveI : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  obtain ⟨P, hP, hPle, hPQ⟩ := down Q (RingHom.ker Φ) (fun r hr => RingHom.mem_ker.2 (hQΦ r hr))
  have hxP := hfac P hP (fun h => hE (RingHom.mem_ker.1 (hPle h)))
  set 𝔭 : Ideal B' := P.comap (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B') (B := R))
  haveI : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have h0 : 𝔭.under A = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    apply hQ
    rw [← hPQ]
    have : (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B') (B := R)) (algebraMap A B' a) ∈ P := ha
    convert this using 1
    show (1 : B') ⊗ₜ algebraMap A R a = algebraMap A B' a ⊗ₜ (1 : R)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (TensorProduct.smul_tmul _ _ _).symm
  have h𝔭 := fiber0 𝔭 h0
  have hx𝔭 : x ∈ 𝔭 := hxP
  rw [h𝔭] at hx𝔭
  exact (Ideal.mem_bot).1 hx𝔭

theorem nbhd [Algebra.Etale A B'] (E : B' ⊗[A] R) (P0 : Ideal (B' ⊗[A] R)) [P0.IsPrime] (hE : E ∉ P0) :
    ∃ g : R, Algebra.TensorProduct.includeRight (R := A) (A := B') g ∉ P0 ∧
      ∀ p : Ideal R, p.IsPrime → g ∉ p → ∃ P : Ideal (B' ⊗[A] R), P.IsPrime ∧ E ∉ P ∧
        ∀ r, Algebra.TensorProduct.includeRight (R := A) (A := B') r ∈ P ↔ r ∈ p := by
  set eq := Algebra.TensorProduct.comm A B' R
  set U : Set (PrimeSpectrum (R ⊗[A] B')) := SetLike.coe (PrimeSpectrum.basicOpen (eq E))
  have hU : IsOpen (PrimeSpectrum.comap (algebraMap R (R ⊗[A] B')) '' U) :=
    etale_open A B' R U (PrimeSpectrum.basicOpen (eq E)).isOpen
  haveI : (P0.comap eq.symm).IsPrime := Ideal.comap_isPrime _ _
  set x0 : PrimeSpectrum (R ⊗[A] B') := ⟨P0.comap eq.symm, inferInstance⟩
  have hx0 : x0 ∈ U := by
    show eq E ∉ P0.comap eq.symm
    rw [Ideal.mem_comap, AlgEquiv.symm_apply_apply]; exact hE
  have hmem : PrimeSpectrum.comap (algebraMap R (R ⊗[A] B')) x0 ∈
      PrimeSpectrum.comap (algebraMap R (R ⊗[A] B')) '' U := ⟨x0, hx0, rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, hgx, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem hU
  refine ⟨g, ?_, ?_⟩
  · intro hg
    apply hgx
    show algebraMap R (R ⊗[A] B') g ∈ P0.comap eq.symm
    rw [Ideal.mem_comap, ← tensorProduct_comm_includeRight, AlgEquiv.symm_apply_apply]; exact hg
  · intro p hp hgp
    obtain ⟨P'', hP''U, hP''⟩ := hgU (show (⟨p, hp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen g from hgp)
    refine ⟨P''.asIdeal.comap eq, Ideal.comap_isPrime _ _, hP''U, fun r => ?_⟩
    rw [Ideal.mem_comap, tensorProduct_comm_includeRight]
    show _ ↔ r ∈ (⟨p, hp⟩ : PrimeSpectrum R).asIdeal
    rw [← hP'']
    rfl

theorem phi_exists {F : Type} [Field F] (u : B' →+* F) (v : R →+* F)
    (h : ∀ a : A, u (algebraMap A B' a) = v (algebraMap A R a)) :
    ∃ Φ : B' ⊗[A] R →+* F, (∀ z, Φ (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B') (B := R) z) = u z) ∧
      ∀ x, Φ (Algebra.TensorProduct.includeRight (R := A) (A := B') x) = v x := by
  letI : Algebra A F := (v.comp (algebraMap A R)).toAlgebra
  let uA : B' →ₐ[A] F := { u with commutes' := fun a => h a }
  let vA : R →ₐ[A] F := { v with commutes' := fun _ => rfl }
  refine ⟨(Algebra.TensorProduct.lift uA vA fun _ _ => Commute.all _ _).toRingHom, fun z => ?_, fun x => ?_⟩
  · show Algebra.TensorProduct.lift uA vA _ (z ⊗ₜ 1) = u z
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  · show Algebra.TensorProduct.lift uA vA _ (1 ⊗ₜ x) = v x
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

theorem exists_field_point_ker_eq_prime (P : Ideal (B' ⊗[A] R)) (hP : P.IsPrime) :
    ∃ (K : Type) (_ : Field K) (z : B' ⊗[A] R →+* K), ∀ w, z w = 0 ↔ w ∈ P := by
  haveI := hP
  let z : B' ⊗[A] R →+* P.ResidueField :=
    { toFun := fun w => algebraMap (B' ⊗[A] R) P.ResidueField w
      map_one' := (algebraMap (B' ⊗[A] R) P.ResidueField).map_one
      map_mul' := (algebraMap (B' ⊗[A] R) P.ResidueField).map_mul
      map_zero' := (algebraMap (B' ⊗[A] R) P.ResidueField).map_zero
      map_add' := (algebraMap (B' ⊗[A] R) P.ResidueField).map_add }
  exact ⟨P.ResidueField, inferInstance, z, fun w => Ideal.algebraMap_residueField_eq_zero (I := P)⟩

end
end ArtinGaloisProofs.f6_63v
