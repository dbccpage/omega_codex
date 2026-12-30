import Mathlib
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.f6_63u

theorem fiber0 {A B' : Type} [CommRing A] [CommRing B'] [IsDomain B'] [Algebra A B'] [Algebra.Etale A B']
    (P : Ideal B') [P.IsPrime] (hP : P.under A = ⊥) : P = ⊥ := by
  have h0 : (⊥ : Ideal B').under A = P.under A := by
    rw [hP]; exact le_antisymm (hP ▸ Ideal.comap_mono bot_le) bot_le
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ P bot_le h0).symm

theorem radical_sInf {R : Type} [CommRing R] (S : Set (Ideal R)) (hS : ∀ P ∈ S, P.IsPrime) : (sInf S).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_sInf.2 fun P hP => (hS P hP).mem_of_pow_mem n (Ideal.mem_sInf.1 hn hP)

theorem sect_etale {A B' X : Type} [CommRing A] [CommRing B'] [CommRing X] [Algebra A B'] [Algebra A X]
    (σ : B' ⊗[A] X →ₐ[B'] B') (E : B' ⊗[A] X) (hE : σ E = 1) [IsReduced (B' ⊗[A] X)]
    (hk : ∀ (P : Ideal (B' ⊗[A] X)), P.IsPrime → E ∉ P → ∀ w, σ w = 0 → w ∈ P) :
    Algebra.Etale B' (Localization.Away E) := by
  classical
  have key : ∀ w : B' ⊗[A] X, algebraMap _ (Localization.Away E) w =
      algebraMap (B' ⊗[A] X) (Localization.Away E) (algebraMap B' _ (σ w)) := by
    intro w
    have hw : σ (w - algebraMap B' _ (σ w)) = 0 := by
      rw [map_sub, AlgHom.commutes]; simp
    have hnil : IsNilpotent (algebraMap _ (Localization.Away E) (w - algebraMap B' _ (σ w))) := by
      rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
      intro Q hQ
      have hQ' : Q.IsPrime := hQ
      refine hk (Q.comap (algebraMap _ (Localization.Away E))) (Ideal.comap_isPrime _ _) ?_ _ hw
      intro hE'
      rw [Ideal.mem_comap] at hE'
      exact hQ'.ne_top (Ideal.eq_top_of_isUnit_mem _ hE' (IsLocalization.Away.algebraMap_isUnit E))
    have h0 := hnil.eq_zero
    rwa [map_sub, sub_eq_zero] at h0
  have key' : ∀ w : B' ⊗[A] X, algebraMap _ (Localization.Away E) w = algebraMap B' (Localization.Away E) (σ w) := by
    intro w; rw [key w, ← IsScalarTower.algebraMap_apply]
  have inj : Function.Injective (Algebra.ofId B' (Localization.Away E)) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have hb' : algebraMap (B' ⊗[A] X) (Localization.Away E) (algebraMap B' _ b) = 0 := by
      rw [← IsScalarTower.algebraMap_apply]; exact hb
    obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers E) _ _).1 hb'
    obtain ⟨n, rfl⟩ := hm
    have := congrArg σ hm0
    rw [map_mul, map_pow, hE, one_pow, one_mul, AlgHom.commutes, map_zero] at this
    simpa using this
  have surj : Function.Surjective (Algebra.ofId B' (Localization.Away E)) := by
    intro z
    obtain ⟨⟨w, m⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.Away E) (Submonoid.powers E) z
    obtain ⟨n, hn⟩ := m.2
    have hσm : σ (m : B' ⊗[A] X) = 1 := by rw [← hn, map_pow, hE, one_pow]
    refine ⟨σ w, ?_⟩
    show algebraMap B' _ (σ w) = _
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, key', key' (m : B' ⊗[A] X), hσm, map_one, mul_one]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId B' (Localization.Away E)) ⟨inj, surj⟩)

theorem away_mul_etale {A X : Type} [CommRing A] [CommRing X] [Algebra A X] (g g' : X)
    [Algebra.Etale A (Localization.Away g)] : Algebra.Etale A (Localization.Away (g * g')) := by
  have : IsLocalization.Away (g * g') (Localization.Away (algebraMap X (Localization.Away g) g')) :=
    IsLocalization.Away.mul' (Localization.Away g) _ g g'
  let e : Localization.Away (g * g') ≃ₐ[X] Localization.Away (algebraMap X (Localization.Away g) g') :=
    IsLocalization.algEquiv (Submonoid.powers (g * g')) _ _
  exact Algebra.Etale.of_equiv (e.restrictScalars A).symm

theorem sect_etale' {A B' X : Type} [CommRing A] [CommRing B'] [CommRing X] [Algebra A B'] [Algebra A X]
    (σ : B' ⊗[A] X →ₐ[B'] B') (E : B' ⊗[A] X) (hE : σ E = 1) [IsReduced (B' ⊗[A] X)]
    (hk : ∀ (K : Type) [Field K] (z : B' ⊗[A] X →+* K), z E ≠ 0 → ∀ w, σ w = 0 → z w = 0) :
    Algebra.Etale B' (Localization.Away E) := by
  refine sect_etale σ E hE fun P hP hEP w hw => ?_
  haveI := hP
  have hz : ∀ w, algebraMap (B' ⊗[A] X) P.ResidueField w = 0 ↔ w ∈ P :=
    fun w => Ideal.algebraMap_residueField_eq_zero (I := P)
  exact (hz w).1 (hk P.ResidueField (algebraMap _ _) (fun h => hEP ((hz E).1 h)) w hw)

theorem exists_point {A M N : Type} [CommRing A] [CommRing M] [CommRing N] [Algebra A M] [Algebra A N]
    (P : Ideal (M ⊗[A] N)) [P.IsPrime] : ∃ (K : Type) (_ : Field K) (z : M ⊗[A] N →+* K), ∀ w, z w = 0 ↔ w ∈ P :=
  ⟨P.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero (I := P)⟩

theorem ker_ideal {A M N K : Type} [CommRing A] [CommRing M] [CommRing N] [Algebra A M] [Algebra A N] [Field K]
    (z : M ⊗[A] N →+* K) : ∃ P : Ideal (M ⊗[A] N), P.IsPrime ∧ ∀ w, w ∈ P ↔ z w = 0 :=
  ⟨RingHom.ker z, RingHom.ker_isPrime z, fun _ => RingHom.mem_ker⟩

end ArtinGaloisProofs.f6_63u
