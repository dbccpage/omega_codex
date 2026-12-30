import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.ComplexTower
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitModelComplex

section prod
variable {A : Type} [CommRing A] {r1 r2 : ℕ → ℕ} {d1 : ∀ i, Matrix (Fin (r1 (i + 1))) (Fin (r1 i)) A}
  {d2 : ∀ i, Matrix (Fin (r2 (i + 1))) (Fin (r2 i)) A}
  {g : ∀ i, Matrix (Fin (r1 i)) (Fin (r2 i)) A} {g' : ∀ i, Matrix (Fin (r2 i)) (Fin (r1 i)) A}

theorem prodH (hI : IsMatrixComplexIso d1 d2 g g') {t1 t2 : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) A}
    {u1 u2 : ∀ i, Matrix (Fin (r2 i)) (Fin (r2 i)) A} (hc1 : IsChain d1 t1) (hu2 : IsChain d2 u2)
    (h1 : ChainHomotopic d2 (fun i => g' i * t1 i * g i) u1) (h2 : ChainHomotopic d2 (fun i => g' i * t2 i * g i) u2) :
    ChainHomotopic d2 (fun i => u1 i * u2 i) (fun i => g' i * (t1 i * t2 i) * g i) := by
  refine chainHomotopic_trans₅ (chainHomotopic_mul₃ hu2 (hI.chain hc1) (chainHomotopic_symm₅ h1) (chainHomotopic_symm₅ h2)) (chainHomotopic_of_eq₂ fun i => ?_)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g i) (g' i), hI.2.1 i, Matrix.one_mul]

theorem relH (hI : IsMatrixComplexIso d1 d2 g g') {t1 t2 W : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) A}
    {u1 u2 : ∀ i, Matrix (Fin (r2 i)) (Fin (r2 i)) A} (hc1 : IsChain d1 t1) (hu2 : IsChain d2 u2)
    (h1 : ChainHomotopic d2 (fun i => g' i * t1 i * g i) u1) (h2 : ChainHomotopic d2 (fun i => g' i * t2 i * g i) u2)
    (hL : ChainHomotopic d1 (fun i => t1 i * t2 i) W) :
    ChainHomotopic d2 (fun i => u1 i * u2 i) (fun i => g' i * W i * g i) :=
  chainHomotopic_trans₅ (prodH hI hc1 hu2 h1 h2) (chainHomotopic_mul_mul hI hL)

theorem chainHomotopic_comm_of_conj (hI : IsMatrixComplexIso d1 d2 g g') {t1 t2 : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) A}
    {u1 u2 : ∀ i, Matrix (Fin (r2 i)) (Fin (r2 i)) A} (hc1 : IsChain d1 t1) (hc2 : IsChain d1 t2)
    (hu1 : IsChain d2 u1) (hu2 : IsChain d2 u2)
    (h1 : ChainHomotopic d2 (fun i => g' i * t1 i * g i) u1) (h2 : ChainHomotopic d2 (fun i => g' i * t2 i * g i) u2)
    (hL : ChainHomotopic d1 (fun i => t1 i * t2 i) (fun i => t2 i * t1 i)) :
    ChainHomotopic d2 (fun i => u1 i * u2 i) (fun i => u2 i * u1 i) :=
  chainHomotopic_trans₅ (relH hI hc1 hu2 h1 h2 hL) (chainHomotopic_symm₅ (prodH hI hc2 hu1 h2 h1))

theorem chainHomotopic_mul_one_of_conj (hI : IsMatrixComplexIso d1 d2 g g') {t1 t2 : ∀ i, Matrix (Fin (r1 i)) (Fin (r1 i)) A}
    {u1 u2 : ∀ i, Matrix (Fin (r2 i)) (Fin (r2 i)) A} (hc1 : IsChain d1 t1) (hu2 : IsChain d2 u2)
    (h1 : ChainHomotopic d2 (fun i => g' i * t1 i * g i) u1) (h2 : ChainHomotopic d2 (fun i => g' i * t2 i * g i) u2)
    (hL : ChainHomotopic d1 (fun i => t1 i * t2 i) 1) :
    ChainHomotopic d2 (fun i => u1 i * u2 i) 1 :=
  chainHomotopic_trans₅ (relH hI hc1 hu2 h1 h2 hL) (chainHomotopic_of_eq₂ fun i => by
    rw [Pi.one_apply, Pi.one_apply, Matrix.mul_one, hI.1 i])
end prod

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem lift_htpc' (hc : IwasawaCompleteForOpenIdeals) (hF : OpenFin) {rk : ℕ → ℕ} {m : ℕ} (hb : ∀ i, m < i → rk i = 0)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n)) (a b : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n))
    (h : ∀ 𝔞 : OpenIwasawaIdeal D c n, ChainHomotopic (fun i => (d i).map (Ideal.Quotient.mk 𝔞.1)) (fun i => (a i).map (Ideal.Quotient.mk 𝔞.1))
      (fun i => (b i).map (Ideal.Quotient.mk 𝔞.1))) :
    ChainHomotopic d a b := by
  have := ArtinGaloisProofs.CochainHomotopyLifting.finite_sigma (b := rk) hb (fun i => rk (i + 1))
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.CochainHomotopyLifting.limit hc hF (κ := (i : ℕ) × Fin (rk i) × Fin (rk (i + 1)))
    (fun 𝔞 x => ((a 0 - b 0).map (Ideal.Quotient.mk 𝔞.1) =
        (Matrix.of fun p q => x ⟨0, p, q⟩) * (d 0).map (Ideal.Quotient.mk 𝔞.1)) ∧
      ∀ i, (a (i + 1) - b (i + 1)).map (Ideal.Quotient.mk 𝔞.1) =
        (d i).map (Ideal.Quotient.mk 𝔞.1) * (Matrix.of fun p q => x ⟨i, p, q⟩) +
          (Matrix.of fun p q => x ⟨i + 1, p, q⟩) * (d (i + 1)).map (Ideal.Quotient.mk 𝔞.1))
    (by
      rintro 𝔞 𝔟 hle x ⟨h1, h2⟩
      let f := Ideal.Quotient.factor hle
      refine ⟨?_, fun i => ?_⟩
      · have := congrArg (fun M => Matrix.map M f) h1
        simp only [Matrix.map_mul, ArtinGaloisProofs.CochainHomotopyLifting.map_factor, f] at this
        exact this
      · have := congrArg (fun M => Matrix.map M f) (h2 i)
        simp only [Matrix.map_add f (map_add f), Matrix.map_mul, ArtinGaloisProofs.CochainHomotopyLifting.map_factor, f] at this
        exact this)
    (by
      intro 𝔞
      obtain ⟨H, h0, hs⟩ := h 𝔞
      refine ⟨fun s => H s.1 s.2.1 s.2.2, ?_, fun i => ?_⟩
      · rw [Matrix.map_sub _ (map_sub _)]; exact h0
      · rw [Matrix.map_sub _ (map_sub _)]; exact hs i)
  refine ⟨fun i => Matrix.of fun p q => k ⟨i, p, q⟩, ArtinGaloisProofs.CochainHomotopyLifting.sep_mat hc _ _ fun 𝔞 => ?_,
    fun i => ArtinGaloisProofs.CochainHomotopyLifting.sep_mat hc _ _ fun 𝔞 => ?_⟩
  · rw [Matrix.map_mul]; exact (hk 𝔞).1
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]; exact (hk 𝔞).2 i
end ArtinGaloisProofs.InverseLimitModelComplex
