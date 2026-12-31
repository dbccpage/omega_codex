import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.AugmentationSeparated
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitModelComplex
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ}

section stage
variable (P : ∀ 𝔞 : OpenIwasawaIdeal D c n, MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1))
  (t : ∀ 𝔞 : OpenIwasawaIdeal D c n, OmT D c W0 n → ∀ i, Matrix (Fin ((P 𝔞).rk i)) (Fin ((P 𝔞).rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞.1))
  (rk : ℕ → ℕ)

structure Stage (k : ℕ) where
  Dm : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
  g : ∀ i, Matrix (Fin ((P (AugmentationPowerChain D c n k)).rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
  g' : ∀ i, Matrix (Fin (rk i)) (Fin ((P (AugmentationPowerChain D c n k)).rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
  T : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n k).1)
  iso : IsMatrixComplexIso (P (AugmentationPowerChain D c n k)).d Dm g g'
  ch : ∀ ω, IsChain Dm (T ω)
  hp : ∀ ω, ChainHomotopic Dm (fun i => g' i * t (AugmentationPowerChain D c n k) ω i * g i) (T ω)

theorem step (ht : ∀ (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P 𝔞).d (t 𝔞 ω))
    (hR : ∀ (𝔞' 𝔞 : OpenIwasawaIdeal D c n) (h : 𝔞'.1 ≤ 𝔞.1), ModelReductionIso h (P 𝔞') (t 𝔞') (P 𝔞) (t 𝔞)) (k : ℕ)
    (s : Stage P t rk k) : ∃ s' : Stage P t rk (k + 1),
      (∀ i, (s'.Dm i).map (Ideal.Quotient.factor (I_le k)) = s.Dm i) ∧
      ∀ ω i, (s'.T ω i).map (Ideal.Quotient.factor (I_le k)) = s.T ω i := by
  obtain ⟨r, r', hr1, hr2, hrc, hrh⟩ := hR (AugmentationPowerChain D c n (k + 1)) (AugmentationPowerChain D c n k) (I_le k)
  let f := Ideal.Quotient.factor (I_le (D := D) (c := c) (n := n) k)
  have hsurj : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have hisoR : IsMatrixComplexIso (P (AugmentationPowerChain D c n k)).d (fun i => ((P (AugmentationPowerChain D c n (k + 1))).d i).map f) r r' := ⟨hr1, hr2, hrc⟩
  have hA := hisoR.symm.comp s.iso
  choose G G' hG1 hG2 hGm hG'm using fun i =>
    lift_inv f hsurj (sqz k) (r' i * s.g i) (s.g' i * r i) (hA.1 i) (hA.2.1 i)
  let P' := P (AugmentationPowerChain D c n (k + 1))
  let Dm' : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n (k + 1)).1) :=
    fun i => G' (i + 1) * P'.d i * G i
  have hiso' : IsMatrixComplexIso P'.d Dm' G G' := ⟨hG1, hG2, fun i => by
    show _ = G (i + 1) * (G' (i + 1) * P'.d i * G i)
    rw [Matrix.mul_assoc (G' (i + 1)), ← Matrix.mul_assoc (G (i + 1)), hG2, Matrix.one_mul]⟩
  have hDred : ∀ i, (Dm' i).map f = s.Dm i := fun i => by
    simp only [Dm', Matrix.map_mul, hGm, hG'm]; exact hA.conj_d i
  let X : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n (k + 1)).1) :=
    fun ω i => G' i * t (AugmentationPowerChain D c n (k + 1)) ω i * G i
  have hXch : ∀ ω, IsChain Dm' (X ω) := fun ω => hiso'.chain (ht _ ω)
  have c2 : ∀ ω, ChainHomotopic s.Dm (fun i => (X ω i).map f) (s.T ω) := fun ω => by
    have c1 := chainHomotopic_mul_mul hA (hrh ω)
    have eqL : ∀ i, s.g' i * t (AugmentationPowerChain D c n k) ω i * s.g i =
        (s.g' i * r i) * (r' i * t (AugmentationPowerChain D c n k) ω i * r i) * (r' i * s.g i) := fun i => by
      simp only [Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (r i) (r' i), hr2 i, Matrix.one_mul]
    have eqR : ∀ i, (s.g' i * r i) * (t (AugmentationPowerChain D c n (k + 1)) ω i).map f * (r' i * s.g i) = (X ω i).map f := fun i => by
      simp only [X, Matrix.map_mul, hGm, hG'm]
    have c1' : ChainHomotopic s.Dm (fun i => s.g' i * t (AugmentationPowerChain D c n k) ω i * s.g i) (fun i => (X ω i).map f) :=
      chainHomotopic_trans₅ (chainHomotopic_of_eq₂ eqL) (chainHomotopic_trans₅ c1 (chainHomotopic_of_eq₂ eqR))
    exact chainHomotopic_trans₅ (chainHomotopic_symm₅ c1') (s.hp ω)
  choose hh hhh using fun ω => exists_hcor_of_chainHomotopic (c2 ω)
  let H : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) (LevelWeightDiamondAlgebra D c n ⧸ (AugmentationPowerChain D c n (k + 1)).1) :=
    fun ω i => liftM f hsurj (hh ω i)
  have hdd' : ∀ i, Dm' (i + 1) * Dm' i = 0 := hiso'.dd P'.dd
  refine ⟨⟨Dm', G, G', fun ω i => X ω i - homotopyBoundary Dm' (H ω) i, hiso',
    fun ω => isChain_of_chainHomotopic₂ hdd' (hXch ω) (chainHomotopic_sub_hcor _ _), fun ω => chainHomotopic_sub_hcor _ _⟩, hDred, fun ω i => ?_⟩
  show (X ω i - homotopyBoundary Dm' (H ω) i).map f = s.T ω i
  rw [Matrix.map_sub _ (map_sub f), map_hcor, hhh ω i]
  congr 2
  · exact funext hDred
  · exact funext fun i => liftM_map f hsurj _

variable {P t} in
def stage0 (ht : ∀ (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P 𝔞).d (t 𝔞 ω)) :
    Stage P t (P (AugmentationPowerChain D c n 0)).rk 0 :=
  ⟨(P (AugmentationPowerChain D c n 0)).d, fun _ => 1, fun _ => 1, t (AugmentationPowerChain D c n 0),
    ⟨fun _ => Matrix.one_mul 1, fun _ => Matrix.one_mul 1, fun _ => by rw [Matrix.mul_one, Matrix.one_mul]⟩,
    ht _, fun ω => chainHomotopic_of_eq₂ fun i => by rw [Matrix.one_mul, Matrix.mul_one]⟩

variable {P t} in
def compatibleComplexSequence (ht : ∀ (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P 𝔞).d (t 𝔞 ω))
    (hR : ∀ (𝔞' 𝔞 : OpenIwasawaIdeal D c n) (h : 𝔞'.1 ≤ 𝔞.1), ModelReductionIso h (P 𝔞') (t 𝔞') (P 𝔞) (t 𝔞)) :
    ∀ k, Stage P t (P (AugmentationPowerChain D c n 0)).rk k
  | 0 => stage0 ht
  | k + 1 => Classical.choose (step P t _ ht hR k (compatibleComplexSequence ht hR k))

variable {P t} in
theorem compatibleComplexSequence_spec (ht : ∀ (𝔞 : OpenIwasawaIdeal D c n) (ω : OmT D c W0 n), IsChain (P 𝔞).d (t 𝔞 ω))
    (hR : ∀ (𝔞' 𝔞 : OpenIwasawaIdeal D c n) (h : 𝔞'.1 ≤ 𝔞.1), ModelReductionIso h (P 𝔞') (t 𝔞') (P 𝔞) (t 𝔞)) (k : ℕ) :
    (∀ i, ((compatibleComplexSequence ht hR (k + 1)).Dm i).map (Ideal.Quotient.factor (I_le k)) = (compatibleComplexSequence ht hR k).Dm i) ∧
      ∀ ω i, ((compatibleComplexSequence ht hR (k + 1)).T ω i).map (Ideal.Quotient.factor (I_le k)) = (compatibleComplexSequence ht hR k).T ω i :=
  Classical.choose_spec (step P t _ ht hR k (compatibleComplexSequence ht hR k))
end stage
end ArtinGaloisProofs.InverseLimitModelComplex
