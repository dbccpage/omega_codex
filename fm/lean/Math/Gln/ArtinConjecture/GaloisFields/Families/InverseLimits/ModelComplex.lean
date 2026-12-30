import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.HomotopyLift
set_option autoImplicit false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InverseLimitModelComplex

set_option maxHeartbeats 800000 in
theorem limM_main : ArtinGalois.Fam.LimitModelAtLevel := by
  unfold ArtinGalois.Fam.LimitModelAtLevel
  intro hc hF B D c W0 n P t ht hR m hm hL
  let S0 := compatibleComplexSequence ht hR
  have hb : ∀ i, m < i → (P (AugmentationPowerChain D c n 0)).rk i = 0 := hm (AugmentationPowerChain D c n 0) I0_ne_top
  have hDz : ∀ i a b, ∃ s : LevelWeightDiamondAlgebra D c n, ∀ k, Ideal.Quotient.mk (AugmentationPowerChain D c n k).1 s = (S0 k).Dm i a b :=
    fun i a b => exists_limit_of_compatible hc (fun k => (S0 k).Dm i a b) (fun k => by
      have := congrFun (congrFun ((compatibleComplexSequence_spec ht hR k).1 i) a) b
      simpa using this)
  choose dd hdd using hDz
  have hTz : ∀ ω i a b, ∃ s : LevelWeightDiamondAlgebra D c n, ∀ k, Ideal.Quotient.mk (AugmentationPowerChain D c n k).1 s = (S0 k).T ω i a b :=
    fun ω i a b => exists_limit_of_compatible hc (fun k => (S0 k).T ω i a b) (fun k => by
      have := congrFun (congrFun ((compatibleComplexSequence_spec ht hR k).2 ω i) a) b
      simpa using this)
  choose τ hτ using hTz
  let d : ∀ i, Matrix (Fin ((P (AugmentationPowerChain D c n 0)).rk (i + 1))) (Fin ((P (AugmentationPowerChain D c n 0)).rk i)) (LevelWeightDiamondAlgebra D c n) :=
    fun i => Matrix.of (dd i)
  let τm : OmT D c W0 n → ∀ i, Matrix (Fin ((P (AugmentationPowerChain D c n 0)).rk i)) (Fin ((P (AugmentationPowerChain D c n 0)).rk i)) (LevelWeightDiamondAlgebra D c n) :=
    fun ω i => Matrix.of (τ ω i)
  have hdk : ∀ k i, (d i).map (Ideal.Quotient.mk (AugmentationPowerChain D c n k).1) = (S0 k).Dm i := fun k i => by
    ext a b; exact hdd i a b k
  have hτk : ∀ k ω i, (τm ω i).map (Ideal.Quotient.mk (AugmentationPowerChain D c n k).1) = (S0 k).T ω i := fun k ω i => by
    ext a b; exact hτ ω i a b k
  have hdd0 : ∀ i, d (i + 1) * d i = 0 := fun i => matrix_eq_of_forall_map_augmentationPowerChain_eq hc _ _ fun k => by
    rw [Matrix.map_mul, hdk, hdk, (S0 k).iso.dd (P _).dd i, Matrix.map_zero _ (map_zero _)]
  have hch : ∀ ω, IsChain d (τm ω) := fun ω i => matrix_eq_of_forall_map_augmentationPowerChain_eq hc _ _ fun k => by
    rw [Matrix.map_mul, Matrix.map_mul, hdk, hτk, hτk]; exact (S0 k).ch ω i
  have hIso : ∀ 𝔞 : OpenIwasawaIdeal D c n, ∃ g g', IsMatrixComplexIso (P 𝔞).d (fun i => (d i).map (Ideal.Quotient.mk 𝔞.1)) g g' ∧
      ∀ ω, ChainHomotopic (fun i => (d i).map (Ideal.Quotient.mk 𝔞.1)) (fun i => g' i * t 𝔞 ω i * g i)
        (fun i => (τm ω i).map (Ideal.Quotient.mk 𝔞.1)) := by
    intro 𝔞
    obtain ⟨k, hk⟩ := cofinal 𝔞.1 𝔞.2
    obtain ⟨r, r', hr1, hr2, hrc, hrh⟩ := hR (AugmentationPowerChain D c n k) 𝔞 hk
    let f := Ideal.Quotient.factor hk
    have hisoR : IsMatrixComplexIso (P 𝔞).d (fun i => ((P (AugmentationPowerChain D c n k)).d i).map f) r r' := ⟨hr1, hr2, hrc⟩
    have hDm : (fun i => ((S0 k).Dm i).map f) = fun i => (d i).map (Ideal.Quotient.mk 𝔞.1) := funext fun i => by
      rw [← hdk k i, ArtinGaloisProofs.CochainHomotopyLifting.map_factor]
    have hTm : ∀ ω, (fun i => ((S0 k).T ω i).map f) = fun i => (τm ω i).map (Ideal.Quotient.mk 𝔞.1) :=
      fun ω => funext fun i => by rw [← hτk k ω i, ArtinGaloisProofs.CochainHomotopyLifting.map_factor]
    have hm := (S0 k).iso.map f
    rw [hDm] at hm
    refine ⟨_, _, hisoR.comp hm, fun ω => ?_⟩
    have c1 := chainHomotopic_mul_mul hm (hrh ω)
    have c2 := chainHomotopic_map₅ f ((S0 k).hp ω)
    rw [hDm, hTm] at c2
    refine chainHomotopic_trans₅ (chainHomotopic_of_eq₂ fun i => ?_) (chainHomotopic_trans₅ c1 (chainHomotopic_trans₅ (chainHomotopic_of_eq₂ fun i => ?_) c2))
    · simp only [Matrix.mul_assoc]
    · simp only [Matrix.map_mul]; rfl
  refine ⟨(P (AugmentationPowerChain D c n 0)).rk, d, τm, hdd0, hb, fun i a b => ?_, hch, ⟨?_, ?_, ?_⟩, fun 𝔞 => ?_⟩
  · refine inMax_of_nonunit ker_augmentation_le_augmentationPowerChain_zero _ ?_
    rw [show d i a b = dd i a b from rfl, hdd i a b 0]
    exact (P (AugmentationPowerChain D c n 0)).minimal i a b
  · intro x y
    refine lift_htpc' hc hF hb d _ _ fun 𝔞 => ?_
    obtain ⟨g, g', hI, hh⟩ := hIso 𝔞
    have := chainHomotopic_comm_of_conj hI (ht 𝔞 _) (ht 𝔞 _) (chain_map _ (hch _)) (chain_map _ (hch _)) (hh (gω x)) (hh (gω y))
      ((hL 𝔞).1 x y)
    simpa only [Matrix.map_mul] using this
  · intro w
    refine lift_htpc' hc hF hb d _ _ fun 𝔞 => ?_
    obtain ⟨g, g', hI, hh⟩ := hIso 𝔞
    have := chainHomotopic_mul_one_of_conj hI (ht 𝔞 _) (chain_map _ (hch _)) (hh _) (hh _) ((hL 𝔞).2.1 w)
    refine chainHomotopic_trans₅ (chainHomotopic_of_eq₂ fun i => ?_) (chainHomotopic_trans₅ this (chainHomotopic_of_eq₂ fun i => ?_))
    · simp only [Matrix.map_mul]
    · simp [Matrix.map_one]
  · intro h x
    refine lift_htpc' hc hF hb d _ _ fun 𝔞 => ?_
    obtain ⟨g, g', hI, hh⟩ := hIso 𝔞
    have := chainHomotopic_comm_of_conj hI (ht 𝔞 _) (ht 𝔞 _) (chain_map _ (hch _)) (chain_map _ (hch _)) (hh _) (hh (gω x))
      ((hL 𝔞).2.2 h x)
    simpa only [Matrix.map_mul] using this
  · obtain ⟨g, g', hI, hh⟩ := hIso 𝔞
    exact ⟨g, g', hI.1, hI.2.1, hI.2.2, hh⟩
end ArtinGaloisProofs.InverseLimitModelComplex

theorem ArtinGalois.Fam.limM_holds : ArtinGalois.Fam.LimitModelAtLevel := ArtinGaloisProofs.InverseLimitModelComplex.limM_main
