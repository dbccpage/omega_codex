import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.AverageAdjoint
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup ArtinGaloisProofs.SplitLocalGlobalComparison

section tr
variable {x y : LocalCorrespondence.LF} (φ : x.K ≃+* y.K) (hφ : Continuous φ) (hφs : Continuous φ.symm) {n : ℕ}

def Φe : x.G n ≃* y.G n where
  toFun := Matrix.GeneralLinearGroup.map φ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map φ.symm.toRingHom
  left_inv g := by ext i j; simp
  right_inv g := by ext i j; simp
  map_mul' a b := map_mul _ a b

theorem Φe_val (g : x.G n) (i j : Fin n) : ((Φe φ g : y.G n) : Matrix (Fin n) (Fin n) y.K) i j = φ (g.val i j) := rfl
theorem Φe_symm_val (g : y.G n) (i j : Fin n) :
    (((Φe φ).symm g : x.G n) : Matrix (Fin n) (Fin n) x.K) i j = φ.symm (g.val i j) := rfl

theorem mem_Pr_iff (g : x.G n) : Φe φ g ∈ MirabolicSet (x := y) n ↔ g ∈ MirabolicSet (x := x) n := by
  unfold MirabolicSet; simp only [Set.mem_ofPred_eq, Φe_val]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  split_ifs <;> simp [map_eq_one_iff, map_eq_zero_iff _ φ.injective]

theorem map_mem_unitriangular_iff (g : x.G n) : Φe φ g ∈ UTs (x := y) n ↔ g ∈ UTs (x := x) n := by
  unfold UTs; simp only [Set.mem_ofPred_eq, Matrix.BlockTriangular, Φe_val]
  simp [map_eq_zero_iff _ φ.injective]

theorem unipotentCharacter_transport (ψ : AddChar x.K Circle) (g : y.G n) :
    superdiagonalCharacterValue (ψ.compAddMonoidHom φ.symm.toAddMonoidHom) g = superdiagonalCharacterValue ψ ((Φe φ).symm g) := by
  have key : φ.symm (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then g.val i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then φ.symm (g.val i j) else 0 := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  unfold superdiagonalCharacterValue; simp only [Φe_symm_val, AddChar.compAddMonoidHom_apply]
  rw [← key]; rfl

include hφ hφs in
theorem Φe_cont : Continuous (Φe (n := n) φ) := cont_map (r := n) φ.toRingHom hφ
include hφ hφs in
theorem Φe_symm_cont : Continuous ((Φe (n := n) φ).symm) := cont_map (r := n) φ.symm.toRingHom hφs

include hφ hφs in
theorem isCompactMirabolicDatum_tr (ψ : AddChar x.K Circle) (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (P0 : Subgroup (x.G n))
    (ψ0 : x.G n → ℂ) (hP : IsCompactMirabolicDatum ψ V₀ P0 ψ0) :
    IsCompactMirabolicDatum (ψ.compAddMonoidHom φ.symm.toAddMonoidHom) {M | M.map φ.symm ∈ V₀} (P0.map (Φe φ).toMonoidHom)
      (fun g => ψ0 ((Φe φ).symm g)) := by
  obtain ⟨hc, ⟨O, hO, hPO⟩, hV, hdec, hψc, hmul, hn, hU, hVψ, hsupp⟩ := hP
  have memP : ∀ g : y.G n, g ∈ P0.map (Φe φ).toMonoidHom ↔ (Φe φ).symm g ∈ P0 := by
    intro g; rw [Subgroup.mem_map_equiv]
  have valS : ∀ g : y.G n, ((Φe φ).symm g).val = g.val.map φ.symm := fun g => rfl
  refine ⟨?_, ⟨(Φe φ).symm ⁻¹' O, hO.preimage (Φe_symm_cont φ hφ hφs), ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((P0.map (Φe φ).toMonoidHom : Subgroup (y.G n)) : Set (y.G n)) = Φe φ '' (P0 : Set (x.G n)) := by
      ext g; simp [Subgroup.coe_map]
    rw [this]; exact hc.image (Φe_cont φ hφ hφs)
  · ext g
    simp only [SetLike.mem_coe, memP, Set.mem_inter_iff, Set.mem_preimage]
    have := congrArg (fun s : Set (x.G n) => (Φe φ).symm g ∈ s) hPO
    simp only [SetLike.mem_coe, Set.mem_inter_iff] at this
    rw [this, ← mem_Pr_iff φ ((Φe φ).symm g), MulEquiv.apply_symm_apply]
  · intro κ hκ hPr
    rw [memP]; refine hV _ ?_ ?_
    · rw [valS]; exact hκ
    · rw [← mem_Pr_iff φ, MulEquiv.apply_symm_apply]; exact hPr
  · intro p hp
    rw [memP] at hp
    obtain ⟨u, κ, hu, huP, hκV, hκP, he⟩ := hdec _ hp
    refine ⟨Φe φ u, Φe φ κ, (map_mem_unitriangular_iff φ u).2 hu, ?_, ?_, ?_, ?_⟩
    · rw [memP, MulEquiv.symm_apply_apply]; exact huP
    · show (Φe φ κ).val.map φ.symm ∈ V₀
      have : (Φe φ κ).val.map φ.symm = κ.val := by ext i j; simp [Φe_val]
      rw [this]; exact hκV
    · rw [memP, MulEquiv.symm_apply_apply]; exact hκP
    · rw [← map_mul, ← he, MulEquiv.apply_symm_apply]
  · exact hψc.comp (Φe_symm_cont φ hφ hφs)
  · intro p hp q hq
    rw [memP] at hp hq
    simp only [map_mul]; exact hmul _ hp _ hq
  · intro p hp; rw [memP] at hp; exact hn _ hp
  · intro u hu hUu
    rw [memP] at hu
    rw [unipotentCharacter_transport]; refine hU _ hu ?_
    rw [← map_mem_unitriangular_iff φ, MulEquiv.apply_symm_apply]; exact hUu
  · intro κ hκ hκV; rw [memP] at hκ; exact hVψ _ hκ hκV
  · intro f hf1 hf2 m hm hfm
    have key := hsupp (fun g => f (Φe φ g)) (fun u hu g => by
        simp only [map_mul]
        rw [hf1 _ ((map_mem_unitriangular_iff φ u).2 hu), unipotentCharacter_transport, MulEquiv.symm_apply_apply])
      (fun g p hp => by
        simp only [map_mul]
        rw [hf2 _ _ (by rw [memP, MulEquiv.symm_apply_apply]; exact hp)]
        show (ψ0 ((Φe φ).symm (Φe φ p)))⁻¹ * _ = _
        rw [MulEquiv.symm_apply_apply])
      ((Φe φ).symm m) (by rw [← mem_Pr_iff φ, MulEquiv.apply_symm_apply]; exact hm)
      (by simp only [MulEquiv.apply_symm_apply]; exact hfm)
    obtain ⟨u, hu, p, hp, he⟩ := key
    refine ⟨Φe φ u, (map_mem_unitriangular_iff φ u).2 hu, Φe φ p, by rw [memP, MulEquiv.symm_apply_apply]; exact hp, ?_⟩
    rw [← map_mul, ← he, MulEquiv.apply_symm_apply]

include hφ hφs in
def Φm : x.G n ≃ᵐ y.G n :=
  ({ (Φe (n := n) φ).toEquiv with
    continuous_toFun := Φe_cont φ hφ hφs
    continuous_invFun := Φe_symm_cont φ hφ hφs } : x.G n ≃ₜ y.G n).toMeasurableEquiv

theorem Φm_apply (g : x.G n) : Φm φ hφ hφs g = Φe φ g := rfl

theorem haarOnSubgroup_map (P0 : Subgroup (x.G n)) (μ0 : Measure (x.G n)) (hH : IsHaarProbabilityOnSubgroup P0 μ0) :
    IsHaarProbabilityOnSubgroup (P0.map (Φe φ).toMonoidHom) (μ0.map (Φm φ hφ hφs)) := by
  obtain ⟨hprob, hnull, hleft, hinv⟩ := hH
  have hm : Measurable (Φm (n := n) φ hφ hφs) := (Φm (n := n) φ hφ hφs).measurable
  have memP : ∀ g : y.G n, g ∈ P0.map (Φe φ).toMonoidHom ↔ (Φe φ).symm g ∈ P0 := by
    intro g; rw [Subgroup.mem_map_equiv]
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_, ?_⟩
  · rw [MeasurableEquiv.map_apply]
    have : (Φm φ hφ hφs) ⁻¹' ((P0.map (Φe φ).toMonoidHom : Subgroup (y.G n)) : Set (y.G n))ᶜ = (P0 : Set (x.G n))ᶜ := by
      ext g; simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe, memP, Φm_apply,
        MulEquiv.symm_apply_apply]
    rw [this]; exact hnull
  · intro p hp
    rw [memP] at hp
    have hmul : Measurable (fun g : y.G n => p * g) := measurable_const_mul p
    rw [Measure.map_map hmul hm]
    have : (fun g : y.G n => p * g) ∘ (Φm φ hφ hφs) = (Φm φ hφ hφs) ∘ (fun g => (Φe φ).symm p * g) := by
      funext g; simp [Φm_apply, map_mul]
    rw [this, ← Measure.map_map hm (measurable_const_mul _), hleft _ hp]
  · rw [Measure.map_map measurable_inv hm]
    have : (fun g : y.G n => g⁻¹) ∘ (Φm φ hφ hφs) = (Φm φ hφ hφs) ∘ (fun g => g⁻¹) := by
      funext g; simp [Φm_apply, map_inv]
    rw [this, ← Measure.map_map hm measurable_inv, hinv]

theorem int_tr (μ0 : Measure (x.G n)) (F : y.G n → ℂ) :
    ∫ p, F p ∂(μ0.map (Φm φ hφ hφs)) = ∫ q, F (Φe φ q) ∂μ0 :=
  (Φm φ hφ hφs).measurableEmbedding.integral_map F
end tr

section vq
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mul_mem_unitriangular (u w : x.G n) (hu : u ∈ UTs (x := x) n) (hw : w ∈ UTs (x := x) n) : u * w ∈ UTs (x := x) n := by
  obtain ⟨hu1, hu2⟩ := hu; obtain ⟨hw1, hw2⟩ := hw
  refine ⟨?_, fun i => ?_⟩
  · show (u.val * w.val).BlockTriangular id; exact hu1.mul hw1
  · show (u.val * w.val) i i = 1
    rw [Matrix.mul_apply, Finset.sum_eq_single i, hu2, hw2, mul_one]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hlt | hlt
      · rw [hu1 hlt, zero_mul]
      · rw [hw1 hlt, mul_zero]
    · simp

theorem inv_mem_unitriangular (u : x.G n) (hu : u ∈ UTs (x := x) n) : u⁻¹ ∈ UTs (x := x) n := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB : (u⁻¹ : x.G n).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]
    have : Invertible u.val := u.invertible
    exact Matrix.blockTriangular_inv_of_blockTriangular hu1
  refine ⟨hB, fun i => ?_⟩
  have h1 : (u.val * (u⁻¹ : x.G n).val) i i = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i, hu2, one_mul] at h1
  · exact h1
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · rw [hu1 hlt, zero_mul]
    · rw [hB hlt, mul_zero]
  · simp

def QuotientNeighbourhood (P0 : Subgroup (x.G n)) (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) : Set (Matrix (Fin n) (Fin n) x.K) :=
  {M | ∃ a b : x.G n, a ∈ P0 ∧ b ∈ P0 ∧ a.val ∈ V₀ ∧ b.val ∈ V₀ ∧ M = (a⁻¹ * b).val}

theorem isCompactMirabolicDatum_Vq (ψ : AddChar x.K Circle) (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (P0 : Subgroup (x.G n))
    (ψ0 : x.G n → ℂ) (hP : IsCompactMirabolicDatum ψ V₀ P0 ψ0) : IsCompactMirabolicDatum ψ (QuotientNeighbourhood P0 V₀) P0 ψ0 := by
  obtain ⟨hc, hO, hV, hdec, hψc, hmul, hn, hU, hVψ, hsupp⟩ := hP
  obtain ⟨u₁, κ₁, hu₁, hu₁P, hκ₁V, hκ₁P, he₁⟩ := hdec 1 P0.one_mem
  have hκ₁ : κ₁ = u₁⁻¹ := eq_inv_of_mul_eq_one_right he₁.symm
  refine ⟨hc, hO, ?_, ?_, hψc, hmul, hn, hU, ?_, hsupp⟩
  · rintro κ ⟨a, b, haP, hbP, -, -, he⟩ -
    have : κ = a⁻¹ * b := Units.ext he
    rw [this]; exact P0.mul_mem (P0.inv_mem haP) hbP
  · intro p hp
    obtain ⟨u, κ, hu, huP, hκV, hκP, he⟩ := hdec p hp
    refine ⟨u * κ₁, κ₁⁻¹ * κ, mul_mem_unitriangular u κ₁ hu (by rw [hκ₁]; exact inv_mem_unitriangular u₁ hu₁), P0.mul_mem huP hκ₁P,
      ⟨κ₁, κ, hκ₁P, hκP, hκ₁V, hκV, rfl⟩, P0.mul_mem (P0.inv_mem hκ₁P) hκP, ?_⟩
    rw [he]; group
  · rintro κ - ⟨a, b, haP, hbP, haV, hbV, he⟩
    have : κ = a⁻¹ * b := Units.ext he
    rw [this, hmul _ (P0.inv_mem haP) _ hbP, ArtinGaloisProofs.SplitPairEmbedding.psi_inv P0 ψ0 hmul hn a haP, hVψ a haP haV,
      hVψ b hbP hbV]; simp
end vq
end ArtinGaloisProofs.SplitPairEmbedding
