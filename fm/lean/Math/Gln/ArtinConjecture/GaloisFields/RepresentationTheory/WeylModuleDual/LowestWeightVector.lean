import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleDual.LowestWeightTransfer
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Matrix ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HighestWeightTensorLattice

variable {K : Type} [Field K] [CharZero K] {n : ℕ} {a : Fin n → ℤ}

instance tensorSpace_finiteDimensional (m : ℕ) : FiniteDimensional K (TensorPowerDetModel K n m) := Module.Finite.of_basis (TensorPowerBasis K n m)

def gT (h : GL (Fin n) K) : GL (Fin n) K :=
  ⟨h.valᵀ, (h⁻¹).valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩

variable (W : WeylData K n a)

abbrev dW : ℕ := Module.finrank K W.S
def βW : Module.Basis (Fin (dW W)) K W.S := Module.finBasis K W.S
def WeylModuleEmbeddingMatrix : Matrix (Idx n W.m) (Fin (dW W)) K := fun I j => (TensorPowerBasis K n W.m).repr (βW W j : TensorPowerDetModel K n W.m) I
def WeylModuleGramMatrix : Matrix (Fin (dW W)) (Fin (dW W)) K := (WeylModuleEmbeddingMatrix W)ᵀ * WeylModuleEmbeddingMatrix W
def WeylModuleLeftInverse : Matrix (Fin (dW W)) (Idx n W.m) K := (WeylModuleGramMatrix W)⁻¹ * (WeylModuleEmbeddingMatrix W)ᵀ

theorem repr_S (s : W.S) : ⇑((TensorPowerBasis K n W.m).repr (s : TensorPowerDetModel K n W.m)) = WeylModuleEmbeddingMatrix W *ᵥ ⇑((βW W).repr s) := by
  have e : (s : TensorPowerDetModel K n W.m) = ∑ j, (βW W).repr s j • (βW W j : TensorPowerDetModel K n W.m) := by
    conv_lhs => rw [← (βW W).sum_repr s]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  funext I
  rw [e, map_sum]
  simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, WeylModuleEmbeddingMatrix, Matrix.mulVec,
    dotProduct, mul_comm]

theorem nondeg (u : Fin (dW W) → K) (hu : WeylModuleGramMatrix W *ᵥ u = 0) : u = 0 := by
  let B := TensorPowerBasis K n W.m
  let Rad : Submodule K (TensorPowerDetModel K n W.m) :=
    { carrier := {x | x ∈ W.S ∧ ∀ s ∈ W.S, ⇑(B.repr s) ⬝ᵥ ⇑(B.repr x) = 0}
      add_mem' := fun {x y} hx hy => ⟨W.S.add_mem hx.1 hy.1, fun s hs => by
        rw [map_add, Finsupp.coe_add, dotProduct_add, hx.2 s hs, hy.2 s hs, add_zero]⟩
      zero_mem' := ⟨W.S.zero_mem, fun s _ => by simp⟩
      smul_mem' := fun t x hx => ⟨W.S.smul_mem t hx.1, fun s hs => by
        rw [map_smul, Finsupp.coe_smul, dotProduct_smul, hx.2 s hs, smul_zero]⟩ }
  have hle : Rad ≤ W.S := fun x hx => hx.1
  have hinv : ∀ g, ∀ x ∈ Rad, tensorPowerDetRep K n W.m W.k g x ∈ Rad := by
    intro g x hx
    refine ⟨W.stab g x hx.1, fun s hs => ?_⟩
    have hs' := W.stab (gT g) s hs
    have e1 := repr_tensorPowerDetRep_vec K n W.m W.k g x
    have e2 := repr_tensorPowerDetRep_vec K n W.m W.k (gT g) s
    have key := hx.2 _ hs'
    rw [e2] at key
    have e3 : Tm n W.m (gT g).val = (Tm n W.m g.val)ᵀ := Tm_transpose_eq_transpose n W.m g.val
    rw [e3, Matrix.mulVec_transpose, smul_dotProduct, smul_eq_mul] at key
    have hdk : dk W.k (gT g) ≠ 0 := Units.ne_zero _
    have h0 := (mul_eq_zero.1 key).resolve_left hdk
    rw [e1, dotProduct_smul, dotProduct_mulVec, h0, smul_zero]
  rcases W.irr Rad hle hinv with h | h
  · let x : W.S := (βW W).equivFun.symm u
    have hxu : ⇑((βW W).repr x) = u := by
      have := (βW W).equivFun.apply_symm_apply u
      rwa [Module.Basis.equivFun_apply] at this
    have hx : (x : TensorPowerDetModel K n W.m) ∈ Rad := by
      refine ⟨x.2, fun s hs => ?_⟩
      rw [repr_S W ⟨s, hs⟩, repr_S W x, hxu]
      calc (WeylModuleEmbeddingMatrix W *ᵥ ⇑((βW W).repr ⟨s, hs⟩)) ⬝ᵥ (WeylModuleEmbeddingMatrix W *ᵥ u)
          = ((WeylModuleEmbeddingMatrix W *ᵥ ⇑((βW W).repr ⟨s, hs⟩)) ᵥ* WeylModuleEmbeddingMatrix W) ⬝ᵥ u := dotProduct_mulVec _ _ _
        _ = ⇑((βW W).repr ⟨s, hs⟩) ⬝ᵥ (WeylModuleGramMatrix W *ᵥ u) := by
          rw [WeylModuleGramMatrix, dotProduct_mulVec, ← vecMul_vecMul, vecMul_transpose]
        _ = 0 := by rw [hu, dotProduct_zero]
    rw [h] at hx
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot K).1 hx)
    rw [← hxu, hx0, map_zero]
    rfl
  · exfalso
    have hex : ∃ r ∈ (W.S : Set (TensorPowerDetModel K n W.m)) ∩
        (Submodule.span ℚ (TensorPowerLattice K n W.m (algebraMap ℚ K).range : Set (TensorPowerDetModel K n W.m)) : Set (TensorPowerDetModel K n W.m)), r ≠ 0 := by
      by_contra hc
      push Not at hc
      have hb : W.S = ⊥ := W.rat.trans ((Submodule.span_eq_bot).2 hc)
      have hv := W.vS
      rw [hb, Submodule.mem_bot] at hv
      exact W.ne hv
    obtain ⟨r, ⟨hrS, hrQ⟩, hr0⟩ := hex
    have hrR : r ∈ Rad := by rw [h]; exact hrS
    have hz := hrR.2 r hrS
    have hq : ∀ I, ∃ q : ℚ, algebraMap ℚ K q = B.repr r I := fun I => repr_rat K n W.m r hrQ I
    choose q hq using hq
    have hsum : ⇑(B.repr r) ⬝ᵥ ⇑(B.repr r) = algebraMap ℚ K (∑ I, q I * q I) := by
      simp only [dotProduct, map_sum, map_mul, hq]
    have hne : ∃ I, B.repr r I ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hr0
      have : B.repr r = 0 := Finsupp.ext hc
      simpa using this
    obtain ⟨I, hI⟩ := hne
    have hqI : q I ≠ 0 := fun h0 => hI (by rw [← hq I, h0, map_zero])
    have hpos : 0 < ∑ I, q I * q I :=
      Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨I, Finset.mem_univ _, mul_self_pos.2 hqI⟩
    rw [hsum] at hz
    have : (∑ I, q I * q I) = 0 := (algebraMap ℚ K).injective (by rw [hz, map_zero])
    linarith

theorem det_GW_ne_zero : (WeylModuleGramMatrix W).det ≠ 0 := by
  intro h
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  exact hu0 (nondeg W u hu)

theorem weylModuleLeftInverse_mul_embedding : WeylModuleLeftInverse W * WeylModuleEmbeddingMatrix W = 1 := by
  rw [WeylModuleLeftInverse, Matrix.mul_assoc, ← WeylModuleGramMatrix]
  exact Matrix.nonsing_inv_mul _ (Ne.isUnit (det_GW_ne_zero W))

theorem weylEmbedding_mul_leftInverse_transpose : (WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W)ᵀ = WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W := by
  have hG : (WeylModuleGramMatrix W)ᵀ = WeylModuleGramMatrix W := by simp [WeylModuleGramMatrix, Matrix.transpose_mul]
  rw [WeylModuleLeftInverse, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hG,
    Matrix.mul_assoc]

def WeylModuleMatrix (h : GL (Fin n) K) : Matrix (Fin (dW W)) (Fin (dW W)) K := dk W.k h • (WeylModuleLeftInverse W * Tm n W.m h.val * WeylModuleEmbeddingMatrix W)

theorem link (h : GL (Fin n) K) (i j : Fin (dW W)) (hs : W.ξ h (βW W j) ∈ W.S) :
    (βW W).repr ⟨W.ξ h (βW W j), hs⟩ i = WeylModuleMatrix W h i j := by
  have h1 := repr_S W ⟨W.ξ h (βW W j), hs⟩
  have h2 : ⇑((TensorPowerBasis K n W.m).repr (W.ξ h (βW W j))) = dk W.k h • (Tm n W.m h.val *ᵥ fun I => WeylModuleEmbeddingMatrix W I j) :=
    repr_tensorPowerDetRep_vec K n W.m W.k h _
  have h3 : ⇑((βW W).repr ⟨W.ξ h (βW W j), hs⟩) = WeylModuleLeftInverse W *ᵥ (dk W.k h • (Tm n W.m h.val *ᵥ fun I => WeylModuleEmbeddingMatrix W I j)) := by
    rw [← h2]
    change _ = WeylModuleLeftInverse W *ᵥ ⇑((TensorPowerBasis K n W.m).repr ((⟨W.ξ h (βW W j), hs⟩ : W.S) : TensorPowerDetModel K n W.m))
    rw [h1, Matrix.mulVec_mulVec, weylModuleLeftInverse_mul_embedding, Matrix.one_mulVec]
  rw [h3, Matrix.mulVec_smul, WeylModuleMatrix, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mulVec_mulVec]
  rfl

theorem one_sub_weylProjection_mul_tensorPower_mul_embedding (h : GL (Fin n) K) : (1 - WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W) * Tm n W.m h.val * WeylModuleEmbeddingMatrix W = 0 := by
  ext I j
  have hs := W.stab h _ (βW W j).2
  have h1 := repr_S W ⟨_, hs⟩
  have h2 : ⇑((TensorPowerBasis K n W.m).repr (W.ξ h (βW W j))) = dk W.k h • (Tm n W.m h.val *ᵥ fun I => WeylModuleEmbeddingMatrix W I j) :=
    repr_tensorPowerDetRep_vec K n W.m W.k h _
  have hdk : dk W.k h ≠ 0 := Units.ne_zero _
  have h4 : (Tm n W.m h.val *ᵥ fun I => WeylModuleEmbeddingMatrix W I j) = (dk W.k h)⁻¹ • (WeylModuleEmbeddingMatrix W *ᵥ ⇑((βW W).repr ⟨_, hs⟩)) := by
    rw [← h1]
    change _ = _ • ⇑((TensorPowerBasis K n W.m).repr (W.ξ h (βW W j)))
    rw [h2, smul_smul, inv_mul_cancel₀ hdk, one_smul]
  have h5 : ((1 - WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W) * Tm n W.m h.val * WeylModuleEmbeddingMatrix W : Matrix (Idx n W.m) (Fin (dW W)) K) I j =
      ((1 - WeylModuleEmbeddingMatrix W * WeylModuleLeftInverse W) *ᵥ (Tm n W.m h.val *ᵥ fun I => WeylModuleEmbeddingMatrix W I j)) I := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [h5, h4, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, weylModuleLeftInverse_mul_embedding,
    Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  simp

def Msh (a : Fin n → ℤ) : ℕ := ∑ i, (a i).natAbs
def eW (i : Fin n) : ℕ := (a i + W.k + Msh a).toNat

theorem lwK (b : GL (Fin n) K) (hb : ∀ i j, i < j → b.val i j = 0) (J : Idx n W.m) :
    (Tm n W.m b.val *ᵥ ⇑((TensorPowerBasis K n W.m).repr W.v)) J * (∏ i, b.val i i) ^ Msh a =
      (∏ i, b.val i i ^ eW W i) * (TensorPowerBasis K n W.m).repr W.v J := by
  have hv := W.lw b hb
  have h2 : dk W.k b • (Tm n W.m b.val *ᵥ ⇑((TensorPowerBasis K n W.m).repr W.v)) =
      (∏ i, b.val i i ^ a i) • ⇑((TensorPowerBasis K n W.m).repr W.v) := by
    rw [← repr_tensorPowerDetRep_vec, hv, map_smul, Finsupp.coe_smul]
  have hdet : b.val.det = ∏ i, b.val i i := Matrix.det_of_isLowerTriangular _ (fun i j h => hb i j h)
  have hd0 : b.val.det ≠ 0 := (Matrix.isUnits_det_units b).ne_zero
  have hii : ∀ i, b.val i i ≠ 0 := fun i => by
    rw [hdet] at hd0; exact Finset.prod_ne_zero_iff.1 hd0 i (Finset.mem_univ _)
  have hJ := congrFun h2 J
  simp only [Pi.smul_apply, smul_eq_mul, invDetPow_eq] at hJ
  have he : ∀ i, b.val i i ^ eW W i = b.val i i ^ a i * b.val i i ^ (W.k + Msh a) := by
    intro i
    have hM : (a i).natAbs ≤ Msh a :=
      Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h4 := Int.le_natAbs (a := -a i)
    rw [Int.natAbs_neg] at h4
    have hnn : 0 ≤ a i + W.k + Msh a := by omega
    rw [← zpow_natCast, eW, Int.toNat_of_nonneg hnn,
      show a i + (W.k : ℤ) + (Msh a : ℤ) = a i + ((W.k + Msh a : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ (hii i), zpow_natCast]
  have hX : (Tm n W.m b.val *ᵥ ⇑((TensorPowerBasis K n W.m).repr W.v)) J =
      b.val.det ^ W.k * ((∏ i, b.val i i ^ a i) * (TensorPowerBasis K n W.m).repr W.v J) := by
    rw [← hJ, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd0), one_mul]
  rw [hX, Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib, Finset.prod_pow, hdet]
  ring

end ArtinGaloisProofs.HighestWeightTensorLattice
