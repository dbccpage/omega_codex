import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetModules.CommutingOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues

theorem exists_reps_doubleCoset_sum_prod {G H H' : Type} [Group G] [Group H] [Group H'] (P : H × H' ≃* G) (K : Subgroup G)
    (A : Subgroup H) (B : Subgroup H') (hK : ∀ g, g ∈ K ↔ (P.symm g).1 ∈ A ∧ (P.symm g).2 ∈ B) (t : H)
    {D : Set G} (hD : ∀ g, g ∈ D ↔ ∃ a ∈ K, ∃ b ∈ K, g = a * P (t, 1) * b)
    (hf : UnitarySimilitudeShimura.HFn K fun g => if g ∈ D then 1 else 0) (Φ : G → ℂ) (hΦ : ∀ g, ∀ k ∈ K, Φ (g * k) = Φ g) :
    ∃ J : Finset H, DefiniteUnitaryGroup.IsReps A t J ∧
      (∑ᶠ δ : G ⧸ K, (if δ.out ∈ D then 1 else 0 : ℤ) • Φ δ.out) = ∑ j ∈ J, Φ (P (j, 1)) := by
  let p : G ⧸ K → H := fun δ => (P.symm δ.out).1
  let F : Finset (G ⧸ K) := hf.2.toFinset
  have mF : ∀ δ, δ ∈ F ↔ δ.out ∈ D := fun δ => by simp [F]
  have dec : ∀ δ ∈ F, ∃ u ∈ A, ∃ w ∈ A, p δ = u * t * w ∧ (P.symm δ.out).2 ∈ B := fun δ hδ => by
    obtain ⟨a, ha, b, hb, e⟩ := (hD _).1 ((mF δ).1 hδ)
    refine ⟨_, ((hK a).1 ha).1, _, ((hK b).1 hb).1, by simp [p, e], ?_⟩
    simpa [e] using mul_mem ((hK a).1 ha).2 ((hK b).1 hb).2
  have same : ∀ δ ∈ F, ∀ ε ∈ F, (p δ)⁻¹ * p ε ∈ A → δ = ε := fun δ hδ ε hε h => by
    rw [← QuotientGroup.out_eq' δ, ← QuotientGroup.out_eq' ε, QuotientGroup.eq, hK]
    obtain ⟨-, -, -, -, -, h1⟩ := dec δ hδ
    obtain ⟨-, -, -, -, -, h2⟩ := dec ε hε
    exact ⟨by simpa [p] using h, by simpa using mul_mem (inv_mem h1) h2⟩
  have inj : Set.InjOn p F := fun δ hδ ε hε e => same δ hδ ε hε (by simp [e])
  refine ⟨F.image p, ⟨fun j hj => ?_, fun u hu w hw => ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨a, ha, b, hb, e, -⟩ := dec δ hδ
    exact ⟨a, ha, b, hb, e⟩
  · have hu' : P (u, 1) ∈ K := (hK _).2 (by simp [hu])
    have hw' : P (w, 1) ∈ K := (hK _).2 (by simp [hw])
    obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K) (P (u, 1) * P (t, 1) * P (w, 1))
    have hδ : ((P (u, 1) * P (t, 1) * P (w, 1) : G) : G ⧸ K) ∈ F :=
      (mF _).2 ((hD _).2 ⟨_, hu', _, mul_mem hw' hk, by rw [e]; group⟩)
    have key : (p ((P (u, 1) * P (t, 1) * P (w, 1) : G) : G ⧸ K))⁻¹ * (u * t * w) ∈ A := by
      have h := inv_mem ((hK k).1 hk).1
      simp only [p, e]
      simpa [mul_assoc] using h
    refine ⟨_, ⟨Finset.mem_image_of_mem _ hδ, key⟩, ?_⟩
    rintro _ ⟨hj, hj2⟩
    obtain ⟨ε, hε, rfl⟩ := Finset.mem_image.1 hj
    refine congrArg p (same ε hε _ hδ ?_)
    simpa [mul_assoc] using mul_mem hj2 (inv_mem key)
  · rw [Finset.sum_image inj, finsum_eq_sum_of_support_subset (s := F)]
    · refine Finset.sum_congr rfl fun δ hδ => ?_
      obtain ⟨-, -, -, -, -, h2⟩ := dec δ hδ
      have hk : P (1, (P.symm δ.out).2) ∈ K := (hK _).2 (by simp [h2])
      have e : P (p δ, 1) * P (1, (P.symm δ.out).2) = δ.out := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; exact P.apply_symm_apply _
      rw [if_pos ((mF δ).1 hδ), one_smul]
      exact (congrArg Φ e).symm.trans (hΦ _ _ hk)
    · intro δ h
      simp only [Function.mem_support] at h
      exact (mF δ).2 (by_contra fun h' => h (by rw [if_neg h', zero_smul]))

variable {K : Type} [CommRing K] {m m' n : ℕ}

def blockDiagonalHom (E : Fin m ⊕ Fin m' ≃ Fin n) : Matrix (Fin m) (Fin m) K × Matrix (Fin m') (Fin m') K →* Matrix (Fin n) (Fin n) K where
  toFun p := (fromBlocks p.1 0 0 p.2).reindex E E
  map_one' := by simp [fromBlocks_one]
  map_mul' p q := by simp [fromBlocks_multiply]

def blk (E : Fin m ⊕ Fin m' ≃ Fin n) : GL (Fin m) K × GL (Fin m') K →* GL (Fin n) K :=
  (Units.map (blockDiagonalHom E)).comp MulEquiv.prodUnits.symm.toMonoidHom

theorem blk_val (E : Fin m ⊕ Fin m' ≃ Fin n) (g : GL (Fin m) K) (h : GL (Fin m') K) :
    (blk E (g, h)).val = (fromBlocks g.val 0 0 h.val).reindex E E := rfl

theorem blk_inj (E : Fin m ⊕ Fin m' ≃ Fin n) : Function.Injective (blk (K := K) E) := fun a b e => by
  obtain ⟨h1, -, -, h2⟩ := fromBlocks_inj.1 ((reindex E E).injective (congrArg Units.val e))
  exact Prod.ext (Units.ext h1) (Units.ext h2)

theorem blk_surj (E : Fin m ⊕ Fin m' ≃ Fin n) {g : GL (Fin n) K}
    (h : ∀ a b, g.val (E (.inl a)) (E (.inr b)) = 0 ∧ g.val (E (.inr b)) (E (.inl a)) = 0)
    (h' : ∀ a b, (g⁻¹).val (E (.inl a)) (E (.inr b)) = 0 ∧ (g⁻¹).val (E (.inr b)) (E (.inl a)) = 0) :
    ∃ p, blk E p = g := by
  let M := g.val.submatrix E E
  let M' := (g⁻¹).val.submatrix E E
  have eM : M = fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ := by
    ext (a | a) (b | b) <;> simp [M, toBlocks₁₁, toBlocks₂₂, (h _ _).1, (h _ _).2]
  have eM' : M' = fromBlocks M'.toBlocks₁₁ 0 0 M'.toBlocks₂₂ := by
    ext (a | a) (b | b) <;> simp [-Matrix.coe_units_inv, M', toBlocks₁₁, toBlocks₂₂, (h' _ _).1, (h' _ _).2]
  have e1 : M * M' = 1 := by simp [M, M', submatrix_mul_equiv]
  have e2 : M' * M = 1 := by simp [M, M', submatrix_mul_equiv]
  rw [eM, eM', fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at e1 e2
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, true_and] at e1 e2
  refine ⟨(⟨M.toBlocks₁₁, M'.toBlocks₁₁, e1.1, e2.1⟩, ⟨M.toBlocks₂₂, M'.toBlocks₂₂, e1.2, e2.2⟩), Units.ext ?_⟩
  rw [blk_val]
  exact (congrArg (reindex E E) eM.symm).trans (by ext a b; simp [M])

end ArtinGaloisProofs.BlockSatakeValues
