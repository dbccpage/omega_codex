import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.WeilDeligneExistence
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part01
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.UnramifiedSlopeZero

def UnrZero : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n), IsCrystallineRep H W →
  (∀ g ∈ H, PadicHodge.Deg g 0 0 → W g = 1) → ∀ s, Slopes H W s → s = Multiset.replicate n 0

variable {p : ℕ} [Fact p.Prime]

open Classical in
def gu {m : ℕ} (A : Matrix (Fin m) (Fin m) (PadicAlgClosure p)) : GL (Fin m) (PadicAlgClosure p) :=
  if h : IsUnit A then h.unit else 1

theorem gu_val_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) (PadicAlgClosure p)} (h : IsUnit A) : (gu A).val = A := by
  simp [gu, h]

theorem key (h3 : UnrZero) (k e : ℕ) {n : ℕ} (hn : k + e = n) {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n}
    (hc : IsCrystallineRep H W) {s : Multiset ℝ} (hs : Slopes H W s) (V : Submodule (PadicAlgClosure p) (Fin n → PadicAlgClosure p))
    (hk : Module.finrank (PadicAlgClosure p) V = k) (hV1 : ∀ g ∈ H, ∀ v ∈ V, (W g).val *ᵥ v ∈ V)
    (hV2 : ∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (W g).val *ᵥ x - x ∈ V) : e ≤ s.count 0 := by
  subst hn
  obtain ⟨C, hC⟩ := V.exists_isCompl
  have hCe : Module.finrank (PadicAlgClosure p) C = e := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun, hk] at this
    omega
  let bV := Module.finBasisOfFinrankEq (PadicAlgClosure p) V hk
  let bC := Module.finBasisOfFinrankEq (PadicAlgClosure p) C hCe
  let b : Module.Basis (Fin k ⊕ Fin e) (PadicAlgClosure p) (Fin (k + e) → PadicAlgClosure p) :=
    (bV.prod bC).map (Submodule.prodEquivOfIsCompl V C hC)
  have b_inl : ∀ j, b (Sum.inl j) = (bV j : Fin (k + e) → PadicAlgClosure p) := fun j => by
    simp [b, Submodule.coe_prodEquivOfIsCompl']
  have repr_V : ∀ v ∈ V, ∀ i, b.repr v (Sum.inr i) = 0 := fun v hv i => by
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left V C hC ⟨v, hv⟩]
    simp

  classical
  let b' := b.reindex finSumFinEquiv
  let std := Pi.basisFun (PadicAlgClosure p) (Fin (k + e))
  let X : GL (Fin (k + e)) (PadicAlgClosure p) := ⟨b'.toMatrix std, std.toMatrix b',
    b'.toMatrix_mul_toMatrix_flip std, std.toMatrix_mul_toMatrix_flip b'⟩
  let Mg : Γ p → Matrix (Fin k ⊕ Fin e) (Fin k ⊕ Fin e) (PadicAlgClosure p) := fun g i j => b.repr ((W g).val *ᵥ b j) i
  have hX : ∀ g, (X * W g * X⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv (Mg g) := fun g => by
    have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' std b' std (Matrix.mulVecLin (W g).val)
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] at h
    rw [Units.val_mul, Units.val_mul]
    change b'.toMatrix std * (W g).val * std.toMatrix b' = _
    rw [h]
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp [b', Mg]
  have h21 : ∀ g ∈ H, Matrix.toBlocks₂₁ (Mg g) = 0 := fun g hg => by
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Mg, Matrix.zero_apply]
    exact repr_V _ (hV1 g hg _ (by rw [b_inl j]; exact (bV j).2)) i
  have hdet : ∀ g ∈ H, IsUnit (Matrix.toBlocks₁₁ (Mg g)).det ∧ IsUnit (Matrix.toBlocks₂₂ (Mg g)).det := fun g hg => by
    have u : IsUnit (Mg g).det := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 (X * W g * X⁻¹).isUnit
      rwa [hX, Matrix.det_reindex_self] at this
    rw [← Matrix.fromBlocks_toBlocks (Mg g), h21 g hg, Matrix.det_fromBlocks_zero₂₁] at u
    exact ⟨isUnit_of_mul_isUnit_left u, isUnit_of_mul_isUnit_right u⟩
  let U₁ : LocalGaloisMatrixFunction p k := fun g => gu (Matrix.toBlocks₁₁ (Mg g))
  let U₂ : LocalGaloisMatrixFunction p e := fun g => gu (Matrix.toBlocks₂₂ (Mg g))
  have v1 : ∀ g ∈ H, (U₁ g).val = Matrix.toBlocks₁₁ (Mg g) := fun g hg =>
    gu_val_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hdet g hg).1)
  have v2 : ∀ g ∈ H, (U₂ g).val = Matrix.toBlocks₂₂ (Mg g) := fun g hg =>
    gu_val_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hdet g hg).2)
  have hblk : ∀ g ∈ H, ∃ c, (X * W g * X⁻¹).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (U₁ g).val c 0 (U₂ g).val) := fun g hg =>
    ⟨Matrix.toBlocks₁₂ (Mg g), by rw [hX, v1 g hg, v2 g hg, ← h21 g hg, Matrix.fromBlocks_toBlocks]⟩
  have hunr : ∀ g ∈ H, PadicHodge.Deg g 0 0 → U₂ g = 1 := fun g hg hd => by
    apply Units.ext
    rw [v2 g hg, Units.val_one]
    ext i j
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Mg, Matrix.one_apply]
    have h := repr_V _ (hV2 g hg hd (b (Sum.inr j))) i
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at h
    rw [h, b.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  obtain ⟨hc1, hc2, hsl, -⟩ := ArtinGalois.AutomorphyLiftingGlobalData.slopesAdditiveOfSlopesUnique_holds ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p k e H W U₁ U₂ X hc hblk
  have SU := ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds
  obtain ⟨r₁, hr₁⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p k H H U₁ hc1.1 le_rfl hc1
  obtain ⟨s₁, hs₁⟩ := (SU p k H U₁).2.1 r₁ 0 hr₁
  obtain ⟨r₂, hr₂⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p e H H U₂ hc2.1 le_rfl hc2
  obtain ⟨s₂, hs₂⟩ := (SU p e H U₂).2.1 r₂ 0 hr₂
  have e2 := h3 p e H U₂ hc2 hunr s₂ hs₂
  have e3 := (SU p (k + e) H W).2.2.1 s (s₁ + s₂) hs (hsl s₁ s₂ hs₁ hs₂)
  rw [e3, Multiset.count_add, e2, Multiset.count_replicate_self]
  omega

theorem unr_le (h3 : UnrZero) {n : ℕ} {H : Subgroup (Γ p)} {W : LocalGaloisMatrixFunction p n}
    (hc : IsCrystallineRep H W) {s : Multiset ℝ} (hs : Slopes H W s) : UnrQuot H W ≤ s.count 0 := by
  let S : Set ℕ := {e | ∃ V : Submodule (PadicAlgClosure p) (Fin n → PadicAlgClosure p), (∀ g ∈ H, ∀ v ∈ V, (W g).val *ᵥ v ∈ V) ∧
    (∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (W g).val *ᵥ x - x ∈ V) ∧ Module.finrank (PadicAlgClosure p) ((Fin n → PadicAlgClosure p) ⧸ V) = e}
  have hne : S.Nonempty := ⟨0, ⊤, fun _ _ _ _ => Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top, by
    have := Submodule.finrank_quotient_add_finrank (⊤ : Submodule (PadicAlgClosure p) (Fin n → PadicAlgClosure p))
    rw [finrank_top] at this
    omega⟩
  have hbd : BddAbove S := ⟨n, fun e ⟨V, _, _, he⟩ => by
    rw [← he]
    exact (Submodule.finrank_quotient_le V).trans (by simp)⟩
  obtain ⟨V, hV1, hV2, hV3⟩ := Nat.sSup_mem hne hbd
  change sSup S ≤ _
  rw [← hV3]
  have := Submodule.finrank_quotient_add_finrank V
  rw [Module.finrank_fin_fun] at this
  exact key h3 _ _ (by omega) hc hs V rfl hV1 hV2

theorem crystallineSlopeLemmaOfCount_of_unrZero (h3 : UnrZero) : ArtinGalois.AutomorphyLiftingGlobalData.CrystallineSlopeLemmaOfCount := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.CrystallineSlopeLemmaOfCount LemmaB1_4
  intro h1 h2 p _ n H W hc hw _ s hs
  exact ⟨h1 p n H W hc hw s hs, le_antisymm (h2 p n H W hc hw s hs) (unr_le h3 hc hs)⟩

end ArtinGaloisProofs.UnramifiedSlopeZero
