import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.NormUpToConstant
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open FunctionFieldLFunctionRoots

theorem range_eq_ker_of_finite_of_ker_le_range {M : Type} [AddCommGroup M] [Finite M] (b v : M →+ M) (h : b.range ≤ v.ker) (h' : b.ker ≤ v.range) : b.range = v.ker := by
  refine AddSubgroup.eq_of_le_of_card_ge h ?_
  have h1 := b.ker.card_mul_index.trans v.ker.card_mul_index.symm
  rw [AddSubgroup.index_ker, AddSubgroup.index_ker] at h1
  have h2 := AddSubgroup.card_le_of_le h'
  exact Nat.le_of_mul_le_mul_right (h1.symm.le.trans ((Nat.mul_le_mul_right _ h2).trans_eq (mul_comm _ _))) Nat.card_pos

theorem exists_apply_sub_mem_of_exact_mod {M : Type} [AddCommGroup M] (Z Q : Submodule ℤ M) (b v : Module.End ℤ M) (S : Finset M) (hS : ∀ z ∈ Z, ∃ s ∈ S, z - s ∈ Q)
    (bZ : ∀ z ∈ Z, b z ∈ Z) (vZ : ∀ z ∈ Z, v z ∈ Z) (bQ : ∀ z ∈ Q, b z ∈ Q) (vQ : ∀ z ∈ Q, v z ∈ Q) (h : ∀ z, v (b z) = 0)
    (h' : ∀ z ∈ Z, b z ∈ Q → ∃ y ∈ Z, v y - z ∈ Q) {z} (hz : z ∈ Z) (hv : v z ∈ Q) : ∃ y, b y - z ∈ Q := by
  have : Finite (Z.map Q.mkQ) := (S.finite_toSet.image Q.mkQ).subset (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, e⟩ := hS z hz
    exact ⟨s, hs, ((Submodule.Quotient.eq Q).2 e).symm⟩)
  let r := fun (f : Module.End ℤ M) (fZ : ∀ z ∈ Z, f z ∈ Z) (fQ : ∀ z ∈ Q, f z ∈ Q) =>
    ((Q.mapQ Q f fQ).restrict (p := Z.map Q.mkQ) (q := Z.map Q.mkQ) (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, fZ z hz, rfl⟩)).toAddMonoidHom
  have := range_eq_ker_of_finite_of_ker_le_range (r b bZ bQ) (r v vZ vQ) (by
    rintro _ ⟨⟨_, z, hz, rfl⟩, rfl⟩
    exact Subtype.ext (show Q.mkQ (v (b z)) = 0 by rw [h, map_zero])) (by
    rintro ⟨_, z, hz, rfl⟩ e
    obtain ⟨y, hy, e'⟩ := h' z hz ((Submodule.Quotient.mk_eq_zero Q).1 (congrArg Subtype.val e))
    exact ⟨⟨_, y, hy, rfl⟩, Subtype.ext ((Submodule.Quotient.eq Q).2 e')⟩)
  obtain ⟨⟨_, y, hy, rfl⟩, e⟩ := (SetLike.ext_iff.1 this (⟨Q.mkQ z, z, hz, rfl⟩ : Z.map Q.mkQ)).2 (Subtype.ext ((Submodule.Quotient.mk_eq_zero Q).2 hv))
  exact ⟨y, (Submodule.Quotient.eq Q).1 (congrArg Subtype.val e)⟩

theorem hasseNormPrinciple_of_premises : E0 → E1 → NP → BaseChangeNormSecondClaim → N1 := by
  intro _ _ hP hF ka K _ _ _ X Om _ _ k hX hk γ D h0 hD hn
  have := hX.1
  have hb := base_holds _ _ hX.2.2.1
  obtain ⟨_, -⟩ := isGalois_and_zpowers_eq_top hX
  obtain ⟨S, hS⟩ := (functionFieldDivisorFiniteness_holds _ _ hX.2.2.1).2.1 0
  have n0 : (X.n : ℤ) ≠ 0 := by have := one_le_extensionDegree hX; omega
  have d0 : ∀ E ∈ B.Prin X.kb X.L, B.degHom _ _ E = 0 := fun E ⟨f, h, i⟩ => hb.2.2.2.2.2.1 f E h i
  have pp : ∀ E ∈ B.Prin ka K, DivisorPullback hX E ∈ B.Prin X.kb X.L := fun E ⟨y, h0, hy⟩ => ⟨_, by simpa using h0, isDivOf_divisorPullback hX hy⟩
  have sp : ∀ i, ∀ E ∈ B.Prin X.kb X.L, (DivisorGaloisAction hX ^ i) E ∈ B.Prin X.kb X.L := fun i E ⟨y, h0, hy⟩ => ⟨_, (map_ne_zero _).2 h0, isDivOf_pow_divisorGaloisAction hX i hy⟩
  obtain ⟨D', hD'⟩ := divisorPullback_mem_range_norm hX D hn
  have h1 := pp D ⟨γ, h0, hD⟩
  obtain ⟨E, f, f0, hf⟩ := exists_apply_sub_mem_of_exact_mod (B.degHom X.kb X.L).ker.toIntSubmodule (B.Prin X.kb X.L).toIntSubmodule (DivisorGaloisAction hX - 1) (DivisorNormEnd hX) S hS
    (fun z _ => show B.degHom _ _ _ = 0 by simp [degHom_divisorGaloisAction]) (fun z hz => (degHom_divisorNormEnd hX z).trans (mul_eq_zero_of_right _ hz))
    (fun z hz => sub_mem (sp 1 z hz) hz) (fun z ⟨y, h0, hy⟩ => ⟨_, by simpa using h0, isDivOf_norm_divisorNormEnd hX hy⟩)
    (fun z => by simp [divisorNormEnd_divisorGaloisAction]) (fun z hz h => by
      have h : DivisorGaloisAction hX z - z ∈ B.Prin X.kb X.L := h
      obtain ⟨A, _, h2, h3⟩ := (hF ka K X ℚ 1 hX le_rfl).1 (DivisorGaloisAction hX z) (by rw [mapDomain_pl_divisorGaloisAction, ← neg_sub]; exact neg_mem h)
      obtain rfl := (pb_iff_divisorPullback_eq hX).1 h2
      have h4 := add_mem h3 h
      rw [sub_add_sub_cancel] at h4
      have h5 := d0 _ h4
      rw [map_sub, degHom_divisorPullback, show B.degHom _ _ z = 0 from hz, sub_zero] at h5
      obtain ⟨A', h6, h7⟩ := hP ka K X ℚ 1 hX le_rfl A (by rw [show A.deg = 0 from h5]; simp)
      obtain ⟨y, hy⟩ := divisorPullback_mem_range_norm hX A' h7
      have h8 := sub_mem h4 (pp _ h6)
      rw [map_sub, sub_sub_sub_cancel_left, ← hy] at h8
      have h9 := d0 _ h8
      rw [map_sub, degHom_divisorNormEnd, show B.degHom _ _ z = 0 from hz, sub_zero] at h9
      exact ⟨y, (mul_eq_zero.1 h9).resolve_left n0, h8⟩)
    (z := D') ((mul_eq_zero.1 ((degHom_divisorNormEnd hX D').symm.trans (d0 _ (hD' ▸ h1)))).resolve_left n0) (hD' ▸ h1)
  obtain ⟨d, hd⟩ := exists_norm_mul_const_eq hX (inv_ne_zero f0) hD (isDivOf_inv₁₁ hf) (by simp [divisorNormEnd_divisorGaloisAction, hD'])
  exact ⟨_, by rw [twistedNorm_eq_algebraMap_norm hX, hd]⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
