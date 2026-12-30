import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.Steps

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
attribute [local instance 100] LieRing.ofAssociativeRing

instance sc_sub {G : Type} [Group G] [TopologicalSpace G] [SecondCountableTopology G] (H : Subgroup G) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
abbrev Cpt.sub (G : Cpt) (H : Subgroup G) (k : IsClosed (H : Set G)) : Cpt :=
  @Cpt.mk H _ _ _ (isCompact_iff_compactSpace.1 k.isCompact) _ _
abbrev Cpt.quot (G : Cpt) (N : Subgroup G) [N.Normal] (k : IsClosed (N : Set G)) : Cpt := @Cpt.mk (G ⧸ N) _ _ _ _ (by have := k; infer_instance) _
abbrev Cpt.prod (G H : Cpt) : Cpt := ⟨G × H⟩

section
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {d : ℕ} {f f' : G → ℂ}

theorem isClosed_continuousHomKer [T1Space H] (γ : G →ₜ* H) : IsClosed (componentMapKernel γ : Set G) := isClosed_singleton.preimage γ.continuous
theorem mem_continuousHomKer_iff {γ : G →ₜ* H} {g : G} : g ∈ componentMapKernel γ ↔ γ g = 1 := Iff.rfl
theorem mem_pre {γ : G →ₜ* H} {U : Subgroup H} {g : G} : g ∈ pre γ U ↔ γ g ∈ U := Iff.rfl
def incl (S : Subgroup G) : S →ₜ* G := ⟨S.subtype, continuous_subtype_val⟩
@[simp] theorem incl_apply (S : Subgroup G) (x : S) : incl S x = x := rfl
def proj (N : Subgroup G) [N.Normal] : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
@[simp] theorem proj_apply (N : Subgroup G) [N.Normal] (x : G) : proj N x = QuotientGroup.mk x := rfl
def desc (N : Subgroup G) [N.Normal] (γ : G →ₜ* H) (h : N ≤ componentMapKernel γ) : G ⧸ N →ₜ* H :=
  ⟨QuotientGroup.lift N γ.toMonoidHom h, (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 γ.continuous⟩
@[simp] theorem desc_mk (N : Subgroup G) [N.Normal] (γ : G →ₜ* H) (h : N ≤ componentMapKernel γ) (x : G) : desc N γ h (QuotientGroup.mk x) = γ x := rfl

def mkRep {n : Type} [Fintype n] [DecidableEq n] (e : n ≃ Fin d) (ρ : G →* Matrix n n ℂ) (c : Continuous ρ) (u : ∀ g, star (ρ g) = ρ g⁻¹) : Rep G d where
  toFun g := ⟨reindexAlgEquiv ℂ ℂ e (ρ g), mem_unitaryGroup_iff.2 (by
    rw [show star (reindexAlgEquiv ℂ ℂ e (ρ g)) = reindexAlgEquiv ℂ ℂ e (star (ρ g)) from rfl, u, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])⟩
  map_one' := Subtype.ext (by simp only [map_one]; rfl)
  map_mul' a b := Subtype.ext (by simp only [map_mul]; rfl)
  continuous_toFun := (c.matrix_reindex e e).subtype_mk _
theorem mkRep_apply {n : Type} [Fintype n] [DecidableEq n] (e : n ≃ Fin d) (ρ : G →* Matrix n n ℂ) (c u g) : (mkRep e ρ c u g).1 = reindex e e (ρ g) := rfl
theorem tr_mkRep {n : Type} [Fintype n] [DecidableEq n] (e : n ≃ Fin d) (ρ : G →* Matrix n n ℂ) (c u g) : tr (mkRep e ρ c u) g = (ρ g).trace := by
  simp only [tr, mkRep_apply, trace, diag, reindex_apply, submatrix_apply]
  exact e.symm.sum_comp fun i => ρ g i i
theorem isUnitaryCharacter_trace {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) (c : Continuous ρ) (u : ∀ g, star (ρ g) = ρ g⁻¹) : IsUnitaryRepCharacter fun g => (ρ g).trace :=
  ⟨_, mkRep (Fintype.equivFin n) ρ c u, funext (tr_mkRep _ _ _ _)⟩

abbrev mats (ρ : Rep G d) : G →* Mat d := (unitaryGroup (Fin d) ℂ).subtype.comp ρ.toMonoidHom
theorem mats_apply (ρ : Rep G d) (g : G) : mats ρ g = (ρ g).1 := rfl
theorem continuous_mats (ρ : Rep G d) : Continuous (mats ρ) := continuous_subtype_val.comp ρ.continuous
theorem star_mats (ρ : Rep G d) (g : G) : star (mats ρ g) = mats ρ g⁻¹ := by rw [mats_apply, mats_apply, map_inv]; rfl
theorem val_mul (ρ : Rep G d) (g h : G) : (ρ (g * h)).1 = (ρ g).1 * (ρ h).1 := (mats ρ).map_mul g h
theorem val_one (ρ : Rep G d) : (ρ 1).1 = 1 := (mats ρ).map_one
theorem val_pow (ρ : Rep G d) (g : G) (k : ℕ) : (ρ (g ^ k)).1 = (ρ g).1 ^ k := (mats ρ).map_pow g k
theorem val_inv (ρ : Rep G d) (g : G) : (ρ g⁻¹).1 = (ρ g).1ᴴ := (star_mats ρ g).symm

theorem isCh_tr_rep (ρ : Rep G d) : IsUnitaryRepCharacter (tr ρ) := ⟨d, ρ, rfl⟩
theorem tr_one (ρ : Rep G d) : tr ρ 1 = d := by simp [tr]
theorem tr_comp (ρ : Rep H d) (γ : G →ₜ* H) : tr (ρ.comp γ) = tr ρ ∘ γ := rfl
theorem IsUnitaryRepCharacter.comp {f : H → ℂ} (h : IsUnitaryRepCharacter f) (γ : G →ₜ* H) : IsUnitaryRepCharacter (f ∘ γ) := by obtain ⟨d, ρ, rfl⟩ := h; exact isCh_tr_rep (ρ.comp γ)
theorem IsUnitaryRepCharacter.isCharacterOn_of_isUnitaryCharacter (h : IsUnitaryRepCharacter f) (S : Subgroup G) : IsCharacterOn₂ S f := h.comp (incl S)
theorem IsCharacterOn₂.mono {S T : Subgroup G} (h : IsCharacterOn₂ T f) (l : S ≤ T) : IsCharacterOn₂ S f := IsUnitaryRepCharacter.comp h ⟨Subgroup.inclusion l, continuous_inclusion l⟩
theorem IsCharacterOn₂.isChar_of_forall_mem {S : Subgroup G} (h : IsCharacterOn₂ S f) (t : ∀ g, g ∈ S) : IsUnitaryRepCharacter f :=
  IsUnitaryRepCharacter.comp h ⟨(MonoidHom.id G).codRestrict S t, continuous_id.subtype_mk _⟩
theorem IsUnitaryRepCharacter.continuous (h : IsUnitaryRepCharacter f) : Continuous f := by obtain ⟨d, ρ, rfl⟩ := h; exact (continuous_mats ρ).matrix_trace
theorem IsUnitaryRepCharacter.comm (h : IsUnitaryRepCharacter f) (a b : G) : f (a * b) = f (b * a) := by obtain ⟨d, ρ, rfl⟩ := h; simp only [tr, val_mul]; exact trace_mul_comm _ _
theorem IsUnitaryRepCharacter.conj (h : IsUnitaryRepCharacter f) (a b : G) : f (a * b * a⁻¹) = f b := by rw [h.comm, inv_mul_cancel_left]
theorem IsUnitaryRepCharacter.isConj (h : IsUnitaryRepCharacter f) {a b : G} (c : IsConj a b) : f a = f b := by obtain ⟨y, rfl⟩ := isConj_iff.1 c; exact (h.conj y a).symm
theorem IsUnitaryRepCharacter.inv (h : IsUnitaryRepCharacter f) (a : G) : f a⁻¹ = star (f a) := by obtain ⟨d, ρ, rfl⟩ := h; simp only [tr, val_inv, trace_conjTranspose]
theorem isUnitaryCharacter_zero : IsUnitaryRepCharacter (0 : G → ℂ) := ⟨0, 1, funext fun _ => by simp [tr]⟩
theorem isCh_const_one : IsUnitaryRepCharacter (1 : G → ℂ) := ⟨1, 1, funext fun _ => by simp [tr]⟩
theorem IsUnitaryRepCharacter.add (h : IsUnitaryRepCharacter f) (h' : IsUnitaryRepCharacter f') : IsUnitaryRepCharacter (f + f') := by
  obtain ⟨d, ρ, rfl⟩ := h
  obtain ⟨e, σ, rfl⟩ := h'
  have := isUnitaryCharacter_trace (G := G) ⟨⟨fun g => fromBlocks (ρ g).1 0 0 (σ g).1, by simp⟩, fun a b => by simp [fromBlocks_multiply]⟩
    ((continuous_mats ρ).matrix_fromBlocks continuous_const continuous_const (continuous_mats σ)) fun g => by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, val_inv, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero]
  convert this using 2 with g
  simp [tr, trace, Fintype.sum_sum_type]

theorem eq_one_of_trace (U : unitaryGroup (Fin d) ℂ) (h : U.1.trace = d) : U = 1 := by
  have e : (U.1 - 1)ᴴ * (U.1 - 1) = 1 - U.1ᴴ - U.1 + 1 := by
    have : U.1ᴴ * U.1 = 1 := U.2.1
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, mul_sub, this]; simp only [mul_one, one_mul]; abel
  open scoped ComplexOrder in
  refine Subtype.ext (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_))
  show ((U.1 - 1)ᴴ * (U.1 - 1)).trace = 0
  rw [e]; simp [trace_conjTranspose, h]
theorem mem_ker_iff_trace_eq_dim (ρ : Rep G d) (g : G) : g ∈ componentMapKernel ρ ↔ tr ρ g = d :=
  ⟨fun h => by rw [tr, mem_continuousHomKer_iff.1 h]; simp, eq_one_of_trace _⟩
theorem IsUnitaryRepCharacter.rep (h : IsUnitaryRepCharacter f) (e : f 1 = d) : ∃ ρ : Rep G d, tr ρ = f := by
  obtain ⟨d', ρ, rfl⟩ := h
  obtain rfl : d' = d := by rw [tr_one] at e; exact_mod_cast e
  exact ⟨ρ, rfl⟩
end

theorem exists_small (G : Cpt) {V : Set G} (h : V ∈ 𝓝 1) : ∃ (d : ℕ) (ρ : Rep G d), (componentMapKernel ρ : Set G) ⊆ V := by
  obtain ⟨n, ρ, c, u, k⟩ := GaussianFoundations.Galois.exists_rep h
  exact ⟨n, mkRep (.refl _) ρ c u, fun g m => k g (congrArg Subtype.val (mem_continuousHomKer_iff.1 m))⟩
theorem exists_faithful (G : Cpt) [IsLie G] : ∃ (d : ℕ) (ρ : Rep G d), Injective ρ := by
  obtain ⟨n, ρ, c, u, k⟩ := GaussianFoundations.Lie.exists_faithful G
  exact ⟨n, mkRep (.refl _) ρ c u, fun g h m => k (congrArg Subtype.val m)⟩

section
open scoped Matrix.Norms.L2Operator
variable {G : Cpt} [IsLie G] {d : ℕ} (ρ : Rep G d) (X Y : CompactLieAlgebra G)
theorem I_smul_hermitianGenerator : I • HermitianGenerator ρ X = diff (mats ρ) X := by
  show I • -I • diff (mats ρ) X = _
  rw [smul_smul]; simp
theorem rep_Exp : (ρ (Exp X)).1 = NormedSpace.exp (I • HermitianGenerator ρ X) := by rw [I_smul_hermitianGenerator]; exact GaussianFoundations.Lie.map_Exp (continuous_mats ρ) X
theorem hermitianGenerator_add : HermitianGenerator ρ (X + Y) = HermitianGenerator ρ X + HermitianGenerator ρ Y := by simp only [HermitianGenerator, map_add, smul_add]
theorem hermitianGenerator_smul (t : ℝ) : HermitianGenerator ρ (t • X) = t • HermitianGenerator ρ X := by simp only [HermitianGenerator, map_smul]; exact smul_comm _ _ _
theorem isLinearMap_Hm : IsLinearMap ℝ (HermitianGenerator ρ) := ⟨hermitianGenerator_add ρ, fun t X => hermitianGenerator_smul ρ X t⟩
theorem hermitianGenerator_zero : HermitianGenerator ρ 0 = 0 := (isLinearMap_Hm ρ).map_zero
theorem Hm_map_neg : HermitianGenerator ρ (-X) = -HermitianGenerator ρ X := (isLinearMap_Hm ρ).map_neg X
theorem Hm_map_sub : HermitianGenerator ρ (X - Y) = HermitianGenerator ρ X - HermitianGenerator ρ Y := (isLinearMap_Hm ρ).map_sub X Y
theorem isHermitian_Hm : (HermitianGenerator ρ X).IsHermitian := by
  have : (diff (mats ρ) X)ᴴ = -diff (mats ρ) X := GaussianFoundations.Lie.star_diff (continuous_mats ρ) (star_mats ρ) X
  show (-I • diff (mats ρ) X)ᴴ = -I • diff (mats ρ) X
  rw [conjTranspose_smul, this]; simp
theorem lie_Hm_Hm_eq_neg_I_smul : ⁅HermitianGenerator ρ X, HermitianGenerator ρ Y⁆ = -I • HermitianGenerator ρ ⁅X, Y⁆ := by
  have : diff (mats ρ) ⁅X, Y⁆ = _ := GaussianFoundations.Lie.diff_lie (continuous_mats ρ) X Y
  show -I • diff (mats ρ) X * -I • diff (mats ρ) Y - -I • diff (mats ρ) Y * -I • diff (mats ρ) X = -I • -I • diff (mats ρ) ⁅X, Y⁆
  rw [this]; simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
theorem Hm_Ad_eq_conj (g : G) : HermitianGenerator ρ (Ad g X) = (ρ g).1 * HermitianGenerator ρ X * (ρ g⁻¹).1 := by
  have : diff (mats ρ) (Ad g X) = _ := GaussianFoundations.Lie.diff_Ad (continuous_mats ρ) g X
  show -I • diff (mats ρ) (Ad g X) = (ρ g).1 * -I • diff (mats ρ) X * _
  rw [this]; simp only [smul_mul_assoc, mul_smul_comm]; rfl
theorem Hm_injective_of_injective (i : Injective ρ) : Injective (HermitianGenerator ρ) := fun X Y e =>
  GaussianFoundations.Lie.diff_injective (continuous_mats ρ) (Subtype.val_injective.comp i) (by rw [← I_smul_hermitianGenerator, ← I_smul_hermitianGenerator, e])
theorem hermitianGenerator_comp {H : Cpt} [IsLie H] (f : H →ₜ* G) (Z : CompactLieAlgebra H) : HermitianGenerator (ρ.comp f) Z = HermitianGenerator ρ (dmap f.toMonoidHom f.continuous Z) :=
  congrArg (-I • ·) (GaussianFoundations.Lie.diff_comp f.toMonoidHom f.continuous (continuous_mats ρ) Z)
theorem toral_hermitianGenerator_comp {r : ℕ} (j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G) (h : ∀ Z Z', ⁅j Z, j Z'⁆ = 0) : Toral (HermitianGenerator ρ ∘ j) :=
  ⟨⟨fun a b => by simp [hermitianGenerator_add], fun t a => by simp [hermitianGenerator_smul]⟩, fun Z => ⟨isHermitian_Hm ρ _, fun Z' => sub_eq_zero.1 (by
    have := lie_Hm_Hm_eq_neg_I_smul ρ (j Z) (j Z'); rw [h, hermitianGenerator_zero, smul_zero] at this; exact this)⟩⟩
theorem Torus.lie {r : ℕ} {j : RealCoordinateSpace₂ r →ₗ[ℝ] CompactLieAlgebra G} (h : Torus j) (Z Z') : ⁅j Z, j Z'⁆ = 0 := (h.2 _).2 ⟨Z', rfl⟩ Z
end

end GeneralLinearForms.Unique
