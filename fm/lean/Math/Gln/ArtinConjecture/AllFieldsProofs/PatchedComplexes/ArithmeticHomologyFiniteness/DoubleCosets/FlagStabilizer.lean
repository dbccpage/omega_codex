import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.AdaptedBasisMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber

open Matrix ArtinAllFields.Cx ArtinAllFields.Ch Module

theorem reps {G : Type} [Group G] (P Γ L : Subgroup G) (T' : Finset G)
    (h : ∀ q ∈ P, ∃ γ ∈ Γ, ∃ t ∈ T', ∃ l ∈ L, q = γ * t * l) :
    ∃ T : Finset G, (T : Set G) ⊆ P ∧ ∀ q ∈ P, ∃ t ∈ T, ∃ γ ∈ Γ, ∃ l ∈ L, q = γ * t * l := by
  let good : G → Prop := fun t => ∃ q ∈ P, ∃ γ ∈ Γ, ∃ l ∈ L, q = γ * t * l
  let r : G → G := fun t => if hg : good t then hg.choose else 1
  refine ⟨(T'.filter good).image r, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have hg : good t := (Finset.mem_filter.1 ht).2
    simp only [r, dif_pos hg]
    exact hg.choose_spec.1
  · intro q hq
    obtain ⟨γ, hγ, t, ht, l, hl, e⟩ := h q hq
    have hg : good t := ⟨q, hq, γ, hγ, l, hl, e⟩
    obtain ⟨-, γ₀, hγ₀, l₀, hl₀, e₀⟩ := hg.choose_spec
    refine ⟨r t, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, hg⟩), γ * γ₀⁻¹, mul_mem hγ (inv_mem hγ₀),
      l₀⁻¹ * l, mul_mem (inv_mem hl₀) hl, ?_⟩
    simp only [r, dif_pos hg]
    rw [e₀, e]
    group

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def lvl (σf : Finset (CoordSubspace K N)) (B : Module.Basis (Fin N) K (Fin N → K)) (i : Fin N) : Fin (σf.card + 1) :=
  ⟨(σf.filter (fun F => B i ∉ F)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

theorem coord_zero (B : Module.Basis (Fin N) K (Fin N → K)) {F : CoordSubspace K N}
    (hB : F = Submodule.span K (B '' {k | B k ∈ F})) {i : Fin N} (hi : B i ∉ F) {x : Fin N → K} (hx : x ∈ F) :
    ((((gOf B)⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ x) i = 0 := by
  rw [hB] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    rw [gOf_inv_B, Pi.single_apply, if_neg]
    rintro rfl
    exact hi hk
  | zero => simp
  | add y z _ _ hy hz => rw [mulVec_add, Pi.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [mulVec_smul, Pi.smul_apply, hy, smul_zero]

theorem rat_val_apply (γ : GeneralLinearOver K N) (i j : Fin N) :
    ((rat γ : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) i j = algebraMap K (ArtinSoluble.Z.K.Af K) ((γ : Matrix (Fin N) (Fin N) K) i j) :=
  Matrix.GeneralLinearGroup.map_apply _ _ _ _

theorem rat_mulVec (γ : GeneralLinearOver K N) (x : Fin N → K) (i : Fin N) :
    (((rat γ : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) *ᵥ (fun a => algebraMap K (ArtinSoluble.Z.K.Af K) (x a))) i =
      algebraMap K (ArtinSoluble.Z.K.Af K) (((γ : Matrix (Fin N) (Fin N) K) *ᵥ x) i) := by
  simp only [mulVec, dotProduct, rat_val_apply, map_sum, map_mul]

theorem coord_eq_zero_of_mem_adelicSpan (B : Module.Basis (Fin N) K (Fin N → K)) {F : CoordSubspace K N}
    (hB : F = Submodule.span K (B '' {k | B k ∈ F})) {i : Fin N} (hi : B i ∉ F) {w : Fin N → ArtinSoluble.Z.K.Af K}
    (hw : w ∈ adelicSpan F) : (((rat (gOf B)⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) *ᵥ w) i = 0 := by
  have : adelicSpan F ≤ LinearMap.ker ((LinearMap.proj i).comp
      (Matrix.mulVecLin ((rat (gOf B)⁻¹ : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.proj_apply]
    rw [rat_mulVec, coord_zero B hB hi hx, map_zero]
  exact this hw

theorem conj_mem_blockTriangularUnitsSubgroup (σ : Set (CoordSubspace K N)) (σf : Finset (CoordSubspace K N)) (hσ : ∀ F, F ∈ σf ↔ F ∈ σ)
    (B : Module.Basis (Fin N) K (Fin N → K)) (ad : ∀ F ∈ σ, F = Submodule.span K (B '' {k | B k ∈ F}))
    {q : GA K N} (hq : q ∈ adelicFlagStabilizer σ) : (rat (gOf B))⁻¹ * q * rat (gOf B) ∈ blockTriangularUnitsSubgroup (lvl σf B) (ArtinSoluble.Z.K.Af K) := by
  intro i j hij
  obtain ⟨F, hF, hFj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := σf.filter (fun F => B j ∉ F))
    (t := σf.filter (fun F => B i ∉ F)) hij
  simp only [Finset.mem_filter, not_and, not_not] at hF hFj
  have hBj : B j ∈ F := hFj hF.1
  have hσF := (hσ F).1 hF.1
  have entry : ∀ M : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K), M i j = (M *ᵥ Pi.single j 1) i := fun M => by
    rw [mulVec_single_one]; rfl
  have sj : (Pi.single j 1 : Fin N → ArtinSoluble.Z.K.Af K) = fun a => algebraMap K (ArtinSoluble.Z.K.Af K) ((Pi.single j 1 : Fin N → K) a) := by
    ext a; simp [Pi.single_apply, apply_ite]
  have g1 : ((rat (gOf B) : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) *ᵥ Pi.single j 1 =
      fun a => algebraMap K (ArtinSoluble.Z.K.Af K) (B j a) := by
    ext a; rw [sj, rat_mulVec, gOf_single]
  have hw : (q : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) *ᵥ (fun a => algebraMap K (ArtinSoluble.Z.K.Af K) (B j a)) ∈ adelicSpan F := by
    rw [← hq F hσF]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨B j, hBj, rfl⟩)
  change (((rat (gOf B))⁻¹ * q * rat (gOf B) : GA K N) : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Af K)) i j = 0
  refine (entry _).trans ?_
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, g1, ← map_inv]
  exact coord_eq_zero_of_mem_adelicSpan B (ad F hσF) hF.2 hw

theorem conj_mem_stab (σ : Set (CoordSubspace K N)) (ch : IsChain (· ≤ ·) σ) (σf : Finset (CoordSubspace K N)) (hσ : ∀ F, F ∈ σf ↔ F ∈ σ)
    (B : Module.Basis (Fin N) K (Fin N → K)) (ad : ∀ F ∈ σ, F = Submodule.span K (B '' {k | B k ∈ F}))
    {γ : GeneralLinearOver K N} (hγ : γ ∈ blockTriangularUnitsSubgroup (lvl σf B) K) : gOf B * γ * (gOf B)⁻¹ ∈ flagStabilizer σ := by
  rw [mem_flagStabilizer]
  intro F hF
  set M : GeneralLinearOver K N := gOf B * γ * (gOf B)⁻¹ with hM
  have inj : Function.Injective (M : Matrix (Fin N) (Fin N) K).mulVecLin := fun x y h => by
    have := congrArg ((((M⁻¹ : GeneralLinearOver K N)) : Matrix (Fin N) (Fin N) K).mulVec) h
    simpa [Matrix.mulVecLin_apply, mulVec_mulVec] using this
  have le : F.map (M : Matrix (Fin N) (Fin N) K).mulVecLin ≤ F := by
    rw [Submodule.map_le_iff_le_comap]
    conv_lhs => rw [ad F hF]
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    simp only [Set.mem_setOf_eq] at hk
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hM, Units.val_mul, ← mulVec_mulVec,
      gOf_inv_B, gOf_mulVec]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : B i ∈ F
    · exact Submodule.smul_mem _ _ hi
    · have lt : lvl σf B k < lvl σf B i := by
        rw [Fin.lt_def]
        refine Finset.card_lt_card ⟨fun F' hF' => ?_, fun sub => ?_⟩
        · rw [Finset.mem_filter] at hF' ⊢
          refine ⟨hF'.1, fun hiF' => ?_⟩
          rcases ch.total ((hσ F').1 hF'.1) hF with h | h
          · exact hi (h hiF')
          · exact hF'.2 (h hk)
        · have := sub (Finset.mem_filter.2 ⟨(hσ F).2 hF, hi⟩)
          exact (Finset.mem_filter.1 this).2 hk
      have z : (γ : Matrix (Fin N) (Fin N) K) i k = 0 := hγ lt
      rw [mulVec_single_one]
      simp [Matrix.col, z]
  exact Submodule.eq_of_le_of_finrank_eq le (Submodule.equivMapOfInjective _ inj F).finrank_eq.symm

theorem final {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) {L : Subgroup (GA K N)}
    (op : IsOpen (L : Set (GA K N))) :
    ∃ T : Finset (GA K N), (T : Set (GA K N)) ⊆ adelicFlagStabilizer σ ∧
      ∀ q ∈ adelicFlagStabilizer σ, ∃ t ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ l ∈ L, q = rat γ * t * l := by
  obtain ⟨B, ad⟩ := adapted_basis ch
  have hf := chain_finite ch
  have hσ : ∀ F, F ∈ hf.toFinset ↔ F ∈ σ := fun F => hf.mem_toFinset
  let G : GA K N := rat (gOf B)
  let L' := L.comap (MulAut.conj G).toMonoidHom
  have o' : IsOpen (L' : Set (GA K N)) := op.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨T', hT'⟩ := core (K := K) (lvl hf.toFinset B) o'
  obtain ⟨T, hT, h⟩ := reps (adelicFlagStabilizer σ) ((flagStabilizer σ).map rat) L (T'.image fun t => G * t * G⁻¹) (fun q hq => by
    obtain ⟨γ, hγ, t, ht, l, hl, e⟩ := hT' _ (conj_mem_blockTriangularUnitsSubgroup σ hf.toFinset hσ B ad hq)
    have e' : G⁻¹ * q * G = rat γ * t * l := e
    have hl' : G * l * G⁻¹ ∈ L := by
      have : (MulAut.conj G) l ∈ L := hl
      simpa using this
    refine ⟨rat (gOf B * γ * (gOf B)⁻¹), ⟨_, conj_mem_stab σ ch hf.toFinset hσ B ad hγ, rfl⟩, G * t * G⁻¹,
      Finset.mem_image_of_mem _ ht, G * l * G⁻¹, hl', ?_⟩
    rw [map_mul, map_mul, map_inv]
    calc q = G * (G⁻¹ * q * G) * G⁻¹ := by group
      _ = _ := by rw [e']; simp only [G]; group)
  refine ⟨T, hT, fun q hq => ?_⟩
  obtain ⟨t, ht, _, ⟨γ, hγ, rfl⟩, l, hl, e⟩ := h q hq
  exact ⟨t, ht, γ, hγ, l, hl, e⟩

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicClassNumber
