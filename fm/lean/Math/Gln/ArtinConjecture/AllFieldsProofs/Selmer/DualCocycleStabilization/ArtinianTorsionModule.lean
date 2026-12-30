import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open Module

variable {k W : Type} [Field k] [AddCommGroup W] [Module k W] (μ : W →ₗ[k] W)

def layer (V : Submodule k W) (j : ℕ) : Submodule k W := V ⊓ LinearMap.ker (μ ^ j)

theorem mem_layer {V : Submodule k W} {j : ℕ} {x : W} : x ∈ layer μ V j ↔ x ∈ V ∧ (μ ^ j) x = 0 := by
  simp [layer]

theorem pow_succ_apply' (j : ℕ) (x : W) : (μ ^ (j + 1)) x = (μ ^ j) (μ x) := by
  rw [pow_succ, Module.End.mul_apply]

theorem layer_mono_j (V : Submodule k W) {i j : ℕ} (h : i ≤ j) : layer μ V i ≤ layer μ V j := by
  intro x hx
  rw [mem_layer] at hx ⊢
  refine ⟨hx.1, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hx.2, map_zero]

theorem layer_mono_V {V V' : Submodule k W} (h : V' ≤ V) (j : ℕ) : layer μ V' j ≤ layer μ V j :=
  inf_le_inf_right _ h

theorem layer_zero (V : Submodule k W) : layer μ V 0 = ⊥ := by
  ext x; rw [mem_layer, Submodule.mem_bot, pow_zero, Module.End.one_apply]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨V.zero_mem, rfl⟩

theorem rank_nullity (s : Submodule k W) [FiniteDimensional k s] :
    finrank k (s.map μ) + finrank k (s ⊓ LinearMap.ker μ : Submodule k W) = finrank k s := by
  have h := LinearMap.finrank_range_add_finrank_ker (μ.domRestrict s)
  rw [LinearMap.range_domRestrict] at h
  rw [← h]
  congr 1
  have e : (LinearMap.ker (μ.domRestrict s)).map s.subtype = s ⊓ LinearMap.ker μ := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  rw [← e]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ s.injective_subtype _)).symm

variable (Z : Submodule k W)

theorem fd_layer (hsoc : FiniteDimensional k (layer μ Z 1)) (hZ : ∀ z ∈ Z, μ z ∈ Z) (j : ℕ) :
    FiniteDimensional k (layer μ Z j) := by
  induction j with
  | zero => rw [layer_zero]; infer_instance
  | succ j ih =>
    rw [← Submodule.fg_iff_finiteDimensional]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker μ ?_ ?_
    · have hle : (layer μ Z (j + 1)).map μ ≤ layer μ Z j := by
        rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, mem_layer] at hx
        rw [mem_layer]
        exact ⟨hZ x hx.1, by rw [← pow_succ_apply']; exact hx.2⟩
      have := Submodule.finiteDimensional_of_le hle
      exact (Submodule.fg_iff_finiteDimensional _).2 this
    · have hle : layer μ Z (j + 1) ⊓ LinearMap.ker μ ≤ layer μ Z 1 := by
        intro x hx
        rw [Submodule.mem_inf, mem_layer, LinearMap.mem_ker] at hx
        rw [mem_layer, pow_one]
        exact ⟨hx.1.1, hx.2⟩
      exact (Submodule.fg_iff_finiteDimensional _).2 (Submodule.finiteDimensional_of_le hle)

variable {μ Z}

noncomputable def fl (V : Submodule k W) (j : ℕ) : ℕ := finrank k (layer μ V j)

section
variable (hsoc : FiniteDimensional k (layer μ Z 1)) (hZ : ∀ z ∈ Z, μ z ∈ Z)
include hsoc hZ

theorem fd_V {V : Submodule k W} (hV : V ≤ Z) (j : ℕ) : FiniteDimensional k (layer μ V j) :=
  haveI := fd_layer μ Z hsoc hZ j
  Submodule.finiteDimensional_of_le (layer_mono_V μ hV j)

theorem torsionFiltrationLength_mono {V : Submodule k W} (hV : V ≤ Z) {i j : ℕ} (h : i ≤ j) : fl (μ := μ) V i ≤ fl (μ := μ) V j := by
  have := fd_V hsoc hZ hV j
  exact Submodule.finrank_mono (layer_mono_j μ V h)

theorem torsionFiltrationLength_zero (V : Submodule k W) : fl (μ := μ) V 0 = 0 := by
  rw [fl, layer_zero, finrank_bot]

theorem layer_dim_concave {V : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) (j : ℕ) :
    fl (μ := μ) V (j + 2) + fl (μ := μ) V j ≤ 2 * fl (μ := μ) V (j + 1) := by
  unfold fl
  have := fd_V hsoc hZ hV (j + 2); have := fd_V hsoc hZ hV (j + 1); have := fd_V hsoc hZ hV j
  set L2 := layer μ V (j + 2); set L1 := layer μ V (j + 1); set L0 := layer μ V j
  have kk : ∀ i, layer μ V (i + 1) ⊓ LinearMap.ker μ = layer μ V 1 := by
    intro i
    ext x; rw [Submodule.mem_inf, mem_layer, mem_layer, LinearMap.mem_ker, pow_one]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; refine ⟨⟨h1, ?_⟩, h3⟩; rw [pow_succ_apply' μ i, h3, map_zero]
  have k2 : L2 ⊓ LinearMap.ker μ = layer μ V 1 := kk (j + 1)
  have k1 : L1 ⊓ LinearMap.ker μ = layer μ V 1 := kk j
  have r2 := rank_nullity μ L2
  have r1 := rank_nullity μ L1
  rw [k2] at r2; rw [k1] at r1
  set A := L2.map μ
  have hA : A ≤ L1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_layer] at hx
    rw [mem_layer]
    exact ⟨hVμ x hx.1, by rw [← pow_succ_apply']; exact hx.2⟩
  have hAL : A ⊓ L0 = L1.map μ := by
    ext x; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      rw [SetLike.mem_coe, mem_layer] at hy
      rw [SetLike.mem_coe, mem_layer] at hx
      exact ⟨y, (mem_layer μ).2 ⟨hy.1, by rw [pow_succ_apply']; exact hx.2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_layer] at hy
      refine ⟨⟨y, layer_mono_j μ V (Nat.le_add_right _ 1) ((mem_layer μ).2 hy), rfl⟩, (mem_layer μ).2 ⟨hVμ y hy.1, ?_⟩⟩
      rw [← pow_succ_apply']; exact hy.2
  haveI : FiniteDimensional k A := Submodule.finiteDimensional_of_le hA
  have sup_le : A ⊔ L0 ≤ L1 := sup_le hA (layer_mono_j μ V (Nat.le_add_right _ 1))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A L0
  rw [hAL] at hs
  have hsup := Submodule.finrank_mono sup_le
  omega

theorem layer_dim_sub_mono {V V' : Submodule k W} (hV : V ≤ Z) (h : V' ≤ V) (j : ℕ) :
    fl (μ := μ) V j + fl (μ := μ) V' (j + 1) ≤ fl (μ := μ) V (j + 1) + fl (μ := μ) V' j := by
  have := fd_V hsoc hZ hV (j + 1); have := fd_V hsoc hZ hV j
  have := fd_V hsoc hZ (h.trans hV) (j + 1); have := fd_V hsoc hZ (h.trans hV) j
  have hi : layer μ V' (j + 1) ⊓ layer μ V j = layer μ V' j := by
    ext x; rw [Submodule.mem_inf, mem_layer, mem_layer, mem_layer]
    constructor
    · rintro ⟨⟨h1, -⟩, -, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, ((mem_layer μ).1 (layer_mono_j μ V' ((Nat.le_add_right j 1)) ((mem_layer μ).2 ⟨h1, h2⟩))).2⟩, h h1, h2⟩
  have hsup : layer μ V' (j + 1) ⊔ layer μ V j ≤ layer μ V (j + 1) :=
    sup_le (layer_mono_V μ h _) (layer_mono_j μ V ((Nat.le_add_right j 1)))
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (layer μ V' (j + 1)) (layer μ V j)
  rw [hi] at hs
  have := Submodule.finrank_mono hsup
  simp only [fl]
  omega

end

noncomputable def dl (V : Submodule k W) (j : ℕ) : ℕ := fl (μ := μ) V (j + 1) - fl (μ := μ) V j
noncomputable def cc (V : Submodule k W) : ℕ := sInf (Set.range (dl (μ := μ) V))

theorem exists_increment_eq_stableIncrement (V : Submodule k W) : ∃ j, dl (μ := μ) V j = cc (μ := μ) V :=
  Nat.sInf_mem (Set.range_nonempty _)

noncomputable def jj (V : Submodule k W) : ℕ := Nat.find (exists_increment_eq_stableIncrement (μ := μ) V)
noncomputable def bb (V : Submodule k W) : ℕ := fl (μ := μ) V (jj (μ := μ) V) - cc (μ := μ) V * jj (μ := μ) V

theorem stableIncrement_le_increment (V : Submodule k W) (j : ℕ) : cc (μ := μ) V ≤ dl (μ := μ) V j :=
  Nat.sInf_le ⟨j, rfl⟩

section
variable (hsoc : FiniteDimensional k (layer μ Z 1)) (hZ : ∀ z ∈ Z, μ z ∈ Z)
include hsoc hZ

theorem torsionIncrement_antitone {V : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) (j : ℕ) :
    dl (μ := μ) V (j + 1) ≤ dl (μ := μ) V j := by
  have h1 := layer_dim_concave hsoc hZ hV hVμ j
  have m1 := torsionFiltrationLength_mono hsoc hZ hV (Nat.le_add_right j 1)
  have m2 := torsionFiltrationLength_mono hsoc hZ hV (Nat.le_add_right (j + 1) 1)
  show fl (μ := μ) V (j + 2) - fl (μ := μ) V (j + 1) ≤ fl (μ := μ) V (j + 1) - fl (μ := μ) V j
  generalize fl (μ := μ) V (j + 2) = c at *
  generalize fl (μ := μ) V (j + 1) = b at *
  generalize fl (μ := μ) V j = a at *
  omega

theorem dl_eq_cc_of_stable {V : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) {j : ℕ} (hj : jj (μ := μ) V ≤ j) :
    dl (μ := μ) V j = cc (μ := μ) V := by
  have h0 : dl (μ := μ) V (jj (μ := μ) V) = cc (μ := μ) V := Nat.find_spec (exists_increment_eq_stableIncrement (μ := μ) V)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have := torsionIncrement_antitone hsoc hZ hV hVμ (jj (μ := μ) V + d)
    have := stableIncrement_le_increment (μ := μ) V (jj (μ := μ) V + (d + 1))
    rw [← add_assoc] at *
    have := ih (Nat.le_add_right _ _)
    omega

theorem cc_mul_le {V : Submodule k W} (hV : V ≤ Z) (j : ℕ) : cc (μ := μ) V * j ≤ fl (μ := μ) V j := by
  induction j with
  | zero => simp [torsionFiltrationLength_zero hsoc hZ]
  | succ j ih =>
    have := stableIncrement_le_increment (μ := μ) V j
    have := torsionFiltrationLength_mono hsoc hZ hV ((Nat.le_add_right j 1))
    simp only [dl] at *
    rw [Nat.mul_succ]
    omega

theorem layer_dim_eventually {V : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) {j : ℕ} (hj : jj (μ := μ) V ≤ j) :
    fl (μ := μ) V j = bb (μ := μ) V + cc (μ := μ) V * j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hb := cc_mul_le hsoc hZ hV (jj (μ := μ) V)
  induction d with
  | zero => simp only [bb, add_zero]; omega
  | succ d ih =>
    have e := dl_eq_cc_of_stable hsoc hZ hV hVμ (j := jj (μ := μ) V + d) (Nat.le_add_right _ _)
    have := torsionFiltrationLength_mono hsoc hZ hV ((Nat.le_add_right (jj (μ := μ) V + d) 1))
    have ih' := ih (Nat.le_add_right _ _)
    simp only [dl] at e
    rw [← add_assoc, Nat.mul_succ]
    omega

theorem cc_mono {V V' : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) (hV'μ : ∀ z ∈ V', μ z ∈ V')
    (h : V' ≤ V) : cc (μ := μ) V' ≤ cc (μ := μ) V := by
  set j := max (jj (μ := μ) V) (jj (μ := μ) V')
  have e1 := dl_eq_cc_of_stable hsoc hZ hV hVμ (j := j) (le_max_left _ _)
  have e2 := dl_eq_cc_of_stable hsoc hZ (h.trans hV) hV'μ (j := j) (le_max_right _ _)
  have d := layer_dim_sub_mono hsoc hZ hV h j
  have m1 := torsionFiltrationLength_mono hsoc hZ hV ((Nat.le_add_right j 1))
  have m2 := torsionFiltrationLength_mono hsoc hZ (h.trans hV) ((Nat.le_add_right j 1))
  simp only [dl] at e1 e2
  omega

theorem torsionFiltrationLength_le_of_le {V V' : Submodule k W} (hV : V ≤ Z) (h : V' ≤ V) (j : ℕ) : fl (μ := μ) V' j ≤ fl (μ := μ) V j := by
  have := fd_V hsoc hZ hV j
  exact Submodule.finrank_mono (layer_mono_V μ h j)

theorem auxBound_mono {V V' : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) (hV'μ : ∀ z ∈ V', μ z ∈ V')
    (h : V' ≤ V) (hc : cc (μ := μ) V' = cc (μ := μ) V) : bb (μ := μ) V' ≤ bb (μ := μ) V := by
  set j := max (jj (μ := μ) V) (jj (μ := μ) V')
  have e1 := layer_dim_eventually hsoc hZ hV hVμ (j := j) (le_max_left _ _)
  have e2 := layer_dim_eventually hsoc hZ (h.trans hV) hV'μ (j := j) (le_max_right _ _)
  have := torsionFiltrationLength_le_of_le hsoc hZ hV h j
  rw [hc] at e2
  omega

theorem eq_of_le_of_torsionInvariants_eq {V V' : Submodule k W} (hV : V ≤ Z) (hVμ : ∀ z ∈ V, μ z ∈ V) (hV'μ : ∀ z ∈ V', μ z ∈ V')
    (htors : ∀ z ∈ Z, ∃ N, (μ ^ N) z = 0) (h : V' ≤ V) (hc : cc (μ := μ) V' = cc (μ := μ) V)
    (hb : bb (μ := μ) V' = bb (μ := μ) V) : V' = V := by
  set j₁ := max (jj (μ := μ) V) (jj (μ := μ) V')
  have late : ∀ j, j₁ ≤ j → fl (μ := μ) V' j = fl (μ := μ) V j := fun j hj => by
    rw [layer_dim_eventually hsoc hZ hV hVμ ((le_max_left _ _).trans hj),
      layer_dim_eventually hsoc hZ (h.trans hV) hV'μ ((le_max_right _ _).trans hj), hc, hb]
  have early : ∀ d, fl (μ := μ) V' (j₁ - d) = fl (μ := μ) V (j₁ - d) := by
    intro d
    induction d with
    | zero => exact late _ (by simp)
    | succ d ih =>
      by_cases hd : d < j₁
      · have e : j₁ - d = (j₁ - (d + 1)) + 1 := by omega
        rw [e] at ih
        have := layer_dim_sub_mono hsoc hZ hV h (j₁ - (d + 1))
        have := torsionFiltrationLength_le_of_le hsoc hZ hV h (j₁ - (d + 1))
        omega
      · have e1 : j₁ - (d + 1) = j₁ - d := by omega
        rw [e1]; exact ih
  have all : ∀ j, layer μ V' j = layer μ V j := by
    intro j
    have hfl : fl (μ := μ) V' j = fl (μ := μ) V j := by
      by_cases hj : j₁ ≤ j
      · exact late j hj
      · have := early (j₁ - j)
        rwa [show j₁ - (j₁ - j) = j by omega] at this
    have := fd_V hsoc hZ hV j
    exact Submodule.eq_of_le_of_finrank_eq (layer_mono_V μ h j) hfl
  refine le_antisymm h fun x hx => ?_
  obtain ⟨N, hN⟩ := htors x (hV hx)
  have hxl : x ∈ layer μ V N := (mem_layer μ).2 ⟨hx, hN⟩
  rw [← all N] at hxl
  exact ((mem_layer μ).1 hxl).1

theorem exists_stable_tors {ι : Type} [Preorder ι] [Nonempty ι] (V : ι → Submodule k W)
    (hanti : ∀ i j, i ≤ j → V j ≤ V i) (hVZ : ∀ i, V i ≤ Z) (hVμ : ∀ i, ∀ z ∈ V i, μ z ∈ V i)
    (htors : ∀ z ∈ Z, ∃ N, (μ ^ N) z = 0) : ∃ i₀, ∀ i, i₀ ≤ i → V i = V i₀ := by
  classical
  have ex1 : ∃ m, ∃ i, cc (μ := μ) (V i) = m := ⟨_, Classical.arbitrary ι, rfl⟩
  obtain ⟨i₁, hi₁⟩ := Nat.find_spec ex1
  have min1 : ∀ i, cc (μ := μ) (V i₁) ≤ cc (μ := μ) (V i) := fun i => by
    rw [hi₁]; exact Nat.find_min' ex1 ⟨i, rfl⟩
  have ex2 : ∃ m, ∃ i, i₁ ≤ i ∧ bb (μ := μ) (V i) = m := ⟨_, i₁, le_rfl, rfl⟩
  obtain ⟨i₂, hi₂le, hi₂⟩ := Nat.find_spec ex2
  have min2 : ∀ i, i₁ ≤ i → bb (μ := μ) (V i₂) ≤ bb (μ := μ) (V i) := fun i hi => by
    rw [hi₂]; exact Nat.find_min' ex2 ⟨i, hi, rfl⟩
  refine ⟨i₂, fun i hi => ?_⟩
  have h12 : V i ≤ V i₂ := hanti _ _ hi
  have hc1 := cc_mono hsoc hZ (hVZ i₂) (hVμ i₂) (hVμ i) h12
  have hc2 := cc_mono hsoc hZ (hVZ i₁) (hVμ i₁) (hVμ i₂) (hanti _ _ hi₂le)
  have hc3 := min1 i
  have hc : cc (μ := μ) (V i) = cc (μ := μ) (V i₂) := by omega
  have hb1 := auxBound_mono hsoc hZ (hVZ i₂) (hVμ i₂) (hVμ i) h12 hc
  have hb2 := min2 i (hi₂le.trans hi)
  exact eq_of_le_of_torsionInvariants_eq hsoc hZ (hVZ i₂) (hVμ i₂) (hVμ i) htors h12 hc (by omega)

end

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
