import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.YExactP
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFieldsProofs.EfAuto.CohomologyComparison

variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]

omit [NumberField K] in
theorem sharesDim_smul (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (d : ℕ) :
    SharesDim (s.map (γ • ·)) d ↔ SharesDim s d := by
  constructor
  · rintro ⟨F, hF, hs⟩
    refine ⟨ArtinAllFields.Ch.Cut.pre γ F, ?_, ArtinAllFields.Ch.Cut.shares_smul'.1 hs⟩
    have := ArtinAllFields.Ch.Cut.rk_pre (γ := γ) (F := F)
    simpa [ArtinAllFields.Ch.Cut.rk, hF] using this
  · rintro ⟨F, hF, hs⟩
    obtain ⟨G, rfl⟩ := (ArtinAllFields.Ch.Cut.pre γ).surjective F
    refine ⟨G, ?_, ArtinAllFields.Ch.Cut.shares_smul'.2 hs⟩
    rw [← hF]
    exact (ArtinAllFields.Ch.Cut.rk_pre (γ := γ) (F := G)).symm

section
variable (X : Side p K) (𝒮 : Submodule R (GA K N → W))

theorem sub_eq {σ : Finset ℕ} {i j : ℕ} {s : List (SubspaceFlagVertex K N)} (h : SharesDim s i) :
    (Y X 𝒮 (insert i σ) j).sub s = (Y X 𝒮 σ j).sub s := by
  dsimp only [Y]
  simp only [Finset.forall_mem_insert, h, true_and]

theorem eq_zero_of_not {σ : Finset ℕ} {i j : ℕ} {s : List (SubspaceFlagVertex K N)} {a : GA K N → W} (h : ¬ SharesDim s i)
    (ha : a ∈ (Y X 𝒮 (insert i σ) j).sub s) : a = 0 := by
  dsimp only [Y] at ha
  rw [if_neg (fun k => h (k i (Finset.mem_insert_self i σ)))] at ha
  exact (Submodule.mem_bot R).1 ha

theorem isMap₁ (σ : Finset ℕ) (i : ℕ) :
    (Y X 𝒮 (insert i σ) (i - 1)).IsMap (Y X 𝒮 σ (i - 1)) id id id where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub s _ a ha := by
    rw [List.map_id]
    dsimp only [Y] at ha ⊢
    split_ifs at ha with h
    · rw [if_pos (fun d hd => h d (Finset.mem_insert_of_mem hd))]; exact ha
    · rw [(Submodule.mem_bot R).1 ha]; exact zero_mem _
  null s _ a _ hn := by rw [List.map_id]; exact hn

theorem isMap₂ (σ : Finset ℕ) (i : ℕ) : (Y X 𝒮 σ (i - 1)).IsMap (Y X 𝒮 σ i) id id id where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  eqv _ _ _ _ _ := rfl
  sub s _ a ha := by rw [List.map_id]; exact ha
  null s _ a _ hn := by
    rw [List.map_id]
    dsimp only [Y] at hn ⊢
    split_ifs at hn with h
    · obtain ⟨d, hd, hs⟩ := h
      rw [if_pos ⟨d, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hd).1, (Finset.mem_Icc.1 hd).2.trans (Nat.sub_le i 1)⟩, hs⟩]
      exact Submodule.mem_top
    · rw [(Submodule.mem_bot R).1 hn]; exact zero_mem _

theorem mem_sub₁ {σ : Finset ℕ} {i : ℕ} {s : List (SubspaceFlagVertex K N)} (hs : s ≠ []) {a : GA K N → W}
    (ha : a ∈ (Y X 𝒮 (insert i σ) (i - 1)).sub s) : a ∈ (Y X 𝒮 σ (i - 1)).sub s := by
  have := (isMap₁ X 𝒮 σ i).sub s hs a ha
  rwa [List.map_id] at this

def ret (σ : Finset ℕ) (i : ℕ) (s : List (SubspaceFlagVertex K N)) (a : GA K N → W) : (Y X 𝒮 (insert i σ) (i - 1)).Ch :=
  if SharesDim s i then (Y X 𝒮 (insert i σ) (i - 1)).of s a else 0

theorem isCo_ret (σ : Finset ℕ) (i : ℕ) : (Y X 𝒮 σ (i - 1)).IsCo (ret X 𝒮 σ i) where
  nil a := by simp [ret]
  lin s := by
    by_cases h : SharesDim s i
    · have k := (Y X 𝒮 (insert i σ) (i - 1)).isCo_of.lin s
      rw [sub_eq X 𝒮 h] at k
      exact ⟨fun a ha b hb => by simp only [ret, if_pos h]; exact k.add a ha b hb,
        fun r a ha => by simp only [ret, if_pos h]; exact k.smul r a ha⟩
    · exact ⟨fun _ _ _ _ => by simp [ret, h], fun _ _ _ => by simp [ret, h]⟩
  null s a _ hn := by
    unfold ret
    split_ifs
    · exact Sys.of_null hn
    · rfl
  inv γ s a ha hb := by
    have e : SharesDim (s.map ((Y X 𝒮 σ (i - 1)).act γ)) i ↔ SharesDim s i := sharesDim_smul γ s i
    unfold ret
    by_cases h : SharesDim s i
    · rw [if_pos (e.2 h), if_pos h]
      have ha' : a ∈ (Y X 𝒮 (insert i σ) (i - 1)).sub s := by rw [sub_eq X 𝒮 h]; exact ha
      have hb' : (Y X 𝒮 (insert i σ) (i - 1)).ρ γ a ∈
          (Y X 𝒮 (insert i σ) (i - 1)).sub (s.map ((Y X 𝒮 (insert i σ) (i - 1)).act γ)) := by
        have e' : SharesDim (s.map ((Y X 𝒮 (insert i σ) (i - 1)).act γ)) i := (sharesDim_smul γ s i).2 h
        rw [sub_eq X 𝒮 e']; exact hb
      exact (Y X 𝒮 (insert i σ) (i - 1)).isCo_of.inv γ s a ha' hb'
    · rw [if_neg (mt e.1 h), if_neg h]

theorem ret_map (σ : Finset ℕ) (i : ℕ) :
    (Y X 𝒮 σ (i - 1)).desc (ret X 𝒮 σ i) ∘ₗ (Y X 𝒮 (insert i σ) (i - 1)).map (Y X 𝒮 σ (i - 1)) id id =
      LinearMap.id := by
  refine Sys.hom_ext fun s hs a ha => ?_
  rw [LinearMap.comp_apply, (isMap₁ X 𝒮 σ i).map_of ha]
  simp only [List.map_id, id_eq]
  rw [(isCo_ret X 𝒮 σ i).desc_of (mem_sub₁ X 𝒮 hs ha), LinearMap.id_apply]
  unfold ret
  split_ifs with h
  · rfl
  · rw [eq_zero_of_not X 𝒮 h ha, Sys.of_zero]

theorem surj (σ : Finset ℕ) (i : ℕ) : Function.Surjective ((Y X 𝒮 σ (i - 1)).map (Y X 𝒮 σ i) id id) := by
  intro x
  induction x using Sys.Ch.ind with
  | of s a ha =>
    refine ⟨(Y X 𝒮 σ (i - 1)).of s a, ?_⟩
    rw [(isMap₂ X 𝒮 σ i).map_of ha]
    simp only [List.map_id, id_eq]
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

theorem comp_zero (σ : Finset ℕ) (i : ℕ) (hi : 1 ≤ i) :
    (Y X 𝒮 σ (i - 1)).map (Y X 𝒮 σ i) id id ∘ₗ (Y X 𝒮 (insert i σ) (i - 1)).map (Y X 𝒮 σ (i - 1)) id id = 0 := by
  refine Sys.hom_ext fun s hs a ha => ?_
  rw [LinearMap.comp_apply, (isMap₁ X 𝒮 σ i).map_of ha]
  simp only [List.map_id, id_eq]
  rw [(isMap₂ X 𝒮 σ i).map_of (mem_sub₁ X 𝒮 hs ha)]
  simp only [List.map_id, id_eq, LinearMap.zero_apply]
  by_cases h : SharesDim s i
  · apply Sys.of_null
    dsimp only [Y]
    rw [if_pos ⟨i, Finset.mem_Icc.2 ⟨hi, le_rfl⟩, h⟩]
    exact Submodule.mem_top
  · rw [eq_zero_of_not X 𝒮 h ha, Sys.of_zero]

abbrev rng (σ : Finset ℕ) (i : ℕ) : Submodule R (Y X 𝒮 σ (i - 1)).Ch :=
  LinearMap.range ((Y X 𝒮 (insert i σ) (i - 1)).map (Y X 𝒮 σ (i - 1)) id id)

def qt (σ : Finset ℕ) (i : ℕ) (s : List (SubspaceFlagVertex K N)) (a : GA K N → W) : (Y X 𝒮 σ (i - 1)).Ch ⧸ rng X 𝒮 σ i :=
  if SharesDim s i then 0 else Submodule.Quotient.mk ((Y X 𝒮 σ (i - 1)).of s a)

theorem isCokernel_flagSystem_quotient (σ : Finset ℕ) (i : ℕ) : (Y X 𝒮 σ i).IsCo (qt X 𝒮 σ i) where
  nil a := by simp [qt]
  lin s := by
    by_cases h : SharesDim s i
    · exact ⟨fun _ _ _ _ => by simp [qt, h], fun _ _ _ => by simp [qt, h]⟩
    · have k := (Y X 𝒮 σ (i - 1)).isCo_of.lin s
      exact ⟨fun a ha b hb => by
          simp only [qt, if_neg h]; rw [k.add a ha b hb, Submodule.Quotient.mk_add],
        fun r a ha => by simp only [qt, if_neg h]; rw [k.smul r a ha, Submodule.Quotient.mk_smul]⟩
  null s a _ hn := by
    unfold qt
    split_ifs with h
    · rfl
    · dsimp only [Y] at hn
      split_ifs at hn with h'
      · obtain ⟨d, hd, hs⟩ := h'
        have hd' : d ∈ Finset.Icc 1 (i - 1) := by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hd
          have : d ≠ i := fun e => h (e ▸ hs)
          exact Finset.mem_Icc.2 ⟨h1, by omega⟩
        have hn' : a ∈ (Y X 𝒮 σ (i - 1)).null s := by
          dsimp only [Y]
          rw [if_pos ⟨d, hd', hs⟩]
          exact Submodule.mem_top
        rw [Sys.of_null hn', Submodule.Quotient.mk_zero]
      · rw [(Submodule.mem_bot R).1 hn, Sys.of_zero, Submodule.Quotient.mk_zero]
  inv γ s a ha hb := by
    have e : SharesDim (s.map ((Y X 𝒮 σ i).act γ)) i ↔ SharesDim s i := sharesDim_smul γ s i
    unfold qt
    by_cases h : SharesDim s i
    · rw [if_pos (e.2 h), if_pos h]
    · rw [if_neg (mt e.1 h), if_neg h]
      exact congrArg Submodule.Quotient.mk ((Y X 𝒮 σ (i - 1)).isCo_of.inv γ s a ha hb)

theorem desc_qt_comp_map_eq_mkQ (σ : Finset ℕ) (i : ℕ) :
    (Y X 𝒮 σ i).desc (qt X 𝒮 σ i) ∘ₗ (Y X 𝒮 σ (i - 1)).map (Y X 𝒮 σ i) id id = (rng X 𝒮 σ i).mkQ := by
  refine Sys.hom_ext fun s hs a ha => ?_
  rw [LinearMap.comp_apply, (isMap₂ X 𝒮 σ i).map_of ha]
  simp only [List.map_id, id_eq]
  rw [(isCokernel_flagSystem_quotient X 𝒮 σ i).desc_of ha, Submodule.mkQ_apply]
  unfold qt
  split_ifs with h
  · symm
    rw [Submodule.Quotient.mk_eq_zero]
    have ha' : a ∈ (Y X 𝒮 (insert i σ) (i - 1)).sub s := by rw [sub_eq X 𝒮 h]; exact ha
    refine LinearMap.mem_range.2 ⟨(Y X 𝒮 (insert i σ) (i - 1)).of s a, ?_⟩
    rw [(isMap₁ X 𝒮 σ i).map_of ha']
    simp only [List.map_id, id_eq]
  · rfl

end
end ArtinAllFieldsProofs.EfAuto.YExactP

open ArtinAllFieldsProofs.EfAuto.YExactP in
theorem ArtinAllFieldsProofs.EfAuto.yExact_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.YExact := by
  intro p N K R W _ _ _ _ _ X 𝒮 σ i _ hi _ _
  refine ⟨isMap₁ X 𝒮 σ i, isMap₂ X 𝒮 σ i, ?_, surj X 𝒮 σ i, ?_⟩
  · exact Function.LeftInverse.injective (g := (ArtinAllFieldsProofs.EfAuto.CohomologyComparison.Y X 𝒮 σ (i - 1)).desc (ret X 𝒮 σ i))
      (fun x => LinearMap.congr_fun (ret_map X 𝒮 σ i) x)
  · apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact LinearMap.mem_ker.2 (LinearMap.congr_fun (comp_zero X 𝒮 σ i hi) z)
    · intro x hx
      have := LinearMap.congr_fun (desc_qt_comp_map_eq_mkQ X 𝒮 σ i) x
      rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero, Submodule.mkQ_apply] at this
      exact (Submodule.Quotient.mk_eq_zero _).1 this.symm
