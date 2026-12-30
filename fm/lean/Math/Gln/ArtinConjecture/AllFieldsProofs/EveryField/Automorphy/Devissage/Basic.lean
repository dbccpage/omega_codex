import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Ch.Cut ArtinAllFieldsProofs.EfAuto.CohomologyComparison

section
variable {p N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W]

omit [NumberField K] in
theorem YBasicP_anti {s t : List (SubspaceFlagVertex K N)} (l : t ⊆ s) {d : ℕ} (h : SharesDim s d) : SharesDim t d :=
  let ⟨F, hF, hs⟩ := h; ⟨F, hF, shares_anti l hs⟩

omit [NumberField K] in
theorem YBasicP_smul (s : List (SubspaceFlagVertex K N)) (γ : GeneralLinearOver K N) (d : ℕ) :
    SharesDim (s.map (γ • ·)) d ↔ SharesDim s d := by
  constructor
  · rintro ⟨F, hF, hs⟩
    refine ⟨pre γ F, ?_, shares_smul'.1 hs⟩
    have e := rk_pre (F := F) (γ := γ)
    unfold rk at e
    rw [e, hF]
  · rintro ⟨F, hF, hs⟩
    refine ⟨(pre γ).symm F, ?_, shares_smul'.2 (by rw [OrderIso.apply_symm_apply]; exact hs)⟩
    have e := rk_pre (F := (pre γ).symm F) (γ := γ)
    rw [OrderIso.apply_symm_apply] at e
    unfold rk at e
    rw [← e, hF]

theorem YBasicP_proper (s : List (SubspaceFlagVertex K N)) :
    (∃ F : CoordSubspace K N, Shares s F ∧ F ≠ ⊥ ∧ F ≠ ⊤) ↔ ∃ d ∈ Finset.Icc 1 (N - 1), SharesDim s d := by
  constructor
  · rintro ⟨F, hs, h0, h1⟩
    refine ⟨Module.finrank K F, ?_, F, rfl, hs⟩
    have a : Module.finrank K F ≠ 0 := fun e => h0 (Submodule.finrank_eq_zero.1 e)
    have b := Submodule.finrank_lt h1
    rw [Module.finrank_fin_fun] at b
    rw [Finset.mem_Icc]
    omega
  · rintro ⟨d, hd, F, hF, hs⟩
    rw [Finset.mem_Icc] at hd
    refine ⟨F, hs, ?_, ?_⟩
    · rintro rfl
      simp at hF
      omega
    · rintro rfl
      rw [finrank_top, Module.finrank_fin_fun] at hF
      omega

theorem YBasicP_null (X : Side p K) (s : List (SubspaceFlagVertex K N)) :
    vanish R W (X.alive ∅ s) = if ∃ d ∈ Finset.Icc 1 (N - 1), SharesDim s d then ⊤ else ⊥ := by
  rw [← YBasicP_proper]
  split_ifs with h
  · obtain ⟨F, hs, h0, h1⟩ := h
    have e : X.alive ∅ s = ∅ := by
      ext a
      refine ⟨fun ha => ?_, fun ha => by simp at ha⟩
      have ha' : ∀ F, Shares s F → X.Allows ∅ F a := ha
      rcases ha' F hs with c | c | c
      · exact (h0 c).elim
      · exact (h1 c).elim
      · simp at c
    rw [e]
    ext f
    simp [vanish]
  · have e : X.alive ∅ s = Set.univ := by
      ext a
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      show ∀ F, Shares s F → X.Allows ∅ F a
      intro F hs
      by_cases h0 : F = ⊥
      · exact Or.inl h0
      by_cases h1 : F = ⊤
      · exact Or.inr (Or.inl h1)
      exact (h ⟨F, hs, h0, h1⟩).elim
    rw [e]
    ext f
    simp [vanish, funext_iff]

theorem YBasicP_eta {Γ I A : Type} [AddCommGroup A] [Module R A] (Φ : Sys R Γ I A) (f g : List I → Submodule R A)
    (hf : f = Φ.sub) (hg : g = Φ.null) : (⟨Φ.act, Φ.ρ, f, g⟩ : Sys R Γ I A) = Φ := by
  subst hf hg
  rfl

theorem YBasicP_top (X : Side p K) (𝒮 : Submodule R (GA K N → W)) : Y X 𝒮 ∅ (N - 1) = X.sys 𝒮 ∅ := by
  unfold Y
  exact YBasicP_eta (X.sys 𝒮 ∅) _ _ (funext fun s => by simp) (funext fun s => by simp only [Side.sys_null, YBasicP_null])

theorem YBasicP_valid (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (hV : (X.sys 𝒮 ∅).Valid) (σ : Finset ℕ)
    (i : ℕ) : (Y X 𝒮 σ i).Valid := by
  have hact : ∀ γ : GeneralLinearOver K N, (Y X 𝒮 σ i).act γ = (γ • ·) := fun γ => funext fun v => Side.sys_act X 𝒮 ∅ γ v
  have hmap : ∀ (γ : GeneralLinearOver K N) (s : List (SubspaceFlagVertex K N)) (d : ℕ),
      SharesDim (s.map ((Y X 𝒮 σ i).act γ)) d ↔ SharesDim s d := by
    intro γ s d
    rw [hact γ]
    exact YBasicP_smul s γ d
  have hz : ∀ γ : GeneralLinearOver K N, (Y X 𝒮 σ i).ρ γ 0 = 0 := fun γ => (hV.lin γ).map_zero
  refine ⟨hV.act_one, hV.act_mul, hV.free, hV.lin, hV.ρ_one, hV.ρ_mul, ?_, ?_, ?_, ?_⟩
  · intro t s _ hts
    show (if ∀ d ∈ σ, SharesDim s d then 𝒮 else ⊥) ≤ (if ∀ d ∈ σ, SharesDim t d then 𝒮 else ⊥)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (fun d hd => YBasicP_anti hts (h1 d hd)) h2
    · exact bot_le
    · exact bot_le
  · intro t s _ hts
    show (if ∃ d ∈ Finset.Icc 1 i, SharesDim s d then ⊤ else ⊥) ≤
      (if ∃ d ∈ Finset.Icc 1 i, SharesDim t d then ⊤ else ⊥)
    split_ifs with h1 h2
    · exact le_rfl
    · obtain ⟨d, hd, hs⟩ := h1
      exact absurd ⟨d, hd, YBasicP_anti hts hs⟩ h2
    · exact bot_le
    · exact bot_le
  · intro γ s a ha
    change a ∈ (if ∀ d ∈ σ, SharesDim s d then 𝒮 else ⊥) at ha
    show (Y X 𝒮 σ i).ρ γ a ∈ (if ∀ d ∈ σ, SharesDim (s.map ((Y X 𝒮 σ i).act γ)) d then 𝒮 else ⊥)
    simp only [hmap]
    split_ifs at ha ⊢ with h1
    · exact hV.sub_act γ s a ha
    · rw [Submodule.mem_bot] at ha ⊢
      subst ha
      exact hz γ
  · intro γ s a hn
    change a ∈ (if ∃ d ∈ Finset.Icc 1 i, SharesDim s d then ⊤ else ⊥) at hn
    show (Y X 𝒮 σ i).ρ γ a ∈
      (if ∃ d ∈ Finset.Icc 1 i, SharesDim (s.map ((Y X 𝒮 σ i).act γ)) d then ⊤ else ⊥)
    simp only [hmap]
    split_ifs at hn ⊢ with h1
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at hn ⊢
      subst hn
      exact hz γ

theorem coefficientStable_flagSystem (X : Side p K) (𝒮 : Submodule R (GA K N → W)) (hV : (X.sys 𝒮 ∅).Valid) {ι : Type}
    (h : ι → (GA K N → W) → (GA K N → W)) (hH : HStable (X.sys 𝒮 ∅) h) (σ : Finset ℕ) (i : ℕ) :
    HStable (Y X 𝒮 σ i) h := by
  intro j
  have H := hH j
  have h0 : ∀ s : List (SubspaceFlagVertex K N), s ≠ [] → h j 0 = 0 := by
    intro s hs
    have e := (H.lin s hs).add 0 𝒮.zero_mem 0 𝒮.zero_mem
    simpa using e
  have hz : ∀ γ : GeneralLinearOver K N, (Y X 𝒮 σ i).ρ γ 0 = 0 := fun γ => (hV.lin γ).map_zero
  refine ⟨fun γ v => rfl, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases c : ∀ d ∈ σ, SharesDim s d
    · have e : (Y X 𝒮 σ i).sub s = 𝒮 := if_pos c
      rw [e]
      exact H.lin s hs
    · have e : (Y X 𝒮 σ i).sub s = ⊥ := if_neg c
      rw [e]
      refine ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩
      · rw [Submodule.mem_bot] at ha hb
        subst ha hb
        simp [h0 s hs]
      · rw [Submodule.mem_bot] at ha
        subst ha
        simp [h0 s hs]
  · intro γ s hs a ha
    by_cases c : ∀ d ∈ σ, SharesDim s d
    · have e : (Y X 𝒮 σ i).sub s = 𝒮 := if_pos c
      rw [e] at ha
      exact H.eqv γ s hs a ha
    · have e : (Y X 𝒮 σ i).sub s = ⊥ := if_neg c
      rw [e, Submodule.mem_bot] at ha
      subst ha
      rw [hz γ, h0 s hs]
      exact (hz γ).symm
  · intro s hs a ha
    rw [List.map_id]
    by_cases c : ∀ d ∈ σ, SharesDim s d
    · have e : (Y X 𝒮 σ i).sub s = 𝒮 := if_pos c
      rw [e] at ha ⊢
      exact H.sub s hs a ha
    · have e : (Y X 𝒮 σ i).sub s = ⊥ := if_neg c
      rw [e, Submodule.mem_bot] at ha ⊢
      subst ha
      exact h0 s hs
  · intro s hs a _ hn
    rw [List.map_id]
    by_cases c : ∃ d ∈ Finset.Icc 1 i, SharesDim s d
    · have e : (Y X 𝒮 σ i).null s = ⊤ := if_pos c
      rw [e]
      exact Submodule.mem_top
    · have e : (Y X 𝒮 σ i).null s = ⊥ := if_neg c
      rw [e, Submodule.mem_bot] at hn ⊢
      subst hn
      exact h0 s hs

end

theorem yBasic_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.YBasic := by
  intro p N K R W _ _ _ _ _ X 𝒮 ι h hV hH
  exact ⟨YBasicP_top X 𝒮, fun σ i => ⟨YBasicP_valid X 𝒮 hV σ i, coefficientStable_flagSystem X 𝒮 hV h hH σ i⟩⟩

end ArtinAllFieldsProofs.EfAuto
