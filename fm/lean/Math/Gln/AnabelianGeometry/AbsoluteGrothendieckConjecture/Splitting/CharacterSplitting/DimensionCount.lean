import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Annihilator

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open Module Matrix

section
variable {K : Type} [Field K] {R : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def sh_pi (T : ι → Submodule K (Fin R → K)) : Submodule K (ι → Fin R → K) := Submodule.pi Set.univ T

theorem sh_mem_pi (T : ι → Submodule K (Fin R → K)) (x : ι → Fin R → K) : x ∈ sh_pi T ↔ ∀ i, x i ∈ T i := by
  simp [sh_pi, Submodule.mem_pi]

def sh_piEquiv (T : ι → Submodule K (Fin R → K)) : sh_pi T ≃ₗ[K] ((i : ι) → T i) where
  toFun x := fun i => ⟨(x : ι → Fin R → K) i, (sh_mem_pi T _).1 x.2 i⟩
  invFun y := ⟨fun i => y i, (sh_mem_pi T _).2 fun i => (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem sh_finrank_pi (T : ι → Submodule K (Fin R → K)) : finrank K (sh_pi T) = ∑ i, finrank K (T i) := by
  rw [(sh_piEquiv T).finrank_eq, Module.finrank_pi_fintype]

variable {H : Type} [AddCommGroup H] [Module K H]

theorem sh_img (Φ : (ι → Fin R → K) →ₗ[K] H) (D T : ι → Submodule K (Fin R → K)) (hDT : ∀ i, D i ≤ T i)
    (hker : ∀ x ∈ sh_pi T, Φ x = 0 ↔ x ∈ sh_pi D) :
    finrank K ((sh_pi T).map Φ) + ∑ i, finrank K (D i) = ∑ i, finrank K (T i) := by
  have hle : sh_pi D ≤ sh_pi T := fun x hx => (sh_mem_pi T x).2 fun i => hDT i ((sh_mem_pi D x).1 hx i)
  have h1 := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict (sh_pi T))
  rw [LinearMap.range_domRestrict] at h1
  have hk : LinearMap.ker (Φ.domRestrict (sh_pi T)) = (sh_pi D).comap (sh_pi T).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap, Submodule.subtype_apply]
    exact hker x hx
  rw [hk, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, sh_finrank_pi, sh_finrank_pi] at h1
  exact h1

open Classical in
theorem sh_count (Φ : (ι → Fin R → K) →ₗ[K] H) (Q Rd : Submodule K H)
    (J P : ι → Submodule K (Fin R → K)) (ρ d : ι → Fin R → K) (e : ι ≃ ι)
    (hρJ : ∀ i, ρ i ∈ J i) (hP : ∀ i, finrank K (P i) + finrank K (J (e i)) = R)
    (hdJ : ∀ i, d i ∈ sh_ann (J i ⊔ P i)) (hρd : ∀ i, ρ i = 0 ↔ d i = 0)
    (honto : ∀ φ : H, ∃ x ∈ sh_pi (fun i => sh_ann (K ∙ ρ i)), Φ x = φ)
    (hker : ∀ x ∈ sh_pi (fun i => sh_ann (K ∙ ρ i)), Φ x = 0 ↔ x ∈ sh_pi (fun i => K ∙ d i))
    (hQ : ∀ x ∈ sh_pi (fun i => sh_ann (K ∙ ρ i)), Φ x ∈ Q ↔ x ∈ sh_pi (fun i => sh_ann (J i)))
    (hRd : ∀ x ∈ sh_pi (fun i => sh_ann (K ∙ ρ i)), Φ x ∈ Rd ↔ x ∈ sh_pi (fun i => sh_ann (J i ⊔ P i))) :
    finrank K H - finrank K Q - finrank K Rd = ∑ i, (finrank K (J i) - finrank K (J i ⊓ P i : Submodule K (Fin R → K))) ∧
    finrank K Rd + (Finset.univ.filter fun i => d i ≠ 0).card = ∑ i, finrank K (J i ⊓ P i : Submodule K (Fin R → K)) := by
  set X : ι → Submodule K (Fin R → K) := fun i => sh_ann (K ∙ ρ i) with hXdef
  have hdX : ∀ i, (K ∙ d i) ≤ X i := by
    intro i
    rw [Submodule.span_singleton_le_iff_mem, hXdef, sh_mem_ann]
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := (sh_mem_ann _ _).1 (hdJ i) (ρ i) (Submodule.mem_sup_left (hρJ i))
    rw [dotProduct_smul, this, smul_zero]
  have hdQ : ∀ i, (K ∙ d i) ≤ sh_ann (J i) := by
    intro i
    rw [Submodule.span_singleton_le_iff_mem]
    exact sh_ann_anti le_sup_left (hdJ i)
  have hdY : ∀ i, (K ∙ d i) ≤ sh_ann (J i ⊔ P i) := by
    intro i
    rw [Submodule.span_singleton_le_iff_mem]
    exact hdJ i
  have hQX : ∀ i, sh_ann (J i) ≤ X i := fun i =>
    sh_ann_anti ((Submodule.span_singleton_le_iff_mem _ _).2 (hρJ i))
  have hYX : ∀ i, sh_ann (J i ⊔ P i) ≤ X i := fun i => (sh_ann_anti le_sup_left).trans (hQX i)
  have hsub : ∀ T : ι → Submodule K (Fin R → K), (∀ i, T i ≤ X i) → ∀ x ∈ sh_pi T, x ∈ sh_pi X :=
    fun T hT x hx => (sh_mem_pi X x).2 fun i => hT i ((sh_mem_pi T x).1 hx i)
  have iX := sh_img Φ (fun i => K ∙ d i) X hdX hker
  have iQ := sh_img Φ (fun i => K ∙ d i) (fun i => sh_ann (J i)) hdQ
    (fun x hx => hker x (hsub _ hQX x hx))
  have iY := sh_img Φ (fun i => K ∙ d i) (fun i => sh_ann (J i ⊔ P i)) hdY
    (fun x hx => hker x (hsub _ hYX x hx))
  have mX : (sh_pi X).map Φ = ⊤ := by
    refine eq_top_iff.2 fun φ _ => ?_
    obtain ⟨x, hx, rfl⟩ := honto φ
    exact Submodule.mem_map_of_mem hx
  have mQ : (sh_pi fun i => sh_ann (J i)).map Φ = Q := by
    ext φ
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hQ x (hsub _ hQX x hx)).2 hx
    · intro hφ
      obtain ⟨x, hx, rfl⟩ := honto φ
      exact Submodule.mem_map_of_mem ((hQ x hx).1 hφ)
  have mY : (sh_pi fun i => sh_ann (J i ⊔ P i)).map Φ = Rd := by
    ext φ
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hRd x (hsub _ hYX x hx)).2 hx
    · intro hφ
      obtain ⟨x, hx, rfl⟩ := honto φ
      exact Submodule.mem_map_of_mem ((hRd x hx).1 hφ)
  rw [mX, finrank_top] at iX
  rw [mQ] at iQ
  rw [mY] at iY
  have eX : ∀ i, finrank K (X i) + finrank K (K ∙ ρ i) = R := fun i => sh_finrank_ann _
  have eQ : ∀ i, finrank K (sh_ann (J i)) + finrank K (J i) = R := fun i => sh_finrank_ann _
  have eY : ∀ i, finrank K (sh_ann (J i ⊔ P i)) + finrank K (J i ⊔ P i : Submodule K (Fin R → K)) = R :=
    fun i => sh_finrank_ann _
  have eS : ∀ i, finrank K (J i ⊔ P i : Submodule K (Fin R → K)) + finrank K (J i ⊓ P i : Submodule K (Fin R → K)) =
      finrank K (J i) + finrank K (P i) := fun i => Submodule.finrank_sup_add_finrank_inf_eq _ _
  have eρ : ∀ i, finrank K (K ∙ ρ i) = finrank K (K ∙ d i) := by
    intro i
    by_cases h : ρ i = 0
    · rw [h, (hρd i).1 h, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]
    · have h' : d i ≠ 0 := fun h0 => h ((hρd i).2 h0)
      rw [finrank_span_singleton h, finrank_span_singleton h']
  have eδ : ∀ i, finrank K (K ∙ d i) = if d i ≠ 0 then 1 else 0 := by
    intro i
    by_cases h : d i = 0
    · simp [h]
    · simp [h, finrank_span_singleton h]
  have ec : ∀ i, finrank K (J i ⊓ P i : Submodule K (Fin R → K)) ≤ finrank K (J i) :=
    fun i => Submodule.finrank_mono inf_le_left
  have hcard : (Finset.univ.filter fun i => d i ≠ 0).card = ∑ i, finrank K (K ∙ d i) := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => (eδ i).symm
  have hE : ∑ i, finrank K (J (e i)) = ∑ i, finrank K (J i) := Equiv.sum_comp e (fun i => finrank K (J i))
  have sX := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => eX i)
  have sQ := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => eQ i)
  have sY := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => eY i)
  have sS := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => eS i)
  have sP := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hP i)
  have sρ := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => eρ i)
  simp only [Finset.sum_add_distrib] at sX sQ sY sS sP
  rw [Finset.sum_tsub_distrib _ (fun i _ => ec i), hcard]
  omega
end

end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
