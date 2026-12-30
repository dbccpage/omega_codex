import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
variable {G : Type} [Group G] (H Gf : Subgroup G) (T : Finset G)
def Tr : Prop := (∀ t ∈ T, t ∈ Gf) ∧ ∀ g ∈ Gf, ∃! t, t ∈ T ∧ t⁻¹ * g ∈ H
variable {H Gf T}
theorem tr_uniq (hT : Tr H Gf T) {t t' : G} (ht : t ∈ T) (ht' : t' ∈ T) (h : t⁻¹ * t' ∈ H) : t = t' := by
  obtain ⟨_, _, hu⟩ := hT.2 t' (hT.1 t' ht')
  have a := hu t ⟨ht, h⟩
  have b := hu t' ⟨ht', by simp [H.one_mem]⟩
  rw [a, b]
def rep (T : Finset G) (H : Subgroup G) (g : G) : G :=
  if h : ∃ t, t ∈ T ∧ t⁻¹ * g ∈ H then h.choose else g
theorem rep_spec (hT : Tr H Gf T) {g : G} (hg : g ∈ Gf) : rep T H g ∈ T ∧ (rep T H g)⁻¹ * g ∈ H := by
  have h : ∃ t, t ∈ T ∧ t⁻¹ * g ∈ H := (hT.2 g hg).exists
  rw [rep, dif_pos h]; exact h.choose_spec
variable (H T) {n : ℕ} (ρ : G → Matrix (Fin n) (Fin n) ℂ)
def ind (g : G) : Matrix (T × Fin n) (T × Fin n) ℂ := fun p q =>
  if (p.1 : G)⁻¹ * g * q.1 ∈ H then ρ ((p.1 : G)⁻¹ * g * q.1) p.2 q.2 else 0
variable {H T ρ}
theorem ind_one (hT : Tr H Gf T) (h1 : ρ 1 = 1) : ind H T ρ 1 = 1 := by
  ext ⟨t, i⟩ ⟨t', j⟩
  simp only [ind, mul_one]
  by_cases h : (t : G)⁻¹ * t' ∈ H
  · have e : t = t' := Subtype.ext (tr_uniq hT t.2 t'.2 h)
    subst e
    simp [h1, Matrix.one_apply]
  · rw [if_neg h, Matrix.one_apply, if_neg]
    intro e; apply h; rw [(Prod.mk.inj e).1]; simp [H.one_mem]
theorem ind_mul (hT : Tr H Gf T) (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) {g₁ g₂ : G} (h₁ : g₁ ∈ Gf) (h₂ : g₂ ∈ Gf) :
    ind H T ρ (g₁ * g₂) = ind H T ρ g₁ * ind H T ρ g₂ := by
  ext ⟨t, i⟩ ⟨t'', k⟩
  have hg : g₂ * t'' ∈ Gf := Gf.mul_mem h₂ (hT.1 _ t''.2)
  obtain ⟨r0, r1⟩ := rep_spec hT hg
  set t₀ : T := ⟨rep T H (g₂ * t''), r0⟩ with ht₀
  have hb : (t₀ : G)⁻¹ * g₂ * t'' ∈ H := by simpa [mul_assoc] using r1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single t₀]
  · simp only [ind]
    by_cases ha : (t : G)⁻¹ * g₁ * t₀ ∈ H
    · have eq : (t : G)⁻¹ * (g₁ * g₂) * t'' = ((t : G)⁻¹ * g₁ * t₀) * ((t₀ : G)⁻¹ * g₂ * t'') := by group
      rw [if_pos (by rw [eq]; exact H.mul_mem ha hb)]
      simp only [if_pos ha, if_pos hb]
      rw [eq, hρ _ ha _ hb, Matrix.mul_apply]
    · have : (t : G)⁻¹ * (g₁ * g₂) * t'' ∉ H := by
        intro hm; apply ha
        have eq : (t : G)⁻¹ * g₁ * t₀ = ((t : G)⁻¹ * (g₁ * g₂) * t'') * ((t₀ : G)⁻¹ * g₂ * t'')⁻¹ := by group
        rw [eq]; exact H.mul_mem hm (H.inv_mem hb)
      simp [this, ha]
  · intro t' _ hne
    apply Finset.sum_eq_zero; intro j _
    simp only [ind]
    have : (t' : G)⁻¹ * g₂ * t'' ∉ H := by
      intro hm; apply hne; apply Subtype.ext
      have u := (hT.2 _ hg).unique (y₁ := (t' : G)) (y₂ := (t₀ : G)) ⟨t'.2, by simpa [mul_assoc] using hm⟩ ⟨r0, r1⟩
      exact u
    simp [this]
  · simp
variable {g : G}
theorem ind_trace : (ind H T ρ g).trace = ∑ t ∈ T, if t⁻¹ * g * t ∈ H then (ρ (t⁻¹ * g * t)).trace else 0 := by
  rw [← Finset.sum_coe_sort T]
  simp only [Matrix.trace, Matrix.diag, ind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp
theorem trace_conj (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (h1 : ρ 1 = 1) {x h : G} (hx : x ∈ H) (hh : h ∈ H) :
    (ρ (h⁻¹ * x * h)).trace = (ρ x).trace := by
  rw [hρ _ (H.mul_mem (H.inv_mem hh) hx) _ hh, hρ _ (H.inv_mem hh) _ hx, Matrix.trace_mul_cycle]
  rw [← hρ _ hh _ (H.inv_mem hh), mul_inv_cancel, h1, one_mul]
theorem sum_indep (hT : Tr H Gf T) {s : Finset G} (hs : Tr H Gf s) (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (h1 : ρ 1 = 1) (g : G) :
    (∑ t ∈ s, if t⁻¹ * g * t ∈ H then (ρ (t⁻¹ * g * t)).trace else 0) =
      ∑ t ∈ T, if t⁻¹ * g * t ∈ H then (ρ (t⁻¹ * g * t)).trace else 0 := by
  refine Finset.sum_nbij' (rep T H) (rep s H) (fun t ht => (rep_spec hT (hs.1 t ht)).1)
    (fun t ht => (rep_spec hs (hT.1 t ht)).1) ?_ ?_ ?_
  · intro t ht
    have a := rep_spec hT (hs.1 t ht)
    have b := rep_spec hs (hT.1 _ a.1)
    symm; apply tr_uniq hs ht b.1
    have : t⁻¹ * rep s H (rep T H t) = (t⁻¹ * rep T H t) * ((rep s H (rep T H t))⁻¹ * rep T H t)⁻¹ := by group
    rw [this]; refine H.mul_mem ?_ (H.inv_mem b.2)
    simpa using H.inv_mem a.2
  · intro t ht
    have a := rep_spec hs (hT.1 t ht)
    have b := rep_spec hT (hs.1 _ a.1)
    symm; apply tr_uniq hT ht b.1
    have : t⁻¹ * rep T H (rep s H t) = (t⁻¹ * rep s H t) * ((rep T H (rep s H t))⁻¹ * rep s H t)⁻¹ := by group
    rw [this]; refine H.mul_mem ?_ (H.inv_mem b.2)
    simpa using H.inv_mem a.2
  · intro t ht
    obtain ⟨_, a⟩ := rep_spec hT (hs.1 t ht)
    set t₀ := rep T H t
    set h := t₀⁻¹ * t
    have ht : t = t₀ * h := by simp [h]
    have e : t⁻¹ * g * t = h⁻¹ * (t₀⁻¹ * g * t₀) * h := by rw [ht]; group
    rw [e]
    by_cases hm : t₀⁻¹ * g * t₀ ∈ H
    · rw [if_pos (H.mul_mem (H.mul_mem (H.inv_mem a) hm) a), if_pos hm, trace_conj hρ h1 hm a]
    · rw [if_neg hm, if_neg]
      intro hm'; apply hm
      have : t₀⁻¹ * g * t₀ = h * (h⁻¹ * (t₀⁻¹ * g * t₀) * h) * h⁻¹ := by group
      rw [this]; exact H.mul_mem (H.mul_mem a hm') (H.inv_mem a)
open Matrix in
theorem ind_inv (hT : Tr H Gf T) (hHG : H ≤ Gf) (hρ : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    (h0 : ∀ z : Fin n → ℂ, (∀ h ∈ H, ρ h *ᵥ z = z) → z = 0)
    (y : T × Fin n → ℂ) (hy : ∀ g ∈ Gf, ind H T ρ g *ᵥ y = y) : y = 0 := by
  funext ⟨t, i⟩
  have key : (fun j => y (t, j)) = 0 := by
    apply h0; intro h hh
    have hg : (t : G) * h * (t : G)⁻¹ ∈ Gf := Gf.mul_mem (Gf.mul_mem (hT.1 _ t.2) (hHG hh)) (Gf.inv_mem (hT.1 _ t.2))
    funext j
    have := congrFun (hy _ hg) (t, j)
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ind]
      have e : (t : G)⁻¹ * ((t : G) * h * (t : G)⁻¹) * t = h := by group
      rw [e, if_pos hh]
    · intro t' _ hne
      apply Finset.sum_eq_zero; intro k _
      simp only [ind]
      have : (t : G)⁻¹ * ((t : G) * h * (t : G)⁻¹) * t' ∉ H := by
        intro hm; apply hne; symm; apply Subtype.ext
        apply tr_uniq hT t.2 t'.2
        have : (t : G)⁻¹ * t' = h⁻¹ * ((t : G)⁻¹ * ((t : G) * h * (t : G)⁻¹) * t') := by group
        rw [this]; exact H.mul_mem (H.inv_mem hh) hm
      simp [this]
    · simp
  simpa using congrFun key i
section top
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem ind_cont (hH : IsOpen (H : Set G)) (hc : ContinuousOn ρ H) : Continuous (ind H T ρ) := by
  have hcl : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen H hH
  refine continuous_pi fun p => continuous_pi fun q => ?_
  set φ : G → G := fun g => (p.1 : G)⁻¹ * g * q.1
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  refine continuous_iff_continuousAt.2 fun g => ?_
  by_cases hg : φ g ∈ H
  · have hU : ∀ᶠ x in nhds g, φ x ∈ H := hφ.continuousAt.preimage_mem_nhds (hH.mem_nhds hg)
    have c1 : ContinuousAt (fun x => ρ (φ x) p.2 q.2) g := by
      have := (hc.continuousAt (hH.mem_nhds hg))
      exact ((continuous_apply q.2).comp (continuous_apply p.2)).continuousAt.comp (this.comp hφ.continuousAt)
    refine c1.congr ?_
    filter_upwards [hU] with x hx
    simp only [ind, φ] at hx ⊢; rw [if_pos hx]
  · have hU : ∀ᶠ x in nhds g, φ x ∉ H := hφ.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hg)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hU] with x hx
    simp only [ind, φ] at hx ⊢; rw [if_neg hx]
end top
end ArtinGaloisProofs.ArtinInductionFamilies
