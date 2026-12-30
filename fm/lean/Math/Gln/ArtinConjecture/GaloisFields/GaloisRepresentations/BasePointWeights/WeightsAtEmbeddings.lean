import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.PlacesOfEmbeddings

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights IsCMSubfield UnrIn I1 I2 I3 I4 I5 I6 I7 I8)
open ArtinGaloisProofs.InducedHodgeTateWeightStep ArtinGaloisProofs.InducedRepresentationBreaks
noncomputable section
namespace ArtinGaloisProofs.VertexLabelsAndWeights

section wts
variable {p : ℕ} [Fact p.Prime]

def gA (b : ℕ) (a : Fin p) : ℤ := (a.val : ℤ) - b
def reflectedWeightShifted (b : ℕ) (a : Fin p) : ℤ := if a.val = 0 then -(b : ℤ) else (b : ℤ) + 1 - a.val
def reflectedWeight (b : ℕ) (a : Fin p) : ℤ := (b : ℤ) - a.val

theorem map_icc {b : ℕ} (hb : p = 2 * b + 1) (g : Fin p → ℤ) (hg : Function.Injective g)
    (hr : ∀ a, -(b : ℤ) ≤ g a ∧ g a ≤ b) : Finset.univ.val.map g = (Finset.Icc (-(b : ℤ)) b).val := by
  have e : Finset.univ.map ⟨g, hg⟩ = Finset.Icc (-(b : ℤ)) b := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_Icc.2 (hr a)
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Int.card_Icc]; omega
  rw [← e, Finset.map_val]; rfl

theorem map_mul_eq_stepWeights {b κ : ℕ} (hb : p = 2 * b + 1) (g : Fin p → ℤ) (hg : Function.Injective g)
    (hr : ∀ a, -(b : ℤ) ≤ g a ∧ g a ≤ b) : Finset.univ.val.map (fun a => g a * κ) = stepWeights b κ := by
  unfold stepWeights
  rw [← map_icc hb g hg hr, Multiset.map_map]; rfl

theorem map_perm {π : Fin p → Fin p} (hπ : Function.Injective π) (f : Fin p → ℤ) :
    Finset.univ.val.map (fun a => f (π a)) = Finset.univ.val.map f := by
  have e := Finset.map_univ_equiv (Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ))
  conv_rhs => rw [← e]
  rw [Finset.map_val, Multiset.map_map]; rfl

theorem weight_injective₂ (b : ℕ) : Function.Injective (gA (p := p) b) := fun a a' h => Fin.ext (by unfold gA at h; omega)
theorem reflectedWeight_injective (b : ℕ) : Function.Injective (reflectedWeight (p := p) b) := fun a a' h => Fin.ext (by unfold reflectedWeight at h; omega)
theorem reflectedWeightShifted_injective {b : ℕ} (hb : p = 2 * b + 1) : Function.Injective (reflectedWeightShifted (p := p) b) := fun a a' h => by
  have := a.isLt; have := a'.isLt
  apply Fin.ext; unfold reflectedWeightShifted at h; split_ifs at h <;> omega
theorem neg_le_gA_and_gA_le {b : ℕ} (hb : p = 2 * b + 1) (a : Fin p) : -(b : ℤ) ≤ gA b a ∧ gA b a ≤ b := by
  have := a.isLt; unfold gA; omega
theorem reflectedWeight_bounds {b : ℕ} (hb : p = 2 * b + 1) (a : Fin p) : -(b : ℤ) ≤ reflectedWeight b a ∧ reflectedWeight b a ≤ b := by
  have := a.isLt; unfold reflectedWeight; omega
theorem reflectedWeightShifted_bounds {b : ℕ} (hb : p = 2 * b + 1) (a : Fin p) : -(b : ℤ) ≤ reflectedWeightShifted b a ∧ reflectedWeightShifted b a ≤ b := by
  have := a.isLt; unfold reflectedWeightShifted; split_ifs <;> omega

end wts

section main
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5}

theorem kk_le_kM_subfield (d7 : I7 d6) : d7.kk ≤ d7.frakKCompositumM := le_sup_left
theorem baseField_le_extensionField (d7 : I7 d6) : d2.k ≤ d7.kk := le_sup_left

def base (d7 : I7 d6) (U : Ideal (𝓞 d7.kk)) : Qb →+* Ql p :=
  if h : ∃ β : Qb →+* Ql p, (prI β).under (𝓞 d7.kk) = U then h.choose else d3.j

theorem base_spec (d7 : I7 d6) (σ : Qb →+* Ql p) :
    (prI (base d7 ((prI σ).under (𝓞 d7.kk)))).under (𝓞 d7.kk) = (prI σ).under (𝓞 d7.kk) := by
  have ex : ∃ β : Qb →+* Ql p, (prI β).under (𝓞 d7.kk) = (prI σ).under (𝓞 d7.kk) := ⟨σ, rfl⟩
  unfold base; rw [dif_pos ex]; exact ex.choose_spec

def vx (d7 : I7 d6) (σ : Qb →+* Ql p) : Ideal (𝓞 d7.frakKCompositumM) := (prI σ).under (𝓞 d7.frakKCompositumM)

def lab (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (V : Ideal (𝓞 d7.frakKCompositumM)) (U : Ideal (𝓞 d7.kk)) : Fin p :=
  if h : ∃ a, V = vx d7 ((base d7 U).comp (s a : Qb →+* Qb)) then h.choose else ⟨0, (Fact.out : p.Prime).pos⟩

def br (d7 : I7 d6) (U : Ideal (𝓞 d7.kk)) (σ : Qb →+* Ql p) : Prop := ∀ y : d7.kk, σ (y : Qb) = base d7 U (y : Qb)

def Phi (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (V : Ideal (𝓞 d7.frakKCompositumM)) (U : Ideal (𝓞 d7.kk)) (K0 : Ideal (𝓞 d2.k))
    (c : Prop) : ℤ :=
  if K0 = d3.v0.under (𝓞 d2.k) then (if c then gA d3.b (lab d7 s V U) else reflectedWeightShifted d3.b (lab d7 s V U)) * d4.κ
  else if K0 = d3.v1.under (𝓞 d2.k) then (if c then gA d3.b (lab d7 s V U) else reflectedWeight d3.b (lab d7 s V U)) * d4.κ
  else 0

def wt (d7 : I7 d6) (s : Fin p → AbsGaloisRat) (σ : Qb →+* Ql p) : ℤ :=
  Phi d7 s (vx d7 σ) ((prI σ).under (𝓞 d7.kk)) ((prI σ).under (𝓞 d2.k)) (br d7 ((prI σ).under (𝓞 d7.kk)) σ)

theorem wt_congr (d7 : I7 d6) (s : Fin p → AbsGaloisRat) {σ σ' : Qb →+* Ql p} (h : ∀ x ∈ d7.frakKCompositumM, σ x = σ' x) :
    wt d7 s σ = wt d7 s σ' := by
  have h1 : (prI σ).under (𝓞 d7.frakKCompositumM) = (prI σ').under (𝓞 d7.frakKCompositumM) := under_agree h
  have h2 : (prI σ).under (𝓞 d7.kk) = (prI σ').under (𝓞 d7.kk) := samePl_mono (kk_le_kM_subfield d7) h1
  have h3 : (prI σ).under (𝓞 d2.k) = (prI σ').under (𝓞 d2.k) :=
    samePl_mono ((baseField_le_extensionField d7).trans (kk_le_kM_subfield d7)) h1
  have h4 : br d7 ((prI σ').under (𝓞 d7.kk)) σ = br d7 ((prI σ').under (𝓞 d7.kk)) σ' :=
    propext (forall_congr' fun y => by rw [h _ (kk_le_kM_subfield d7 y.2)])
  unfold wt vx; rw [h1, h2, h3, h4]

variable {d7 : I7 d6} {s : Fin p → AbsGaloisRat}

theorem eq_of_vx_comp_eq (cos : Cosets d7.kk d7.frakKCompositumM s) (ρ : Qb →+* Ql p) {a a' : Fin p}
    (h : vx d7 (ρ.comp (s a : Qb →+* Qb)) = vx d7 (ρ.comp (s a' : Qb →+* Qb))) : a = a' := by
  haveI := finiteDimensional_compositum d7
  have o := over_inducedPrime (ρ.comp (s a : Qb →+* Qb))
  have o' := over_inducedPrime (ρ.comp (s a' : Qb →+* Qb))
  unfold vx at h
  rw [inducedPrime_comp] at h o
  rw [inducedPrime_comp] at h o'
  haveI := o.1.isPrime; haveI := o'.1.isPrime
  obtain ⟨k, hk, e⟩ := trans_F d7.frakKCompositumM _ _ h
  have hkk : k ∈ Gal d7.kk := gal_le (kk_le_kM_subfield d7) hk
  have hn : (s a)⁻¹ * s a' * k ∈ DecompositionGroupAt ((s a)⁻¹ • prI ρ) := by
    change ((s a)⁻¹ * s a' * k) • ((s a)⁻¹ • prI ρ) = (s a)⁻¹ • prI ρ
    rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  have hn2 : (s a)⁻¹ * s a' * k ∈ Gal d7.kk := mul_mem (mul_mem (inv_mem (cos.1 a)) (cos.1 a')) hkk
  have hm := mem_gal_compositum_of_mem_decomposition d7 o hn hn2
  apply cos.2.1 a a'
  have e2 : (s a)⁻¹ * s a' = ((s a)⁻¹ * s a' * k) * k⁻¹ := by group
  rw [e2]; exact mul_mem hm (inv_mem hk)

theorem exists_vx_comp_eq_vx_base_comp (cos : Cosets d7.kk d7.frakKCompositumM s) (τ : Qb →+* Ql p) (a' : Fin p) :
    ∃ a, vx d7 (τ.comp (s a' : Qb →+* Qb)) =
      vx d7 ((base d7 ((prI τ).under (𝓞 d7.kk))).comp (s a : Qb →+* Qb)) := by
  haveI := finiteDimensional_extensionField d7
  have hβ := base_spec d7 τ
  haveI := (over_inducedPrime (base d7 ((prI τ).under (𝓞 d7.kk)))).1.isPrime
  haveI := (over_inducedPrime τ).1.isPrime
  obtain ⟨h, hh, e⟩ := trans_F d7.kk _ _ hβ
  obtain ⟨a, ha⟩ := cos.2.2 (h⁻¹ * s a') (mul_mem (inv_mem hh) (cos.1 a'))
  refine ⟨a, ?_⟩
  unfold vx; rw [inducedPrime_comp, inducedPrime_comp]
  conv_lhs => rw [e]
  have e2 : (s a')⁻¹ • h • prI (base d7 ((prI τ).under (𝓞 d7.kk))) =
      ((s a)⁻¹ * (h⁻¹ * s a'))⁻¹ • (s a)⁻¹ • prI (base d7 ((prI τ).under (𝓞 d7.kk))) := by
    simp only [smul_smul]; congr 1; group
  rw [e2]; exact same_smul (inv_mem ha) _

theorem label_eq_of_vertex_eq (cos : Cosets d7.kk d7.frakKCompositumM s) {V : Ideal (𝓞 d7.frakKCompositumM)} {U : Ideal (𝓞 d7.kk)} {a : Fin p}
    (h : V = vx d7 ((base d7 U).comp (s a : Qb →+* Qb))) : lab d7 s V U = a := by
  have ex : ∃ a, V = vx d7 ((base d7 U).comp (s a : Qb →+* Qb)) := ⟨a, h⟩
  unfold lab; rw [dif_pos ex]
  exact eq_of_vx_comp_eq cos _ (ex.choose_spec.symm.trans h)

theorem vx_comp_eq_vx_base_comp_lab (cos : Cosets d7.kk d7.frakKCompositumM s) (τ : Qb →+* Ql p) (a' : Fin p) :
    vx d7 (τ.comp (s a' : Qb →+* Qb)) = vx d7 ((base d7 ((prI τ).under (𝓞 d7.kk))).comp
      (s (lab d7 s (vx d7 (τ.comp (s a' : Qb →+* Qb))) ((prI τ).under (𝓞 d7.kk))) : Qb →+* Qb)) := by
  obtain ⟨a, ha⟩ := exists_vx_comp_eq_vx_base_comp cos τ a'
  rw [label_eq_of_vertex_eq cos ha]; exact ha

theorem label_vertex_injective (cos : Cosets d7.kk d7.frakKCompositumM s) (τ : Qb →+* Ql p) :
    Function.Injective fun a => lab d7 s (vx d7 (τ.comp (s a : Qb →+* Qb))) ((prI τ).under (𝓞 d7.kk)) :=
  fun a a' h => eq_of_vx_comp_eq cos τ ((vx_comp_eq_vx_base_comp_lab cos τ a).trans ((congrArg (fun b =>
    vx d7 ((base d7 ((prI τ).under (𝓞 d7.kk))).comp (s b : Qb →+* Qb))) h).trans (vx_comp_eq_vx_base_comp_lab cos τ a').symm))

theorem wt_comp (cos : Cosets d7.kk d7.frakKCompositumM s) (τ : Qb →+* Ql p) (a : Fin p) :
    wt d7 s (τ.comp (s a : Qb →+* Qb)) = Phi d7 s (vx d7 (τ.comp (s a : Qb →+* Qb)))
      ((prI τ).under (𝓞 d7.kk)) ((prI τ).under (𝓞 d2.k)) (br d7 ((prI τ).under (𝓞 d7.kk)) τ) := by
  have g1 : s a ∈ Gal d7.kk := cos.1 a
  have e1 : (prI (τ.comp (s a : Qb →+* Qb))).under (𝓞 d7.kk) = (prI τ).under (𝓞 d7.kk) := by
    rw [inducedPrime_comp]; exact same_smul (inv_mem g1) _
  have e2 : (prI (τ.comp (s a : Qb →+* Qb))).under (𝓞 d2.k) = (prI τ).under (𝓞 d2.k) := by
    rw [inducedPrime_comp]; exact same_smul (inv_mem (gal_le (baseField_le_extensionField d7) g1)) _
  have e3 : br d7 ((prI τ).under (𝓞 d7.kk)) (τ.comp (s a : Qb →+* Qb)) = br d7 ((prI τ).under (𝓞 d7.kk)) τ :=
    propext (forall_congr' fun y => by
      rw [show (τ.comp (s a : Qb →+* Qb)) (y : Qb) = τ (s a y) from rfl, gal_iff.1 g1 _ y.2])
  unfold wt; rw [e1, e2, e3]

end main
end ArtinGaloisProofs.VertexLabelsAndWeights
