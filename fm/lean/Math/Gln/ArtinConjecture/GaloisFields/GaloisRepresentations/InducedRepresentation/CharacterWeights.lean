import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.CosetsAndCocycle
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le trans_F same_smul)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1}

theorem coe_mul_comp (g h : AbsGaloisRat) : ((g * h : AbsGaloisRat) : Qb →+* Qb) = (g : Qb →+* Qb).comp (h : Qb →+* Qb) :=
  RingHom.ext fun _ => rfl

theorem comp_inj (j : Qb →+* Ql p) {g g' : AbsGaloisRat} (e : j.comp (g : Qb →+* Qb) = j.comp (g' : Qb →+* Qb)) : g = g' :=
  AlgEquiv.ext fun x => j.injective (RingHom.congr_fun e x)

theorem map_perm {π : Fin p → Fin p} (hπ : Function.Injective π) (f : Fin p → ℤ) :
    (Finset.univ.val.map fun b => f (π b)) = Finset.univ.val.map f := by
  let e := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ)
  have h1 : (Finset.univ.val.map fun b => f (π b)) = (Finset.univ.map e.toEmbedding).val.map f := by
    rw [Finset.map_val, Multiset.map_map]; rfl
  rw [h1, Finset.univ_map_equiv_to_embedding]

section weights
variable (S : InductionData p d2) (d3 : I3 p d1 d2) (κ : ℕ)

def W0 (a : Fin p) : ℤ := (((a : ℕ) : ℤ) - d3.b) * κ

theorem W0_lt_iff_lt {κ : ℕ} (hκ : 0 < κ) {a b : Fin p} : W0 d3 κ a < W0 d3 κ b ↔ (a : ℕ) < b := by
  unfold W0
  rw [mul_lt_mul_iff_of_pos_right (by exact_mod_cast hκ)]
  omega

theorem map_W0_eq_stepWeights : (Finset.univ.val.map (W0 d3 κ)) = stepWeights d3.b κ := by
  have hb := d3.hb
  have e : (Finset.univ.val.map fun a : Fin p => ((a : ℕ) : ℤ) - d3.b) = (Finset.Icc (-(d3.b : ℤ)) d3.b).val := by
    refine Multiset.Nodup.ext ?_ (Finset.Icc _ _).nodup |>.2 fun x => ?_
    · refine Finset.univ.nodup.map fun a a' h => Fin.ext ?_
      have h2 : ((a : ℕ) : ℤ) - d3.b = ((a' : ℕ) : ℤ) - d3.b := h
      omega
    · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨a, rfl⟩; have := a.isLt; omega
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(x + d3.b).toNat, by omega⟩, ?_⟩
        simp only
        omega
  unfold stepWeights W0
  rw [← e, Multiset.map_map]; rfl

def R (g₀ : AbsGaloisRat) (v : Ideal Zb) (g : AbsGaloisRat) (a : Fin p) : Prop := ∃ d ∈ DecompositionGroupAt v, ∃ h ∈ Gal S.InducingField, g = g₀ * d * S.s a * h

variable {S d3}

theorem R_uniq (d3 : I3 p d1 d2) {g₀ : AbsGaloisRat} {v : Ideal Zb} (hv : Over p v) {g : AbsGaloisRat} {a a' : Fin p}
    (h1 : R S g₀ v g a) (h2 : R S g₀ v g a') : a = a' := by
  obtain ⟨d, hd, h, hh, rfl⟩ := h1
  obtain ⟨d', hd', h', hh', e⟩ := h2
  have E : d'⁻¹ * d = S.s a' * h' * h⁻¹ * (S.s a)⁻¹ := by
    calc d'⁻¹ * d = d'⁻¹ * g₀⁻¹ * (g₀ * d * S.s a * h) * h⁻¹ * (S.s a)⁻¹ := by group
      _ = d'⁻¹ * g₀⁻¹ * (g₀ * d' * S.s a' * h') * h⁻¹ * (S.s a)⁻¹ := by rw [e]
      _ = S.s a' * h' * h⁻¹ * (S.s a)⁻¹ := by group
  have hk : d'⁻¹ * d ∈ Gal d2.k := by
    rw [E]
    exact (Gal d2.k).mul_mem ((Gal d2.k).mul_mem ((Gal d2.k).mul_mem (S.s_k a') (S.mem_Gal_k_of_mem_Gal_Mf hh'))
      ((Gal d2.k).inv_mem (S.mem_Gal_k_of_mem_Gal_Mf hh))) ((Gal d2.k).inv_mem (S.s_k a))
  have hdd : d'⁻¹ * d ∈ DecompositionGroupAt v := (DecompositionGroupAt v).mul_mem ((DecompositionGroupAt v).inv_mem hd') hd
  have := (S.conj_mem_gal_inducingField_iff_of_mem_dec d3 hv hdd hk a' a).1 (by
    rw [E, show (S.s a')⁻¹ * (S.s a' * h' * h⁻¹ * (S.s a)⁻¹) * S.s a = h' * h⁻¹ by group]
    exact (Gal S.InducingField).mul_mem hh' ((Gal S.InducingField).inv_mem hh))
  exact this.symm

theorem R_mul {g₀ : AbsGaloisRat} {v : Ideal Zb} {g h : AbsGaloisRat} (hh : h ∈ Gal S.InducingField) {a : Fin p} :
    R S g₀ v (g * h) a ↔ R S g₀ v g a := by
  constructor
  · rintro ⟨d, hd, h', hh', e⟩
    exact ⟨d, hd, h' * h⁻¹, (Gal S.InducingField).mul_mem hh' ((Gal S.InducingField).inv_mem hh), by
      rw [show g = g * h * h⁻¹ by group, e]; group⟩
  · rintro ⟨d, hd, h', hh', rfl⟩
    exact ⟨d, hd, h' * h, (Gal S.InducingField).mul_mem hh' hh, by group⟩

theorem R_place {g₀ : AbsGaloisRat} {v : Ideal Zb} (hg₀ : g₀⁻¹ • d3.P = v) {g : AbsGaloisRat} {a : Fin p} (hR : R S g₀ v g a) :
    LieOverSamePlace d2.k (g⁻¹ • d3.P) v := by
  obtain ⟨d, hd, h, hh, rfl⟩ := hR
  have hd' : d⁻¹ • v = v := (DecompositionGroupAt v).inv_mem hd
  have e : (g₀ * d * S.s a * h)⁻¹ • d3.P = (h⁻¹ * (S.s a)⁻¹) • (d⁻¹ • (g₀⁻¹ • d3.P)) := by
    rw [← mul_smul, ← mul_smul]
    exact congrArg (· • d3.P) (by group)
  rw [hg₀, hd'] at e
  rw [e]
  exact same_smul ((Gal d2.k).mul_mem ((Gal d2.k).inv_mem (S.mem_Gal_k_of_mem_Gal_Mf hh)) ((Gal d2.k).inv_mem (S.s_k a))) v

variable (S d3)

def wG (g₀ g₁ : AbsGaloisRat) (g : AbsGaloisRat) : ℤ :=
  if h : ∃ a, R S g₀ d3.v0 g a then (if g₀⁻¹ * g ∈ Gal d2.k then W0 d3 κ h.choose else W0 d3 κ (-h.choose))
  else if h' : ∃ a, R S g₁ d3.v1 g a then
    (if g₁⁻¹ * g ∈ Gal d2.k then W0 d3 κ h'.choose else W0 d3 κ (Fin.rev h'.choose))
  else 0

def w (g₀ g₁ : AbsGaloisRat) (τ : Qb →+* Ql p) : ℤ := wG S d3 κ g₀ g₁ (Classical.choose (exists_comp' d3.j τ))

variable {S d3 κ}

theorem w_comp (g₀ g₁ g : AbsGaloisRat) : w S d3 κ g₀ g₁ (d3.j.comp (g : Qb →+* Qb)) = wG S d3 κ g₀ g₁ g := by
  unfold w
  rw [comp_inj d3.j (Classical.choose_spec (exists_comp' d3.j (d3.j.comp (g : Qb →+* Qb)))).symm]

theorem wG_eq_above_v0 {g₀ g₁ g : AbsGaloisRat} {a : Fin p} (hR : R S g₀ d3.v0 g a) :
    wG S d3 κ g₀ g₁ g = if g₀⁻¹ * g ∈ Gal d2.k then W0 d3 κ a else W0 d3 κ (-a) := by
  have h : ∃ a, R S g₀ d3.v0 g a := ⟨a, hR⟩
  unfold wG
  rw [dif_pos h, R_uniq d3 d3.o0 h.choose_spec hR]

theorem wG_eq_above_v1 {g₀ g₁ g : AbsGaloisRat} {a : Fin p} (hR : R S g₁ d3.v1 g a) (hn : ¬ ∃ a, R S g₀ d3.v0 g a) :
    wG S d3 κ g₀ g₁ g = if g₁⁻¹ * g ∈ Gal d2.k then W0 d3 κ a else W0 d3 κ (Fin.rev a) := by
  have h : ∃ a, R S g₁ d3.v1 g a := ⟨a, hR⟩
  unfold wG
  rw [dif_neg hn, dif_pos h, R_uniq d3 d3.o1 h.choose_spec hR]

theorem not_R0 {g₀ g₁ : AbsGaloisRat} (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1) {g : AbsGaloisRat} {a : Fin p}
    (hR : R S g₁ d3.v1 g a) : ¬ ∃ a, R S g₀ d3.v0 g a := fun ⟨a', hR'⟩ =>
  d3.ne ((R_place h0 hR').symm.trans (R_place h1 hR))

theorem wG_mul_of_mem_Gal_Mf {g₀ g₁ g h : AbsGaloisRat} (hh : h ∈ Gal S.InducingField) : wG S d3 κ g₀ g₁ (g * h) = wG S d3 κ g₀ g₁ g := by
  have hk : ∀ x : AbsGaloisRat, x * (g * h) ∈ Gal d2.k ↔ x * g ∈ Gal d2.k := fun x => by
    rw [← mul_assoc]
    exact ⟨fun t => by simpa using (Gal d2.k).mul_mem t ((Gal d2.k).inv_mem (S.mem_Gal_k_of_mem_Gal_Mf hh)),
      fun t => (Gal d2.k).mul_mem t (S.mem_Gal_k_of_mem_Gal_Mf hh)⟩
  by_cases h0 : ∃ a, R S g₀ d3.v0 g a
  · obtain ⟨a, ha⟩ := h0
    rw [wG_eq_above_v0 ha, wG_eq_above_v0 ((R_mul hh).2 ha), hk]
  · have h0' : ¬ ∃ a, R S g₀ d3.v0 (g * h) a := fun ⟨a, ha⟩ => h0 ⟨a, (R_mul hh).1 ha⟩
    by_cases h1 : ∃ a, R S g₁ d3.v1 g a
    · obtain ⟨a, ha⟩ := h1
      rw [wG_eq_above_v1 ha h0, wG_eq_above_v1 ((R_mul hh).2 ha) h0', hk]
    · have h1' : ¬ ∃ a, R S g₁ d3.v1 (g * h) a := fun ⟨a, ha⟩ => h1 ⟨a, (R_mul hh).1 ha⟩
      unfold wG
      rw [dif_neg h0, dif_neg h1, dif_neg h0', dif_neg h1']

theorem w_M (g₀ g₁ : AbsGaloisRat) (σ σ' : Qb →+* Ql p) (e : ∀ x ∈ S.InducingField, σ x = σ' x) :
    w S d3 κ g₀ g₁ σ = w S d3 κ g₀ g₁ σ' := by
  obtain ⟨g, rfl⟩ := exists_comp' d3.j σ
  obtain ⟨g', rfl⟩ := exists_comp' d3.j σ'
  rw [w_comp, w_comp]
  have hm : g⁻¹ * g' ∈ Gal S.InducingField := gal_iff.2 fun x hx => by
    have : g x = g' x := d3.j.injective (e x hx)
    change g⁻¹ (g' x) = x
    rw [← this]; simp
  rw [show g' = g * (g⁻¹ * g') by group, wG_mul_of_mem_Gal_Mf hm]

theorem w_dvd (g₀ g₁ : AbsGaloisRat) (τ : Qb →+* Ql p) : (κ : ℤ) ∣ w S d3 κ g₀ g₁ τ := by
  unfold w wG W0
  split_ifs <;> first | exact dvd_mul_left _ _ | exact dvd_zero _

end weights
end ArtinGaloisProofs.B3tau
