import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.CharacterWeights
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise
open DworkFamily.St ArtinGalois.Data RegularReciprocity.PadicHodgeComparison
noncomputable section
namespace ArtinGaloisProofs.B3tau
open ArtinGaloisProofs.InducedHodgeTateWeightStep (gal_iff mem_gal_sqrtField_iff₃ gal_sup gal_le trans_F same_smul)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {S : InductionData p d2} {d3 : I3 p d1 d2} {κ : ℕ}

theorem ind_g (d3 : I3 p d1 d2) (g : AbsGaloisRat) : Ind (d3.j.comp (g : Qb →+* Qb)) (g⁻¹ • d3.P) := ind_comp d3.hP g

theorem max_g (d3 : I3 p d1 d2) (g : AbsGaloisRat) : (g⁻¹ • d3.P).IsMaximal := (ind_max (ctx p) (ind_g d3 g)).1

theorem ind_eq {τ : Qb →+* Ql p} {u : Ideal Zb} (hτ : Ind τ u) :
    ∃ g : AbsGaloisRat, τ = d3.j.comp (g : Qb →+* Qb) ∧ u = g⁻¹ • d3.P := by
  obtain ⟨g, rfl⟩ := exists_comp' d3.j τ
  exact ⟨g, rfl, RegularReciprocity.CyclotomicCharIntegral.ind_uniq hτ (ind_g d3 g)⟩

theorem decomp {gA : AbsGaloisRat} {v : Ideal Zb} (hv : v.IsMaximal) (hA : gA⁻¹ • d3.P = v) {g : AbsGaloisRat}
    (h : LieOverSamePlace d2.k (g⁻¹ • d3.P) v) : ∃ d ∈ DecompositionGroupAt v, ∃ x ∈ Gal d2.k, g = gA * d * x := by
  haveI := max_g d3 g
  obtain ⟨x, hx, e⟩ := trans_F d2.k v (g⁻¹ • d3.P) h.symm
  have hf : gA * x⁻¹ * g⁻¹ ∈ DecompositionGroupAt d3.P := by
    show (gA * x⁻¹ * g⁻¹) • d3.P = d3.P
    rw [mul_smul, e, ← hA, ← mul_smul, ← mul_smul]
    simp
  refine ⟨gA⁻¹ * (gA * x⁻¹ * g⁻¹)⁻¹ * gA, ?_, x⁻¹, (Gal d2.k).inv_mem hx, by group⟩
  have := dec_conj gA ((DecompositionGroupAt d3.P).inv_mem hf)
  rwa [hA] at this

theorem perm_of (g d x : AbsGaloisRat) (hx : x ∈ Gal d2.k) :
    ∃ π : Fin p → Fin p, Function.Injective π ∧ ∀ b, ∃ h ∈ Gal S.InducingField, x * S.s b = S.s (π b) * h := by
  have ex : ∀ b, ∃ a, (S.s a)⁻¹ * (x * S.s b) ∈ Gal S.InducingField := fun b =>
    S.cos'.2.2 _ ((Gal d2.k).mul_mem hx (S.s_k b))
  choose π hπ using ex
  refine ⟨π, fun b b' e => S.cos'.2.1 b b' ?_, fun b => ⟨_, hπ b, by group⟩⟩
  have h1 := (Gal S.InducingField).mul_mem ((Gal S.InducingField).inv_mem (hπ b)) (e ▸ hπ b' : (S.s (π b))⁻¹ * (x * S.s b') ∈ Gal S.InducingField)
  rwa [show ((S.s (π b))⁻¹ * (x * S.s b))⁻¹ * ((S.s (π b))⁻¹ * (x * S.s b')) = (S.s b)⁻¹ * S.s b' by group] at h1

theorem dist_gen {gA : AbsGaloisRat} {v : Ideal Zb} (hv : v.IsMaximal) (hA : gA⁻¹ • d3.P = v) {u : Ideal Zb}
    (hu : LieOverSamePlace d2.k u v) {τ : Qb →+* Ql p} (hτ : Ind τ u) :
    ∃ g : AbsGaloisRat, τ = d3.j.comp (g : Qb →+* Qb) ∧ ∃ d ∈ DecompositionGroupAt v, ∃ π : Fin p → Fin p, Function.Injective π ∧
      ∀ b, R S gA v (g * S.s b) (π b) ∧ (gA⁻¹ * (g * S.s b) ∈ Gal d2.k ↔ d ∈ Gal d2.k) := by
  obtain ⟨g, rfl, rfl⟩ := ind_eq (d3 := d3) hτ
  obtain ⟨d, hd, x, hx, rfl⟩ := decomp hv hA hu
  obtain ⟨π, hπ, hh⟩ := perm_of (S := S) (gA * d * x) d x hx
  refine ⟨_, rfl, d, hd, π, hπ, fun b => ?_⟩
  obtain ⟨h, hm, e⟩ := hh b
  refine ⟨⟨d, hd, h, hm, by rw [mul_assoc _ x, e]; group⟩, ?_⟩
  rw [show gA⁻¹ * (gA * d * x * S.s b) = d * (x * S.s b) by group]
  have hxs : x * S.s b ∈ Gal d2.k := (Gal d2.k).mul_mem hx (S.s_k b)
  refine ⟨fun t => ?_, fun t => (Gal d2.k).mul_mem t hxs⟩
  have := (Gal d2.k).mul_mem t ((Gal d2.k).inv_mem hxs)
  rwa [mul_inv_cancel_right] at this

theorem comp_s (g : AbsGaloisRat) (b : Fin p) :
    (d3.j.comp (g : Qb →+* Qb)).comp (S.s b : Qb →+* Qb) = d3.j.comp ((g * S.s b : AbsGaloisRat) : Qb →+* Qb) := by
  rw [coe_mul_comp]; rfl

variable (S d3 κ)

theorem dist {g₀ g₁ : AbsGaloisRat} (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1) :
    ∀ u, Over p u → (LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) → ∀ τ : Qb →+* Ql p, Ind τ u →
      (Finset.univ.val.map fun a => w S d3 κ g₀ g₁ (τ.comp (S.s a : Qb →+* Qb))) = stepWeights d3.b κ := by
  intro u hu hv τ hτ
  rcases hv with hv | hv
  · obtain ⟨g, rfl, d, hd, π, hπ, hb⟩ := dist_gen (S := S) d3.o0.1 h0 hv hτ
    have e : ∀ b, w S d3 κ g₀ g₁ ((d3.j.comp (g : Qb →+* Qb)).comp (S.s b : Qb →+* Qb)) =
        (if d ∈ Gal d2.k then W0 d3 κ else fun a => W0 d3 κ (-a)) (π b) := fun b => by
      rw [comp_s, w_comp, wG_eq_above_v0 (hb b).1, (hb b).2]
      split_ifs <;> rfl
    simp only [e]
    rw [map_perm hπ]
    split_ifs
    · exact map_W0_eq_stepWeights d3 κ
    · exact (map_perm neg_injective (W0 d3 κ)).trans (map_W0_eq_stepWeights d3 κ)
  · obtain ⟨g, rfl, d, hd, π, hπ, hb⟩ := dist_gen (S := S) d3.o1.1 h1 hv hτ
    have e : ∀ b, w S d3 κ g₀ g₁ ((d3.j.comp (g : Qb →+* Qb)).comp (S.s b : Qb →+* Qb)) =
        (if d ∈ Gal d2.k then W0 d3 κ else fun a => W0 d3 κ (Fin.rev a)) (π b) := fun b => by
      rw [comp_s, w_comp, wG_eq_above_v1 (hb b).1 (not_R0 h0 h1 (hb b).1), (hb b).2]
      split_ifs <;> rfl
    simp only [e]
    rw [map_perm hπ]
    split_ifs
    · exact map_W0_eq_stepWeights d3 κ
    · exact (map_perm Fin.rev_injective (W0 d3 κ)).trans (map_W0_eq_stepWeights d3 κ)

theorem small {g₀ g₁ : AbsGaloisRat} (h0 : g₀⁻¹ • d3.P = d3.v0) :
    ∀ u, Over p u → LieOverSamePlace d2.k u d3.v0 → ∃ Pv : Ideal Zb, Over p Pv ∧ LieOverSamePlace d2.k Pv u ∧
      ∀ σ : Qb →+* Ql p, ∀ P, Ind σ P → LieOverSamePlace S.InducingField P Pv → w S d3 κ g₀ g₁ σ = -(d3.b * κ : ℤ) := by
  intro u hu hv
  refine ⟨d3.v0, d3.o0, hv.symm, fun σ P hσ hP => ?_⟩
  obtain ⟨g, rfl, rfl⟩ := ind_eq (d3 := d3) hσ
  haveI := S.finiteDimensional_inducingField
  haveI := max_g d3 g
  haveI := d3.o0.1
  obtain ⟨y, hy, e⟩ := trans_F S.InducingField d3.v0 (g⁻¹ • d3.P) hP.symm
  have hf : g₀ * y⁻¹ * g⁻¹ ∈ DecompositionGroupAt d3.P := by
    show (g₀ * y⁻¹ * g⁻¹) • d3.P = d3.P
    rw [mul_smul, e, ← h0, ← mul_smul, ← mul_smul]
    simp
  have hd : g₀⁻¹ * (g₀ * y⁻¹ * g⁻¹)⁻¹ * g₀ ∈ DecompositionGroupAt d3.v0 := by
    have := dec_conj g₀ ((DecompositionGroupAt d3.P).inv_mem hf); rwa [h0] at this
  have hR : R S g₀ d3.v0 g 0 := ⟨_, hd, y⁻¹, (Gal S.InducingField).inv_mem hy, by simp [InductionData.s]; group⟩
  rw [w_comp, wG_eq_above_v0 hR]
  have : W0 d3 κ 0 = -(d3.b * κ : ℤ) := by simp [W0]
  split_ifs <;> simpa using this

theorem phi_ex (d3 : I3 p d1 d2) {v : Ideal Zb} (hv : Over p v) : ∃ φ ∈ DecompositionGroupAt v, φ ∉ Gal d2.k := by
  obtain ⟨σ, -, -, hσ⟩ := ArtinGaloisProofs.b1_i3inf.exists_galois_fix_sqrt_neg_sqrt_mul d2
  obtain ⟨φ, hφ, hx⟩ := d3.inert.2 v hv.1 hv.2 σ
  refine ⟨φ, hφ, fun hk => ?_⟩
  have hm : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ d2.k := by
    have : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ sqrtF ((d2.l1 : ℚ) * d2.l2) :=
      IntermediateField.mem_adjoin_simple_self ℚ _
    exact (le_sup_right : sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ d2.k) this
  have h1 := hx _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  rw [gal_iff.1 hk _ hm, hσ] at h1
  have h2 : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) = 0 := by
    have := h1; linear_combination this / 2
  have h3 := ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq ((d2.l1 : ℚ) * d2.l2)
  rw [h2] at h3
  obtain ⟨-, -, l, l'⟩ := d2.prime
  have : ((d2.l1 : ℚ) * d2.l2) ≠ 0 := mul_ne_zero (by exact_mod_cast l.ne_zero) (by exact_mod_cast l'.ne_zero)
  exact this (by simpa using h3.symm)


variable {S d3 κ}

theorem large_gen {g₀ g₁ gA φ : AbsGaloisRat} {v : Ideal Zb} (hv : v.IsMaximal) (hA : gA⁻¹ • d3.P = v) (hφ : φ ∈ DecompositionGroupAt v)
    (hφk : φ ∉ Gal d2.k) {f0 f1 : Fin p → ℤ}
    (hw : ∀ g a, R S gA v g a → wG S d3 κ g₀ g₁ g = if gA⁻¹ * g ∈ Gal d2.k then f0 a else f1 a)
    {u : Ideal Zb} (hu : Over p u) (huv : LieOverSamePlace d2.k u v) :
    ∃ π : Fin p → Fin p, Function.Injective π ∧ ∃ τ₀ τ₁ : Qb →+* Ql p, Ind τ₀ u ∧ Ind τ₁ u ∧
      ∀ b, w S d3 κ g₀ g₁ (τ₀.comp (S.s b : Qb →+* Qb)) = f0 (π b) ∧
        w S d3 κ g₀ g₁ (τ₁.comp (S.s b : Qb →+* Qb)) = f1 (π b) := by
  haveI := hu.1
  obtain ⟨x, hx, e⟩ := trans_F d2.k v u huv.symm
  obtain ⟨π, hπ, hh⟩ := perm_of (S := S) 1 1 x⁻¹ ((Gal d2.k).inv_mem hx)
  have hφ' : φ⁻¹ • v = v := (DecompositionGroupAt v).inv_mem hφ
  refine ⟨π, hπ, d3.j.comp ((gA * x⁻¹ : AbsGaloisRat) : Qb →+* Qb), d3.j.comp ((gA * φ * x⁻¹ : AbsGaloisRat) : Qb →+* Qb), ?_, ?_,
    fun b => ?_⟩
  · have := ind_g d3 (gA * x⁻¹)
    rwa [show (gA * x⁻¹)⁻¹ = x * gA⁻¹ by group, mul_smul, hA, ← e] at this
  · have := ind_g d3 (gA * φ * x⁻¹)
    rwa [show (gA * φ * x⁻¹)⁻¹ = x * φ⁻¹ * gA⁻¹ by group, mul_smul, mul_smul, hA, hφ', ← e] at this
  obtain ⟨h, hm, eh⟩ := hh b
  have hxs : x⁻¹ * S.s b ∈ Gal d2.k := (Gal d2.k).mul_mem ((Gal d2.k).inv_mem hx) (S.s_k b)
  refine ⟨?_, ?_⟩
  · rw [comp_s, w_comp, hw _ (π b) ⟨1, (DecompositionGroupAt v).one_mem, h, hm, by rw [mul_assoc gA, eh]; group⟩,
      if_pos (by rw [show gA⁻¹ * (gA * x⁻¹ * S.s b) = x⁻¹ * S.s b by group]; exact hxs)]
  · rw [comp_s, w_comp, hw _ (π b) ⟨φ, hφ, h, hm, by rw [mul_assoc (gA * φ), eh]; group⟩, if_neg]
    rw [show gA⁻¹ * (gA * φ * x⁻¹ * S.s b) = φ * (x⁻¹ * S.s b) by group]
    intro t
    have := (Gal d2.k).mul_mem t ((Gal d2.k).inv_mem hxs)
    rw [mul_inv_cancel_right] at this
    exact hφk this

theorem neg_val {c : Fin p} (h : c ≠ 0) : ((-c : Fin p) : ℕ) = p - c := by
  rw [Fin.coe_neg]
  have : 0 < (c : ℕ) := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
  exact Nat.mod_eq_of_lt (by omega)

variable (S d3 κ)

theorem large (hκ : 0 < κ) {g₀ g₁ φ₀ φ₁ : AbsGaloisRat} (h0 : g₀⁻¹ • d3.P = d3.v0) (h1 : g₁⁻¹ • d3.P = d3.v1)
    (hφ₀ : φ₀ ∈ DecompositionGroupAt d3.v0) (hφ₀k : φ₀ ∉ Gal d2.k) (hφ₁ : φ₁ ∈ DecompositionGroupAt d3.v1) (hφ₁k : φ₁ ∉ Gal d2.k) :
    ∀ u, Over p u → (LieOverSamePlace d2.k u d3.v0 ∨ LieOverSamePlace d2.k u d3.v1) → ∀ I : Finset (Fin p),
      (LieOverSamePlace d2.k u d3.v0 → 1 < I.card) → 0 < I.card → I.card < p →
      ∃ τ : Qb →+* Ql p, Ind τ u ∧ ∃ a ∈ I, ∃ a' ∉ I,
        w S d3 κ g₀ g₁ (τ.comp (S.s a' : Qb →+* Qb)) < w S d3 κ g₀ g₁ (τ.comp (S.s a : Qb →+* Qb)) := by
  intro u hu hv I hI0 hpos hlt
  obtain ⟨a', ha'⟩ : ∃ a' : Fin p, a' ∉ I := by
    by_contra hc
    push Not at hc
    have : I = Finset.univ := Finset.eq_univ_iff_forall.2 hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  by_cases h : LieOverSamePlace d2.k u d3.v0
  · obtain ⟨π, hπ, τ₀, τ₁, i0, i1, hb⟩ := large_gen (S := S) (κ := κ) (g₀ := g₀) (g₁ := g₁) d3.o0.1 h0 hφ₀ hφ₀k
      (f0 := W0 d3 κ) (f1 := fun a => W0 d3 κ (-a)) (fun g a hR => wG_eq_above_v0 hR) hu h
    obtain ⟨a, ha, hπa⟩ : ∃ a ∈ I, π a ≠ 0 := by
      by_contra hc
      push Not at hc
      have : I.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => hπ ((hc x hx).trans (hc y hy).symm)
      have := hI0 h
      omega
    have hne : π a ≠ π a' := fun e => ha' (hπ e ▸ ha)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · refine ⟨τ₁, i1, a, ha, a', ha', ?_⟩
      rw [(hb a').2, (hb a).2, W0_lt_iff_lt d3 hκ, neg_val hπa, neg_val (fun e => by rw [e] at hl; exact absurd hl (by simp))]
      have := (π a').isLt
      omega
    · refine ⟨τ₀, i0, a, ha, a', ha', ?_⟩
      rw [(hb a').1, (hb a).1, W0_lt_iff_lt d3 hκ]
      exact hl
  · have hv1 := hv.resolve_left h
    obtain ⟨π, hπ, τ₀, τ₁, i0, i1, hb⟩ := large_gen (S := S) (κ := κ) (g₀ := g₀) (g₁ := g₁) d3.o1.1 h1 hφ₁ hφ₁k
      (f0 := W0 d3 κ) (f1 := fun a => W0 d3 κ (Fin.rev a)) (fun g a hR => wG_eq_above_v1 hR (not_R0 h0 h1 hR)) hu hv1
    obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
    have hne : π a ≠ π a' := fun e => ha' (hπ e ▸ ha)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · refine ⟨τ₁, i1, a, ha, a', ha', ?_⟩
      rw [(hb a').2, (hb a).2, W0_lt_iff_lt d3 hκ, Fin.val_rev, Fin.val_rev]
      have := (π a').isLt
      omega
    · refine ⟨τ₀, i0, a, ha, a', ha', ?_⟩
      rw [(hb a').1, (hb a).1, W0_lt_iff_lt d3 hκ]
      exact hl

end ArtinGaloisProofs.B3tau
