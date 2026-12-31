import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

theorem exists_proportional_of_minors_eq (u1 u2 u3 v1 v2 v3 : ℂ) (hv : ¬ (v1 = 0 ∧ v2 = 0 ∧ v3 = 0)) (E1 : u1 * v2 = v1 * u2)
    (E2 : u1 * v3 = v1 * u3) (E3 : u2 * v3 = v2 * u3) : ∃ t, u1 = t * v1 ∧ u2 = t * v2 ∧ u3 = t * v3 := by
  by_cases h1 : v1 = 0
  · by_cases h2 : v2 = 0
    · have h3 : v3 ≠ 0 := fun h3 => hv ⟨h1, h2, h3⟩
      refine ⟨u3 / v3, ?_, ?_, ?_⟩ <;> field_simp
      · linear_combination E2
      · linear_combination E3
    · refine ⟨u2 / v2, ?_, ?_, ?_⟩ <;> field_simp
      · linear_combination E1
      · linear_combination -E3
  · refine ⟨u1 / v1, ?_, ?_, ?_⟩ <;> field_simp
    · linear_combination -E1
    · linear_combination -E2

theorem eq_smul_one_add_smul_of_commute (X A : M2) (hX : ¬ ∃ c : ℂ, X = c • 1) (h : A * X = X * A) :
    ∃ a b : ℂ, A = a • 1 + b • X := by
  have e : ∀ i j, (A * X) i j = (X * A) i j := fun i j => by rw [h]
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have hv : ¬ (X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 - X 1 1 = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hX
    refine ⟨X 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2] <;> linear_combination h3
  obtain ⟨t, t1, t2, t3⟩ := exists_proportional_of_minors_eq (A 0 1) (A 1 0) (A 0 0 - A 1 1) (X 0 1) (X 1 0) (X 0 0 - X 1 1) hv
    (by linear_combination e00) (by linear_combination -e01) (by linear_combination e10)
  refine ⟨A 1 1 - t * X 1 1, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination t3
  · linear_combination t1
  · linear_combination t2

theorem comm2 (X A B : M2) (hX : ¬ ∃ c : ℂ, X = c • 1) (hA : A * X = X * A) (hB : B * X = X * B) :
    A * B = B * A := by
  obtain ⟨a, b, rfl⟩ := eq_smul_one_add_smul_of_commute X A hX hA
  obtain ⟨c, d, rfl⟩ := eq_smul_one_add_smul_of_commute X B hX hB
  have : Commute (a • (1 : M2) + b • X) (c • 1 + d • X) := by
    apply Commute.add_left <;> apply Commute.add_right <;>
      apply_rules [Commute.smul_left, Commute.smul_right, Commute.one_left, Commute.one_right, Commute.refl]
  exact this.eq

theorem mul_self_of_trace_eq_zero (D : M2) (h : D.trace = 0) : D * D = (-D.det) • 1 := by
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination D 0 0 * h
  · linear_combination D 0 1 * h
  · linear_combination D 1 0 * h
  · linear_combination D 1 1 * h

theorem eig (M : M2) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∃ c : ℂ, Matrix.mulVec M v = c • v := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨v, hv.2, c, ?_⟩
  have := Module.End.mem_eigenspace_iff.mp hv.1
  simpa [Matrix.toLin'_apply] using this

theorem smul_cancel (M : M2) (hM : M ≠ 0) (s s' : ℂ) (h : s • M = s' • M) : s = s' := by
  have : (s - s') • M = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hM

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

def Irr {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) : Prop := ∀ W : Submodule ℂ (Fin 2 → ℂ),
  (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤

theorem not_stable_ker_of_irreducible {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (M : M2) (hM : M ≠ 0)
    (hd : M.det = 0) (h : ∀ g v, Matrix.mulVec M v = 0 → Matrix.mulVec M (Matrix.mulVec (ρ g).val v) = 0) :
    False := by
  have hmem : ∀ y, y ∈ LinearMap.ker (Matrix.toLin' M) ↔ Matrix.mulVec M y = 0 := by
    intro y; simp [Matrix.toLin'_apply]
  rcases hI (LinearMap.ker (Matrix.toLin' M)) (fun g y hy => (hmem _).2 (h g y ((hmem y).1 hy))) with hW | hW
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have : v ∈ LinearMap.ker (Matrix.toLin' M) := (hmem v).2 hv
    rw [hW] at this
    exact hv0 ((Submodule.mem_bot ℂ).mp this)
  · apply hM
    have : Matrix.toLin' M = 0 := LinearMap.ker_eq_top.mp hW
    exact Matrix.toLin'.map_eq_zero_iff.mp this

theorem not_common_eigenvector_of_irreducible {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (h : ∀ g, ∃ c : ℂ, Matrix.mulVec (ρ g).val v = c • v) : False := by
  rcases hI (ℂ ∙ v) (by
    intro g y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨c, hc⟩ := h g
    rw [Matrix.mulVec_smul, hc, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩) with hW | hW
  · exact hv ((Submodule.span_singleton_eq_bot).mp hW)
  · have := finrank_span_singleton (K := ℂ) hv
    rw [hW, finrank_top, Module.finrank_fin_fun] at this
    norm_num at this

def twR {G : Type} [Group G] (ε : G →* ℂˣ) (ρ : G →* GL (Fin 2) ℂ) : G →* GL (Fin 2) ℂ where
  toFun g := Units.map (Matrix.scalar (Fin 2) : ℂ →+* M2).toMonoidHom (ε g) * ρ g
  map_one' := by simp
  map_mul' a b := by
    ext1
    simp only [map_mul, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have : Commute ((Matrix.scalar (Fin 2)) (ε b : ℂ)) (ρ a).val := Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
    calc _ = (Matrix.scalar (Fin 2)) (ε a : ℂ) * ((Matrix.scalar (Fin 2)) (ε b : ℂ) * (ρ a).val) * (ρ b).val := by
            noncomm_ring
      _ = _ := by rw [this.eq]; noncomm_ring

theorem twistRepresentation_val {G : Type} [Group G] (ε : G →* ℂˣ) (ρ : G →* GL (Fin 2) ℂ) (g : G) :
    (twR ε ρ g).val = (ε g : ℂ) • (ρ g).val := by
  simp [twR, Matrix.smul_eq_diagonal_mul]

theorem trc_twR_eq_mul {G : Type} [Group G] (ε : G →* ℂˣ) (ρ : G →* GL (Fin 2) ℂ) (g : G) :
    trc (twR ε ρ) g = (ε g : ℂ) * trc ρ g := by
  simp [trc, twistRepresentation_val, Matrix.trace_smul]

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

theorem fromEps (hC : FiniteGroupCharacterTheory₂) {G : Type} [Group G] [Fintype G] (ρ : G →* GL (Fin 2) ℂ)
    (hs : ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card G) (ε : G →* ℂˣ) (hne : ε ≠ 1)
    (he : ∀ g, (ε g : ℂ) * trc ρ g = trc ρ g) :
    ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  have ht : ∀ g, trc (twR ε ρ) g = trc ρ g := by intro g; rw [trc_twR_eq_mul, he]
  have hs2 : ∑ g, trc (twR ε ρ) g * trc (twR ε ρ) g⁻¹ = Nat.card G := by simp only [ht]; exact hs
  have hs3 : ∑ g, trc ρ g * trc (twR ε ρ) g⁻¹ ≠ 0 := by
    simp only [ht, hs]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨X, hX⟩ := (hC G 2 ρ (twR ε ρ)).2 hs hs2 hs3
  have hXv : ∀ g, X.val * (ρ g).val = (ε g : ℂ) • ((ρ g).val * X.val) := by
    intro g
    have := congrArg Units.val (hX g)
    rw [Units.val_mul, Units.val_mul, twistRepresentation_val] at this
    rw [this, Matrix.smul_mul]
  have hsq : ∀ g, (ε g : ℂ) = 1 ∨ (ε g : ℂ) = -1 := by
    intro g
    have h0 := congrArg Matrix.det (hXv g)
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at h0
    have h1 : (X.val).det ≠ 0 := (Matrix.isUnits_det_units X).ne_zero
    have h2 : ((ρ g).val).det ≠ 0 := (Matrix.isUnits_det_units (ρ g)).ne_zero
    apply mul_self_eq_one_iff.mp
    apply mul_right_cancel₀ (mul_ne_zero h1 h2)
    linear_combination -h0
  have hkey : ∀ g, X * ρ g = ρ g * X ↔ ε g = 1 := by
    intro g
    rw [Units.ext_iff, Units.val_mul, Units.val_mul, hXv g]
    constructor
    · intro h
      have hne0 : (ρ g).val * X.val ≠ 0 := by
        have := (ρ g * X).ne_zero; simpa using this
      have := smul_cancel _ hne0 (ε g) 1 (by rw [one_smul]; exact h)
      exact Units.ext (by simpa using this)
    · intro h; rw [h]; simp
  obtain ⟨g0, hg0⟩ : ∃ g0, ε g0 ≠ 1 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (MonoidHom.ext fun g => by simp [hall g])
  have hg0' : (ε g0 : ℂ) = -1 := by
    rcases hsq g0 with h | h
    · exact absurd (Units.ext (by simpa using h)) hg0
    · exact h
  have hnsc : ¬ ∃ c : ℂ, X.val = c • 1 := by
    rintro ⟨c, hc⟩
    apply hg0
    rw [← hkey g0, Units.ext_iff, Units.val_mul, Units.val_mul, hc]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  let H : Subgroup ρ.range := (Subgroup.centralizer {X}).comap ρ.range.subtype
  have hmemH : ∀ x : ρ.range, x ∈ H ↔ X * x.val = x.val * X := by
    intro x
    show ρ.range.subtype x ∈ Subgroup.centralizer {X} ↔ _
    rw [Subgroup.mem_centralizer_iff]
    simp
  have hmem : ∀ g, ρ.rangeRestrict g ∈ H ↔ (ε g : ℂ) = 1 := by
    intro g
    rw [hmemH, MonoidHom.coe_rangeRestrict, hkey, Units.ext_iff, Units.val_one]
  refine ⟨H, ?_, ?_⟩
  · rw [Subgroup.index_eq_two_iff]
    refine ⟨ρ.rangeRestrict g0, fun b => ?_⟩
    obtain ⟨g, rfl⟩ := ρ.rangeRestrict_surjective b
    rw [← map_mul, hmem, hmem, map_mul, Units.val_mul, hg0', xor_iff_iff_not]
    rcases hsq g with h | h <;> rw [h] <;> norm_num
  · intro x hx y hy
    apply Subtype.ext
    apply Units.ext
    have hx' := (hmemH x).1 hx
    have hy' := (hmemH y).1 hy
    rw [Units.ext_iff, Units.val_mul, Units.val_mul] at hx' hy'
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact comm2 X.val _ _ hnsc hx'.symm hy'.symm

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

theorem val_mul_val_inv₂ {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (g : G) :
    (ρ g).val * (ρ g⁻¹).val = 1 ∧ (ρ g⁻¹).val * (ρ g).val = 1 := by
  constructor <;> rw [← Units.val_mul, ← map_mul] <;> simp

theorem val_mul_ne_zero {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (g : G) (D : M2) (hD : D ≠ 0) :
    (ρ g).val * D ≠ 0 := by
  intro h
  apply hD
  have := congrArg ((ρ g⁻¹).val * ·) h
  simp only [← mul_assoc, (val_mul_val_inv₂ ρ g).2, one_mul, mul_zero] at this
  exact this

theorem noComm {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (D : M2)
    (hDn : ¬ ∃ c : ℂ, D = c • 1) (h : ∀ g, D * (ρ g).val = (ρ g).val * D) : False := by
  obtain ⟨v, hv, c, hc⟩ := eig D
  have hM : D - c • 1 ≠ 0 := fun h0 => hDn ⟨c, sub_eq_zero.mp h0⟩
  have hMv : Matrix.mulVec (D - c • 1) v = 0 := by
    rw [Matrix.sub_mulVec, hc, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  refine not_stable_ker_of_irreducible ρ hI (D - c • 1) hM (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hMv⟩) (fun g w hw => ?_)
  have hcm : (D - c • 1) * (ρ g).val = (ρ g).val * (D - c • 1) := by
    rw [sub_mul, mul_sub, h g, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [Matrix.mulVec_mulVec, hcm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]


theorem epsOfD {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (D : M2) (hDt : D.trace = 0)
    (hDn : ¬ ∃ c : ℂ, D = c • 1) (hb : ∀ g, ∃ b : ℂ, D * (ρ g).val = b • ((ρ g).val * D)) :
    ∃ ε : G →* ℂˣ, ε ≠ 1 ∧ ∀ g, (ε g : ℂ) * trc ρ g = trc ρ g := by
  have hD0 : D ≠ 0 := fun h => hDn ⟨0, by simp [h]⟩
  have hDD := mul_self_of_trace_eq_zero D hDt
  set δ := -D.det with hδ
  by_cases h0 : δ = 0
  · exfalso
    refine not_stable_ker_of_irreducible ρ hI D hD0 (by linear_combination -h0) (fun g v hv => ?_)
    obtain ⟨b, hb'⟩ := hb g
    rw [Matrix.mulVec_mulVec, hb', Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]
  have hpm : ∀ g, D * (ρ g).val = (ρ g).val * D ∨ D * (ρ g).val = (-1 : ℂ) • ((ρ g).val * D) := by
    intro g
    obtain ⟨b, hb'⟩ := hb g
    have e1 : D * D * (ρ g).val = (b * b) • ((ρ g).val * (D * D)) := by
      rw [mul_assoc, hb', Matrix.mul_smul, ← mul_assoc, hb', Matrix.smul_mul, smul_smul, mul_assoc]
    rw [hDD, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul] at e1
    have e2 := smul_cancel _ (by simpa using (ρ g).ne_zero) _ _ e1
    have e3 : b * b = 1 := by
      apply mul_right_cancel₀ h0; linear_combination -e2
    rcases mul_self_eq_one_iff.mp e3 with h | h
    · left; rw [hb', h, one_smul]
    · right; rw [hb', h]
  let e : G → ℂˣ := fun g => if D * (ρ g).val = (ρ g).val * D then 1 else -1
  have he1 : ∀ g, D * (ρ g).val = ((e g : ℂˣ) : ℂ) • ((ρ g).val * D) := by
    intro g
    by_cases h : D * (ρ g).val = (ρ g).val * D
    · simp only [e, if_pos h, Units.val_one, one_smul]; exact h
    · simp only [e, if_neg h, Units.val_neg, Units.val_one]
      rcases hpm g with h' | h'
      · exact absurd h' h
      · exact h'
  have huniq : ∀ g (s : ℂ), D * (ρ g).val = s • ((ρ g).val * D) → s = e g := by
    intro g s hs
    exact smul_cancel _ (val_mul_ne_zero ρ g D hD0) _ _ (hs.symm.trans (he1 g))
  let ε : G →* ℂˣ := {
    toFun := e
    map_one' := by simp [e]
    map_mul' := fun g h => by
      apply Units.ext
      rw [Units.val_mul]
      symm
      apply huniq
      rw [map_mul, Units.val_mul, ← mul_assoc, he1 g, Matrix.smul_mul, mul_assoc, he1 h, Matrix.mul_smul,
        smul_smul, mul_assoc] }
  refine ⟨ε, fun h => ?_, fun g => ?_⟩
  · apply noComm ρ hI D hDn
    intro g
    have : e g = 1 := by
      have := congrArg (fun f : G →* ℂˣ => f g) h
      simpa [ε] using this
    rw [he1 g, this, Units.val_one, one_smul]
  · by_cases hc : D * (ρ g).val = (ρ g).val * D
    · have : e g = 1 := by simp [e, hc]
      simp [ε, this]
    · have h1 : D * (ρ g).val = (-1 : ℂ) • ((ρ g).val * D) := by
        rcases hpm g with h' | h'
        · exact absurd h' hc
        · exact h'
      have h2 : ((ρ g).val * D * D).trace = δ * ((ρ g).val).trace := by
        rw [mul_assoc, hDD, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]
      have h3 : ((ρ g).val * D * D).trace = -((ρ g).val * D * D).trace := by
        conv_lhs => rw [Matrix.trace_mul_comm, ← mul_assoc, h1, Matrix.smul_mul, Matrix.trace_smul]
        simp
      have h4 : ((ρ g).val).trace = 0 := by
        have : δ * ((ρ g).val).trace = 0 := by rw [← h2]; linear_combination h3 / 2
        rcases mul_eq_zero.mp this with h5 | h5
        · exact absurd h5 h0
        · exact h5
      simp [trc, h4]

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

theorem allScalar {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (H : Subgroup ρ.range)
    (hH : H.index = 2) (hY : ∀ y ∈ H, ∃ c : ℂ, (y : GL (Fin 2) ℂ).val = c • 1) : False := by
  have hT : H ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hH; norm_num at hH
  obtain ⟨r, hr⟩ : ∃ r, r ∉ H := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hT (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨v, hv, l, hl⟩ := eig (r : GL (Fin 2) ℂ).val
  refine not_common_eigenvector_of_irreducible ρ hI v hv (fun g => ?_)
  have hPx : (ρ g).val = ((ρ.rangeRestrict g : ρ.range) : GL (Fin 2) ℂ).val := rfl
  by_cases hx : ρ.rangeRestrict g ∈ H
  · obtain ⟨c, hc'⟩ := hY _ hx
    exact ⟨c, by rw [hPx, hc', Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  · have hxr : ρ.rangeRestrict g * r⁻¹ ∈ H :=
      (Subgroup.mul_mem_iff_of_index_two hH).2 (iff_of_false hx (fun h => hr (by simpa using H.inv_mem h)))
    obtain ⟨c, hc'⟩ := hY _ hxr
    have e : ((ρ.rangeRestrict g : ρ.range) : GL (Fin 2) ℂ).val =
        ((ρ.rangeRestrict g * r⁻¹ : ρ.range) : GL (Fin 2) ℂ).val * (r : GL (Fin 2) ℂ).val := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_right]
    refine ⟨c * l, ?_⟩
    rw [hPx, e, hc', Matrix.smul_mul, one_mul, Matrix.smul_mulVec, hl, smul_smul]

theorem toEps {G : Type} [Group G] (ρ : G →* GL (Fin 2) ℂ) (hI : Irr ρ) (H : Subgroup ρ.range)
    (hH : H.index = 2) (hc : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    ∃ ε : G →* ℂˣ, ε ≠ 1 ∧ ∀ g, (ε g : ℂ) * trc ρ g = trc ρ g := by
  by_cases hY : ∃ y ∈ H, ¬ ∃ c : ℂ, (y : GL (Fin 2) ℂ).val = c • 1
  swap
  · exfalso
    refine allScalar ρ hI H hH (fun y hy => ?_)
    by_contra h
    exact hY ⟨y, hy, h⟩
  obtain ⟨y, hyH, hy⟩ := hY
  set Y := (y : GL (Fin 2) ℂ).val with hYdef
  set D := Y - (Y.trace / 2) • 1 with hDdef
  have hDt : D.trace = 0 := by
    simp [hDdef, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  have hDn : ¬ ∃ c : ℂ, D = c • 1 := by
    rintro ⟨c, hc'⟩
    apply hy
    refine ⟨c + Y.trace / 2, ?_⟩
    rw [add_smul, ← hc', hDdef, sub_add_cancel]
  have hcomm : ∀ A : M2, A * Y = Y * A → A * D = D * A := by
    intro A hA
    rw [hDdef, mul_sub, sub_mul, hA, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  apply epsOfD ρ hI D hDt hDn
  intro g
  have hx : (ρ.rangeRestrict g)⁻¹ * y * ρ.rangeRestrict g ∈ H := by
    have := (Subgroup.normal_of_index_eq_two hH).conj_mem y hyH (ρ.rangeRestrict g)⁻¹
    simpa using this
  have hxy := hc _ hx y hyH
  have hW : (((ρ.rangeRestrict g)⁻¹ * y * ρ.rangeRestrict g : ρ.range) : GL (Fin 2) ℂ).val =
      (ρ g⁻¹).val * Y * (ρ g).val := by
    simp [hYdef]
  have hWY : ((ρ g⁻¹).val * Y * (ρ g).val) * Y = Y * ((ρ g⁻¹).val * Y * (ρ g).val) := by
    have := congrArg (fun z : ρ.range => (z : GL (Fin 2) ℂ).val) hxy
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    simp only [Subgroup.coe_mul, Units.val_mul] at hW
    rw [← hW, hYdef]
    exact this
  set Z := (ρ g⁻¹).val * D * (ρ g).val with hZdef
  have hZ : Z = (ρ g⁻¹).val * Y * (ρ g).val - (Y.trace / 2) • 1 := by
    rw [hZdef, hDdef, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, (val_mul_val_inv₂ ρ g).2]
  have hZY : Z * Y = Y * Z := by
    rw [hZ, sub_mul, mul_sub, hWY, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hZt : Z.trace = 0 := by
    rw [hZdef, Matrix.trace_mul_comm, ← mul_assoc, (val_mul_val_inv₂ ρ g).1, one_mul, hDt]
  obtain ⟨a, b, hab⟩ := eq_smul_one_add_smul_of_commute D Z hDn (hcomm Z hZY)
  have ha : a = 0 := by
    have := congrArg Matrix.trace hab
    rw [hZt, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hDt, Matrix.trace_one] at this
    simp at this
    exact this
  refine ⟨b, ?_⟩
  calc D * (ρ g).val = (ρ g).val * Z := by
        rw [hZdef, ← mul_assoc, ← mul_assoc, (val_mul_val_inv₂ ρ g).1, one_mul]
    _ = b • ((ρ g).val * D) := by rw [hab, ha, zero_smul, zero_add, Matrix.mul_smul]

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

theorem sumOne (K : CuspidalityInputs) (hQ : ArtinGaloisTypePairing) (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (hG : IsGalois F L) [Fintype Gal(L/F)] (ρ : Gal(L/F) →* GL (Fin 2) ℂ) (b : Fam F)
    (hm : MatchesFrobeniusPowers (trc ρ) b) (hc : IsCuspidalFamily b) : ∑ g, trc ρ g * trc ρ g⁻¹ = Nat.card Gal(L/F) := by
  have hA := (K.dec F).ofCusp b hc
  have hq := hQ F L hG 2 2 ρ ρ b b hm hm hA hA
  have h1 : homPoleOrder b b = 1 := by rw [(K.pr F).cusp b b hc hc, if_pos ((K.l0 F).refl b)]
  rw [h1, Nat.cast_one, mul_one] at hq
  convert hq.symm using 3

def characterToGL1 {G : Type} [Group G] (ε : G →* ℂˣ) : G →* GL (Fin 1) ℂ :=
  (Units.map (Matrix.scalar (Fin 1) : ℂ →+* Matrix (Fin 1) (Fin 1) ℂ).toMonoidHom).comp ε

theorem trc_chr1_eq_coe {G : Type} [Group G] (ε : G →* ℂˣ) (g : G) : trc (characterToGL1 ε) g = (ε g : ℂ) := by
  simp [trc, characterToGL1, Matrix.trace]

theorem epsTriv (K : CuspidalityInputs) (h0 : ClassFunctionMatching) (hCh : ChebotarevFamilyDeterminesCharacter) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (hG : IsGalois F L) (ε : Gal(L/F) →* ℂˣ) (c : Pl F → ℂ)
    (hm : MatchesFrobeniusPowers (fun g => (ε g : ℂ)) (sing c)) (h1 : ∀ᶠ v in cofinite, c v = 1) : ε = 1 := by
  have hI : Iso (sing c) (triv : Fam F) := by
    filter_upwards [h1] with v hv
    simp [sing, triv, hv]
  have hmt : MatchesFrobeniusPowers (fun g => (ε g : ℂ)) (triv : Fam F) := ((h0 F L hG).uniq _ _ _ hm).2 hI
  have hC1 : IsUnitaryHeckeCharacter₂ (fun _ : Pl F => (1 : ℂ)) := (K.ops F).1
  have hAt : Aut (triv : Fam F) := by
    rw [← (K.l0 F).sing1]; exact (K.dec F).ofCusp _ hC1
  have e1 : trc (characterToGL1 ε) = fun g => (ε g : ℂ) := funext (trc_chr1_eq_coe ε)
  have e2 : trc (1 : Gal(L/F) →* GL (Fin 1) ℂ) = 1 := by
    funext g; simp [trc, Matrix.trace]
  have := hCh F L hG 1 1 (characterToGL1 ε) 1 triv hAt (by rw [e1]; exact hmt) (by rw [e2]; exact (h0 F L hG).one)
  rw [e1, e2] at this
  ext g
  have := congrFun this g
  simpa using this

theorem dihedral_of_character_fixes_trace (K : CuspidalityInputs) (h0 : ClassFunctionMatching) (hRF : FiniteGaloisCharacterReciprocity) (hCh : ChebotarevFamilyDeterminesCharacter) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] (hG : IsGalois F L) (ρ : Gal(L/F) →* GL (Fin 2) ℂ)
    (α β : Pl F → ℂ) (hm : MatchesFrobeniusPowers (trc ρ) (two α β)) (ε : Gal(L/F) →* ℂˣ) (hne : ε ≠ 1)
    (he : ∀ g, (ε g : ℂ) * trc ρ g = trc ρ g) : IsDihedral₂ α β := by
  obtain ⟨c, hcC, hcm⟩ := hRF F L hG ε
  have hmul := (h0 F L hG).mul _ _ _ _ hcm hm
  have e : (fun g => (ε g : ℂ)) * trc ρ = trc ρ := funext he
  rw [e] at hmul
  have hiso : Iso (two α β) (tensorSatake (sing c) (two α β)) := ((h0 F L hG).uniq _ _ _ hm).1 hmul
  refine ⟨c, ⟨hcC, fun h1 => hne (epsTriv K h0 hCh F L hG ε c hcm h1)⟩, ?_⟩
  rw [(K.l0 F).twE]
  exact (K.l0 F).symm _ _ hiso

theorem range_comp {G G' : Type} [Group G] [Group G'] (π : G' →* G) (hπ : Function.Surjective π)
    (ρ : G →* GL (Fin 2) ℂ) : (ρ.comp π).range = ρ.range := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨π g, rfl⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨g', rfl⟩ := hπ g
    exact ⟨g', rfl⟩

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.DihedralMatrixCriterion

theorem exists_abelian_index_two_of_dihedral (K : CuspidalityInputs) (h0 : ClassFunctionMatching) (h1 : MatchingFunctoriality) (hRC : FiniteOrderCharacterIsGalois) (hQ : ArtinGaloisTypePairing) (hC : FiniteGroupCharacterTheory₂) (hCh : ChebotarevFamilyDeterminesCharacter)
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (hG : IsGalois F L)
    (ρ' : Gal(L/F) →* GL (Fin 2) ℂ) (α β : Pl F → ℂ) (hm : MatchesFrobeniusPowers (trc ρ') (two α β)) (hcu : IsCuspidalFamily (two α β))
    (hD : IsDihedral₂ α β) : ∃ H : Subgroup ρ'.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  have hA := (K.dec F).ofCusp _ hcu
  obtain ⟨c, ⟨hcC, hcn⟩, hiso⟩ := hD
  have hRank : Rank (two α β) 2 := ((h0 F L hG).du 2 ρ' _ hm).2.1
  have hsq := (K.dec F).stw _ c 2 hA hRank hiso
  have hfo : FinOrd (sing c) := ⟨2, by norm_num, by
    filter_upwards [hsq] with v hv z hz
    simp only [sing, Multiset.mem_singleton] at hz
    rw [hz]; exact hv⟩
  obtain ⟨L', i1, i2, i3, χ, hab, hχ⟩ := hRC F c hcC hfo
  have hG' : IsGalois F L' := hab.toIsGalois
  obtain ⟨p, hps, hp⟩ := IsGalois.is_separable_splitting_field F L
  obtain ⟨q, hqs, hq⟩ := IsGalois.is_separable_splitting_field F L'
  have hpq : p * q ≠ 0 := mul_ne_zero hps.ne_zero hqs.ne_zero
  let M := (p * q).SplittingField
  have : NumberField M := NumberField.of_module_finite F M
  have : Normal F M := Normal.of_isSplittingField (p * q)
  have hM : IsGalois F M := IsGalois.mk
  have hsp : Splits ((p * q).map (algebraMap F M)) := SplittingField.splits (p * q)
  have hmap0 : (p * q).map (algebraMap F M) ≠ 0 := Polynomial.map_ne_zero hpq
  have hpM : Splits (p.map (algebraMap F M)) :=
    hsp.of_dvd hmap0 (by rw [Polynomial.map_mul]; exact dvd_mul_right _ _)
  have hqM : Splits (q.map (algebraMap F M)) :=
    hsp.of_dvd hmap0 (by rw [Polynomial.map_mul]; exact dvd_mul_left _ _)
  let e : L →ₐ[F] M := IsSplittingField.lift L p hpM
  let e' : L' →ₐ[F] M := IsSplittingField.lift L' q hqM
  let : Algebra L M := e.toRingHom.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  let : Algebra L' M := e'.toRingHom.toAlgebra
  have : IsScalarTower F L' M := IsScalarTower.of_algebraMap_eq (fun x => (e'.commutes x).symm)
  let r1 : Gal(M/F) →* GL (Fin 2) ℂ := ρ'.comp (AlgEquiv.restrictNormalHom L)
  let ε : Gal(M/F) →* ℂˣ := χ.comp (AlgEquiv.restrictNormalHom L')
  have hm1 : MatchesFrobeniusPowers (trc r1) (two α β) := ((h1 F L M hM).2.2.1 (trc ρ') _).1 hm
  have hχ1 : MatchesFrobeniusPowers (fun g => (ε g : ℂ)) (sing c) :=
    ((h1 F L' M hM).2.2.1 (fun g => (χ g : ℂ)) _).1 hχ
  have hmul := (h0 F M hM).mul _ _ _ _ hχ1 hm1
  have hiso2 : Iso (tensorSatake (sing c) (two α β)) (two α β) := by rw [← (K.l0 F).twE]; exact hiso
  have hm2 : MatchesFrobeniusPowers ((fun g => (ε g : ℂ)) * trc r1) (two α β) := ((h0 F M hM).uniq _ _ _ hmul).2 hiso2
  have ht : trc (twR ε r1) = (fun g => (ε g : ℂ)) * trc r1 := funext (trc_twR_eq_mul ε r1)
  have hcheb := hCh F M hM 2 2 (twR ε r1) r1 (two α β) hA (by rw [ht]; exact hm2) hm1
  have he : ∀ g, (ε g : ℂ) * trc r1 g = trc r1 g := fun g => by rw [← trc_twR_eq_mul, hcheb]
  have hne : ε ≠ 1 := by
    intro h
    apply hcn
    have h2 : (fun g => (ε g : ℂ)) = 1 := by funext g; simp [h]
    rw [h2] at hχ1
    have h3 := ((h0 F M hM).uniq _ _ _ (h0 F M hM).one).1 hχ1
    filter_upwards [h3] with v hv
    simp only [triv, sing, Multiset.singleton_inj] at hv
    exact hv.symm
  let _ : Fintype Gal(M/F) := Fintype.ofFinite _
  have hs := sumOne K hQ F M hM r1 _ hm1 hcu
  have hsurj := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) M
  rw [← range_comp _ hsurj ρ']
  exact fromEps hC r1 hs ε hne he

end TransferCuspidality.DihedralMatrixCriterion
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem galDih : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.MatchingFunctoriality → TransferCuspidality.FiniteGaloisCharacterReciprocity → TransferCuspidality.FiniteOrderCharacterIsGalois → TransferCuspidality.ArtinGaloisTypePairing → TransferCuspidality.FiniteGroupCharacterTheory₂ → TransferCuspidality.ChebotarevFamilyDeterminesCharacter → TransferCuspidality.FiniteLevelGaloisComparison →
    TransferCuspidality.GaloisDihedralCriterion := by
  intro K h0 h1 hRF hRC hQ hC hCh hL F _ _ hAdm f α β hf ρ hρ
  obtain ⟨L, hNF, hG, ρ', hρρ'⟩ := (hL F 2).1 ρ hρ.1
  obtain ⟨-, hrange, hof⟩ := (hL F 2).2 L ρ ρ' hρρ'
  have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
  have hcu : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  rw [hrange]
  constructor
  · intro hD
    exact DihedralMatrixCriterion.exists_abelian_index_two_of_dihedral K h0 h1 hRC hQ hC hCh F L hG ρ' α β hm hcu hD
  · rintro ⟨H, hH, hc⟩
    let _ : Fintype Gal(L/F) := Fintype.ofFinite _
    have hs := DihedralMatrixCriterion.sumOne K hQ F L hG ρ' _ hm hcu
    have hI : DihedralMatrixCriterion.Irr ρ' := ((hC Gal(L/F) 2 ρ' ρ').1.2 hs).1
    obtain ⟨ε, hne, he⟩ := DihedralMatrixCriterion.toEps ρ' hI H hH hc
    exact DihedralMatrixCriterion.dihedral_of_character_fixes_trace K h0 hRF hCh F L hG ρ' α β hm ε hne he

theorem galType : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.FiniteLevelGaloisComparison → TransferCuspidality.SymCrit → TransferCuspidality.GaloisDihedralCriterion → TransferCuspidality.GalOrd → TransferCuspidality.GalType := by
  intro K h0 hL hS hGD hGO F _ _ hAdm f α β hf ρ hρ
  have hD := hGD F hAdm f α β hf ρ hρ
  have hO := hGO F hAdm f α β hf ρ hρ
  have hty : IsDihedral₂ α β ∨ IsTetrahedral α β ∨ IsOctahedral α β ∨ IsQuasiIcosahedral α β := by
    obtain ⟨L, hNF, hG, ρ', hρρ'⟩ := (hL F 2).1 ρ hρ.1
    obtain ⟨-, -, hof⟩ := (hL F 2).2 L ρ ρ' hρρ'
    have hm : MatchesFrobeniusPowers (trc ρ') (two α β) := (hof _).1 hρ
    obtain ⟨N, hN, hfin⟩ := ((h0 F L hG).du 2 ρ' _ hm).2.2
    have hB : Bounded f := ⟨N, hN, by
      filter_upwards [hfin, hf] with v hv hv'
      refine ⟨α v, β v, hv', ?_⟩
      rw [hv (α v) (by simp [two]), hv (β v) (by simp [two])]⟩
    have hSC := hS F hAdm f α β hf
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨n1, n2, n3, n4⟩ := hno
    apply (hSC.2.2.2.1.mp ?_).2 hB
    intro k
    exact ((hSC.1 k).2.1).2 ⟨fun h => absurd h n1, fun h => absurd h n2, fun h => absurd h n3,
      fun h => absurd h n4⟩
  refine ⟨hD, fun hnd => ⟨⟨hO.1, fun h12 => ?_⟩, ⟨hO.2.1, fun h24 => ?_⟩, ⟨hO.2.2, fun h60 => ?_⟩⟩, hty⟩
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · exact h
    · have := hO.2.1 h; omega
    · have := hO.2.2 h; omega
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · have := hO.1 h; omega
    · exact h
    · have := hO.2.2 h; omega
  · rcases hty with h | h | h | h
    · exact absurd h hnd
    · have := hO.1 h; omega
    · have := hO.2.1 h; omega
    · exact h

end TransferCuspidality
end
end
