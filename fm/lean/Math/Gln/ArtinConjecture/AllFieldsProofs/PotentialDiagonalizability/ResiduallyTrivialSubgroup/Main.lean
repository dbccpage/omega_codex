import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CongruenceSubgroupOpen
open PadicHodge
open scoped Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem σB_coef (g : Γ p) (a : A) :
    (mσ A g).B (((rB p A).comp (aR p A)) a) = ((rB p A).comp (aR p A)) a := by
  rw [RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

theorem map_σB_coef (g : Γ p) (r : Matrix (Fin n) (Fin n) A) :
    (r.map ((rB p A).comp (aR p A))).map (mσ A g).B = r.map ((rB p A).comp (aR p A)) := by
  ext i j
  simp only [Matrix.map_apply]
  exact σB_coef g (r i j)

theorem map_σB_mul (g h : Γ p) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    X.map (mσ A (g * h)).B = (X.map (mσ A h).B).map (mσ A g).B := by
  ext i j
  simp only [Matrix.map_apply]
  exact σB_mul g h _

theorem map_σB_one (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : X.map (mσ A (1 : Γ p)).B = X := by
  ext i j
  simp only [Matrix.map_apply]
  exact σB_one _

theorem map_deRhamGalois_mul (g h : Γ p) (X : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) :
    X.map (gD A (g * h)) = (X.map (gD A h)).map (gD A g) := by
  ext i j
  simp only [Matrix.map_apply]
  exact gD_mul_apply g h _

theorem map_deRhamGalois_one (X : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) : X.map (gD A (1 : Γ p)) = X := by
  ext i j
  simp only [Matrix.map_apply]
  exact gD_one_apply _

theorem one_mul_mem {x : A} {a b : Matrix (Fin n) (Fin n) A} (ha : ∀ i j, x ∣ (a - 1) i j)
    (hb : ∀ i j, x ∣ (b - 1) i j) : ∀ i j, x ∣ (a * b - 1) i j := by
  intro i j
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by
    rw [sub_mul, one_mul]
    abel
  rw [e, Matrix.add_apply, Matrix.mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (ha i k) _) (hb i j)

theorem one_inv_mem {x : A} (r : GL (Fin n) A) (hr : ∀ i j, x ∣ (r.val - 1) i j) :
    ∀ i j, x ∣ ((r⁻¹ : GL (Fin n) A).val - 1) i j := by
  intro i j
  have e : (r⁻¹ : GL (Fin n) A).val - 1 = -((r⁻¹ : GL (Fin n) A).val * (r.val - 1)) := by
    rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    abel
  rw [e, Matrix.neg_apply, dvd_neg, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hr k j) _

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

def good (K : PadicCoeffField p) (x : A) (δ : Dat lam o) : Subgroup (Γ p) where
  carrier := {g | g ∈ K.fixingSubgroup ∧ δ.γ.val.map (gD A g) = δ.γ.val ∧ ∃ r : GL (Fin n) A,
      (∀ i j, x ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P}
  one_mem' := by
    refine ⟨K.fixingSubgroup.one_mem, map_deRhamGalois_one _, 1, fun i j => by simp, ?_⟩
    rw [map_σB_one, Units.val_one, ← RingHom.mapMatrix_apply, map_one, one_mul]
  mul_mem' := by
    rintro g h ⟨hgK, hgγ, rg, hrg, hPg⟩ ⟨hhK, hhγ, rh, hrh, hPh⟩
    refine ⟨K.fixingSubgroup.mul_mem hgK hhK, ?_, rg * rh, one_mul_mem hrg hrh, ?_⟩
    · rw [map_deRhamGalois_mul, hhγ, hgγ]
    · have e : (rh.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A h).B).map (mσ A g).B =
          δ.P.map (mσ A g).B := by rw [hPh]
      rw [Matrix.map_mul, map_σB_coef] at e
      rw [map_σB_mul, Units.val_mul, Matrix.map_mul, mul_assoc, e, hPg]
  inv_mem' := by
    rintro g ⟨hgK, hgγ, r, hr, hP⟩
    refine ⟨K.fixingSubgroup.inv_mem hgK, ?_, r⁻¹, one_inv_mem r hr, ?_⟩
    · calc δ.γ.val.map (gD A g⁻¹) = (δ.γ.val.map (gD A g)).map (gD A g⁻¹) := by rw [hgγ]
        _ = δ.γ.val := by rw [← map_deRhamGalois_mul, inv_mul_cancel, map_deRhamGalois_one]
    · have e : (r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B).map (mσ A g⁻¹).B =
          δ.P.map (mσ A g⁻¹).B := by rw [hP]
      rw [Matrix.map_mul, map_σB_coef, ← map_σB_mul, inv_mul_cancel, map_σB_one] at e
      rw [← e, ← mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        ← RingHom.mapMatrix_apply, map_one, one_mul]

theorem mem_good {K : PadicCoeffField p} {x : A} {δ : Dat lam o} {g : Γ p} : g ∈ good K x δ ↔
    (g ∈ K.fixingSubgroup ∧ δ.γ.val.map (gD A g) = δ.γ.val ∧ ∃ r : GL (Fin n) A,
      (∀ i j, x ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P) :=
  Iff.rfl

end

theorem dvd_of_unif {E : PadicCoeffField p} {ϖ : OE E} (h : IsUnif E (ϖ : Qp p)) : ∃ k : ℕ, ϖ ∣ (p : OE E) ^ k := by
  obtain ⟨hmem, hne, -, hmax⟩ := h
  have hp1 : ‖((p : ℕ) : Qp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hpE : ((p : ℕ) : Qp p) ∈ E := natCast_mem E p
  have hle : ‖((p : ℕ) : Qp p)‖ ≤ ‖(ϖ : Qp p)‖ := hmax _ hpE hp1
  have hnorm : ‖((p : ℕ) : Qp p) / ϖ‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.2 hne)).2 hle
  have hmemc : ((p : ℕ) : Qp p) / ϖ ∈ OE E := ⟨E.div_mem hpE hmem, hnorm⟩
  have e : (ϖ : Qp p) * (((p : ℕ) : Qp p) / ϖ) = p := by rw [mul_comm, div_mul_cancel₀ _ hne]
  refine ⟨1, ⟨((p : ℕ) : Qp p) / ϖ, hmemc⟩, Subtype.ext ?_⟩
  rw [pow_one, Subalgebra.coe_mul]
  exact (map_natCast (OE E).val p).trans e.symm

theorem main (B : ArtinAllFieldsProofs.PotentialDiagonalisability.Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hϖ : ∃ k : ℕ, ϖ ∣ (p : OE E) ^ k) {lam : Sg E → Fin n → ℕ}
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) {o : OE E →ₐ[ℤ_[p]] A} (δ : Dat lam o)
    (hsm : ∀ i j, Smooth (fun g => gD A g) (δ.γ.val i j))
    (hM : ∀ g ∈ B.M.fixingSubgroup, δ.γ.val.map (gD A g) = δ.γ.val ∧ ∃ r : GL (Fin n) A,
      (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧ r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P) :
    ∃ H' : Subgroup (Γ p), ArtinAllFieldsProofs.PotentialDiagonalisability.IsFiniteSubextensionGroup B.M H' ∧ H' ≤ B.𝒦.fixingSubgroup ∧
      ∀ g ∈ H', δ.γ.val.map (gD A g) = δ.γ.val ∧ ∃ r : GL (Fin n) A, (∀ i j, o ϖ ∣ (r.val - 1) i j) ∧
        r.val.map ((rB p A).comp (aR p A)) * δ.P.map (mσ A g).B = δ.P := by
  obtain ⟨k, c, hc⟩ := hϖ
  have hL : T.ConnectionDatumProperties δ := PadicHodge.l5 PadicHodge.coord PadicHodge.max PadicHodge.drs PadicHodge.fs PadicHodge.nat PadicHodge.deRham_component_decomposition A E n lam o δ hA
  obtain ⟨H₀, ρ, hρ⟩ := hL.gal hsm
  obtain ⟨U, hU, hUρ⟩ := hρ.cont k
  have hpk : o ϖ ∣ (p : A) ^ k := ⟨o c, by rw [← map_mul, ← hc, map_pow, map_natCast]⟩
  refine ⟨good B.𝒦 (o ϖ) δ, ⟨?_, ?_⟩, fun g hg => (mem_good.1 hg).1, fun g hg => (mem_good.1 hg).2⟩
  · refine Subgroup.isOpen_mono (H₁ := U ⊓ H₀ ⊓ B.𝒦.fixingSubgroup) ?_ ?_
    · rintro g ⟨⟨hgU, hgH⟩, hgK⟩
      exact mem_good.2 ⟨hgK, hρ.fixγ g hgH, ρ g, fun i j => hpk.trans (hUρ g hgU hgH i j), hρ.inv g hgH⟩
    · simp only [Subgroup.coe_inf]
      exact (hU.inter hρ.op).inter (IntermediateField.fixingSubgroup_isOpen _)
  · intro g hg
    have hK : g ∈ B.𝒦.fixingSubgroup := (show ∀ y : (B.𝒦 : Set (Qp p)), g • (y : Qp p) = y from
      fun y => hg ⟨y.1, B.hM.le y.2⟩)
    exact mem_good.2 ⟨hK, hM g hg⟩

end ArtinAllFieldsProofs.CongruenceSubgroupOpen
