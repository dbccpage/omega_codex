import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Attached.CoefficientExtension
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalDatumLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lies_ex {B : Base p} {E : PadicCoeffField p} {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (σ : Sg E) : ∃ τ : SgK B.𝒦 E, Lies σ τ := by
  obtain ⟨g, hg⟩ : ∃ g : Γ p, ∀ a : E, g a = σ a :=
    ⟨AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _),
      fun a => AlgHom.liftNormal_commutes σ (Qp p) a⟩
  let s : B.𝒦 →ₐ[ℚ_[p]] Qp p := g.symm.toAlgHom.comp B.𝒦.val
  exact ⟨s.codRestrict E.toSubalgebra fun x => hE.split s x,
    fun x => (hg _).symm.trans (g.apply_symm_apply _)⟩

theorem lies_unique₂ {𝒦 E : PadicCoeffField p} {σ : Sg E} {τ τ' : SgK 𝒦 E} (h : Lies σ τ) (h' : Lies σ τ') : τ = τ' :=
  AlgHom.ext fun x => σ.injective ((h x).trans (h' x).symm)

theorem liftLam_eq {𝒦 E : PadicCoeffField p} (lam : SgK 𝒦 E → Fin n → ℕ) {σ : Sg E} {τ : SgK 𝒦 E} (h : Lies σ τ) :
    liftLam lam σ = lam τ := by
  funext l
  have hh : ∃ τ, Lies σ τ := ⟨τ, h⟩
  simp only [liftLam, dif_pos hh]
  rw [lies_unique₂ hh.choose_spec h]

section
variable {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]

theorem del_eq (hEE : E ≤ E₁) {E'' : PadicCoeffField p} (h : E ≤ E'') (h₁ : E₁ ≤ E'') (lam : Sg E → Fin n → ℕ)
    (lam₁ : Sg E₁ → Fin n → ℕ) (hl : ∀ σ : Sg E₁, lam₁ σ = lam (σ.comp (IntermediateField.inclusion hEE))) :
    Del lam₁ (inc h₁) = Del lam (inc h) := by
  have e1 : Del lam₁ (AlgHom.id ℤ_[p] (OE E₁)) = Del lam (inc hEE) := by
    simp only [Del, xD_id_apply, (deRham_component_decomposition (p := p)).ext E E₁ hEE, Finset.sum_mul]
    congr 1; funext l
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ' _ => by simp [hl]
  have e2 := congrArg (·.map (xD (inc h₁))) e1
  simp only [Dat.map_xD_Del_eq_Del_comp, inc_comp] at e2
  simpa using e2

def tr (hEE : E ≤ E₁) {E'' : PadicCoeffField p} (h : E ≤ E'') (h₁ : E₁ ≤ E'') (lam : Sg E → Fin n → ℕ)
    (lam₁ : Sg E₁ → Fin n → ℕ) (hl : ∀ σ : Sg E₁, lam₁ σ = lam (σ.comp (IntermediateField.inclusion hEE)))
    (δ : Dat lam (inc h)) : Dat lam₁ (inc h₁) :=
  { P := δ.P, Q := δ.Q, c := δ.c, PQ := δ.PQ, A0 := δ.A0, phi := δ.phi, sm := δ.sm, γ := δ.γ, M := δ.M,
    lat := (del_eq hEE h h₁ lam lam₁ hl).symm ▸ δ.lat }
end

theorem unif_dvd {E E₁ : PadicCoeffField p} (hEE : E ≤ E₁) (ϖ : OE E) (ϖ₁ : OE E₁) (hu : IsUnif E ϖ) (hu₁ : IsUnif E₁ ϖ₁) :
    ϖ₁ ∣ inc hEE ϖ := by
  have h2 := hu₁.2.2.2 ϖ (hEE ϖ.2.1) hu.2.2.1
  refine ⟨⟨(ϖ : Qp p) / ϖ₁, div_mem (hEE ϖ.2.1) ϖ₁.2.1, ?_⟩, ?_⟩
  · rw [norm_div]; exact (div_le_one (norm_pos_iff.2 hu₁.2.1)).2 h2
  · exact Subtype.ext (mul_div_cancel₀ _ hu₁.2.1).symm

variable {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]

theorem dat_move {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {ϖ₁ : OE E₁} (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (hEE : E ≤ E₁)
    (hK : B.𝒦 ≤ B₁.𝒦) (hM : B₁.M = B.M) (lam : SgK B.𝒦 E → Fin n → ℕ) (lam₁ : SgK B₁.𝒦 E₁ → Fin n → ℕ)
    (hl : ∀ σ : Sg E₁, liftLam lam₁ σ = liftLam lam (σ.comp (IntermediateField.inclusion hEE)))
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) {E' : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E') (h : E ≤ E')
    (δ : Dat (liftLam lam) (inc h)) (H : Subgroup (Γ p)) (hd : IsDatOf (𝒜.map (toR (inc h))) δ)
    (hR : Rational B.𝒦 B.M ϖ δ H) (ρ : LRep p n) (hA : IsAttachedWithin B.𝒦 B.M ϖ δ ρ) :
    ∃ (E'' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E'') (h₁ : E₁ ≤ E'') (δ₁ : Dat (liftLam lam₁) (inc h₁))
      (H₁ : Subgroup (Γ p)), IsDatOf ((𝒜.map (tensorAinfInclusion hEE)).map (toR (inc h₁))) δ₁ ∧
      Rational B₁.𝒦 B₁.M ϖ₁ δ₁ H₁ ∧ IsAttachedWithin B₁.𝒦 B₁.M ϖ₁ δ₁ ρ := by
  have h' : E' ≤ E' ⊔ E₁ := le_sup_left
  have h₁ : E₁ ≤ E' ⊔ E₁ := le_sup_right
  have fd'' : FiniteDimensional ℚ_[p] (E' ⊔ E₁ : PadicCoeffField p) := IntermediateField.finiteDimensional_sup _ _
  have c := ((bas p).N.fin E' fd).1
  have c'' := ((bas p).N.fin _ fd'').1
  obtain ⟨δ₂, o2, -⟩ := ((bas p).L _ E n (liftLam lam) _ δ c).map _ (inc h') (inc (h.trans h')) c'' (inc_comp h h')
  have R2 := ((ratMap B ϖ δ).2.2 (inc h') δ₂ (inc_comp h h') o2).1 H hR
  have A2 := attached_of_coeff_extension B ϖ hE h h' lam δ δ₂ o2 ρ hA
  have D2 := Mv.datOf_map ai (bas p).N c c'' (inc h') (inc_comp h h') hd o2
  let T := tr hEE (h.trans h') h₁ (liftLam lam) (liftLam lam₁) hl
  let U : Subgroup (Γ p) := B₁.𝒦.fixingSubgroup
  have hU : IsOpen (U : Set (Γ p)) := IntermediateField.fixingSubgroup_isOpen B₁.𝒦
  have hle : U ≤ B.𝒦.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hK
  have hMU : B.M.fixingSubgroup ≤ U := hM ▸ IntermediateField.fixingSubgroup_antitone B₁.hM.le
  have hdv : inc h₁ ϖ₁ ∣ inc (h.trans h') ϖ := by
    have := map_dvd (inc h₁) (unif_dvd hEE ϖ ϖ₁ hE.unif hE₁.unif)
    rwa [← AlgHom.comp_apply, inc_comp] at this
  refine ⟨E' ⊔ E₁, fd'', h₁, T δ₂, H ⊓ U, ?_, ?_, fun κ m => ?_⟩
  · have e : (𝒜.map (tensorAinfInclusion hEE)).map (toR (inc h₁)) = (𝒜.map (toR (inc h))).map (mx (inc h')).R := by
      ext i j
      simp only [Matrix.map_apply]
      induction 𝒜 i j using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [tensorAinfInclusion, toR, RingHom.comp_apply, Algebra.TensorProduct.map_tmul, Mor.R_tmul]
        rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [e]
    obtain ⟨X, K, x1, x2, x3⟩ := D2
    exact ⟨X, K, x1, x2, (del_eq hEE (h.trans h') h₁ (liftLam lam) (liftLam lam₁) hl).symm ▸ x3⟩
  · exact
      { geM := le_inf (hM.symm ▸ R2.geM) (hM.symm ▸ hMU)
        le := inf_le_right
        fixA0 := fun g hg => R2.fixA0 g (hle hg)
        fixγ := fun g hg => R2.fixγ g hg.1
        res := fun g hg => by
          obtain ⟨r, r1, r2⟩ := R2.res g hg.1
          exact ⟨r, fun i j => hdv.trans (r1 i j), r2⟩ }
  · obtain ⟨δ', K, r, a1, a2, g, ov, rel⟩ := A2 κ m
    refine ⟨T δ', K ⊓ U, r, a1, a2, ?_, ?_, hM.symm ▸ rel⟩
    · exact
        { op := g.op.inter hU
          le := inf_le_right
          hom := fun a ha b hb => g.hom a ha.1 b hb.1
          one := fun a ha i j => hdv.trans (g.one a ha.1 i j)
          cont := fun k => by
            obtain ⟨V, V1, V2⟩ := g.cont k
            exact ⟨V, V1, fun a ha hk i j => V2 a ha hk.1 i j⟩
          inv := fun a ha => g.inv a ha.1
          fixγ := fun a ha => g.fixγ a ha.1 }
    · exact ⟨ov.1.inter hU, le_inf (hM.symm ▸ ov.2) (hM.symm ▸ hMU)⟩

set_option maxHeartbeats 1000000 in
theorem exact_move (hEE : E ≤ E₁) (lam : SgK B.𝒦 E → Fin n → ℕ) (lam₁ : SgK B₁.𝒦 E₁ → Fin n → ℕ)
    (hl : ∀ σ : Sg E₁, liftLam lam₁ σ = liftLam lam (σ.comp (IntermediateField.inclusion hEE)))
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (ex : Exact (liftLam lam) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ (AinfWithCoefficients p (OE E))))) :
    Exact (liftLam lam₁) (AlgHom.id ℤ_[p] (OE E₁)) ((𝒜.map (tensorAinfInclusion hEE)).map (algebraMap _ (AinfWithCoefficients p (OE E₁)))) := by
  obtain ⟨H, H', e⟩ := ex
  refine ⟨Matrix.GeneralLinearGroup.map (xD (inc hEE)) H, Matrix.GeneralLinearGroup.map (xD (inc hEE)) H', ?_⟩
  have e1 : (𝒜.map (tensorAinfInclusion hEE)).map (algebraMap _ (AinfWithCoefficients p (OE E₁))) =
      (𝒜.map (algebraMap _ (AinfWithCoefficients p (OE E)))).map (mx (inc hEE)).R := by
    ext i j
    simp only [Matrix.map_apply]
    induction 𝒜 i j using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact (Mor.R_tmul (mx (inc hEE)) a b).symm
    | add a b ha hb => simp only [map_add, ha, hb]
  have e2 := congrArg (·.map (xD (inc hEE))) e
  simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp, AlgHom.comp_id] at e2
  have h0 : inc (le_refl E₁) = AlgHom.id ℤ_[p] (OE E₁) := AlgHom.ext fun _ => rfl
  rw [e1, ← h0, del_eq hEE hEE (le_refl E₁) (liftLam lam) (liftLam lam₁) hl]
  refine Eq.trans ?_ e2
  ext i j
  simp only [Matrix.map_apply, xD_rD_eq_rD_mx]

end ArtinAllFieldsProofs.DiagonalDatumLift
