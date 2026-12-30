import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.Completion
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.RanksAndConjugates
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FiniteTypeRing
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.JordanTypeLift
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem upT (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {T : Type} [CommRing T]
    [Algebra (OE E) T] (𝔞 : Ideal T) [IsAdicComplete 𝔞 T] (Φ' σ' : Matrix (Fin a) (Fin a) T)
    (h1 : ∀ i j, (Φ' - scalar (Fin a) (algebraMap (OE E) T z)) i j ∈ 𝔞) (h2 : ∀ i j, (σ' - 1) i j ∈ 𝔞)
    (h3 : Φ' * σ' = σ' ^ q * Φ') (hl : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ T o ∈ 𝔞) :
    ∃ θ : R.R →ₐ[OE E] T, Φ.map θ = Φ' ∧ σ.map θ = σ' := by
  obtain ⟨g, g1, g2⟩ := A_lift (z := z) Φ' σ' h3
  have hV : VariablesIdeal₃ q z a ≤ 𝔞.comap g := Ideal.span_le.2 <| Set.range_subset_iff.2 fun v => by
    obtain ⟨b, i, j⟩ := v
    cases b
    · have : g (xv (q := q) (z := z) (false, i, j)) = (Φ' - scalar (Fin a) (algebraMap (OE E) T z)) i j := by
        rw [matrixVariable_false, Matrix.sub_apply, map_sub, ← Matrix.map_apply (f := g), g1, Matrix.sub_apply]
        congr 1
        by_cases e : i = j <;> simp [scalar_apply, e]
      simpa [this] using h1 i j
    · have : g (xv (q := q) (z := z) (true, i, j)) = (σ' - 1) i j := by
        rw [matrixVariable_true, Matrix.sub_apply, map_sub, ← Matrix.map_apply (f := g), g2, Matrix.sub_apply]
        congr 1
        by_cases e : i = j <;> simp [one_apply, e]
      simpa [this] using h2 i j
  have hg : mA q z a ≤ 𝔞.comap g := fun p hp => by
    obtain ⟨o, ho, h⟩ := exists_sub_algebraMap_mem_Vx_of_mem_mA hp
    have := add_mem (hV h) (show algebraMap _ _ o ∈ 𝔞.comap g by
      rw [Ideal.mem_comap, AlgHom.commutes]; exact hl o ho)
    simpa using this
  obtain ⟨θ, hθ, -⟩ := lift hU fd 𝔞 g hg
  obtain ⟨p1, p2⟩ := phi_spec hU
  refine ⟨θ, ?_, ?_⟩
  · rw [← g1, ← hθ, AlgHom.coe_comp, ← Matrix.map_map, p1]
  · rw [← g2, ← hθ, AlgHom.coe_comp, ← Matrix.map_map, p2]

noncomputable def integerRingInclusion₂ (h : E ≤ E') : OE E →+* OE E' where
  toFun := zE h
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem bc (h : E ≤ E') (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {R' : CompleteNoetherianLocalAlgebra E'}
    {Φ' σ' : Matrix (Fin a) (Fin a) R'.R} (hP : IsTameLiftingPair q (zE h z) R' Φ' σ') :
    ∃ θ : R.R →+* R'.R, (∀ o, θ (algebraMap _ _ o) = algebraMap _ _ (zE h o)) ∧
      Φ.map θ = Φ' ∧ σ.map θ = σ' := by
  let _ : Algebra (OE E) R'.R := ((algebraMap (OE E') R'.R).comp (integerRingInclusion₂ h)).toAlgebra
  have := R'.complete
  obtain ⟨θ, h1, h2⟩ := upT hU fd (maximalIdeal R'.R) Φ' σ' (fun i j => hP.hΦ i j)
    hP.hσ hP.rel (fun o ho => R'.lam (zE h o) ho)
  exact ⟨θ.toRingHom, fun o => θ.commutes o, h1, h2⟩

theorem exE (fd : FiniteDimensional ℚ_[l] E') (S : Finset (Ql l)) :
    ∃ E'' : Cf l, E' ≤ E'' ∧ FiniteDimensional ℚ_[l] E'' ∧ ∀ s ∈ S, s ∈ E'' := by
  have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] (S : Set (Ql l))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ_[l] (S : Set (Ql l)), le_sup_left, inferInstance, fun s hs => ?_⟩
  exact (le_sup_right : _ ≤ E' ⊔ IntermediateField.adjoin ℚ_[l] (S : Set (Ql l)))
    (IntermediateField.subset_adjoin _ _ hs)

theorem pt_ext (h : E ≤ E') (hP : IsTameLiftingPair q z R Φ σ) {R' : CompleteNoetherianLocalAlgebra E'} {Φ' σ' : Matrix (Fin a) (Fin a) R'.R}
    (hU' : IsUniversalTameLiftingPair q (zE h z) R' Φ' σ') (fd' : FiniteDimensional ℚ_[l] E') (x : PolarisedDeformation.Pt R) :
    ∃ x' : PolarisedDeformation.Pt R', Φ'.map x' = Φ.map x ∧ σ'.map x' = σ.map x := by
  classical
  obtain ⟨E2, h2, fd2, hS⟩ := exE fd' (Finset.univ.image (fun p : Fin a × Fin a => x (Φ p.1 p.2)) ∪
    Finset.univ.image (fun p : Fin a × Fin a => x (σ p.1 p.2)))
  let _ : Algebra (OE E') (OE E2) := (integerRingInclusion₂ h2).toAlgebra
  have := complO' fd2
  let Φ2 : Matrix (Fin a) (Fin a) (OE E2) := of fun i j => ⟨x (Φ i j), mem_coefficientRing_iff.2 ⟨hS _ (by simp), pt_le R x _⟩⟩
  let σ2 : Matrix (Fin a) (Fin a) (OE E2) := of fun i j => ⟨x (σ i j), mem_coefficientRing_iff.2 ⟨hS _ (by simp), pt_le R x _⟩⟩
  let ι : OE E2 →+* Ql l := (OE E2).subtype
  have hι : Function.Injective ι := Subtype.val_injective
  have e1 : Φ2.map ι = Φ.map x := rfl
  have e2 : σ2.map ι = σ.map x := rfl
  have e3 : ((algebraMap (OE E') (OE E2) (zE h z) : OE E2) : Ql l) = algebraMap (OE E) (Ql l) z := rfl
  obtain ⟨θ, t1, t2⟩ := upT hU' fd' (maximalIdeal (OE E2)) Φ2 σ2 (fun i j => mem_lam.2 (by
      have := pt_lt x (hP.hΦ i j)
      by_cases e : i = j
      · subst e
        simpa [scalar_apply, Φ2, Matrix.sub_apply, e3] using this
      · simpa [scalar_apply, diagonal_apply, e, Φ2, Matrix.sub_apply] using this))
    (fun i j => mem_lam.2 (by
      have := pt_lt x (hP.hσ i j)
      by_cases e : i = j
      · subst e
        simpa [σ2, Matrix.sub_apply] using this
      · simpa [one_apply, e, σ2, Matrix.sub_apply] using this))
    (Matrix.map_injective hι (by
      have := congrArg (x : R.R →+* Ql l).mapMatrix hP.rel
      simp only [map_mul, map_pow, RingHom.mapMatrix_apply] at this
      change (Φ2 * σ2).map ι = (σ2 ^ q * Φ2).map ι
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow, e1, e2]
      exact this))
    (fun o ho => mem_lam.2 ho)
  have hc : ∀ o, ι (θ (algebraMap _ _ o)) = algebraMap (OE E') (Ql l) o := fun o => by
    rw [θ.commutes]; rfl
  let x' : PolarisedDeformation.Pt R' := { ι.comp θ.toRingHom with commutes' := hc }
  refine ⟨x', ?_, ?_⟩
  · rw [← e1, ← t1, Matrix.map_map]; rfl
  · rw [← e2, ← t2, Matrix.map_map]; rfl
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped TensorProduct

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E} {R' : CompleteNoetherianLocalAlgebra E'}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

noncomputable def resP (h : E ≤ E') (θ : R.R →+* R'.R)
    (hθ : ∀ o, θ (algebraMap _ _ o) = algebraMap _ _ (zE h o)) (x' : PolarisedDeformation.Pt R') : PolarisedDeformation.Pt R :=
  have hc : ∀ o, x' (θ (algebraMap _ _ o)) = algebraMap (OE E) (Ql l) o := fun o => by
    rw [hθ, x'.commutes]; rfl
  { (x' : R'.R →+* Ql l).comp θ with commutes' := hc }

theorem restrictPoint_apply (h : E ≤ E') (θ : R.R →+* R'.R) (hθ) (x' : PolarisedDeformation.Pt R') (r : R.R) :
    resP h θ hθ x' r = x' (θ r) := rfl

theorem sub1 {S T F : Type} [CommRing S] [CommRing T] [FunLike F S T] [RingHomClass F S T] (f : F)
    (M : Matrix (Fin a) (Fin a) S) : (M - 1).map f = M.map f - 1 := by
  ext i j
  by_cases e : i = j <;> simp [Matrix.sub_apply, one_apply, e]

theorem pt_mat (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {x x' : PolarisedDeformation.Pt R}
    (h1 : Φ.map x = Φ.map x') (h2 : σ.map x = σ.map x') : x = x' := by
  obtain ⟨p1, p2⟩ := phi_spec hU
  refine pt_uniq hU fd (A_ext ?_ ?_)
  · rw [AlgHom.coe_comp, ← Matrix.map_map, p1, AlgHom.coe_comp, ← Matrix.map_map, p1, h1]
  · rw [AlgHom.coe_comp, ← Matrix.map_map, p2, AlgHom.coe_comp, ← Matrix.map_map, p2, h2]

theorem scale (h : E ≤ E') (θ : R.R →+* R'.R) (hθ) (S : Finset (Ql l × R.R)) (hS : ∀ i ∈ S, i.1 ∈ E') :
    ∃ (d : Ql l) (c : R'.R), d ≠ 0 ∧ ∀ x' : PolarisedDeformation.Pt R', x' c = d *
      bar (resP h θ hθ x') (S.sum fun i => i.1 ⊗ₜ[OE E] i.2) := by
  classical
  obtain ⟨d, hd0, hd⟩ := TameTaylorWilesSystems.Tc.exists_den E' (S.image Prod.fst) (fun t ht => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
    exact hS i hi)
  let w : Ql l → OE E' := fun e => if h : (d : Ql l) * e ∈ OE E' then ⟨_, h⟩ else 0
  have hw : ∀ i ∈ S, ((w i.1 : OE E') : Ql l) = d * i.1 := fun i hi => by
    simp only [w]
    rw [dif_pos (hd _ (Finset.mem_image_of_mem _ hi))]
  refine ⟨d, S.sum fun i => algebraMap _ R'.R (w i.1) * θ i.2, hd0, fun x' => ?_⟩
  rw [TameTaylorWilesSystems.Tc.bar_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, x'.commutes, restrictPoint_apply, ← mul_assoc, ← hw i hi]
  rfl

theorem gIrrBC : GIrrBC := by
  intro l _ E a q z R Φ σ ν hU fd H ⟨y, hy⟩
  classical
  set Z := ExS R σ ν with hZ
  have hZV : Z ⊆ PolarisedDeformation.V R (PolarisedDeformation.van R Z) := fun x hx => show PolarisedDeformation.van R Z ≤ RingHom.ker x from iInf₂_le x hx
  have hgal : ∀ x ∈ Z, ∀ τ : Ql l ≃+* Ql l, (∀ e : E, τ e = e) → ∃ x' ∈ Z, ∀ r, x' r = τ (x r) := by
    intro x hx τ hτ
    have hc : ∀ o, τ (x (algebraMap _ _ o)) = algebraMap (OE E) (Ql l) o := fun o => by
      rw [x.commutes]; exact hτ ⟨o, o.2.1⟩
    let x' : PolarisedDeformation.Pt R := { (τ : Ql l →+* Ql l).comp (x : R.R →+* Ql l) with commutes' := hc }
    refine ⟨x', ?_, fun r => rfl⟩
    have := IsConjugateToJordanModel.map hx (τ : Ql l →+* Ql l)
    rw [Matrix.map_map] at this
    exact this
  refine ⟨⟨y, hZV hy⟩, fun c d hcd => ?_⟩
  obtain ⟨S1, rfl⟩ := TensorProduct.exists_finset c
  obtain ⟨S2, rfl⟩ := TensorProduct.exists_finset d
  obtain ⟨E', h, fd', hS⟩ := exE fd (S1.image Prod.fst ∪ S2.image Prod.fst)
  obtain ⟨R', Φ', σ', hU'⟩ := univEx l E' a q (zE h z) fd'
  obtain ⟨θ, hθ, t1, t2⟩ := bc h hU fd hU'.1
  have hpr := H E' h R' Φ' σ' fd' hU'
  obtain ⟨d1, c1, hd1, e1⟩ := scale h θ hθ S1 fun i hi =>
    hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨d2, c2, hd2, e2⟩ := scale h θ hθ S2 fun i hi =>
    hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  have hΦm : ∀ x' : PolarisedDeformation.Pt R', Φ.map (resP h θ hθ x') = Φ'.map x' := fun x' => by
    rw [← t1, Matrix.map_map]; rfl
  have hσm : ∀ x' : PolarisedDeformation.Pt R', σ.map (resP h θ hθ x') = σ'.map x' := fun x' => by
    rw [← t2, Matrix.map_map]; rfl
  have hres : ∀ x' ∈ ExS R' σ' ν, resP h θ hθ x' ∈ Z := fun x' hx => by
    show IsConjugateToJordanModel ν ((σ - 1).map (resP h θ hθ x'))
    rw [sub1, hσm, ← sub1]
    exact hx
  have hext : ∀ x ∈ Z, ∃ x' ∈ ExS R' σ' ν, resP h θ hθ x' = x := fun x hx => by
    obtain ⟨x', u1, u2⟩ := pt_ext h hU.1 hU' fd' x
    refine ⟨x', ?_, pt_mat hU fd ((hΦm x').trans u1) ((hσm x').trans u2)⟩
    show IsConjugateToJordanModel ν ((σ' - 1).map x')
    rw [sub1, u2, ← sub1]
    exact hx
  have hmem : ∀ {c : R'.R}, c ∈ PolarisedDeformation.van R' (ExS R' σ' ν) ↔ ∀ x' ∈ ExS R' σ' ν, x' c = 0 := by
    intro c
    simp only [PolarisedDeformation.van, Ideal.mem_iInf, RingHom.mem_ker]
  have hmul : c1 * c2 ∈ PolarisedDeformation.van R' (ExS R' σ' ν) := hmem.2 fun x' hx => by
    have := hcd _ (hZV (hres x' hx))
    rw [map_mul, e1, e2]
    linear_combination d1 * d2 * this
  have half : ∀ (S : Finset (Ql l × R.R)) (d' : Ql l) (c' : R'.R), d' ≠ 0 →
      (∀ x' : PolarisedDeformation.Pt R', x' c' = d' * bar (resP h θ hθ x') (S.sum fun i => i.1 ⊗ₜ[OE E] i.2)) →
      c' ∈ PolarisedDeformation.van R' (ExS R' σ' ν) →
      ∀ x ∈ PolarisedDeformation.V R (PolarisedDeformation.van R Z), bar x (S.sum fun i => i.1 ⊗ₜ[OE E] i.2) = 0 := by
    intro S d' c' hd' e hc
    refine galoisStableZariskiDensity₂ l E R Z fd hgal _ fun x hx => ?_
    obtain ⟨x', hx', rfl⟩ := hext x hx
    have h0 := hmem.1 hc x' hx'
    rw [e] at h0
    exact (mul_eq_zero.1 h0).resolve_left hd'
  rcases (hpr (let ⟨x, hx, _⟩ := hext y hy; ⟨x, hx⟩)).mem_or_mem hmul with hc | hc
  · exact Or.inl (half S1 d1 c1 hd1 e1 hc)
  · exact Or.inr (half S2 d2 c2 hd2 e2 hc)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}

noncomputable def oE (E : Cf l) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
@[reducible] noncomputable def integersAlgebra (E : Cf l) : Algebra (OE E) E := (oE E).toAlgebra
attribute [local instance] integersAlgebra

theorem exists_embedding_sq_le_trdeg (μ : Sh a) (F : Type) [Field F] (Φ₀ : Matrix (Fin a) (Fin a) F) (h0 : IsUnit Φ₀)
    (hr : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (ι : SL μ F →ₐ[F] L), Function.Injective ι ∧
      ((a ^ 2 : ℕ) : Cardinal) ≤ Algebra.trdeg F (Algebra.adjoin F (ι '' FamilyEntrySet μ F Φ₀)) :=
  ⟨FractionRing (MvPolynomial (ConjugationVariables μ) F), inferInstance, _, famL μ F _ Φ₀ h0 hr⟩

theorem conj_jordan_family_sub_one (μ : Sh a) (F : Type) [Field F] : IsConjugateToJordanModel μ (fσ μ (fun _ => (1 : F)) - 1) := by
  have hd := isUnit_det_gS μ F
  refine ⟨gS μ F, (isUnit_iff_isUnit_det _).2 hd, ?_⟩
  have hc : (algebraMap F (SL μ F) ∘ fun _ : ℕ => (1 : F)) = fun _ => 1 := funext fun j => by simp
  rw [sub_mul, one_mul, fσ, hc, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one, Sh.M_one, mul_add,
    Matrix.mul_one, add_sub_cancel_left]

section
variable (z) (μ : Sh a) (Φ₀ : Matrix (Fin a) (Fin a) E)
  (h : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀)

theorem ps_alg (o : OE E) : psi q z μ (fun _ => 1) Φ₀ h (algebraMap _ _ o) =
    algebraMap E (SL μ E) (oE E o) := by
  rw [AlgHom.commutes]; rfl
theorem ps_Φ (i j) : psi q z μ (fun _ => 1) Φ₀ h (aΦ q z a i j) = fΦ μ (fun _ => 1) Φ₀ i j := by
  rw [← (psi_spec (z := z) μ (fun _ => 1) Φ₀ h).1]; rfl
theorem ps_σ (i j) : psi q z μ (fun _ => 1) Φ₀ h (aσ q z a i j) = fσ μ (fun _ => 1) i j := by
  rw [← (psi_spec (z := z) μ (fun _ => 1) Φ₀ h).2]; rfl

theorem ps_mem (p : TameRelationRing q z a) : psi q z μ (fun _ => 1) Φ₀ h p ∈ Algebra.adjoin E (FamilyEntrySet μ E Φ₀) := by
  have hal : ∀ o, psi q z μ (fun _ => 1) Φ₀ h (algebraMap _ _ o) ∈ Algebra.adjoin E (FamilyEntrySet μ E Φ₀) :=
    fun o => by rw [ps_alg]; exact Subalgebra.algebraMap_mem _ _
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
  induction P using MvPolynomial.induction_on with
  | C o => rw [mkC]; exact hal o
  | add p p' h h' => simpa only [map_add] using add_mem h h'
  | mul_X p v h' =>
    rw [map_mul, map_mul]
    refine mul_mem h' ?_
    obtain ⟨b, i, j⟩ := v
    cases b
    · have e := matrixVariable_false (q := q) (z := z) i j
      have e2 : (scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)) i j =
          algebraMap _ _ (if i = j then z else 0) := by
        by_cases hij : i = j <;> simp [scalar_apply, hij]
      rw [Matrix.sub_apply, e2] at e
      change psi q z μ (fun _ => 1) Φ₀ h (xv (false, i, j)) ∈ _
      rw [e, map_sub]
      exact sub_mem (Algebra.subset_adjoin (Or.inr ⟨(i, j), (ps_Φ z μ Φ₀ h i j).symm⟩)) (hal _)
    · have e := matrixVariable_true (q := q) (z := z) i j
      have e2 : (1 : Matrix (Fin a) (Fin a) (TameRelationRing q z a)) i j = algebraMap _ _ (if i = j then (1 : OE E) else 0) := by
        by_cases hij : i = j <;> simp [one_apply, hij]
      rw [Matrix.sub_apply, e2] at e
      change psi q z μ (fun _ => 1) Φ₀ h (xv (true, i, j)) ∈ _
      rw [e, map_sub]
      exact sub_mem (Algebra.subset_adjoin (Or.inl ⟨(i, j), (ps_σ z μ Φ₀ h i j).symm⟩)) (hal _)

theorem ps_den {b : SL μ E} (hb : b ∈ Algebra.adjoin E (FamilyEntrySet μ E Φ₀)) :
    ∃ (d : OE E) (p : TameRelationRing q z a), d ≠ 0 ∧ algebraMap E (SL μ E) (oE E d) * b = psi q z μ (fun _ => 1) Φ₀ h p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨1, aσ q z a p.1 p.2, one_ne_zero, by simp [ps_σ]⟩
    · exact ⟨1, aΦ q z a p.1 p.2, one_ne_zero, by simp [ps_Φ]⟩
  | algebraMap e =>
    obtain ⟨d, hd0, hd⟩ := TameTaylorWilesSystems.Tc.exists_den E {(e : Ql l)} (by simp)
    let o : OE E := ⟨d * e, hd _ (by simp)⟩
    refine ⟨d, algebraMap _ _ o, fun e0 => hd0 (by simp [e0]), ?_⟩
    rw [ps_alg, ← map_mul]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨d1, p1, h1, e1⟩ := hx
    obtain ⟨d2, p2, h2, e2⟩ := hy
    refine ⟨d1 * d2, algebraMap _ _ d2 * p1 + algebraMap _ _ d1 * p2, mul_ne_zero h1 h2, ?_⟩
    have e : psi q z μ (fun _ => 1) Φ₀ h (algebraMap _ _ d2 * p1 + algebraMap _ _ d1 * p2) =
        algebraMap E (SL μ E) (oE E d2) * psi q z μ (fun _ => 1) Φ₀ h p1 +
          algebraMap E (SL μ E) (oE E d1) * psi q z μ (fun _ => 1) Φ₀ h p2 := by
      rw [map_add, map_mul, map_mul, ps_alg, ps_alg]
    rw [e, ← e1, ← e2, map_mul (oE E), map_mul (algebraMap E (SL μ E))]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨d1, p1, h1, e1⟩ := hx
    obtain ⟨d2, p2, h2, e2⟩ := hy
    refine ⟨d1 * d2, p1 * p2, mul_ne_zero h1 h2, ?_⟩
    rw [map_mul (psi q z μ (fun _ => 1) Φ₀ h), ← e1, ← e2, map_mul (oE E), map_mul (algebraMap E (SL μ E))]
    ring

theorem ps_B {b : SL μ E} (hb : b ∈ Algebra.adjoin E (FamilyEntrySet μ E Φ₀)) :
    ∃ (e : E) (p : TameRelationRing q z a), e ≠ 0 ∧ b = algebraMap E (SL μ E) e * psi q z μ (fun _ => 1) Φ₀ h p := by
  obtain ⟨d, p, hd, e⟩ := ps_den z μ Φ₀ h hb
  have hd' : oE E d ≠ 0 := fun e0 => hd (Subtype.ext (congrArg (fun t : E => (t : Ql l)) e0))
  refine ⟨(oE E d)⁻¹, p, inv_ne_zero hd', ?_⟩
  rw [← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul]
end

theorem ps_κ (μ : Sh a) (κ₀ : SL μ E →ₐ[OE E] Ql l) :
    ∃ κ : SL μ E →ₐ[E] Ql l, ∀ b, κ b = κ₀ b := by
  have ho : ∀ o : OE E, κ₀ (algebraMap E (SL μ E) (oE E o)) = o := fun o => κ₀.commutes o
  have hc : ∀ e : E, κ₀ (algebraMap E (SL μ E) e) = algebraMap E (Ql l) e := fun e => by
    obtain ⟨d, hd0, hd⟩ := TameTaylorWilesSystems.Tc.exists_den E {(e : Ql l)} (by simp)
    let o : OE E := ⟨d * e, hd _ (by simp)⟩
    have h1 : oE E d * e = oE E o := rfl
    have h2 := congrArg (fun t => κ₀ (algebraMap E (SL μ E) t)) h1
    simp only [map_mul, ho] at h2
    exact mul_left_cancel₀ hd0 h2
  exact ⟨{ κ₀ with commutes' := hc }, fun _ => rfl⟩

theorem exQ : ExQ := by
  intro l _ E a q z R Φ σ hU fd ha hq hz ν y hy
  have := noethO fd
  have hq0 : (q : E) ≠ 0 := Nat.cast_ne_zero.2 fun e => by
    subst e
    have := Nat.ModEq.symm hq
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (Fact.out : l.Prime).one_lt] at this
    exact absurd this one_ne_zero
  obtain ⟨Φ₀, h0, hr⟩ := exPhi0 ν (q := q) E hq0
  obtain ⟨L, _, _, ι, hι, ht⟩ := exists_embedding_sq_le_trdeg ν E Φ₀ h0 hr
  obtain ⟨g₀, hg₀, hgy⟩ := id hy
  obtain ⟨p1, p2⟩ := phi_spec hU
  have hσ : (aσ q z a).map (y.comp (phi hU)) * g₀ = g₀ * ν.M (fun _ => 1) := by
    rw [AlgHom.coe_comp, ← Matrix.map_map, p2, Sh.M_one, mul_add, Matrix.mul_one, ← hgy, sub1, sub_mul,
      one_mul, add_sub_cancel]
  obtain ⟨κ₀, hκ₀⟩ := psi_fac (q := q) (z := z) ν (fun _ => (1 : E)) Φ₀ hr (algebraMap E (Ql l))
    (fun o => rfl) (fun _ => map_one _)
    (((isUnit_iff_isUnit_det _).1 (h0.map (algebraMap E (Ql l)).mapMatrix))) (y.comp (phi hU)) g₀
    ((isUnit_iff_isUnit_det _).1 hg₀) hσ
  obtain ⟨κ, hκ⟩ := ps_κ ν κ₀
  set ψ := psi q z ν (fun _ => 1) Φ₀ hr with hψ
  have hev : ∀ p, κ (ψ p) = y (phi hU p) := fun p => by
    rw [hκ]; exact AlgHom.congr_fun hκ₀ p
  obtain ⟨𝔭, hp, hc, hn⟩ := key_ht (ψ : TameRelationRing q z a →+* SL ν E) ι hι κ (FamilyEntrySet ν E Φ₀)
    ((Set.finite_range _).union (Set.finite_range _)) (ps_mem z ν Φ₀ hr) (fun b hb => ps_B z ν Φ₀ hr hb)
    (a ^ 2) ht
  let _ : Algebra (TameRelationRing q z a) R.R := (phi hU).toRingHom.toAlgebra
  have hf := flat hU fd
  have : Algebra.HasGoingDown (TameRelationRing q z a) R.R := Algebra.HasGoingDown.of_flat
  have hyp : (RingHom.ker y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Ls, e1, e2, e3⟩ := down_ser (RingHom.ker (ψ : TameRelationRing q z a →+* SL ν E)) 𝔭 hn (RingHom.ker y) (by
    rw [hc]
    ext p
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    show y (phi hU p) = 0 ↔ κ (ψ p) = 0
    rw [hev])
  refine ⟨Ls.head.asIdeal, Ls.head.2, ?_, ?_, fun j f g => ?_⟩
  · rw [← e2]
    exact LTSeries.head_le_last Ls
  · have h1 := kd_last_add_length_le_kd_first R Ls
    rw [e1, e2] at h1
    have hlt : RingHom.ker y < maximalIdeal R.R := by
      refine lt_of_le_of_ne (le_maximalIdeal (RingHom.ker_ne_top y)) fun e => ?_
      have h2 : (l : R.R) ∈ maximalIdeal R.R := by simpa using R.lam _ (norm_natCast_coefficientRing_lt_one (E := E))
      rw [← e, RingHom.mem_ker, map_natCast] at h2
      exact l_ne h2
    have h2 := PolarisedDeformation.ca1.kd_add_one_le_of_prime_lt (A := R) hyp hlt
    have h3 : (0 : WithBot ℕ∞) ≤ PolarisedDeformation.quotientKrullDim R (maximalIdeal R.R) := by
      have : Nontrivial (R.R ⧸ maximalIdeal R.R) := Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal _).ne_top
      exact ringKrullDim_nonneg_of_nontrivial
    have h4 : (1 : WithBot ℕ∞) ≤ PolarisedDeformation.quotientKrullDim R (RingHom.ker y) := by
      simpa using (add_le_add_left h3 1).trans h2
    refine le_trans ?_ h1
    push_cast
    rw [add_comm]
    gcongr
  · have hm : (((aσ q z a - 1) ^ j).submatrix f g).det ∈ RingHom.ker (ψ : TameRelationRing q z a →+* SL ν E) := by
      rw [RingHom.mem_ker, ← det_map, Matrix.map_pow, sub1]
      have e : (aσ q z a).map (ψ : TameRelationRing q z a →+* SL ν E) = fσ ν (fun _ => 1) := (psi_spec ν (fun _ => 1) Φ₀ hr).2
      rw [e]
      exact minor_zero (ι : SL ν E →+* L) hι (conj_jordan_family_sub_one ν E) j f g
    have h5 := e3 hm
    rw [Ideal.mem_comap] at h5
    have e : ((σ - 1) ^ j) = ((aσ q z a - 1) ^ j).map (phi hU : TameRelationRing q z a →+* R.R) := by
      rw [Matrix.map_pow, sub1]
      congr 2
      exact p2.symm
    rw [e, det_map]
    exact h5
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a q : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem map_matrix_pow_algHom {T : Type} [CommRing T] [Algebra (OE E) T] (f : R.R →ₐ[OE E] T)
    (M : Matrix (Fin a) (Fin a) R.R) (j : ℕ) : (M ^ j).map f = (M.map f) ^ j :=
  map_matrix_pow (f : R.R →+* T) M j
theorem entries_of_r0 (Q : Ideal R.R) [Q.IsPrime] (M : Matrix (Fin a) (Fin a) R.R)
    (h : (M.map (rq Q)).rank ≤ 0) (i j : Fin a) : M i j ∈ Q := by
  have := (minIn_iff Q M 0).2 h (fun _ => i) (fun _ => j)
  simpa [Matrix.det_unique] using this
theorem ν_r_a (ν : Sh a) : ν.r a = 0 := by
  rw [Sh.r, card_eq_zero, filter_eq_empty_iff]
  intro x _; have := ν.lev_lt x; omega

theorem typeNu (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (ha : a < l)
    (hq : q ≡ 1 [MOD l]) (hz : IsUnit z) (ν : Sh a) (D 𝔮 : Ideal R.R) [D.IsPrime] [𝔮.IsPrime]
    (hD𝔮 : D ≤ 𝔮) (hl : (l : R.R) ∉ D) (hlm : PolarisedDeformation.lam R ≤ 𝔮) (hd : (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮)
    (hle : ∀ j, (((σ - 1) ^ j).map (rq D)).rank ≤ ν.r j)
    (hge : ∀ j, ν.r j ≤ (((σ - 1) ^ j).map (rq D)).rank) : IsConjugateToJordanModel ν ((σ - 1).map (rq 𝔮)) := by
  have hDa : ∀ i j, ((σ - 1) ^ a) i j ∈ D := entries_of_r0 D _ ((hle a).trans (ν_r_a ν).le)
  have hN : ((σ - 1).map (rq 𝔮)) ^ a = 0 := by
    rw [← map_matrix_pow_algHom]
    ext i j
    rw [Matrix.map_apply, Matrix.zero_apply, ← RingHom.mem_ker, ker_residueMap_eq_prime]
    exact hD𝔮 (hDa i j)
  obtain ⟨μ, hμ⟩ := jordan _ hN
  have hH := q_eq_H hU fd μ ha hq 𝔮 hlm hμ hd
  have h1 := specAp l E a q z R Φ σ hU fd ha hq hz μ D (hH ▸ hD𝔮) hl hDa
  have hker : RingHom.ker (rq D : R.R →+* FractionRing (R.R ⧸ D)) ≤
      RingHom.ker (rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮)) := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    have h3 : x ∈ RingHom.ker (rq D) := hx
    rw [ker_residueMap_eq_prime] at h3
    have h4 : x ∈ RingHom.ker (rq 𝔮) := by rw [ker_residueMap_eq_prime]; exact hD𝔮 h3
    exact h4
  have h2 : ∀ j, μ.r j = ν.r j := fun j => by
    have e1 := hμ.rank j
    rw [← map_matrix_pow_algHom] at e1
    have e2 : (((σ - 1) ^ j).map (rq 𝔮)).rank ≤ (((σ - 1) ^ j).map (rq D)).rank :=
      rank_mono (rq D : R.R →+* FractionRing (R.R ⧸ D)) (rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮)) hker _
    exact le_antisymm (e1 ▸ e2.trans (hle j)) ((hge j).trans (h1 j))
  exact conj_jordan_of_rank_pow_eq ν _ fun m => by rw [hμ.rank m, h2 m]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a q : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem l_notin {x : PolarisedDeformation.Pt R} {Q : Ideal R.R} (h : Q ≤ RingHom.ker x) : (l : R.R) ∉ Q := fun hl => by
  have := h hl
  rw [RingHom.mem_ker, map_natCast] at this
  exact l_ne this
theorem rank_ge {ν : Sh a} {x : PolarisedDeformation.Pt R} (hx : x ∈ ExS R σ ν) (Q : Ideal R.R) [Q.IsPrime]
    (h : Q ≤ RingHom.ker x) (j : ℕ) : ν.r j ≤ (((σ - 1) ^ j).map (rq Q)).rank := by
  have e1 := hx.rank j
  rw [← map_matrix_pow_algHom] at e1
  have hker : RingHom.ker (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) ≤ RingHom.ker (x : R.R →+* Ql l) :=
    fun r hr => by
      have h3 : r ∈ RingHom.ker (rq Q) := hr
      rw [ker_residueMap_eq_prime] at h3
      exact h h3
  have e2 : (((σ - 1) ^ j).map x).rank ≤ (((σ - 1) ^ j).map (rq Q)).rank :=
    rank_mono (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) (x : R.R →+* Ql l) hker _
  exact e1 ▸ e2
theorem q_of (fd : FiniteDimensional ℚ_[l] E) (Q : Ideal R.R) (h : (a ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R Q) :
    ∃ 𝔮 : Ideal R.R, 𝔮.IsPrime ∧ Q ⊔ PolarisedDeformation.lam R ≤ 𝔮 ∧ (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮 := by
  have h2 := PolarisedDeformation.ca1.kd_le_kd_sup_lam_add_one (A := R) (I := Q) fd
  have hne : Q ⊔ PolarisedDeformation.lam R ≠ ⊤ := fun e => by
    rw [e, PolarisedDeformation.ca1.kd_top_eq_bot] at h2
    have := h.trans h2
    rw [WithBot.bot_add] at this
    exact absurd this (not_le.2 (bot_lt_iff_ne_bot.2 (by rw [← WithBot.coe_natCast]; exact WithBot.coe_ne_bot)))
  obtain ⟨m, hm⟩ := PolarisedDeformation.ca1.exists_nat_eq_kd_of_ne_top hne
  rw [hm] at h2
  have h3 : a ^ 2 + 1 ≤ m + 1 := by
    have := h.trans h2
    exact_mod_cast this
  exact PolarisedDeformation.ca1.ex_prime (hm ▸ (by exact_mod_cast (show a ^ 2 ≤ m by omega)))
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a q : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

def Good (σ : Matrix (Fin a) (Fin a) R.R) (ν : Sh a) (x : PolarisedDeformation.Pt R) (Q : Ideal R.R) : Prop :=
  Q.IsPrime ∧ Q ≤ RingHom.ker x ∧ (a ^ 2 + 1 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R Q ∧
    ∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q

variable (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (ha : a < l) (hq : q ≡ 1 [MOD l])
  (hz : IsUnit z)
include hU fd ha hq hz
theorem good_q {ν : Sh a} {x : PolarisedDeformation.Pt R} (hx : x ∈ ExS R σ ν) {Q : Ideal R.R} (hQ : Good σ ν x Q) :
    ∃ 𝔮 : Ideal R.R, ∃ _ : 𝔮.IsPrime, Q ⊔ PolarisedDeformation.lam R ≤ 𝔮 ∧ (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮 ∧
      IsConjugateToJordanModel ν ((σ - 1).map (rq 𝔮)) ∧ 𝔮 = H ν ha hq hU fd := by
  obtain ⟨hp, hQx, hd, hm⟩ := hQ
  obtain ⟨𝔮, h𝔮, hle, hd𝔮⟩ := q_of fd Q hd
  have hty := typeNu hU fd ha hq hz ν Q 𝔮 (le_sup_left.trans hle) (l_notin hQx) (le_sup_right.trans hle)
    hd𝔮 (fun j => (minIn_iff Q _ _).1 (hm j)) (rank_ge hx Q hQx)
  exact ⟨𝔮, h𝔮, hle, hd𝔮, hty, q_eq_H hU fd ν ha hq 𝔮 (le_sup_right.trans hle) hty hd𝔮⟩
theorem good_eq (uq : TypePrimeUnique) {ν : Sh a} {x y : PolarisedDeformation.Pt R} (hx : x ∈ ExS R σ ν) (hy : y ∈ ExS R σ ν)
    {Q Q' : Ideal R.R} (hQ : Good σ ν x Q) (hQ' : Good σ ν y Q') : Q = Q' := by
  obtain ⟨𝔮, h𝔮, hle, hd, hty, hH⟩ := good_q hU fd ha hq hz hx hQ
  obtain ⟨𝔮', h𝔮', hle', -, -, hH'⟩ := good_q hU fd ha hq hz hy hQ'
  exact uq l E a q z R Φ σ hU fd ha hq hz ν 𝔮 (le_sup_right.trans hle) hty hd Q Q' hQ.1 hQ'.1
    (le_sup_left.trans hle) (hH ▸ hH'.symm ▸ le_sup_left.trans hle') (l_notin hQ.2.1)
    (l_notin hQ'.2.1) hQ.2.2.2 hQ'.2.2.2
omit hU fd ha hq hz in
theorem nz_minor {ν : Sh a} {y : PolarisedDeformation.Pt R} (hy : y ∈ ExS R σ ν) (D : Ideal R.R) [D.IsPrime]
    (hDy : D ≤ RingHom.ker y) (j : ℕ) :
    ∃ f g : Fin (ν.r j) → Fin a, (((σ - 1) ^ j).submatrix f g).det ∉ D := by
  obtain ⟨f, g, h⟩ := ex_minor (((σ - 1) ^ j).map (rq D : R.R →+* FractionRing (R.R ⧸ D)))
    (rank_ge hy D hDy j)
  refine ⟨f, g, fun hm => h ?_⟩
  rw [det_map, ← RingHom.mem_ker]
  have hk : RingHom.ker (rq D : R.R →+* FractionRing (R.R ⧸ D)) = D := ker_residueMap_eq_prime D
  rw [hk]; exact hm
theorem van_eq (uq : TypePrimeUnique) {ν : Sh a} {y : PolarisedDeformation.Pt R} (hy : y ∈ ExS R σ ν) {D : Ideal R.R}
    (hD : Good σ ν y D) : PolarisedDeformation.van R (ExS R σ ν) = D := by
  classical
  have hDp := hD.1
  refine le_antisymm (fun r hr => ?_) ?_
  · by_contra hrD
    choose f g hd using nz_minor hy D hD.2.1
    set m := r * ∏ j ∈ range (a + 1), (((σ - 1) ^ j).submatrix (f j) (g j)).det
    have hm : m ∉ D := fun h => by
      rcases hDp.mem_or_mem h with h1 | h1
      · exact hrD h1
      · obtain ⟨j, -, hj⟩ := hDp.prod_mem_iff.1 h1
        exact hd j hj
    obtain ⟨x, hDx, hxm⟩ := (LocalLiftingRing.dens l E R fd).1 D hDp (l_notin hD.2.1) m hm
    have hxE : x ∈ ExS R σ ν := conj_jordan_of_rank_pow_eq ν _ fun j => by
      rw [← map_matrix_pow_algHom]
      refine le_antisymm ?_ ?_
      · have hker : RingHom.ker (rq D : R.R →+* FractionRing (R.R ⧸ D)) ≤ RingHom.ker (x : R.R →+* Ql l) :=
          fun r hr => by
            have h3 : r ∈ RingHom.ker (rq D) := hr
            rw [ker_residueMap_eq_prime] at h3
            exact hDx h3
        exact (rank_mono (rq D : R.R →+* FractionRing (R.R ⧸ D)) (x : R.R →+* Ql l) hker _).trans
          ((minIn_iff D _ _).1 (hD.2.2.2 j))
      · by_cases hj : j ≤ a
        · refine le_rank (((σ - 1) ^ j).map x) (f := f j) (g := g j) ?_
          rw [show ((σ - 1) ^ j).map x = ((σ - 1) ^ j).map (x : R.R →+* Ql l) from rfl, det_map]
          intro h0
          apply hxm
          rw [map_mul, map_prod, prod_eq_zero (mem_range.2 (Nat.lt_succ_of_le hj)) h0, mul_zero]
        · have : ν.r j = 0 := by
            rw [Sh.r, card_eq_zero, filter_eq_empty_iff]
            intro x _; have := ν.lev_lt x; omega
          rw [this]; exact Nat.zero_le _
    have := hr
    rw [PolarisedDeformation.van, Submodule.mem_iInf] at this
    have h0 := Submodule.mem_iInf _ |>.1 (this x) hxE
    apply hxm
    rw [map_mul, RingHom.mem_ker.1 h0, zero_mul]
  · intro r hr
    rw [PolarisedDeformation.van, Submodule.mem_iInf]
    intro x
    rw [Submodule.mem_iInf]
    intro hx
    obtain ⟨Q, hQ⟩ := exQ l E a q z R Φ σ hU fd ha hq hz ν x hx
    rw [← good_eq hU fd ha hq hz uq hy hx hD hQ] at hQ
    exact hQ.2.1 hr
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s : ℕ} {R : CompleteNoetherianLocalAlgebra E} {σ : Matrix (Fin a) (Fin a) R.R}

theorem rank_J1 (n : Fin s → ℕ) (τ : Equiv.Perm (Fin s)) (Q : Ideal R.R) [Q.IsPrime]
    (hJ : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ Q) {j : ℕ} (hj : j ≤ s) :
    (((σ - 1) ^ j).map (rq Q)).rank ≤ a - ps (n ∘ τ) j := by
  set I := (univ.filter (fun k : Fin s => (k : ℕ) < j)).map τ.toEmbedding
  have hI : I.card = j := by rw [card_map, card_lt hj]
  have hs : ∑ i ∈ I, n i = ps (n ∘ τ) j := by rw [sum_map]; rfl
  have := (minIn_iff Q ((σ - 1) ^ I.card) (a - ∑ i ∈ I, n i)).1 fun f g => hJ (J1_gen n I f g)
  rwa [hI, hs] at this
theorem rank_J1' (n : Fin s → ℕ) (hn : ∑ i, n i = a) (τ : Equiv.Perm (Fin s)) (ν : Sh a)
    (hν : ∀ j ≤ s, ν.r j = a - ps (n ∘ τ) j) (Q : Ideal R.R) [Q.IsPrime]
    (hJ : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ Q) (j : ℕ) : (((σ - 1) ^ j).map (rq Q)).rank ≤ ν.r j := by
  by_cases hj : j ≤ s
  · rw [hν j hj]; exact rank_J1 n τ Q hJ hj
  · have h1 := rank_J1 n τ Q hJ (le_refl s)
    have hps : ps (n ∘ τ) s = a := by rw [ps_s, Function.comp_def, Equiv.sum_comp τ n, hn]
    rw [hps, Nat.sub_self] at h1
    have e : (σ - 1) ^ j = (σ - 1) ^ s * (σ - 1) ^ (j - s) := by rw [← pow_add]; congr 1; omega
    rw [e, ← RingHom.coe_coe (rq Q), ← RingHom.mapMatrix_apply, map_mul]
    refine (rank_mul_le_left _ _).trans ?_
    have h2 : (((σ - 1) ^ s).map (rq Q)).rank ≤ ν.r j := h1.trans (Nat.zero_le _)
    exact h2
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ)

theorem noethA (fd : FiniteDimensional ℚ_[l] E) : IsNoetherianRing (TameRelationRing q z a) := by
  have := noethO fd
  exact inferInstanceAs (IsNoetherianRing (MatrixPairPolynomialRing E a ⧸ rel q z a))

theorem key_R {η J : Ideal (TameRelationRing q z a)} {𝔮 : Ideal R.R} (hmap : 𝔮 = η.map (phi hU)) {s : TameRelationRing q z a}
    (hs : ∀ f ∈ η, s * f ∈ J) {x : R.R} (hx : x ∈ 𝔮) : phi hU s * x ∈ J.map (phi hU) := by
  have h1 : η.map (phi hU) ≤ Submodule.comap (LinearMap.mulLeft R.R (phi hU s)) (J.map (phi hU)) :=
    Ideal.map_le_iff_le_comap.2 fun p hp => by
      rw [Ideal.mem_comap, Submodule.mem_comap, LinearMap.mulLeft_apply, ← map_mul]
      exact Ideal.mem_map_of_mem _ (hs p hp)
  exact h1 (hmap ▸ hx)

include hU in
theorem prime_le_of_minors_mem (fd : FiniteDimensional ℚ_[l] E) (ha : a < l) (hq : q ≡ 1 [MOD l]) (ν : Sh a)
    (𝔮 : Ideal R.R) [𝔮.IsPrime] (hlm : PolarisedDeformation.lam R ≤ 𝔮) (hty : IsConjugateToJordanModel ν ((σ - 1).map (rq 𝔮)))
    (hkd : (a ^ 2 : ℕ) ≤ PolarisedDeformation.quotientKrullDim R 𝔮) (Q₁ Q₂ : Ideal R.R) [Q₁.IsPrime] [Q₂.IsPrime] (h1 : Q₁ ≤ 𝔮)
    (h2 : Q₂ ≤ 𝔮) (hl1 : (l : R.R) ∉ Q₁)
    (m1 : ∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q₁)
    (m2 : ∀ j (f g : Fin (ν.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q₂) : Q₁ ≤ Q₂ := by
  have hN := noethA (q := q) (z := z) (a := a) fd
  have hpid := TameTaylorWilesSystems.UnitaryDatumConstruction₂.isPrincipalIdealRing_integers₂ E fd
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, maximalIdeal (OE E) = Ideal.span {ϖ} :=
    (IsPrincipalIdealRing.principal (maximalIdeal (OE E))).principal
  obtain ⟨Φ₀, hΦ, h⟩ := exPhiO (E := E) (q := q) ν ha hq
  have hH := q_eq_H hU fd ν ha hq 𝔮 hlm hty hkd
  obtain ⟨η, hη⟩ : ∃ η, η = RingHom.ker (th' ν ha hq (z := z)) := ⟨_, rfl⟩
  have hηp : η.IsPrime := hη ▸ RingHom.ker_isPrime _
  have hmap : 𝔮 = η.map (phi hU) := hη ▸ hH.trans (le_antisymm (H_le hU fd ν ha hq) (le_H hU fd ν ha hq))
  have hcm : 𝔮.comap (phi hU) = η := by
    rw [hmap]; exact comap_map_phi hU fd η (hη ▸ ker_th'_le ν ha hq)
  obtain ⟨P, hP⟩ : ∃ P, P = RingHom.ker (psi q z ν (fun _ => 1) Φ₀ h) := ⟨_, rfl⟩
  have hPp : P.IsPrime := hP ▸ RingHom.ker_isPrime _
  have hP1 : P ≤ Q₁.comap (phi hU) := hP ▸ P_le ν Φ₀ h hU hΦ Q₁ (cj_of_le_of_minors_mem ν 𝔮 Q₁ h1 hty m1)
  have hP2 : P ≤ Q₂.comap (phi hU) := hP ▸ P_le ν Φ₀ h hU hΦ Q₂ (cj_of_le_of_minors_mem ν 𝔮 Q₂ h2 hty m2)
  have hPη : P ≤ η := hcm ▸ hP1.trans (Ideal.comap_mono h1)
  have hk : RingHom.ker (((rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮))).comp (phi hU : TameRelationRing q z a →+* R.R)) = η := by
    rw [← hcm]; ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    conv_rhs => rw [← ker_residueMap_eq_prime 𝔮]
    rfl
  have hr : ∀ m, (((aσ q z a - 1) ^ m).map (((rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮))).comp
      (phi hU : TameRelationRing q z a →+* R.R))).rank = ν.r m := fun m => by
    rw [← matrix_map_pow₂, sig_map']; exact hty.rank m
  obtain ⟨s, hs, hsη⟩ := colon_fg η (Ideal.span {algebraMap (OE E) (TameRelationRing q z a) ϖ} ⊔ P)
    fun f hf => sec_A ν Φ₀ h ha hq hΦ hϖ P η hP hη hPη _ hk hr hf
  have hϖm : ϖ ∈ maximalIdeal (OE E) := hϖ ▸ Ideal.mem_span_singleton_self ϖ
  refine krull_it Q₁ Q₂ 𝔮 (P.map (phi hU)) h1 h2 (algebraMap (OE E) R.R ϖ) (phi hU s)
    (hlm (PolarisedDeformation.ca1.mem_lam' (mem_lam.1 hϖm))) (fun hm => hs (hcm ▸ hm)) (fun hm => hl1 ?_)
    (Ideal.map_le_iff_le_comap.2 hP1) (Ideal.map_le_iff_le_comap.2 hP2) fun x hx => ?_
  · have hlO : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one
    rw [hϖ, Ideal.mem_span_singleton] at hlO
    obtain ⟨c, hc⟩ := hlO
    have e : (l : R.R) = algebraMap (OE E) R.R ϖ * algebraMap (OE E) R.R c := by
      rw [← map_mul, ← hc, map_natCast]
    rw [e]; exact Ideal.mul_mem_right _ _ hm
  · have h3 := key_R hU hmap hsη hx
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, AlgHom.commutes] at h3
    exact h3

theorem uq : TypePrimeUnique := by
  intro l _ E a q z R Φ σ hU fd ha hq _ ν 𝔮 _ hlm hty hkd Q₁ Q₂ p1 p2 h1 h2 l1 l2 m1 m2
  exact le_antisymm (prime_le_of_minors_mem hU fd ha hq ν 𝔮 hlm hty hkd Q₁ Q₂ h1 h2 l1 m1 m2)
    (prime_le_of_minors_mem hU fd ha hq ν 𝔮 hlm hty hkd Q₂ Q₁ h2 h1 l2 m2 m1)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a q : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

theorem van_prime (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (ha : a < l)
    (hq : q ≡ 1 [MOD l]) (hz : IsUnit z) (ν : Sh a) (hne : (ExS R σ ν).Nonempty) :
    (PolarisedDeformation.van R (ExS R σ ν)).IsPrime := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨Q, hQ⟩ := exQ l E a q z R Φ σ hU fd ha hq hz ν x hx
  rw [van_eq hU fd ha hq hz uq hx hQ]
  exact hQ.1
theorem isUnit_zE_of_isUnit {E E' : Cf l} (h : E ≤ E') {z : OE E} (hz : IsUnit z) : IsUnit (zE h z) := by
  obtain ⟨u, rfl⟩ := hz
  have h1 := congrArg (fun w : OE E => (w : Ql l)) u.mul_inv
  have h2 := congrArg (fun w : OE E => (w : Ql l)) u.inv_mul
  simp only [Subring.coe_mul, Subring.coe_one] at h1 h2
  exact ⟨⟨zE h u, zE h ↑u⁻¹, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩
theorem ranks_pt {s : ℕ} (n : Fin s → ℕ) (y : PolarisedDeformation.Pt R) (hy : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ RingHom.ker y)
    (I : Finset (Fin s)) : (((σ - 1) ^ I.card).map y).rank ≤ a - ∑ i ∈ I, n i :=
  rank_pt (y : R.R →+* Ql l) _ _ fun f g => hy (J1_gen n I f g)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes

theorem one_le_q {l q : ℕ} [Fact l.Prime] (hq : q ≡ 1 [MOD l]) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    have := Nat.ModEq.symm hq
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (Fact.out : l.Prime).one_lt] at this
    exact absurd this one_ne_zero
  · exact h

theorem iA : T.ParahoricIharaAvoidance := by
  intro l a s q _ E z n R Φ σ hS c hc y hy hex
  have fd := hS.fd
  have ha := hS.la
  have hq := hS.hq
  have hz := hS.hz
  have hU := hS.univ
  have hn := hS.hn
  have hyJ : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ RingHom.ker y := hy
  have hsub : (σ - 1).map y = σ.map y - 1 := by
    rw [← RingHom.coe_coe y, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
  have hNy : (σ.map y - 1) ^ a = 0 := by
    have := unipotent_of_typeIdeal_le_ker (y : R.R →+* Ql l) n hn hyJ
    simpa using this
  obtain ⟨ν, hν⟩ := jordan _ hNy
  have hyE : y ∈ ExS R σ ν := by show IsConjugateToJordanModel ν ((σ - 1).map y); rw [hsub]; exact hν
  have hrk : ∀ j, (((σ - 1) ^ j).map y).rank = ν.r j := fun j => by
    rw [map_matrix_pow_algHom]; exact hyE.rank j
  have hV := ranks_pt n y hyJ
  have hE : ∀ j ≤ s, ∃ I : Finset (Fin s), I.card = j ∧ a ≤ (((σ - 1) ^ j).map y).rank + ∑ i ∈ I, n i :=
    fun j hj => by
      obtain ⟨I, h1, h2⟩ := hex j hj
      exact ⟨I, h1, by rw [map_matrix_pow_algHom, hsub]; exact h2⟩
  obtain ⟨τ, -, hτ⟩ := sorted_ranks n hn (fun j => (((σ - 1) ^ j).map y).rank) hV hE
  have hνr : ∀ j ≤ s, ν.r j = a - ps (n ∘ τ) j := fun j hj => (hrk j).symm.trans (hτ j hj)
  obtain ⟨hlev, hcnt⟩ := lev_cnt ν (n ∘ τ) (by rw [Function.comp_def, Equiv.sum_comp τ n, hn]) hνr
  obtain ⟨D, hD⟩ := exQ l E a q z R Φ σ hU fd ha hq hz ν y hyE
  have hDp := hD.1
  have hvan := van_eq hU fd ha hq hz uq hyE hD
  have hDr : ∀ j, (((σ - 1) ^ j).map (rq D)).rank ≤ ν.r j := fun j => (minIn_iff D _ _).1 (hD.2.2.2 j)
  refine ⟨D, hD.1, ?_, hD.2.1, ?_, hD.2.2.1, ?_⟩
  · refine Ideal.span_le.2 ?_
    rintro r (⟨i, rfl⟩ | ⟨I, f, g, rfl⟩)
    · have hDa : ∀ i j, ((σ - 1) ^ a) i j ∈ D := entries_of_r0 D _ ((hDr a).trans (ν_r_a ν).le)
      have hs' : (σ - 1).map (rq D) = σ.map (rq D) - 1 := by
        rw [← RingHom.coe_coe (rq D), ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
      have hN : (σ.map (rq D) - 1) ^ a = 0 := by
        rw [← hs', ← map_matrix_pow_algHom]
        ext i' j'
        rw [Matrix.map_apply, Matrix.zero_apply, ← RingHom.mem_ker, ker_residueMap_eq_prime]
        exact hDa i' j'
      have hcp := charpoly_of_unipotent (σ.map (rq D)) hN
      have e : (σ.charpoly - ∏ j, (X - C (algebraMap (OE E) R.R 1)) ^ n j).map
          (rq D : R.R →+* FractionRing (R.R ⧸ D)) = 0 := by
        rw [Polynomial.map_sub, ← Matrix.charpoly_map, RingHom.coe_coe, hcp, Polynomial.map_prod]
        simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, map_one]
        rw [prod_pow_eq_pow_sum, hn, Polynomial.map_one, sub_self]
      show _ ∈ D
      rw [← ker_residueMap_eq_prime D, RingHom.mem_ker]
      have := congrArg (fun p => p.coeff i) e
      simpa [Polynomial.coeff_map] using this
    · have e : aeval σ (∏ j ∈ I, (X - C (algebraMap (OE E) R.R 1))) = (σ - 1) ^ I.card := by
        rw [map_one, map_one, prod_const, map_pow, map_sub, aeval_X, map_one]
      show _ ∈ D
      rw [e]
      exact (minIn_iff D _ _).2 ((hDr _).trans ((hrk _).symm.trans_le (hV I))) f g
  · rw [← hvan]
    exact gIrrBC l E a q z R Φ σ ν hU fd
      (fun E' h R' Φ' σ' fd' hU' hne => van_prime hU' fd' ha hq (isUnit_zE_of_isUnit h hz) ν hne) ⟨y, hyE⟩
  · intro 𝔮 h𝔮 hle hd
    have hty := typeNu hU fd ha hq hz ν D 𝔮 (le_sup_left.trans hle) (l_notin hD.2.1)
      (le_sup_right.trans hle) hd hDr (rank_ge hyE D hD.2.1)
    have hH := q_eq_H hU fd ν ha hq 𝔮 (le_sup_right.trans hle) hty hd
    refine ⟨?_, fun D' hD'p hJD' hD'𝔮 hd' => ?_⟩
    · have hcc1 : ∀ j, ccf c τ j - 1 ∈ maximalIdeal (OE E) := fun j => by
        unfold ccf; split_ifs
        · exact (hc.2 _).2
        · rw [sub_self]; exact zero_mem _
      have := regularTypePointsOnContainedPrimes l E a q s z n R Φ σ hS c hc ν (ccf c τ) hcc1
        (cc_pow ν n τ hlev hcnt c hc (one_le_q hq)) (typeIdeal_jordanModel_eq_bot ν n τ hlev hcnt c hc)
      rw [hH]; exact this
    · have hl' : (l : R.R) ∉ D' := fun hl => by
        have hlam := PolarisedDeformation.ca1.lam_le_of hD'p hl
        have hnil := nil_of_J D' n (fun _ => 1) (fun _ => by rw [sub_self]; exact zero_mem _) hn hJD' hlam
        have h1 := hd'.trans (krullDim_le_sq_of_unipotent hU fd ha hq D' hlam hnil)
        norm_cast at h1
        omega
      exact uq l E a q z R Φ σ hU fd ha hq hz ν 𝔮 (le_sup_right.trans hle) hty hd D' D hD'p hD.1 hD'𝔮
        (le_sup_left.trans hle) hl' (l_notin hD.2.1)
        (fun j => (minIn_iff D' _ _).2 (rank_J1' n hn τ ν hνr D' hJD' j)) hD.2.2.2
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

theorem TameTaylorWilesSystems.T.tDim : TameTaylorWilesSystems.T.TameRingSpecialFibreDimension := TameTaylorWilesSystems.TameRingJordanTypes.tDim
theorem TameTaylorWilesSystems.T.iA : TameTaylorWilesSystems.T.ParahoricIharaAvoidance := TameTaylorWilesSystems.TameRingJordanTypes.iA

end
