import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionBase
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem self_mem_space_of_spherical {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hS, hc, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem spherical_of_space_eq {φ φ' : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ)
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') : ArtinGalois.Aut.Sph φ' := by
  by_contra hn
  have hb : ArtinGalois.Aut.SatakeSpan φ' = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    rintro x ⟨hs, -⟩
    exact absurd hs hn
  have := self_mem_space_of_spherical hc hS
  rw [he, hb] at this
  exact hc.ne ((Submodule.mem_bot ℂ).1 this)

theorem eventually_satake_of_space_eq {φ φ' : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ)
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ' a → RamanujanSelberg.Sat u φ a := by
  have hm := self_mem_space_of_spherical hc hS
  rw [he] at hm
  obtain ⟨m, a0, f, hf⟩ := Submodule.mem_span_set'.1 hm
  filter_upwards [eventually_all.2 fun i => (f i).2.2.2] with u hu d hd
  have : φ ∈ ArtinGaloisProofs.b1_b91.satSub u d hd.1 := by
    rw [← hf]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i d hd)
  exact this

theorem localParameter_of_space_eq {φ φ' : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ)
    (hS' : ArtinGalois.Aut.Sph φ') (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {r : LocalCorrespondence.Rec} {v : RamanujanSelberg.Pl F}
    {V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.HasFiniteLocalParameter r v φ V) : ArtinGalois.Aut.HasFiniteLocalParameter r v φ' V := by
  obtain ⟨σ, ⟨-, T, hT, he', hy⟩, hi⟩ := h
  refine ⟨σ, ⟨hS', T, hT, he', fun y hy0 => ⟨(hy y hy0).1, ?_⟩⟩, hi⟩
  filter_upwards [(hy y hy0).2, eventually_satake_of_space_eq hc hS he] with u h1 h2 a ha
  exact h1 a (h2 a ha)

section forms
variable {B : Base} {D : Datum B} {c : Coef B} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ}

theorem isForm_of_space_eq {χ : Arith D} {m : ℕ} (hS : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ) (hc' : RamanujanSelberg.IsCuspForm φ')
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (h : IsForm m χ φ) : IsForm m χ φ' := by
  have hS' := spherical_of_space_eq hc hS he
  obtain ⟨-, hl, hw, hu, hv, ho, hb⟩ := h
  have hp : ∀ {r : LocalCorrespondence.Rec} {v : RamanujanSelberg.Pl D.K} {V}, ArtinGalois.Aut.HasFiniteLocalParameter r v φ' V → ArtinGalois.Aut.HasFiniteLocalParameter r v φ V :=
    fun hV => localParameter_of_space_eq hc' hS' hS he.symm hV
  refine ⟨hc', hl, ?_, fun w hw' => ⟨hS', ?_⟩, ?_, ?_, ?_⟩
  · intro w hwc τ
    have := hw w hwc τ
    simp only [ArtinGalois.Aut.HasComplexLocalParameter, he] at this
    exact this
  · rw [← he]; exact (hu w hw').2
  · rw [← he]; exact hv
  · intro v w hvw a ε r hL V V' hV
    exact ho v w hvw a ε r hL V V' (hp hV)
  · intro i w hm hvw a ε r hL V V' hV
    exact hb i w hm hvw a ε r hL V V' (hp hV)

theorem satakeAt_of_space_eq (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (h : HasSatakeParameters₂ w φ a) :
    HasSatakeParameters₂ w φ' a := by
  obtain ⟨ψ, h1, h2⟩ := h
  exact ⟨ψ, he ▸ h1, h2⟩

theorem evaluation_of_space_eq (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {χ : Arith D} {m : ℕ} {f : AbstractLevelHeckeAlgebra D c m →+* Ql B.p}
    (h : EvF m χ φ f) : EvF m χ φ' f :=
  ⟨h.1, fun w i a h0 hi ha => h.2 w i a h0 hi (satakeAt_of_space_eq he.symm ha)⟩

theorem isOld_of_sp_eq {χ : Arith D} (hS : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm φ) (hc' : RamanujanSelberg.IsCuspForm φ')
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (h : IsOld χ φ) : IsOld χ φ' :=
  ⟨isForm_of_space_eq hS hc hc' he h.1, h.2.mono fun _ hm => isForm_of_space_eq hS hc hc' he hm⟩

theorem isConstantSequenceLimitPoint_of_sp_eq {χ : Arith D} {y : bT D c →+* Ql B.p} (hc' : RamanujanSelberg.IsCuspForm φ') (hS : ArtinGalois.Aut.Sph φ)
    (he : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (h : IsOldFormLimitPoint χ y φ) : IsOldFormLimitPoint χ y φ' := by
  have hc : RamanujanSelberg.IsCuspForm φ := h.1.1.1
  obtain ⟨f, hf, hl⟩ := h.2
  exact ⟨isOld_of_sp_eq hS hc hc' he h.1, f, hf.mono fun _ hm =>
    ⟨isForm_of_space_eq hS hc hc' he hm.1, evaluation_of_space_eq he hm.2⟩, hl⟩

end forms

section evaluation
variable {B : Base} {D : Datum B} {c : Coef B}

theorem evaluation_unique_of_isForm (hS : WeightRingProperties) {χ : Arith D} {m : ℕ} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f f' : AbstractLevelHeckeAlgebra D c m →+* Ql B.p}
    (hφ : IsForm m χ φ) (h : EvF m χ φ f) (h' : EvF m χ φ f') : f = f' := by
  obtain ⟨-, -, h3, -⟩ := hS B D c
  have eS := (((h3 χ).2 m hφ.2.1).1).unique h.1 h'.1
  have eT : ∀ (w : PlaceOutsideLevel D m) (j : Fin D.N),
      f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) = f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, j)))) := by
    intro w j
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hφ.2.2.2.1 w.1 w.2
    have e1 := h.2 w (j.val + 1) a (by omega) j.isLt ⟨ψ, hψ, hne, ha⟩
    have e2 := h'.2 w (j.val + 1) a (by omega) j.isLt ⟨ψ, hψ, hne, ha⟩
    rw [T, dif_pos ⟨by omega, j.isLt⟩] at e1 e2
    exact e1.trans e2.symm
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => RingHom.congr_fun eS s) ?_)
  rintro (⟨w, j⟩ | w)
  · exact eT w j
  · show f (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))) = f' (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)))
    have hrel : AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D))) * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
      refine (map_mul _ _ _).symm.trans (Ideal.Quotient.eq.2 ?_)
      exact Ideal.subset_span ⟨w, rfl⟩
    have e1 : f _ * f _ = 1 := (map_mul f _ _).symm.trans ((congrArg f hrel).trans (map_one f))
    have e2 : f' _ * f' _ = 1 := (map_mul f' _ _).symm.trans ((congrArg f' hrel).trans (map_one f'))
    rw [← eT] at e2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm)

theorem isOldFormLimitPoint_unique (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y y' : bT D c →+* Ql B.p}
    (h : IsOldFormLimitPoint χ y φ) (h' : IsOldFormLimitPoint χ y' φ) : y = y' := by
  obtain ⟨f, hf, hl⟩ := h.2
  obtain ⟨f', hf', hl'⟩ := h'.2
  refine RingHom.ext fun t => tendsto_nhds_unique ((hl t).congr' ?_) (hl' t)
  filter_upwards [hf, hf'] with n h1 h2
  rw [evaluation_unique_of_isForm hS h1.1 h1.2 h2.2]

end evaluation

section places

theorem eq_of_over_same_field {K : Fld} {w' w : RamanujanSelberg.Pl K} (h : PlaceLiesAbove w' w) : w' = w := by
  obtain ⟨P, -, h1, h2⟩ := h
  exact HeightOneSpectrum.ext (h1.symm.trans h2)

theorem one_lt_norm {K : Fld} [NumberField K] (w : RamanujanSelberg.Pl K) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem ovDeg_same {K : Fld} [NumberField K] {w' w : RamanujanSelberg.Pl K} {f : ℕ} (h : LiesOverWithResidueDegree w' w f) : w' = w ∧ f = 1 := by
  have e := eq_of_over_same_field h.1
  subst e
  exact ⟨rfl, (Nat.pow_eq_self_iff (one_lt_norm w')).1 h.2.symm⟩

end places
end ArtinGaloisProofs.FamilyInductionBase
