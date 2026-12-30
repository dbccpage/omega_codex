import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConjugateForm
open ArtinGalois.Fam ArtinGalois.Fam.ConjugateForm
open DworkFamily.St (Ql Qb AbsGaloisRat Gal)

theorem conjEquiv {K : DworkFamily.St.Fld} (g : AbsGaloisRat) (h1 : ∀ x ∈ K, g x ∈ K) (h2 : ∀ x ∈ K, g⁻¹ x ∈ K) :
    ∃ s : K ≃+* K, ∀ x : K, ((s x : K) : Qb) = g (x : Qb) := by
  have l1 : ∀ x : K, (⟨g⁻¹ (⟨g x, h1 x x.2⟩ : K), h2 _ (h1 x x.2)⟩ : K) = x := fun x => by
    apply Subtype.ext; show g⁻¹ (g (x : Qb)) = x; rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  have l2 : ∀ x : K, (⟨g (⟨g⁻¹ x, h2 x x.2⟩ : K), h1 _ (h2 x x.2)⟩ : K) = x := fun x => by
    apply Subtype.ext; show g (g⁻¹ (x : Qb)) = x; rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  exact ⟨RingEquiv.mk (Equiv.mk (fun x => ⟨g x, h1 x x.2⟩) (fun x => ⟨g⁻¹ x, h2 x x.2⟩) l1 l2)
    (fun x y => Subtype.ext (by simp)) (fun x y => Subtype.ext (by simp)), fun x => rfl⟩

theorem finOrd_comp {G H M : Type} [Monoid G] [Monoid H] [CommGroup M] {μ : H →* M} (hμ : IsOfFinOrder μ) (h : G →* H) :
    IsOfFinOrder (μ.comp h) := by
  obtain ⟨k, hk, hk1⟩ := (isOfFinOrder_iff_pow_eq_one).1 hμ
  refine (isOfFinOrder_iff_pow_eq_one).2 ⟨k, hk, ?_⟩
  ext x; simp only [MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply]
  rw [← MonoidHom.pow_apply, hk1]; rfl

theorem sig_split [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    (z : WeightGroup D' × Dg D') : Y.σ z = Y.σ (z.1, 1) * Y.σ (1, z.2) := by
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

set_option maxHeartbeats 800000 in
theorem charEx [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (c : Coef B)
    (hA : WeightRingProperties) (hW : ∀ x : WeightGroup D', (Y.σ (x, 1)).2 = 1) (χ : Arith D') (hχ : IsOfFinOrder χ.μ) :
    ∃ χ' : Arith D', IsOfFinOrder χ'.μ ∧
      (∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2) ∧
      (∀ τ, χ'.m τ = 0) ∧ ∀ᶠ n in NatHyperfilter₂, χ'.Lev n := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : WeightGroup D' →* (Ql B.p)ˣ, μ' = χ.μ.comp ((MonoidHom.fst (WeightGroup D') (Dg D')).comp (Y.σ.comp (MonoidHom.inl (WeightGroup D') (Dg D')))) := ⟨_, rfl⟩
  obtain ⟨δ', hδ'⟩ : ∃ δ' : Dg D' →* (Ql B.p)ˣ, δ' = χ.μ.comp ((MonoidHom.fst (WeightGroup D') (Dg D')).comp (Y.σ.comp (MonoidHom.inr (WeightGroup D') (Dg D')))) *
    χ.δ.comp ((MonoidHom.snd (WeightGroup D') (Dg D')).comp (Y.σ.comp (MonoidHom.inr (WeightGroup D') (Dg D')))) := ⟨_, rfl⟩
  have f1 : IsOfFinOrder μ' := hμ' ▸ finOrd_comp hχ _
  have f2 : IsOfFinOrder δ' := hδ' ▸ (finOrd_comp hχ _).mul (finOrd_comp χ.fδ _)
  obtain ⟨χ', e1, e2, e3, e4⟩ := (hA B D' c).2.2.2.1 μ' δ' f1 f2
  refine ⟨χ', e1 ▸ f1, fun z => ?_, e3, e4⟩
  have hs := sig_split Y z
  have h1 : (χ'.μ z.1 : Ql B.p) = χ.μ (Y.σ (z.1, 1)).1 := by
    rw [e1, hμ']; simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.coe_fst]
  have h2 : (χ'.δ z.2 : Ql B.p) = χ.μ (Y.σ (1, z.2)).1 * χ.δ (Y.σ (1, z.2)).2 := by
    rw [e2, hδ']; simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply, MonoidHom.inr_apply,
      MonoidHom.coe_fst, MonoidHom.coe_snd]
  have h3 : (Y.σ z).1 = (Y.σ (z.1, 1)).1 * (Y.σ (1, z.2)).1 := by rw [hs, Prod.fst_mul]
  have h4 : (Y.σ z).2 = (Y.σ (1, z.2)).2 := by rw [hs, Prod.snd_mul, hW z.1, one_mul]
  rw [h1, h2, h3, h4, map_mul, Units.val_mul]
  ring
theorem m0_of {B : Base} (D : Datum B) (c : Coef B) (hA : WeightRingProperties) (χ : Arith D) (hχ : IsOfFinOrder χ.μ) : ∀ τ, χ.m τ = 0 := by
  obtain ⟨χ0, h1, h2, h3, -⟩ := (hA B D c).2.2.2.1 χ.μ χ.δ hχ χ.fδ
  have := (hA B D c).2.2.2.2.1 χ χ0 h1.symm h2.symm
  subst this; exact h3

theorem par_eq {B : Base} {D : Datum B} {χ χ' : Arith D} (hm : ∀ τ, χ.m τ = 0) (hm' : ∀ τ, χ'.m τ = 0)
    (τ τ' : D.F →+* Ql B.p) : parOf (lamOf χ) τ = parOf (lamOf χ') τ' := by
  simp [parOf, RegularWeightTuple.a, lamOf, basic, hm, hm']

theorem archimedeanParameter_of_hasWeight {B : Base} {D : Datum B} {lam : RegularWeightTuple D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {P : Multiset (ℤ × ℂ)} (hW : HasWt lam φ)
    (hP : ∀ τ, parOf lam τ = P) (e : D.K →+* ℂ) (he : rs D.hEK (pe e) = B.jp.comp (algebraMap B.E Qb)) : HasEmbeddingParameter e φ P := by
  intro u hu
  constructor
  · intro h
    have := (hW u hu (rs D.hFK (pe u.embedding))).1 ⟨rfl, h ▸ he⟩
    rwa [hP] at this
  · intro h
    have := (hW u hu (rs D.hFK (pe (NumberField.ComplexEmbedding.conjugate u.embedding)))).2 ⟨rfl, h ▸ he⟩
    rwa [hP] at this

theorem rs_pe_comp_of_fixes {B : Base} {D : Datum B} (s : D.K ≃+* D.K) (hs : ∀ x ∈ B.E, ∀ hx : (x : Qb) ∈ D.K, s ⟨x, hx⟩ = ⟨x, hx⟩)
    (e : D.K →+* ℂ) : rs D.hEK (pe (e.comp s.toRingHom)) = rs D.hEK (pe e) := by
  ext x
  simp only [rs, pe, RingHom.comp_apply]
  congr 2
  exact hs _ x.2 _

theorem wtPart [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (hI : AutomorphicInputs)
    (n : ℕ) (χ χ' : Arith D') (φ φ' : RamanujanSelberg.G D'.K D'.N → ℂ) (h : IsConjugateToralFormPair Y n χ χ' φ φ') : HasWt (lamOf χ') φ' := by
  obtain ⟨-, hm, hF, hSph, -, hCu, hCj, ⟨s, hs⟩, -, hm', -⟩ := h
  have hT := ((hI.tw D'.K D'.N φ ⟨hF.1, hSph⟩).2.2.2.2.2 Y.γ⁻¹ s φ' hs hCu hCj).1
  have hfix : ∀ x ∈ B.E, ∀ hx : (x : Qb) ∈ D'.K, s ⟨x, hx⟩ = ⟨x, hx⟩ := by
    intro x hxE hx
    apply Subtype.ext
    rw [hs]
    exact (inv_mem Y.hγ.1) ⟨x, D.hEK hxE⟩
  have key : ∀ (τ : D'.F →+* Ql B.p) (e : D'.K →+* ℂ), rs D'.hEK (pe e) = B.jp.comp (algebraMap B.E Qb) →
      HasEmbeddingParameter e φ' (parOf (lamOf χ') τ) := by
    intro τ e he
    apply hT
    apply archimedeanParameter_of_hasWeight hF.2.2.1 (fun τ' => par_eq hm hm' τ' τ)
    rw [rs_pe_comp_of_fixes s hfix]; exact he
  intro w hw τ
  constructor
  · intro hab
    exact (key τ w.embedding hab.2 w hw).1 rfl
  · intro hab
    exact (key τ _ hab.2 w hw).2 rfl

end ArtinGaloisProofs.ConjugateForm
