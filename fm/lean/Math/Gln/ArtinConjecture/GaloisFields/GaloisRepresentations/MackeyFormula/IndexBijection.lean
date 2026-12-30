import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MackeyFormulaFamilies
open ArtinGalois.Par ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem tr_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by
  subst h; rfl

theorem tr_res {x y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U : WD y n} (h : WD.IsRes e V U)
    {g' : y.W} {g : x.W} (hg : e.Im g' g) : U.tr g' = V.tr g := by
  obtain ⟨X, -, hX⟩ := h
  have h1 := hX g' g hg
  have h2 : U.ρ g' = X.val * V.ρ g * X⁻¹.val := by
    rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  unfold WD.tr
  rw [h2, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem mk_ext {x y z t : LocalCorrespondence.LF} (e₂ : LocalCorrespondence.Ext x y) (e' : LocalCorrespondence.Ext y t) (e₃ : LocalCorrespondence.Ext z t) (e₄ : LocalCorrespondence.Ext x z)
    (hf : ∀ a, e'.f (e₂.f a) = e₃.f (e₄.f a)) :
    ∃ e : LocalCorrespondence.Ext x z, ∀ a, e.b a = e₃.b.symm (e'.b (e₂.b a)) := by
  refine ⟨⟨e₄.f, e₄.cont, e₂.b.trans (e'.b.trans e₃.b.symm), fun a => ?_⟩, fun a => rfl⟩
  simp only [RingEquiv.trans_apply]
  rw [e₂.comm, e'.comm, hf, ← e₃.comm, RingEquiv.symm_apply_apply]

theorem agree {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {t : LocalCorrespondence.LF}
    (f₁ f₂ : (lf v).K →+* t.K) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h : ∀ a : F, f₁ (algebraMap F _ a) = f₂ (algebraMap F _ a)) : ∀ a, f₁ a = f₂ a :=
  congrFun ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap F v).equalizer h₁ h₂ (funext h))

theorem under_tower {F K₁ K₂ M : Type} [Field F] [NumberField F] [Field K₁] [NumberField K₁] [Field K₂]
    [NumberField K₂] [Field M] [NumberField M] [Algebra F K₁] [Algebra F K₂] [Algebra K₁ M] [Algebra K₂ M]
    (hc : ∀ x : F, algebraMap K₁ M (algebraMap F K₁ x) = algebraMap K₂ M (algebraMap F K₂ x)) (t : RamanujanSelberg.Pl M) :
    (t.under (𝓞 K₁)).under (𝓞 F) = (t.under (𝓞 K₂)).under (𝓞 F) := by
  ext1
  simp only [IsDedekindDomain.HeightOneSpectrum.under, Ideal.under, Ideal.comap_comap]
  congr 1
  ext x
  exact hc (x : F)

theorem sum_match {ι X M : Type} [Fintype ι] [Fintype X] [AddCommMonoid M] {Y : ι → Type} [∀ i, Fintype (Y i)]
    (P : X → Prop) (Q : ∀ i, Y i → Prop) (T : X → M) (T' : ∀ i, Y i → M) (E : ∀ i, Y i → X)
    (ha : ∀ i y, Q i y → P (E i y) ∧ T' i y = T (E i y))
    (hb : ∀ i j y y', Q i y → Q j y' → E i y = E j y' → (⟨i, y⟩ : Σ i, Y i) = ⟨j, y'⟩)
    (hc : ∀ x, P x → ∃ i y, Q i y ∧ E i y = x) :
    ∑ᶠ x ∈ {x | P x}, T x = ∑ i, ∑ᶠ y ∈ {y | Q i y}, T' i y := by
  have fs : ∀ {α : Type} [Fintype α] (s : Set α) (f : α → M), ∑ᶠ a ∈ s, f a = ∑ a : s, f a := by
    intro α _ s f
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  rw [fs]
  simp_rw [fs]
  rw [← Fintype.sum_sigma (fun p : Σ i, {y // y ∈ {y | Q i y}} => T' p.1 p.2)]
  refine (Fintype.sum_bijective (fun p : Σ i, {y // y ∈ {y | Q i y}} => (⟨E p.1 p.2.1, (ha _ _ p.2.2).1⟩ : {x // x ∈ {x | P x}}))
    ⟨fun p q hpq => ?_, fun x => ?_⟩ _ _ fun p => (ha _ _ p.2.2).2).symm
  · obtain ⟨i, y, hy⟩ := p
    obtain ⟨j, y', hy'⟩ := q
    have := hb i j y y' hy hy' (congrArg Subtype.val hpq)
    rw [Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h⟩ := this
    obtain rfl := eq_of_heq h
    rfl
  · obtain ⟨i, y, hy, he⟩ := hc x.1 x.2
    exact ⟨⟨i, y, hy⟩, Subtype.ext he⟩
end ArtinGaloisProofs.MackeyFormulaFamilies
