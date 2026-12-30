import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Shapiro.InducedToCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open CategoryTheory Limits Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.Cx.Lc

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)
  {R : Type} [CommRing R] {S : Set (Pl K)} {J : Subgroup (GA K N)} (W : Rep.{0} R J) (H : Subgroup (GeneralLinearOver K N))
  (g : GA K N)

theorem coef_apply_mem (f : coef S (cong p K N) (typedJ S J W)) : (f : GA K N → W) g ∈ V p S J W g := ⟨f, rfl⟩

def tf (f : coef S (cong p K N) (typedJ S J W)) (x : H) : Representation.IndV (lvl X S J H g).subtype (ρV X W H g) :=
  Representation.IndV.mk (lvl X S J H g).subtype (ρV X W H g) x
    ⟨(coefAct X S (typedJ S J W) H x f : GA K N → W) g, coef_apply_mem W g _⟩

theorem tf_eq_of_rightRel (f : coef S (cong p K N) (typedJ S J W)) (a b : H) (hab : QuotientGroup.rightRel (lvl X S J H g) a b) :
    tf X W H g f a = tf X W H g f b := by
  rw [QuotientGroup.rightRel_apply] at hab
  set γ : lvl X S J H g := ⟨b * a⁻¹, hab⟩
  have e1 : b = (γ : H) * a := by simp [γ]
  rw [e1]
  have hv : (⟨(coefAct X S (typedJ S J W) H ((γ : H) * a) f : GA K N → W) g,
      coef_apply_mem W g _⟩ : V p S J W g) =
      ρV X W H g γ ⟨(coefAct X S (typedJ S J W) H a f : GA K N → W) g, coef_apply_mem W g _⟩ := by
    apply Subtype.ext
    rw [map_mul, Module.End.mul_apply]
    show (coefAct X S (typedJ S J W) H (γ : H) (coefAct X S (typedJ S J W) H a f) : GA K N → W) g =
      W.ρ (lvlHom X S J H g γ) ((coefAct X S (typedJ S J W) H a f : GA K N → W) g)
    exact ev_act X W H g γ _
  unfold tf
  rw [hv]
  simp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [← Representation.Coinvariants.mk_self_apply _ γ]
  simp [Representation.tprod_apply, Representation.ofMulAction_single]

def cosetInducedTerm (f : coef S (cong p K N) (typedJ S J W)) :
    Quotient (QuotientGroup.rightRel (lvl X S J H g)) → Representation.IndV (lvl X S J H g).subtype (ρV X W H g) :=
  Quotient.lift (tf X W H g f) (tf_eq_of_rightRel X W H g f)

def kappa : Quotient (QuotientGroup.rightRel (lvl X S J H g)) → GA K N ⧸ LevelMulCongruenceOff p S J :=
  Quotient.lift (fun x : H => (((X.emb (x : GeneralLinearOver K N))⁻¹ * g : GA K N) : GA K N ⧸ LevelMulCongruenceOff p S J)) fun a b hab => by
    have hab : b * a⁻¹ ∈ lvl X S J H g := QuotientGroup.rightRel_apply.1 hab
    apply QuotientGroup.eq.2
    have := inv_mem ((mem_lvl X).1 hab)
    simpa [mul_assoc, map_mul, map_inv] using this

theorem kappa_inj : Function.Injective (kappa X H g (p := p) (S := S) (J := J)) := by
  intro a b
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  intro e
  have e' := QuotientGroup.eq.1 e
  have hm : a * b⁻¹ ∈ lvl X S J H g := by
    rw [mem_lvl X]
    simpa [mul_assoc, map_mul, map_inv] using e'
  exact (Quotient.sound (QuotientGroup.rightRel_apply.2 hm)).symm

theorem apply_ne_zero_of_tf_ne_zero (f : coef S (cong p K N) (typedJ S J W)) (x : H) (hx : tf X W H g f x ≠ 0) :
    (f : GA K N → W) ((X.emb (x : GeneralLinearOver K N))⁻¹ * g) ≠ 0 := by
  intro k
  apply hx
  unfold tf
  have : (⟨(coefAct X S (typedJ S J W) H x f : GA K N → W) g, coef_apply_mem W g _⟩ : V p S J W g) = 0 :=
    Subtype.ext k
  rw [this, map_zero]

theorem hasFiniteSupport_cosetInducedTerm [NeZero p] (h : IsCompactOpenSubgroupAt S J) (f : coef S (cong p K N) (typedJ S J W)) :
    Function.HasFiniteSupport (cosetInducedTerm X W H g f) := by
  obtain ⟨F, hF⟩ := finite_cosets h f.2
  refine ((F.finite_toSet.preimage (kappa_inj X H g).injOn)).subset ?_
  intro q hq
  induction q using Quotient.inductionOn with | h x => ?_
  exact hF _ (apply_ne_zero_of_tf_ne_zero X W H g f x hq)

theorem inducedTerm_add (f f' : coef S (cong p K N) (typedJ S J W)) (x : H) :
    tf X W H g (f + f') x = tf X W H g f x + tf X W H g f' x := by
  unfold tf
  rw [← map_add]
  congr 1

theorem inducedTerm_smul (r : R) (f : coef S (cong p K N) (typedJ S J W)) (x : H) :
    tf X W H g (r • f) x = r • tf X W H g f x := by
  unfold tf
  rw [← map_smul]
  congr 1

theorem cosetInducedTerm_add (f f' : coef S (cong p K N) (typedJ S J W)) (q) :
    cosetInducedTerm X W H g (f + f') q = cosetInducedTerm X W H g f q + cosetInducedTerm X W H g f' q := by
  induction q using Quotient.inductionOn with | h x => exact inducedTerm_add X W H g f f' x

theorem cosetInducedTerm_smul (r : R) (f : coef S (cong p K N) (typedJ S J W)) (q) :
    cosetInducedTerm X W H g (r • f) q = r • cosetInducedTerm X W H g f q := by
  induction q using Quotient.inductionOn with | h x => exact inducedTerm_smul X W H g r f x

def shift (x₀ : H) : Quotient (QuotientGroup.rightRel (lvl X S J H g)) ≃ Quotient (QuotientGroup.rightRel (lvl X S J H g)) :=
  Quotient.congr (Equiv.mulRight x₀) fun a b => by
    simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulRight, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem cosetInducedTerm_act (x₀ : H) (f : coef S (cong p K N) (typedJ S J W)) (q) :
    cosetInducedTerm X W H g (coefAct X S (typedJ S J W) H x₀ f) q =
      Representation.ind (lvl X S J H g).subtype (ρV X W H g) x₀ (cosetInducedTerm X W H g f (shift X H g x₀ q)) := by
  induction q using Quotient.inductionOn with | h x => ?_
  simp only [cosetInducedTerm, shift, Quotient.congr_mk, Quotient.lift_mk, Equiv.coe_mulRight]
  unfold tf
  rw [Representation.ind_mk, mul_inv_cancel_right]
  congr 2
  rw [map_mul, Module.End.mul_apply]

variable [NeZero p] (h : IsCompactOpenSubgroupAt S J)

def ThetaL : coef S (cong p K N) (typedJ S J W) →ₗ[R] Representation.IndV (lvl X S J H g).subtype (ρV X W H g) where
  toFun f := ∑ᶠ q, cosetInducedTerm X W H g f q
  map_add' f f' := by
    simp only [cosetInducedTerm_add]
    exact finsum_add_distrib (hasFiniteSupport_cosetInducedTerm X W H g h f) (hasFiniteSupport_cosetInducedTerm X W H g h f')
  map_smul' r f := by
    simp only [cosetInducedTerm_smul, RingHom.id_apply]
    exact (map_finsum (DistribSMul.toAddMonoidHom _ r) (hasFiniteSupport_cosetInducedTerm X W H g h f)).symm

def Θg : coefRep X S (typedJ S J W) H ⟶ Rep.ind (lvl X S J H g).subtype (LevelCoefficientRep₂ X W H g) :=
  Rep.ofHom ⟨ThetaL X W H g h, fun x₀ => by
    ext f
    simp only [LinearMap.coe_comp, Function.comp_apply]
    show ∑ᶠ q, cosetInducedTerm X W H g (coefAct X S (typedJ S J W) H x₀ f) q =
      Representation.ind (lvl X S J H g).subtype (ρV X W H g) x₀ (∑ᶠ q, cosetInducedTerm X W H g f q)
    simp only [cosetInducedTerm_act]
    rw [finsum_comp_equiv (shift X H g x₀) (f := fun q => Representation.ind (lvl X S J H g).subtype (ρV X W H g) x₀ (cosetInducedTerm X W H g f q)),
      map_finsum _ (hasFiniteSupport_cosetInducedTerm X W H g h f)]⟩

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
