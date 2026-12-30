import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.SplitImaginaryQuadratic
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.KrasnerGlobalisation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CompositumNorms
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.AlbertBrauerHasseNoether
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicExtensionChoice
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain WeilDeligneTheory.F
namespace SimpleTraceFormula.Aux
variable {m : ℕ} [NeZero m]

theorem phi_spec (x : Pt) : IsPhiL x (localArtinMap₂ x) := Classical.epsilon_spec (ClassFieldsTheory.reciprocity_main_statements.lr x).exists

theorem one_mem_normGroup {x y : Pt} (h : x.IsLocalExtension y) : (1 : x.Kˣ) ∈ x.LocalNormGroup y := by
  obtain ⟨f, hf, -⟩ := F.ext x y h
  refine ⟨1, ?_⟩
  have hE : ∃ f, x.IsExt y f := ⟨f, hf⟩
  rw [Pt.nm, dif_pos hE]
  simp

theorem toAb_surj {H : Subgroup G} (c : Ab H) : ∃ g : H, toAb g = c := QuotientGroup.mk_surjective c

theorem ep_eq_of_toAb_eq {x : Pt} {u v : x.D} (h : toAb u = toAb v) : ClassFieldsTheory.R.ep m (u : G) = ClassFieldsTheory.R.ep m (v : G) := by
  have h1 : (toAb (u⁻¹ * v) : Ab x.D) = 1 := by
    change (QuotientGroup.mk (u⁻¹ * v) : Ab x.D) = 1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    change (toAb u)⁻¹ * toAb v = 1
    rw [h, inv_mul_cancel]
  have h2 := ((phi_spec x).2 (BrauerLocalSplitting.cyclotomicPoint x m) BrauerLocalSplitting.cyclotomicPoint_abelian).1 1 (u⁻¹ * v) (by rw [map_one, h1])
  have h3 := h2.2 (one_mem_normGroup BrauerLocalSplitting.le_cyclotomicPoint)
  have h4 : ((u⁻¹ * v : x.D) : G) ∈ Gal (BrauerLocalSplitting.cyclotomicPoint x m).k := h3.2
  rw [BrauerLocalSplitting.gal_cyclotomicPoint] at h4
  have h5 := ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.2 h4.2
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_one] at h5
  exact h5

theorem cyclotomicCharacter_artin_eq_frobenius_pow (x : Pt) (hm : ClassFieldsTheory.R.Out m x.P) (b : x.Kˣ) (g : x.D) (hb : localArtinMap₂ x b = toAb g) {φ : G}
    (hφ : IsFrob x.k x.P φ) : ClassFieldsTheory.R.ep m (g : G) = ClassFieldsTheory.R.ep m φ ^ F.od b := by
  have := x.max
  obtain ⟨π, hπ⟩ := F.ex_pi x.v
  obtain ⟨g₁, e₁⟩ := toAb_surj (localArtinMap₂ x π)
  have unif : ∀ (a : x.Kˣ), F.od a = 1 → x.Unif a := fun a ha => by
    have := F.completion_valued_eq_exp_neg_ord₂ a
    rw [ha] at this
    exact this
  have fr : ∀ (a : x.Kˣ) (g' : x.D), F.od a = 1 → localArtinMap₂ x a = toAb g' → ClassFieldsTheory.R.ep m (g' : G) = ClassFieldsTheory.R.ep m φ := fun a g' ha h =>
    Units.ext (by rw [ClassFieldsTheory.R.modCyclotomicChar_frobenius hm ((phi_spec x).1 a g' (unif a ha) h), ClassFieldsTheory.R.modCyclotomicChar_frobenius hm hφ])
  let b' := b * π ^ (1 - F.od b)
  have hb' : F.od b' = 1 := by
    rw [F.completion_ord_mul, F.completion_ord_zpow, hπ]; ring
  obtain ⟨g₂, e₂⟩ := toAb_surj (localArtinMap₂ x b')
  have e : b = b' * π ^ (F.od b - 1) := by
    simp only [b', mul_assoc, ← zpow_add]; simp
  have e₃ : toAb g = toAb (g₂ * g₁ ^ (F.od b - 1)) := by
    rw [← hb]
    conv_lhs => rw [e]
    rw [map_mul, map_zpow, ← e₁, ← e₂]
    rfl
  rw [ep_eq_of_toAb_eq e₃, Subgroup.coe_mul, map_mul, fr b' g₂ hb' e₂.symm, Subgroup.coe_zpow, map_zpow, fr π g₁ hπ e₁.symm,
    ← zpow_one_add]
  simp
end SimpleTraceFormula.Aux
end
section
open scoped NumberField Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain WeilDeligneTheory.F
open AdelicSymplecticBasics (Fv)
namespace SimpleTraceFormula.Aux
variable {m : ℕ} [NeZero m]

theorem glob_a {E M : Fld} [NumberField E] (hab : AbG E M) (hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal E ∧ ClassFieldsTheory.R.ep m g = 1)
    {v₁ v₂ : HeightOneSpectrum (𝓞 E)} {P₁ P₂ : Ideal Zb} (hP₁ : P₁.IsMaximal) (hP₂ : P₂.IsMaximal)
    (ho₁ : P₁.under (𝓞 E) = v₁.asIdeal) (ho₂ : P₂.under (𝓞 E) = v₂.asIdeal) (hne : v₁ ≠ v₂)
    (hm₁ : ClassFieldsTheory.R.Out m P₁) (hm₂ : ClassFieldsTheory.R.Out m P₂) (hq : GaloisComparison.qq E P₁ = GaloisComparison.qq E P₂)
    (b₁ : (v₁.adicCompletion E)ˣ) (b₂ : (v₂.adicCompletion E)ˣ) (hod : F.od b₁ = F.od b₂) :
    ∃ (u : Eˣ) (c : IdeleGroup₄ E), c ∈ NmI E M ∧ evI v₁ (principalIdele₄ E u) * evI v₁ c = b₁ ∧ evI v₂ (principalIdele₄ E u) * evI v₂ c = b₂⁻¹ ∧
      ∀ w, w ≠ v₁ → w ≠ v₂ → evI w (principalIdele₄ E u) * evI w c = 1 := by
  let x₁ : Pt := ⟨E, inferInstance, v₁, P₁, hP₁, ho₁⟩
  let x₂ : Pt := ⟨E, inferInstance, v₂, P₂, hP₂, ho₂⟩
  have hφ : IsPhiG E (globalArtinMap₂ E) := Classical.epsilon_spec (ClassFieldsTheory.reciprocity_main_statements.gr E).1.exists
  obtain ⟨a₁, A₁⟩ := exists_isLocalIdeleAtFinitePlace v₁ b₁
  obtain ⟨a₂, A₂⟩ := exists_isLocalIdeleAtFinitePlace v₂ b₂⁻¹
  obtain ⟨g₁, e₁⟩ := toAb_surj (localArtinMap₂ x₁ b₁)
  obtain ⟨g₂, e₂⟩ := toAb_surj (localArtinMap₂ x₂ b₂⁻¹)
  have f₁ := hφ.2.1 v₁ P₁ hP₁ ho₁ b₁ a₁ g₁ A₁ e₁.symm
  have f₂ := hφ.2.1 v₂ P₂ hP₂ ho₂ b₂⁻¹ a₂ g₂ A₂ e₂.symm
  let g : Gal E := ⟨g₁, g₁.2.2⟩ * ⟨g₂, g₂.2.2⟩
  have hg : globalArtinMap₂ E (a₁ * a₂) = toAb g := by rw [map_mul, f₁, f₂]; rfl
  have := hP₁
  have := hP₂
  obtain ⟨φ₁, hφ₁⟩ := ex_frob E P₁
  obtain ⟨φ₂, hφ₂⟩ := ex_frob E P₂
  have q₁ := cyclotomicCharacter_artin_eq_frobenius_pow x₁ hm₁ b₁ g₁ e₁.symm hφ₁
  have q₂ := cyclotomicCharacter_artin_eq_frobenius_pow x₂ hm₂ b₂⁻¹ g₂ e₂.symm hφ₂
  have hQ : ClassFieldsTheory.R.ep m φ₁ = ClassFieldsTheory.R.ep m φ₂ := Units.ext (by rw [ClassFieldsTheory.R.modCyclotomicChar_frobenius hm₁ hφ₁, ClassFieldsTheory.R.modCyclotomicChar_frobenius hm₂ hφ₂, hq])
  have hinv : F.od b₂⁻¹ = - F.od b₂ := by
    have := F.completion_ord_zpow b₂ (-1)
    simpa using this
  have mem : (g : G) ∈ Gal M := (hM _).2 ⟨g.2, by
    change ClassFieldsTheory.R.ep m ((g₁ : G) * (g₂ : G)) = 1
    rw [map_mul, q₁, q₂, hinv, hod, hQ, zpow_neg, mul_inv_cancel]⟩
  obtain ⟨u, c, hc, e⟩ := (((ClassFieldsTheory.reciprocity_main_statements.gr E).2.2 M hab).1 (a₁ * a₂) g hg).1 mem
  refine ⟨u, c, hc, ?_, ?_, fun w h1 h2 => ?_⟩
  · rw [← map_mul, ← e, map_mul, A₁.self, A₂.ne hne, mul_one]
  · rw [← map_mul, ← e, map_mul, A₂.self, A₁.ne hne.symm, one_mul]
  · rw [← map_mul, ← e, map_mul, A₁.ne h1, A₂.ne h2, one_mul]

theorem glob_norm (nmc : LocalNormFromTensor) {E M : Fld} [NumberField E] (h : GalOver E M) (fd : FiniteDimensional ℚ M) (hab : AbG E M)
    (hM : ∀ g, g ∈ Gal M ↔ g ∈ Gal E ∧ ClassFieldsTheory.R.ep m g = 1)
    {v₁ v₂ : HeightOneSpectrum (𝓞 E)} {P₁ P₂ : Ideal Zb} (hP₁ : P₁.IsMaximal) (hP₂ : P₂.IsMaximal)
    (ho₁ : P₁.under (𝓞 E) = v₁.asIdeal) (ho₂ : P₂.under (𝓞 E) = v₂.asIdeal) (hne : v₁ ≠ v₂)
    (hm₁ : ClassFieldsTheory.R.Out m P₁) (hm₂ : ClassFieldsTheory.R.Out m P₂) (hq : GaloisComparison.qq E P₁ = GaloisComparison.qq E P₂)
    (b₁ : (Fv E v₁)ˣ) (b₂ : (Fv E v₂)ˣ) (hod : F.od b₁ = F.od b₂) :
    letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
    ∃ a : E, a ≠ 0 ∧ (∃ t : Fv E v₁ ⊗[E] M, algebraMap E (Fv E v₁) a = b₁ * Algebra.norm (Fv E v₁) t) ∧
      (∃ t : Fv E v₂ ⊗[E] M, algebraMap E (Fv E v₂) a = (b₂ : Fv E v₂)⁻¹ * Algebra.norm (Fv E v₂) t) ∧
      ∀ w, w ≠ v₁ → w ≠ v₂ → ∃ t : Fv E w ⊗[E] M, Algebra.norm (Fv E w) t = algebraMap E (Fv E w) a := by
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
  have hod' : F.od b₁⁻¹ = F.od b₂⁻¹ := by
    have a := F.completion_ord_zpow b₁ (-1)
    have b := F.completion_ord_zpow b₂ (-1)
    simp only [zpow_neg, zpow_one] at a b
    rw [a, b, hod]
  obtain ⟨u, c, hc, c₁, c₂, c₃⟩ := glob_a hab hM hP₁ hP₂ ho₁ ho₂ hne hm₁ hm₂ hq b₁⁻¹ b₂⁻¹ hod'
  have loc : ∀ w (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 E) = w.asIdeal),
      ∃ t : Fv E w ⊗[E] M, Algebra.norm (Fv E w) t = (evI w c : Fv E w) := fun w P hP ho => by
    obtain ⟨b, hb⟩ := hc.1 w P hP ho (ptP M fd P hP) ⟨h.1, rfl⟩ rfl
    obtain ⟨t, ht⟩ := nmc E M h fd w P hP ho b
    exact ⟨t, ht.trans hb.symm⟩
  have key : ∀ (w) (β : (Fv E w)ˣ), evI w (principalIdele₄ E u) * evI w c = β →
      algebraMap E (Fv E w) (u⁻¹ : Eˣ) = (β : Fv E w)⁻¹ * (evI w c : Fv E w) := fun w β e => by
    rw [ideleComponent_principalIdele₂] at e
    have e' := congrArg Units.val e
    rw [Units.val_mul] at e'
    change algebraMap E (Fv E w) (u : E) * _ = _ at e'
    have h0 : algebraMap E (Fv E w) (u : E) ≠ 0 := (map_ne_zero _).2 u.ne_zero
    have h1 : (evI w c : Fv E w) ≠ 0 := (evI w c).ne_zero
    rw [Units.val_inv_eq_inv_val, map_inv₀, ← e']
    field_simp
  refine ⟨(u⁻¹ : Eˣ), Units.ne_zero _, ?_, ?_, fun w h1 h2 => ?_⟩
  · obtain ⟨t, ht⟩ := loc v₁ P₁ hP₁ ho₁
    refine ⟨t, ?_⟩
    rw [ht, key _ _ c₁]
    simp
  · obtain ⟨t, ht⟩ := loc v₂ P₂ hP₂ ho₂
    refine ⟨t, ?_⟩
    rw [ht, key _ _ c₂]
    simp
  · obtain ⟨t, ht⟩ := loc w _ (exists_over E w).choose_spec.1 (exists_over E w).choose_spec.2
    refine ⟨t, ?_⟩
    rw [ht, key _ _ (c₃ w h1 h2)]
    simp
end SimpleTraceFormula.Aux
end
section
open scoped NumberField Pointwise Classical IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain WeilDeligneTheory.F NumberField
namespace SimpleTraceFormula.Aux

theorem res_aut (A : Fld) (s : G) (h : ∀ g ∈ Gal A, s * g * s⁻¹ ∈ Gal A ∧ s⁻¹ * g * s ∈ Gal A) :
    ∃ r : A ≃+* A, ∀ a : A, ((r a : A) : Qb) = s a := by
  have ss : ∀ y : Qb, s (s⁻¹ y) = y := fun y => by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have ss' : ∀ y : Qb, s⁻¹ (s y) = y := fun y => by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  have m1 : ∀ a ∈ A, s a ∈ A := fun a ha => mem_of_fixed fun g hg => by
    have := mem_Gal.1 (h g hg).2 a ha
    simp only [AlgEquiv.mul_apply] at this
    have e := congrArg s this
    rwa [ss] at e
  have m2 : ∀ a ∈ A, s⁻¹ a ∈ A := fun a ha => mem_of_fixed fun g hg => by
    have := mem_Gal.1 (h g hg).1 a ha
    simp only [AlgEquiv.mul_apply] at this
    have e := congrArg (⇑(s⁻¹ : G)) this
    rwa [ss'] at e
  exact ⟨{ toFun := fun a => ⟨s a, m1 a a.2⟩
           invFun := fun a => ⟨s⁻¹ a, m2 a a.2⟩
           left_inv := fun a => Subtype.ext (ss' a)
           right_inv := fun a => Subtype.ext (ss a)
           map_mul' := fun a b => Subtype.ext (by simp)
           map_add' := fun a b => Subtype.ext (by simp) }, fun a => rfl⟩

theorem res_hom (galoisOver : GaloisAlongInclusion) {E M : Fld} (h : GalOver E M) (fM : FiniteDimensional ℚ M) :
    letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
    ∃ R : Gal E →* (M ≃ₐ[E] M), Function.Surjective R ∧ ∀ (g : Gal E) (a : M), ((R g a : M) : Qb) = (g : G) a := by
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
  haveI : IsGalois E M := galoisOver E M h fM
  haveI : IsScalarTower E M Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsGalois E Qb := IsGalois.tower_top_of_isGalois ℚ E Qb
  let e : Gal E ≃* (Qb ≃ₐ[E] Qb) := IntermediateField.fixingSubgroupEquiv E
  refine ⟨(AlgEquiv.restrictNormalHom M).comp e.toMonoidHom,
    (AlgEquiv.restrictNormalHom_surjective Qb).comp e.surjective, fun g a => ?_⟩
  exact AlgEquiv.restrictNormal_commutes (e g) M a

section
variable {x : Pt} {n m : ℕ} [NeZero m] {E M : Fld} {τ φ : G}

theorem aut_data (galoisOver : GaloisAlongInclusion) (d : Fd x n m E M τ φ) (hm : ClassFieldsTheory.R.Out m x.P) :
    letI : Algebra E M := (IntermediateField.inclusion d.go.1).toRingHom.toAlgebra
    ∃ (σ : M ≃ₐ[E] M) (T : M ≃+* M) (t : E ≃+* E) (ζ : M), Module.finrank E M = n ∧
      (∀ ρ, ρ ∈ Subgroup.zpowers σ) ∧ (∀ e, T (algebraMap E M e) = algebraMap E M (t e)) ∧
      (∀ a, T (σ a) = σ (T a)) ∧ (∀ e : E, (t e : Qb) = τ e) ∧ IsPrimitiveRoot ζ m ∧ E⟮ζ⟯ = ⊤ := by
  letI : Algebra E M := (IntermediateField.inclusion d.go.1).toRingHom.toAlgebra
  haveI : IsGalois E M := galoisOver E M d.go d.fM
  have := d.fE
  have := d.fM
  haveI : NumberField E := {}
  haveI : IsScalarTower ℚ E M := .of_algebraMap_eq fun q => ((IntermediateField.inclusion d.go.1).commutes q).symm
  haveI : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite ℚ E M
  obtain ⟨R, Rs, Rv⟩ := res_hom galoisOver d.go d.fM
  have := x.fd
  have := x.max
  have hφE : φ ∈ Gal E := d.D (WeilDeligneTheory.frob_loc d.frob)
  let φ' : Gal E := ⟨φ, hφE⟩
  have Rker : ∀ g : Gal E, R g = 1 ↔ (g : G) ∈ Gal M := fun g => ⟨fun e => mem_Gal.2 fun a ha => by
      have := Rv g ⟨a, ha⟩
      rw [e] at this
      exact this.symm, fun hg => AlgEquiv.ext fun a => Subtype.ext ((Rv g a).trans (mem_Gal.1 hg a a.2))⟩
  have hσ : ∀ ρ, ρ ∈ Subgroup.zpowers (R φ') := fun ρ => by
    obtain ⟨g, rfl⟩ := Rs ρ
    obtain ⟨j, hj⟩ := d.gen g g.2
    have : R ((φ' ^ j)⁻¹ * g) = 1 := (Rker _).2 ((d.hM _).2 ⟨Subtype.prop _, by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, map_mul, map_inv, map_zpow, hj]
      exact inv_mul_cancel _⟩)
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at this
    exact ⟨j, this⟩
  have ho : orderOf (R φ') = n := by
    refine Eq.trans (orderOf_eq_orderOf_iff.2 fun i => ?_) d.ord
    rw [← map_pow, Rker, Subgroup.coe_pow, d.hM, map_pow]
    exact ⟨fun h => h.2, fun h => ⟨pow_mem hφE i, h⟩⟩
  have hn' : Module.finrank E M = n :=
    (IsGalois.card_aut_eq_finrank E M).symm.trans ((orderOf_eq_card_of_forall_mem_zpowers hσ).symm.trans ho)
  obtain ⟨T, hT⟩ := res_aut M τ fun g hg => by
    obtain ⟨a, b⟩ := (d.hM g).1 hg
    refine ⟨(d.hM _).2 ⟨(d.nor g a).1, ?_⟩, (d.hM _).2 ⟨(d.nor g a).2, ?_⟩⟩
    · rw [map_mul, map_mul, b, mul_one, map_inv, mul_inv_cancel]
    · rw [map_mul, map_mul, b, mul_one, map_inv, inv_mul_cancel]
  obtain ⟨t, ht⟩ := res_aut E τ d.nor
  have hz : ClassFieldsTheory.R.ze m ∈ M := mem_of_fixed fun g hg =>
    mem_Gal_cyc.1 (ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 ((d.hM g).1 hg).2) _ (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one
  have prim : IsPrimitiveRoot (⟨_, hz⟩ : M) m :=
    (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity m).of_map_of_injective (f := algebraMap M Qb) (algebraMap M Qb).injective
  refine ⟨R φ', T, t, ⟨_, hz⟩, hn', hσ, fun e => Subtype.ext ?_, fun a => Subtype.ext ?_, ht, prim, ?_⟩
  · exact (hT _).trans (ht e).symm
  · have κ : τ⁻¹ * φ⁻¹ * τ * φ ∈ Gal M := by
      have h1 := (d.nor φ⁻¹ ((Gal E).inv_mem hφE)).2
      refine (d.hM _).2 ⟨(Gal E).mul_mem h1 hφE, ?_⟩
      simpa using BrauerLocalSplitting.ep_commutator_eq_one (m := m) τ⁻¹ φ⁻¹
    have e := mem_Gal.1 κ a a.2
    simp only [AlgEquiv.mul_apply] at e
    rw [hT, Rv, Rv, hT]
    have e2 := congrArg (fun y => φ (τ y)) e
    have s1 : ∀ (s : G) (y : Qb), s (s⁻¹ y) = y := fun s y => by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    simp only [s1] at e2
    exact e2
  · rw [← IsGalois.fixedField_fixingSubgroup (E⟮(⟨_, hz⟩ : M)⟯)]
    have : (E⟮(⟨_, hz⟩ : M)⟯).fixingSubgroup = ⊥ := by
      refine eq_bot_iff.2 fun ρ hρ => ?_
      obtain ⟨g, rfl⟩ := Rs ρ
      have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ _ (IntermediateField.mem_adjoin_simple_self E _)
      have h2 := congrArg Subtype.val h1
      rw [Rv] at h2
      have h3 : (ClassFieldsTheory.R.ep m (g : G) : ZMod m) = (1 : ℕ) := ClassFieldsTheory.R.modCyclotomicChar_eq_of_apply_eq_pow (by simpa using h2)
      exact (Rker g).2 ((d.hM _).2 ⟨g.2, Units.ext (by simpa using h3)⟩)
    rw [this, IntermediateField.fixedField_bot]
end
end SimpleTraceFormula.Aux
end
section
open scoped NumberField Pointwise Classical IntermediateField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory IsDedekindDomain NumberField DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction
open AdelicSymplecticBasics (Fv)
namespace SimpleTraceFormula.Aux

theorem od_eq_of_isometry {E : Type} [Field E] [NumberField E] {v w : HeightOneSpectrum (𝓞 E)} (c : Fv E v ≃+* Fv E w)
    (hc : ∀ a, ‖c a‖ = ‖a‖) (hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v) (b : (Fv E v)ˣ) (b' : (Fv E w)ˣ) (e : (b' : Fv E w) = c b) :
    F.od b' = F.od b := by
  have h1 := SymplecticTransfer.norm_of_val _ (F.completion_valued_eq_exp_neg_ord₂ b)
  have h2 := SymplecticTransfer.norm_of_val _ (F.completion_valued_eq_exp_neg_ord₂ b')
  rw [e, hc, h1, hq] at h2
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' h2
  omega

theorem under_place (E : Fld) [NumberField E] (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ w : HeightOneSpectrum (𝓞 E), P.under (𝓞 E) = w.asIdeal := by
  haveI : (P.under (𝓞 E)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 E), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField E)⟩, rfl⟩

theorem isTotallyComplex_of_no_real_embedding {E : Type} [Field E] [NumberField E] (h : ∀ f : E →+* ℝ, False) : IsTotallyComplex E :=
  ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun hv => h (InfinitePlace.embedding_of_isReal hv)⟩

section
variable {x : Pt} {n m : ℕ} [NeZero m] {E M : Fld} {τ φ : G}
theorem second (d : Fd x n m E M τ φ) [NumberField E] {w₂ : HeightOneSpectrum (𝓞 E)}
    (o₂ : (τ • x.P).under (𝓞 E) = w₂.asIdeal) (hP₂ : (τ • x.P).IsMaximal) :
    GaloisComparison.qq x.k (τ • x.P) = x.q ∧ GaloisComparison.qq E (τ • x.P) = x.q := by
  let y₂ : Pt := ⟨E, d.fE, w₂, τ • x.P, hP₂, o₂⟩
  have h : Ov x y₂ τ := ⟨d.le, d.tk, rfl⟩
  have hq := h.q
  refine ⟨hq, ?_⟩
  have D₂ : y₂.D = h.mid.D := by
    refine le_antisymm (inf_le_inf_left _ (Gal_anti d.le)) (le_inf inf_le_left fun g hg => ?_)
    have hg1 : g • τ • x.P = τ • x.P := hg.1
    have h1 : τ⁻¹ * g * τ ∈ x.D := ⟨by
      change (τ⁻¹ * g * τ) • x.P = x.P
      rw [mul_smul, mul_smul, hg1, inv_smul_smul], (Gal x.k).mul_mem ((Gal x.k).mul_mem ((Gal x.k).inv_mem d.tk) hg.2) d.tk⟩
    have h2 := (d.nor _ (d.D h1)).1
    have e : τ * (τ⁻¹ * g * τ) * τ⁻¹ = g := by group
    rwa [e] at h2
  exact (iso h.mid y₂ h.mid_le D₂).1.symm.trans hq
end

theorem aux_x (galoisOver : GaloisAlongInclusion) (nmc : LocalNormFromTensor) (x : Pt) {n : ℕ} {D : Type} [DivisionRing D] [Algebra x.K D]
    [FiniteDimensional x.K D] [Algebra.IsCentral x.K D] (hn : 1 < n) (hd : Module.finrank x.K D = n ^ 2) :
    ∃ (E : Fld) (_ : NumberField E) (_ : IsTotallyComplex E) (B : Type) (_ : DivisionRing B) (_ : Algebra E B)
      (_ : FiniteDimensional E B) (w₁ w₂ : HeightOneSpectrum (𝓞 E)) (e : x.K ≃+* Fv E w₁) (e' : D ≃+* LocalAlgebraAt B w₁),
      Algebra.IsCentral E B ∧ Module.finrank E B = n ^ 2 ∧ w₁ ≠ w₂ ∧ (∀ a, ‖e a‖ = ‖a‖) ∧ SymplecticTransfer.qv w₁ = SymplecticTransfer.qv x.v ∧
      (∀ a, e' (algebraMap _ _ a) = algebraMap _ _ (e a)) ∧ (∀ y : LocalAlgebraAt B w₂, y ≠ 0 → IsUnit y) ∧
      ∀ w, w ≠ w₁ → w ≠ w₂ → Nonempty (DefiniteUnitaryGroup.Spl B n w) := by
  have hn0 : 0 < n := by omega
  have mx := x.max
  have fx := x.fd
  have q2 : 1 < x.q := one_lt_residueCard₁₃ x.k x.P
  obtain ⟨m, hm⟩ : ∃ m, m = x.q ^ n - 1 := ⟨_, rfl⟩
  have m0 : 0 < m := by
    have := Nat.one_lt_pow hn0.ne' q2
    omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have ho := out_q x hn0 hm
  obtain ⟨E, M, τ, φ, d⟩ := ex_fd x hn0 hm
  have fE := d.fE
  have fM := d.fM
  haveI nfE : NumberField E := {}
  have tcE := isTotallyComplex_of_no_real_embedding d.tc
  have hP₂ := max_smul τ x.max
  obtain ⟨w₁, o₁⟩ := under_place E x.P x.max
  obtain ⟨w₂, o₂⟩ := under_place E _ hP₂
  let y₁ : Pt := ⟨E, d.fE, w₁, x.P, x.max, o₁⟩
  have le₁ : x.IsLocalExtension y₁ := ⟨d.le, rfl⟩
  have D₁ : y₁.D = x.D := le_antisymm (inf_le_inf_left _ (Gal_anti d.le)) (le_inf inf_le_left d.D)
  obtain ⟨hq₁, e, en, eq, -⟩ := iso x y₁ le₁ D₁
  have hq : GaloisComparison.qq E x.P = GaloisComparison.qq E (τ • x.P) := hq₁.symm.trans (second d o₂ hP₂).2.symm
  have hne : w₁ ≠ w₂ := fun h => by
    obtain ⟨b, hb⟩ := d.sep
    refine hb ?_
    have u : x.P.under (𝓞 E) = (τ • x.P).under (𝓞 E) := o₁.trans (h ▸ o₂.symm)
    change b ∈ x.P.under (𝓞 E) ↔ b ∈ (τ • x.P).under (𝓞 E)
    rw [u]
  have hm₂ : ClassFieldsTheory.R.Out m (τ • x.P) := fun h => ho (by
    have e0 : (m : Zb) = τ • (m : Zb) := (map_natCast (MulSemiringAction.toRingHom G Zb τ) m).symm
    rw [e0] at h
    exact Ideal.smul_mem_pointwise_smul_iff.1 h)
  letI algM : Algebra E M := (IntermediateField.inclusion d.go.1).toRingHom.toAlgebra
  obtain ⟨σ, T, t, ζ, hn', hσ, hT, hTσ, ht, pr, gen⟩ := aut_data galoisOver d ho
  haveI gal : IsGalois E M := galoisOver E M d.go d.fM
  haveI : IsScalarTower ℚ E M := .of_algebraMap_eq fun q => ((IntermediateField.inclusion d.go.1).commutes q).symm
  haveI : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite ℚ E M
  have ovr : AutomorphicRepresentationsGL.Over t w₁ w₂ := fun a => by
    rw [← o₁, ← o₂]
    change algebraMap (𝓞 E) Zb a ∈ x.P ↔ algebraMap (𝓞 E) Zb (RingOfIntegers.mapRingHom t.toRingHom a) ∈ τ • x.P
    have e0 : algebraMap (𝓞 E) Zb (RingOfIntegers.mapRingHom t.toRingHom a) = τ • algebraMap (𝓞 E) Zb a :=
      RingOfIntegers.ext (ht (a : E))
    rw [e0]
    exact Ideal.smul_mem_pointwise_smul_iff.symm
  obtain ⟨c₂, ci, cv⟩ := ovr.equiv
  letI alg₁ : Algebra (Fv E w₁) D := Algebra.compHom D (e.symm : Fv E w₁ →+* x.K)
  obtain ⟨fd₁, fr₁⟩ := fin_of_equiv (K := x.K) (K' := Fv E w₁) (V := D) e.symm fun _ _ => rfl
  have hd₁ : Module.finrank (Fv E w₁) D = n ^ 2 := fr₁.trans hd
  haveI cen₁ : Algebra.IsCentral (Fv E w₁) D := ⟨fun z hz => by
    have hz' : z ∈ Subalgebra.center x.K D := Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz)
    obtain ⟨k, hk⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hz')
    refine Algebra.mem_bot.2 ⟨e k, ?_⟩
    change algebraMap x.K D (e.symm (e k)) = z
    rw [e.symm_apply_apply]; exact hk⟩
  haveI : CharZero (Fv E w₁) := inferInstanceAs (CharZero y₁.K)
  obtain ⟨z, z1, z2, z3⟩ := BrauerLocalSplitting.unr_pt (x := y₁) (D := D) hn hd₁
  rw [← hq₁, ← hm] at z1 z2
  obtain ⟨j, hj, hz⟩ := cyclotomicEmbedsDivisionAlgebra_holds E M (Fv E w₁) D n m ζ z m0 hn' pr gen z1 z2 z3
  obtain ⟨a₁, a0, Hc⟩ := core (K₂ := Fv E w₂) hn' hσ hd₁ T t hT hTσ c₂ cv j hj ζ gen hz
  let b₁ : (Fv E w₁)ˣ := Units.mk0 a₁ a0
  let b₂ : (Fv E w₂)ˣ := Units.mk0 (c₂ a₁) ((map_ne_zero _).2 a0)
  have cn : ∀ a, ‖c₂ a‖ = ‖a‖ := fun a => ci.norm_map_of_map_zero (map_zero _) a
  have hod : F.od b₁ = F.od b₂ := (od_eq_of_isometry c₂ cn ovr.residue_card_eq_of_over b₁ b₂ rfl).symm
  obtain ⟨a, a_ne, ⟨s₁, e₁⟩, ⟨s₂, e₂⟩, rest⟩ :=
    glob_norm nmc d.go d.fM d.ab d.hM x.max hP₂ o₁ o₂ hne ho hm₂ hq b₁ b₂ hod
  obtain ⟨B, rB, aB, nB, ι, u, hP⟩ := exists_cyc hn' hσ a
  obtain ⟨⟨ψ⟩, hu⟩ := Hc B ι u a a_ne hP s₁ s₂ e₁ e₂
  obtain ⟨fdB, hdB⟩ := hP.dim hn' hσ a_ne
  have hcB := hP.central hn' hσ a_ne
  let _ : DivisionRing B := DivisionRing.ofIsUnitOrEqZero (div_desc _ hu)
  refine ⟨E, nfE, tcE, B, ‹_›, ‹_›, ‹_›, w₁, w₂, e, ψ.symm.toRingEquiv, hcB, hdB, hne, en, eq, fun k => ?_, hu,
    fun w h1 h2 => ?_⟩
  · have e0 : algebraMap x.K D k = algebraMap (Fv E w₁) D (e k) := by
      change _ = algebraMap x.K D (e.symm (e k))
      rw [e.symm_apply_apply]
    rw [e0]
    exact ψ.symm.commutes _
  · obtain ⟨y, hy⟩ := rest w h1 h2
    have := isSimpleRing_baseChange (E := E) (B := B) (Fv E w)
    exact hP.split _ hn' hσ a_ne hy
end SimpleTraceFormula.Aux
end
section
open scoped NumberField
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Fv)
namespace SimpleTraceFormula
open Aux
theorem aux_of (galoisOver : GaloisAlongInclusion) (nmc : LocalNormFromTensor) : GlobalDivisionAlgebraExists := by
  intro F _ _ v n D _ _ _ τ _ h0 hu hc hd hn
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := Fv F v) (by rw [hd]; positivity)
  letI DR : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun h => Or.inl (hu a h)
  obtain ⟨x, e, en, eq⟩ := completionIsPoint_holds F v
  letI alg : Algebra x.K D := Algebra.compHom D (e.symm : x.K →+* Fv F v)
  obtain ⟨fd₁, fr₁⟩ := fin_of_equiv (K := Fv F v) (K' := x.K) (V := D) e.symm fun _ _ => rfl
  haveI cen : Algebra.IsCentral x.K D := ⟨fun z hz => by
    have hz' : z ∈ Subalgebra.center (Fv F v) D := Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz)
    obtain ⟨k, hk⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hz')
    refine Algebra.mem_bot.2 ⟨e k, ?_⟩
    change algebraMap (Fv F v) D (e.symm (e k)) = z
    rw [e.symm_apply_apply]; exact hk⟩
  obtain ⟨E, nf, tc, B, dr, al, fd, w₁, w₂, e₁, e', cB, dB, hne, en₁, eq₁, ec, hu₂, sp⟩ :=
    aux_x galoisOver nmc x (D := D) hn (fr₁.trans hd)
  refine ⟨E, nf, tc, B, dr, al, fd, w₁, w₂, e.trans e₁, e', cB, dB, hne, fun a => ?_, eq₁.trans eq, fun a => ?_, hu₂, sp⟩
  · exact (en₁ _).trans (en a)
  · have e0 : algebraMap (Fv F v) D a = algebraMap x.K D (e a) := by
      change _ = algebraMap (Fv F v) D (e.symm (e a))
      rw [e.symm_apply_apply]
    rw [e0]
    exact ec _
end SimpleTraceFormula
end
section
open scoped NumberField Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F Polynomial IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem norm_claim (x : Pt) {m n : ℕ} [NeZero m] (hm : ClassFieldsTheory.R.Out m x.P)
    (hexp : ∀ g ∈ x.D, g ^ n ∈ (cyclotomicPoint x m).D) {y : Pt} (hxy : x.IsLocalExtension y) {fy : x.K →+* y.K} (hfy : x.IsExt y fy)
    (hyn : (letI := fy.toAlgebra; Module.finrank x.K y.K) = n) {f' : x.K →+* (cyclotomicPoint x m).K}
    (hf' : x.IsExt (cyclotomicPoint x m) f') (a : x.K) (a0 : a ≠ 0) :
    letI := fy.toAlgebra; letI := f'.toAlgebra;
    ∃ z : y.K ⊗[x.K] (cyclotomicPoint x m).K, Algebra.norm y.K z = algebraMap x.K y.K a := by
  letI := fy.toAlgebra
  letI := f'.toAlgebra
  have hab : x.Ab (cyclotomicPoint x m) := cyclotomicPoint_abelian
  obtain ⟨t, hyt, hx't, htD⟩ := ClassFieldsTheory.Loc.ex_sup (y := y) (y' := cyclotomicPoint x m) hxy.2.symm
  have hlr : LocRec := ClassFieldsTheory.reciprocity_main_statements.lr
  let ua : x.Kˣ := Units.mk0 a a0
  let ay : y.Kˣ := Units.map fy.toMonoidHom ua
  obtain ⟨g, hg⟩ := toAb_surj (localArtinMap₂ y ay)
  obtain ⟨h, hh⟩ := toAb_surj (localArtinMap₂ x ua)
  let g' : x.D := ⟨g, L.D_le hxy g.2⟩
  have hnorm : ((ua ^ n : x.Kˣ) : x.K) = x.nm y ay := by
    rw [localNorm_eq₂ hxy.1 ((isExt_iff hxy.1).1 hfy)]
    change a ^ n = Algebra.norm x.K (algebraMap x.K y.K a)
    rw [Algebra.norm_algebraMap, hyn]
  have h1 := locNorm' hlr x y hxy ay (ua ^ n) g g' rfl hnorm hg
  rw [map_pow, hh] at h1
  have h2 := ab_mem hab ((QuotientGroup.mk_pow _ _ _).trans h1).symm
  have hgx : (g : G) ∈ (cyclotomicPoint x m).D := by
    have h3 : ((h ^ n : x.D) : G) ∈ (cyclotomicPoint x m).D := by simpa using hexp h h.2
    have := mul_mem h3 (inv_mem h2)
    simpa [mul_assoc] using this
  have hgt : (g : G) ∈ t.D := by rw [htD]; exact ⟨g.2, hgx⟩
  have hyab : y.Ab t := ⟨hyt, fun a ha b hb => by
    rw [htD]
    exact Subgroup.mem_inf.2 ⟨y.D.mul_mem (y.D.mul_mem (y.D.mul_mem ha hb) (y.D.inv_mem ha)) (y.D.inv_mem hb),
      hab.2 a (L.D_le hxy ha) b (L.D_le hxy hb)⟩⟩
  obtain ⟨b, hb⟩ := (((phi_spec hlr y).2 t hyab).1 ay g hg).1 hgt
  obtain ⟨fyt, hfyt, -⟩ := WeilDeligneTheory.F.ext y t hyt
  obtain ⟨fxt', hfxt', -⟩ := WeilDeligneTheory.F.ext (cyclotomicPoint x m) t hx't
  letI := fyt.toAlgebra
  letI := fxt'.toAlgebra
  letI : Algebra x.K t.K := (fyt.comp fy).toAlgebra
  have : IsScalarTower x.K y.K t.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower x.K (cyclotomicPoint x m).K t.K := IsScalarTower.of_algebraMap_eq fun c => by
    have hxt := ClassFieldsTheory.Loc.le_tr hxy hyt
    obtain ⟨_, -, hu⟩ := WeilDeligneTheory.F.ext x t hxt
    exact DFunLike.congr_fun ((hu _ (ClassFieldsTheory.Loc.ext_comp hxy.1 hyt.1 hfy hfyt)).trans
      (hu _ (ClassFieldsTheory.Loc.ext_comp le_cyclotomicPoint.1 hx't.1 hf' hfxt')).symm) c
  have : FiniteDimensional y.K t.K := fin_ext hyt.1 hfyt
  have hnor : ∀ g ∈ y.D, ∀ h ∈ t.D, g * h * g⁻¹ ∈ t.D := fun g hg h hh => by
    have := hyab.2 g hg h (L.D_le hyt hh)
    simpa [mul_assoc] using mul_mem this hh
  obtain ⟨hG, r, rs, rk, -, rc⟩ := ClassFieldsTheory.locGal y t hyt hnor fyt hfyt
  have : FiniteDimensional x.K (cyclotomicPoint x m).K := fin_ext le_cyclotomicPoint.1 hf'
  have : IsGalois x.K (cyclotomicPoint x m).K := (ClassFieldsTheory.locGal x (cyclotomicPoint x m) le_cyclotomicPoint (fun g hg h hh => by
    have := hab.2 g hg h (L.D_le hab.1 hh)
    simpa [mul_assoc] using mul_mem this hh) f' hf').1
  obtain ⟨z, hz⟩ := conv_norm (E := x.K) (L := (cyclotomicPoint x m).K) (F := y.K) (F' := t.K) (fun δ hδ => by
    obtain ⟨g, rfl⟩ := rs δ
    refine (rk g).2 ?_
    rw [htD]
    refine Subgroup.mem_inf.2 ⟨g.2, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
    · change (g : G) ∈ Dec x.P; rw [hxy.2]; exact g.2.1
    change (g : G) ∈ Gal (cyclotomicPoint x m).k
    rw [gal_cyclotomicPoint]
    have hgk : (g : G) ∈ Gal x.k := fun c => (Subgroup.mem_inf.1 g.2).2 ⟨c, hxy.1 c.2⟩
    refine ⟨hgk, ClassFieldsTheory.R.modCyclotomicChar_eq_one_iff.1 (Units.ext ?_)⟩
    have hz1 : ClassFieldsTheory.R.ze m ^ m = 1 := (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one
    have hmem : ∀ j : ℕ, ClassFieldsTheory.R.ze m ^ j ∈ t.k := fun j => hx't.1 ((le_sup_right : cyc m ≤ x.k ⊔ cyc m)
      (IntermediateField.subset_adjoin ℚ _ (show (ClassFieldsTheory.R.ze m ^ j) ^ m = 1 by
        rw [← pow_mul, mul_comm, pow_mul, hz1, one_pow])))
    have e1 := rc g ⟨_, hmem 1⟩ ⟨_, hmem (ClassFieldsTheory.R.ep m g : ZMod m).val⟩ (by simpa using (ClassFieldsTheory.R.modCyclotomicChar_spec (g : G) hz1).symm)
    have e2 : algebraMap t.k t.K ⟨_, hmem 1⟩ = algebraMap (cyclotomicPoint x m).K t.K (algebraMap (cyclotomicPoint x m).k (cyclotomicPoint x m).K ⟨ClassFieldsTheory.R.ze m ^ 1,
        (le_sup_right : cyc m ≤ x.k ⊔ cyc m) (IntermediateField.subset_adjoin ℚ _ (by rw [pow_one]; exact hz1))⟩) :=
      (hfxt'.2 _ _ rfl).symm
    rw [e2, hδ, ← e2] at e1
    have e3 := congrArg Subtype.val ((algebraMap t.k t.K).injective e1)
    simp only [pow_one] at e3
    have := ClassFieldsTheory.R.modCyclotomicChar_eq_of_apply_eq_pow (m := m) (g := (g : G)) (n := 1) (by rw [pow_one]; exact (ClassFieldsTheory.R.modCyclotomicChar_spec (g : G) hz1).trans e3.symm)
    simpa using this) b
  refine ⟨z, hz.trans ?_⟩
  rw [← localNorm_eq₂ hyt.1 ((isExt_iff hyt.1).1 hfyt) b, ← hb]
  rfl
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped NumberField Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F Polynomial IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem core (x : Pt) {n : ℕ} {D : Type} [DivisionRing D] [Algebra x.K D] [FiniteDimensional x.K D]
    [Algebra.IsCentral x.K D] (hn : 1 < n) (hd : Module.finrank x.K D = n ^ 2) {P : x.K[X]} (hm : P.Monic)
    (hP : Irreducible P) (hdeg : P.natDegree = n) : ∃ b : D, aeval b P = 0 := by
  have hn0 : 0 < n := by omega
  obtain ⟨z, hz1, -, hz3⟩ := unr_pt hn hd
  have := x.max
  have hq0 : x.q ≠ 0 := by
    rw [Pt.q, ClassFieldsTheory.R.residueCard_eq_absNorm₄ x.ov]; exact fun h => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hq1 : x.q ≠ 1 := fun h => x.max.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [h] using q_mem x))
  have hqn : 1 < x.q ^ n := Nat.one_lt_pow hn0.ne' (by omega)
  haveI : NeZero (x.q ^ n - 1) := ⟨by omega⟩
  have hout : ClassFieldsTheory.R.Out (x.q ^ n - 1) x.P := fun h => by
    have h2 : ((x.q ^ n : ℕ) : Zb) ∈ x.P := by push_cast; exact Ideal.pow_mem_of_mem _ (q_mem x) n hn0
    have e : ((x.q ^ n - 1 : ℕ) : Zb) + 1 = ((x.q ^ n : ℕ) : Zb) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hqn.le]
    have h3 := x.P.sub_mem h2 h
    rw [← e, add_sub_cancel_left] at h3
    exact x.max.ne_top ((Ideal.eq_top_iff_one _).2 h3)
  obtain ⟨f', hf', -⟩ := WeilDeligneTheory.F.ext x (cyclotomicPoint x (x.q ^ n - 1)) le_cyclotomicPoint
  letI := f'.toAlgebra
  obtain ⟨hG, hfin, ⟨σ, hσ⟩, hexp⟩ := cyc_data hout dvd_rfl (Nat.pos_of_ne_zero hq0) hf'
  have hR := hasMatrixRepresentation_cyclotomicPoint z hz1 hn0 hd hz3 hf'
  obtain ⟨a, a0, ha⟩ := key (E := x.K) (F := x.K) (M := (cyclotomicPoint x (x.q ^ n - 1)).K) (φ := RingHom.id x.K)
    (D := D) hσ hn0 hd (by rwa [RingHom.comp_id])
  obtain ⟨y, fy, hxy, hfy, hyn, α, hα⟩ := krasner_pt x hm hP hdeg hn0
  letI := fy.toAlgebra
  have : FiniteDimensional x.K y.K := fin_ext hxy.1 hfy
  obtain ⟨w, hw⟩ := norm_claim x hout hexp hxy hfy hyn hf' a a0
  have hRy := (ha y.K).2 ⟨w, hw⟩
  rw [RingHom.comp_id] at hRy
  obtain ⟨G, -⟩ := exists_algHom_of_hasMatrixRepresentation hd hyn hRy
  exact ⟨G α, by rw [aeval_algHom_apply, hα, map_zero]⟩
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped NumberField Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory Polynomial IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem to_pt (F : Type) [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) :
    ∃ (x : Pt) (e : AdelicSymplecticBasics.Fv F v ≃+* x.K), (∀ c, ‖e c‖ = ‖c‖) ∧ SymplecticTransfer.qv x.v = SymplecticTransfer.qv v := by
  let ι : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := ι.fieldRange
  let σ : F ≃+* k := (AlgEquiv.ofInjectiveField ι).toRingEquiv
  have : FiniteDimensional ℚ k := (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  have : NumberField k := ⟨⟩
  let w : AdelicSymplecticBasics.Pl k := (AutomorphicRepresentationsGL.plE σ).symm v
  have hov : AutomorphicRepresentationsGL.Over σ v w := by
    have := AutomorphicRepresentationsGL.over_placeTransport σ w
    rwa [show AutomorphicRepresentationsGL.plE σ w = v from (AutomorphicRepresentationsGL.plE σ).apply_symm_apply v] at this
  obtain ⟨c, hc, -⟩ := hov.equiv
  exact ⟨ptV k w, c, fun a => hc.norm_map_of_map_zero (map_zero c) a, hov.residue_card_eq_of_over⟩
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F}
theorem root_in {n : ℕ} {D : Type} [DivisionRing D] [Algebra (AdelicSymplecticBasics.Fv F v) D] [FiniteDimensional (AdelicSymplecticBasics.Fv F v) D]
    [Algebra.IsCentral (AdelicSymplecticBasics.Fv F v) D] (hn : 0 < n) (hd : Module.finrank (AdelicSymplecticBasics.Fv F v) D = n ^ 2)
    {P : (AdelicSymplecticBasics.Fv F v)[X]} (hm : P.Monic) (hP : Irreducible P) (hdeg : P.natDegree = n) :
    ∃ b : D, aeval b P = 0 := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  swap
  · have : n = 1 := by omega
    subst this
    refine ⟨algebraMap _ D (-P.coeff 0), ?_⟩
    rw [hm.eq_X_add_C hdeg]; simp
  obtain ⟨x, e, -, -⟩ := to_pt F v
  letI : Algebra x.K D := Algebra.compHom D e.symm.toRingHom
  have halg : ∀ c, algebraMap x.K D c = algebraMap (AdelicSymplecticBasics.Fv F v) D (e.symm c) := fun _ => rfl
  let bs := (Module.finBasis (AdelicSymplecticBasics.Fv F v) D).mapCoeffs e (fun c d => by
    rw [show e c • d = e.symm (e c) • d from rfl, RingEquiv.symm_apply_apply])
  have : FiniteDimensional x.K D := Module.Finite.of_basis bs
  have hd' : Module.finrank x.K D = n ^ 2 := by rw [Module.finrank_eq_card_basis bs, Fintype.card_fin, hd]
  have : Algebra.IsCentral x.K D := ⟨fun z hz => by
    have := Algebra.IsCentral.out (K := AdelicSymplecticBasics.Fv F v) (D := D)
      (Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz))
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 this
    exact Algebra.mem_bot.2 ⟨e c, by rw [halg, RingEquiv.symm_apply_apply]⟩⟩
  obtain ⟨b, hb⟩ := core x h1 hd' (P := P.map (e : AdelicSymplecticBasics.Fv F v →+* x.K)) (hm.map _)
    (by simpa using (MulEquiv.irreducible_iff (f := (Polynomial.mapEquiv e).toMulEquiv) (x := P)).2 hP) (by rw [natDegree_map, hdeg])
  refine ⟨b, ?_⟩
  rw [aeval_def, eval₂_map] at hb
  rwa [aeval_def, show algebraMap (AdelicSymplecticBasics.Fv F v) D = (algebraMap x.K D).comp (e : AdelicSymplecticBasics.Fv F v →+* x.K) from
    RingHom.ext fun c => by rw [RingHom.comp_apply, halg]; simp]
end SimpleTraceFormula.BrauerLocalSplitting
namespace SimpleTraceFormula
open BrauerLocalSplitting
theorem emb : EllipticElementsEmbed := by
  intro F _ _ v n D _ _ _ τ _ hn hu hc hd g hg
  have : Nontrivial D := Module.nontrivial_of_finrank_pos (R := AdelicSymplecticBasics.Fv F v) (by rw [hd]; positivity)
  letI DR : DivisionRing D := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun h => Or.inl (hu a h)
  haveI := hc
  have hm : g.val.charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : g.val.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨b, hb⟩ := root_in hn hd hm hg hdeg
  have hc0 : g.val.charpoly.coeff 0 ≠ 0 := fun h => by
    have := (g.isUnit.map (Matrix.detMonoidHom)).ne_zero
    change g.val.det ≠ 0 at this
    rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero] at this
    exact this rfl
  have hb0 : b ≠ 0 := fun h => hc0 ((algebraMap (AdelicSymplecticBasics.Fv F v) D).injective (by
    rw [coeff_zero_eq_aeval_zero', ← h, hb, map_zero]))
  refine ⟨(hu b hb0).unit, hg.separable, ?_⟩
  obtain ⟨j, hj, hjn⟩ := Div.exists_isPrd_minpoly_pow hn hd b
  have hmin : minpoly (AdelicSymplecticBasics.Fv F v) b = g.val.charpoly := (minpoly.eq_of_irreducible_of_monic hg hb hm).symm
  rw [hmin] at hj hjn
  rw [hdeg] at hjn
  have : j = 1 := by
    have := Nat.eq_of_mul_eq_mul_right hn (hjn.trans (one_mul n).symm)
    exact this
  rw [this, pow_one] at hj
  exact hj
end SimpleTraceFormula
end
section
open scoped NumberField TensorProduct IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain
open AdelicSymplecticBasics (Fv)
namespace SimpleTraceFormula.Aux
theorem galoisOver : GaloisAlongInclusion := by
  intro E M h fd
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
  have := DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.gal_ext h
  let e : IntermediateField.extendScalars h.1 ≃ₐ[E] M :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact IsGalois.of_algEquiv e
theorem localNormFromTensor_holds : LocalNormFromTensor := by
  intro E M _ h fd v P hP ho b
  letI : Algebra E M := (IntermediateField.inclusion h.1).toRingHom.toAlgebra
  let x : Pt := ⟨E, inferInstance, v, P, hP, ho⟩
  let y : Pt := ptP M fd P hP
  have hxy : x.IsLocalExtension y := ⟨h.1, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y hxy
  letI := f.toAlgebra
  have hGal : IsGalois E M := galoisOver E M h fd
  have : IsScalarTower ℚ E M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite ℚ E M
  letI : Algebra E y.K := (f.comp (algebraMap E x.K)).toAlgebra
  have : IsScalarTower E x.K y.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra M y.K := RingHom.toAlgebra (algebraMap y.k y.K : M →+* y.K)
  have : IsScalarTower E M y.K := IsScalarTower.of_algebraMap_eq fun c =>
    hf.2 c (IntermediateField.inclusion h.1 c) rfl
  have : FiniteDimensional x.K y.K := fin_ext hxy.1 hf
  obtain ⟨hG, r, rs, rk, -, rc⟩ := ClassFieldsTheory.locGal x y hxy (fun g hg k hk => ⟨by
      have := hk.1; have := hg.1
      exact (Dec P).mul_mem ((Dec P).mul_mem hg.1 hk.1) ((Dec P).inv_mem hg.1),
    h.2 g hg.2 k hk.2⟩) f hf
  obtain ⟨t, ht⟩ := BrauerLocalSplitting.conv_norm (E := E) (L := M) (F := x.K) (F' := y.K) (fun δ hδ => by
    obtain ⟨g, rfl⟩ := rs δ
    refine (rk g).2 ⟨g.2.1, fun c => ?_⟩
    have hm : (g : G) (c : Qb) ∈ M := ClassFieldsTheory.I.map_mem h ⟨g, g.2.2⟩ c
    have e1 := rc g c ⟨_, hm⟩ rfl
    rw [show (r g) (algebraMap y.k y.K c) = c from hδ c] at e1
    exact (congrArg Subtype.val ((algebraMap y.k y.K).injective e1)).symm) b
  refine ⟨t, ht.trans ?_⟩
  rw [localNorm_eq₂ hxy.1 ((isExt_iff hxy.1).1 hf)]
end SimpleTraceFormula.Aux
end
section
namespace SimpleTraceFormula
theorem aux : GlobalDivisionAlgebraExists := aux_of Aux.galoisOver Aux.localNormFromTensor_holds
end SimpleTraceFormula
end
