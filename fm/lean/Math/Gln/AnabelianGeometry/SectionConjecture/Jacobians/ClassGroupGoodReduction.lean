import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.ClassGroup
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.TorsionCoordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative Matrix
open MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction (ClassGroupLocal ClassGroupGlobal IsForm)

namespace ClassGroup
variable {K κ F : Type} [Field K] [Field κ] [Field F] [Algebra K κ] [Algebra κ F]

def degHom : Div κ F →+ ℤ := AddMonoidHom.mk' deg fun _ _ => Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem deg_mapDomain (r : Pl κ F → Pl κ F) (D : Div κ F) : deg (D.mapDomain r) = deg D :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl

theorem deg_nsmul (n : ℕ) {D : Div κ F} (h : deg D = 0) : deg (n • D) = 0 :=
  (map_nsmul degHom n D).trans (by change n • deg D = 0; rw [h, smul_zero])

theorem exists_places {J : Finset F} {σ : Gal(κ/K)} {t : RingAut F} (h : Lifts J σ t) :
    ∃ r : Pl κ F → Pl κ F, ∀ W, (r W).1 = W.1.comap t.symm.toRingHom := by
  refine ⟨fun W => ⟨W.1.comap t.symm.toRingHom, fun c => ?_, fun e => W.2.2 ?_⟩, fun _ => rfl⟩
  · have : t.symm (algebraMap κ F c) = algebraMap κ F (σ.symm c) := by
      rw [RingEquiv.symm_apply_eq, h.1, AlgEquiv.apply_symm_apply]
    change t.symm (algebraMap κ F c) ∈ W.1
    rw [this]
    exact W.2.1 _
  · refine eq_top_iff.2 fun y _ => ?_
    have : t y ∈ W.1.comap t.symm.toRingHom := by
      rw [e]
      exact ValuationSubring.mem_top (t y)
    change t.symm (t y) ∈ W.1 at this
    rwa [RingEquiv.symm_apply_apply] at this

theorem exists_coord [CharZero K] [IsAlgClosed κ] (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (n : ℕ) (S : Coord ℓ n (specOver K κ ⟶ A.X)) (M : Gal(κ/K) → Matrix (Fin n) (Fin n) ℚ_[ℓ]), ∀ σ, S.Induces S (specAut σ ≫ ·) (M σ) := by
  obtain ⟨g, hg, -⟩ := dimension K A
  have : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  obtain ⟨S⟩ := coord_exists ℓ (2 * g) (specOver K κ ⟶ A.X) (fun a b => mul_comm a b) fun m =>
    count K κ _ A g (ℓ ^ m) hg (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
  choose M hM using fun σ : Gal(κ/K) =>
    (lift ℓ _ _ _ _ S S (MonoidHom.mk' (specAut σ ≫ ·) fun a b => MonObj.comp_mul _ a b)).1.exists
  exact ⟨_, S, M, hM⟩

variable [Algebra K F] {A : AbelianVariety K} {x : specOver K F ⟶ A.X} {s : DivHom κ F A}

theorem class_eq (hJ : IsJacobian x s) {D D' : Div κ F} (h : deg D = 0) (h' : deg D' = 0) (e : s (ofAdd D) = s (ofAdd D')) : (D : Pic κ F) = D' := by
  have h0 : deg (D - D') = 0 := (map_sub degHom D D').trans (by change deg D - deg D' = 0; rw [h, h', sub_zero])
  have := (hJ.ker _ h0).1 (by rw [ofAdd_sub, map_div, e, div_self'])
  rwa [QuotientAddGroup.mk_sub, sub_eq_zero] at this

theorem pow_eq_one (hJ : IsJacobian x s) {D : Div κ F} (h : deg D = 0) (n : ℕ) : s (ofAdd D) ^ n = 1 ↔ n • (D : Pic κ F) = 0 := by
  rw [← QuotientAddGroup.mk_nsmul, ← hJ.ker _ (deg_nsmul n h), ofAdd_nsmul, map_pow]

theorem exists_tate (hdeg : ∀ D : Div κ F, IsOfFinAddOrder (D : Pic κ F) → deg D = 0) (hJ : IsJacobian x s) {J : Finset F} (hc : ∀ σ, Commutes J s σ)
    {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n (specOver K κ ⟶ A.X)) (M : Gal(κ/K) → Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hM : ∀ σ, S.Induces S (specAut σ ≫ ·) (M σ)) :
    ∃ b : (Fin n → ℚ_[ℓ]) →+ To κ F, (∀ v, b v = 0 ↔ ∀ j, ‖v j‖ ≤ 1) ∧ (∀ y (m : ℕ), ℓ ^ m • y = 0 → y ∈ b.range) ∧
      ∀ σ t, MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Lifts J σ t → ∀ v, Ph t.symm.toRingHom (b v) (b (M σ *ᵥ v)) := by
  choose D h0 hD using fun v : Fin n → ℚ_[ℓ] => hJ.onto (S.p (ofAdd v))
  have tors : ∀ v, (D v : Pic κ F) ∈ AddCommGroup.torsion (Pic κ F) := fun v => by
    obtain ⟨m, hm⟩ := (S.range _).1 ⟨ofAdd v, rfl⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨ℓ ^ m, pow_pos (Fact.out : ℓ.Prime).pos m, (pow_eq_one hJ (h0 v) _).1 (by rw [hD, hm])⟩
  refine ⟨AddMonoidHom.mk' (fun v => ⟨D v, tors v⟩) fun u v => Subtype.ext ?_, fun v => ?_, fun y m hy => ?_, fun σ t ht v => ?_⟩
  · have h1 : deg (D u + D v) = 0 := (map_add degHom _ _).trans (by change deg _ + deg _ = 0; rw [h0, h0, add_zero])
    exact class_eq hJ (h0 _) h1 (by rw [hD, ofAdd_add, ofAdd_add, map_mul, map_mul, hD, hD])
  · rw [← S.ker, ← hD, hJ.ker _ (h0 v)]
    exact Subtype.ext_iff
  · obtain ⟨y, hy'⟩ := y
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hE := hdeg E hy'
    obtain ⟨v, hv⟩ := (S.range _).2 ⟨m, (pow_eq_one hJ hE _).2 (congrArg Subtype.val hy)⟩
    exact ⟨toAdd v, Subtype.ext (class_eq hJ (h0 _) hE ((hD _).trans hv))⟩
  · obtain ⟨r, hr⟩ := exists_places (J := J) (σ := σ) ht
    refine ⟨D v, r, hr, rfl, class_eq hJ (h0 _) ((deg_mapDomain r _).trans (h0 v)) ?_⟩
    rw [hc σ t r ht hr _ (h0 v), hD, hD]
    exact hM σ v

end ClassGroup
open SectionsAndComplements.Jac.ClassGroup

theorem classGroupLocal (hd : StDivisor) (hj : Jacobian) (hm : LocalModel) (hw : LocalWeil) : ClassGroupLocal := by
  intro R K κ F _ _ _ _ _ _ _ _ _ _ _ _ _ _ O J p _ hO hF hp hT
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed K
  let : Algebra K F := ((algebraMap κ F).comp (algebraMap K κ)).toAlgebra
  have : IsScalarTower K κ F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨A, x, s, hJ, hc⟩ := hj κ F hF.fn K inferInstance J hF.adjoin hF.lifts
  have hdeg := fun D => (hd.principal κ F hF.fn D).2
  have hA : HasModel R A := by
    refine hm R K κ O hO A p (Fact.out : p.Prime).one_lt hp fun σ hσ y m hy => ?_
    obtain ⟨n, S, M, hM⟩ := exists_coord (κ := κ) A p
    obtain ⟨b, h1, h2, h3⟩ := exists_tate hdeg hJ hc S M hM
    have h4 : M σ = 1 := hT ⟨n, b, h1, h2, M, h3⟩ σ hσ
    obtain ⟨v, rfl⟩ := (S.range y).2 ⟨m, hy⟩
    have := hM σ (toAdd v)
    rw [h4, one_mulVec] at this
    exact this.symm
  obtain ⟨P, hP, hz, H⟩ := hw R K κ O hO A hA
  refine ⟨P, hP, hz, fun ℓ _ hℓ => ?_⟩
  obtain ⟨n, S, M, hM⟩ := exists_coord (κ := κ) A ℓ
  obtain ⟨b, h1, h2, h3⟩ := exists_tate hdeg hJ hc S M hM
  exact ⟨⟨n, b, h1, h2, M, h3⟩, fun σ => H ℓ n S σ (M σ) hℓ (hM σ)⟩

open NumberField in
theorem classGroupGlobal (hd : StDivisor) (hj : Jacobian) (hW : MainClauses.AbelianCuspForms.Weil) : ClassGroupGlobal := by
  intro K F _ _ _ _ J ℓ _ hF
  let : Algebra K F := ((algebraMap (AlgebraicClosure K) F).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨A, x, s, hJ, hc⟩ := hj _ F hF.fn K inferInstance J hF.adjoin hF.lifts
  obtain ⟨n, S, -⟩ := exists_coord (κ := AlgebraicClosure K) A ℓ
  obtain ⟨ρ, -, hρ⟩ := galois K ℓ n A S
  obtain ⟨b, h1, h2, h3⟩ := exists_tate (fun D => (hd.principal _ F hF.fn D).2) hJ hc S (fun σ => (ρ σ).val) fun σ v => Over.OverMorphism.ext (hρ σ v)
  obtain ⟨T, -⟩ := (coordinates K ℓ A).1 ⟨n, ρ, S.p, S.ker, S.range, hρ⟩
  refine ⟨⟨n, b, h1, h2, _, h3⟩, ?_⟩
  have hℓ : ∀ᶠ v : Place K in Filter.cofinite, (ℓ : 𝓞 K) ∉ v.asIdeal := by
    have h0 : Ideal.span {(ℓ : 𝓞 K)} ≠ 0 := by simpa using (Fact.out : ℓ.Prime).ne_zero
    simpa [Filter.eventually_cofinite, Ideal.dvd_span_singleton] using Ideal.finite_factors h0
  filter_upwards [hW K A, hℓ] with v ⟨_, _, _, H⟩ hv 𝔓 hp hl σ hσ
  have h4 := (H ℓ n _ T hv).1 σ ⟨𝔓, hp, hl, hσ⟩
  exact Matrix.toLin'.injective (h4.trans Matrix.toLin'_one.symm)

end SectionsAndComplements.Jac
