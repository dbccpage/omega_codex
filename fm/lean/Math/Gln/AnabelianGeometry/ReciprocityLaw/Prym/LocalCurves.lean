import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part15

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.LocalCurves
open NumberField IntermediateField

variable {K : Type} [Field K] {X : Extension K}

theorem isClosedSurface (hX : X.IsHyperbolic) (hc : X.cuspGroups = ∅) : X.IsClosedSurface := by
  obtain ⟨g, n, hgn, h⟩ := hX.type
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨g, by omega, h⟩
  · obtain ⟨a, b, c, -, h⟩ := h
    exact ((hc.symm.trans h).superset ⟨⟨0, hn⟩, 1, rfl⟩).elim

theorem exists_factorization {A Ω : Type} [Field A] [IsAlgClosed A] [Field Ω] [Algebra A Ω]
    (j : K →+* A) (θ : AlgebraicClosure K →+* Ω)
    (h : ∀ x, θ (algebraMap K _ x) = algebraMap A Ω (j x)) :
    ∃ ι : AlgebraicClosure K →+* A, ∀ y, algebraMap A Ω (ι y) = θ y := by
  have hmem (y) : θ y ∈ (algebraMap A Ω).fieldRange := by
    have hy : IsIntegral A (θ y) := (Algebra.IsIntegral.isIntegral (R := K) y).map_of_comp_eq j θ
      (RingHom.ext fun x => (h x).symm)
    exact minpoly.mem_range_of_degree_eq_one A _
      (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible hy))
  let e := (algebraMap A Ω).rangeRestrictFieldEquiv
  exact ⟨e.symm.toRingHom.comp (θ.codRestrict _ hmem),
    fun y => congrArg Subtype.val (e.apply_symm_apply ⟨θ y, hmem y⟩)⟩

variable [NumberField K] {p g : ℕ} [Fact p.Prime]

theorem exists_of_model (hp : p ≠ 2) (hg : 2 ≤ g) (htype : X.HasType g 0) {k : Type} [Field k]
    [Algebra K k] [Algebra k (PadicAlgCl p)] [Algebra.IsAlgebraic k (PadicAlgCl p)]
    {B : Finset (PadicAlgCl p)}
    (hB : ∀ x, algebraMap k _ x ∈ adjoin ℚ_[p] (B : Set (PadicAlgCl p))) (M : X.Model k) :
    ∃ Y : LocalCurve X p, Y.g = g ∧
      ∀ x, Y.ι (algebraMap K _ x) = algebraMap k _ (algebraMap K k x) := by
  classical
  have hX : X.IsClosedSurface := ⟨g, hg, htype⟩
  have : CharZero k := (algebraMap k (PadicAlgCl p)).charZero
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _⟩ : ∃ _ : Algebra (PadicAlgCl p) M.C.Ω, IsScalarTower k (PadicAlgCl p) M.C.Ω :=
    ⟨_, .of_algHom (IsAlgClosed.lift : PadicAlgCl p →ₐ[k] M.C.Ω)⟩
  let i := algebraMap (PadicAlgCl p) M.C.Ω
  have hi := IsScalarTower.algebraMap_apply k (PadicAlgCl p) M.C.Ω
  have hθ (x) := (M.θ_algebraMap x).trans (hi _)
  obtain ⟨ι, hι⟩ :=
    exists_factorization ((algebraMap k (PadicAlgCl p)).comp (algebraMap K k)) M.θ hθ
  obtain ⟨h, hh, hgroup⟩ := M.exists_geometric hX.isHyperbolic
  rw [show X.inertiaSets = {{1}} by simp [Extension.inertiaSets, hX.cuspGroups]] at hgroup
  obtain ⟨T, hT⟩ := M.C.fg
  obtain ⟨_, ρ, hgroup, hρ⟩ := ProPGrothendieck.AbsoluteGenusZero.change_of_constants_adjoin (k' := PadicAlgCl p) (hgroup p Fact.out) hT
  replace hgroup := ProPGrothendieck.MotivicMarkedExtensions.T1.K.lo_em hgroup
  obtain ⟨g', -, hgenus, -⟩ := ProPGrothendieck.AbsoluteGenusZero.completeCurveMapsFreeValues_holds p (PadicAlgCl p) M.C.Ω _ ⟨.id _⟩ hgroup.1
  obtain rfl : g = g' := by
    obtain ⟨_, _, _, h₁, -⟩ := htype.exists_presentation
    obtain ⟨_, _, _, h₂⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.sq_pre hgenus hgroup
    exact ProPGrothendieck.MotivicMarkedExtensions.T1.K.genus_unique_of_presentation h₁ h₂
  refine ⟨⟨M.C.Ω, _, g, h.comp ρ, ι, hp, hg, htype, hgenus, hgroup, T ∪ B.image i,
    fun γ hγ hQ => ?_⟩, rfl, fun x => i.injective ((hι _).trans (hθ x))⟩
  have hγT (z) (hz : z ∈ (T : Set M.C.Ω)) : γ z = z := hγ z (Finset.mem_union_left _ hz)
  have hγk (x : k) : γ (i (algebraMap k _ x)) = i (algebraMap k _ x) :=
    ProPGrothendieck.CurveTowers.em_eq (γ.toRingHom.comp i) i hQ
      (fun z hz => hγ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))) (hB x)
  let s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω := .ofRingEquiv (f := γ) fun x =>
    ProPGrothendieck.CurveTowers.em_eq γ.toRingHom (.id _) (fun c => hi c ▸ hγk c) hγT (hT.ge x.2)
  obtain ⟨τ, hτ⟩ := ProPGrothendieck.AbsoluteGenusZero.f0_res (K := k) i γ hγk
  refine ⟨M.f s, ⟨τ.toRingEquiv, fun c => (hτ c).symm, fun y => i.injective ?_⟩, fun u => ?_⟩
  · exact (hι _).trans ((M.proj_apply s y).trans ((hτ _).trans (congrArg γ (hι y))).symm)
  obtain ⟨v, hv⟩ := ProPGrothendieck.CurveTowers.exists_galois_conj_adjoin γ τ.toRingEquiv (fun c => (hτ c).symm) hγT u
  have hconj : (ρ v).1 = s * (ρ u).1 * s⁻¹ := eq_mul_inv_of_mul_eq <| AlgEquiv.ext fun z => by
    simp only [AlgEquiv.mul_apply, hρ]
    exact hv z
  exact ⟨v, hv, by simp [hh, hconj]⟩

theorem exists_of_place (hg : 2 ≤ g) (htype : X.HasType g 0) {v : Place K} (hv : v ∈ X.curvePlaces)
    (h2 : ((2 : ℕ) : 𝓞 K) ∉ v.asIdeal) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (Y : LocalCurve X p), Y.g = g ∧ Weights.Induces Y.ι v := by
  obtain ⟨p, hp, f, hf⟩ := Weights.Embedding.exists_of_place v
  have hpv : (p : 𝓞 K) ∈ v.asIdeal := (Weights.Embedding.mem_iff_norm_lt_one hf _).2
    (by simpa using Weights.Embedding.norm_prime_lt_one (ℓ := p))
  obtain ⟨j, hj⟩ := Weights.CurvePlace.exists_completion_equiv v f hf
  have := Weights.CurvePlace.finiteDimensional_adjoin_range f
  obtain ⟨B, hB⟩ : (adjoin ℚ_[p] (Set.range f)).FG := essFiniteType_iff.1 inferInstance
  let _ : Algebra (v.adicCompletion K) (PadicAlgCl p) :=
    ((algebraMap _ (PadicAlgCl p)).comp j.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic (v.adicCompletion K) (PadicAlgCl p) :=
    .of_ringHom_of_comp_eq j (RingHom.id (PadicAlgCl p)) j.surjective Function.injective_id rfl
  obtain ⟨Y, hY, hι⟩ := exists_of_model (p := p) (fun e => h2 (e ▸ hpv)) hg htype (B := B)
    (fun x => hB.ge (j x).2) hv.some
  exact ⟨p, hp, Y, hY, fun x hx => ((hι _).trans (hj x)).symm ▸ hf x hx⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.LocalCurves
