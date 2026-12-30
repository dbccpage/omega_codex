import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzCocycleTransfer.PointInCoordinates
set_option autoImplicit false
noncomputable section
open NumberField Matrix ArtinSoluble.X.Katz ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.X
open NumberField.ComplexEmbedding (conjugate)
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsLemmas.MonomialExpansion₂
variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n] (B : MatrixCoordinates₂.Bases E K n 1)
  {X : ArtinSoluble.Z.K.CMTypeData E p}

theorem prod_two {M : Type} [CommMonoid M] (hS : Std ι E ιE) (f : (E →+* ℂ) → M) :
    ∏ τ, f τ = f ιE * f (conjugate ιE) := by
  rw [← Finset.prod_pair (conj_ne hS).symm]
  refine (Finset.prod_subset (Finset.subset_univ _) fun τ _ h => absurd ?_ h).symm
  rcases emb_cases hS τ with rfl | rfl <;> simp

theorem conj_Φ (hS : Std ι E ιE) (σ : K →+* ℂ) :
    σ ∈ Φ E ιE K ↔ (conjugate σ).comp (algebraMap E K) = conjugate ιE := by
  rw [mem_Φ]
  constructor
  · intro h; rw [← h]; rfl
  · intro h
    have hh : ∀ τ : E →+* ℂ, conjugate (conjugate τ) = τ := fun τ => star_star τ
    rw [← hh (σ.comp (algebraMap E K)), show conjugate (σ.comp (algebraMap E K)) = conjugate ιE from h, hh]

theorem period_eq (Φ' : Finset (E →+* ℂ)) (h : Φ' = {ιE}) (a : Φ') :
    ArtinSoluble.Z.K.period ι Φ' a = Ω ι E ιE := by
  subst h
  unfold Ω
  congr 1
  exact Subtype.ext (Finset.mem_singleton.1 a.2)

theorem emb_one (σ : E →+* ℂ) : padicEmb ι σ (1 : ArtinSoluble.Z.K.Af E) = 1 := by
  have h := (ArtinAllFieldsLemmas.SubfieldPadicEmbedding.padicEmb_spec' ι σ).2 1
  simpa using h

theorem per_eq (hS : Std ι E ιE) (hX : IsStdX ι E ιE X) (nQ : (K →+* ℂ) → ℕ) (e : n → (E →+* ℂ) → ℕ)
    (he : ∀ τ, ∑ i, e i τ = ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => σ.comp (algebraMap E K) = τ), nQ σ)
    (hc : (Φ E ιE K).card = Fintype.card n) :
    X.per e = per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) nQ := by
  obtain ⟨hι, hΦ, hb⟩ := hX
  have hΩ : ∀ a : X.Φ, X.Ω a = Ω ι E ιE := fun a => by
    show ArtinSoluble.Z.K.period X.ι X.Φ a = _
    rw [hι, period_eq X.Φ hΦ]
  rw [ArtinSoluble.Z.K.CMTypeData.per, prod_type hΦ]
  simp only [a0, hΩ, hb, Units.val_one, emb_one, hι, one_div, one_mul, ArtinSoluble.X.Katz.per, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, he, he,
    Finset.sum_const, Finset.sum_const, hc, Finset.card_univ]
  congr 2
  refine Finset.sum_bij' (fun σ _ => conjugate σ) (fun σ _ => conjugate σ) ?_ ?_ ?_ ?_ ?_
  · intro σ h
    refine (conj_Φ hS _).2 ?_
    rw [show conjugate (conjugate σ) = σ from star_star σ]
    exact (Finset.mem_filter.1 h).2
  · intro σ h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (conj_Φ hS σ).1 h⟩
  · exact fun σ _ => star_star σ
  · exact fun σ _ => star_star σ
  · exact fun σ _ => by rw [show conjugate (conjugate σ) = σ from star_star σ]

variable (ιE) in
def prodPolyInCoordinates (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) (nQ : (K →+* ℂ) → ℕ) :
    MvPolynomial (n × (E →+* ℂ)) ℂ :=
  pol (fun σ : K →+* ℂ => σ.comp (algebraMap E K)) (cc ιE B) (fun σ => (Q σ).coeff (Finsupp.single (0, 0) (nQ σ))) nQ

theorem conv_eq (hS : Std ι E ιE) (hX : IsStdX ι E ιE X) (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ)
    (nQ : (K →+* ℂ) → ℕ) (hQ : ∀ σ, (Q σ).IsHomogeneous (nQ σ)) (c : ℂ) (F : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ) (hF : F 0 = 0) :
    conv ιE B X c (polynomialWeightFraction (Φ E ιE K) F Q) =
      ∑ e ∈ supp (prodPolyInCoordinates ιE B Q nQ), (c * cf (prodPolyInCoordinates ιE B Q nQ) e) • X.frac (F ∘ MatrixCoordinates₂.lin B.b) e := by
  obtain ⟨hι, hΦ, hb⟩ := hX
  funext x u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ArtinSoluble.Z.K.CMTypeData.frac]
  by_cases hx : ∃ v, ArtinSoluble.Z.K.emb X.Φ v = x
  · obtain ⟨v, rfl⟩ := hx
    have hinj : Function.Injective (ArtinSoluble.Z.K.emb X.Φ (n := n)) := fun v w h =>
      funext fun i => ιE.injective (congrFun h (i, a0 hΦ))
    rw [conv_emb B hS hΦ hb c F hF Q v u]
    simp only [hinj.extend_apply, Function.comp_apply]
    let g : n × (E →+* ℂ) → ℂ := fun q =>
      if q.2 = ιE then u (q.1, a0 hΦ) else star (ArtinSoluble.Z.K.emb X.Φ v (q.1, a0 hΦ))
    have h : ∏ σ, ev (.id ℂ) (Matrix.of fun _ _ => ∑ i, cc ιE B σ i *
        (if σ ∈ Φ E ιE K then u (i, a0 hΦ) else star (ArtinSoluble.Z.K.emb X.Φ v (i, a0 hΦ)))) (Q σ) =
        MvPolynomial.eval₂Hom (.id ℂ) g (prodPolyInCoordinates ιE B Q nQ) := by
      rw [prodPolyInCoordinates, eval_pol]
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [ev_hom _ _ _ (hQ σ)]
      simp only [of_apply, g, RingHom.id_apply, mem_Φ]
    rw [h, expand, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [RingHom.id_apply, prod_type hΦ, prod_two hS, g, if_pos, if_neg (conj_ne hS), a0]
    ring
  · rw [conv_off B hΦ c _ x u hx]
    simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]

theorem main (hS : Std ι E ιE) (hX : IsStdX ι E ιE X) (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ)
    (nQ : (K →+* ℂ) → ℕ) (hQ : ∀ σ, (Q σ).IsHomogeneous (nQ σ)) :
    ∃ (S : Finset (n → (E →+* ℂ) → ℕ)) (coef : (n → (E →+* ℂ) → ℕ) → ℂ),
      (∀ y : n → ArtinSoluble.Z.K.Af E, ∏ σ, ev ι ((B.pt (EmbeddingInducedPlaces ι E ιE) y).map (padicEmb ι σ)) (Q σ) =
        ∑ e ∈ S, ι (coef e) * ∏ i, ∏ τ, padicEmb ι τ (y i) ^ e i τ) ∧
      (∀ (c : ℂ) (F : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ), F 0 = 0 →
        conv ιE B X c (polynomialWeightFraction (Φ E ιE K) F Q) = ∑ e ∈ S, (c * coef e) • X.frac (F ∘ MatrixCoordinates₂.lin B.b) e) ∧
      ∀ e ∈ S, X.per e = per ι (Φ E ιE K) 1 (fun _ => Ω ι E ιE) nQ := by
  refine ⟨supp (prodPolyInCoordinates ιE B Q nQ), cf (prodPolyInCoordinates ιE B Q nQ), fun y => ?_, fun c F hF => conv_eq B hS hX Q nQ hQ c F hF,
    fun e he => per_eq hS hX nQ e (fun τ => ?_) (card_Φ ιE B)⟩
  · rw [← expand ι (fun q => padicEmb ι q.2 (y q.1)) (prodPolyInCoordinates ιE B Q nQ), prodPolyInCoordinates, eval_pol]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [ev_hom _ _ _ (hQ σ), Matrix.map_apply, pt_val B hS]
  · exact deg_pol _ _ _ _ he τ

end ArtinAllFieldsLemmas.MonomialExpansion₂

theorem ArtinAllFieldsProofs.Z.X.headPolyExp_holds : ArtinAllFieldsProofs.Z.X.HeadPolyExp := by
  unfold ArtinAllFieldsProofs.Z.X.HeadPolyExp
  intro p _ ι E _ _ ιE hS X hX K _ _ _ n _ _ B Q nQ hQ
  exact ArtinAllFieldsLemmas.MonomialExpansion₂.main B hS hX Q nQ hQ
