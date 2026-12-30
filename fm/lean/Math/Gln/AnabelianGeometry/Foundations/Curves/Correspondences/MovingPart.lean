import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.OrbitSumSubtype
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.ConjugatePoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace PlaceEmbeddingMoving
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F F' K L : Type} [Field Ω] [Field F] [Field F'] [Field K] [Field L] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem mem_of_val {R : HPlace K L} {y : L} {a : K} (h : Val R y a) : y ∈ R.1 := by
  have e : y = (y - algebraMap K L a) + algebraMap K L a := by ring
  rw [e]; exact add_mem ((R.1.valuation_le_one_iff _).1 h.le) (R.2.1 a)
theorem exists_val_of_comap_eq_top [IsAlgClosed K] (hL : IsFunField K L) (R : HPlace K L) (h : R.1.comap (algebraMap F' L) = ⊤) :
    ∀ z : F', ∃ a, Val R (algebraMap F' L z) a := fun z => ZeroSetFiniteness.val_ex hL R (by
  have : z ∈ R.1.comap (algebraMap F' L) := by rw [h]; trivial
  exact this)
def embOf [IsAlgClosed K] (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c)) (hL : IsFunField K L)
    (R : HPlace K L) (h : R.1.comap (algebraMap F' L) = ⊤) : F' →ₐ[Ω] K := EvaluationHomComap.evHom hc R (exists_val_of_comap_eq_top hL R h)
theorem embOf_spec [IsAlgClosed K] (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c))
    (hL : IsFunField K L) (R : HPlace K L) (h : R.1.comap (algebraMap F' L) = ⊤) (z : F') :
    Val R (algebraMap F' L z) (embOf hc hL R h z) := EvaluationHomComap.ev_spec R _ z
theorem moving [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed K] [Algebra.IsAlgebraic F K] (hF : IsFunField Ω F) (hF' : IsFunField Ω F')
    (hL : IsFunField K L) (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c))
    (hX2 : ∀ ι : F' →ₐ[Ω] K, ∃! Q : HPlace K L, ∀ z, Val Q (algebraMap F' L z) (ι z))
    (hX3 : ∀ (s : F' ≃+* F') (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap Ω F' c) = algebraMap Ω F' c' ∧ g (algebraMap Ω K c) = algebraMap Ω K c') →
      (∀ c', ∃ c, g (algebraMap Ω K c) = algebraMap Ω K c') →
      ∃ s' : ConstantPreservingAut₃ K L, ArtinSchreierPicard.OnK s' g ∧ ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L (s z))
    {n m : ℕ} (c : Fin (n + 1) → Fin m → F) (g : Fin m → F') (D : Fin (n + 1) → HDiv K L)
    (hD : ∀ i, IsDivOf K L (∑ q, algebraMap F K (c i q) • algebraMap F' L (g q)) (D i)) :
    ∃ (pt : (F' →ₐ[Ω] K) → HPlace K L) (Emb : Finset (F' →ₐ[Ω] K)) (O : (F' →ₐ[Ω] K) → Finset (F' →ₐ[Ω] K)),
      (∀ τ z, Val (pt τ) (algebraMap F' L z) (τ z)) ∧
      (∀ τ, τ ∈ Emb ↔ DivisorMinimum.divisorMin D (pt τ) ≠ 0) ∧
      (∀ R ∈ (DivisorMinimum.divisorMin D).support, R.1.comap (algebraMap F' L) = ⊤ → ∃ τ ∈ Emb, pt τ = R) ∧
      (∀ τ ∈ Emb, τ ∈ O τ) ∧ (∀ τ ∈ Emb, O τ ⊆ Emb) ∧ (∀ τ ∈ Emb, ∀ τ' ∈ O τ, O τ' = O τ) ∧
      (∀ τ ∈ Emb, ∀ τ' ∈ O τ, DivisorMinimum.divisorMin D (pt τ') = DivisorMinimum.divisorMin D (pt τ)) ∧
      ∀ τ, ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ U : ValuationSubring K, U.comap (algebraMap F K) = Q.1 →
        ∀ (D' : HDiv Ω (DivisorOrbit.CompositumField₃ F τ)) (D'' : HDiv Ω F'), ZarhinThetaJacobians.IsDivisorPullback₂ (DivisorOrbit.pm τ) (Finsupp.single Q 1) D' → ZarhinThetaJacobians.IsDivisorPushforward (DivisorOrbit.qm F τ) D' D'' →
          ∀ P : HPlace Ω F', D'' P = (((O τ).filter fun τ' => U.comap τ'.toRingHom = P.1).card : ℤ) := by
  choose pt hpt using fun τ : F' →ₐ[Ω] K => (hX2 τ).exists
  have pt_u : ∀ τ R, (∀ z, Val R (algebraMap F' L z) (τ z)) → R = pt τ := fun τ R h => (hX2 τ).unique h (hpt τ)
  have hDeσ : ∀ (σ : K →ₐ[F] K) τ, DivisorMinimum.divisorMin D (pt ((σ.restrictScalars Ω).comp τ)) = DivisorMinimum.divisorMin D (pt τ) := by
    intro σ τ
    obtain ⟨R', hR', hD'⟩ := PushforwardOfPoint.push_pt hL hX3 σ (pt τ) τ (hpt τ)
    rw [← pt_u _ R' hR', DivisorMinimum.divisorMin_apply, DivisorMinimum.divisorMin_apply]
    congr 1; funext i; exact hD' (c i) g (D i) (hD i)
  choose O hO hOc using fun τ : F' →ₐ[Ω] K => DivisorOrbit.orb (F := F) (K := K) hF hF' τ
  let Mv : Finset (HPlace K L) := (DivisorMinimum.divisorMin D).support.filter (fun R => R.1.comap (algebraMap F' L) = ⊤)
  have hMv : ∀ R ∈ Mv, R.1.comap (algebraMap F' L) = ⊤ := fun R h => (Finset.mem_filter.1 h).2
  let Emb : Finset (F' →ₐ[Ω] K) := Mv.attach.image (fun R : Mv => embOf hc hL R.1 (hMv R.1 R.2))
  have memEmb : ∀ τ, τ ∈ Emb ↔ DivisorMinimum.divisorMin D (pt τ) ≠ 0 := by
    intro τ; constructor
    · intro h
      obtain ⟨⟨R, hR⟩, -, rfl⟩ := Finset.mem_image.1 h
      rw [← pt_u _ R (embOf_spec hc hL R _)]
      exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hR).1
    · intro h
      have hmvτ : (pt τ).1.comap (algebraMap F' L) = ⊤ := by
        ext z; simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
        exact mem_of_val (hpt τ z)
      have hR : pt τ ∈ Mv :=
        Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hmvτ⟩
      refine Finset.mem_image.2 ⟨⟨pt τ, hR⟩, Finset.mem_attach _ _, ?_⟩
      ext z; exact CompositePlace.val_uniq (pt τ).1 (pt τ).2.1 (embOf_spec hc hL _ _ z) (hpt τ z)
  have hinv : ∀ σ : K →ₐ[F] K, ∃ σ' : K →ₐ[F] K, ∀ x, σ' (σ x) = x := fun σ =>
    ⟨(AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)).symm.toAlgHom,
      fun x => (AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)).symm_apply_apply x⟩
  refine ⟨pt, Emb, O, hpt, memEmb, fun R hR hmv => ?_, fun τ _ => (hO τ τ).2 ⟨AlgHom.id F K, by ext; rfl⟩, ?_, ?_, ?_, hOc⟩
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨R, Finset.mem_filter.2 ⟨hR, hmv⟩⟩), ?_⟩
    exact (pt_u _ R (embOf_spec hc hL R _)).symm
  · intro τ hτ τ' hτ'
    obtain ⟨σ, rfl⟩ := (hO τ τ').1 hτ'
    rw [memEmb, hDeσ]; exact (memEmb τ).1 hτ
  · intro τ _ τ' hτ'
    obtain ⟨σ0, rfl⟩ := (hO τ τ').1 hτ'
    obtain ⟨σ', hσ'⟩ := hinv σ0
    ext x; rw [hO, hO]; constructor
    · rintro ⟨σ, rfl⟩; exact ⟨σ.comp σ0, by ext; rfl⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨σ.comp σ', AlgHom.ext fun z => ?_⟩
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, hσ']
  · intro τ _ τ' hτ'
    obtain ⟨σ, rfl⟩ := (hO τ τ').1 hτ'; exact hDeσ σ τ
end PlaceEmbeddingMoving
end PadicSections.G.LocalCurveModels
