import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.UnipotentRelation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureRelations
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def SpectralMeasureRelationAt [IsTotallyComplex k] (rec : LocalCorrespondence.Rec) (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (jB : ℕ) : Prop :=
  ∀ (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (B : ℝ) (v : RamanujanSelberg.Pl k) (U : Subgroup ((lf v).G r)) (n : ℕ) (m : Fin n → Dat k → ℂ)
    (s : Fin n → Finset ((lf v).G r)) (c : Fin n → (lf v).G r → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ),
  Z.Unr Sg → Z.InPoincareClosure Sg w → 0 < L → Lev L w → Z.Sob jB B w → v ∈ Sg → (∀ x ∈ U, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) →
  IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) → (∀ i, Measurable (m i) ∧ ∃ M, ∀ x, ‖m i x‖ ≤ M) →
  (∀ S x (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x → IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → ∀ y : σ'.V,
    (∀ u ∈ U, σ'.π u y = y) → ∑ i, m i x • ∑ g ∈ s i, c i g • σ'.π g y = 0) →
  (∀ i, Z.IsWhittakerSpectralMeasure Sg (fun g => ∑ x ∈ s i, c i x * w (g * RamanujanSelberg.finitePlaceEmbedding v x)) (ν i) (d i)) →
  ∀ F : Dat k → ℂ, Measurable F → (∃ M, ∀ x, ‖F x‖ ≤ M) → ∑ i, ∫ x, F x * m i x * d i x ∂ν i = 0

theorem inst2 [IsTotallyComplex k] (Z : Fix k r) {Sg T : Finset (RamanujanSelberg.Pl k)}
    {h₀ : RamanujanSelberg.G k r → ℂ} {j jB : ℕ} {ν₀ : Measure (Dat k)} {K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ} (rec : LocalCorrespondence.Rec)
    (hjB : jB ≤ j) (hB : SpectralMeasureRelationAt rec Z Sg jB)
    (hH : SobolevTestHypotheses Z j Sg T h₀) (hInt : IsSpectralMeasureDensity Z Sg T h₀ ν₀ K)
    (hex : ∀ h : GT T r → ℂ, IsLocallyConstant h → HasCompactSupport h →
      ∃ ν d, Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d)
    (w : T) (V : Subgroup ((lf w.1).G r)) (s : Finset ((lf w.1).G r))
    (hVo : IsOpen (V : Set ((lf w.1).G r))) (hVc : IsCompact (V : Set ((lf w.1).G r)))
    (h : GT T r → ℂ) (hlc : IsLocallyConstant h) (hcs : HasCompactSupport h)
    (hinv : ∀ z, ∀ u ∈ V, h (z * Pi.mulSingle w u) = h z)
    (n : ℕ) (m : Fin n → Dat k → s → ℂ) (hm : ∀ i y, IsBoundedMeasurable₃ fun x => m i x y)
    (hspan : ∀ S x (σ σ' : LocalCorrespondence.Irr (lf w.1) r), IsDatumOfIsobaricSum Sg r S x → IsobaricHasFiniteParameter rec w.1 S (rec _ r σ) → σ.IsDual σ' →
      Submodule.span ℂ (Set.range fun i => m i x) =
        ⨅ y ∈ {y : σ'.V | ∀ u ∈ V, σ'.π u y = y}, LinearMap.ker (Fintype.linearCombination ℂ fun g : s => σ'.π g.1 y)) :
    ∀ᵐ x ∂ν₀, ∀ i, ∑ g : s, m i x g * K x (fun z => h (z * Pi.mulSingle w g.1)) = 0 := by
  rw [ae_all_iff]; intro i
  set W : RamanujanSelberg.G k r → ℂ := Z.P fun g => h₀ g * h (prT T g) with hWdef
  have hT : ∀ g : (lf w.1).G r, (Z.P fun g' => h₀ g' * (fun z => h (z * Pi.mulSingle w g)) (prT T g')) =
      fun g₀ => ∑ x ∈ ({g} : Finset ((lf w.1).G r)), (1 : ℂ) * W (g₀ * RamanujanSelberg.finitePlaceEmbedding w.1 x) := by
    intro g; funext g₀
    rw [Finset.sum_singleton, one_mul, hWdef, P_right]
    congr 1; funext z
    simp only
    rw [hH.2.2.2.1 w.1 w.2 g z, projectionToPlaces_mul_localEmbedding]
  have hlcg : ∀ g : s, IsLocallyConstant (fun z : GT T r => h (z * Pi.mulSingle w g.1)) ∧
      HasCompactSupport (fun z : GT T r => h (z * Pi.mulSingle w g.1)) := fun g => lc_right T w g.1 hlc hcs
  choose ν' d' hsm' using fun g : s => hex _ (hlcg g).1 (hlcg g).2
  obtain ⟨L, B, hL, hB0, hin, hlev, hsob, -⟩ := hH.2.2.2.2.1 h hlc hcs
  have hWinv : ∀ x ∈ V, ∀ g, W (g * RamanujanSelberg.finitePlaceEmbedding w.1 x) = W g := by
    intro x hx g
    rw [hWdef, P_right]
    congr 1; funext z
    rw [hH.2.2.2.1 w.1 w.2 x z, projectionToPlaces_mul_localEmbedding, hinv _ x hx]
  let e : Fin s.card ≃ s := s.equivFin.symm
  have key : ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F →
      ∑ i' : Fin s.card, ∫ x, F x * m i x (e i') * d' (e i') x ∂ν' (e i') = 0 := by
    intro F hF
    refine hB W L B w.1 V s.card (fun i' x => m i x (e i')) (fun i' => {(e i').1}) (fun _ _ => 1)
      (fun i' => ν' (e i')) (fun i' => d' (e i')) hH.2.1 hin hL hlev (sobolev_of_order_le Z hjB hsob) (hH.1 w.2) hWinv hVo hVc
      (fun i' => hm i (e i')) ?_ (fun i' => by rw [← hT]; exact hsm' (e i')) F hF.1 hF.2
    intro S x σ σ' hX hP hD y hy
    simp only [Finset.sum_singleton, one_smul]
    rw [e.sum_comp (fun g => m i x g • σ'.π g.1 y)]
    have hmem : m i x ∈ Submodule.span ℂ (Set.range fun i => m i x) := Submodule.subset_span ⟨i, rfl⟩
    rw [hspan S x σ σ' hX hP hD] at hmem
    have h1 := (Submodule.mem_iInf _).1 hmem y
    have h2 := (Submodule.mem_iInf _).1 h1 hy
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h2
    exact h2
  have hIg : ∀ g : s, Integrable (fun x => K x (fun z => h (z * Pi.mulSingle w g.1))) ν₀ :=
    fun g => (hInt _ (hlcg g).1 (hlcg g).2 _ _ (hsm' g)).1
  have hQ : Integrable (fun x => ∑ g : s, m i x g * K x (fun z => h (z * Pi.mulSingle w g.1))) ν₀ :=
    integrable_finsetSum _ fun g _ => int_bdd (hm i g) (hIg g)
  have hz := ae_zero_of hQ (fun F hF => by
    have e1 : (fun x => F x * ∑ g : s, m i x g * K x (fun z => h (z * Pi.mulSingle w g.1))) =
        fun x => ∑ g : s, (F x * m i x g) * K x (fun z => h (z * Pi.mulSingle w g.1)) := by
      funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
    rw [e1, integral_finsetSum _ fun g _ => int_bdd (boundedMeasurable_mul₂ hF (hm i g)) (hIg g)]
    have e2 : ∀ g : s, ∫ x, (F x * m i x g) * K x (fun z => h (z * Pi.mulSingle w g.1)) ∂ν₀ =
        ∫ x, F x * m i x g * d' g x ∂ν' g :=
      fun g => ((hInt _ (hlcg g).1 (hlcg g).2 _ _ (hsm' g)).2 _ (boundedMeasurable_mul₂ hF (hm i g))).symm
    rw [Finset.sum_congr rfl fun g _ => e2 g, ← key F hF]
    exact (e.sum_comp (fun g => ∫ x, F x * m i x g * d' g x ∂ν' g)).symm)
  filter_upwards [hz] with x hx
  exact hx

end ArtinGaloisProofs.SpectralMeasureRelations
