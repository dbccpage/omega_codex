import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.MovingPartLemmas
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace BaseDivisorFamily
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F F' K L : Type} [Field Ω] [Field F] [Field F'] [Field K] [Field L] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem base_divisor_family [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed K] [Algebra.IsAlgebraic F K] (hF : IsFunField Ω F)
    (hF' : IsFunField Ω F') (hL : IsFunField K L) (hE : PadicSections.V.IsConstantFieldExtension Ω F' K L)
    (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c))
    (hX1 : ∀ W : HPlace Ω F', (∃! W' : HPlace K L, W'.1.comap (algebraMap F' L) = W.1) ∧
      ∀ W' : HPlace K L, W'.1.comap (algebraMap F' L) = W.1 → ∀ t, IsUnif W t → IsUnif W' (algebraMap F' L t))
    (hX2 : ∀ ι : F' →ₐ[Ω] K, ∃! Q : HPlace K L, ∀ z, Val Q (algebraMap F' L z) (ι z))
    (hX3 : ∀ (s : F' ≃+* F') (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap Ω F' c) = algebraMap Ω F' c' ∧ g (algebraMap Ω K c) = algebraMap Ω K c') →
      (∀ c', ∃ c, g (algebraMap Ω K c) = algebraMap Ω K c') →
      ∃ s' : ConstantPreservingAut₃ K L, ArtinSchreierPicard.OnK s' g ∧ ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L (s z))
    {n m : ℕ} (c : Fin (n + 1) → Fin m → F) (g : Fin m → F')
    (hf : ∀ i, (∑ q, algebraMap F K (c i q) • algebraMap F' L (g q)) ≠ 0) :
    ∃ (φ : Pic Ω F →+ Pic Ω F') (x₀ : Pic Ω F'), IsCorrespondence₂ φ ∧ ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ E : HDiv Ω F', IsBaseDivisor c g Q E →
      QuotientAddGroup.mk E = φ (QuotientAddGroup.mk (Finsupp.single Q 1)) + x₀ := by
  choose D hD using fun i => (PadicSections.V.CBaseT_base K L hL).2.2.1 _ (hf i)
  obtain ⟨pt, Emb, O, hpt, memEmb, hcov, h1, h2, h3, h4, hOc⟩ := PlaceEmbeddingMoving.moving hF hF' hL hc hX2 hX3 c g D hD
  let rep : (Emb.image O) → (F' →ₐ[Ω] K) := fun o => (Finset.mem_image.1 o.2).choose
  have hrep : ∀ o, rep o ∈ Emb ∧ O (rep o) = o.1 := fun o => (Finset.mem_image.1 o.2).choose_spec
  let eι := Fintype.equivFin (Emb.image O)
  let rr : Fin (Fintype.card (Emb.image O)) → (F' →ₐ[Ω] K) := fun i => rep (eι.symm i)
  let w : Fin (Fintype.card (Emb.image O)) → ℤ := fun i => DivisorMinimum.divisorMin D (pt (rr i))
  have hM : ∀ i, IsFunField Ω (DivisorOrbit.CompositumField₃ F (rr i)) := fun i => DivisorOrbit.isFunField_compositumField (F := F) (rr i) hF hF'
  have hCr := isCorrespondence_sum_push_comp_pull hF hF' _ (fun i => DivisorOrbit.CompositumField₃ F (rr i)) hM (fun i => DivisorOrbit.pm (rr i)) (fun i => DivisorOrbit.qm F (rr i)) w
  choose P0 hP0 using fun (R : HPlace K L) (h : ¬ R.1.comap (algebraMap F' L) = ⊤) => (EvaluationHomComap.comap_eq_place_or_eq_top hc R).resolve_right h
  let X0 : HDiv Ω F' := ∑ R ∈ ((DivisorMinimum.divisorMin D).support.filter (fun R => ¬ R.1.comap (algebraMap F' L) = ⊤)).attach,
    DivisorMinimum.divisorMin D R.1 • Finsupp.single (P0 R.1 (Finset.mem_filter.1 R.2).2) 1
  refine ⟨_, QuotientAddGroup.mk X0, hCr, ?_⟩
  set S' := Finset.univ.biUnion (fun i => (D i).support)
  have hHy : IsConstantFieldExtension₂ Ω F' K L := ⟨‹IsAlgClosed Ω›, ‹IsAlgClosed K›, hF', hL, hE, hc, hX1, hX2⟩
  choose X hX0 hX using fun (R R' : HPlace K L) (h : R ≠ R') => placesSeparateUnderReduction Ω F' K L hHy R R' h
  have hc1 : ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ R ∈ S', ∀ R' ∈ S', ∀ h : R ≠ R', ∀ x ∈ X R R' h,
      ∀ U : ValuationSubring K, (∀ a ∈ Q.1, algebraMap F K a ∈ U) → U.valuation x = 1 := by
    rw [Filter.eventually_all_finset]; intro R _
    rw [Filter.eventually_all_finset]; intro R' _
    by_cases h : R = R'
    · exact Filter.Eventually.of_forall fun Q h' => absurd h h'
    · have : ∀ᶠ Q : HPlace Ω F in Filter.cofinite, ∀ x ∈ X R R' h, ∀ U : ValuationSubring K,
          (∀ a ∈ Q.1, algebraMap F K a ∈ U) → U.valuation x = 1 := by
        rw [Filter.eventually_all_finset]; intro x hx
        exact CorrespondenceCofiniteUnits.unit_cof hF (hX0 R R' h x hx) (Algebra.IsIntegral.isIntegral x)
      filter_upwards [this] with Q hQ h' x hx; exact hQ x hx
  filter_upwards [hc1, Filter.eventually_all.2 fun i => hOc (rr i)] with Q hQ1 hQ2
  intro E hB
  obtain ⟨v, D', hvD, hEmin⟩ := hB
  obtain ⟨U, hU, hUtop, hUΩ, hres⟩ := ValuationRingExtension.good_U (K := K) hF Q
  have hUQ : ∀ a ∈ Q.1, algebraMap F K a ∈ U := fun a ha => by
    have : a ∈ U.comap (algebraMap F K) := by rw [hU]; exact ha
    exact this
  have hav : ∀ i q, U.valuation (algebraMap F K (c i q) - algebraMap Ω K (v i q)) < 1 := fun i q => by
    rw [IsScalarTower.algebraMap_apply Ω F K, ← map_sub]; exact (ValuationRingExtension.lt_comap U Q hU _).1 ((hvD i).1 q)
  have hred : ∀ i P, D' i P = ∑ R ∈ (D i).support.filter (fun R => IsCompositePlace U R P), D i R := fun i P =>
    (constantReductionOfDivisors_holds Ω K F' L ‹_› ‹_› hF' hL hE hc U hUtop hUΩ hres).2 m _ (v i) g (D i) (D' i) (hav i) ⟨hf i, hD i⟩ (hvD i).2 P
  have hinj : ∀ R ∈ S', ∀ R' ∈ S', ∀ P : HPlace Ω F', IsCompositePlace U R P → IsCompositePlace U R' P → R = R' := by
    intro R hR R' hR' P h h'
    by_contra hne
    exact hX R R' hne U ⟨hUtop, hUΩ, hres⟩ (fun x hx => hQ1 R hR R' hR' hne x hx U hUQ) P P h h' rfl
  have hEP := DivisorMinimum.red_min U D D' E hred hinj hEmin
  choose Dp hDp using fun i => ZarhinThetaJacobians.exists_divisor_pullback Ω F (DivisorOrbit.CompositumField₃ F (rr i)) hF (hM i) (DivisorOrbit.pm (rr i)) (Finsupp.single Q 1)
  choose Dq hDq using fun i => (PadicSections.G.Mv.divisorPushforwardAdditive_holds Ω F' (DivisorOrbit.CompositumField₃ F (rr i)) ‹_› hF' (hM i) (DivisorOrbit.qm F (rr i))).1 (Dp i)
  have hφ : (∑ i, w i • (PadicSections.G.Mv.ph (DivisorOrbit.qm F (rr i))).comp (PadicSections.G.Mv.pu (DivisorOrbit.pm (rr i))))
      (QuotientAddGroup.mk (Finsupp.single Q 1)) = QuotientAddGroup.mk (∑ i, w i • Dq i) := by
    rw [AddMonoidHom.finsetSum_apply, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
      PadicSections.G.Mv.pullbackClass_mk ‹_› hF (hM i) ZarhinThetaJacobians.exists_divisor_pullback PadicSections.G.Mv.divisorPullbackUnique_holds PadicSections.G.Mv.divisorPullbackAdditive_holds PadicSections.G.Mv.divisorPullbackOfPrincipal_holds _ _ _ (hDp i),
      PadicSections.G.Mv.pushforwardClass_mk ‹_› hF' (hM i) PadicSections.G.Mv.divisorPushforwardAdditive_holds PadicSections.G.Mv.divisorPushforwardPrincipal_holds _ _ _ (hDq i), QuotientAddGroup.mk_zsmul]
  rw [hφ, ← QuotientAddGroup.mk_add]
  congr 1
  ext P
  rw [hEP P, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
    ← Finset.sum_filter_add_sum_filter_not _ (fun R => R.1.comap (algebraMap F' L) = ⊤),
    MovingConstantSums.moving_sum _ pt Emb hpt memEmb hcov U P, MovingConstantSums.const_sum hF' hL hc U hUΩ hres _ P0 hP0 P,
    OrbitSums.orbit_sum' Emb O rep h1 h2 h3 hrep (fun τ => DivisorMinimum.divisorMin D (pt τ)) h4 (fun τ => U.comap τ.toRingHom = P.1)]
  congr 1
  · rw [← Equiv.sum_comp eι.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, hQ2 i U hU (Dp i) (Dq i) (hDp i) (hDq i) P, (hrep _).2]
end BaseDivisorFamily
end PadicSections.G.LocalCurveModels
