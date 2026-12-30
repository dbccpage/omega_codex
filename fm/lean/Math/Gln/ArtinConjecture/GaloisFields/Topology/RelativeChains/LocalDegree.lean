import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.RestrictionFromNeighbourhood
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_deg
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble ArtinGalois.SmallRelativeCycleSubdivision

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def orbitRel (X : Setup K N) (d : ℕ) : Setoid (Fin d → X.Z) where
  r σ σ' := ∃ g, σ' = ArtinGalois.SmallTriangulationOrientation.tr X g σ
  iseqv :=
    { refl := fun σ => ⟨1, (ArtinGaloisProofs.TriangulationFreenessSplit.tr_one X σ).symm⟩
      symm := by
        rintro σ σ' ⟨g, rfl⟩
        exact ⟨g⁻¹, by rw [ArtinGaloisProofs.TriangulationFreenessSplit.tr_tr, inv_mul_cancel, ArtinGaloisProofs.TriangulationFreenessSplit.tr_one]⟩
      trans := by
        rintro σ σ' σ'' ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h * g, by rw [ArtinGaloisProofs.TriangulationFreenessSplit.tr_tr]⟩ }

theorem short_mono (X : Setup K N) {c c' : ℝ} (h : c ≤ c') {z : X.Z} (hz : X.Short c z) : X.Short c' z := by
  obtain ⟨v, h0, h1, h2⟩ := hz
  exact ⟨v, h0, h1, lt_of_lt_of_le h2 h⟩

theorem short_tr (X : Setup K N) (hstd : X.Std) (c : ℝ) {d : ℕ} (g : GL (Fin N) K) (σ : Fin d → X.Z) :
    (∀ i, X.Short c (ArtinGalois.SmallTriangulationOrientation.tr X g σ i)) ↔ ∀ i, X.Short c (σ i) :=
  forall_congr' fun i => ArtinGaloisProofs.TriangulationFreenessSplit.short_vertexAction_iff X hstd c g (σ i)

theorem deg_core (hI : ArtinGalois.ConeIntegralRelativeDegree.IntFun) (hB : Bump) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι) (ε c c'' c' : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z))
    (D a R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (hstd : X.Std) (hc : 0 < c) (hcc : c ≤ c'') (hcc' : c'' < c')
    (hFD : ∃ D₀, X.IsStrictFundamentalDomain D₀) (hT : InvariantTypedFan X o ε T) (hD : ∀ σ ∈ D.support, Ok X σ) (hZ : IntZero X o c D)
    (ha : ∀ σ ∈ a.support, σ ∈ T) (hP : ∀ τ ∈ P.support, Ok X τ)
    (hR : ∀ ρ ∈ R.support, Ok X ρ ∧ X.Bdc c'' (Finset.univ.image ρ))
    (heq : ∀ f, IsInvariantCochain₂ X.vertexAction₂ f → cs D f = cs a f + bs P f + cs R f)
    (σ : Fin (Fintype.card X.ι) → X.Z) (hσ : σ ∈ a.support) (hbad : ¬ ∀ i, X.Short c' (σ i)) :
    ∑ x ∈ a.support with (orbitRel X _).r σ x, a x = 0 := by
  obtain ⟨D₀, hD₀⟩ := hFD
  have hc'' : 0 < c'' := lt_of_lt_of_le hc hcc
  obtain ⟨f, hfc, hfi, hfs, hfo, hfn⟩ :=
    hB K N X o ε c'' c' T hstd hc'' hcc' hT σ (ha σ hσ) (not_forall.mp hbad)
  obtain ⟨I, hinv, hval, hcoc, hbd⟩ := hI K N X o c'' hstd hc'' f hfc hfi hfs
  have hIv : IsInvariantCochain₂ X.vertexAction₂ I := hinv
  have h0 : cs D I = 0 := by
    have h := hZ D₀ hD₀ f hfc hfi fun z hz => hfs z (short_mono X hcc hz)
    rw [← h]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hval x (hD x hx).1 (hD x hx).2, Int.cast_mul]
    ring
  have h1 : bs P I = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hcoc x (hP x hx).1 (hP x hx).2, mul_zero]
  have h2 : cs R I = 0 := Finset.sum_eq_zero fun x hx => by
    rw [hbd x (hR x hx).1.1 (hR x hx).1.2 (hR x hx).2, mul_zero]
  have h3 : cs a I = 0 := by
    have h := heq I hIv
    rw [h0, h1, h2, add_zero, add_zero] at h
    exact h.symm
  have hIσ : I σ ≠ 0 := by
    rw [hval σ (hT.fine σ (ha σ hσ)).1 (hT.fine σ (ha σ hσ)).2.1]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (hT.nd σ (ha σ hσ))) hfn
  have h4 : cs a I = ((∑ x ∈ a.support with (orbitRel X _).r σ x, a x : ℤ) : ℂ) * I σ := by
    rw [Int.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    split_ifs with hr
    · obtain ⟨g, rfl⟩ := hr
      rw [hinv]
    · have hx0 : I x = 0 := by
        rw [hval x (hT.fine x (ha x hx)).1 (hT.fine x (ha x hx)).2.1]
        refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_)
        rw [hfo x (ha x hx) (fun g h => hr ⟨g, h⟩) y hy.1, zero_mul]
      rw [hx0, mul_zero]
  rw [h3] at h4
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h4.symm).resolve_right hIσ)

end ArtinGaloisProofs.v6_deg

namespace ArtinGalois.SmallRelativeCycleSubdivision
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

theorem deg_holds : ArtinGalois.SmallRelativeCycleSubdivision.Deg := by
  unfold ArtinGalois.SmallRelativeCycleSubdivision.Deg
  intro hI hB K _ _ N X o ε c c'' c' T D a R P hstd hc hcc hcc' hFD hT hD hZ ha hP hR heq
  refine ⟨a.filter fun σ => ∀ i, X.Short c' (σ i), fun σ hσ => ?_, fun f hf => ?_⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hσ
    exact ⟨ha σ hσ.1, hσ.2⟩
  · have hz : ∑ x ∈ a.support with ¬ ∀ i, X.Short c' (x i), (a x : ℂ) * f x = 0 := by
      refine Finset.sum_cancels_of_partition_cancels (ArtinGaloisProofs.v6_deg.orbitRel X _) fun σ hσ => ?_
      rw [Finset.mem_filter] at hσ
      have h := ArtinGaloisProofs.v6_deg.deg_core hI hB X o ε c c'' c' T D a R P hstd hc hcc hcc' hFD hT hD hZ ha hP hR heq σ hσ.1 hσ.2
      calc _ = ∑ x ∈ a.support with (ArtinGaloisProofs.v6_deg.orbitRel X _).r σ x, (a x : ℂ) * f σ := by
            rw [Finset.filter_filter]
            refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun x hx => ?_
            · constructor
              · rintro ⟨h1, h2⟩
                exact (ArtinGaloisProofs.v6_deg.orbitRel X _).iseqv.symm h2
              · intro h2
                refine ⟨?_, ?_⟩
                · obtain ⟨g, rfl⟩ := h2
                  rw [ArtinGaloisProofs.v6_deg.short_tr X hstd]
                  exact hσ.2
                · exact (ArtinGaloisProofs.v6_deg.orbitRel X _).iseqv.symm h2
            · obtain ⟨g, rfl⟩ := (Finset.mem_filter.mp hx).2
              exact congrArg _ (hf g σ)
        _ = 0 := by rw [← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul]
    show ∑ x ∈ a.support, (a x : ℂ) * f x = ∑ x ∈ (a.filter _).support, ((a.filter _) x : ℂ) * f x
    rw [← Finset.sum_filter_add_sum_filter_not a.support (fun x => ∀ i, X.Short c' (x i)), hz, add_zero,
      Finsupp.support_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hx).2]

end ArtinGalois.SmallRelativeCycleSubdivision
