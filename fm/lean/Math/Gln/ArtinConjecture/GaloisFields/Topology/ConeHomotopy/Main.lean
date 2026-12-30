import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.ConeHomotopy
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z ArtinGalois.CupProductOnCone ArtinGalois.PointwiseConeHomotopy
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConeHomotopyComponents

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def gF {d : ℕ} (T : FiniteAdelicGeneralLinear₂ K N → (Fin d → X.H) → ℂ) (t : Fin d → X.Z) : ℂ :=
  if (∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2 then T (X.tag t).out (fun i => (t i).1) else 0

theorem faceFunction_vertexAction {d : ℕ} {T : FiniteAdelicGeneralLinear₂ K N → (Fin d → X.H) → ℂ}
    (hT : ∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) →
      T (iK K N g * a * u) (fun i => X.act g (y i)) = T a y)
    (h0 : d = 0 → ∀ a a' y, T a y = T a' y) (g : GL (Fin N) K) (t : Fin d → X.Z) :
    gF X T (fun i => X.vertexAction₂ g (t i)) = gF X T t := by
  have hc : ((∀ i, (X.vertexAction₂ g (t i)).1 ∈ X.cone) ∧ ∀ i j, (X.vertexAction₂ g (t i)).2 = (X.vertexAction₂ g (t j)).2) ↔
      ((∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2) := by
    simp only [Setup.vertexAction₂, ArtinGaloisProofs.StabilizerFiniteness.act_cone_iff, smul_left_cancel_iff]
  unfold gF
  by_cases h : (∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2
  · rw [if_pos h, if_pos (hc.2 h)]
    by_cases hd : 0 < d
    · have e1 : X.tag (fun i => X.vertexAction₂ g (t i)) = QuotientGroup.mk (iK K N g * (X.tag t).out) := by
        unfold Setup.tag
        rw [dif_pos hd, dif_pos hd]
        show iK K N g • (t ⟨0, hd⟩).2 = _
        conv_lhs => rw [← QuotientGroup.out_eq' (t ⟨0, hd⟩).2]
        rfl
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * (X.tag t).out)
      rw [e1, hu]
      exact hT g _ u u.2 _ fun i => h.1 i
    · have hd0 : d = 0 := by omega
      subst hd0
      rw [h0 rfl _ (X.tag t).out]
      congr 1
      funext i
      exact i.elim0
  · rw [if_neg h, if_neg (fun hh => h (hc.1 hh))]

theorem faceFunction_eq_zero_of_boundary {d : ℕ} {T : FiniteAdelicGeneralLinear₂ K N → (Fin d → X.H) → ℂ} {η : X.ValuedDifferentialForm X.q} {c : ℝ} (hS : X.Std)
    (hη : ∀ x ∈ X.cone, ∀ a, X.Short c (x, QuotientGroup.mk a) → η x a = 0)
    (hloc : ∀ a y, (∀ i, y i ∈ X.cone) → (∀ x ∈ convexHull ℝ (Set.range y), η x a = 0) → T a y = 0)
    (t : Fin d → X.Z) (hb : X.Bdc c (Finset.univ.image t)) : gF X T t = 0 := by
  unfold gF
  split_ifs with h
  · refine hloc _ _ h.1 fun x hx => ?_
    obtain ⟨a', ha', v, hv, hlat, hh⟩ := hb
    obtain ⟨_, ⟨i, rfl⟩⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
    have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hsub : Set.range (fun i => (t i).1) ⊆
        ((Finset.univ.image t).image Prod.fst : Set X.H) := by
      rintro _ ⟨j, rfl⟩
      simp
    have hx' := convexHull_mono hsub hx
    have hxc : x ∈ X.cone := ((ArtinGaloisProofs.CapProductCycle.cone_convex X).convexHull_subset_iff.2
      (by rintro _ ⟨j, rfl⟩; exact h.1 j)) hx
    have htag : X.tag t = QuotientGroup.mk a' := by
      unfold Setup.tag
      rw [dif_pos hd]
      exact ha' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    refine hη x hxc _ ?_
    rw [QuotientGroup.out_eq', htag]
    exact ArtinGaloisProofs.CapProductCycle.short_of X hS hv hlat (hh x hx')
  · rfl

theorem alexanderWhitneyHomotopy_of (h : PointwiseHomotopyOperator) : AlexanderWhitneyHomotopy := by
  intro K _ _ N X₀
  obtain ⟨ε, hε⟩ := h K N X₀
  refine ⟨ε, fun X hm hfix η c hη hS hsh β hβ => ?_⟩
  have hη0 : X.Closed0 false η := ⟨hη.smooth, hη.eqv, hη.lev, hη.scale, hη.basic, hη.closed⟩
  obtain ⟨T, hnat, hloc, h0, hid⟩ := hε X hm hfix η hη0 β hβ
  refine ⟨gF X T, fun g t => faceFunction_vertexAction X hnat h0 g t, fun t hb => faceFunction_eq_zero_of_boundary X hS hsh hloc t hb,
    fun e σ hσ hc => ?_⟩
  rw [hid e (X.tag σ).out σ hσ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold gF
  rw [if_pos ⟨fun i => hσ _, fun i j => hc _ _⟩]
  by_cases hd : 0 < Fintype.card X.ι - 1
  · have h1 : X.tag (fun i => σ (e ▸ k.succAbove i)) = X.tag σ := by
      unfold Setup.tag
      rw [dif_pos hd, dif_pos (by omega)]
      exact hc _ _
    rw [h1]
  · exact h0 (by omega) _ _ _
end ArtinGaloisProofs.ConeHomotopyComponents

theorem ArtinGalois.PointwiseConeHomotopy.alexanderWhitneyHomotopyOfPointwise_holds : ArtinGalois.PointwiseConeHomotopy.AlexanderWhitneyHomotopyOfPointwise := fun h => ArtinGaloisProofs.ConeHomotopyComponents.alexanderWhitneyHomotopy_of h
