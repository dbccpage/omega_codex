import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.PlacesAbove

namespace PadicSections
namespace Y
open PadicSections.B IsDedekindDomain

section
variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [CharZero F']
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

attribute [local instance] PadicSections.H.isDedekindDomain_integralClosure_place₃ PadicSections.H.LNormE_frac PadicSections.H.LNormF_fin PadicSections.H.isTorsionFree_place_integralClosure

set_option linter.deprecated false in
theorem exists_places_over_with_orders {y : F'} (hy : IsUnif P y)
    (hres : ∀ a : F', a ∈ P.1 → ∃ c : K, P.1.valuation (a - algebraMap K F' c) < 1) :
    ∃ (s : Finset (HPlace K F)) (o : HPlace K F → ℕ),
      (∀ Q, Q ∈ s ↔ PadicSections.H.LNormA_res (F' := F') Q = P) ∧
      (∀ Q ∈ s, 0 < Q.deg ∧ ∀ t : F, IsUnif Q t →
        Q.1.valuation (algebraMap F' F y) = Q.1.valuation t ^ o Q) ∧
      ∑ Q ∈ s, o Q * Q.deg = Module.finrank F' F := by
  classical
  set p := IsLocalRing.maximalIdeal P.1
  have hp0 : p ≠ ⊥ := place_maximalIdeal_ne_bot P
  set T := IsDedekindDomain.primesOverFinset p (integralClosure P.1 F)
  have hT : ∀ I ∈ T, I.IsPrime ∧ I.LiesOver p := fun I hI =>
    (IsDedekindDomain.mem_primesOverFinset_iff hp0 (integralClosure P.1 F)).1 hI
  let hv : ∀ I ∈ T, HeightOneSpectrum (integralClosure P.1 F) := fun I hI =>
    ⟨I, (hT I hI).1, by have := (hT I hI).2; exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 I⟩
  let g : T → HPlace K F := fun I => PadicSections.H.LNormE_Q P (hv I.1 I.2)
  let o : HPlace K F → ℕ := fun Q =>
    if h : PadicSections.H.LNormA_res (F' := F') Q = P then p.ramificationIdx' (PadicSections.H.LNormE_v P Q h).asIdeal else 0
  have hmemT : ∀ w : HeightOneSpectrum (integralClosure P.1 F), w.asIdeal ∈ T := fun w =>
    (IsDedekindDomain.mem_primesOverFinset_iff hp0 (integralClosure P.1 F)).2
      ⟨w.isPrime, PadicSections.H.LNormC_liesOver (O := P.1) w⟩
  have ho : ∀ w, o (PadicSections.H.LNormE_Q P w) = p.ramificationIdx' w.asIdeal := fun w => by
    simp only [o, dif_pos (PadicSections.H.LNormE_res P w)]
    rw [PadicSections.H.LNormE_v_Q]
  refine ⟨T.attach.image g, o, fun Q => ?_, fun Q hQ => ?_, ?_⟩
  · constructor
    · intro hQ
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.1 hQ
      exact PadicSections.H.LNormE_res P _
    · intro hQ
      refine Finset.mem_image.2 ⟨⟨_, hmemT (PadicSections.H.LNormE_v P Q hQ)⟩, Finset.mem_attach _ _, ?_⟩
      exact PadicSections.H.LNormE_Q_v P Q hQ
  · obtain ⟨I, -, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨?_, fun t ht => ?_⟩
    · rw [deg_placeOfPrimeAbove_eq_inertiaDeg P hres]; exact inertiaDeg_primeAbove_pos P _
    · rw [ho]; exact valuation_uniformizer_eq_pow_ramificationIdx₂ P hy _ ht
  · rw [Finset.sum_image (fun I _ J _ h =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (placeOfPrimeAbove_injective P _ _ h)))]
    calc ∑ I ∈ T.attach, o (g I) * (g I).deg
        = ∑ I ∈ T.attach, (fun J => p.ramificationIdx' J * p.inertiaDeg' J) I.1 :=
          Finset.sum_congr rfl fun I _ => by
            show o (PadicSections.H.LNormE_Q P (hv I.1 I.2)) * (PadicSections.H.LNormE_Q P (hv I.1 I.2)).deg = _
            rw [ho, deg_placeOfPrimeAbove_eq_inertiaDeg P hres]
      _ = ∑ J ∈ T, p.ramificationIdx' J * p.inertiaDeg' J :=
          Finset.sum_attach T (fun J => p.ramificationIdx' J * p.inertiaDeg' J)
      _ = Module.finrank F' F := Ideal.sum_ramification_inertia (integralClosure P.1 F) F' F hp0

end
end Y
end PadicSections
