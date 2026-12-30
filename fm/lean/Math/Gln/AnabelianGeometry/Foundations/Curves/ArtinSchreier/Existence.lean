import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.ModelStatement
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.IsDomain
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.FunctionField
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem degree_artinSchreier_polynomial (l : ℕ) (hl : 2 ≤ l) : (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)).degree = l := by
  rw [sub_sub, degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_X_add_C_lt_of_two_le l hl (X ^ 2 : Polynomial k)),
    degree_X_pow]

theorem pne (l : ℕ) (hl : 2 ≤ l) (c : k) : (X ^ l - X - C c : Polynomial k) ≠ 0 := by
  rw [sub_sub]; exact (monic_X_pow_sub (degree_X_add_C_lt_of_two_le l hl c)).ne_zero

theorem root_eq {l : ℕ} {Y w : F} (h : w ^ l - w = Y ^ 2) :
    (X ^ l - X - C (X ^ 2) : Polynomial (Polynomial k)).eval₂ (eval₂RingHom (algebraMap k F) Y) w = 0 := by
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, coe_eval₂RingHom, eval₂_X_pow, h, sub_self]

def psi (l : ℕ) (Y w : F) (h : w ^ l - w = Y ^ 2) : ArtinSchreierRing l k →+* F :=
  AdjoinRoot.lift (eval₂RingHom (algebraMap k F) Y) w (root_eq h)

theorem psi_mk (l : ℕ) (Y w : F) (h : w ^ l - w = Y ^ 2) (p : P2 k) :
    psi l Y w h (AdjoinRoot.mk _ p) = ev (algebraMap k F) Y w p := by
  rw [psi, AdjoinRoot.lift_mk]; rfl

theorem tr_Y {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) : Transcendental k Y := by
  obtain ⟨hl, -, -, hac, htr, -, hw⟩ := hA
  haveI := hac
  intro hY
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k Y
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hY.isIntegral))
  apply htr
  refine ⟨X ^ l - X - C (c ^ 2), pne l hl.two_le _, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, hw, hc]
  simp

theorem psi_inj {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) : Function.Injective (psi (k := k) l Y w hA.2.2.2.2.2.2) := by
  haveI : Fact l.Prime := ⟨hA.1⟩
  haveI := hA.2.2.1
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hA.2.1
  haveI : Module.Finite (Polynomial k) (ArtinSchreierRing l k) :=
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_X_sub_C_X_sq l hA.1.two_le k)).finite
  haveI : Algebra.IsIntegral (Polynomial k) (ArtinSchreierRing l k) := Algebra.IsIntegral.of_finite _ _
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := Polynomial k)
  rw [eq_bot_iff]
  intro p hp
  rw [Ideal.mem_comap, RingHom.mem_ker, AdjoinRoot.algebraMap_eq, psi, AdjoinRoot.lift_of] at hp
  rw [Ideal.mem_bot]
  by_contra hne
  exact tr_Y hA ⟨p, hne, by rw [aeval_def]; exact hp⟩

theorem In_of : ModelStatement.ArtinSchreierLowDegreeEvaluation := by
  intro l k F _ _ _ Y w hA p hp h0
  have h1 := psi_inj hA (a₁ := AdjoinRoot.mk _ p) (a₂ := 0) (by rw [psi_mk, map_zero]; exact h0)
  rw [AdjoinRoot.mk_eq_zero] at h1
  exact eq_zero_of_dvd_of_degree_lt h1 (by rw [degree_artinSchreier_polynomial l hA.1.two_le]; exact hp)

theorem artinSchreier_model_ff_holds : ModelStatement.ArtinSchreierIsFunctionField₂ := by
  intro l k F _ _ _ Y w hA
  obtain ⟨hl, -, -, hac, htr, hadj, hw⟩ := hA
  haveI := hac
  have htop : k⟮w⟯⟮Y⟯ = ⊤ := by
    apply restrictScalars_injective k
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, show ({w, Y} : Set F) = {Y, w} from Set.pair_comm _ _]
    exact hadj
  have hmem : w ^ l - w ∈ k⟮w⟯ := sub_mem (pow_mem (mem_adjoin_simple_self k w) _) (mem_adjoin_simple_self k w)
  have hint : IsIntegral k⟮w⟯ Y := by
    refine ⟨X ^ 2 - C ⟨w ^ l - w, hmem⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    rw [show algebraMap k⟮w⟯ F ⟨w ^ l - w, hmem⟩ = w ^ l - w from rfl, hw, sub_self]
  haveI : FiniteDimensional k⟮w⟯ (⊤ : IntermediateField k⟮w⟯ F) := htop ▸ adjoin.finiteDimensional hint
  haveI : FiniteDimensional k⟮w⟯ F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  refine ⟨⟨{Y, w}, by rw [Finset.coe_insert, Finset.coe_singleton]; exact hadj⟩, ⟨w, htr, Algebra.IsAlgebraic.of_finite _ _⟩, ?_⟩
  intro a ha
  exact minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

theorem Ex_of : ModelStatement.ArtinSchreierCurveExists := by
  intro l k _ hl hl2 hch hac
  haveI : Fact l.Prime := ⟨hl⟩
  haveI := hch
  haveI := hac
  haveI : IsDomain (ArtinSchreierRing l k) := artinSchreier_ring_isDomain l k hl2
  have hff := artinSchreierFunctionField_isFunField l k hl2
  have hrel := artinSchreier_root_pow_sub_sub_sq_eq_zero l k
  refine ⟨ArtinSchreierFunctionField l k, inferInstance, inferInstance, ArtinSchreierBaseCoord l k, ArtinSchreierRoot l k, hl, hl2, hch, hac, ?_, artinSchreier_adjoin_eq_top l k,
    by linear_combination hrel⟩
  intro hs
  obtain ⟨c, hc⟩ := hff.2.2 _ hs
  apply transcendental_artinSchreierBaseCoord l k hl.two_le
  refine ⟨X ^ 2 - C (c ^ l - c), X_pow_sub_C_ne_zero two_pos _, ?_⟩
  simp only [map_sub, map_pow, aeval_X, aeval_C, hc]
  linear_combination -hrel
end PadicSections.G.ArtinSchreierPicard.ArtinSchreierExistence₂
