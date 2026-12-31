import Gln.AnabelianGeometry.Foundations.Statements.FiniteLevel.PointsToLevel
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.PairingAsymptotics
noncomputable section
open Classical Matrix
namespace PadicSections.G.TraceMeansPart03
open Function PadicSections.G.FunctionFieldLanglands PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FrobeniusCount PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements FrobeniusElementExistence₄ GenericPurity
theorem cp {E m m' k : Type} [CommRing E] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] [Fintype k] [DecidableEq k] (N : Matrix k k E) (e : m ≃ k) (e' : m' ≃ k) :
    (N.submatrix e e).charpoly = (N.submatrix e' e').charpoly := (charpoly_reindex e.symm N).trans (charpoly_reindex e'.symm N).symm
theorem main : Pts → HomSystemPurityStatement := fun hp ka kb _ _ _ l _ A _ _ _ a d io hb h _ P X Y ⟨e, he⟩ ⟨_, _, x1, x2⟩ ⟨_, _, y1, y2⟩ => by
  have x2 := x2 io
  have y2 := y2 io
  have u : P.Unr kb ka a := fun z hz g hg => Units.ext (by
    rw [he, x1 z hz g hg, map_inv, y1 z hz g hg]; simp)
  have r : ∀ g, rt P g = mm (rt X g) ((rt Y g).map (·⁻¹)) := fun g => by
    rw [← system_eigenvalues_inv, ← system_eigenvalues_dual, ← eigenvalues_tensorSystem, rt, rt, ← M_eq, he, M_ten_eq_kr, kr, M_dual, M_eq, M_eq, cp _ e finProdFinEquiv.symm]
    rfl
  have ev : ∀ n (z : A →ₐ[ka] kb), P.ev n z = mm (X.ev n z) ((Y.ev n z).map (·⁻¹)) := fun n z => by
    unfold LadicGaloisSystem.ev
    split_ifs
    · exact r _
    · simp [mm]
  simp only [LadicGaloisSystem.Pure, zero_mul, Real.rpow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at x2 y2 ⊢
  refine ⟨u, fun n hn z hz x hx => ?_, fun n hn z hz => ⟨?_, ?_⟩⟩
  · rw [ev n z, mem_pairwiseMul] at hx
    obtain ⟨x, hx, _, hy0, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy0
    simp [x2 n hn z hz x hx, y2 n hn z hz y hy]
  · refine (TraceOrthogonality.cj io _ (x2 n hn z hz.1)).2.trans (Nat.cast_le.2 ?_)
    unfold LadicGaloisSystem.ev; split_ifs
    exacts [(card_system_eigenvalues X _).le, by simp]
  · rw [LadicGaloisSystem.tr, LadicGaloisSystem.tr, LadicGaloisSystem.tr, ev n z, ← starRingEnd_apply, ← (TraceOrthogonality.cj io _ (y2 n hn z hz.1)).1, ← map_mul]
    simpa [GenericPurity.ps] using congrArg io (powerSum_pairwiseMul _ _ 1)
end PadicSections.G.TraceMeansPart03
