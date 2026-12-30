import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.PointDifferences
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Residues
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscMembership
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
section D
variable {l f r r' : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
  {F : Type} [Field F] [Algebra Ω F] {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'}

theorem exists_finite_avoiding_places_and_points (X : ModelInDiscsAtInfinity M τ S.C) (B : Set (HPlace Ω F)) (hB : B.Finite) (Z : Set Ω) (hZ : Z.Finite) :
    ∃ T0 : Set Ω, T0.Finite ∧ ∀ j z, ‖b.j z‖ < 1 → z ∉ T0 → z ∉ Z ∧ X.Q j z ∉ B := by
  refine ⟨Z ∪ ⋃ j : Fin (r + 1), ⋃ Q ∈ B, {z | ‖b.j z‖ < 1 ∧ X.Q j z = Q}, ?_, ?_⟩
  · refine hZ.union (Set.finite_iUnion fun j => hB.biUnion fun Q _ => ?_)
    refine Set.Subsingleton.finite ?_
    rintro z ⟨hz, hzQ⟩ z' ⟨hz', hz'Q⟩
    have h1 := (((X.pt j z hz).1 (X.Q j z)).1 rfl).2
    have h2 := (((X.pt j z' hz').1 (X.Q j z')).1 rfl).2
    rw [hzQ] at h1
    rw [hz'Q] at h2
    exact PadicSections.G.FrobeniusTraceConstantExtension.value_at_place_unique₂ _ h1 h2
  · intro j z hs hz
    exact ⟨fun h => hz (Or.inl h), fun hQ => hz (Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨X.Q j z, hQ, hs, rfl⟩⟩))⟩

theorem prime_nsmul_picardSystem_succ (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z : S.Z} (hy : X.PicardSequenceMapsTo y z) (n : ℕ) : l • y (n + 1) = y n := by
  obtain ⟨h1, e1⟩ := hy (n + 1)
  obtain ⟨h0, e0⟩ := hy n
  have hz : l • S.at z (n + 1) = S.at z n := by
    have h2 := congrFun z.2 n
    simp [CompatibleDivisionSequences] at h2
    have h3 := congrArg Subtype.val (sub_eq_zero.mp h2)
    simpa [Sv.at, Ce.at] using h3
  have : (⟨l • y (n + 1), nsmul_mem h1 l⟩ : M.SameDiscClasses) = ⟨y n, h0⟩ := by
    apply X.cls.1
    rw [show (⟨l • y (n + 1), nsmul_mem h1 l⟩ : M.SameDiscClasses) = l • ⟨y (n + 1), h1⟩ from rfl, map_nsmul, ← e1, ← e0, hz]
  exact congrArg Subtype.val this

theorem levelComponent_zsmul_sum (S' : Sv P r') {ι : Type} [Fintype ι] (N : ℤ) (v : ι → S'.Z) (n : ℕ) :
    S'.at (N • ∑ i, v i) n = N • ∑ i, S'.at (v i) n := by
  let Fh : S'.Z →+ S'.C.toCe.Q := ((S'.C.toCe.G 1).subtype.comp
    (Pi.evalAddMonoidHom (fun _ : ℕ => ↥(S'.C.toCe.G 1)) n)).comp (CompatibleDivisionSequences l _).subtype
  show Fh (N • ∑ i, v i) = N • ∑ i, Fh (v i)
  rw [map_zsmul, map_sum]

theorem divisorClass_add_neg_single_zero (S : Sv P r) : (∀ s t, S.dv (s + t) = S.dv s + S.dv t) ∧ (∀ s, S.dv (-s) = -S.dv s) ∧
    (∀ q, S.dv (Finsupp.single q 1) = S.C.toCe.cl (S.C.pt q.1 q.2)) ∧ S.dv 0 = 0 := by
  refine ⟨fun s t => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), fun s => ?_, fun q => ?_, ?_⟩
  · unfold Sv.dv
    rw [Finsupp.sum_neg_index (by simp)]
    simp [Finsupp.sum, neg_smul]
  · unfold Sv.dv; rw [Finsupp.sum_single_index (by simp), one_smul]
  · simp [Sv.dv]

theorem patchedCorrespondence_divisor_sum {m : ℕ} (T : Fin m → Tm E S S') :
    let Es : (Fin (r + 1) × ℂ_[l] →₀ ℤ) → S'.C.toCe.Q := fun s => ∑ i, s.sum fun q m => m • (T i).ep q.1 q.2
    (∀ s t, Es (s + t) = Es s + Es t) ∧ (∀ s, Es (-s) = -Es s) ∧ (∀ q, Es (Finsupp.single q 1) = ∑ i, (T i).ep q.1 q.2) ∧ Es 0 = 0 := by
  intro Es
  refine ⟨fun s t => ?_, fun s => ?_, fun q => ?_, by simp [Es]⟩
  · simp only [Es, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  · simp only [Es, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_neg_index (by simp)]
    simp [Finsupp.sum, neg_smul]
  · simp only [Es]
    exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.sum_single_index (by simp), one_smul]

end D
end PadicSections.G.LocalCurveModels
