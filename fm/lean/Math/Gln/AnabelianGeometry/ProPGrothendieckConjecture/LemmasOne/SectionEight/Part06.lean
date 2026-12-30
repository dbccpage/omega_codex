import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.Main
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.PolynomialAction

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Val)
open scoped Classical

theorem eq_zero_of_zsmul_eq_zero_padic_module {l : ℕ} [Fact l.Prime] {H : Type} [AddCommGroup H] [Module ℚ_[l] H] {N : ℤ} (h : N ≠ 0) {x : H} (e : N • x = 0) : x = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ_[l]] at e
  exact (smul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 h)

theorem up_key {l : ℕ} [Fact l.Prime] {A Z ι : Type} [AddCommGroup A] [Module ℚ_[l] A] [AddCommGroup Z] [Module ℚ_[l] Z] [Fintype ι] (gA : Module.End ℚ_[l] A) (gZ : Z →ₗ[ℚ_[l]] Z)
    (π : Z ≃ₗ[ℚ_[l]] Z) (c : ℤ) (J : ι → Z →ₗ[ℚ_[l]] A) (J' : ι → A →ₗ[ℚ_[l]] Z) {N : ℕ} (N0 : 0 < N) (L : AddSubgroup (Module.End ℚ_[l] A)) (hL : ∀ q ∈ L, Commute gA q) (j : A →ₗ[ℚ_[l]] Z)
    (h2 : ∀ z, π z = c • z → N • z = ∑ s, J' s (J s z)) (hJ : ∀ s, J s ∘ₗ gZ = gA ∘ₗ J s) (hS : ∀ s, PadicSections.G.LocalCurveModels.IsInSaturation L (J s ∘ₗ j)) (ej : ∀ z, π (j z) = c • j z) (pg : ∀ x, π (gZ x) = gZ (π x)) :
    j ∘ₗ gA = gZ ∘ₗ j := by
  refine LinearMap.ext fun z => sub_eq_zero.1 ?_
  have ew : π (j (gA z) - gZ (j z)) = c • (j (gA z) - gZ (j z)) := by
    rw [map_sub, ej, pg, ej, map_zsmul, smul_sub]
  have hs : ∀ s, J s (j (gA z) - gZ (j z)) = 0 := fun s => by
    obtain ⟨N1, N10, hN1⟩ := hS s
    have c4 : J s (gZ (j z)) = gA (J s (j z)) := LinearMap.congr_fun (hJ s) (j z)
    have c5 : gA (N1 • J s (j z)) = N1 • J s (j (gA z)) := LinearMap.congr_fun (hL _ hN1).eq z
    refine eq_zero_of_zsmul_eq_zero_padic_module (l := l) N10 ?_
    rw [map_sub, smul_sub, sub_eq_zero, c4, ← c5, map_zsmul]
  have h5 := h2 _ ew
  rw [Finset.sum_eq_zero fun s _ => by rw [hs s, map_zero]] at h5
  exact eq_zero_of_zsmul_eq_zero_padic_module (l := l) (N := (N : ℤ)) (by exact_mod_cast N0.ne') (by rw [natCast_zsmul]; exact h5)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem up_holds : PullbacksCommuteWithFrobenius := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X
  refine ⟨fun x y e J' sh up z => coverMapCommutesFrobenius_of Pf.hN1 Pf.hN2 Pf.hW1 Pf.hG1 l Λ.f r k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S x y e J' sh up z, ?_⟩
  rintro ⟨n, u, u', N₀, bl₀⟩ j ⟨jπ, jS⟩ σ hσ
  obtain ⟨N, N0, bl⟩ : ∃ N, 0 < N ∧ IsRationalDualBasisFamily M k τ a u u' N := by
    by_cases hn : Nonempty (Fin M.n)
    · exact ⟨N₀, (bl₀ hn.some).1.1, bl₀⟩
    · exact ⟨1, one_pos, fun i => (hn ⟨i⟩).elim⟩
  obtain ⟨x₀, y₀, e₀, J, J', h1, h2, -, h4⟩ := Pf.hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl
  have JL : ∀ s, J s ∈ InducedHomLattice X Λ.E := fun s => AddSubgroup.subset_closure ⟨s.1, u' s.1 s.2, (h1 s).2.2.1⟩
  have gc : ∀ q ∈ AddSubgroup.closure ({1, Λ.Y.I 0, Λ.Y.I 1, Λ.Y.I 0 * Λ.Y.I 1} : Set (Module.End ℚ_[l] Λ.E.toSv.Z)), Commute (Λ.E.V.g σ) q := by
    have hI := fun s => (Pf.hG4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y).2.2.2.1 σ s hσ
    intro q hq
    induction hq using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      exacts [Commute.one_right _, hI 0, hI 1, (hI 0).mul_right (hI 1)]
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | neg x _ hx => exact hx.neg_right
  have d := (Pf.hD2 l Ω κ F b M k r S.D S.K τ S.C X).1
  have pg : ∀ x, S.V.π (S.V.g σ x) = S.V.g σ (S.V.π x) := fun x => by
    refine sub_eq_zero.1 ((Pf.hC2 l Λ.f r k Λ.ρ Λ.R S.K Λ.P S.D S.C S.V _).2 (fun n => (d n).imp fun δ hδ => ⟨hδ.1, fun y hy hn => (hδ.2 y hy hn).1⟩) fun p => ?_)
    rw [map_sub, ((S.V.pe p).2 _).1, ((S.V.pe p).1 _).2.2 σ hσ, ((S.V.pe p).1 _).2.2 σ hσ, ((S.V.pe p).2 _).1, ((Λ.P.ga σ hσ).2.2.2.2 _).2.2, sub_self]
  have eE := frobenius_eq_pow_smul Pf.hC3 Pf.hG4 Λ.E Λ.Y
  have ej : ∀ z, S.V.π (j z) = (((ε : ℤ) * l) ^ Λ.f) • j z := fun z =>
    (jπ z).trans ((congrArg j (eE z)).trans (map_zsmul j _ _))
  exact up_key (Λ.E.V.g σ) (S.V.g σ) S.V.π _ J J' N0 _ gc j h2 (fun s => (h4 (J s) (JL s)).2.2.1 σ hσ) (fun s => jS (J s) (JL s)) ej pg
end ProPGrothendieck.ProPGrothendieckLemmas
