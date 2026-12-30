import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.ExponentIndependence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.GeneralPosition.FirstOrderVanishingLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A hiding TangentKernelIsTranslation
attribute [local instance 100] LieRing.ofAssociativeRing

theorem tangentSpannedByHigherDegree_of_inner_up_to_scalar {p : ℕ} [Fact p.Prime] {g : ℕ} (𝒟 : ℕ → Set (HandleIndex g → HandleFreeAlgebra p g)) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (Y : HandleIndex g → Matrix n n ℂ_[p]) (i : ℕ) (h : ∀ ζ, (∀ m > i, ∀ δ ∈ 𝒟 m, (mu (FreeAlgebra.lift ℚ_[p] Y ∘ δ) ζ).trace = 0) →
      ∃ (Z : Matrix n n ℂ_[p]) (s : _ → ℂ_[p]), ∀ k, ζ k = Z * Y k - Y k * Z + scalar n (s k)) : TangentSpannedByHigherDegree 𝒟 Y i := by
  intro ξ hξ
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  obtain ⟨ζ, hζ⟩ := c3_dual f
  have hf := fun w hw => (hζ w).symm.trans (hf w (Submodule.subset_span hw))
  have t2 : ∀ k, (ζ k).trace = 0 := fun k => by
    obtain ⟨v, hv, -⟩ := exists_J_mulVec_eq (Pi.single k (1 : ℂ_[p]))
    have := hf (fun i => v i • 1) (.inl fun k => ⟨v k, by simp [smul_one_eq_diagonal]⟩)
    rw [c3_mul, symplecticContract, hv] at this
    simpa [Pi.single_apply, ite_smul, -Fintype.sum_sum_type] using this
  obtain ⟨Z, s, hs⟩ := h ζ fun m hm δ hδ => hf _ (.inr ⟨m, hm, δ, hδ, rfl⟩)
  have : ζ = fun k => Z * Y k - Y k * Z := funext fun k => by
    have := t2 k
    rw [hs, trace_add, trace_sub, trace_mul_comm, sub_self] at this
    have : s k = 0 := by simpa using this
    simp [hs, this]
  rw [hζ, c3_anti, this, trace_mu_commutator_eq, hξ]; simp

theorem innerDuality_step {p : ℕ} [Fact p.Prime] {g : ℕ} {n : Type} [Fintype n] [DecidableEq n] (Y ζ : HandleIndex g → Matrix n n ℂ_[p])
    {S : Matrix (HandleIndex g) (HandleIndex g) ℚ_[p]} (hS : S ∈ symplecticGroup (Fin g) ℚ_[p]) (o : Fin g) (v : HandleIndex g → ℚ_[p]) (v2 : v (.inr o) = 0) {N : ℕ} (hN : Even N)
    (δ : HandleIndex g → HandleFreeAlgebra p g) (d1 : mu δ ia + mu ia δ = 0) (d2 : ∀ i ≠ .inr o, ∑ j, S i j • δ j = (fun t => ⁅matrixActOnFamily S (ia (p := p)) (.inl o), t⁆)^[N] (∑ j, tv v i j • matrixActOnFamily S ia j))
    (d3 : ∀ (φ : HandleFreeAlgebra p g →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0) (h : (mu (FreeAlgebra.lift ℚ_[p] Y ∘ δ) ζ).trace = 0) :
    (fq N (matrixActOnFamily S (du Y ζ) (.inl o)) (symplecticContract v (matrixActOnFamily S (du Y ζ)))).snd = 0 := by
  rw [← mu_symplectic_invariant hS, c3_key hS o v v2 hN δ _ rfl d2 d1 d3 Y _ _ rfl rfl, mu_add_left, c3_mul, mu_single_inr_left] at h
  have e1 : matrixActOnFamily S (du Y ζ) = du (matrixActOnFamily S Y) (matrixActOnFamily S ζ) := funext fun k => sum_smul_eq_dualNumberMatrixOfPair _ _ _
  have e2 : symplecticContract v (du (matrixActOnFamily S Y) (matrixActOnFamily S ζ)) = dualNumberMatrixOfPair (symplecticContract v (matrixActOnFamily S Y)) (symplecticContract v (matrixActOnFamily S ζ)) := sum_smul_eq_dualNumberMatrixOfPair _ _ _
  rw [e1, e2]
  refine (c3_der _ _ _ _ _ _ _).trans ?_
  rw [neg_smul, neg_mul, neg_neg, smul_mul_assoc, trace_add, trace_smul, Algebra.smul_def, map_inv₀, map_ofNat] at h
  rw [hN.neg_one_pow]
  linear_combination 2 * h

theorem horizontalPart_holds : HorizontalPart := by
  intro p _ g 𝒟 n _ _ n3 hN hm
  have : Nonempty n := Fintype.card_pos_iff.1 (by omega)
  have sp := sp_holds₃
  rcases hN with ⟨g2, m, m1, m2, o, η, hη, hn⟩ | ⟨rfl, o, η, hη, inf⟩
  · obtain ⟨Y, hM, hC, hY, hG⟩ := onePunctureFamily_C4 p n g m g2 m1 m2 n3
    refine ⟨Y, ⟨hC, hY⟩, fun _ => hM, fun i => tangentSpannedByHigherDegree_of_inner_up_to_scalar 𝒟 Y i fun ζ h => hG (i + 1) ζ fun x u hx l hl =>
      c3_sz (sz_main sp) o hη (Nat.mul_ne_zero (by omega) (by omega)) _ (fun S hS hs v v1 v2 => ?_) x u hx⟩
    obtain ⟨δ, d1, d2, d3⟩ := hn S hS hs (matrixActOnFamily S ia) (fun _ => rfl) l (by omega) _ (((sp ℚ_[p] g fun _ => True).1 v).1 fun _ _ => trivial).1
      (((sp ℚ_[p] g fun i => i ≠ o).1 v).1 (by rintro (i | i) hi rfl <;> contradiction)).2
    exact innerDuality_step Y ζ hS o v v2 (m2.mul_right l) δ (hm _ δ d1) d2 d3 (h _ (by nlinarith) δ d1)
  · obtain rfl : o = 0 := Subsingleton.elim _ _
    obtain ⟨Y, hC, hY, hG⟩ := E.le_C4 p n _ inf (fun m h => h.1) n3
    refine ⟨Y, ⟨hC, hY⟩, fun h => by omega, fun i => tangentSpannedByHigherDegree_of_inner_up_to_scalar 𝒟 Y i fun ζ h => hG (i + 1) ζ fun x u m hl hi =>
      E.snd_form_sum_smul_eq_zero hη (by omega) _ (fun S hS hs => ?_) x u⟩
    obtain ⟨δ, d1, d2, d3⟩ := hl.2 S hS hs (matrixActOnFamily S ia) fun _ => rfl
    have := innerDuality_step Y ζ hS 0 (Pi.single (.inl 0) 1) (by simp) hl.1 δ (hm _ δ d1) (fun i hi => ?_) d3 (h _ (by omega) δ d1)
    · simpa [symplecticContract_eq_sum] using this
    · obtain rfl : i = .inl 0 := by
        rcases i with i | i
        · rw [Subsingleton.elim i 0]
        · exact absurd (by rw [Subsingleton.elim i 0]) hi
      rw [d2, sum_tv_smul_eq_smul_symplecticContract]
      simp [symplecticContract_eq_sum]
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
