import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Polarisation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.TwoVariableDeformation
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Slice D} (M : MainRep Y) (hY : Y.Laws)
  {w : Place p} (hw : w ∈ D.R) {τ φ : D.GK} (hq : Marked.IsOver ⟨w, τ, φ⟩ D.K)
include hY hw hq

theorem patching_of (H : Bool → M.A[X]) (δ : Bool → M.A) (d : Bool → ℕ) (hsum : d false + d true = p)
    (hδ : ∀ b, residue M.A (δ b) = 1) (h0 : ∀ b, (H b).coeff 0 = 1) (hd : ∀ b, (H b).natDegree ≤ d b)
    (hres : ∀ b, (H b).map (residue M.A) = (1 - C (residue M.A (D.branch M.A b φ)) * X) ^ d b)
    (hZ4 : ∀ b T, D.IsGoodModulus T → IsFreeFamily p ![cl D.K T τ, cl D.K T φ] → mapCoeff _ (algebraMap Y.Λ M.A) (Y.Θ false b T) ∈ Ideal.span
      {algebraMap M.A _ (δ b) * of M.A (toCl _ T τ) - 1, aeval (algebraMap M.A _ (D.branch M.A b φ) * of M.A (toCl _ T φ)) (H b)}) :
    (M.ρ φ).charpolyRev = H false * H true ∧ (M.ρ τ - δ false • 1) * aeval (M.ρ φ) (H true).reverse = 0 ∧
      (M.ρ τ - δ true • 1) * aeval (M.ρ φ) (H false).reverse = 0 := by
  have hdeep := D.R_deep w hw
  have hω : D.ω φ = -1 := D.R_ω w hw _ hq.isFrob
  have hτD : (τ : 𝔾 p) ∈ w.D ⊓ D.K := ⟨w.I_le_D hq.isTau.1.1, τ.2⟩
  choose d1 hm d2 hr using fun b => reverse_spec (residue M.A) ((D.branch M.A b φ).isUnit.map _).ne_zero (h0 b) (hd b) (hres b)
  obtain ⟨κ, _, _, _, _, hκ⟩ := exists_setup M hY (Sum.elim (fun b => X - C (δ b)) fun b => (H b).reverse)
    (by rintro (b | b); exacts [monic_X_sub_C _, hm b]) (Sum.elim (fun _ => 1) fun b => D.branch M.A b φ)
    (by rintro (_ | _ | _) <;> simp [hω]) (by rintro (b | b); exacts [⟨1, by simp [hδ]⟩, ⟨_, hr b⟩])
  have inj := FaithfulSMul.algebraMap_injective M.A κ
  have key : ∀ b α (N : Matrix (ZMod p) (ZMod p) κ), (X - C α) ^ ((H b).reverse.map (algebraMap M.A κ)).rootMultiplicity α ∣
      ((M.ρ φ).map (algebraMap M.A κ) + N * (M.ρ τ - δ b • 1).map (algebraMap M.A κ)).charpoly := by
    intro b α N
    by_cases hα : ((H b).reverse.map (algebraMap M.A κ)).IsRoot α
    swap
    · rw [rootMultiplicity_eq_zero hα, pow_zero]; exact one_dvd _
    obtain ⟨P, g, hg, hΓ, hl, hP⟩ := hκ Unit (fun _ => ⟨w, τ, φ⟩) (fun _ => ⟨⟨hq, hdeep⟩, .inr hw⟩) (.inl b) (.inr b)
      (algebraMap M.A κ (δ b)) α (by simp) (by rwa [IsRoot, eval_map] at hα)
    obtain ⟨ℓ, hℓ⟩ := hl _ M.isRep (fun _ _ _ _ _ _ => rfl) b
    have hP := hP ()
    simp only [cl_coe, Sum.elim_inl, Sum.elim_inr, map_one, mul_one] at hP
    have := P.pow_dvd_charpoly (Main.side_le D false) (isRep_tw M M.isRep b) (spans_tw M (spans M hY) b) hg hΓ hℓ ⟨hq, hdeep⟩
      (.inr hw) (Set.iUnion_subset fun _ => le_rfl) (tw_apply M b (eps_frob hdeep hq.isFrob)) hP.1 hP.2 (H := H b) le_rfl
      (fun T hT hf => Ideal.mem_of_dvd _ (main_good M hY false b hT).dvd (hZ4 b T hT hf)) (pow_rootMultiplicity_dvd _ α) N
    rwa [tw_apply M b (hdeep.2 hτD), Main.branch_eq_one D b (D.K1_le_Kω (D.K1_unram w ⟨hq.isTau.1.1, D.K_le_F τ.2⟩)),
      Units.val_one, one_smul] at this
  have hc : ∀ b, Commute (M.ρ τ - δ b • 1) (M.ρ φ) := fun b =>
    (Commute.map (Subtype.ext (hdeep.commute hτD ⟨hq.isFrob.mem_D, φ.2⟩) : τ * φ = φ * τ) M.ρ).sub_left ((Commute.one_left _).smul_left _)
  obtain ⟨h, h'⟩ := blocks _ inj (hc false) (hc true) (hm false) (hm true)
    (isCoprime_of_map (hm false) (residue M.A) _ inj (by
      rw [hr, hr]
      exact (isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (by simpa [hω, one_add_one_eq_two] using two_ne_zero_residue M))).pow))
    (by rw [d2, d2, hsum, ZMod.card]) (key false) (key true)
  have hrr : ∀ b, (H b).reverse.reverse = H b := fun b => by rw [reverse, d2, reverse, d1, reflect_reflect]
  exact ⟨by rw [← Matrix.reverse_charpoly, h, reverse_mul_of_domain, hrr, hrr], h'⟩

theorem patching :
    (M.ρ φ).charpolyRev = (Y.Hplus ⟨w, τ, φ⟩ * Y.Hminus ⟨w, τ, φ⟩).map (algebraMap Y.Λ M.A) ∧
    ∀ e : Y.Λ[X], (Y.Hplus ⟨w, τ, φ⟩).reverse ∣ e → (Y.Hminus ⟨w, τ, φ⟩).reverse ∣ 1 - e →
      M.ρ τ = 1 + (algebraMap Y.Λ M.A (Y.δ ⟨w, τ, φ⟩) - 1) • aeval (M.ρ φ) (e.map (algebraMap Y.Λ M.A)) := by
  have hω : D.ω φ = -1 := D.R_ω w hw _ hq.isFrob
  obtain ⟨a0, a1, a2⟩ := hY.Hplus_spec _ hw hq
  obtain ⟨b0, b1, b2⟩ := hY.Hminus_spec _ hw hq
  obtain ⟨h, h1, h2⟩ := patching_of M hY hw hq (fun b => (cond b (Y.Hminus ⟨w, τ, φ⟩) (Y.Hplus ⟨w, τ, φ⟩)).map (algebraMap Y.Λ M.A))
    (fun b => algebraMap Y.Λ M.A (cond b (Y.δ ⟨w, τ, φ⟩) 1)) (cond · (p / 2) (p / 2 + 1))
    (by have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (odd D); simp only [cond]; omega)
    (by
      rintro (_ | _)
      · simp
      · have := (residue_eq_zero_iff _).mpr (map_nonunit (algebraMap Y.Λ M.A) _ (Y.𝔓_le (hY.δ_axis _ hw hq)))
        rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at this)
    (by simp [a0, b0]) (fun b => natDegree_map_le.trans (by cases b; exacts [a1, b1]))
    (fun b => by rw [map_map, ← ResidueField.map_comp_residue, ← map_map]; cases b <;> simp [a2, b2, hω])
    (fun b T hT hf => by
      have z := hY.Z4 false b T hT.toIsModulus _ hq hw hf
      obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.mp (show Y.Θ false b T ∈ Ideal.span
        {algebraMap Y.Λ _ (cond b (Y.δ ⟨w, τ, φ⟩) 1) * of Y.Λ (cl D.K T τ) - 1,
          aeval (of Y.Λ (cl D.K T φ)) (D.eulerPoly b φ (cond b (Y.Hminus ⟨w, τ, φ⟩) (Y.Hplus ⟨w, τ, φ⟩)))} by
            cases b
            · rw [cond_false, map_one, one_mul]; exact z.1
            · exact z.2)
      refine Ideal.mem_span_pair.mpr ⟨mapCoeff _ (algebraMap Y.Λ M.A) x, mapCoeff _ (algebraMap Y.Λ M.A) y, ?_⟩
      rw [← e, Setting.eulerPoly, aeval_comp, map_add, map_mul, map_mul (mapCoeff _ _),
        map_aeval_eq_aeval_map (φ := algebraMap Y.Λ M.A) (RingHom.ext fun a => (mapCoeff_algebraMap _ a).symm)]
      simp only [map_mul, map_sub, map_one, aeval_C, aeval_X, mapCoeff_algebraMap, mapCoeff_of, cl_coe, one_mul,
        D.sqrtEps_eq_one (eps_frob (D.R_deep w hw) hq.isFrob), Units.val_one, D.map_branch (algebraMap Y.Λ M.A)])
  refine ⟨by rw [h, Polynomial.map_mul]; rfl, fun e ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hrev : ∀ H : Y.Λ[X], (H.map (algebraMap Y.Λ M.A)).reverse = H.reverse.map (algebraMap Y.Λ M.A) := fun H => by
    rw [reverse, natDegree_map_eq_of_injective M.injective, reflect_map]; rfl
  simp only [cond, hrev, map_one, one_smul] at h1 h2
  have k1 : (M.ρ τ - 1) * aeval (M.ρ φ) ((1 - e).map (algebraMap Y.Λ M.A)) = 0 := by
    rw [hy, Polynomial.map_mul, map_mul, ← mul_assoc, h1, zero_mul]
  have k2 : (M.ρ τ - algebraMap Y.Λ M.A (Y.δ ⟨w, τ, φ⟩) • 1) * aeval (M.ρ φ) (e.map (algebraMap Y.Λ M.A)) = 0 := by
    rw [hx, Polynomial.map_mul, map_mul, ← mul_assoc, h2, zero_mul]
  rw [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one] at k1
  rw [← sub_eq_zero, ← (congrArg₂ (· + ·) k1 k2).trans (add_zero _)]
  simp only [sub_mul, mul_sub, sub_smul, one_smul, mul_one, one_mul, smul_mul_assoc]
  abel

end ArtinSoluble.R.Nine
