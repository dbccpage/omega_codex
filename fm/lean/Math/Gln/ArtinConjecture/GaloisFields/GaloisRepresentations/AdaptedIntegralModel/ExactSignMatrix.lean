import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SignConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ContinuityAtOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.EigenvalueCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped Matrix Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section stage

theorem fd_kF {δ s : Qb} {F : Fld} (ok : Ok δ s F) : FiniteDimensional ℚ (kF δ F) := by
  haveI := ok.tr.1
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
  show FiniteDimensional ℚ ↥(F ⊔ IntermediateField.adjoin ℚ {δ})
  infer_instance

theorem norm_two_eq_one₂ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ‖(2 : Ql p)‖ = 1 := by
  have h := PadicAlgCl.norm_extends p (2 : ℚ_[p])
  rw [map_ofNat] at h
  rw [h]
  have : ‖((2 : ℕ) : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
    ((Nat.coprime_primes (Fact.out) Nat.prime_two).2 hp2)
  exact_mod_cast this

theorem stage3 {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) {δ s : Qb} {F : Fld} (ok : Ok δ s F) (r : Rep p (Ql p))
    (hrep : DworkFamily.St.IsRep (kF δ F) r) (hred : RedBar δ s F r) :
    ∃ (Z : GL (Fin p) (Ql p)) (E : Cf p) (u : G), FiniteDimensional ℚ_[p] E ∧ u ∈ Gal (kF δ F) ∧ u s ≠ s ∧
      (∀ g ∈ Gal (kF δ F), ∀ i j, (Z * r g * Z⁻¹).val i j ∈ E) ∧
      (∀ g ∈ Gal (kF δ F), Int (Z * r g * Z⁻¹).val) ∧
      (∀ g ∈ CompositumGaloisStabilizer δ s F, IsNearIdentity (Z * r g * Z⁻¹).val) ∧
      (∀ g ∈ Gal (kF δ F), g ∉ CompositumGaloisStabilizer δ s F → IsNearIdentity (sg p (Ql p) (-1) * (Z * r g * Z⁻¹).val)) ∧
      (Z * r u * Z⁻¹).val = sg p (Ql p) (-1) := by
  set H := Gal (kF δ F) with hH
  have hp2 : p ≠ 2 := by omega
  have hr1 : r 1 = 1 := DworkFamily.SatakeParameterLemmas.rho_one hrep
  have hrmul : ∀ a ∈ H, ∀ b ∈ H, r (a * b) = r a * r b := hrep.1
  haveI hfd : FiniteDimensional ℚ (kF δ F) := fd_kF ok
  obtain ⟨X₁, r₁, hX₁⟩ := DworkFamily.T.lat p p (kF δ F) hfd r hrep
  have hq : AutomorphicRepresentationsGL.IsRepQ H (gen r₁) := by
    obtain ⟨h1, h2⟩ := DworkFamily.SatakeParameterLemmas.lift_rep hrep hX₁
    exact ⟨fun a ha b hb => by simp only [gen]; rw [h1 a ha b hb, map_mul], h2⟩
  obtain ⟨E₁, hE₁, hE₁m⟩ := AutomorphicRepresentationsGL.LB.def_fld hq
  let R₁ : G → Matrix (Fin p) (Fin p) (Ql p) := fun g => (X₁ * r g * X₁⁻¹).val
  have hR₁gen : ∀ g ∈ H, R₁ g = (gen r₁ g).val := fun g hg => by simp only [R₁]; rw [hX₁ g hg]
  have hI₁ : ∀ g ∈ H, Int (R₁ g) := fun g hg i j => by
    rw [hR₁gen g hg]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 ((r₁ g).val i j).2
  have hE₁' : ∀ g ∈ H, ∀ i j, R₁ g i j ∈ E₁ := fun g hg i j => by
    rw [hR₁gen g hg]; exact hE₁m g hg i j
  have hR₁mul : ∀ a ∈ H, ∀ b ∈ H, R₁ (a * b) = R₁ a * R₁ b := fun a ha b hb => by
    simp only [R₁]; rw [hrmul a ha b hb, ← Units.val_mul]; congr 1; group
  have hR₁one : R₁ 1 = 1 := by simp [R₁, hr1]
  have hcp : ∀ g ∈ H, (rdM (R₁ g)).charpoly = (sg p (kl p) (chi s g)).charpoly := fun g hg => by
    rw [← signMatrix_int_map (chi s g) (Int.castRingHom (kl p)), Matrix.charpoly_map]
    refine red_charpoly (hI₁ g hg) _ fun i => ?_
    rw [← charpoly_signMatrix_eq_map]
    have e : (R₁ g).charpoly = (r g).val.charpoly := by
      simp only [R₁, Units.val_mul]
      rw [Matrix.coe_units_inv]
      exact Matrix.charpoly_units_conj X₁ (r g).val
    rw [e]; exact hred g hg i
  have hu : ∀ g ∈ CompositumGaloisStabilizer δ s F, (rdM (R₁ g) - 1) ^ p = 0 := fun g hg => by
    have hgs := (mem_Hp.1 hg)
    have := hcp g hgs.1
    rw [show chi s g = 1 from if_pos hgs.2, signMatrix_one, Matrix.charpoly_one, Fintype.card_fin] at this
    exact unip this
  obtain ⟨g₁, hg₁, hg₁s⟩ := ArtinGaloisProofs.B3proj.exists_refl ok
  have hg₁' : g₁ ∉ CompositumGaloisStabilizer δ s F := fun h => hg₁s (mem_Hp.1 h).2
  obtain ⟨Y, Y', ε, E₂, hYY', hε, hE₂, hE₁₂, hYE, hYI, hYN, hYD⟩ :=
    adapt hp2 H (CompositumGaloisStabilizer δ s F) Hp_le (mul_mem_compositumGaloisStabilizer_of_notMem ok) R₁ hR₁mul hR₁one hI₁ E₁ hE₁ hE₁' hu g₁ hg₁ hg₁'
  set R₂ : G → Matrix (Fin p) (Fin p) (Ql p) := fun g => Y' * R₁ g * Y with hR₂def
  have hY'Y : Y' * Y = 1 := mul_eq_one_comm.mp hYY'
  have hR₂mul : ∀ a ∈ H, ∀ b ∈ H, R₂ (a * b) = R₂ a * R₂ b := fun a ha b hb => by
    simp only [R₂]
    rw [hR₁mul a ha b hb, show Y' * R₁ a * Y * (Y' * R₁ b * Y) = Y' * R₁ a * (Y * Y') * R₁ b * Y by
      simp only [Matrix.mul_assoc], hYY', Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hR₂one : R₂ 1 = 1 := by simp [R₂, hR₁one, hY'Y]
  have hc₀ := cont_one (H := H) r hr1 hrep.2
  have hc₂ : ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ U, g ∈ H → Bd (R₂ g - 1) ε := by
    have h := cont_conj (H := (H : Set G)) hc₀ (Y' * X₁.val) ((X₁⁻¹).val * Y) (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X₁.val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mul, hY'Y])
    intro ε hε
    obtain ⟨U, hU, hUb⟩ := h ε hε
    refine ⟨U, hU, fun g hg hgH => ?_⟩
    have e : R₂ g = Y' * X₁.val * (r g).val * ((X₁⁻¹).val * Y) := by
      simp only [R₂, R₁, Units.val_mul, Matrix.mul_assoc]
    rw [e]; exact hUb g hg hgH
  set Su : Set G := (H : Set G) ∩ {g | g s ≠ s} with hSu
  have hSuc : IsClosed Su := (closed_Gal _).inter (closed_ne s)
  have hoddp : ∀ m : ℕ, g₁ ^ (p ^ m) ∈ Su := by
    intro m
    obtain ⟨k, hk⟩ := (Nat.Prime.odd_of_ne_two Fact.out hp2).pow (n := m)
    have := odd_pow_not_mem (mul_mem_compositumGaloisStabilizer_of_notMem ok) hg₁ hg₁' k
    rw [← hk] at this
    exact ⟨H.pow_mem hg₁ _, fun e => this (mem_Hp.2 ⟨H.pow_mem hg₁ _, e⟩)⟩
  obtain ⟨u, ⟨huH, hus⟩, hcl⟩ := exists_clusterPoint_of_continuousAt_one H Su hSuc (fun g hg => hg.1) R₂ hR₂mul hc₂ (fun m => g₁ ^ (p ^ m)) hoddp
  have hR₂I : ∀ g ∈ H, Bd (R₂ g) 1 := fun g hg => hYI g hg
  have hu' : u ∉ CompositumGaloisStabilizer δ s F := fun h => hus (mem_Hp.1 h).2
  have hsq : R₂ u * R₂ u = 1 := by
    have h := lim_quad (B₁ := 1) (B₂ := 1) (C := 1) zero_le_one Bd.one Bd.one (hR₂I u huH)
      (fun m => hR₂I _ (hoddp m).1) hcl (by
        intro ε hε
        have hg11 : g₁ * g₁ ∈ CompositumGaloisStabilizer δ s F := mul_mem_compositumGaloisStabilizer_of_notMem ok g₁ hg₁ g₁ hg₁ hg₁' hg₁'
        obtain ⟨M, hM⟩ := lim_pow (hYN _ hg11) p LocalLiftingRing.norm_l ε hε
        refine ⟨M, fun m hm => ?_⟩
        have e : R₂ (g₁ ^ p ^ m) * R₂ (g₁ ^ p ^ m) = R₂ (g₁ * g₁) ^ p ^ m := by
          rw [← hR₂mul _ (H.pow_mem hg₁ _) _ (H.pow_mem hg₁ _), ← (Commute.refl g₁).mul_pow,
            hom_pow R₂ hR₂one hR₂mul (H.mul_mem hg₁ hg₁)]
        simp only [Matrix.mul_one, Matrix.one_mul]
        rw [e]; exact hM m hm)
    simpa using h
  set D : Matrix (Fin p) (Fin p) (Ql p) := Matrix.diagonal ε with hD
  have hDD : D * D = 1 := diag_sq hε
  have hσD : IsNearIdentity (D * R₂ u) := hYD u huH hu'
  set Z3 : Matrix (Fin p) (Fin p) (Ql p) := (2⁻¹ : Ql p) • (1 + R₂ u * D) with hyp356
  have h2 : (2 : Ql p) ≠ 0 := two_ne_zero
  have hZ3 : IsNearIdentity Z3 := by
    have e : Z3 - 1 = (2⁻¹ : Ql p) • (D * (D * R₂ u) * D - 1) := by
      have e1 : D * (D * R₂ u) * D = R₂ u * D := by rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]
      rw [e1, hyp356]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      field_simp; ring
    intro i j
    rw [e, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_two_eq_one₂ hp2, inv_one, one_mul]
    exact IsNearIdentity.diag_conj hε hσD i j
  obtain ⟨hZ3'N, hZ3Z3'⟩ := hZ3.inv
  set Z3' := Z3⁻¹
  have hZ3'Z3 : Z3' * Z3 = 1 := mul_eq_one_comm.mp hZ3Z3'
  have hkey : R₂ u * Z3 = Z3 * D := by
    rw [hyp356, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      ← Matrix.mul_assoc, hsq, Matrix.one_mul, Matrix.mul_assoc, hDD, Matrix.mul_one, add_comm]
  have hZD : Z3' * R₂ u * Z3 = D := by
    rw [Matrix.mul_assoc, hkey, ← Matrix.mul_assoc, hZ3'Z3, Matrix.one_mul]
  have hcntcp : (rdM D).charpoly = (sg p (kl p) (-1)).charpoly := by
    rw [← signMatrix_int_map (-1) (Int.castRingHom (kl p)), Matrix.charpoly_map]
    refine red_charpoly (diag_int hε) _ fun i => ?_
    rw [← charpoly_signMatrix_eq_map]
    let W : (Matrix (Fin p) (Fin p) (Ql p))ˣ := ⟨Z3' * Y' * X₁.val, (X₁⁻¹).val * Y * Z3, by
      rw [show Z3' * Y' * X₁.val * ((X₁⁻¹).val * Y * Z3) = Z3' * (Y' * ((X₁.val * (X₁⁻¹).val) * Y) * Z3) by
        simp only [Matrix.mul_assoc], ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, hY'Y,
        Matrix.one_mul, hZ3'Z3], by
      rw [show (X₁⁻¹).val * Y * Z3 * (Z3' * Y' * X₁.val) = (X₁⁻¹).val * (Y * ((Z3 * Z3') * Y') * X₁.val) by
        simp only [Matrix.mul_assoc], hZ3Z3', Matrix.one_mul, hYY', Matrix.one_mul, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]⟩
    have e : D = W.val * (r u).val * W⁻¹.val := by
      rw [← hZD]
      simp only [W, R₂, R₁, Units.val_mul, Units.inv_mk, Matrix.mul_assoc]
    have e2 : D.charpoly = (r u).val.charpoly := by
      rw [e, Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj W _
    rw [e2, show (-1 : ℤˣ) = chi s u from (if_neg hus).symm]
    exact hred u huH i
  obtain ⟨π, hπ⟩ := count_eps hp2 ε hε hcntcp
  set Pm : Matrix (Fin p) (Fin p) (Ql p) := pm π with hPm
  set Qm : Matrix (Fin p) (Fin p) (Ql p) := qm π with hQm
  have hPQ : Pm * Qm = 1 := pm_mul_qm_eq_one π
  have hQP : Qm * Pm = 1 := mul_eq_one_comm.mp hPQ
  have hPmI : Int Pm := fun i j => by simp only [Pm, pm, Matrix.of_apply]; split_ifs <;> simp
  have hQmI : Int Qm := fun i j => by simp only [Qm, qm, Matrix.of_apply]; split_ifs <;> simp
  have hPDQ : Pm * D * Qm = sg p (Ql p) (-1) := by
    ext i j
    rw [permMatrix_conj_apply₄, hD]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, hπ]
    · rw [Matrix.diagonal_apply_ne _ (π.injective.ne h)]
      simp [sg, Matrix.diagonal_apply_ne _ h]
  obtain ⟨E₃, hE₃, hE₂₃, hZE⟩ := ext_field E₂ hE₂ Z3 Z3'
  let Zm : Matrix (Fin p) (Fin p) (Ql p) := Pm * Z3' * Y' * X₁.val
  let Zm' : Matrix (Fin p) (Fin p) (Ql p) := (X₁⁻¹).val * Y * Z3 * Qm
  have hZZ' : Zm * Zm' = 1 := by
    rw [show Zm * Zm' = Pm * (Z3' * (Y' * ((X₁.val * (X₁⁻¹).val) * Y) * Z3) * Qm) by
      simp only [Zm, Zm', Matrix.mul_assoc], ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, hY'Y,
      Matrix.one_mul, hZ3'Z3, Matrix.one_mul, hPQ]
  let Z : GL (Fin p) (Ql p) := ⟨Zm, Zm', hZZ', mul_eq_one_comm.mp hZZ'⟩
  have hZv : ∀ g, (Z * r g * Z⁻¹).val = Pm * (Z3' * R₂ g * Z3) * Qm := fun g => by
    simp only [Z, Zm, Zm', R₂, R₁, Units.val_mul, Units.inv_mk, Matrix.mul_assoc]
  have hE₀₁ : ∀ x : Ql p, x = 0 ∨ x = 1 → x ∈ E₃ := fun x hx => by
    rcases hx with rfl | rfl
    · exact zero_mem _
    · exact one_mem _
  have hPmE : ∀ i j, Pm i j ∈ E₃ := fun i j => hE₀₁ _ (by simp only [Pm, pm, Matrix.of_apply]; split_ifs <;> simp)
  have hQmE : ∀ i j, Qm i j ∈ E₃ := fun i j => hE₀₁ _ (by simp only [Qm, qm, Matrix.of_apply]; split_ifs <;> simp)
  refine ⟨Z, E₃, u, hE₃, huH, hus, fun g hg i j => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg hg' => ?_, ?_⟩
  · rw [hZv]
    have hR₂E : ∀ i j, R₂ g i j ∈ E₃ := mat_mem (mat_mem (fun i j => hE₂₃ (hYE i j).2)
      (fun i j => hE₂₃ (hE₁₂ (hE₁' g hg i j)))) (fun i j => hE₂₃ (hYE i j).1)
    exact mat_mem (mat_mem hPmE (mat_mem (mat_mem (fun i j => (hZE i j).2) hR₂E) fun i j => (hZE i j).1)) hQmE i j
  · rw [hZv]
    exact (hPmI.mul ((hZ3'N.int.mul (hR₂I g hg)).mul hZ3.int)).mul hQmI
  · rw [hZv]
    exact IsNearIdentity.conj hPmI hQmI hPQ (IsNearIdentity.conj hZ3'N.int hZ3.int hZ3'Z3 (hYN g hg))
  · rw [hZv, ← hPDQ]
    have e : Pm * D * Qm * (Pm * (Z3' * R₂ g * Z3) * Qm) =
        Pm * ((D * Z3' * D) * (D * R₂ g) * Z3) * Qm := by
      rw [show Pm * D * Qm * (Pm * (Z3' * R₂ g * Z3) * Qm) = Pm * (D * ((Qm * Pm) * (Z3' * R₂ g * Z3))) * Qm by
        simp only [Matrix.mul_assoc], hQP, Matrix.one_mul]
      congr 2
      rw [show D * Z3' * D * (D * R₂ g) * Z3 = D * Z3' * (D * D) * R₂ g * Z3 by simp only [Matrix.mul_assoc], hDD,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact IsNearIdentity.conj hPmI hQmI hPQ (((IsNearIdentity.diag_conj hε hZ3'N).mul (hYD g hg hg')).mul hZ3)
  · rw [hZv, hZD, hPDQ]
end stage
end ArtinGaloisProofs.SchurConjugationElimination
