import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.DiagonalSplitting
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Matrix ArtinGalois.LocalZetaUnfolding ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6dec

theorem dec_main (x : LocalCorrespondence.LF) (n : ℕ) (D : LocalCorrespondence.Ms x) (φ : Fn x n) (hn : 2 ≤ n) (hφ : IsSchwartzVanishingIf false φ) :
    ∃ (A : Finset (x.G n)) (m₀ : ℕ), ∀ m ≥ m₀, ∃ (r : ℕ) (a : Fin r → x.G n) (k : Fin r → RamanujanSelberg.KO x.v n)
      (f : Fin r → x.K → ℂ) (Φ : Fin r → Fn x n),
      (∀ i, a i ∈ A ∧ IsElementaryFunction D (f i) m (Φ i)) ∧ ∀ g : x.G n, PsiUnipotentIntegral D φ g.val = ∑ i, Φ i (g * (a i * (k i).1)⁻¹).val := by
  have hφ1 : IsLocallyConstant φ ∧ HasCompactSupport φ := hφ.1
  obtain ⟨δ, hδ0, hδ⟩ := phi_lc hφ
  obtain ⟨R, hR0, hR⟩ := exists_entry_bound_of_hasCompactSupport hφ1.2
  obtain ⟨s₀, hs₀⟩ := psi_nontriv D
  obtain ⟨m1, hm1, hm1δ⟩ := exists_level (x := x) hR0 hδ0
  obtain ⟨Nh, -, hNh⟩ := exists_level (x := x) (norm_nonneg s₀) hδ0
  obtain ⟨Nl, hNl⟩ := pow_unbounded_of_one_lt R (SymplecticTransfer.one_lt_residueCard₇ x.v)
  set W : ℕ := Nl + Nh with hWdef
  let i0 : Fin n := ⟨0, by omega⟩
  set E : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n =>
    if i.val = 0 then ({0} : Finset ℤ) else Finset.Icc (-(Nl : ℤ)) Nh with hEdef
  have hE : ∀ μ ∈ E, μ i0 = 0 ∧ ∀ r s, μ r - μ s ≤ W := by
    intro μ hμ
    rw [hEdef, Fintype.mem_piFinset] at hμ
    have hb : ∀ r, -(Nl : ℤ) ≤ μ r ∧ μ r ≤ Nh := by
      intro r
      have := hμ r
      by_cases hr : r.val = 0
      · rw [if_pos hr, Finset.mem_singleton] at this; rw [this]; omega
      · rw [if_neg hr, Finset.mem_Icc] at this; exact this
    refine ⟨?_, fun r s => ?_⟩
    · have := hμ i0; rw [if_pos rfl, Finset.mem_singleton] at this; exact this
    · have := hb r; have := hb s; push_cast [hWdef]; omega
  refine ⟨E.image (fun μ => SymplecticTransfer.tμ n x.v μ), m1 + W + 1, fun m hm => ?_⟩
  set m' := m + W
  let I := {μ // μ ∈ E} × CongruenceCosets x n m'
  let C : I → x.G n := fun i => SymplecticTransfer.tμ n x.v i.1.1 * rep i.2
  let N : I → ℂ := fun i => (CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v i.1.1) (SymplecticTransfer.tμ n x.v i.1.1) : ℂ)
  let e := (Fintype.equivFin I).symm
  have hc : ∀ ν ∈ E, ∀ J ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m',
      SymplecticTransfer.tμ n x.v ν * J * (SymplecticTransfer.tμ n x.v ν)⁻¹ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m :=
    fun ν hν J hJ => (conj_torusElement_mem_congruence (hE ν hν).2 hJ).1
  refine ⟨Fintype.card I, fun j => SymplecticTransfer.tμ n x.v (e j).1.1,
    fun j => ⟨rep (e j).2, by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact rep_mem _⟩,
    fun j => fE D φ (C (e j)) (N (e j)), fun j => ElementaryPiece D φ m (C (e j)) (N (e j)),
    fun j => ⟨Finset.mem_image_of_mem _ (e j).1.2, ?_⟩, fun g => ?_⟩
  · refine isEl_fE_PhiE D hφ hδ0 hδ hR0 hR hm1δ hm1 (by omega) (by omega) (C (e j)) ?_ (N (e j))
    intro jm hj
    have hW := (hE _ (e j).1.2).2
    have h1 := (cong_conj_torusElement (m := m - W) hW (j := jm) (by rwa [show m - W + W = m by omega])).2
    have hrep := rep_mem (e j).2
    have h2 := h1.conj (SymplecticTransfer.mem_integralGLSubgroup.1 (inv_mem hrep)).1 (SymplecticTransfer.mem_integralGLSubgroup.1 hrep).1
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have e3 : ((C (e j))⁻¹).val * jm * (C (e j)).val = ((rep (e j).2)⁻¹).val *
        (((SymplecticTransfer.tμ n x.v (e j).1.1)⁻¹).val * jm * (SymplecticTransfer.tμ n x.v (e j).1.1).val) * (rep (e j).2).val := by
      simp only [C, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [e3]; exact h2.mono (by omega)
  · have key : PsiUnipotentIntegral D φ g.val = ∑ i : I, ElementaryPiece D φ m (C i) (N i) (g * (C i)⁻¹).val := by
      simp only [elementaryPiece_mul_inv]
      by_cases hF : PsiUnipotentIntegral D φ g.val = 0
      · rw [hF]; simp only [zero_div, ite_self, Finset.sum_const_zero]
      obtain ⟨u, μ, k, hk, hu, hg⟩ := SymplecticTransfer.iwasawa_GL g
      set μ' := mu0 μ with hμ'
      have hsplit := torusElement_eq_dgG_mul (x := x) μ i0 rfl
      set w : UnipotentIndex n → x.K := fun s => u.val s.1.1 s.1.2
      have hu' : u = unipotentGL₂ w := Units.ext (by rw [val_unipotentGL]; exact unitriangular_val_eq_unip hu)
      have hg2 : g = unipotentGL₂ w * dgG _ (Units.ne_zero (SymplecticTransfer.unif x.v ^ μ i0)) * (SymplecticTransfer.tμ n x.v μ' * k) := by
        rw [hg, hsplit, hu', hμ']; group
      have hFk : PsiUnipotentIntegral D φ ((SymplecticTransfer.tμ n x.v μ).val * k.val) ≠ 0 := by
        intro h0; apply hF
        rw [hg, Units.val_mul, Units.val_mul, unitriangular_val_eq_unip hu, Matrix.mul_assoc, Fpsi_unipotent_mul D hφ, h0, mul_zero]
      rw [cocharacter_val_eq_diagonal] at hFk
      have hμE : μ' ∈ E := by
        rw [hEdef, Fintype.mem_piFinset]; intro i
        by_cases hi : i.val = 0
        · rw [if_pos hi, Finset.mem_singleton]; simp [hμ', mu0, hi]
        · rw [if_neg hi, Finset.mem_Icc]
          simp only [hμ', mu0, if_neg hi]
          exact ⟨exp_lo hNl (diag_le hR0 hR _ k hk hFk i),
            exp_hi hNh (diag_ge D hδ hδ0 s₀ hs₀ _ k hk hFk i (by omega))⟩
      have hScg : CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v μ') g = CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v μ') (SymplecticTransfer.tμ n x.v μ') := by
        rw [hg2, Sc_left, show SymplecticTransfer.tμ n x.v μ' * k = SymplecticTransfer.tμ n x.v μ' * ((⟨k, hk⟩ : LocalIntegralGL₂ x n) : x.G n) from rfl,
          Sc_right (hc μ' hμE)]
      have hpos := Sc_pos (m := m) (hc μ' hμE)
      have hcl : ∀ ν ∈ E, ∀ q : CongruenceCosets x n m', InElementarySupport m ((g * (SymplecticTransfer.tμ n x.v ν * rep q)⁻¹).val) → ν = μ' := by
        intro ν hν q hP
        funext i
        by_cases hi : i.val = 0
        · have : i = i0 := Fin.ext hi
          subst this
          rw [(hE ν hν).1]; simp [hμ', mu0, i0]
        · rw [show μ' i = μ i by simp [hμ', mu0, hi]]
          exact (class_eq (hE ν hν).2 (by omega) hu hk (rep_mem q) hg hP i (by omega)).symm
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨μ', hμE⟩]
      · have hterm : ∀ q : CongruenceCosets x n m', (if InElementarySupport m (g * (C (⟨μ', hμE⟩, q))⁻¹).val then
            PsiUnipotentIntegral D φ g.val / N (⟨μ', hμE⟩, q) else 0) =
            if InElementarySupport m ((g * (SymplecticTransfer.tμ n x.v μ' * rep q)⁻¹).val) then
              PsiUnipotentIntegral D φ g.val / (CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v μ') (SymplecticTransfer.tμ n x.v μ') : ℂ) else 0 := fun q => rfl
        rw [Finset.sum_congr rfl (fun q _ => hterm q), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [show (Finset.univ.filter fun q : CongruenceCosets x n m' => InElementarySupport m ((g * (SymplecticTransfer.tμ n x.v μ' * rep q)⁻¹).val)).card =
          CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v μ') g from rfl, hScg]
        have : (CongruenceCosetCount m m' (SymplecticTransfer.tμ n x.v μ') (SymplecticTransfer.tμ n x.v μ') : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
        field_simp
      · intro ν _ hν
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg]
        intro hP
        exact hν (Subtype.ext (hcl ν.1 ν.2 q hP))
      · simp
    rw [key]
    exact (e.sum_comp (fun i => ElementaryPiece D φ m (C i) (N i) (g * (C i)⁻¹).val)).symm

end ArtinGaloisProofs.z6dec
