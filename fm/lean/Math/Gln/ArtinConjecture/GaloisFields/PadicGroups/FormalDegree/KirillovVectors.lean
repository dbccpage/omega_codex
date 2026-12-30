import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SchurOrthogonality
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SmoothIrreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CongruenceSubgroups
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.CellSupport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
variable {x : LocalCorrespondence.LF} {m n : ℕ}

theorem sc_iso {σ τ : LocalCorrespondence.Irr x n} {L : Lam x n} (hσ : IsCInd σ L) (hτ : IsCInd τ L) (h : σ.SC) : τ.SC := by
  obtain ⟨T, hTi, hTr, hTe⟩ := hσ
  obtain ⟨S, hSi, hSr, hSe⟩ := hτ
  have hex : ∀ a : σ.V, ∃ b : τ.V, S b = T a := fun a => by
    have ha : T a ∈ Set.range T := ⟨a, rfl⟩
    rw [hTr, ← hSr] at ha
    exact ha
  choose φ hφ using hex
  have hsur : ∀ b : τ.V, ∃ a : σ.V, φ a = b := fun b => by
    have hb : S b ∈ Set.range S := ⟨b, rfl⟩
    rw [hSr, ← hTr] at hb
    obtain ⟨a, ha⟩ := hb
    exact ⟨a, hSi (by rw [hφ, ha])⟩
  let Φ : σ.V →ₗ[ℂ] τ.V :=
    { toFun := φ
      map_add' := fun a b => hSi (by simp [hφ])
      map_smul' := fun c a => hSi (by simp [hφ]) }
  have heq : ∀ g a, Φ (σ.π g a) = τ.π g (Φ a) := fun g a => hSi (funext fun y => by
    show S (φ (σ.π g a)) y = S (τ.π g (φ a)) y
    rw [hφ, hTe, hSe, hφ])
  intro i hi hin
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨a, rfl⟩ := hsur b
  have ha : a ∈ (⊤ : Submodule ℂ σ.V) := trivial
  rw [← h i hi hin] at ha
  have := Submodule.mem_map_of_mem (f := Φ) ha
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨u, a, rfl⟩, rfl⟩
  exact ⟨u, Φ a, by rw [map_sub, heq]⟩

def normalisingUniformiserPower (D : LocalCorrespondence.Ms x) (n : ℕ) (r : ℝ) : x.Kˣ :=
  open scoped Classical in
  D.ϖ ^ (-(if h : ∃ j : ℤ, r = (x.q : ℝ) ^ ((n : ℤ) * j) then h.choose else 0))

theorem norm_zz_pow_eq (D : LocalCorrespondence.Ms x) (n : ℕ) {r : ℝ} (h : ∃ j : ℤ, r = (x.q : ℝ) ^ ((n : ℤ) * j)) :
    ‖((normalisingUniformiserPower D n r : x.Kˣ) : x.K)‖ ^ n = r := by
  have e := h.choose_spec
  rw [normalisingUniformiserPower, dif_pos h, Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.a5_e1c.norm_unif D.unif]
  conv_rhs => rw [e]
  have hq : SymplecticTransfer.qv x.v = (x.q : ℝ) := by simp [SymplecticTransfer.qv, LF.q]
  rw [hq, ← zpow_natCast (_ ^ _ : ℝ) n, ← _root_.zpow_mul, _root_.inv_zpow']
  congr 1
  ring

theorem normalisingUniformiserPower_one (D : LocalCorrespondence.Ms x) (hn : 0 < n) : normalisingUniformiserPower D n 1 = 1 := by
  have h : ∃ j : ℤ, (1 : ℝ) = (x.q : ℝ) ^ ((n : ℤ) * j) := ⟨0, by simp⟩
  have e := h.choose_spec
  have hq := q_gt x
  have hj : (n : ℤ) * h.choose = 0 := by
    refine (zpow_right_injective₀ (zero_lt_one.trans hq) hq.ne') ?_
    simp only
    rw [← e, zpow_zero]
  rcases mul_eq_zero.1 hj with h0 | h0
  · omega
  · rw [normalisingUniformiserPower, dif_pos h, h0, neg_zero, zpow_zero]

def wt (D : LocalCorrespondence.Ms x) (n : ℕ) (ω : x.Kˣ →* ℂˣ) (r : ℝ) : ℝ := Complex.normSq (ω (normalisingUniformiserPower D n r) : ℂ)

theorem wt_pos (D : LocalCorrespondence.Ms x) (n : ℕ) (ω : x.Kˣ →* ℂˣ) (r : ℝ) : 0 < wt D n ω r :=
  Complex.normSq_pos.2 (Units.ne_zero _)

def WeightedFunction (D : LocalCorrespondence.Ms x) (ω : x.Kˣ →* ℂˣ) (W : x.G (m + 1) → ℂ) (g : x.G (m + 1)) : ℂ :=
  (wt D (m + 1) ω ‖g.val.det‖ : ℂ) * W g

theorem det_lc {M : Type} (φ : ℝ → M) : IsLocallyConstant fun g : x.G n => φ ‖g.val.det‖ :=
  lc_right (integralGLSubgroup_open.mem_nhds (one_mem _)) fun g a ha => by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup ha, mul_one]

theorem Wt_lc (D : LocalCorrespondence.Ms x) (ω : x.Kˣ →* ℂˣ) {σ : LocalCorrespondence.Irr x (m + 1)} {ψ : AddChar x.K Circle}
    {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) : IsLocallyConstant (WeightedFunction D ω W) :=
  (det_lc fun r => (wt D (m + 1) ω r : ℂ)).mul (isLocallyConstant_of_mem_whittakerModel hW)

theorem Wt_one (D : LocalCorrespondence.Ms x) (ω : x.Kˣ →* ℂˣ) (W : x.G (m + 1) → ℂ) : WeightedFunction D ω W 1 = W 1 := by
  simp [WeightedFunction, wt, normalisingUniformiserPower_one D m.succ_pos]

theorem mem_principalCongruenceSubgroup_of_inKm_of_one_le {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {l : ℕ} (hl : 1 ≤ l) {X : IntegralLocalMatrix x m} {g : x.G m}
    (hg : InCongruenceSubgroup₂ ϖ l X g) : g ∈ PrincipalCongruenceSubgroupGL x.v (Fin m) l := by
  rw [mem_principalCongruenceSubgroupGL_pos hl]
  intro a b
  unfold InCongruenceSubgroup₂ at hg
  rw [hg, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, ArtinGaloisProofs.a5_e1c.norm_unif hϖ]
  refine mul_le_of_le_one_right (pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) _) ?_
  exact Valued.toNormedField.norm_le_one_iff.2 (X a b).2

theorem unitriangular_cornerEmbed {v : x.G m} (hv : SymplecticTransfer.UniT v) : SymplecticTransfer.UniT (dG v) := by
  intro i j l
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  all_goals simp only [blockEmbedding_val₃, ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.of_apply, Matrix.one_apply, Fin.val_last, Fin.val_castSucc, lt_irrefl, Fin.is_lt, dite_false, dite_true]
  all_goals first
    | exact (hv _ _ (Fin.castSucc_le_castSucc_iff.1 l)).trans (by simp [Matrix.one_apply])
    | simp

theorem exists_whittaker_weighted_kirillov (hK : KirillovContainsFiniteDoubleCosetSupport) (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} (hg : σ.Generic) (ω : x.Kˣ →* ℂˣ)
    {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh D.ψ) (hc : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun h : x.G m => WeightedFunction D ω W (dG h)) :
    ∃ Wb ∈ σ.Wh D.ψ, ∀ h : x.G m, Wb (dG h) = WeightedFunction D ω W (dG h) := by
  classical
  obtain ⟨V, hV, eV⟩ := whittaker_right_invariant_nhds_one hW
  have hV' : (fun g : x.G m => dG g) ⁻¹' V ∈ 𝓝 (1 : x.G m) :=
    continuous_blockEmbedding₃.continuousAt.preimage_mem_nhds (by rwa [map_one])
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hV'
  obtain ⟨LH, hLH⟩ := exists_principalCongruenceSubgroupGL ((ArtinGaloisProofs.a5_e1b.isOpen_levelSubgroup (n := m) (ϖ := D.ϖ) (M + 1)).mem_nhds
    (show (1 : x.G m) ∈ (ArtinGaloisProofs.a5_e1b.LevelCongruenceSet₂ D.ϖ (M + 1) : Set (x.G m)) from ⟨0, by unfold InCongruenceSubgroup₂; simp⟩))
  obtain ⟨T0, hT0, hcov⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin m) LH) (integralGLSubgroup_compact (v := x.v) (ι := Fin m))
  refine (hK x D m σ hg (fun h => WeightedFunction D ω W (dG h)) (fun h v hv => ?_)
    ⟨D.ϖ, M + 1, (hc.2.toFinset ×ˢ T0).image (fun p => tμ m x.v p.1 * p.2), D.unif, by omega, fun X h g hX => ?_,
      fun h hne => ?_⟩).elim fun Wb hh => ⟨Wb, hh.1, fun h => by
      have := hh.2 h
      rwa [← blockEmbedding_val₃, LocalCorrespondence.LocalFunctionalEquation.ev_val] at this⟩
  · have hv' : SymplecticTransfer.UniT v := (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff v).2 hv
    have hd := unitriangular_cornerEmbed hv'
    simp only [WeightedFunction, map_mul]
    rw [whittaker_unitriangular_mul₂ hW hd, Units.val_mul, det_mul, norm_mul, uni_det hd, norm_one, one_mul]
    have hs : supA (dG v).val = ∑ i : Fin m, ∑ j : Fin m, if i.val + 1 = j.val then v.val i j else 0 := by
      rw [ArtinGaloisProofs.KirillovCellSupport.superdiagonalSum_eq_sum_sum, Fin.sum_univ_castSucc]
      simp [Fin.sum_univ_castSucc, blockEmbedding_val₃, ArtinGalois.EllipticWhittakerLocal.QL.d1, Fin.is_lt]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs <;> first | rfl | (exfalso; have := i.isLt; omega)
    rw [hs]
    ring
  · have hk := mem_principalCongruenceSubgroup_of_inKm_of_one_le D.unif (by omega) hX
    simp only [WeightedFunction, map_mul]
    rw [eV _ _ (hM _ (principalCongruenceSubgroupGL_anti (Nat.le_succ M) hk)), Units.val_mul, det_mul, norm_mul,
      det_dG_eq_det g, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ hk), mul_one]
  · obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL h
    have hμ : μ ∈ hc.2.toFinset := hc.2.mem_toFinset.2 ⟨k, hk, fun e0 => hne (by
      have hd := unitriangular_cornerEmbed hu
      simp only [WeightedFunction, mul_assoc u, map_mul, mul_eq_zero] at e0 ⊢
      rw [whittaker_unitriangular_mul₂ hW hd, Units.val_mul, det_mul, uni_det hd, one_mul]
      rcases e0 with e0 | e0
      · exact absurd (Complex.ofReal_eq_zero.1 e0) (wt_pos _ _ _ _).ne'
      · simp [e0])⟩
    obtain ⟨t, ht, htk⟩ := hcov k hk
    obtain ⟨X, hX⟩ := hLH _ htk
    exact ⟨_, Finset.mem_image.2 ⟨(μ, t), Finset.mem_product.2 ⟨hμ, ht⟩, rfl⟩, u, t⁻¹ * k, X,
      (ArtinGaloisProofs.KirillovCellSupport.unitriangular_iff u).1 hu, hX, by group⟩

end ArtinGaloisProofs.DeepPlaceOrthogonality
