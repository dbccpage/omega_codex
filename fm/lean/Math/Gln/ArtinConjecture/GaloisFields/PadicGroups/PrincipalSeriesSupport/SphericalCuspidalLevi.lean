import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.InducedSubquotients
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem sph_cusp_lev [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : JD v (Fin n) G) (hΛ : ∀ μ, μ ∈ D.Λ) {π : Representation ℂ G V} (hs : Smooth π)
    (hc : D.Cusp π) {x : V} (hx : x ∈ fx π D.K) (h0 : x ≠ 0) : ∀ a b, D.r a b → a = b := by
  classical
  intro a₁ b₁ r₁
  obtain ⟨l0, hl0⟩ := Module.Projective.exists_dual_eq_one ℂ h0
  let l := l0 ∘ₗ ej hs D.K_cpt
  obtain ⟨C, c1, b⟩ := D.cusp_cpt hs hc 0 x
  obtain ⟨C', a', b'⟩ := D.fibre c1 0
  let S := {g | g ∈ D.G0 ∧ l (π g x) ≠ 0}
  have hS : IsCompact S := a'.of_isClosed_subset ((Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono D.K_le_G0 D.K_open)).inter
    (((orb_lc hs x).comp l).isClopen_fiber 0).compl.isClosed) fun g hg => b' g hg.1 (b g fun e => hg.2 (by
      rw [show D.J 0 = D.K from congrArg _ principalCongruenceSubgroupGL_zero] at e; simp [l, ej_eq_zero_of_mem_cv _ _ e]))
  let B : Finset (Fin n) := Finset.univ.filter fun c => D.r a₁ c
  have memB : ∀ {c}, c ∈ B ↔ D.r a₁ c := fun {c} => by simp [B]
  let nm : G → ℝ := fun g => ‖fun p : B × Fin n => (D.φ g).val p.1 p.2‖
  have le : ∀ g a b, D.r a₁ a → ‖(D.φ g).val a b‖ ≤ nm g := fun g a b ha =>
    norm_le_pi_norm (fun p : B × Fin n => (D.φ g).val p.1 p.2) (⟨a, memB.2 ha⟩, b)
  obtain ⟨g, hg, hm⟩ := hS.exists_isMaxOn (f := nm) ⟨1, one_mem _, by simp [l, ej_eq_self_of_mem_fx hs D.K_cpt hx, hl0]⟩
    (continuous_pi fun p => (gl_entry_cont _ _).comp D.emb.continuous).norm.continuousOn
  obtain ⟨k, hk, μ, hμ, k', hk', rfl⟩ := D.cartan g
  have ht : l (π (D.t μ) x) ≠ 0 := by simpa [l, pi_mul, hx k' hk', ej_apply_translate hs D.K_cpt hk] using hg.2
  have t0 : D.t μ ∈ D.G0 := by
    simpa [D.G0.mul_mem_cancel_left (D.K_le_G0 hk), D.G0.mul_mem_cancel_right (D.K_le_G0 hk')] using hg.1
  by_contra ne
  obtain ⟨a, ha0, ha⟩ := B.exists_min_image μ ⟨a₁, memB.2 (D.r.refl _)⟩
  have ra : D.r a₁ a := memB.1 ha0
  have et : D.φ (D.t μ) = tG v μ := D.φ_t hμ
  have q0 := zpow_pos (residueCard_pos₃ v) (-μ a)
  have hblk : ∀ (g : G) i j, ¬ D.r i j → (D.φ g).val i j = 0 := D.blk
  have hn : nm (k * D.t μ * k') ≤ qv v ^ (-μ a) := (pi_norm_le_iff_of_nonneg q0.le).2 fun p => by
    show ‖(D.φ (k * D.t μ * k')).val p.1 p.2‖ ≤ _
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, et, uniformizerTorus_val, Matrix.mul_assoc, mul_apply]
    refine norm_sum_le_of_le_local _ _ q0.le fun c _ => ?_
    rw [diagonal_mul, norm_mul, norm_mul, norm_unif_zpow]
    by_cases hc' : D.r a₁ c
    · have h1 : qv v ^ (-μ c) ≤ qv v ^ (-μ a) :=
        zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by have := ha c (memB.2 hc'); omega)
      have k1 : ‖(D.φ k).val p.1 c‖ ≤ 1 := (mem_integralGLSubgroup.1 hk).1 _ _
      have k2 : ‖(D.φ k').val c p.2‖ ≤ 1 := (mem_integralGLSubgroup.1 hk').1 _ _
      calc ‖(D.φ k).val p.1 c‖ * (qv v ^ (-μ c) * ‖(D.φ k').val c p.2‖)
          ≤ 1 * (qv v ^ (-μ a) * 1) :=
            mul_le_mul k1 (mul_le_mul h1 k2 (norm_nonneg _) q0.le) (mul_nonneg (zpow_pos (residueCard_pos₃ v) _).le (norm_nonneg _)) zero_le_one
        _ = _ := by ring
    · rw [hblk k p.1 c fun h => hc' (D.r.trans (memB.1 p.1.2) h)]
      simpa using q0.le
  obtain ⟨J, h1, h2, h3⟩ := (D.exh (μ := Pi.single a 1) (hΛ _)).cv (π := π) (x := x) (by
    rw [hc _ (hΛ _) fun c => ne (by
      have h1 := c a a₁ (D.r.symm ra); have h2 := c a b₁ (D.r.trans (D.r.symm ra) r₁)
      simp only [Pi.single_apply, if_true] at h1 h2
      split_ifs at h1 h2 <;> simp_all)]; trivial)
  refine ht (orbit_zero hs h2 h3 (l ∘ₗ π (D.t μ)) fun u hu => or_iff_not_imp_right.2 fun e => hx u ?_)
  have h4 := hm (show D.t μ * u ∈ S from ⟨mul_mem t0 (D.U_le_G0 (hΛ _) (h1 hu)), by simpa [pi_mul] using e⟩)
  have hu' := mem_unipotentRadicalGL.1 (h1 hu)
  show D.φ u ∈ IntegralGLSubgroup v (Fin n)
  refine mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, by rw [show (D.φ u).val.det = 1 from hu'.det, norm_one]⟩
  by_cases e : i = a
  · have := (le _ i j (e ▸ ra)).trans (h4.trans hn)
    rw [map_mul, et, Units.val_mul, uniformizerTorus_val, diagonal_mul, norm_mul, norm_unif_zpow, e] at this
    rw [e]; exact (mul_le_iff_le_one_right q0).1 this
  · rw [show (D.φ u).val i j = _ from hu' i j (by simp only [Pi.single_apply, if_neg e]; split_ifs <;> simp)]; exact IsIntegralMatrix₃.one i j

end ArtinGaloisProofs.BlockSatakeValues
