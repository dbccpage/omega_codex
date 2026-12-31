import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.ValueAtIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalLines.Line

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionAtIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (sec_lat)
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (blockDiag_one₃)
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add)
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (isClopen_VV_of_modulus)
open GeneralLinearForms.Proofs₂.VerticalLineModulus (modulus_sq₂)

attribute [-instance] RamanujanSelberg.instMeasurableSpaceForallBlkAd

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem sec_one (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (hS : SecD S M b W W') (z : ℂ) (X : Blk (i + l) l → Ad k) (hX : X ∈ AdelicBlockBox S M) :
    sec S M b W W' z (wb i l * uni X * jE 1) = W 1 * W' 1 * b (pinf ∘ X) := by
  have B := hb k
  set L : Blk (i + l) l → Ad k := fun p => X p - infiniteInclusion (pinf (X p)) with hL
  set Xi : Blk (i + l) l → Ad k := fun p => infiniteInclusion (pinf (X p)) with hXi
  have L0 : ∀ p, pinf (L p) = 0 := fun p => by show pinf (X p - infiniteInclusion (pinf (X p))) = 0; rw [map_sub, (B.infiniteEmbeddingComponents _).1, sub_self]
  have Lv : ∀ v p, pv v (L p) = pv v (X p) := fun v p => by show pv v (X p - infiniteInclusion (pinf (X p))) = _; rw [map_sub, (B.infiniteEmbeddingComponents _).2 v, sub_zero]
  have LV : L ∈ AdelicBlockBox S M := fun p v => by rw [Lv]; exact hX p v
  have e1 : X = Xi + L := by funext p; simp only [Pi.add_apply, hXi, hL]; ring
  have j1 : (jE (1 : GL (Fin (i + l)) (EE k)) : G k (i + l)) = 1 := map_one _
  have : wb i l * uni X * jE 1 = (⟨0, 1, 1, Xi, 1⟩ : BigCellDecomposition₂ k i l).el * uni L := by
    unfold BigCellDecomposition₂.el; simp only
    rw [j1, e1, uni_add, unipotentBlock_zero, blockDiag_one₃]; simp only [one_mul, mul_one, mul_assoc]
  rw [this, sec_lat hb hc hF S M b W W' z hS L L0 LV, hF k i l S M b W W' z hS _ ⟨fun v _ p => (B.infiniteEmbeddingComponents _).2 v, map_one _, fun v _ => map_one _, fun v => by show gv v 1 ∈ _; rw [map_one]; exact one_mem _⟩]
  unfold BigCellDecomposition₂.vl rho
  simp only
  have l1 : ∀ n : ℕ, lnd (1 : G k n) = 0 := fun n => by have := logNormDet_mul₄ hl (1 : G k n) 1; rw [mul_one] at this; linarith
  have c1 : ∀ v ∈ S, ∀ p, ‖pv v (Xi p)‖ ≤ ‖pv v M.val‖ := fun v _ p => by rw [show pv v (Xi p) = 0 from (B.infiniteEmbeddingComponents _).2 v]; simp
  have c2 : (fun p => pinf (Xi p)) = pinf ∘ X := by funext p; exact (B.infiniteEmbeddingComponents _).1
  rw [if_pos c1, c2, l1, l1]; simp

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GodementJacquet.St_ht → BigCellSectionWellDefined → RightLineFamilyIsEisensteinSum → RightLineEisensteinSumExists := by
  intro hq hb hc hl _ _ hF hY k _ _ _ _ i l c S a b Φ Φ' hne hU hA hA'
  choose ω hω using hA.cen
  choose ω' hω' using hA'.cen
  obtain ⟨M, b₀, ε₀, R₀, hE, hE', hW, H⟩ := hY k i l c S a b Φ Φ' ω ω' hne hU hA hA' hω hω'
  refine ⟨M, b₀, R₀, hE, hE', fun R hR => ?_⟩
  obtain ⟨C, r, V, sV, bV, hL⟩ := H R hR
  have hz : ((R : ℂ)).re = (R : ℝ) := Complex.natCast_re R
  refine ⟨⟨⟨r, hL.cont _ hz, C, hL.le _ hz⟩, hL.inv _ hz, fun t => ⟨_, hL.cen _ hz t⟩, ⟨M ^ 2, modulus_sq₂ hE.md, hL.lev _ hz⟩, fun u hu => ⟨hL.sat _ hz u hu, ?_⟩, ?_⟩, V, r, sV, fun ξ h => bV _ ξ h hz⟩
  · unfold aZ
    rw [Multiset.mem_add, not_or]
    refine ⟨(hA.sat u hu).2, fun h0 => ?_⟩
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h0
    have q0 : (q u : ℂ) ≠ 0 := by
      have := (hq k).1 u
      exact_mod_cast (by positivity : (q u : ℝ) ≠ 0)
    rcases mul_eq_zero.1 e with h1 | h1
    · exact (hA'.sat u hu).2 (h1 ▸ hx)
    · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
        intro h2; rw [h2, Complex.cpow_zero] at h1; exact one_ne_zero h1)).2 q0 h1
  · have t1 : ‖((1 : GL (Fin (i + l)) (EE k))).val - 1‖ ≤ ε₀ := by simp [hW.pos.le]
    have w := hL.wh _ hz 1 t1
    have j1 : (jE (1 : GL (Fin (i + l)) (EE k)) : G k (i + l)) = 1 := map_one _
    rw [j1] at w
    rw [w]
    have c0 : cF c S M b₀ (co c 0 Φ) (co c 0 Φ') (R : ℂ) ≠ 0 := by
      intro h0
      have := hL.cge _ hz
      rw [h0, norm_zero] at this; norm_num at this
    refine mul_ne_zero c0 ?_
    have e : wF c S M b₀ (co c 0 Φ) (co c 0 Φ') (R : ℂ) 1 = wF c S M b₀ (co c 0 Φ) (co c 0 Φ') 0 1 := by
      unfold wF
      refine setIntegral_congr_fun (isClopen_VV_of_modulus hb S M hE.md).isClosed.measurableSet fun X hX => ?_
      unfold UnfoldedWhittakerIntegrand
      rw [sec_one hb hc hl hF S M b₀ _ _ hE'.toSecD _ X hX, sec_one hb hc hl hF S M b₀ _ _ hE'.toSecD _ X hX]
    rw [e]; exact hW.ne

end GeneralLinearForms.Proofs₂.SectionAtIdentity
