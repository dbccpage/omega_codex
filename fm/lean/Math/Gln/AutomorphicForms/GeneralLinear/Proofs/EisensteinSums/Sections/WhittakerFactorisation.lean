import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.GluingDecompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.Shear

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add uni_uni)
open GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ (AdditiveCharacterProperties₂ ps_of)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem rho_glue (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (b0 : b 0 = 1) (D₁ D₂ : BigCellDecomposition₂ k i l) (s1 : ∀ v ∈ S, pv v ∘ D₁.x = 0) (x2 : pinf ∘ D₂.x = 0) :
    (rho S M b (glue D₁ D₂).x : ℂ) = rho S M b D₂.x * rho S M b D₁.x := by
  have c1 : ∀ v ∈ S, ∀ p, ‖pv v (D₁.x p)‖ ≤ ‖pv v M.val‖ := fun v hv p => by rw [show pv v (D₁.x p) = 0 from congrFun (s1 v hv) p]; simp
  have c2 : (∀ v ∈ S, ∀ p, ‖pv v ((glue D₁ D₂).x p)‖ ≤ ‖pv v M.val‖) ↔ ∀ v ∈ S, ∀ p, ‖pv v (D₂.x p)‖ ≤ ‖pv v M.val‖ := by
    have : ∀ v p, pv v ((glue D₁ D₂).x p) = pv v (D₂.x p) := fun v p => by show pv v (infiniteInclusion (pinf (D₁.x p)) + D₂.x p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).2 v, zero_add]
    simp only [this]
  have c3 : (fun p => pinf ((glue D₁ D₂).x p)) = fun p => pinf (D₁.x p) := by
    funext p; show pinf (infiniteInclusion (pinf (D₁.x p)) + D₂.x p) = _; rw [map_add, ((hb k).infiniteEmbeddingComponents _).1, show pinf (D₂.x p) = 0 from congrFun x2 p, add_zero]
  have c4 : (fun p => pinf (D₂.x p)) = 0 := x2
  unfold rho
  rw [if_pos c1, if_congr c2 rfl rfl, c3, c4, b0]
  split_ifs <;> simp

theorem vl_glue_mul_eq_vl_mul_vl (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (hS : SecD S M b W W') (b0 : b 0 = 1)
    (mW : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W (y * x) * W 1 = W y * W x) (mW' : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W' (y * x) * W' 1 = W' y * W' x)
    (D₁ D₂ : BigCellDecomposition₂ k i l) (fI : (∀ v ∈ S, gv v D₁.a = 1 ∧ gv v D₁.d = 1 ∧ pv v ∘ D₁.x = 0) ∧ ∀ v, gv v D₁.a ∈ KO v i ∧ gv v D₁.d ∈ KO v l)
    (fF : pinf ∘ D₂.u = 0 ∧ glInfiniteComponent D₂.a = 1 ∧ glInfiniteComponent D₂.d = 1 ∧ pinf ∘ D₂.x = 0 ∧ ∀ v ∈ S, gv v D₂.a = 1 ∧ gv v D₂.d = 1) :
    (glue D₁ D₂).vl S M b W W' z * (W 1 * W' 1) = D₂.vl S M b W W' z * D₁.vl S M b W W' z := by
  obtain ⟨la, wa⟩ := val_inf hb hc hl S M hS.md W hS.lev.1 D₁.a (fun v => (fI.2 v).1) (fun v hv => (fI.1 v hv).1)
  obtain ⟨ld, wd⟩ := val_inf hb hc hl S M hS.md W' hS.lev.2 D₁.d (fun v => (fI.2 v).2) (fun v hv => (fI.1 v hv).2.1)
  have ma := mW (jE (glInfiniteComponent D₁.a)) D₂.a (fun u _ => ((hc k i).jE _).2 u) ⟨fF.2.1, fun v hv => (fF.2.2.2.2 v hv).1⟩
  have md := mW' (jE (glInfiniteComponent D₁.d)) D₂.d (fun u _ => ((hc k l).jE _).2 u) ⟨fF.2.2.1, fun v hv => (fF.2.2.2.2 v hv).2⟩
  have rr := rho_glue hb S M b b0 D₁ D₂ (fun v hv => (fI.1 v hv).2.2) fF.2.2.2.1
  unfold BigCellDecomposition₂.vl
  rw [rr, la, ld, wa, wd]
  show exp (((l : ℂ) * lnd (jE (glInfiniteComponent D₁.a) * D₂.a) - i * lnd (jE (glInfiniteComponent D₁.d) * D₂.d)) / 2 - z * lnd (jE (glInfiniteComponent D₁.d) * D₂.d)) * W (jE (glInfiniteComponent D₁.a) * D₂.a) * W' (jE (glInfiniteComponent D₁.d) * D₂.d) * _ * _ = _
  rw [logNormDet_mul₄ hl, logNormDet_mul₄ hl]
  have ee : exp (((l : ℂ) * ((lnd (jE (glInfiniteComponent D₁.a) : G k i) + lnd D₂.a : ℝ) : ℂ) - i * ((lnd (jE (glInfiniteComponent D₁.d) : G k l) + lnd D₂.d : ℝ) : ℂ)) / 2 - z * ((lnd (jE (glInfiniteComponent D₁.d) : G k l) + lnd D₂.d : ℝ) : ℂ)) =
      exp (((l : ℂ) * lnd D₂.a - i * lnd D₂.d) / 2 - z * lnd D₂.d) * exp (((l : ℂ) * lnd (jE (glInfiniteComponent D₁.a) : G k i) - i * lnd (jE (glInfiniteComponent D₁.d) : G k l)) / 2 - z * lnd (jE (glInfiniteComponent D₁.d) : G k l)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [ee]
  linear_combination (exp (((l : ℂ) * lnd D₂.a - i * lnd D₂.d) / 2 - z * lnd D₂.d) * exp (((l : ℂ) * lnd (jE (glInfiniteComponent D₁.a) : G k i) - i * lnd (jE (glInfiniteComponent D₁.d) : G k l)) / 2 - z * lnd (jE (glInfiniteComponent D₁.d) : G k l)) * (rho S M b D₂.x * rho S M b D₁.x)) *
    (W' (jE (glInfiniteComponent D₁.d) * D₂.d) * W' 1 * ma + W (jE (glInfiniteComponent D₁.a)) * W D₂.a * md)

theorem core (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (hU : BigCellFactorsUnique) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (z : ℂ) (hS : SecD S M b W W') (b0 : b 0 = 1)
    (mW : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W (y * x) * W 1 = W y * W x) (mW' : ∀ y x, (∀ u ∉ S, gv u y = 1) → IsTrivialAtInfinityAndOn S x → W' (y * x) * W' 1 = W' y * W' x)
    (Zf Zi : Blk (i + l) l → Ad k) (hf : ∀ p, pinf (Zf p) = 0) (hi : ∀ v p, pv v (Zi p) = 0) (t : GL (Fin (i + l)) (EE k)) :
    sec S M b W W' z (wb i l * uni (Zf + Zi) * jE t) * (W 1 * W' 1) = sec S M b W W' z (wb i l * uni Zf * 1) * sec S M b W W' z (wb i l * uni Zi * jE t) := by
  have j1 : (jE (1 : GL (Fin (i + l)) (EE k)) : G k (i + l)) = 1 := map_one _
  have p1 : pinf ∘ (Zf + Zi) = pinf ∘ Zi := by funext p; simp [hf]
  have p2 : ∀ v, pv v ∘ (Zf + Zi) = pv v ∘ Zf := fun v => by funext p; simp [hi]
  have p3 : pinf ∘ Zf = 0 := funext hf
  have p4 : ∀ v, pv v ∘ Zi = 0 := fun v => funext (hi v)
  have gh : glInfiniteComponent (wb i l * uni (Zf + Zi) * jE t : G k (i + l)) = glInfiniteComponent (wb i l * uni Zi * jE t : G k (i + l)) := by rw [archComponent_wb_mul_uni_mul_jE hc, archComponent_wb_mul_uni_mul_jE hc, p1]
  have vi : ∀ v, gv v (wb i l * uni Zi * jE t : G k (i + l)) = wb i l := fun v => by rw [localComponent_wb_mul_uni_mul_jE hc, p4, unipotentBlock_zero, mul_one]
  have gf : glInfiniteComponent (wb i l * uni Zf * 1 : G k (i + l)) = wb i l := by rw [← j1, archComponent_wb_mul_uni_mul_jE hc, p3, unipotentBlock_zero, mul_one, mul_one]
  have vf : ∀ v, gv v (wb i l * uni Zf * 1 : G k (i + l)) = wb i l * uni (pv v ∘ Zf) := fun v => by rw [← j1, localComponent_wb_mul_uni_mul_jE hc]
  have vh : ∀ v, gv v (wb i l * uni (Zf + Zi) * jE t : G k (i + l)) = gv v (wb i l * uni Zf * 1 : G k (i + l)) := fun v => by rw [localComponent_wb_mul_uni_mul_jE hc, vf, p2]
  by_cases h12 : (∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = wb i l * uni Zi * jE t) ∧ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = wb i l * uni Zf * 1
  · obtain ⟨⟨D₁, o1, e1⟩, ⟨D₂, o2, e2⟩⟩ := h12
    have fF := decomposition_trivial_of_weyl_at_infinity hU S D₂ o2 Zf (by rw [e2]; exact gf) (fun v => by rw [e2]; exact vf v)
    have fI := decomposition_trivial_of_weyl_at_finite_places hc hU S D₁ o1 (fun v => by rw [e1]; exact vi v)
    have eD : (glue D₁ D₂).el = wb i l * uni (Zf + Zi) * jE t :=
      (hc k _).ext _ _ (by rw [glue_inf hb hc S D₁ D₂ o1 o2 fF.1 fF.2.1 fF.2.2.1 fF.2.2.2.1, e1, gh]) (fun v => by rw [glue_v hb hc, e2, vh])
    rw [← eD, ← e1, ← e2, hF k i l S M b W W' z hS _ (glue_admissible hb S D₁ D₂ o2), hF k i l S M b W W' z hS D₁ o1, hF k i l S M b W W' z hS D₂ o2]
    exact vl_glue_mul_eq_vl_mul_vl hb hc hl S M b W W' z hS b0 mW mW' D₁ D₂ fI fF
  · have h0 : ¬ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = wb i l * uni (Zf + Zi) * jE t := by
      rintro ⟨D, oD, eD⟩
      refine h12 ⟨⟨infinitePartDecomposition D, infinitePartDecomposition_admissible hb S D, ?_⟩, ⟨finitePartDecomposition D, finitePartDecomposition_admissible hb S D oD, ?_⟩⟩
      · exact (hc k _).ext _ _ (by rw [infinitePartDecomposition_inf hb hc S D oD, eD, gh]) (fun v => by rw [infinitePartDecomposition_v hb hc, vi])
      · exact (hc k _).ext _ _ (by rw [finitePartDecomposition_inf hb hc S D oD, gf]) (fun v => by rw [finitePartDecomposition_v hb hc, eD, vh])
    have z0 : sec S M b W W' z (wb i l * uni (Zf + Zi) * jE t) = 0 := by unfold sec; rw [dif_neg h0]
    rw [z0, zero_mul]
    rw [not_and_or] at h12
    rcases h12 with h | h
    · have : sec S M b W W' z (wb i l * uni Zi * jE t) = 0 := by unfold sec; rw [dif_neg h]
      rw [this, mul_zero]
    · have : sec S M b W W' z (wb i l * uni Zf * 1) = 0 := by unfold sec; rw [dif_neg h]
      rw [this, zero_mul]

theorem comm_L (hc : St_cmp) (L : Blk (i + l) l → Ad k) (hL : ∀ p, pinf (L p) = 0) (t : GL (Fin (i + l)) (EE k)) : (uni L * jE t : G k (i + l)) = jE t * uni L := by
  have q : pinf ∘ L = 0 := funext hL
  refine (hc k _).ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, archComponent_blockUnipotent, q, unipotentBlock_zero, one_mul, mul_one]
  · rw [map_mul, map_mul, ((hc k _).jE t).2 v, one_mul, mul_one]

variable [AdeleTopologyProperties k]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined → WhittakerIntegrandFactorisation := by
  intro hb hc hl hp hm hU hF k _ _ _ i l c S M b W W' z hE mW mW' ξ X t hX
  have hψ := ps_of hp k
  have hS := hE.toSecD
  have B := hb k
  set L : Blk (i + l) l → Ad k := fun p => X p - infiniteInclusion (pinf (X p)) with hL
  set Zi : Blk (i + l) l → Ad k := fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p))) + infiniteInclusion (pinf (X p)) with hZi
  have L0 : ∀ p, pinf (L p) = 0 := fun p => by show pinf (X p - infiniteInclusion (pinf (X p))) = 0; rw [map_sub, (B.infiniteEmbeddingComponents _).1, sub_self]
  have LV : L ∈ AdelicBlockBox S M := fun p v => by
    have : pv v (L p) = pv v (X p) := by show pv v (X p - infiniteInclusion (pinf (X p))) = _; rw [map_sub, (B.infiniteEmbeddingComponents _).2 v, sub_zero]
    rw [this]; exact hX p v
  have hi : ∀ v p, pv v (Zi p) = 0 := fun v p => by show pv v (infiniteInclusion _ + infiniteInclusion _) = 0; rw [map_add, (B.infiniteEmbeddingComponents _).2 v, (B.infiniteEmbeddingComponents _).2 v, add_zero]
  have hf : ∀ p, pinf (fin ξ p) = 0 := fun p => by show pinf (algebraMap k _ (ξ p) - infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))) = 0; rw [map_sub, (B.infiniteEmbeddingComponents _).1, sub_self]
  have e1 : (fun p => algebraMap k (Ad k) (ξ p)) + X = (fin ξ + Zi) + L := by funext p; simp only [Pi.add_apply, fin, hZi, hL]; ring
  have e2 : (fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))) + X = Zi + L := by funext p; simp only [Pi.add_apply, hZi, hL]; ring
  have e3 : (fun p => algebraMap k (Ad k) (ξ p)) + X = fin ξ + ((fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))) + X) := by funext p; simp only [Pi.add_apply, fin]; ring
  have s1 : ∀ Z : Blk (i + l) l → Ad k, sec S M b W W' z (wb i l * uni (Z + L) * jE t) = sec S M b W W' z (wb i l * uni Z * jE t) := by
    intro Z
    have : wb i l * uni (Z + L) * jE t = wb i l * uni Z * jE t * uni L := by
      rw [uni_add, mul_assoc, mul_assoc (uni Z), comm_L hc L L0 t]; simp only [mul_assoc]
    rw [this, sec_lat hb hc hF S M b W W' z hS L L0 LV]
  have cr := core hb hc hl hU hF S M b W W' z hS hE.b0 mW mW' (fin ξ) Zi hf hi t
  unfold UnfoldedWhittakerIntegrand
  have s3 : sup 0 (uni ((fun p => algebraMap k (Ad k) (ξ p)) + X) : G k (i + l)) = sup 0 (uni (fin ξ) : G k (i + l)) + sup 0 (uni ((fun p => infiniteInclusion (pinf (algebraMap k (Ad k) (ξ p)))) + X) : G k (i + l)) := by
    rw [e3, uni_add, (hm _ _).sup 0 _ _ (uni_uni _) (uni_uni _)]
  rw [s3, mul_add, hψ.add, map_mul, e1, e2, s1, s1]
  linear_combination (conj (psi (algebraMap k _ c * sup 0 (uni (fin ξ) : G k (i + l)))) * conj (psi (algebraMap k _ c * sup 0 (uni (Zi + L) : G k (i + l))))) * cr

end GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation
