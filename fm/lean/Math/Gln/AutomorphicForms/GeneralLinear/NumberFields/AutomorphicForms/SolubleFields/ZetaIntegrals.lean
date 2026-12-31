import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ArchimedeanZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.LevelSubgroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Gauge
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.CosetCover
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts (localComponent_transposeInv infComponent_transposeInv t1 map_longWeyl_mul_transposeInv spherical_dual invariant_comp_transposeInv)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_transposeInv₇ tH)
open Zeta

theorem s_zeta {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_zeta D := by
  intro a a' ν h ha hν
  obtain ⟨X, ξ, hX⟩ := s_type E r D.two
  obtain ⟨M, hM, -, hnear⟩ := hX.near
  have hM' : IsModulus₂ Set.univ M := ⟨hM.1, hM.2.1, fun v hv => absurd trivial hv⟩
  have c0 : 0 < D.c := lt_of_lt_of_le two_pos D.above.1
  obtain ⟨z, z1, z2, z3⟩ := idele (k := k) D.c c0
  have z4 : ∀ u ∉ D.S, ‖pv u z.val‖ = 1 := fun u hu => by
    have := GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter.int_one (hb.bas k) u (D.c : 𝓞 k) fun e => hu ((D.above.2 u).2 e)
    rw [z2]
    simpa using this
  have nu : ∀ u ∉ D.S, u ≠ E.u := fun u hu e => hu (e ▸ D.mem)
  have ct : Continuous (transposeInverse₃ : G k r → G k r) := (hb.unimodular₂ k r).2.1
  obtain ⟨e, e0, he⟩ := s_cell E r ν X 1 M hν hX.cpt (fun y hy => ((hX.mem y).1 hy).1) hM' (fun y hy => (hnear y hy).1) (map_one _)
  obtain ⟨e', e0', he'⟩ := s_cell E r ν (X.map tH) (pt r z) M hν (hX.cpt.image ct)
    (by rintro _ ⟨y, hy, rfl⟩; exact (infComponent_transposeInv hW y).trans (by rw [((hX.mem y).1 hy).1, t1])) hM'
    (fun y hy => ⟨transposeInverse₃ y, (hnear _ (GeneralLinearForms.Proofs₂.SmoothedTranslates.near_inverseTranspose hb.bas hb.cmp hy)).1, transposeInv_transposeInv₇ y⟩) (ginf_pt_eq_one z1)
  refine ⟨e, e0, e', e0', fun sh f v τ κ W' hsh hf hv => ?_⟩
  obtain ⟨hc, ht, -, hL⟩ := id hv
  choose L hL F hF hW' using hL
  obtain rfl : W' = fun w => Wf E.μ (-1) (L w) (F w) := funext hW'
  obtain ⟨C0, hC0⟩ := hc.bdd
  have hq : IsInvariantRationalUnipotentFromRow r v := fun γ g _ => hc.inv γ g
  have hsat : ∀ u ∉ D.S, Sat u v (τ u) := fun u hu => ht.2.2 u (by simpa using nu u hu)
  have hτ : ∀ u ∉ D.S, ∀ x ∈ τ u, ‖x‖ = 1 := fun u hu => Descent.unr k ⟨r, h, v, hc⟩ u _ (hsat u hu)
  obtain ⟨G1, N1, G2, N2⟩ := (s_gauge D _ ⟨sh, f, hsh, hf, rfl⟩).2.2.2.2 a a' ha.wt.1 ha.wt.2
  have eW : D.W sh f = PureTensorCellFunction E.A (fun w => Wf E.μ 1 (D.β w) (f w)) sh := rfl
  rw [eW] at G1 N1 G2 N2 ⊢
  rw [dual_productWhittaker] at G2 N2 ⊢
  have hsh' := spherical_dual hb hW s_GammaMultiplicativity_dualSatakeParametersInverse s_ArchimedeanConverse_St_shP D.unr hsh
  have cw := fun w => ((s_ArchimedeanWhittaker_St_wf ℂ E.μ (r + 1) 1 E.dual one_ne_zero _).1 _ (hf w)).1
  have cw' := fun w => ((s_ArchimedeanWhittaker_St_wf ℂ E.μ r (-1) E.dual (neg_ne_zero.2 one_ne_zero) _).1 _ (hF w)).1
  have N1' := N1
  have N2' := N2
  rw [← Int.cast_one (R := k)] at N1' N2'
  rw [← Int.cast_neg] at N2'
  have E1 := euler E.A (c := 1) _ h (Or.inl rfl) D.unr hsh (by simpa using ha.wt.1) hτ hc.cont ⟨C0, hC0⟩ hq hsat G1 N1'
  have E2 := euler E.A (c := -1) (b := fun u => (τ u).map (·⁻¹)) (v := v ∘ transposeInverse₃) _ h (Or.inr rfl) D.unr hsh' (by simpa using ha.wt.2)
    (fun u hu x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; rw [norm_inv, hτ u hu y hy, inv_one])
    (hc.cont.comp ct) ⟨C0, fun g => hC0 _⟩ (invariant_comp_transposeInv hW v hc.inv)
    (fun u hu => s_GammaMultiplicativity_dualSatakeParametersInverse k r u v _ (hsat u hu) fun h0 => by simpa using hτ u hu 0 h0) G2 N2'
  have E3 := far_all fun w => (loc D hν (hf w) (len ht (hL w)) (hF w)).choose_spec.2
  obtain ⟨σ, hσ⟩ := far_and (far_and E1 E2) E3
  refine ⟨σ, fun s hs => ?_⟩
  obtain ⟨⟨I1, I2⟩, I3⟩ := hσ s hs
  have zdu := fun w => s_ArchimedeanConverse_dualLocalIntegralEqIntegralOfDuals ℂ E.μ E.dual.1 r ν hν (Wf E.μ 1 (D.β w) (f w)) (Wf E.μ (-1) (L w) (F w)) s
  have V1 := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.co_facts hb ((-1 : ℤ) : k) v hc.cont C0 hC0 hq
  have V2 := GeneralLinearForms.Proofs₂.GlobalZetaIntegrand.co_facts hb (1 : k) (v ∘ transposeInverse₃) (hc.cont.comp ct) C0 (fun g => hC0 _) (invariant_comp_transposeInv hW v hc.inv)
  have R1 := rest (s := s) he D.unr hsh
    (fun y hy => by rw [one_mul]; exact ⟨((hX.mem y).1 hy).1, (hX.mul y hy).2.1, fun u hu => ((hX.mem y).1 hy).2.2 u (nu u hu)⟩)
    (supp hX ha) (value hX ha hv) ⟨V1.1, by simpa using V1.2⟩ G1.1 N1' cw cw' fun w => (I3 w).1.1
  have R2 := rest (s := s) (B := κ 1) (V := co (1 : k) 0 (v ∘ transposeInverse₃)) he' D.unr hsh' ?_ ?_ ?_ ⟨V2.1, by simpa using V2.2⟩ G2.1 N2'
    (fun w => continuous_archDual (cw w)) (fun w => continuous_archDual (cw' w)) fun w => (zdu w).2.1 (I3 w).1.2
  · have l1 : lnd (1 : G k r) = 0 := (hX.mul 1 (one_mem _)).2.1
    have eL : PartialEulerProduct₂ D.S (pair (fun u => (D.b u).map (·⁻¹)) fun u => (τ u).map (·⁻¹)) s = PartialEulerProduct₂ D.S (SatakeSystemBackground.cj (pair D.b τ)) s :=
      tprod_congr fun u => by
        show (eulerFactorPolynomial (ten _ _) _)⁻¹ = _
        rw [tensorMultiset_inv_eq_conj (D.circ u u.2).2 (hτ u u.2)]; rfl
    have ec : exp ((s - 1 / 2) * lnd (pt r z)) = (D.c : ℂ) ^ (r * Module.finrank ℚ k * (s - 1 / 2)) := by
      rw [logDet_pt, z3, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 c0.ne'), ← natCast_log]
      congr 1
      push_cast
      ring
    rw [R1, l1] at I1
    simp only [neg_neg, Int.cast_one] at I2
    rw [R2, eL, ec] at I2
    simp only [Int.cast_neg, Int.cast_one] at I1
    refine ⟨by rw [I1]; simp only [ofReal_zero, mul_zero, Complex.exp_zero]; ring, ?_⟩
    rw [I2, Data.dual, Finset.prod_congr rfl fun w _ => (zdu w).1]
    ring
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y1, -, y3⟩ := (hX.mem y).1 hy
    refine ⟨?_, ?_, fun u hu => ?_⟩
    · show glInfiniteComponent (_ * transposeInverse₃ y) = 1
      rw [map_mul, ginf_pt_eq_one z1, infComponent_transposeInv hW, y1, t1, one_mul]
    · exact (GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hb.ln k) y).trans (by rw [(hX.mul y hy).2.1, neg_zero])
    · show gv u (_ * transposeInverse₃ y) ∈ _
      rw [map_mul, localComponent_transposeInv hW]
      exact mul_mem (pt_component_mem_maximalCompact (z4 u hu)) (GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction.transposeInverse_mem_integralGL₂ hb.cmp _ (y3 u (nu u hu)))
  · intro g h0 hg
    rw [a'_eq ha z2] at h0
    obtain ⟨y, x, κ', hκ, hy, e1⟩ := supp hX ha _ h0 fun u hu => unipotentCompact_sig (z4 u hu) (hg u hu)
    exact ⟨_, _, _, ⟨κ', hκ, rfl⟩, ((hW _ r).2.2.2.1 y hy).1, by rw [← sig_sig z g, e1]; exact sig_cell z y x κ'⟩
  · rintro g _ ⟨y, hy, rfl⟩
    show a' (_ * transposeInverse₃ y) * co _ _ _ (_ * transposeInverse₃ y) = _
    rw [a'_eq ha z2, co_eq hv z1 z2, sig_pt, value hX ha hv _ y hy]
    congr 1
    exact Finset.prod_congr rfl fun w _ => congrArg _ (map_longWeyl_mul_transposeInv hW _ g)

end GeneralLinearForms.OneLevel
