import Gln.ArtinConjecture.SolubleLayers.LinearMethod.RelativeCycles.Defs
import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.TentFunction
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FundamentalDomains.SlabUnfolding
import Gln.ArtinConjecture.GaloisFields.Topology.FundamentalChain.OrbitCombinatorics
import Gln.ArtinConjecture.GaloisFields.Topology.CupProduct.FundamentalChainIntegral
noncomputable section
namespace ArtinSoluble.L.FE
open Filter Topology ArtinGalois.Z
open scoped Classical
open ArtinSoluble.Z.K (cob)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {c c' : ℝ} {A : Type} [AddCommGroup A]

namespace Bump
open Metric MeasureTheory ArtinGaloisProofs.z4bump
open ArtinGaloisProofs.StabilizerFiniteness (mv)

theorem isOpen_openSimplexCone {o} {ρ : Simplex₂ X} (h : X.orient o ρ ≠ 0) : IsOpen (X.openSimplexCone ρ) := by
  let L := Fintype.linearCombination ℝ fun i => (ρ i).1
  let M := Matrix.of fun i j => (ρ j).1 (o i).1 (o i).2.1 (o i).2.2
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 <| Ne.isUnit fun e => h <| by
    show ((SignType.sign M.det).cast : ℤ) = 0
    simp [e]
  have hL : Function.Surjective L := fun y => by
    obtain ⟨t, ht⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i => y (o i).1 (o i).2.1 (o i).2.2
    refine ⟨t, ?_⟩
    ext s a b
    simpa [L, M, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm] using congrFun ht (o.symm (s, a, b))
  have e : X.openSimplexCone ρ = L '' Set.univ.pi fun _ => Set.Ioi 0 :=
    Set.ext fun y => ⟨fun ⟨t, ht, e⟩ => ⟨t, fun i _ => ht i, e.symm⟩, fun ⟨t, ht, e⟩ => ⟨t, fun i => ht i trivial, e.symm⟩⟩
  exact e ▸ L.isOpenMap_of_finiteDimensional hL _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi)

theorem tag_tr (g) (ρ : Simplex₂ X) : X.tag (ArtinGalois.SmallTriangulationOrientation.tr X g ρ) = iK K N g • X.tag ρ := by
  simp only [Setup.tag, dif_pos (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X)]; rfl

theorem exists_mid {ρ : Simplex₂ X} (hc : X.openSimplexCone ρ ⊆ X.cone) (b) {s : ℝ} (hs : 0 < s) : ∃ x ∈ X.openSimplexCone ρ, X.m (x, b) = s := by
  have h1 : ∑ i, (ρ i).1 ∈ X.openSimplexCone ρ := ⟨1, fun _ => one_pos, by simp⟩
  have hp : 0 < X.m (∑ i, (ρ i).1, b) := mul_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (hc h1)) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ _)
  refine ⟨(s / X.m (∑ i, (ρ i).1, b)) ^ (((N * X.Φ.card : ℕ) : ℝ)⁻¹) • ∑ i, (ρ i).1,
    ⟨_, fun _ => Real.rpow_pos_of_pos (div_pos hs hp) _, Finset.smul_sum⟩, ?_⟩
  show X.detProduct₂ (_ • _) * _ = _
  rw [ArtinGaloisProofs.z6quo.coneDeterminant_smul, Real.rpow_inv_natCast_pow (div_pos hs hp).le (Nat.mul_pos X.pos (Phi_pos X)).ne', mul_assoc]
  exact div_mul_cancel₀ _ hp.ne'

theorem locFin {bx br b} (hB : closedBall (bx b) (br b) ⊆ X.cone) {x} (hx : x ∈ X.cone) (q) :
    ∃ G : Finset (GL (Fin N) K), ∀ᶠ y in 𝓝 x, (Function.support fun g => phi X bx br b (mv X g (y, q))) ⊆ G := by
  by_cases h0 : ∃ g₀ : GL (Fin N) K, iK K N g₀ • q = b
  swap
  · exact ⟨∅, .of_forall fun y g hg => (h0 ⟨g, (phi_ne hg).1⟩).elim⟩
  obtain ⟨g₀, hg₀⟩ := h0
  obtain ⟨C, hC, hxC, hCc⟩ := exists_compact_subset (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) hx
  have fin := ArtinGaloisProofs.StabilizerFiniteness.stab_finite X (hC.union ((isCompact_closedBall (bx b) (br b)).image (ArtinGaloisProofs.StabilizerFiniteness.act_cont X g₀⁻¹)))
    (Set.union_subset hCc (Set.image_subset_iff.2 fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X _ (hB hy))) q.out
  refine ⟨(fin.image (g₀ * ·)).toFinset, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hxC] with y hy g hg
  obtain ⟨h2 : iK K N g • q = b, h1⟩ := phi_ne hg
  rw [Set.Finite.coe_toFinset]
  refine ⟨g₀⁻¹ * g, ⟨(ArtinGaloisProofs.StabilizerFiniteness.stab_mem X).1 ?_, y, .inl hy,
    .inr ⟨X.act g y, ball_subset_closedBall h1, (ArtinGaloisProofs.StabilizerFiniteness.act_mul X _ _ _).symm⟩⟩, mul_inv_cancel_left _ _⟩
  rw [map_mul, mul_smul, h2, map_inv, inv_smul_eq_iff, hg₀]

theorem exists_real {x V} (hx : x ∈ X.cone) (hV : V ∈ 𝓝 x) (b) : ∃ f : X.Z → ℝ, (∀ z, 0 ≤ f z) ∧ 0 < f (x, b) ∧
    (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) ∧ (∀ g z, f (X.vertexAction₂ g z) = f z) ∧
    ∀ z, f z ≠ 0 → ∃ g, iK K N g • z.2 = b ∧ X.act g z.1 ∈ V := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hV ((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx))
  have lf := fun y => locFin (bx := fun _ => x) (br := fun _ => r) (b := b) (fun y hy => (hb hy).2) (x := y)
  refine ⟨BumpOrbitSum X (fun _ => x) (fun _ => r) b, fun z => finsum_nonneg fun g => phi_nonneg _ _, ?_, fun a y hy => ?_, Fs_inv b, fun z hz => ?_⟩
  · obtain ⟨G, hG⟩ := lf x hx b
    refine lt_of_lt_of_le ?_ (single_le_finsum 1 (G.finite_toSet.subset hG.self_of_nhds) fun g => phi_nonneg _ _)
    simpa [mv_one, phi, psi] using hr
  · obtain ⟨G, hG⟩ := lf y hy a
    exact ((continuous_finsetSum G fun g _ => phi_cont b a g).continuousAt.congr
      (hG.mono fun y hy => (finsum_eq_sum_of_support_subset _ hy).symm)).continuousWithinAt
  · obtain ⟨g, hg⟩ := not_forall.1 fun e => hz (finsum_eq_zero_of_forall_eq_zero e)
    exact ⟨g, (phi_ne hg).1, (hb (ball_subset_closedBall (phi_ne hg).2)).1⟩

theorem integral_pos {ρ : Simplex₂ X} (hρ : ∀ i, (ρ i).1 ∈ X.cone) {x} (hx : ArtinGaloisProofs.SlabIntegralUnfolding.A X ρ ∈ 𝓝 x) {u : X.H → ℝ}
    (hu : ContinuousOn u X.cone) (nn : ∀ y ∈ X.cone, 0 ≤ u y) (ne : u x ≠ 0) : 0 < ∫ y in ArtinGaloisProofs.SlabIntegralUnfolding.A X ρ, u y := by
  obtain ⟨C, hC, hCc, hA⟩ := ArtinGaloisProofs.SlabIntegralUnfolding.A_cover X (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X) ρ hρ
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem (ArtinGaloisProofs.SlabIntegralUnfolding.A_meas X ρ) fun y hy => nn y (hCc (hA hy)))
    (((hu.mono hCc).integrableOn_compact hC).mono_set hA)).2 ?_
  exact Measure.measure_pos_of_mem_nhds _ (inter_mem ((hu.continuousAt (mem_of_superset hx (hA.trans hCc))).eventually_ne ne) hx)

end Bump

theorem Tri.exists_bump (std : X.Std) (pos : 0 < c) {o T ρ} (h : Tri X o T) (m : ρ ∈ T) (far : ∀ y ∈ X.openSimplexCone ρ, ¬ X.Short c (y, X.tag ρ)) :
    ∃ f, Test X c f ∧ ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral X o f ρ ≠ 0 ∧ ∀ σ ∈ T, ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral X o f σ ≠ 0 → ∃ g, ArtinGalois.SmallTriangulationOrientation.tr X g ρ = σ := by
  obtain ⟨b, hb⟩ := h.ok ρ m
  rw [List.forall_mem_ofFn_iff] at hb
  have sub := ArtinGaloisProofs.CupFundamentalIntegral.openSimplexCone_sub X (ArtinGaloisProofs.SlabIntegralUnfolding.card_pos X) ρ fun i => (hb i).1
  obtain ⟨s, s1, s2⟩ := exists_between (Real.one_lt_exp_iff.2 one_pos)
  obtain ⟨x, hx, rfl⟩ := Bump.exists_mid sub (X.tag ρ) (one_pos.trans s1)
  have nb := (Bump.isOpen_openSimplexCone (h.ne ρ m)).mem_nhds hx
  obtain ⟨f, nn, fx, cont, inv, supp⟩ := Bump.exists_real (sub hx) nb (X.tag ρ)
  refine ⟨fun z => f z, ⟨fun a => Complex.continuous_ofReal.comp_continuousOn (cont a), fun g z => congrArg _ (inv g z), fun z hz => ?_⟩, ?_, fun σ hσ ne => ?_⟩
  · by_contra ne
    obtain ⟨g, e, hg⟩ := supp z (Complex.ofReal_ne_zero.1 ne)
    exact far _ hg (e ▸ ArtinGaloisProofs.z4bump.short_mv X std g hz)
  · have dp := fun y hy => pow_pos (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X (x := y) hy) N
    have := Bump.integral_pos (fun i => (hb i).1) (inter_mem nb ((ArtinGaloisProofs.z4bump.m_cont X (X.tag ρ)).continuousAt (Icc_mem_nhds s1 s2)))
      (u := fun y => f (y, X.tag ρ) / X.detProduct₂ y ^ N) ((cont _).div ((ArtinGaloisProofs.z4bump.continuous_determinant₂ X).pow N).continuousOn fun y hy => (dp y hy).ne')
      (fun y hy => div_nonneg (nn _) (dp y hy).le) (div_pos fx (dp x (sub hx))).ne'
    rw [ArtinGalois.ConeIntegralRelativeDegree.SimplexConeIntegral, if_pos ⟨fun i => (hb i).1, fun i j => (hb i).2.trans (hb j).2.symm⟩]
    refine mul_ne_zero (Int.cast_ne_zero.2 (h.ne ρ m)) ?_
    simp only [Complex.cpow_neg, Complex.cpow_natCast, ← div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_div]
    rw [integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.2 this.ne'
  · obtain ⟨y, hy, fy⟩ := MeasureTheory.exists_ne_zero_of_setIntegral_ne_zero (right_ne_zero_of_mul (ite_ne_right_iff.1 ne).2)
    obtain ⟨g, e, hg⟩ := supp _ (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul fy))
    refine ⟨g⁻¹, ?_⟩
    rw [← h.disj _ (h.inv g σ hσ) ρ m ((Bump.tag_tr g σ).trans e) ⟨_, ArtinGaloisProofs.z4comb.mem_openSimplexCone_tr X g hy.1, hg⟩, ArtinGaloisProofs.z4comb.tr_inv_tr]

end ArtinSoluble.L.FE
