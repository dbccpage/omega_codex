import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.UnlinkedSatakeParameter
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.GeneralLinearStatements
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Basic
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.GeneralLinearTransfer
section
noncomputable section
namespace UnitaryBaseChange.PartialSumConvexity
def pp (θ y : ℝ) : ℝ := max (θ - y) 0
theorem zero_le_pp (θ y : ℝ) : 0 ≤ pp θ y := le_max_right _ _
theorem two_mul_pp_le_add (θ t u : ℝ) : 2 * pp θ t ≤ pp θ (t + u) + pp θ (t - u) := by
  unfold pp
  rcases le_total (θ - t) 0 with h | h
  · rw [max_eq_right h]
    have := le_max_right (θ - (t + u)) 0
    have := le_max_right (θ - (t - u)) 0
    linarith
  · rw [max_eq_left h]
    have := le_max_left (θ - (t + u)) 0
    have := le_max_left (θ - (t - u)) 0
    linarith
theorem seg_ge (θ t : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * pp θ t ≤ ∑ j ∈ Finset.range (k + 1), pp θ (t + ((j : ℝ) - k / 2)) := by
  have r : ∑ j ∈ Finset.range (k + 1), pp θ (t - ((j : ℝ) - k / 2)) =
      ∑ j ∈ Finset.range (k + 1), pp θ (t + ((j : ℝ) - k / 2)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    congr 1
    rw [show k + 1 - 1 - j = k - j by omega, Nat.cast_sub this]
    ring
  have : ∑ j ∈ Finset.range (k + 1), 2 * pp θ t ≤ ∑ j ∈ Finset.range (k + 1),
      (pp θ (t + ((j : ℝ) - k / 2)) + pp θ (t - ((j : ℝ) - k / 2))) :=
    Finset.sum_le_sum fun j _ => two_mul_pp_le_add θ t _
  rw [Finset.sum_add_distrib, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith
theorem seg_gt (t : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ((k : ℝ) + 1) * pp t t < ∑ j ∈ Finset.range (k + 1), pp t (t + ((j : ℝ) - k / 2)) := by
  have h0 : pp t t = 0 := by simp [pp]
  have k0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [h0, mul_zero]
  refine Finset.sum_pos' (fun j _ => zero_le_pp _ _) ⟨0, by simp, ?_⟩
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  push_cast
  linarith
theorem lower_card {N : ℕ} (S : Finset (Fin N)) (hS : ∀ a b, a ≤ b → b ∈ S → a ∈ S) (a : Fin N) :
    a ∈ S ↔ (a : ℕ) < S.card := by
  constructor
  · intro h
    have : Finset.Iic a ⊆ S := fun b hb => hS b a (Finset.mem_Iic.1 hb) h
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra e
    have : S ⊆ Finset.Iio a := fun b hb => Finset.mem_Iio.2 (not_le.1 fun l => e (hS a b l hb))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    omega
def wt {N : ℕ} (c : ℕ) (a : Fin N) : ℝ := if (a : ℕ) < c then 1 else 0
theorem cvx {N r : ℕ} (p : Fin N → ℝ) (hp : Monotone p) (blk : Fin N → Fin r) (t : Fin r → ℝ) (k : Fin r → ℕ)
    (hcard : ∀ i, (Finset.univ.filter fun a => blk a = i).card = k i + 1)
    (hms : ∀ f : ℝ → ℝ, ∑ a, f (p a) = ∑ i, ∑ j ∈ Finset.range (k i + 1), f (t i + ((j : ℝ) - k i / 2)))
    (hb : ∀ c, ∃ s : Equiv.Perm (Fin N), ∑ a, wt c (s a) * t (blk a) ≤ ∑ a, wt c a * p a) (i : Fin r) : k i = 0 := by
  by_contra k0
  set θ := t i with hθ
  let S : Finset (Fin N) := Finset.univ.filter fun a => p a < θ
  have hS := lower_card S fun a b l h => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact lt_of_le_of_lt (hp l) h
  obtain ⟨s, hs⟩ := hb S.card
  have e1 : ∑ a, pp θ (p a) = ∑ a, wt S.card a * (θ - p a) := Finset.sum_congr rfl fun a _ => by
    unfold pp wt
    by_cases h : p a < θ
    · have : (a : ℕ) < S.card := (hS a).1 (by simp [S, h])
      rw [if_pos this, max_eq_left (by linarith)]; ring
    · have : ¬ (a : ℕ) < S.card := fun e => h (by simpa [S] using (hS a).2 e)
      rw [if_neg this, max_eq_right (by linarith)]; ring
  have e2 : ∑ a, wt S.card (s a) = ∑ a, wt S.card a := Equiv.sum_comp s _
  have e3 : ∑ a, wt S.card (s a) * (θ - t (blk a)) ≤ ∑ a, pp θ (t (blk a)) := Finset.sum_le_sum fun a _ => by
    unfold wt pp
    split_ifs
    · simp
    · simp
  have e4 : ∑ a, pp θ (t (blk a)) = ∑ i, ((k i : ℝ) + 1) * pp θ (t i) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := blk)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => pp θ (t i)) fun a ha => by rw [(Finset.mem_filter.1 ha).2],
      Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  have e5 : ∑ i, ((k i : ℝ) + 1) * pp θ (t i) <
      ∑ i, ∑ j ∈ Finset.range (k i + 1), pp θ (t i + ((j : ℝ) - k i / 2)) :=
    Finset.sum_lt_sum (fun j _ => seg_ge θ _ _) ⟨i, Finset.mem_univ _, seg_gt _ k0⟩
  rw [← hms (pp θ), e1, ← e4] at e5
  have aux : ∀ u v : Fin N → ℝ, ∑ a, u a * (θ - v a) = (∑ a, u a) * θ - ∑ a, u a * v a := fun u v => by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have e7 := aux (fun a => wt S.card (s a)) (fun a => t (blk a))
  have e6 := aux (wt S.card) p
  rw [e7, e2] at e3
  rw [e6] at e5
  linarith
end UnitaryBaseChange.PartialSumConvexity
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.PartialSumConvexity
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc AutomorphicRepresentationsGL.Red PiTensorProduct LocalHarmonicAnalysis.SquareIntegrableExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open WeilDeligneTheory (Pt GoodPsi)
variable {x : Pt} {N : ℕ}
theorem CE_trivial_twist_of_card_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 1) (z : ℂ) :
    HasCentralExponent ((AutomorphicRepresentationsGL.triv (GLv ι x.v)).tw z) (Fintype.card ι * z.re) := fun m =>
  ⟨(‖(tG x.v fun _ : ι => m).val.det‖ : ℂ) ^ z, LinearMap.ext fun y => by simp [Rp.tw, AutomorphicRepresentationsGL.triv]; rfl, by
    rw [norm_norm_det_torus_cpow]; simp [h]⟩
theorem fundamentalCoweight_antitone₄ (c : ℕ) (a b : Fin N) (h : a ≤ b) : om N c b ≤ om N c a := by
  have : (a : ℕ) ≤ b := h
  unfold om; split_ifs <;> first | omega | simp
theorem exists_jacquetEigenvalue_principalSeries {ρ : Rp (GLv (Fin N) x.v)} {z : Fin N → ℂ} (g : ρ.Good) (E : Lc.Emb (SimpleTraceFormula.Iw.PS x.v z) ρ) (c : ℕ) :
    ∃ w, HasInvariantEigenfunctional ρ.π (unipotentRadicalGL (om N c) _) (tG x.v (om N c)) w ∧
      ‖w‖ = qv x.v ^ (-((S (om N c) (om N c) : ℝ) / 2 + ∑ a, (om N c a : ℝ) * (z a).re)) := by
  rw [SimpleTraceFormula.Iw.PS, ← Lc.induced_twist_zero_eq] at E
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  have rf : ∀ a b, om N c a < om N c b → mu (AutomorphicRepresentationsGL.borel N) a < mu (AutomorphicRepresentationsGL.borel N) b := fun a b k => by
    have : b < a := not_le.1 fun l => k.not_ge (fundamentalCoweight_antitone₄ c _ _ l)
    have : (b : ℕ) < a := this
    simp [mu, AutomorphicRepresentationsGL.borel, this]
  obtain ⟨w, w1, w2⟩ := exists_QE_norm_eq_of_radGL_le (κ := om N c) (x := om N c) (e := fun i => (z i).re) q0 hq
    (fun i => CE_trivial_twist_of_card_eq_one (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i) (z i)) (fun a b h => by rw [show a = b from h])
    (fun u hu => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e))
  refine ⟨w, w1, ?_⟩
  rw [w2, modulusExponent_eq_of_refines rf fun _ _ => id, add_comm]
  rfl
end UnitaryBaseChange.PartialSumConvexity
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.PartialSumConvexity
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass dm_class_eq_card)
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv)
variable {x : Pt} {N : ℕ} {ψ : AddChar x.K Circle}
theorem exponent_normCharacter (z : ℂ) : LocalHarmonicAnalysis.ClassTwistDual.ex (ch (nu x z)) = z.re := by
  have h1 : Fintype.card (Fin 1) = 1 := by simp
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw h1 z]
  have g : ((AutomorphicRepresentationsGL.triv (GLv (Fin 1) x.v)).tw z).Good := good_tw good_triv z
  exact LocalHarmonicAnalysis.ClassTwistDual.ex_eq g (by rw [dm_class_eq_card g]; simp) (LocalHarmonicAnalysis.ClassTwistDual.centralExponent_iff.1 (CE_trivial_twist_of_card_eq_one h1 z))
theorem ex_str {c : Cl x} (hc : Cu c) (k i : ℕ) :
    LocalHarmonicAnalysis.ClassTwistDual.ex (tw (nu x ((i : ℂ) - (k : ℂ) / 2)) c) = LocalHarmonicAnalysis.ClassTwistDual.ex c + ((i : ℝ) - k / 2) := by
  have : ((i : ℂ) - (k : ℂ) / 2) = (((i : ℝ) - k / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, AutomorphicTensorProduct.tw_re]
  exact LocalHarmonicAnalysis.ClassTwistDual.ex_tw hc _
theorem sum_str {c : Cl x} (hc : Cu c) (k : ℕ) (f : ℝ → ℝ) : ((AutomorphicTensorProduct.str (c, k)).map fun a => f (LocalHarmonicAnalysis.ClassTwistDual.ex a)).sum =
    ∑ j ∈ Finset.range (k + 1), f (LocalHarmonicAnalysis.ClassTwistDual.ex c + ((j : ℝ) - k / 2)) := by
  rw [AutomorphicTensorProduct.str, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => by
    simp only [Function.comp]; rw [ex_str hc])
theorem weight_eq_fundamentalCoweight (c : ℕ) (a : Fin N) : wt c a = (SymplecticTransfer.om N c a : ℝ) := by
  unfold wt SymplecticTransfer.om; split_ifs <;> simp
theorem pts {ρ : Rp (GLv (Fin N) x.v)} {z : Fin N → ℂ} (G : GoodPsi x ψ) (n0 : 0 < N) (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ)
    (E : Emb (SimpleTraceFormula.Iw.PS x.v z) ρ) (hz : Monotone fun a => (z a).re) :
    ∃ M, IsUnlinkedSegmentProduct (cl ρ) M ∧ ∀ p ∈ M, p.2 = 0 := by
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x N ρ ψ n0 g G w
  have hM : IsUnlinkedSegmentProduct (cl ρ) (Finset.univ.val.map fun i => (cl (Δ i).σ, (Δ i).k)) := ⟨N, ρ, β, π, Δ, g, rfl, q, u, i, rfl⟩
  refine ⟨_, hM, Multiset.forall_mem_map_iff.2 fun j _ => ?_⟩
  have hs := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel g E.subquotient_of_embedding
  rw [hM.supp] at hs
  have cu : ∀ i, Cu (cl (Δ i).σ) := fun i => hM.cu _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have gd : ∀ i, (π i).Good := fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _) (q i).2.1
  have m1 : ∀ i, (Δ i).m = 1 := fun i => by
    have mem : tw (nu x (((0 : ℕ) : ℂ) - ((Δ i).k : ℂ) / 2)) (cl (Δ i).σ) ∈
        (Finset.univ.val.map fun i => (cl (Δ i).σ, (Δ i).k)).bind AutomorphicTensorProduct.str :=
      Multiset.mem_bind.2 ⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ_val i), Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩
    rw [hs] at mem
    obtain ⟨y, -, e⟩ := Multiset.mem_map.1 mem
    have := congrArg dm e
    rw [BaseChangeAndInduction.dim_charClass (nu_cont y), tw_nu, dm_class_eq_card (good_tw (q i).1.2.1 _)] at this
    simpa using this.symm
  have hcard : ∀ i, (Finset.univ.filter fun a => β.blk a = i).card = (Δ i).k + 1 := fun i => by
    have := (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual (q i)).1
    rw [m1, one_mul] at this
    rw [← this, Fintype.card_subtype]
  have hms : ∀ f : ℝ → ℝ, ∑ a, f (z a).re = ∑ i, ∑ j ∈ Finset.range ((Δ i).k + 1),
      f (LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ i).σ) + ((j : ℝ) - (Δ i).k / 2)) := fun f => by
    have h2 : (((Finset.univ.val.map fun i => (cl (Δ i).σ, (Δ i).k)).bind AutomorphicTensorProduct.str).map fun a => f (LocalHarmonicAnalysis.ClassTwistDual.ex a)).sum =
        ∑ i, ∑ j ∈ Finset.range ((Δ i).k + 1), f (LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ i).σ) + ((j : ℝ) - (Δ i).k / 2)) := by
      rw [Multiset.map_bind, Multiset.sum_bind, Multiset.map_map]
      exact Finset.sum_congr rfl fun i _ => sum_str (cu i) _ f
    have h3 : (((Finset.univ.val.map z).map fun z => ch (nu x z)).map fun a => f (LocalHarmonicAnalysis.ClassTwistDual.ex a)).sum = ∑ a, f (z a).re := by
      rw [Multiset.map_map, Multiset.map_map]
      exact Finset.sum_congr rfl fun a _ => by simp [exponent_normCharacter]
    rw [← h2, hs, h3]
  have hT : ∀ i, LocalHarmonicAnalysis.WhittakerTypeLFactors.SatisfiesTemperedBound (π i) (LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ i).σ)) := fun i =>
    LocalHarmonicAnalysis.ClassTwistDual.TM.any ((LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _ : cl (AutomorphicRepresentationsGL.reindexToFin (π i)) = cl (π i)) ▸ (LocalHarmonicAnalysis.ClassTwistDual.seg_cl G (q i)).2.2.2)
  have hb : ∀ c, ∃ s : Equiv.Perm (Fin N), ∑ a, wt c (s a) * LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ (β.blk a)).σ) ≤ ∑ a, wt c a * (z a).re := fun c => by
    obtain ⟨w', w1, w2⟩ := exists_jacquetEigenvalue_principalSeries g E c
    have tt : LocalHarmonicAnalysis.Jac.tG x.v (SymplecticTransfer.om N c) = SymplecticTransfer.tμ N x.v (SymplecticTransfer.om N c) := (LocalHarmonicAnalysis.SquareIntegrableExponents.gl_t _).symm.trans (LocalHarmonicAnalysis.MirabolicRankinSelberg.glDatum_torus_eq₂ _)
    have X : LocalHarmonicAnalysis.WhittakerTypeLFactors.Xp (AutomorphicRepresentationsGL.parabolicProduct β π).π (SymplecticTransfer.om N c) w' := by
      have := (LocalHarmonicAnalysis.SquareIntegrableExponents.HasInvariantEigenfunctional.iso i w1).ex
      rwa [tt] at this
    obtain ⟨s, y, y1, y2⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exponent_of_induced gd X
    have e := (Real.rpow_right_inj (SymplecticTransfer.residueCard_pos₃ x.v) (SymplecticTransfer.one_lt_residueCard₇ x.v).ne').1 (w2.symm.trans y2)
    have e' : ∑ a, (SymplecticTransfer.om N c a : ℝ) * (z a).re = ∑ i, y i := by linarith
    refine ⟨s, ?_⟩
    have k := LocalHarmonicAnalysis.SquareIntegrableExponents.sum_blk (β := β) (x := fun a => SymplecticTransfer.om N c (s a)) fun i => LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ i).σ)
    simp only [weight_eq_fundamentalCoweight]
    rw [e', ← k]
    exact Finset.sum_le_sum fun i _ => by
      have := hT i _ _ (y1 i)
      rwa [mul_comm] at this
  exact cvx (fun a => (z a).re) hz β.blk (fun i => LocalHarmonicAnalysis.ClassTwistDual.ex (cl (Δ i).σ)) (fun i => (Δ i).k) hcard hms hb j
theorem sph_core {ρ : Rp (GLv (Fin N) x.v)} {z : Fin N → ℂ} (G : GoodPsi x ψ) (n0 : 0 < N) (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ)
    (E : Emb (SimpleTraceFormula.Iw.PS x.v z) ρ) (hz : Monotone fun a => (z a).re) : ρ.Sph := by
  obtain ⟨M, h, z0⟩ := pts G n0 g w E hz
  have this := (AutomorphicTensorProduct.irrM_map_qs_iff_unlinked G h.cu).2 h.unl
  have ir : IrrM ψ (supp (cl ρ)) := by
    rwa [← Multiset.bind_singleton, ← Multiset.bind_congr (f := AutomorphicTensorProduct.str) fun p m => by
      rw [← AutomorphicTensorProduct.supp_qs_eq_str (h.cu p m), show p = (p.1, 0) from Prod.ext rfl (z0 p m), AutomorphicTensorProduct.segmentClass_zero (h.cu p m), (h.cu p m).supp], ← h.supp] at this
  have hs := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel g E.subquotient_of_embedding
  refine AutomorphicTensorProduct.sph_of_irr G (D := supp (cl ρ)) (fun a ha => ?_) ir (fun a ha => ?_) g le_rfl
  · rw [hs] at ha
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨(cuspidal_charClass (nu_cont y)).pos, (cuspidal_charClass (nu_cont y)).gp G⟩
  · rw [hs] at ha
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨y, rfl⟩
theorem mono_re {E : CharactersWithLocalConditions.Fld} [NumberField E] {v : AdelicSymplecticBasics.Pl E} {z : Fin N → ℂ}
    (hz : Antitone fun i => ‖SimpleTraceFormula.Iw.al v z i‖) : Monotone fun a => (z a).re := fun a b h => by
  have := hz h
  simp only [SimpleTraceFormula.Iw.al] at this
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v),
    Real.rpow_le_rpow_left_iff (SymplecticTransfer.one_lt_residueCard₇ v)] at this
  simpa using this
theorem core : UnitaryBaseChange.SphericalGeneralLinearTransfer.Core := by
  intro E _ v N ρ z n0 g ⟨ψ, hc, h1, hg⟩ hE hz
  have G : GoodPsi (ptV E v) ψ := ⟨hc, h1⟩
  exact UnitaryBaseChange.SphericalGeneralLinearTransfer.unl E v N ρ _ n0 g ⟨ψ, hc, h1, hg⟩ ⟨sph_core G n0 g hg hE (mono_re hz), z, hE.subquotient_of_embedding, fun a => rfl⟩
end UnitaryBaseChange.PartialSumConvexity
end
end
section
open MvPolynomial
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
abbrev Pn (N : ℕ) := MvPolynomial (Fin N) ℂ
def ElementarySymmetricSubalgebra (N : ℕ) : Subalgebra ℂ (Pn N) := Algebra.adjoin ℂ (Set.range fun j : ℕ => esymm (Fin N) ℂ j)
section step
variable {A : Type} [CommRing A] [Algebra ℂ A]
theorem step (R : Subalgebra ℂ A) (u : A) (d : ℕ) (Q : Polynomial A) (hm : Q.Monic) (hd : Q.natDegree = d)
    (hc : ∀ m, Q.coeff m ∈ R) (h0 : Q.eval u = 0) (d0 : 0 < d) (p : A)
    (hp : p ∈ Algebra.adjoin ℂ ((R : Set A) ∪ {u})) :
    p ∈ Submodule.span R (Set.range fun j : Fin d => u ^ (j : ℕ)) := by
  set M := Submodule.span R (Set.range fun j : Fin d => u ^ (j : ℕ)) with hM
  have gen : ∀ j, j < d → u ^ j ∈ M := fun j h => Submodule.subset_span ⟨⟨j, h⟩, rfl⟩
  have hr : ∀ r ∈ R, ∀ m ∈ M, r * m ∈ M := fun r h m hm => M.smul_mem (⟨r, h⟩ : R) hm
  have hud : u ^ d ∈ M := by
    have e := Polynomial.eval_eq_sum_range (p := Q) u
    rw [h0, hd, Finset.sum_range_succ] at e
    have c1 : Q.coeff d = 1 := by rw [← hd]; exact hm.coeff_natDegree
    rw [c1, one_mul] at e
    rw [eq_neg_of_add_eq_zero_right e.symm]
    exact M.neg_mem (M.sum_mem fun j hj => hr _ (hc j) _ (gen j (Finset.mem_range.1 hj)))
  have hu : ∀ m ∈ M, u * m ∈ M := fun m hm => by
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      show u * u ^ (j : ℕ) ∈ M
      rw [← pow_succ']
      rcases Nat.lt_or_ge ((j : ℕ) + 1) d with h | h
      · exact gen _ h
      · rw [show (j : ℕ) + 1 = d by have := j.2; omega]; exact hud
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact M.add_mem a b
    | smul r x _ a =>
      rw [mul_smul_comm]; exact M.smul_mem r a
  have key : ∀ m ∈ M, p * m ∈ M := by
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hr x hx
      · rw [Set.mem_singleton_iff.1 hx]; exact hu
    | algebraMap c => exact fun m hm => hr _ (R.algebraMap_mem c) m hm
    | add x y _ _ a b => exact fun m hm => by rw [add_mul]; exact M.add_mem (a m hm) (b m hm)
    | mul x y _ _ a b => exact fun m hm => by rw [mul_assoc]; exact a _ (b m hm)
  simpa using key 1 (by simpa using gen 0 d0)
end step
variable {N : ℕ}
def xk (N k : ℕ) : Pn N := if h : k < N then -X ⟨k, h⟩ else 0
def SymmetricAdjoinVariables (N : ℕ) : ℕ → Subalgebra ℂ (Pn N)
  | 0 => ElementarySymmetricSubalgebra N
  | k + 1 => Algebra.adjoin ℂ ((SymmetricAdjoinVariables N k : Set (Pn N)) ∪ {xk N k})
theorem Rk_le (k : ℕ) : SymmetricAdjoinVariables N k ≤ SymmetricAdjoinVariables N (k + 1) := fun _ h => Algebra.subset_adjoin (Or.inl h)
theorem Rk_mono {k l : ℕ} (h : k ≤ l) : SymmetricAdjoinVariables N k ≤ SymmetricAdjoinVariables N l := monotone_nat_of_le_succ Rk_le h
def fl (N k : ℕ) : Finset (Fin N) := Finset.univ.filter fun i => k ≤ (i : ℕ)
def TailVariablePolynomial (N k : ℕ) : Polynomial (Pn N) := ∏ i ∈ fl N k, (Polynomial.X + Polynomial.C (X i))
theorem card_indices_ge (k : ℕ) : (fl N k).card = N - k := by
  have : (fl N k).map Fin.valEmbedding = Finset.Ico k N := by
    ext x; simp only [fl, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨i, a, b⟩ => b ▸ ⟨a, i.2⟩, fun ⟨a, b⟩ => ⟨⟨x, b⟩, a, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
theorem monic_Qk (k : ℕ) : (TailVariablePolynomial N k).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
theorem natDegree_Qk (k : ℕ) : (TailVariablePolynomial N k).natDegree = N - k := by
  rw [TailVariablePolynomial, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
  simp [card_indices_ge]
theorem Qk_eq_X_add_C_mul_succ {k : ℕ} (h : k < N) : TailVariablePolynomial N k = (Polynomial.X + Polynomial.C (X ⟨k, h⟩)) * TailVariablePolynomial N (k + 1) := by
  have : fl N k = insert ⟨k, h⟩ (fl N (k + 1)) := by
    ext i; simp only [fl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [TailVariablePolynomial, this, Finset.prod_insert (by simp [fl]), TailVariablePolynomial]
theorem eval_Qk_xk_eq_zero {k : ℕ} (h : k < N) : (TailVariablePolynomial N k).eval (xk N k) = 0 := by
  rw [Qk_eq_X_add_C_mul_succ h, Polynomial.eval_mul]; simp [xk, h]
theorem xk_mem_Rk_succ {k : ℕ} : xk N k ∈ SymmetricAdjoinVariables N (k + 1) := Algebra.subset_adjoin (Or.inr rfl)
theorem Xi_mem {k : ℕ} (h : k < N) : (X ⟨k, h⟩ : Pn N) ∈ SymmetricAdjoinVariables N (k + 1) := by
  have := neg_mem (xk_mem_Rk_succ (N := N) (k := k)); simpa [xk, h] using this
theorem Q_coeff : ∀ k m, (TailVariablePolynomial N k).coeff m ∈ SymmetricAdjoinVariables N k := by
  intro k
  induction k with
  | zero =>
    intro m
    rcases Nat.lt_or_ge N m with h | h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_Qk]; omega)]; exact zero_mem _
    · have : TailVariablePolynomial N 0 = ∏ i : Fin N, (Polynomial.X + Polynomial.C (X i)) := by simp [TailVariablePolynomial, fl]
      rw [this, MvPolynomial.prod_X_add_C_coeff ℂ (Fin N) m (by simpa using h)]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
  | succ k ih =>
    rcases Nat.lt_or_ge k N with h | h
    · have rc : ∀ m, (TailVariablePolynomial N (k + 1)).coeff m = (TailVariablePolynomial N k).coeff (m + 1) - X ⟨k, h⟩ * (TailVariablePolynomial N (k + 1)).coeff (m + 1) := fun m => by
        rw [Qk_eq_X_add_C_mul_succ h, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]; ring
      have : ∀ d m, N < m + d → (TailVariablePolynomial N (k + 1)).coeff m ∈ SymmetricAdjoinVariables N (k + 1) := fun d => by
        induction d with
        | zero =>
          intro m hm
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_Qk]; omega)]; exact zero_mem _
        | succ d ihd =>
          intro m hm
          rw [rc]
          exact sub_mem (Rk_le k (ih _)) (mul_mem (Xi_mem h) (ihd _ (by omega)))
      exact fun m => this (N + 1) m (by omega)
    · intro m
      have : TailVariablePolynomial N (k + 1) = TailVariablePolynomial N k := by
        have e : ∀ l, N ≤ l → fl N l = ∅ := fun l hl => by
          ext i; simp only [fl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := i.2; omega
        rw [TailVariablePolynomial, TailVariablePolynomial, e _ h, e _ (by omega)]
      rw [this]; exact Rk_le k (ih m)
def mon (b : Fin N → ℕ) : Pn N := ∏ i, (-X i) ^ b i
abbrev StaircaseExponent (N : ℕ) := (i : Fin N) → Fin (N - i)
def bz (i : Fin N) : Fin (N - i) := ⟨0, by have := i.2; omega⟩
def StaircaseMonomialSpan (N k : ℕ) : Submodule (ElementarySymmetricSubalgebra N) (Pn N) := Submodule.span (ElementarySymmetricSubalgebra N)
  {p | ∃ b : StaircaseExponent N, (∀ i : Fin N, k ≤ (i : ℕ) → (b i : ℕ) = 0) ∧ p = mon fun i => (b i : ℕ)}
theorem monomial_mul_pow_mem_staircaseMonomialSpan {k j : ℕ} (h : k < N) (hj : j < N - k) {b : StaircaseExponent N} (hb : ∀ i : Fin N, k ≤ (i : ℕ) → (b i : ℕ) = 0) :
    mon (fun i => (b i : ℕ)) * xk N k ^ j ∈ StaircaseMonomialSpan N (k + 1) := by
  refine Submodule.subset_span ⟨fun i => if e : i = ⟨k, h⟩ then ⟨j, by subst e; exact hj⟩ else b i, fun i hi => ?_, ?_⟩
  · have ne : i ≠ ⟨k, h⟩ := fun e => by rw [e] at hi; simp at hi
    simp only [dif_neg ne]; exact hb i (by omega)
  · have : xk N k ^ j = ∏ i : Fin N, if i = ⟨k, h⟩ then (-X i : Pn N) ^ j else 1 := by
      rw [Finset.prod_ite_eq' Finset.univ]; simp [xk, h]
    rw [this, mon, mon, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases e : i = ⟨k, h⟩
    · subst e; simp [hb ⟨k, h⟩ (le_refl k)]
    · simp [e]
theorem Rk_Mk : ∀ k, k ≤ N → ∀ p ∈ SymmetricAdjoinVariables N k, p ∈ StaircaseMonomialSpan N k := by
  intro k
  induction k with
  | zero =>
    intro _ p hp
    have : p = (⟨p, hp⟩ : ElementarySymmetricSubalgebra N) • mon (fun i => ((bz i : Fin _) : ℕ)) := by
      show p = p * _
      simp [mon, bz]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨bz, fun _ _ => rfl, rfl⟩)
  | succ k ih =>
    intro hk p hp
    have h : k < N := hk
    have := step (SymmetricAdjoinVariables N k) (xk N k) (N - k) (TailVariablePolynomial N k) (monic_Qk k) (natDegree_Qk k) (Q_coeff k) (eval_Qk_xk_eq_zero h) (by omega) p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    refine Submodule.sum_mem _ fun j _ => ?_
    have key : ∀ x ∈ StaircaseMonomialSpan N k, x * xk N k ^ (j : ℕ) ∈ StaircaseMonomialSpan N (k + 1) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        exact monomial_mul_pow_mem_staircaseMonomialSpan h j.2 hb
      | zero => simp
      | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
      | smul r x _ a =>
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ r a
    exact key _ (ih (by omega) _ (c j).2)
theorem Rk_top (p : Pn N) : p ∈ SymmetricAdjoinVariables N N := by
  induction p using MvPolynomial.induction_on with
  | C a => exact (SymmetricAdjoinVariables N N).algebraMap_mem a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a (Rk_mono (Nat.succ_le_of_lt i.2) (Xi_mem i.2))
theorem span_top (p : Pn N) : ∃ c : StaircaseExponent N → Pn N, (∀ b, c b ∈ ElementarySymmetricSubalgebra N) ∧ p = ∑ b, c b * mon fun i => (b i : ℕ) := by
  have h : p ∈ Submodule.span (ElementarySymmetricSubalgebra N) (Set.range fun b : StaircaseExponent N => mon fun i => (b i : ℕ)) :=
    Submodule.span_mono (by rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩) (Rk_Mk N le_rfl p (Rk_top p))
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  exact ⟨fun b => c b, fun b => (c b).2, rfl⟩
theorem card_staircaseExponent : Fintype.card (StaircaseExponent N) = N.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => N - i) N, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open MvPolynomial Module
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {N : ℕ}
def StaircaseCoefficient (Q : Pn N) (b : StaircaseExponent N) : Pn N := (span_top Q).choose b
theorem Cf_mem_Sy (Q : Pn N) (b : StaircaseExponent N) : StaircaseCoefficient Q b ∈ ElementarySymmetricSubalgebra N := (span_top Q).choose_spec.1 b
theorem eq_sum_Cf_mul_monomial (Q : Pn N) : Q = ∑ b, StaircaseCoefficient Q b * mon fun i => (b i : ℕ) := (span_top Q).choose_spec.2
instance : Nonempty (StaircaseExponent N) := ⟨bz⟩
def TwistedTraceValue₂ (th : Pn N →ₐ[ℂ] Pn N) (P : Pn N) (y : Fin N → ℂ) : ℂ :=
  ∑ b : StaircaseExponent N, eval y (StaircaseCoefficient (P * th (mon fun i => (b i : ℕ))) b)
section al
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : Pn N →ₐ[ℂ] End ℂ V) (v : V) (y : Fin N → ℂ)
theorem map_symmetric_eq_eval_smul_one (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval y (esymm (Fin N) ℂ j) • 1) {s : Pn N} (h : s ∈ ElementarySymmetricSubalgebra N) :
    φ s = eval y s • 1 := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hs j
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ x y => simp [x, y, add_smul]
  | mul a b _ _ x y => rw [map_mul, x, y, map_mul, smul_mul_smul_comm, one_mul]
theorem ex_val (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval y (esymm (Fin N) ℂ j) • 1) (Q : Pn N) :
    φ Q v = ∑ b : StaircaseExponent N, eval y (StaircaseCoefficient Q b) • φ (mon fun i => (b i : ℕ)) v := by
  conv_lhs => rw [eq_sum_Cf_mul_monomial Q]
  simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, map_symmetric_eq_eval_smul_one φ y hs (Cf_mem_Sy Q _)]
  simp
theorem al (hd : finrank ℂ V = N.factorial) (hc : ∀ u, ∃ Q : Pn N, u = φ Q v)
    (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval y (esymm (Fin N) ℂ j) • 1)
    (th : Pn N →ₐ[ℂ] Pn N) (k : End ℂ V) (η : ℂ) (hk : ∀ i, k * φ (X i) = φ (th (X i)) * k) (hv : k v = η • v) (P : Pn N) :
    LinearMap.trace ℂ V (φ P * k) = η * TwistedTraceValue₂ th P y := by
  have kq : ∀ Q, k * φ Q = φ (th Q) * k := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      have : (C a : Pn N) = algebraMap ℂ _ a := rfl
      simp only [this, AlgHom.commutes]
      exact (Algebra.commutes _ _).symm
    | add p q a b => simp [mul_add, add_mul, a, b]
    | mul_X p i a => rw [map_mul, map_mul, map_mul, ← mul_assoc, a, mul_assoc, hk, mul_assoc]
  let u : StaircaseExponent N → V := fun b => φ (mon fun i => (b i : ℕ)) v
  have top : ⊤ ≤ Submodule.span ℂ (Set.range u) := fun x _ => by
    obtain ⟨Q, rfl⟩ := hc x
    rw [ex_val φ v y hs Q]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  let B := basisOfTopLeSpanOfCardEqFinrank u top (by rw [card_staircaseExponent, hd])
  have Bu : ∀ b, B b = u b := fun b => by simp [B]
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, TwistedTraceValue₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Bu]
  have e : (φ P * k) (u b) = ∑ c, (η * eval y (StaircaseCoefficient (P * th (mon fun i => (b i : ℕ))) c)) • B c := by
    have : (φ P * k) (u b) = η • φ (P * th (mon fun i => (b i : ℕ))) v := by
      show φ P (k (φ _ v)) = _
      rw [← Module.End.mul_apply k, kq, Module.End.mul_apply, hv, map_smul, map_smul, map_mul]; rfl
    rw [this, ex_val φ v y hs, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [Bu, smul_smul]
  rw [e, B.repr_sum_self]
end al
section model
abbrev PermutationFunctionAlgebra (N : ℕ) := Equiv.Perm (Fin N) → ℂ
def fy (y : Fin N → ℂ) : Pn N →ₐ[ℂ] PermutationFunctionAlgebra N := aeval fun i w => y (w i)
theorem fy_apply_eq_eval_comp (y : Fin N → ℂ) (Q : Pn N) (w) : fy y Q w = eval (y ∘ w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [fy]
  | add p q a b => simp [a, b]
  | mul_X p i a => rw [map_mul, Pi.mul_apply, a, map_mul, eval_X]; simp [fy]
def fi (y : Fin N → ℂ) : Pn N →ₐ[ℂ] End ℂ (PermutationFunctionAlgebra N) := (Algebra.lmul ℂ (PermutationFunctionAlgebra N)).comp (fy y)
theorem permEvalAction_apply (y : Fin N → ℂ) (Q : Pn N) (f : PermutationFunctionAlgebra N) (w) : fi y Q f w = eval (y ∘ w) Q * f w := by
  show (fy y Q * f) w = _
  rw [Pi.mul_apply, fy_apply_eq_eval_comp]
theorem fi_esymm_eq_smul_one (y : Fin N → ℂ) (j) : fi y (esymm (Fin N) ℂ j) = eval y (esymm (Fin N) ℂ j) • 1 :=
  LinearMap.ext fun f => funext fun w => by
    rw [permEvalAction_apply, ← eval_rename, (esymm_isSymmetric (Fin N) ℂ j) w]; rfl
theorem exists_eq_fi_apply_one_of_injective {y : Fin N → ℂ} (hy : Function.Injective y) (f : PermutationFunctionAlgebra N) : ∃ Q : Pn N, f = fi y Q 1 := by
  classical
  have sep : ∀ w w' : Equiv.Perm (Fin N), w ≠ w' → ∃ i, y (w i) ≠ y (w' i) := fun w w' h => by
    by_contra c
    push Not at c
    exact h (Equiv.ext fun i => hy.eq_iff.1 (c i) |> fun e => e)
  have one : ∀ w w' : Equiv.Perm (Fin N), ∃ Q : Pn N, w ≠ w' → eval (y ∘ w) Q = 1 ∧ eval (y ∘ w') Q = 0 := fun w w' => by
    by_cases h : w = w'
    · exact ⟨0, fun e => (e h).elim⟩
    · obtain ⟨i, hi⟩ := sep w w' h
      refine ⟨C (y (w i) - y (w' i))⁻¹ * (X i - C (y (w' i))), fun _ => ?_⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.2 hi)]
  choose L hL using one
  let Qw : Equiv.Perm (Fin N) → Pn N := fun w => ∏ w' ∈ Finset.univ.erase w, L w w'
  have q1 : ∀ w w' : Equiv.Perm (Fin N), eval (y ∘ w') (Qw w) = if w' = w then 1 else 0 := fun w w' => by
    rw [map_prod]
    split_ifs with e
    · subst e
      exact Finset.prod_eq_one fun w hw => (hL _ _ (Finset.ne_of_mem_erase hw).symm).1
    · exact Finset.prod_eq_zero (i := w') (Finset.mem_erase.2 ⟨e, Finset.mem_univ w'⟩) (hL w w' (Ne.symm e)).2
  refine ⟨∑ w, C (f w) * Qw w, funext fun w => ?_⟩
  rw [permEvalAction_apply]
  simp [map_sum, q1]
variable (y : Fin N → ℂ)
def tau (w : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) := Fin.revPerm.trans (w.trans Fin.revPerm)
theorem tau_apply (w : Equiv.Perm (Fin N)) (i) : tau w i = (w i.rev).rev := rfl
def k0 : End ℂ (PermutationFunctionAlgebra N) := LinearMap.funLeft ℂ ℂ tau
theorem trace_fi_mul_k0 (P : Pn N) : LinearMap.trace ℂ (PermutationFunctionAlgebra N) (fi y P * k0) =
    ∑ w : Equiv.Perm (Fin N), if tau w = w then eval (y ∘ w) P else 0 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), Matrix.trace]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, Module.End.mul_apply, permEvalAction_apply]
  show _ * (Pi.single w (1 : ℂ) : PermutationFunctionAlgebra N) (tau w) = _
  by_cases e : tau w = w <;> simp [e, Pi.single_apply]
end model
def thE (ε : ℂ) : Pn N →ₐ[ℂ] Pn N := aeval fun i => C ε * ∏ l ∈ Finset.univ.erase i.rev, X l
theorem eval_twistedInversion_X (ε : ℂ) (z : Fin N → ℂ) (i) : eval z (thE ε (X i)) = ε * ∏ l ∈ Finset.univ.erase i.rev, z l := by
  simp [thE, map_prod]
theorem sum_fixed_perm_eval_eq_twistedTrace {y : Fin N → ℂ} {ε : ℂ} (hy : Function.Injective y) (h1 : ∀ i, y i * y i.rev = 1) (h2 : ∏ i, y i = ε)
    (h3 : ε * ε = 1) (P : Pn N) :
    (∑ w : Equiv.Perm (Fin N), if tau w = w then eval (y ∘ w) P else 0) = TwistedTraceValue₂ (thE ε) P y := by
  have := al (fi y) (1 : PermutationFunctionAlgebra N) y (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]) (fun f => exists_eq_fi_apply_one_of_injective hy f) (fi_esymm_eq_smul_one y) (thE ε) k0 1 (fun i => LinearMap.ext fun f => funext fun w => by
    simp only [Module.End.mul_apply, permEvalAction_apply]
    rw [show (k0 (fi y (X i) f)) w = fi y (X i) f (tau w) from rfl, permEvalAction_apply, show k0 f w = f (tau w) from rfl]
    congr 1
    rw [eval_twistedInversion_X, eval_X]
    have hp : y ((w i.rev)) * ∏ l ∈ Finset.univ.erase i.rev, (y ∘ w) l = ε := by
      rw [← h2, ← Equiv.prod_comp w y]
      exact Finset.mul_prod_erase Finset.univ (fun l => y (w l)) (Finset.mem_univ _)
    have a := h1 (w i.rev)
    show y (tau w i) = _
    rw [tau_apply]
    calc y (w i.rev).rev = y (w i.rev).rev * (ε * ε) := by rw [h3, mul_one]
      _ = y (w i.rev).rev * (ε * (y (w i.rev) * ∏ l ∈ Finset.univ.erase i.rev, (y ∘ w) l)) := by rw [hp]
      _ = (y (w i.rev) * y (w i.rev).rev) * (ε * ∏ l ∈ Finset.univ.erase i.rev, (y ∘ w) l) := by ring
      _ = _ := by rw [a, one_mul]) (by simp; rfl) P
  rw [trace_fi_mul_k0, one_mul] at this
  exact this
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open MvPolynomial Module Filter Topology
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {N : ℕ}
section dens
variable (α : Fin N → ℂ)
def cc (i : Fin N) : ℝ := ((N : ℝ) - 1) / 2 - (i : ℕ)
theorem cc_rev (i : Fin N) : cc i.rev = -cc i := by
  have := i.2
  simp only [cc, Fin.val_rev]
  rw [Nat.cast_sub (by omega)]; push_cast; ring
theorem cc_sum : ∑ i : Fin N, cc i = 0 := by
  have : ∑ i : Fin N, cc i = -∑ i : Fin N, cc i := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    simp [cc_rev]
  linarith
theorem cc_inj : Function.Injective (cc (N := N)) := fun i j e => by
  simp only [cc] at e
  exact Fin.ext (by exact_mod_cast (sub_right_injective e))
def yt (t : ℝ) (i : Fin N) : ℂ := α i * (Real.exp (t * cc i) : ℝ)
theorem yt_mul_yt_rev (h1 : ∀ i, α i * α i.rev = 1) (t : ℝ) (i : Fin N) : yt α t i * yt α t i.rev = 1 := by
  simp only [yt, cc_rev]
  rw [mul_mul_mul_comm, h1, one_mul, ← Complex.ofReal_mul, ← Real.exp_add]
  simp
theorem prod_yt_eq_prod (t : ℝ) : ∏ i, yt α t i = ∏ i, α i := by
  simp only [yt, Finset.prod_mul_distrib]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum, cc_sum]; simp
theorem tendsto_yt_nhdsGT_zero : Tendsto (fun t => yt α t) (𝓝[>] (0 : ℝ)) (𝓝 α) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  have c : Continuous fun t : ℝ => yt α t i := by unfold yt; fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [yt] using this
theorem eventually_injective_yt (h0 : ∀ i, α i ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (yt α t) := by
  have : ∀ i j : Fin N, i ≠ j → ∀ᶠ t in 𝓝[>] (0 : ℝ), yt α t i ≠ yt α t j := fun i j h => by
    by_cases e : α i = α j
    · filter_upwards [self_mem_nhdsWithin] with t ht q
      simp only [yt, e] at q
      have := mul_left_cancel₀ (h0 j) q
      have := Real.exp_injective (Complex.ofReal_injective this)
      exact h (cc_inj (mul_left_cancel₀ (ne_of_gt ht) this))
    · have c : Continuous fun t : ℝ => yt α t i - yt α t j := by unfold yt; fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have v : yt α 0 i - yt α 0 j = α i - α j := by simp [yt]
      rw [v] at this
      exact (this.eventually_ne (sub_ne_zero.2 e)).mono fun t ht q => ht (by rw [q, sub_self])
  have := eventually_all.2 fun i : Fin N => eventually_all.2 fun j : Fin N =>
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), i ≠ j → yt α t i ≠ yt α t j by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ e => (e h).elim
      · exact (this i j h).mono fun _ e _ => e)
  exact this.mono fun t ht i j e => by_contra fun h => ht i j h e
theorem twistedTrace_eq_sum_fixed_perm_eval (h1 : ∀ i, α i * α i.rev = 1) (P : Pn N) :
    TwistedTraceValue₂ (thE (∏ i, α i)) P α = ∑ w : Equiv.Perm (Fin N), if tau w = w then eval (α ∘ w) P else 0 := by
  have h0 : ∀ i, α i ≠ 0 := fun i e => by have := h1 i; simp [e] at this
  have h3 : (∏ i, α i) * ∏ i, α i = 1 := by
    conv_lhs => enter [2]; rw [← Equiv.prod_comp Fin.revPerm]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => h1 i
  have cP : ∀ Q : Pn N, Continuous fun y : Fin N → ℂ => eval y Q := fun Q => MvPolynomial.continuous_eval Q
  have c1 : Continuous fun y : Fin N → ℂ => TwistedTraceValue₂ (thE (∏ i, α i)) P y := continuous_finsetSum _ fun b _ => cP _
  have c2 : Continuous fun y : Fin N → ℂ => ∑ w : Equiv.Perm (Fin N), if tau w = w then eval (y ∘ w) P else 0 :=
    continuous_finsetSum _ fun w _ => by
      split_ifs
      · exact (cP P).comp (continuous_pi fun i => continuous_apply _)
      · exact continuous_const
  refine tendsto_nhds_unique ((c1.tendsto α).comp (tendsto_yt_nhdsGT_zero α)) (Tendsto.congr' ?_ ((c2.tendsto α).comp (tendsto_yt_nhdsGT_zero α)))
  filter_upwards [eventually_injective_yt α h0] with t ht
  exact sum_fixed_perm_eval_eq_twistedTrace ht (yt_mul_yt_rev α h1 t) (prod_yt_eq_prod α t) h3 P
end dens
section root
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : Pn N →ₐ[ℂ] End ℂ V) (α : Fin N → ℂ)
theorem root_P (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval α (esymm (Fin N) ℂ j) • 1) (i : Fin N) :
    φ (∏ j, (X i - C (α j))) = 0 := by
  have hQ : (TailVariablePolynomial N 0).eval (-X i) = 0 := by
    rw [TailVariablePolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := i) (by simp [fl]) (by simp)
  let Qa : Polynomial ℂ := (TailVariablePolynomial N 0).map (eval α)
  have cf : ∀ m, Qa.coeff m • (1 : End ℂ V) = φ ((TailVariablePolynomial N 0).coeff m) := fun m => by
    rw [Polynomial.coeff_map, map_symmetric_eq_eval_smul_one φ α hs (Q_coeff 0 m)]
  have dg : (TailVariablePolynomial N 0).natDegree < N + 1 := by rw [natDegree_Qk]; omega
  have dga : Qa.natDegree < N + 1 := lt_of_le_of_lt Polynomial.natDegree_map_le dg
  have z : Polynomial.aeval (φ (-X i)) Qa = 0 := by
    rw [Polynomial.aeval_eq_sum_range' dga]
    have : ∑ m ∈ Finset.range (N + 1), Qa.coeff m • φ (-X i) ^ m = φ ((TailVariablePolynomial N 0).eval (-X i)) := by
      rw [Polynomial.eval_eq_sum_range' dg, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_pow, ← cf, smul_mul_assoc, one_mul]
    rw [this, hQ, map_zero]
  rw [Polynomial.aeval_algHom_apply] at z
  have e : Polynomial.aeval (-X i : Pn N) Qa = ∏ j, (-X i + C (α j)) := by
    have : Qa = ∏ j, (Polynomial.X + Polynomial.C (α j)) := by
      simp [Qa, TailVariablePolynomial, fl, Polynomial.map_prod]
    rw [this, map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [Polynomial.aeval_C, algebraMap_eq]
  rw [e] at z
  have : (∏ j, (X i - C (α j)) : Pn N) = (-1) ^ N * ∏ j, (-X i + C (α j)) := by
    have : (∏ j, (X i - C (α j)) : Pn N) = ∏ j : Fin N, (-1) * (-X i + C (α j)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [this, Finset.prod_mul_distrib]; simp
  rw [this, map_mul, z, mul_zero]
end root
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open MvPolynomial Module
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : Pn N →ₐ[ℂ] End ℂ V) (α : Fin N → ℂ)
def JointGeneralisedEigenspace₃ : Submodule ℂ V := ⨅ i, (φ (X i)).maxGenEigenspace (α i)
theorem mem_Ge {y : V} : y ∈ JointGeneralisedEigenspace₃ φ α ↔ ∀ i, ∃ k : ℕ, ((φ (X i) - α i • (1 : End ℂ V)) ^ k) y = 0 := by
  simp only [JointGeneralisedEigenspace₃, Submodule.mem_iInf, End.mem_maxGenEigenspace]
theorem gen_pow (T : End ℂ V) (a : ℂ) {y : V} (h : y ∈ T.maxGenEigenspace a) :
    ((T - a • (1 : End ℂ V)) ^ (finrank ℂ V)) y = 0 := by
  rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat] at h
  exact h
theorem ex_f (i : Fin N) (m : ℕ) (hm : N ≤ m) (m0 : m ≠ 0) : ∃ (u f : Polynomial ℂ),
    u * (Polynomial.X - Polynomial.C (α i)) ^ m + f = 1 ∧
    (∏ j, (Polynomial.X - Polynomial.C (α j))) ∣ (Polynomial.X - Polynomial.C (α i)) ^ m * f ∧
    (∀ j, α j ≠ α i → f.eval (α j) = 0) := by
  classical
  let O := Finset.univ.filter fun j => α j ≠ α i
  let B : Polynomial ℂ := (∏ j ∈ O, (Polynomial.X - Polynomial.C (α j))) ^ m
  have co : IsCoprime ((Polynomial.X - Polynomial.C (α i)) ^ m) B :=
    IsCoprime.pow (IsCoprime.prod_right fun j hj => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Finset.mem_filter.1 hj).2.symm)))
  obtain ⟨u, w, e⟩ := co
  refine ⟨u, w * B, e, ?_, fun j hj => ?_⟩
  · have s : (∏ j, (Polynomial.X - Polynomial.C (α j))) =
        (Polynomial.X - Polynomial.C (α i)) ^ (Finset.univ.filter fun j => α j = α i).card * ∏ j ∈ O, (Polynomial.X - Polynomial.C (α j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun j => α j = α i]
      congr 1
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
    have l : (Finset.univ.filter fun j => α j = α i).card ≤ m := (Finset.card_le_univ _).trans (by simpa using hm)
    rw [s, mul_left_comm]
    exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow _ l) (dvd_pow_self _ m0)) _
  · have : B.eval (α j) = 0 := by
      simp only [B, Polynomial.eval_pow, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (i := j) (by simp [O, hj]) (by simp)]
      exact zero_pow m0
    simp [this]
theorem exP (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval α (esymm (Fin N) ℂ j) • 1) : ∃ P : Pn N,
    (∀ y ∈ JointGeneralisedEigenspace₃ φ α, φ P y = y) ∧ (∀ y, φ P y ∈ JointGeneralisedEigenspace₃ φ α) ∧ eval α P = 1 ∧
    ∀ w : Equiv.Perm (Fin N), α ∘ w ≠ α → eval (α ∘ w) P = 0 := by
  classical
  set m := finrank ℂ V + N + 1 with hm
  choose u f h1 h2 h3 using fun i => ex_f α i m (by omega) (by omega)
  let F : Fin N → Pn N := fun i => Polynomial.aeval (X i) (f i)
  have Tm : ∀ i, Polynomial.aeval (φ (X i)) ((Polynomial.X - Polynomial.C (α i)) ^ m) = (φ (X i) - α i • (1 : End ℂ V)) ^ m := fun i => by
    simp [Algebra.algebraMap_eq_smul_one]
  have Ff : ∀ i, φ (F i) = Polynomial.aeval (φ (X i)) (f i) := fun i => (Polynomial.aeval_algHom_apply φ _ _).symm
  have fix : ∀ i, ∀ y ∈ JointGeneralisedEigenspace₃ φ α, φ (F i) y = y := fun i y hy => by
    have z : ((φ (X i) - α i • (1 : End ℂ V)) ^ m) y = 0 := by
      have := gen_pow _ _ ((Submodule.mem_iInf _).1 hy i)
      rw [hm, add_assoc, add_comm, pow_add, Module.End.mul_apply, this, map_zero]
    have e := congrArg (fun p => Polynomial.aeval (φ (X i)) p y) (h1 i)
    simp only [map_add, map_mul, Tm, LinearMap.add_apply, Module.End.mul_apply, z, map_zero, zero_add, map_one,
      Module.End.one_apply] at e
    rw [Ff]; exact e
  have kill : ∀ i, (φ (X i) - α i • (1 : End ℂ V)) ^ m * φ (F i) = 0 := fun i => by
    obtain ⟨c, hc⟩ := h2 i
    have r : Polynomial.aeval (φ (X i)) (∏ j, (Polynomial.X - Polynomial.C (α j))) = 0 := by
      rw [Polynomial.aeval_algHom_apply, ← root_P φ α hs i, map_prod]
      exact congrArg φ (Finset.prod_congr rfl fun j _ => by simp [algebraMap_eq])
    rw [Ff, ← Tm, ← map_mul, hc, map_mul, r, zero_mul]
  refine ⟨∏ i, F i, fun y hy => ?_, fun y => ?_, ?_, fun w hw => ?_⟩
  · have : ∀ s : Finset (Fin N), φ (∏ i ∈ s, F i) y = y := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, map_mul, Module.End.mul_apply, ih, fix a y hy]
    exact this _
  · refine mem_Ge φ α |>.2 fun i => ⟨m, ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i), map_mul, ← Module.End.mul_apply, ← mul_assoc, kill, zero_mul]
    rfl
  · rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have e := congrArg (Polynomial.eval (α i)) (h1 i)
    have ev : eval α (F i) = (f i).eval (α i) := by
      have : eval α (F i) = Polynomial.aeval (eval α (X i)) (f i) := (Polynomial.aeval_algHom_apply (aeval α : Pn N →ₐ[ℂ] ℂ) _ _ ▸ by simp [F, coe_aeval_eq_eval]) 
      simpa using this
    rw [ev]
    simpa [show m ≠ 0 by omega] using e
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have ev : eval (α ∘ w) (F i) = (f i).eval (α (w i)) := by
      have : eval (α ∘ w) (F i) = Polynomial.aeval (eval (α ∘ w) (X i)) (f i) := (Polynomial.aeval_algHom_apply (aeval (α ∘ w) : Pn N →ₐ[ℂ] ℂ) _ _ ▸ by simp [F, coe_aeval_eq_eval])
      simpa using this
    rw [ev]; exact h3 i _ hi
theorem tr_sub (T : End ℂ V) (W : Submodule ℂ V) (h : ∀ x, T x ∈ W) :
    LinearMap.trace ℂ V T = LinearMap.trace ℂ W (T.restrict fun x _ => h x) :=
  LinearMap.trace_comp_comm' (T.codRestrict W h) W.subtype
theorem tg (v : V) (hd : finrank ℂ V = N.factorial) (hc : ∀ u, ∃ Q : Pn N, u = φ Q v)
    (hs : ∀ j, φ (esymm (Fin N) ℂ j) = eval α (esymm (Fin N) ℂ j) • 1) (h1 : ∀ i, α i * α i.rev = 1)
    (k : End ℂ V) (η : ℂ) (hk' : ∀ i, φ (X i) * k * φ (X i.rev) = k) (hv : k v = η • v) :
    ∃ h : ∀ y ∈ JointGeneralisedEigenspace₃ φ α, k y ∈ JointGeneralisedEigenspace₃ φ α, LinearMap.trace ℂ (JointGeneralisedEigenspace₃ φ α) (k.restrict h) =
      η * Nat.card {w : Equiv.Perm (Fin N) // tau w = w ∧ α ∘ w = α} := by
  classical
  set ε := ∏ i, α i with hε
  have h3 : ε * ε = 1 := by
    conv_lhs => enter [2]; rw [hε, ← Equiv.prod_comp Fin.revPerm]
    rw [hε, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => h1 i
  have eN : esymm (Fin N) ℂ N = ∏ l, X l := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    rw [Finset.card_univ, Fintype.card_fin] at this
    simp [esymm, this]
  have pN : φ (∏ l, X l) = ε • 1 := by
    have := hs N
    rw [eN] at this
    rw [this, hε]
    congr 1
    simp [map_prod]
  have pC : φ (C ε) = ε • 1 := by
    rw [show (C ε : Pn N) = algebraMap ℂ _ ε from rfl, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  have hth : ∀ i, φ (thE ε (X i)) * φ (X i.rev) = 1 := fun i => by
    have : thE ε (X i) * X i.rev = C ε * ∏ l, X l := by
      rw [thE, aeval_X, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
    rw [← map_mul, this, map_mul, pC, pN, smul_mul_smul_comm, one_mul, h3, one_smul]
  have hk : ∀ i, k * φ (X i) = φ (thE ε (X i)) * k := fun i => by
    have a := hk' i.rev
    rw [Fin.rev_rev] at a
    calc k * φ (X i) = (φ (thE ε (X i)) * φ (X i.rev)) * k * φ (X i) := by rw [hth, one_mul]
      _ = φ (thE ε (X i)) * (φ (X i.rev) * k * φ (X i)) := by simp only [mul_assoc]
      _ = _ := by rw [a]
  have cm : ∀ i j, Commute (φ (X i)) (φ (X j)) := fun i j => by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, mul_comm]
  have pw : ∀ i (m : ℕ), (φ (X i) - α i • (1 : End ℂ V)) ^ m * k =
      ((-α i) ^ m) • (φ (X i) ^ m * k * (φ (X i.rev) - α i.rev • (1 : End ℂ V)) ^ m) := fun i m => by
    set x := φ (X i)
    set S := x - α i • (1 : End ℂ V) with hS
    set Dc := φ (X i.rev) - α i.rev • (1 : End ℂ V) with hD
    have base : S * k = (-α i) • (x * k * Dc) := by
      have e : x * k * Dc = k - α i.rev • (x * k) := by
        rw [hD, mul_sub, hk' i, mul_smul_comm, mul_one]
      rw [e, hS, sub_mul, smul_sub, smul_mul_assoc, one_mul, neg_smul, neg_smul, smul_smul, h1 i, one_smul]
      abel
    induction m with
    | zero => simp
    | succ m ih =>
      have hc : Commute S (x ^ m) := (Commute.sub_left (Commute.refl x) ((Commute.one_left x).smul_left _)).pow_right m
      calc S ^ (m + 1) * k = S * (S ^ m * k) := by rw [pow_succ', mul_assoc]
        _ = (-α i) ^ m • (S * (x ^ m * k * Dc ^ m)) := by rw [ih, mul_smul_comm]
        _ = (-α i) ^ m • (x ^ m * (S * k) * Dc ^ m) := by
          rw [← mul_assoc S, ← mul_assoc S, hc.eq, mul_assoc (x ^ m) S k]
        _ = (-α i) ^ m • (x ^ m * ((-α i) • (x * k * Dc)) * Dc ^ m) := by rw [base]
        _ = (-α i) ^ (m + 1) • (x ^ (m + 1) * k * Dc ^ (m + 1)) := by
          rw [pow_succ (-α i) m, mul_smul, mul_smul_comm, smul_mul_assoc, pow_succ x m, pow_succ' Dc m]
          simp only [mul_assoc]
  have hG : ∀ y ∈ JointGeneralisedEigenspace₃ φ α, k y ∈ JointGeneralisedEigenspace₃ φ α := fun y hy => (mem_Ge φ α).2 fun i => by
    obtain ⟨m, hm⟩ := (mem_Ge φ α).1 hy i.rev
    refine ⟨m, ?_⟩
    rw [← Module.End.mul_apply, pw, LinearMap.smul_apply, Module.End.mul_apply, hm, map_zero, smul_zero]
  refine ⟨hG, ?_⟩
  obtain ⟨P, p1, p2, p3, p4⟩ := exP φ α hs
  have t1 := al φ v α hd hc hs (thE ε) k η hk hv P
  rw [twistedTrace_eq_sum_fixed_perm_eval α h1 P, LinearMap.trace_mul_comm] at t1
  rw [tr_sub (k * φ P) (JointGeneralisedEigenspace₃ φ α) fun x => hG _ (p2 x)] at t1
  rw [show (k * φ P).restrict (fun x _ => hG _ (p2 x)) = k.restrict hG from
    LinearMap.ext fun y => Subtype.ext (by
      show k (φ P y.1) = k y.1
      rw [p1 _ y.2])] at t1
  rw [t1]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : tau w = w
  · by_cases e' : α ∘ w = α
    · simp [e, e', p3]
    · simp [e, e', p4 w e']
  · simp [e]
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {a : Fin n → ℤ} {R : Finset (GLv (Fin n) v)}
abbrev IwahoriSubgroupGL₂ (v : Pl F) (n : ℕ) : Subgroup (GLv (Fin n) v) := AutomorphicRepresentationsGL.Iw v n
theorem cos (ha : Antitone a) (h : Reps a R) :
    Set.BijOn (fun r : GLv (Fin n) v => ((r * tG v a : GLv (Fin n) v) : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n)) R (UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) (tG v a)) := by
  refine ⟨fun r hr => ⟨r, N_I (h.1 r hr), rfl⟩, fun r hr r' hr' e => ?_, ?_⟩
  · have e' := QuotientGroup.eq.1 e
    have m : r⁻¹ * r' ∈ TorusConjugateIntegralSubgroup v a := mem_H.2 (I_le (by simpa [mul_assoc] using e'))
    exact (h.2 r' (h.1 r' hr')).unique ⟨hr, m⟩ ⟨hr', by simp [one_mem]⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, x1, x2, l, l1, l2, rfl⟩ := fact hu
    obtain ⟨r, ⟨r1, r2⟩, -⟩ := h.2 x ⟨x1, I_le x2⟩
    refine ⟨r, r1, QuotientGroup.eq.2 ?_⟩
    have hN : (tG v a)⁻¹ * (r⁻¹ * x) * tG v a ∈ IwahoriSubgroupGL₂ v n :=
      N_I ⟨tN (mul_mem (inv_mem (h.1 r r1).1) x1) a, mem_H.1 r2⟩
    have := mul_mem hN (low ha l1 l2)
    simpa [mul_assoc] using this
theorem out_act (c : GLv (Fin n) v) (ρ : Rp (GLv (Fin n) v)) {y : ρ.Y} (hy : ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k y = y) :
    ρ.π ((c : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n).out) y = ρ.π c y := by
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (IwahoriSubgroupGL₂ v n) c
  rw [hi, pi_mul, hy _ i.2]
theorem iwahoriHecke_eq_sum_reps (ha : Antitone a) (h : Reps a R) (ρ : Rp (GLv (Fin n) v)) {y : ρ.Y} (hy : ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k y = y) :
    UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y = ∑ r ∈ R, ρ.π (r * tG v a) y := by
  rw [UnitaryBaseChange.hk, ← finsum_mem_coe_finset]
  exact (finsum_mem_eq_of_bijOn _ (cos ha h) fun r _ => (out_act _ ρ hy).symm).symm
theorem finite_iwahori_doubleCoset_of_antitone (ha : Antitone a) (h : Reps a R) : (UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) (tG v a)).Finite :=
  (cos ha h).image_eq ▸ R.finite_toSet.image _
theorem iwahoriHecke_apply_fixed (ha : Antitone a) (h : Reps a R) (ρ : Rp (GLv (Fin n) v)) {y : ρ.Y} (hy : ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k y = y) :
    ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k (UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y) = UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y := fun k hk => by
  set D := UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) (tG v a)
  have st : ∀ i ∈ IwahoriSubgroupGL₂ v n, ∀ c ∈ D, i • c ∈ D := by
    rintro i hi _ ⟨u, hu, rfl⟩
    exact ⟨i * u, mul_mem hi hu, by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_assoc]⟩
  have S : ∀ c : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n, ρ.π ((k • c).out) y = ρ.π k (ρ.π c.out y) := fun c => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, out_act _ ρ hy, out_act _ ρ hy, pi_mul]
  have b : Set.BijOn (fun c => k • c) D D := ⟨fun c hc => st k hk c hc, (MulAction.injective k).injOn,
    fun c hc => ⟨k⁻¹ • c, st _ (inv_mem hk) c hc, smul_inv_smul k c⟩⟩
  show ρ.π k (∑ᶠ c ∈ D, ρ.π c.out y) = ∑ᶠ c ∈ D, ρ.π c.out y
  have e := AddMonoidHom.map_finsum_mem (fun c : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n => ρ.π c.out y) (ρ.π k).toAddMonoidHom (finite_iwahori_doubleCoset_of_antitone ha h)
  refine e.trans ?_
  exact finsum_mem_eq_of_bijOn _ b fun c _ => (S c).symm
def qr (v : Pl F) (a : Fin n → ℤ) : ℂ := (qv v : ℂ) ^ (∑ i, rhoB n i * a i)
theorem qr_ne (a : Fin n → ℤ) : qr v a ≠ 0 := by simp [qr, residueCard_ne_zero₄]
theorem qr_add (a b : Fin n → ℤ) : qr v (a + b) = qr v a * qr v b := by
  rw [qr, qr, qr, ← Complex.cpow_add _ _ q0]
  congr 1; simp [mul_add, Finset.sum_add_distrib]
theorem card_R (ha : Antitone a) (h : Reps a R) : (R.card : ℂ) = qr v a ^ 2 := by
  classical
  have c := cnt ha h (mu n)
  rw [Finset.filter_true_of_mem fun r hr => ⟨r, h.1 r hr, rad_le_par (h.1 r hr).1, by simp⟩] at c
  have e := exponentSum_eq_sum_rho (w := (1 : Equiv.Perm (Fin n))) a
  rw [show mu n ∘ (1 : Equiv.Perm (Fin n)) = mu n from rfl] at e
  have : (R.card : ℂ) = (qv v : ℂ) ^ ((SS' 0 (mu n) (mu n) a : ℤ) : ℂ) := by
    rw [Complex.cpow_intCast, ← Complex.ofReal_zpow, ← c, Complex.ofReal_natCast]
  rw [this, e, qr, ← Complex.cpow_nat_mul]
  congr 1
  simp only [Equiv.Perm.one_apply, Finset.mul_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring
variable {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π)
theorem hecke_tG_eq_smul_UU (ha : Antitone a) (h : Reps a R) (y : SymplecticTransfer.LB.fx ρ.π (IwahoriSubgroupGL₂ v n)) :
    UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y.1 = (qr v a ^ 2) • (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a y : ρ.Y) := by
  have hy : ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k y.1 = y.1 := y.2
  rw [← ej_eq_self_of_mem_fx hs I_cpt (show _ ∈ SymplecticTransfer.LB.fx ρ.π (IwahoriSubgroupGL₂ v n) from iwahoriHecke_apply_fixed ha h ρ hy), iwahoriHecke_eq_sum_reps ha h ρ hy, map_sum,
    Finset.sum_congr rfl fun r hr => by rw [pi_mul, ej_apply_translate _ _ (N_I (h.1 r hr))], Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, card_R ha h]
  rfl
theorem UU_eq_inv_smul_sum_reps (ha : Antitone a) (h : Reps a R) (y : SymplecticTransfer.LB.fx ρ.π (IwahoriSubgroupGL₂ v n)) :
    (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs a y : ρ.Y) = (qr v a ^ 2)⁻¹ • ∑ r ∈ R, ρ.π (r * tG v a) y.1 := by
  have hy : ∀ k ∈ IwahoriSubgroupGL₂ v n, ρ.π k y.1 = y.1 := y.2
  rw [← iwahoriHecke_eq_sum_reps ha h ρ hy, hecke_tG_eq_smul_UU hs ha h, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (qr_ne a)), one_smul]
theorem eq_of_tmu_eq_mul_mul_of_antitone {a' : Fin n → ℤ} (ha : Antitone a) {i j} (hi : i ∈ IwahoriSubgroupGL₂ v n) (hj : j ∈ IwahoriSubgroupGL₂ v n)
    (e : tμ n v a' = i * tμ n v a * j) : a' = a := by
  obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact hi
  have tt : tμ n v a = tG v a := Units.ext rfl
  have k : (tG v a)⁻¹ * l * tG v a * j ∈ IntegralGLSubgroup v (Fin n) := I_le (mul_mem (low ha l1 l2) hj)
  refine iwasawa_unique (u := 1) (u' := u) (k := 1) (k' := (tG v a)⁻¹ * l * tG v a * j) (fun i j h => by simp) (mem_N.1 u1) (one_mem _) k ?_
  rw [one_mul, mul_one, e, tt]; group
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter Module
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem ex_phi {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (x : Fin N → End ℂ V) (cm : ∀ i j, x i * x j = x j * x i) :
    ∃ φ : Pn N →ₐ[ℂ] End ℂ V, ∀ i, φ (MvPolynomial.X i) = x i := by
  let _ : CommRing (Algebra.adjoin ℂ (Set.range x)) := Algebra.adjoinCommRingOfComm ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact cm i j)
  exact ⟨(Algebra.adjoin ℂ (Set.range x)).val.comp
    (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => by simp⟩
variable {ρ : Rp (GLv (Fin n) v)} (hs : Smooth ρ.π) [FiniteDimensional ℂ (SymplecticTransfer.LB.fx ρ.π (IwahoriSubgroupGL₂ v n))]
abbrev IwahoriFixedSpace (ρ : Rp (GLv (Fin n) v)) := SymplecticTransfer.LB.fx ρ.π (IwahoriSubgroupGL₂ v n)
theorem ex_T : ∃ T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ), ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ := by
  have un : ∀ μ, Antitone μ → IsUnit (qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) := fun μ h =>
    (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun y e =>
      (injective_iff_map_eq_zero _).1 (UU_injective_of_antitone hs h) y ((smul_eq_zero.1 e).resolve_left (qr_ne μ)))
  obtain ⟨u, hu⟩ := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.extend (Γ := (End ℂ (IwahoriFixedSpace ρ))ˣ) (fun μ : Fin n → ℤ => Antitone μ)
    (fun μ => if h : Antitone μ then (un μ h).unit else 1) (fun a b x y => x.add y)
    (fun a b x y => Units.ext (by
      simp only [dif_pos x, dif_pos y, dif_pos (show Antitone (a + b) from x.add y), Units.val_mul, IsUnit.unit_spec]
      rw [iwahoriHeckeOperator_add hs x y, qr_add, smul_mul_smul_comm]))
    fun a => let ⟨k, x, y⟩ := ((eventually_antitone_smul_add 0).and (eventually_antitone_smul_add a)).exists; ⟨_, x, by rwa [add_zero, add_comm]⟩
  exact ⟨(Units.coeHom _).comp u, fun μ h => by
    have := congrArg Units.val (hu μ h)
    rw [dif_pos h, IsUnit.unit_spec] at this
    exact this⟩
theorem dual_eig {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [CommGroup G] (T : G →* End ℂ V)
    (L : Submodule ℂ V) (ne : L ≠ ⊤) (st : ∀ a, ∀ x ∈ L, T a x ∈ L) :
    ∃ (χ : G → ℂ) (l : V →ₗ[ℂ] ℂ) (y0 : V), l y0 ≠ 0 ∧ (∀ x ∈ L, l x = 0) ∧ (∀ a y, l (T a y) = χ a * l y) ∧
      (∀ a b, χ (a * b) = χ a * χ b) ∧ ∀ a, χ a ≠ 0 := by
  let D : Submodule ℂ (Dual ℂ V) := L.dualAnnihilator
  obtain ⟨f, f0, fL⟩ := L.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 ne)
  have : Nontrivial D := ⟨⟨f, Submodule.mem_dualAnnihilator _ |>.2 fun x hx => fL hx⟩, 0, fun e => f0 (congrArg Subtype.val e)⟩
  have dst : ∀ a, ∀ l ∈ D, (T a).dualMap l ∈ D := fun a l hl =>
    (Submodule.mem_dualAnnihilator _).2 fun x hx => (Submodule.mem_dualAnnihilator _).1 hl _ (st a x hx)
  obtain ⟨χ, l, l0, hl⟩ := eig (V := D) (fun a => (T a).dualMap.restrict (dst a)) fun a b =>
    LinearMap.ext fun l => Subtype.ext (LinearMap.ext fun x => by
      show l.1 (T b (T a x)) = l.1 (T a (T b x))
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm])
  replace hl : ∀ a y, l.1 (T a y) = χ a * l.1 y := fun a y => by
    have := congrArg (fun q : D => q.1 y) (hl a)
    exact this
  have l0' : l.1 ≠ 0 := fun e => l0 (Subtype.ext e)
  obtain ⟨y0, hy0⟩ : ∃ y, l.1 y ≠ 0 := by
    by_contra c; push Not at c; exact l0' (LinearMap.ext c)
  have χ1 : χ 1 = 1 := by
    have := hl 1 y0; rw [map_one] at this
    exact mul_right_cancel₀ hy0 (by rw [one_mul]; exact this.symm)
  have χm : ∀ a b, χ (a * b) = χ a * χ b := fun a b => mul_right_cancel₀ hy0 (by
    rw [← hl, map_mul, Module.End.mul_apply, hl, hl, mul_assoc])
  refine ⟨χ, l.1, y0, hy0, fun x hx => (Submodule.mem_dualAnnihilator _).1 l.2 x hx, hl, χm, fun a e => ?_⟩
  have := χm a a⁻¹
  rw [mul_inv_cancel, χ1, e, zero_mul] at this
  exact one_ne_zero this
theorem eq_zero_of_irreducible_functional_orbit {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} (hi : Irred π) {l : V →ₗ[ℂ] ℂ}
    (h0 : l ≠ 0) {x : V} (h : ∀ g, l (π g x) = 0) : x = 0 := by
  have m : ∀ y, y ∈ (⨅ g, LinearMap.ker (l ∘ₗ π g)) ↔ ∀ g, l (π g y) = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  rcases hi.2 (⨅ g, LinearMap.ker (l ∘ₗ π g)) (fun g y hy => (m _).2 fun g' => by
    rw [← Module.End.mul_apply, ← map_mul]; exact (m y).1 hy _) with e | e
  · have : x ∈ (⊥ : Submodule ℂ V) := e ▸ (m x).2 h
    simpa using this
  · exact (h0 (LinearMap.ext fun y => by
      have := (m y).1 (e ▸ Submodule.mem_top) 1
      simpa using this)).elim
variable {hs}
theorem cyc (hi : Irred ρ.π) (T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ))
    (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) (v0 : IwahoriFixedSpace ρ) (w0 : v0 ≠ 0) (hw : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k v0.1 = v0.1) :
    Submodule.span ℂ (Set.range fun a => T a v0) = ⊤ := by
  by_contra ne
  obtain ⟨χ, l, y0, hy0, lL, hl, χm, χ0⟩ := dual_eig T (Submodule.span ℂ (Set.range fun a => T a v0)) ne
    fun a x hx => by
      induction hx using Submodule.span_induction with
      | mem x h => obtain ⟨b, rfl⟩ := h; exact Submodule.subset_span ⟨a * b, by simp⟩
      | zero => simp
      | add x y _ _ p q => rw [map_add]; exact Submodule.add_mem _ p q
      | smul c x _ p => rw [map_smul]; exact Submodule.smul_mem _ c p
  obtain ⟨Lf, a1, a2, a3, -⟩ := frob hs l (fun μ => (qr v μ)⁻¹ * χ (.ofAdd μ))
    (fun μ ν => by
      rw [qr_add, ofAdd_add, χm, mul_inv]; ring)
    (fun μ => mul_ne_zero (inv_ne_zero (qr_ne μ)) (χ0 _))
    fun μ h y => by
      have := hl (.ofAdd μ) y
      rw [hT μ h, LinearMap.smul_apply, map_smul, smul_eq_mul] at this
      rw [mul_assoc, ← this, inv_mul_cancel_left₀ (qr_ne μ)]
  have lv : Lf v0.1 = 0 := by
    rw [a1 v0]; exact lL v0 (Submodule.subset_span ⟨1, by simp⟩)
  have Lf0 : Lf ≠ 0 := fun e => hy0 (by rw [← a1, e]; rfl)
  refine w0 (Subtype.ext (eq_zero_of_irreducible_functional_orbit hi Lf0 fun g => ?_))
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  rw [show tμ n v μ = tG v μ from Units.ext rfl, pi_mul, pi_mul, hw k hk, a2 u (mem_N.2 hu), a3, lv, mul_zero]
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter Module
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem char_form (χ : (Fin n → ℤ) → ℂ) (m : ∀ a b, χ (a + b) = χ a * χ b) (h0 : ∀ a, χ a ≠ 0) (a : Fin n → ℤ) :
    χ a = ∏ i, χ (Pi.single i 1) ^ a i := by
  have c0 : χ 0 = 1 := by
    have := m 0 0; rw [add_zero] at this
    exact mul_left_cancel₀ (h0 0) (by rw [← this, mul_one])
  let u : Multiplicative (Fin n → ℤ) →* ℂˣ := 
    { toFun := fun a => Units.mk0 (χ a.toAdd) (h0 _)
      map_one' := Units.ext c0
      map_mul' := fun a b => Units.ext (m _ _) }
  have e : ∀ a, χ a = (u (.ofAdd a) : ℂ) := fun a => rfl
  have p : (.ofAdd a : Multiplicative (Fin n → ℤ)) = ∏ i, (.ofAdd (Pi.single i 1)) ^ a i := by
    simp only [← ofAdd_zsmul, ← ofAdd_sum]
    congr 1; ext j; simp [Pi.single_apply]
  simp only [e]
  rw [p, map_prod, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow, Units.val_zpow_eq_zpow_val]
def psi (y : Fin n → ℂ) (y0 : ∀ i, y i ≠ 0) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun a := ∏ i, y i ^ a.toAdd i
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add₀ (y0 _), Finset.prod_mul_distrib]
theorem psi_single (y : Fin n → ℂ) (y0 : ∀ i, y i ≠ 0) (i : Fin n) : psi y y0 (.ofAdd (Pi.single i 1)) = y i := by
  show ∏ j, y j ^ (Pi.single i 1 : Fin n → ℤ) j = _
  rw [Finset.prod_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp
theorem gs (T : Multiplicative (Fin n → ℤ) →* End ℂ V) (hd : finrank ℂ V = n.factorial)
    {y : Fin n → ℂ} (hy : Function.Injective y) (y0 : ∀ i, y i ≠ 0)
    (htr : ∀ a, StrictAnti a → LinearMap.trace ℂ V (T (.ofAdd a)) = ∑ w : Equiv.Perm (Fin n), ∏ i, y (w i) ^ a i)
    (C : End ℂ V) (hC : ∀ (w : Equiv.Perm (Fin n)) (l : V →ₗ[ℂ] ℂ),
      (∀ a u, l (T (.ofAdd a) u) = (∏ i, y (w i) ^ a i) * l u) → ∀ u, l (C u) = 0) : C = 0 := by
  classical
  obtain ⟨M, m1, m2, m3⟩ := mult n.factorial V (fun a : Fin n → ℤ => T (.ofAdd a)) (fun a b => by
    show T _ * T _ = T _ * T _
    rw [← T.map_mul, ← T.map_mul, mul_comm]) hd
  have prop : ∀ χ ∈ M, (∀ a b, χ (a + b) = χ a * χ b) ∧ ∀ a, χ a ≠ 0 := fun χ h => by
    obtain ⟨l, l0, hl⟩ := m3 χ h
    obtain ⟨u0, hu⟩ : ∃ u, l u ≠ 0 := by
      by_contra c; push Not at c; exact l0 (LinearMap.ext c)
    have hl' : ∀ a u, l (T (.ofAdd a) u) = χ a * l u := hl
    have mm : ∀ a b, χ (a + b) = χ a * χ b := fun a b => mul_right_cancel₀ hu (by
      rw [← hl', show (Multiplicative.ofAdd (a + b)) = .ofAdd a * .ofAdd b from rfl, T.map_mul, Module.End.mul_apply, hl', hl', mul_assoc])
    refine ⟨mm, fun a e => ?_⟩
    have z : χ 0 = 1 := by
      have := hl' 0 u0
      rw [show (Multiplicative.ofAdd (0 : Fin n → ℤ)) = 1 from rfl, T.map_one] at this
      exact mul_right_cancel₀ hu (by rw [one_mul]; exact this.symm)
    have := mm a (-a)
    rw [add_neg_cancel, z, e, zero_mul] at this
    exact one_ne_zero this
  let β : ((Fin n → ℤ) → ℂ) → Fin n → ℂ := fun χ i => χ (Pi.single i 1)
  have eqM : M.map β = Finset.univ.val.map fun w : Equiv.Perm (Fin n) => y ∘ w := by
    refine multiset_eq_of_character_sums_eq (fun α h i => ?_) fun a ha => ?_
    · rcases Multiset.mem_add.1 h with h | h
      · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 h
        exact (prop χ hχ).2 _
      · obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 h
        exact y0 _
    · have := htr a ha
      rw [m2 a, Multiset.map_map] at *
      rw [show (M.map ((fun α : Fin n → ℂ => ∏ i, α i ^ a i) ∘ β)) = M.map (· a) from
        Multiset.map_congr rfl fun χ h => (char_form χ (prop χ h).1 (prop χ h).2 a).symm, this, Multiset.map_map]
      rfl
  have ex : ∀ w : Equiv.Perm (Fin n), ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ a u, l (T (.ofAdd a) u) = (∏ i, y (w i) ^ a i) * l u := fun w => by
    have : y ∘ w ∈ M.map β := by
      rw [eqM]; exact Multiset.mem_map.2 ⟨w, Finset.mem_univ_val w, rfl⟩
    obtain ⟨χ, hχ, e⟩ := Multiset.mem_map.1 this
    obtain ⟨l, l0, hl⟩ := m3 χ hχ
    refine ⟨l, l0, fun a u => ?_⟩
    rw [hl, char_form χ (prop χ hχ).1 (prop χ hχ).2 a]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [show χ (Pi.single i 1) = (y ∘ w) i from congrFun e i]; rfl
  choose L L0 hL using ex
  let ps : Equiv.Perm (Fin n) → Multiplicative (Fin n → ℤ) →* ℂ := fun w => psi (y ∘ w) fun i => y0 _
  have psv : ∀ w a, ps w (.ofAdd a) = ∏ i, y (w i) ^ a i := fun _ _ => rfl
  have pinj : Function.Injective ps := fun w w' e => Equiv.ext fun i => hy (by
    have := congrArg (fun f => f (.ofAdd (Pi.single i 1))) e
    simpa [ps, psi_single] using this)
  have ind := (linearIndependent_monoidHom (Multiplicative (Fin n → ℤ)) ℂ).comp ps pinj
  have li : LinearIndependent ℂ L := Fintype.linearIndependent_iff.2 fun c hc w => by
    obtain ⟨u0, hu⟩ : ∃ u, L w u ≠ 0 := by
      by_contra q; push Not at q; exact L0 w (LinearMap.ext q)
    have z := Fintype.linearIndependent_iff.1 ind (fun w => c w * L w u0) (funext fun a => by
      have := LinearMap.congr_fun hc (T a u0)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e := hL w a.toAdd u0
      rw [show (Multiplicative.ofAdd a.toAdd) = a from rfl] at e
      rw [e, ← psv]; simp only [mul_assoc, mul_comm (L w u0)]; rfl) w
    exact (mul_eq_zero.1 z).resolve_right hu
  have top := li.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_perm, Fintype.card_fin, Subspace.dual_finrank_eq, hd])
  refine LinearMap.ext fun u => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
  have : f ∈ Submodule.span ℂ (Set.range L) := top ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem x h => obtain ⟨w, rfl⟩ := h; exact hC w _ (hL w) u
  | zero => simp
  | add x y _ _ p q => simp [p, q]
  | smul c x _ p => simp [p]
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter Module Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw LocalHarmonicAnalysis.Sph AutomorphicComparison
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {z : Fin n → ℂ} {a : Fin n → ℤ}
def evE (v : Pl F) (z : Fin n → ℂ) : IwahoriFixedSpace (RP v z) ≃ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ) :=
  LinearEquiv.ofBijective _ (ev_bij (v := v) (z := z))
instance fdz : FiniteDimensional ℂ (IwahoriFixedSpace (RP v z)) := (evE v z).symm.finiteDimensional
theorem dz : finrank ℂ (IwahoriFixedSpace (RP v z)) = n.factorial := by
  rw [(evE v z).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
theorem modulus_mul_prod_cpow_eq (w : Equiv.Perm (Fin n)) (a : Fin n → ℤ) :
    (qv v : ℂ) ^ (∑ j, (rhoB n j + rhoB n (w j)) * a j) * ∏ j, ((qv v : ℂ) ^ (-(z (w j) + rhoB n (w j)))) ^ a j =
      qr v a * ∏ j, SimpleTraceFormula.Iw.al v z (w j) ^ a j := by
  have ps : ∀ f : Fin n → ℂ, (qv v : ℂ) ^ (∑ i, f i) = ∏ i, (qv v : ℂ) ^ f i := fun f => by
    simp only [Complex.cpow_def_of_ne_zero q0, Finset.mul_sum, Complex.exp_sum]
  simp only [SimpleTraceFormula.Iw.al, ← Complex.cpow_int_mul, ← ps]
  rw [qr, ← Complex.cpow_add _ _ q0, ← Complex.cpow_add _ _ q0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring
theorem tr_z (ha : Antitone a) : LinearMap.trace ℂ (IwahoriFixedSpace (RP v z)) (SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ smooth_RP a) =
    (qr v a)⁻¹ * ∑ w : Equiv.Perm (Fin n), ∏ i, SimpleTraceFormula.Iw.al v z (w i) ^ a i := by
  classical
  obtain ⟨R, h⟩ := ex_reps (v := v) a
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun (evE v z)), Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  beta_reduce
  rw [show (evE v z).symm (Pi.single w 1) = fw z w from (evE v z).symm_apply_eq.2 eval_cellFunction.symm]
  show ε ((SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ smooth_RP a (fw z w)).1.1 (permGL _ w)) = _
  rw [UU_eq_inv_smul_sum_reps _ ha h, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum,
    Finset.sum_congr rfl fun r hr => (show ε (((RP v z).π (r * tG v a) (fw z w).1).1 (permGL _ w)) = _ from
      (ε.apply_symm_apply _).trans (val_w (z := z) (w := w) (h.1 r hr |> fun x => ha) (h.1 r hr))), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Complex.ofReal_natCast, cnt ha h, Complex.ofReal_zpow, smul_eq_mul, ← Complex.cpow_intCast, exponentSum_eq_sum_rho, modulus_mul_prod_cpow_eq]
  have := qr_ne (v := v) a
  field_simp
theorem rt_sphF_eq_of_mem_integralGL (k) (hk : k ∈ IntegralGLSubgroup v (Fin n)) : rt k (fun g => (ε.symm (iwasawaSphericalFunction (SimpleTraceFormula.Iw.al v z) g) : TrivialBorelTensor v n)) =
    fun g => (ε.symm (iwasawaSphericalFunction (SimpleTraceFormula.Iw.al v z) g) : TrivialBorelTensor v n) := funext fun g => by
  simp only [rt, (isPhi_iwasawaSphericalFunction _).right k hk]
def sv (v : Pl F) (z : Fin n → ℂ) : (RP v z).Y :=
  ⟨_, mem_principalSeries.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, rt_sphF_eq_of_mem_integralGL⟩, fun b hb g => by rw [spherical_borel_mul hb, ← map_smul, smul_eq_mul]⟩⟩
def principalSeriesEvaluation (g : GLv (Fin n) v) : (RP v z).Y →ₗ[ℂ] ℂ :=
  ⟨⟨fun f => ε (f.1 g), fun _ _ => map_add ε _ _⟩, fun _ _ => map_smul ε _ _⟩
theorem principalSeries_ext_eval {f f' : (RP v z).Y} (h : ∀ g, principalSeriesEvaluation g f = principalSeriesEvaluation g f') : f = f' :=
  Subtype.ext (funext fun g => ε.injective (h g))
theorem eval_principalSeries_action (g h : GLv (Fin n) v) (f : (RP v z).Y) : principalSeriesEvaluation g ((RP v z).π h f) = principalSeriesEvaluation (g * h) f := rfl
theorem evg_sv_eq_sphF (g : GLv (Fin n) v) : principalSeriesEvaluation g (sv v z) = iwasawaSphericalFunction (SimpleTraceFormula.Iw.al v z) g := ε.apply_symm_apply _
theorem sv_fixed_of_mem_integralGL {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : (RP v z).π k (sv v z) = sv v z := Subtype.ext (rt_sphF_eq_of_mem_integralGL k hk)
def IwahoriCosetRepresentatives₂ (v : Pl F) (a : Fin n → ℤ) : Finset (GLv (Fin n) v) := (ex_reps (v := v) a).choose
theorem iwahoriCosetRepresentatives_spec (a : Fin n → ℤ) : Reps a (IwahoriCosetRepresentatives₂ v a) := (ex_reps (v := v) a).choose_spec
def Op (ρ : Rp (GLv (Fin n) v)) (a : Fin n → ℤ) : End ℂ ρ.Y := (qr v a)⁻¹ • ∑ r ∈ IwahoriCosetRepresentatives₂ v a, ρ.π (r * tG v a)
theorem T_op {ρ : Rp (GLv (Fin n) v)} {hs : Smooth ρ.π} [FiniteDimensional ℂ (IwahoriFixedSpace ρ)] {T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ)}
    (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) (ha : Antitone a) (y : IwahoriFixedSpace ρ) :
    (T (.ofAdd a) y).1 = Op ρ a y.1 := by
  rw [hT a ha, LinearMap.smul_apply, Submodule.coe_smul, UU_eq_inv_smul_sum_reps hs ha (iwahoriCosetRepresentatives_spec a) y, smul_smul, Op, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (qr_ne a), one_mul]
def aS (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℤ := (if i ∈ S then 1 else 0) + mu n i
theorem mu_anti : Antitone (mu n) := fun i j h => by
  have : (i : ℕ) ≤ j := h
  simp only [mu]; omega
theorem aS_anti (S : Finset (Fin n)) : Antitone (aS n S) := fun i j h => by
  rcases h.eq_or_lt with rfl | l
  · exact le_rfl
  · have : (i : ℕ) < j := l
    simp only [aS, mu]
    split_ifs <;> omega
def Psi (v : Pl F) (a : Fin n → ℤ) (y : Fin n → ℂ) (g : GLv (Fin n) v) : ℂ :=
  (qr v a)⁻¹ * ∑ r ∈ IwahoriCosetRepresentatives₂ v a, iwasawaSphericalFunction y (g * (r * tG v a))
theorem Op_ev (a : Fin n → ℤ) (g : GLv (Fin n) v) :
    principalSeriesEvaluation g (Op (RP v z) a (sv v z)) = Psi v a (SimpleTraceFormula.Iw.al v z) g := by
  rw [Op, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Psi, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [eval_principalSeries_action, evg_sv_eq_sphF]
theorem eval_esymm_eq_sum_powersetCard₂ (y : Fin n → ℂ) (j : ℕ) : MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℂ j) =
    ∑ S ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ S, y i := by
  simp [MvPolynomial.esymm, map_sum, map_prod]
theorem eval_comp_perm_esymm (y : Fin n → ℂ) (j : ℕ) (w : Equiv.Perm (Fin n)) :
    MvPolynomial.eval (y ∘ w) (MvPolynomial.esymm (Fin n) ℂ j) = MvPolynomial.eval y (MvPolynomial.esymm (Fin n) ℂ j) := by
  rw [← MvPolynomial.eval_rename, (MvPolynomial.esymm_isSymmetric (Fin n) ℂ j) w]
theorem wt_aS (y : Fin n → ℂ) (y0 : ∀ i, y i ≠ 0) (S : Finset (Fin n)) :
    ∏ i, y i ^ aS n S i = (∏ i, y i ^ mu n i) * ∏ i ∈ S, y i := by
  simp only [aS, zpow_add₀ (y0 _), Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  have : ∀ i, y i ^ (if i ∈ S then (1 : ℤ) else 0) = if i ∈ S then y i else 1 := fun i => by split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
theorem gen_rel (hy : Function.Injective (SimpleTraceFormula.Iw.al v z)) (j : ℕ) (g : GLv (Fin n) v) :
    ∑ S ∈ Finset.powersetCard j Finset.univ, Psi v (aS n S) (SimpleTraceFormula.Iw.al v z) g =
      MvPolynomial.eval (SimpleTraceFormula.Iw.al v z) (MvPolynomial.esymm (Fin n) ℂ j) * Psi v (mu n) (SimpleTraceFormula.Iw.al v z) g := by
  obtain ⟨T, hT⟩ := ex_T (smooth_RP (v := v) (z := z))
  set e := MvPolynomial.eval (SimpleTraceFormula.Iw.al v z) (MvPolynomial.esymm (Fin n) ℂ j) with he
  have y0 : ∀ i, SimpleTraceFormula.Iw.al v z i ≠ 0 := al0
  have C0 := gs T dz hy y0 (fun a ha => by
    rw [hT a ha.antitone, map_smul, tr_z ha.antitone, smul_eq_mul, mul_inv_cancel_left₀ (qr_ne a)])
    (∑ S ∈ Finset.powersetCard j Finset.univ, T (.ofAdd (aS n S)) - e • T (.ofAdd (mu n))) fun w l hl u => by
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_sum, map_smul, hl, smul_eq_mul]
      have y1 : ∀ i, SimpleTraceFormula.Iw.al v z (w i) ≠ 0 := fun i => y0 _
      simp only [wt_aS (fun i => SimpleTraceFormula.Iw.al v z (w i)) y1]
      rw [he, ← eval_comp_perm_esymm _ j w, eval_esymm_eq_sum_powersetCard₂]
      simp only [Function.comp, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
  have e1 := congrArg (fun C : End ℂ (IwahoriFixedSpace (RP v z)) => principalSeriesEvaluation g (C ⟨sv v z, fun k hk => sv_fixed_of_mem_integralGL (I_le hk)⟩).1) C0
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Submodule.coe_sub, Submodule.coe_sum,
    Submodule.coe_smul, T_op hT (aS_anti _), T_op hT mu_anti, map_sub, map_sum, map_smul, Op_ev, smul_eq_mul, Submodule.coe_zero, map_zero] at e1
  exact sub_eq_zero.1 e1
theorem ex_z (y : Fin n → ℂ) (y0 : ∀ i, y i ≠ 0) : ∃ z : Fin n → ℂ, SimpleTraceFormula.Iw.al v z = y := by
  have l0 : Complex.log (qv v) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (one_lt_residueCard₇ v)).ne'
  refine ⟨fun i => -(Complex.log (y i) / Complex.log (qv v)), funext fun i => ?_⟩
  simp only [SimpleTraceFormula.Iw.al, neg_neg, Complex.cpow_def_of_ne_zero q0, mul_div_cancel₀ _ l0, Complex.exp_log (y0 i)]
theorem sph_tend (α : Fin n → ℂ) (h0 : ∀ i, α i ≠ 0) (g : GLv (Fin n) v) :
    Tendsto (fun t => iwasawaSphericalFunction (yt α t) g) (𝓝[>] (0 : ℝ)) (𝓝 (iwasawaSphericalFunction α g)) := by
  unfold iwasawaSphericalFunction
  exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ =>
    ((tendsto_pi_nhds.1 (tendsto_yt_nhdsGT_zero α) i).zpow₀ _ (Or.inl (h0 i))))
theorem psi_tend (α : Fin n → ℂ) (h0 : ∀ i, α i ≠ 0) (a : Fin n → ℤ) (g : GLv (Fin n) v) :
    Tendsto (fun t => Psi v a (yt α t) g) (𝓝[>] (0 : ℝ)) (𝓝 (Psi v a α g)) :=
  tendsto_const_nhds.mul (tendsto_finsetSum _ fun r _ => sph_tend α h0 _)
theorem all_rel (α : Fin n → ℂ) (h0 : ∀ i, α i ≠ 0) (j : ℕ) (g : GLv (Fin n) v) :
    ∑ S ∈ Finset.powersetCard j Finset.univ, Psi v (aS n S) α g =
      MvPolynomial.eval α (MvPolynomial.esymm (Fin n) ℂ j) * Psi v (mu n) α g := by
  have c1 := tendsto_finsetSum (Finset.powersetCard j Finset.univ) fun S _ => psi_tend (v := v) α h0 (aS n S) g
  have c2 := (((MvPolynomial.continuous_eval (MvPolynomial.esymm (Fin n) ℂ j)).tendsto α).comp (tendsto_yt_nhdsGT_zero α)).mul (psi_tend (v := v) α h0 (mu n) g)
  refine tendsto_nhds_unique c1 (Tendsto.congr' ?_ c2)
  filter_upwards [eventually_injective_yt α h0] with t ht
  have y0 : ∀ i, yt α t i ≠ 0 := fun i => mul_ne_zero (h0 i) (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  obtain ⟨z, hz⟩ := ex_z (v := v) (yt α t) y0
  have := gen_rel (v := v) (z := z) (hz ▸ ht) j g
  rw [hz] at this
  exact this.symm
theorem sum_Op_sv_eq_esymm_smul (j : ℕ) : ∑ S ∈ Finset.powersetCard j Finset.univ, Op (RP v z) (aS n S) (sv v z) =
    MvPolynomial.eval (SimpleTraceFormula.Iw.al v z) (MvPolynomial.esymm (Fin n) ℂ j) • Op (RP v z) (mu n) (sv v z) := by
  refine principalSeries_ext_eval fun g => ?_
  have := all_rel (v := v) (SimpleTraceFormula.Iw.al v z) al0 j g
  simp only [map_sum, map_smul, Op_ev, smul_eq_mul]
  exact this
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open MvPolynomial Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev gi (i : Fin N) : Multiplicative (Fin N → ℤ) := .ofAdd (Pi.single i 1)
theorem gi_prod (a : Multiplicative (Fin N → ℤ)) : a = ∏ i, gi i ^ (a.toAdd i) := by
  simp only [gi, ← ofAdd_zsmul, ← ofAdd_sum]
  have : ∑ i, (a.toAdd i) • (Pi.single i 1 : Fin N → ℤ) = a.toAdd := by
    ext j; simp [Pi.single_apply]
  rw [this]; rfl
section nil
variable {y : V}
theorem pow_apply_eq_zero_of_le {A : End ℂ V} {m p : ℕ} (h : m ≤ p) (hA : (A ^ m) y = 0) : (A ^ p) y = 0 := by
  rw [show p = (p - m) + m by omega, pow_add, Module.End.mul_apply, hA, map_zero]
theorem add_pow_apply_eq_zero_of_commute₂ {A B : End ℂ V} (cm : Commute A B) {m m' : ℕ} (hA : (A ^ m) y = 0) (hB : (B ^ m') y = 0) :
    ((A + B) ^ (m + m')) y = 0 := by
  rw [cm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p ≤ m + m' := by simpa [Nat.lt_succ_iff] using hp
  have key : (A ^ p * B ^ (m + m' - p)) y = 0 := by
    rcases Nat.lt_or_ge p m with l | l
    · rw [Module.End.mul_apply, pow_apply_eq_zero_of_le (by omega) hB, map_zero]
    · rw [(cm.pow_pow p _).eq, Module.End.mul_apply, pow_apply_eq_zero_of_le l hA, map_zero]
  rw [← (Nat.cast_commute _ _).eq, Module.End.mul_apply, key, map_zero]
variable {C D : End ℂ V} {c d : ℂ}
theorem nil_mul (cm : Commute C D) (h1 : ∃ m : ℕ, ((C - c • (1 : End ℂ V)) ^ m) y = 0) (h2 : ∃ m : ℕ, ((D - d • (1 : End ℂ V)) ^ m) y = 0) :
    ∃ m : ℕ, ((C * D - (c * d) • (1 : End ℂ V)) ^ m) y = 0 := by
  obtain ⟨m, a⟩ := h1
  obtain ⟨m', b⟩ := h2
  have c1 : Commute (C - c • (1 : End ℂ V)) D := cm.sub_left ((Commute.one_left D).smul_left c)
  have c2 : Commute D (D - d • (1 : End ℂ V)) := (Commute.refl D).sub_right ((Commute.one_right D).smul_right d)
  have c3 : Commute (C - c • (1 : End ℂ V)) (D - d • (1 : End ℂ V)) := c1.sub_right ((Commute.one_right _).smul_right d)
  refine ⟨m + m', ?_⟩
  have e : C * D - (c * d) • (1 : End ℂ V) = (C - c • (1 : End ℂ V)) * D + c • (D - d • (1 : End ℂ V)) := by
    simp only [sub_mul, smul_sub, smul_mul_assoc, one_mul, smul_smul]; abel
  rw [e]
  refine add_pow_apply_eq_zero_of_commute₂ ((c3.mul_left ?_ ).smul_right c) ?_ ?_
  · exact c2
  · rw [c1.mul_pow, (c1.pow_pow m m).eq, Module.End.mul_apply, a, map_zero]
  · rw [smul_pow, LinearMap.smul_apply, b, smul_zero]
theorem nil_inv (h : C * D = 1) (h' : D * C = 1) (c0 : c ≠ 0) (h1 : ∃ m : ℕ, ((C - c • (1 : End ℂ V)) ^ m) y = 0) :
    ∃ m : ℕ, ((D - c⁻¹ • (1 : End ℂ V)) ^ m) y = 0 := by
  obtain ⟨m, a⟩ := h1
  have cm : Commute C D := by
    show C * D = D * C
    rw [h, h']
  have c1 : Commute D (C - c • (1 : End ℂ V)) := cm.symm.sub_right ((Commute.one_right D).smul_right c)
  refine ⟨m, ?_⟩
  have e : D - c⁻¹ • (1 : End ℂ V) = (-c⁻¹) • (D * (C - c • (1 : End ℂ V))) := by
    rw [mul_sub, h', mul_smul_comm, mul_one, smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ c0, neg_smul, neg_smul, one_smul]
    abel
  rw [e, smul_pow, c1.mul_pow, LinearMap.smul_apply, Module.End.mul_apply, a, map_zero, smul_zero]
end nil
section T
variable (T : Multiplicative (Fin N → ℤ) →* End ℂ V) (φ : Pn N →ₐ[ℂ] End ℂ V) (hφ : ∀ i, φ (X i) = T (gi i))
include hφ
theorem exists_polynomial_eq_torusOperator {ε : ℂ} (ε0 : ε ≠ 0) (hN : φ (∏ l, X l) = ε • 1) (a) : ∃ Q : Pn N, T a = φ Q := by
  classical
  have pC : φ (C ε⁻¹) = ε⁻¹ • 1 := by
    rw [show (C ε⁻¹ : Pn N) = algebraMap ℂ _ ε⁻¹ from rfl, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  let S : Subgroup (Multiplicative (Fin N → ℤ)) :=
    { carrier := {a | (∃ Q : Pn N, T a = φ Q) ∧ ∃ Q : Pn N, T a⁻¹ = φ Q}
      one_mem' := ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
      mul_mem' := fun {a b} ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ =>
        ⟨⟨p * q, by rw [T.map_mul, hp, hq, map_mul]⟩, ⟨p' * q', by rw [mul_inv, T.map_mul, hp', hq', map_mul]⟩⟩
      inv_mem' := fun {a} ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ => ⟨⟨p', hp'⟩, ⟨p, by rw [inv_inv, hp]⟩⟩ }
  have gm : ∀ i, gi i ∈ S := fun i => by
    refine ⟨⟨X i, (hφ i).symm⟩, ⟨C ε⁻¹ * ∏ l ∈ Finset.univ.erase i, X l, ?_⟩⟩
    have e : φ (X i) * φ (C ε⁻¹ * ∏ l ∈ Finset.univ.erase i, X l) = 1 := by
      have : X i * (C ε⁻¹ * ∏ l ∈ Finset.univ.erase i, X l) = C ε⁻¹ * ∏ l, (X l : Pn N) := by
        rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [← map_mul, this, map_mul, pC, hN, smul_mul_smul_comm, one_mul, inv_mul_cancel₀ ε0, one_smul]
    calc T (gi i)⁻¹ = T (gi i)⁻¹ * (φ (X i) * φ (C ε⁻¹ * ∏ l ∈ Finset.univ.erase i, X l)) := by rw [e, mul_one]
      _ = (T (gi i)⁻¹ * T (gi i)) * φ (C ε⁻¹ * ∏ l ∈ Finset.univ.erase i, X l) := by rw [hφ, mul_assoc]
      _ = _ := by rw [← T.map_mul, inv_mul_cancel, T.map_one, one_mul]
  have : a ∈ S := by
    rw [gi_prod a]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (gm i) _
  exact this.1
theorem T_comm (a) (Q : Pn N) : Commute (T a) (φ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Pn N) = algebraMap ℂ _ c from rfl, AlgHom.commutes]
    exact Algebra.commutes _ _ |>.symm
  | add p q x y => rw [map_add]; exact x.add_right y
  | mul_X p i x =>
    rw [map_mul, hφ]
    exact x.mul_right (by show T _ * T _ = T _ * T _; rw [← T.map_mul, ← T.map_mul, mul_comm])
theorem esc {v0 : V} (hsp : Submodule.span ℂ (Set.range fun a => T a v0) = ⊤) {Q : Pn N} {c : ℂ} (hQ : φ Q v0 = c • v0) :
    φ Q = c • 1 := LinearMap.ext fun u => by
  have : u ∈ Submodule.span ℂ (Set.range fun a => T a v0) := hsp ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    rw [← Module.End.mul_apply, ← (T_comm T φ hφ a Q).eq, Module.End.mul_apply, hQ, map_smul]
    rfl
  | zero => simp
  | add x y _ _ p q => simp [p, q]
  | smul r x _ p =>
    rw [map_smul, p]
    simp only [LinearMap.smul_apply, Module.End.one_apply]
    exact smul_comm _ _ _
theorem exists_torusOperator_sub_pow_apply_eq_zero [FiniteDimensional ℂ V] {α : Fin N → ℂ} (h0 : ∀ i, α i ≠ 0) {y : V} (hy : y ∈ JointGeneralisedEigenspace₃ φ α) (a : Multiplicative (Fin N → ℤ)) :
    ∃ m : ℕ, ((T a - psi α h0 a • (1 : End ℂ V)) ^ m) y = 0 := by
  let S : Subgroup (Multiplicative (Fin N → ℤ)) :=
    { carrier := {a | ∃ m : ℕ, ((T a - psi α h0 a • (1 : End ℂ V)) ^ m) y = 0}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := fun {a b} p q => by
        have := nil_mul (show Commute (T a) (T b) by show T _ * T _ = T _ * T _; rw [← T.map_mul, ← T.map_mul, mul_comm]) p q
        rwa [← T.map_mul, ← (psi α h0).map_mul] at this
      inv_mem' := fun {a} p => by
        have m1 : psi α h0 a * psi α h0 a⁻¹ = 1 := by rw [← (psi α h0).map_mul, mul_inv_cancel, (psi α h0).map_one]
        have := nil_inv (D := T a⁻¹) (by rw [← T.map_mul, mul_inv_cancel, T.map_one])
          (by rw [← T.map_mul, inv_mul_cancel, T.map_one]) (left_ne_zero_of_mul_eq_one m1) p
        rwa [← eq_inv_of_mul_eq_one_right m1] at this }
  have gm : ∀ i, gi i ∈ S := fun i => by
    obtain ⟨m, hm⟩ := (mem_Ge φ α).1 hy i
    refine ⟨m, ?_⟩
    rw [← hφ, psi_single]
    exact hm
  have : a ∈ S := by
    rw [gi_prod a]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (gm i) _
  exact this
theorem Ge_of [FiniteDimensional ℂ V] {α : Fin N → ℂ} (h0 : ∀ i, α i ≠ 0) {y : V}
    (hy : ∀ a, StrictAnti a → ∃ m : ℕ, ((T (.ofAdd a) - psi α h0 (.ofAdd a) • (1 : End ℂ V)) ^ m) y = 0) : y ∈ JointGeneralisedEigenspace₃ φ α := by
  refine (mem_Ge φ α).2 fun i => ?_
  let a0 : Fin N → ℤ := fun p => -2 * (p : ℕ)
  have s0 : StrictAnti a0 := fun p q h => by
    have : (p : ℕ) < q := h
    simp only [a0]; omega
  have s1 : StrictAnti (a0 + Pi.single i 1) := fun p q h => by
    have : (p : ℕ) < q := h
    have e : ∀ r : Fin N, (Pi.single i 1 : Fin N → ℤ) r = if r = i then 1 else 0 := fun r => by simp [Pi.single_apply]
    simp only [Pi.add_apply, e, a0]
    split_ifs <;> omega
  have m1 : psi α h0 (.ofAdd a0) * psi α h0 (.ofAdd a0)⁻¹ = 1 := by rw [← (psi α h0).map_mul, mul_inv_cancel, (psi α h0).map_one]
  have i0 := nil_inv (D := T (.ofAdd a0)⁻¹) (by rw [← T.map_mul, mul_inv_cancel, T.map_one])
    (by rw [← T.map_mul, inv_mul_cancel, T.map_one]) (left_ne_zero_of_mul_eq_one m1) (hy a0 s0)
  have r := nil_mul (show Commute (T (.ofAdd (a0 + Pi.single i 1))) (T (.ofAdd a0)⁻¹) by
    show T _ * T _ = T _ * T _; rw [← T.map_mul, ← T.map_mul, mul_comm]) (hy _ s1) i0
  have e1 : (Multiplicative.ofAdd (a0 + Pi.single i 1)) * (Multiplicative.ofAdd a0)⁻¹ = gi i := by
    show Multiplicative.ofAdd (a0 + Pi.single i 1 + -a0) = Multiplicative.ofAdd _
    congr 1; abel
  rw [← eq_inv_of_mul_eq_one_right m1, ← T.map_mul, ← (psi α h0).map_mul, e1, psi_single, ← hφ] at r
  exact r
omit hφ in
theorem hkp (k : End ℂ V) (hkT : ∀ a, StrictAnti a → k * T (.ofAdd a) = T (.ofAdd fun p => -a p.rev) * k) (i : Fin N) :
    T (gi i) * k * T (gi i.rev) = k := by
  let a0 : Fin N → ℤ := fun p => -2 * (p : ℕ)
  have s0 : StrictAnti a0 := fun p q h => by
    have : (p : ℕ) < q := h
    simp only [a0]; omega
  have s1 : StrictAnti (a0 + Pi.single i.rev 1) := fun p q h => by
    have : (p : ℕ) < q := h
    have e : ∀ r : Fin N, (Pi.single i.rev 1 : Fin N → ℤ) r = if r = i.rev then 1 else 0 := fun r => by simp [Pi.single_apply]
    simp only [Pi.add_apply, e, a0]
    split_ifs <;> omega
  have e1 := hkT _ s1
  have e0 := hkT _ s0
  have eq1 : (Multiplicative.ofAdd (a0 + Pi.single i.rev 1)) = .ofAdd a0 * gi i.rev := rfl
  have eq2 : (Multiplicative.ofAdd fun p => -(a0 + (Pi.single i.rev 1 : Fin N → ℤ)) p.rev) = (.ofAdd fun p => -a0 p.rev) * (gi i)⁻¹ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd ((fun p => -a0 p.rev) + -(Pi.single i 1 : Fin N → ℤ))
    congr 1
    ext p
    have : (Pi.single i.rev 1 : Fin N → ℤ) p.rev = (Pi.single i 1 : Fin N → ℤ) p := by
      simp only [Pi.single_apply, Fin.rev_inj]
    simp only [Pi.add_apply, Pi.neg_apply, this]; ring
  rw [eq1, eq2, T.map_mul, T.map_mul, ← mul_assoc, e0, mul_assoc, mul_assoc] at e1
  have u : T (.ofAdd fun p => -a0 p.rev)⁻¹ * T (.ofAdd fun p => -a0 p.rev) = 1 := by
    rw [← T.map_mul, inv_mul_cancel, T.map_one]
  have e2 : k * T (gi i.rev) = T (gi i)⁻¹ * k := by
    have := congrArg (fun q => T (.ofAdd fun p => -a0 p.rev)⁻¹ * q) e1
    simpa only [← mul_assoc, u, one_mul] using this
  rw [mul_assoc, e2, ← mul_assoc, ← T.map_mul, mul_inv_cancel, T.map_one, one_mul]
end T
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter Module
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {a : Fin n → ℤ}
theorem iwahori_doubleCoset_mul_mul {i j t : GLv (Fin n) v} (hi : i ∈ IwahoriSubgroupGL₂ v n) (hj : j ∈ IwahoriSubgroupGL₂ v n) : UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) (i * t * j) = UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) t := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u * i, mul_mem hu hi, ?_⟩
    rw [← mul_assoc, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hj, mul_assoc]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u * i⁻¹, mul_mem hu (inv_mem hi), ?_⟩
    rw [show u * i⁻¹ * (i * t * j) = u * t * j by group, QuotientGroup.mk_mul_of_mem _ hj]
theorem iwahoriHecke_mul_mul {i j t : GLv (Fin n) v} (hi : i ∈ IwahoriSubgroupGL₂ v n) (hj : j ∈ IwahoriSubgroupGL₂ v n) (ρ : Rp (GLv (Fin n) v)) (y : ρ.Y) :
    UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (i * t * j) y = UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) t y := by
  rw [UnitaryBaseChange.hk, UnitaryBaseChange.hk, iwahori_doubleCoset_mul_mul hi hj]
section K
variable {θ : GLv (Fin n) v → GLv (Fin n) v} (hI : ∀ g ∈ IwahoriSubgroupGL₂ v n, θ g ∈ IwahoriSubgroupGL₂ v n) (hm : ∀ g h, θ (g * h) = θ g * θ h) (hθ : ∀ g, θ (θ g) = g)
  {ρ : Rp (GLv (Fin n) v)} {k : End ℂ ρ.Y} (hk : ∀ g, k * ρ.π g = ρ.π (θ g) * k)
include hI hm hθ
def fb (θ : GLv (Fin n) v → GLv (Fin n) v) (c : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n) : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n := ((θ c.out : GLv (Fin n) v) : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n)
theorem cosetMap_mk₂ (g : GLv (Fin n) v) : fb θ (g : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n) = (θ g : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n) := by
  obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (IwahoriSubgroupGL₂ v n) g
  rw [fb, hi, hm]
  exact QuotientGroup.mk_mul_of_mem _ (hI _ i.2)
theorem bijOn_fb_dc (t : GLv (Fin n) v) : Set.BijOn (fb θ) (UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) t) (UnitaryTraceComparison.dc (IwahoriSubgroupGL₂ v n) (θ t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨θ u, hI _ hu, ?_⟩
    rw [cosetMap_mk₂ hI hm hθ, hm]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ e
    rw [cosetMap_mk₂ hI hm hθ, cosetMap_mk₂ hI hm hθ] at e
    have e' := QuotientGroup.eq.1 e
    have := hI _ e'
    have s : θ ((θ (u * t))⁻¹ * θ (u' * t)) = (u * t)⁻¹ * (u' * t) := by
      have i1 : θ (θ (u * t))⁻¹ = (u * t)⁻¹ := by
        have : θ (θ (u * t))⁻¹ * (u * t) = 1 := by
          have z : θ 1 = 1 := by
            have := hm 1 1; rw [mul_one] at this
            exact mul_left_cancel (a := θ 1) (by rw [← this, mul_one])
          conv_lhs => enter [2]; rw [← hθ (u * t)]
          rw [← hm, inv_mul_cancel, z]
        exact eq_inv_of_mul_eq_one_left this
      rw [hm, i1, hθ]
    rw [s] at this
    exact QuotientGroup.eq.2 this
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨((θ u * t : GLv (Fin n) v) : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n), ⟨θ u, hI _ hu, rfl⟩, ?_⟩
    rw [cosetMap_mk₂ hI hm hθ, hm, hθ]
include hk
theorem k_fix {y : ρ.Y} (hy : ∀ g ∈ IwahoriSubgroupGL₂ v n, ρ.π g y = y) : ∀ g ∈ IwahoriSubgroupGL₂ v n, ρ.π g (k y) = k y := fun g hg => by
  have := LinearMap.congr_fun (hk (θ g)) y
  simp only [Module.End.mul_apply, hθ, hy _ (hI g hg)] at this
  exact this.symm
theorem twistedIntertwiner_iwahoriHecke (ha : Antitone a) {y : ρ.Y} (hy : ∀ g ∈ IwahoriSubgroupGL₂ v n, ρ.π g y = y) :
    k (UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y) = UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (θ (tG v a)) (k y) := by
  have f := finite_iwahori_doubleCoset_of_antitone ha (iwahoriCosetRepresentatives_spec (v := v) a)
  have e := AddMonoidHom.map_finsum_mem (fun c : GLv (Fin n) v ⧸ IwahoriSubgroupGL₂ v n => ρ.π c.out y) k.toAddMonoidHom f
  refine e.trans ?_
  refine finsum_mem_eq_of_bijOn _ (bijOn_fb_dc hI hm hθ _) fun c _ => ?_
  have := LinearMap.congr_fun (hk c.out) y
  simp only [Module.End.mul_apply] at this
  show k (ρ.π c.out y) = ρ.π ((fb θ c).out) (k y)
  rw [this, fb, out_act _ ρ (k_fix hI hm hθ hk hy)]
end K
theorem qr_rev (a : Fin n → ℤ) : qr v (fun p => -a p.rev) = qr v a := by
  rw [qr, qr]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.2
  simp only [Fin.revPerm_apply, Fin.rev_rev, rhoB, Fin.val_rev]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring
theorem rev_anti (ha : StrictAnti a) : StrictAnti fun p : Fin n => -a p.rev := fun p q h =>
  neg_lt_neg (ha (Fin.rev_lt_rev.2 h))
variable {ρ : Rp (GLv (Fin n) v)} {hs : Smooth ρ.π} [FiniteDimensional ℂ (IwahoriFixedSpace ρ)] {T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ)}
theorem iwahoriHecke_eq_smul_torusOperator (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) (ha : Antitone a) (y : IwahoriFixedSpace ρ) :
    UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) (tG v a) y.1 = qr v a • (T (.ofAdd a) y).1 := by
  rw [hecke_tG_eq_smul_UU hs ha (iwahoriCosetRepresentatives_spec a), hT a ha, LinearMap.smul_apply, Submodule.coe_smul, smul_smul, sq]
theorem mul_heckeOperator_eq_neg_rev_mul {θ : GLv (Fin n) v → GLv (Fin n) v} (hI : ∀ g ∈ IwahoriSubgroupGL₂ v n, θ g ∈ IwahoriSubgroupGL₂ v n) (hm : ∀ g h, θ (g * h) = θ g * θ h) (hθ : ∀ g, θ (θ g) = g)
    (ht : ∀ a : Fin n → ℤ, StrictAnti a → ∃ i ∈ IwahoriSubgroupGL₂ v n, ∃ j ∈ IwahoriSubgroupGL₂ v n, θ (tμ n v a) = i * tμ n v (fun p => -a p.rev) * j)
    {k : End ℂ ρ.Y} (hk : ∀ g, k * ρ.π g = ρ.π (θ g) * k) (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ)
    (k' : End ℂ (IwahoriFixedSpace ρ)) (hk' : ∀ y : IwahoriFixedSpace ρ, (k' y).1 = k y.1) (ha : StrictAnti a) :
    k' * T (.ofAdd a) = T (.ofAdd fun p => -a p.rev) * k' := LinearMap.ext fun y => Subtype.ext (by
  obtain ⟨i, hi, j, hj, e⟩ := ht a ha
  have tt : ∀ b : Fin n → ℤ, tμ n v b = tG v b := fun _ => Units.ext rfl
  rw [tt, tt] at e
  have h1 := iwahoriHecke_eq_smul_torusOperator hT ha.antitone y
  have h2 := iwahoriHecke_eq_smul_torusOperator hT (rev_anti ha).antitone (k' y)
  have h3 := twistedIntertwiner_iwahoriHecke hI hm hθ hk ha.antitone (y := y.1) y.2
  rw [h1, map_smul, e, iwahoriHecke_mul_mul hi hj, ← hk' y, h2, qr_rev, ← hk'] at h3
  exact smul_right_injective _ (qr_ne (v := v) a) h3)
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
open NumberField Matrix Filter Module
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw LocalHarmonicAnalysis.Sph
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryBaseChange.IwahoriSphericalGeneralLinear
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem wt_eq (α : Fin (2 * n + 1) → ℂ) (h0 : ∀ i, α i ≠ 0) (a : Fin (2 * n + 1) → ℤ) :
    UnitaryBaseChange.SphericalGeneralLinearTransfer.wt v n α a = qr v a * psi α h0 (.ofAdd a) := by
  have ps : ∀ f : Fin (2 * n + 1) → ℂ, (qv v : ℂ) ^ (∑ i, f i) = ∏ i, (qv v : ℂ) ^ f i := fun f => by
    simp only [Complex.cpow_def_of_ne_zero q0, Finset.mul_sum, Complex.exp_sum]
  show ∏ i, _ = (qv v : ℂ) ^ _ * ∏ i, α i ^ a i
  rw [ps, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_zpow, mul_comm]
  congr 1
  rw [← _root_.zpow_mul, ← Complex.cpow_intCast]
  congr 1
  simp only [rhoB]
  push_cast
  ring
theorem K_line {z : Fin n → ℂ} (f : (RP v z).Y) (hf : ∀ k ∈ IntegralGLSubgroup v (Fin n), (RP v z).π k f = f) : ∃ c : ℂ, f = c • sv v z := by
  refine ⟨principalSeriesEvaluation 1 f, principalSeries_ext_eval fun g => ?_⟩
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  have hb : u * tμ n v μ ∈ weightParabolicGL v (mu n) :=
    mul_mem (rad_le_par (mem_N.2 hu)) (by
      have e : tμ n v μ = tG v μ := Units.ext rfl
      rw [e]; exact tG_mem_levGL.1)
  have e1 : f.1 (u * tμ n v μ * k) = ch z (u * tμ n v μ) • f.1 k := (mem_principalSeries.1 f.2).2 _ hb k
  have e2 : principalSeriesEvaluation k f = principalSeriesEvaluation 1 f := by
    have := eval_principalSeries_action (1 : GLv (Fin n) v) k f
    rw [hf k hk, one_mul] at this
    exact this.symm
  have e3 : principalSeriesEvaluation (u * tμ n v μ * k) f = ch z (u * tμ n v μ) * principalSeriesEvaluation k f := by
    show ε (f.1 _) = _ * ε (f.1 k)
    rw [e1, map_smul, smul_eq_mul]
  rw [e3, e2, map_smul, evg_sv_eq_sphF, spherical_borel_mul hb, iwasawaSphericalFunction_of_integral hk, mul_one, smul_eq_mul, mul_comm]
theorem Op_iso {ρ ρ' : Rp (GLv (Fin n) v)} (e : ρ.Y ≃ₗ[ℂ] ρ'.Y) (he : ∀ g y, e (ρ.π g y) = ρ'.π g (e y)) (a : Fin n → ℤ) (y : ρ.Y) :
    e (Op ρ a y) = Op ρ' a (e y) := by
  simp only [Op, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, he]
theorem rel_ρ {ρ : Rp (GLv (Fin n) v)} {z : Fin n → ℂ} (e : ρ.Y ≃ₗ[ℂ] (RP v z).Y) (he : ∀ g y, e (ρ.π g y) = (RP v z).π g (e y))
    {w : ρ.Y} (hw : ∀ k ∈ IntegralGLSubgroup v (Fin n), ρ.π k w = w) (j : ℕ) :
    ∑ S ∈ Finset.powersetCard j Finset.univ, Op ρ (aS n S) w =
      MvPolynomial.eval (SimpleTraceFormula.Iw.al v z) (MvPolynomial.esymm (Fin n) ℂ j) • Op ρ (mu n) w := by
  obtain ⟨c, hc⟩ := K_line (e w) fun k hk => by rw [← he, hw k hk]
  apply e.injective
  simp only [map_sum, map_smul, Op_iso e he, hc]
  rw [smul_comm, ← sum_Op_sv_eq_esymm_smul, Finset.smul_sum]
theorem sym_v0 {ρ : Rp (GLv (Fin n) v)} {hs : Smooth ρ.π} [FiniteDimensional ℂ (IwahoriFixedSpace ρ)] {T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ)}
    (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) {φ : Pn n →ₐ[ℂ] End ℂ (IwahoriFixedSpace ρ)} (hφ : ∀ i, φ (MvPolynomial.X i) = T (gi i))
    (v0 : IwahoriFixedSpace ρ) (j : ℕ) {c : ℂ}
    (h : ∑ S ∈ Finset.powersetCard j Finset.univ, Op ρ (aS n S) v0.1 = c • Op ρ (mu n) v0.1) :
    φ (MvPolynomial.esymm (Fin n) ℂ j) v0 = c • v0 := by
  classical
  have mS : ∀ S : Finset (Fin n), φ (∏ i ∈ S, MvPolynomial.X i) = T (.ofAdd fun i => if i ∈ S then 1 else 0) := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, map_one, Finset.notMem_empty, if_false]
      exact T.map_one.symm
    | insert b S hb ih =>
      rw [Finset.prod_insert hb, map_mul, ih, hφ, ← T.map_mul]
      congr 1
      show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
      congr 1
      ext i
      by_cases e : i = b
      · subst e; simp [hb]
      · simp [e, Pi.single_apply]
  have aT : ∀ S : Finset (Fin n), T (.ofAdd (aS n S)) = T (.ofAdd (mu n)) * φ (∏ i ∈ S, MvPolynomial.X i) := fun S => by
    have : aS n S = mu n + fun i => (if i ∈ S then (1 : ℤ) else 0) := funext fun i => by
      simp only [aS, Pi.add_apply]; ring
    rw [mS, this]
    exact T.map_mul _ _
  have inj : Function.Injective (T (.ofAdd (mu n))) := fun x y e => by
    have := congrArg (T (.ofAdd (mu n))⁻¹) e
    simpa only [← Module.End.mul_apply, ← T.map_mul, inv_mul_cancel, T.map_one, Module.End.one_apply] using this
  apply inj
  refine Subtype.ext ?_
  have e1 : T (.ofAdd (mu n)) (φ (MvPolynomial.esymm (Fin n) ℂ j) v0) = ∑ S ∈ Finset.powersetCard j Finset.univ, T (.ofAdd (aS n S)) v0 := by
    simp only [aT, MvPolynomial.esymm, map_sum, LinearMap.sum_apply, Module.End.mul_apply]
  rw [e1, Submodule.coe_sum, map_smul, Submodule.coe_smul]
  simp only [T_op hT (aS_anti _), T_op hT mu_anti]
  exact h
theorem fd_eq {ρ : Rp (GLv (Fin n) v)} {z : Fin n → ℂ} (e : ρ.Y ≃ₗ[ℂ] (RP v z).Y) (he : ∀ g y, e (ρ.π g y) = (RP v z).π g (e y)) :
    finrank ℂ (IwahoriFixedSpace ρ) = n.factorial := by
  have m : (IwahoriFixedSpace ρ).map (e : ρ.Y →ₗ[ℂ] (RP v z).Y) = IwahoriFixedSpace (RP v z) := by
    ext f
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact fun q hq => by
        show (RP v z).π q (e y) = e y
        rw [← he, hy q hq]
    · intro hf
      refine ⟨e.symm f, fun q hq => e.injective ?_, e.apply_symm_apply f⟩
      rw [he, e.apply_symm_apply]
      exact hf q hq
  rw [LinearEquiv.finrank_eq (e.submoduleMap (IwahoriFixedSpace ρ))]
  show finrank ℂ ((IwahoriFixedSpace ρ).map (e : ρ.Y →ₗ[ℂ] (RP v z).Y)) = _
  rw [m]; exact dz
section gen
variable {ρ : Rp (GLv (Fin n) v)} {hs : Smooth ρ.π} [FiniteDimensional ℂ (IwahoriFixedSpace ρ)] {T : Multiplicative (Fin n → ℤ) →* End ℂ (IwahoriFixedSpace ρ)}
theorem iterate_iwahoriHecke_sub_smul (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ) {a : Fin n → ℤ} (ha : Antitone a) {t i j : GLv (Fin n) v}
    (hi : i ∈ IwahoriSubgroupGL₂ v n) (hj : j ∈ IwahoriSubgroupGL₂ v n) (e : t = i * tμ n v a * j) (c p : ℂ) (hc : c = qr v a * p) (m : ℕ) (y : IwahoriFixedSpace ρ) :
    (fun y => UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) t y - c • y)^[m] y.1 = (((qr v a • (T (.ofAdd a) - p • (1 : End ℂ (IwahoriFixedSpace ρ)))) ^ m) y).1 := by
  have tt : tμ n v a = tG v a := Units.ext rfl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    set u := ((qr v a • (T (.ofAdd a) - p • (1 : End ℂ (IwahoriFixedSpace ρ)))) ^ m) y
    show UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v n) t u.1 - c • u.1 = _
    rw [e, tt, iwahoriHecke_mul_mul hi hj, iwahoriHecke_eq_smul_torusOperator hT ha, hc]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, smul_sub, Submodule.coe_sub, Submodule.coe_smul, smul_smul]
end gen
theorem gen_eq {ρ : Rp (GLv (Fin (2 * n + 1)) v)} {hs : Smooth ρ.π} [FiniteDimensional ℂ (IwahoriFixedSpace ρ)]
    {T : Multiplicative (Fin (2 * n + 1) → ℤ) →* End ℂ (IwahoriFixedSpace ρ)} (hT : ∀ μ, Antitone μ → T (.ofAdd μ) = qr v μ • SimpleTraceFormula.Iw.IwahoriHeckeOperator₃ hs μ)
    {φ : Pn (2 * n + 1) →ₐ[ℂ] End ℂ (IwahoriFixedSpace ρ)} (hφ : ∀ i, φ (MvPolynomial.X i) = T (gi i)) {α : Fin (2 * n + 1) → ℂ} (h0 : ∀ i, α i ≠ 0)
    {X : Type} {Λ : Set X} {t : X → GLv (Fin (2 * n + 1)) v} {χ : X → ℂ} (cov : UnitaryBaseChange.SphericalGeneralLinearTransfer.Cov v n Λ t χ α) :
    UnitaryBaseChange.gen ρ (AutomorphicRepresentationsGL.Iw v _) Λ t χ = (JointGeneralisedEigenspace₃ φ α).map (IwahoriFixedSpace ρ).subtype := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro y ⟨hy, hx⟩
    have y' : y ∈ IwahoriFixedSpace ρ := fun q hq => hy ⟨q, hq⟩
    refine ⟨⟨y, y'⟩, Ge_of T φ hφ h0 fun a ha => ?_, rfl⟩
    obtain ⟨x, hxΛ, ⟨i, hi, j, hj, e⟩, hχ⟩ := cov.2 a ha
    obtain ⟨m, hm⟩ := hx x hxΛ
    rw [show y = (⟨y, y'⟩ : IwahoriFixedSpace ρ).1 from rfl, iterate_iwahoriHecke_sub_smul hT ha.antitone hi hj e _ (psi α h0 (.ofAdd a)) (hχ.trans (wt_eq α h0 a))] at hm
    refine ⟨m, ?_⟩
    have z : ((qr v a • (T (.ofAdd a) - psi α h0 (.ofAdd a) • (1 : End ℂ (IwahoriFixedSpace ρ)))) ^ m) ⟨y, y'⟩ = 0 := Subtype.ext hm
    rw [smul_pow, LinearMap.smul_apply] at z
    exact (smul_eq_zero.1 z).resolve_left (pow_ne_zero _ (qr_ne a))
  · rintro _ ⟨y, hy, rfl⟩
    refine Submodule.subset_span ⟨fun q => y.2 q.1 q.2, fun x hx => ?_⟩
    obtain ⟨a, ha, ⟨i, hi, j, hj, e⟩, hχ⟩ := cov.1 x hx
    obtain ⟨m, hm⟩ := exists_torusOperator_sub_pow_apply_eq_zero T φ hφ h0 hy (.ofAdd a)
    refine ⟨m, ?_⟩
    show (fun y => UnitaryBaseChange.hk ρ (IwahoriSubgroupGL₂ v _) (t x) y - χ x • y)^[m] y.1 = 0
    rw [iterate_iwahoriHecke_sub_smul hT ha.antitone hi hj e _ (psi α h0 (.ofAdd a)) (hχ.trans (wt_eq α h0 a)), smul_pow, LinearMap.smul_apply, hm, smul_zero]
    rfl
theorem tau_iff (w : Equiv.Perm (Fin n)) : tau w = w ↔ ∀ i, w i.rev = (w i).rev :=
  ⟨fun h i => by
    have := congrArg (fun q : Equiv.Perm (Fin n) => (q i).rev) h
    simpa [tau_apply] using this,
   fun h => Equiv.ext fun i => by rw [tau_apply, h, Fin.rev_rev]⟩
theorem esN (N : ℕ) : MvPolynomial.esymm (Fin N) ℂ N = ∏ l, MvPolynomial.X l := by
  have := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [Finset.card_univ, Fintype.card_fin] at this
  simp [MvPolynomial.esymm, this]
theorem gl2 : UnitaryBaseChange.SphericalGeneralLinearTransfer.GL2 := by
  intro F _ _ v n ρ X Λ t χ α g cov hM u h1 θ k η hI hm hθ ht hk hK
  obtain ⟨⟨w, w0, hw⟩, z, hsub, hα⟩ := hM
  have hαz : SimpleTraceFormula.Iw.al v z = α := funext fun a => (hα a).symm
  have u' : SimpleTraceFormula.IsUnlinkedParameter (qv v) fun a => (qv v : ℂ) ^ (-z a) := by
    have := u
    rw [← hαz] at this
    exact this
  obtain ⟨e, he⟩ := SimpleTraceFormula.Iw.sub_iso g (irr u') hsub
  have : FiniteDimensional ℂ (IwahoriFixedSpace ρ) := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) I_open
  obtain ⟨T, hT⟩ := ex_T g.1
  obtain ⟨φ, hφ⟩ := ex_phi (fun i : Fin (2 * n + 1) => T (gi i)) fun i j => by
    rw [← T.map_mul, ← T.map_mul, mul_comm (gi i)]
  have h0 : ∀ i, α i ≠ 0 := fun i e => by have := h1 i; simp [e] at this
  let v0 : IwahoriFixedSpace ρ := ⟨w, fun q hq => hw q (I_le hq)⟩
  have v00 : v0 ≠ 0 := fun e => w0 (congrArg Subtype.val e)
  have hsp := cyc g.2 T hT v0 v00 hw
  have hs : ∀ j, φ (MvPolynomial.esymm (Fin (2 * n + 1)) ℂ j) = MvPolynomial.eval α (MvPolynomial.esymm (Fin (2 * n + 1)) ℂ j) • 1 := fun j =>
    esc T φ hφ hsp (sym_v0 hT hφ v0 j (by rw [← hαz]; exact rel_ρ e he hw j))
  have hN : φ (∏ l, MvPolynomial.X l) = (∏ l, α l) • 1 := by
    have := hs (2 * n + 1)
    rw [esN] at this
    rw [this]
    congr 1
    simp [map_prod]
  have hPh := exists_polynomial_eq_torusOperator T φ hφ (Finset.prod_ne_zero_iff.2 fun i _ => h0 i) hN
  have hc : ∀ u : IwahoriFixedSpace ρ, ∃ Q : Pn (2 * n + 1), u = φ Q v0 := fun u => by
    have : u ∈ Submodule.span ℂ (Set.range fun a => T a v0) := hsp ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x h =>
      obtain ⟨a, rfl⟩ := h
      obtain ⟨Q, hQ⟩ := hPh a
      exact ⟨Q, by show T a v0 = _; rw [hQ]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ p q =>
      obtain ⟨P, rfl⟩ := p
      obtain ⟨Q, rfl⟩ := q
      exact ⟨P + Q, by simp⟩
    | smul c x _ p =>
      obtain ⟨P, rfl⟩ := p
      exact ⟨c • P, by simp⟩
  have hkV : ∀ y ∈ IwahoriFixedSpace ρ, k y ∈ IwahoriFixedSpace ρ := fun y hy => k_fix hI hm hθ hk hy
  let k' : End ℂ (IwahoriFixedSpace ρ) := k.restrict hkV
  have hk'' : ∀ i, φ (MvPolynomial.X i) * k' * φ (MvPolynomial.X i.rev) = k' := fun i => by
    rw [hφ, hφ]
    exact hkp T k' (fun a ha => mul_heckeOperator_eq_neg_rev_mul hI hm hθ ht hk hT k' (fun _ => rfl) ha) i
  have hv : k' v0 = η • v0 := Subtype.ext (hK w fun q => hw q.1 q.2)
  obtain ⟨hG, tr⟩ := tg φ α v0 (fd_eq e he) hc hs h1 k' η hk'' hv
  rw [gen_eq hT hφ h0 cov]
  have hmap : ∀ y ∈ (JointGeneralisedEigenspace₃ φ α).map (IwahoriFixedSpace ρ).subtype, k y ∈ (JointGeneralisedEigenspace₃ φ α).map (IwahoriFixedSpace ρ).subtype := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨k' u, hG u hu, rfl⟩
  rw [UnitaryBaseChange.trOn, dif_pos hmap]
  let E := Submodule.equivMapOfInjective (IwahoriFixedSpace ρ).subtype (Submodule.injective_subtype _) (JointGeneralisedEigenspace₃ φ α)
  have key : k.restrict hmap = E.conj (k'.restrict hG) := LinearMap.ext fun y => by
    rw [LinearEquiv.conj_apply_apply]
    obtain ⟨u, rfl⟩ := E.surjective y
    rw [E.symm_apply_apply]
    exact Subtype.ext rfl
  rw [key, LinearMap.trace_conj', tr]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => and_congr_left fun _ => tau_iff w)
end UnitaryBaseChange.IwahoriSphericalGeneralLinear
end
end
section
namespace UnitaryBaseChange
theorem iwahoriSpherical_generalLinear : KHs := SphericalGeneralLinearTransfer.iwahoriSpherical_of_core PartialSumConvexity.core IwahoriSphericalGeneralLinear.gl2
theorem stringCondition_of_inertHeckeMultiplicativity : InertHeckeMultiplicativity → KHs := fun _ => iwahoriSpherical_generalLinear
theorem unl : GenericUnramifiedUnlinked := SphericalGeneralLinearTransfer.unl
end UnitaryBaseChange
end
