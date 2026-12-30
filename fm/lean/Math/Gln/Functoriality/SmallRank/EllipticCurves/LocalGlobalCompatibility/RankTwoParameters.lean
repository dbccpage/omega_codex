import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SteinbergIwahoriVector
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ExactBaseChange
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.SteinbergAndConvergenceLemmas SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {x y : Pt} {s : G}
theorem val_one {b : Prop} {k : Fld} {P : Ideal Zb} {n : ℕ} {θ : G → ℂ} (h : IsSmoothCharacterBounded b k P n θ) : θ 1 = n := by
  obtain ⟨ρ, -, -, rfl⟩ := h
  rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
  show (ρ 1).trace = n
  simp
theorem res_unr (o : Ov x y s) (a : BoundedIrreducibleWeilCharacter x.k x.P) (hI : ∀ g ∈ LocalInertiaGroup y.k y.P, a.1 (s⁻¹ * g * s) = a.1 1) :
    ∀ c ∈ boundedConstituents y.k y.P (restrictConjCharacter y.W s a.1), IsUnramifiedIrreducible c := by
  obtain ⟨n, n0, b⟩ := a.isB (b := True)
  refine ClassFieldsTheory.G.unr_all (o.res LocalCoefficients.wlf.weil b) fun g hg => ?_
  rw [restrictConjCharacter_of_mem ((LocalCoefficients.wlf.weil.le y).1 hg), hI g hg, val_one b]
theorem dim_pos (a : IrrF x) : 0 < (locOf x).dim a := by
  obtain ⟨n, n0, b⟩ := a.1.isB (b := False)
  show 0 < ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
  rw [val_one b]
  simpa using n0
theorem shape {φ : Par x} (h : parameterDim φ = 2) {a : IrrF x × ℝ} (ha : a ∈ φ) (hj : a.1.2 ≠ 0) :
    φ = {a} ∧ a.1.2 = 1 ∧ a.1.1.1 1 = 1 := by
  obtain ⟨n, n0, b⟩ := a.1.1.isB (b := False)
  obtain ⟨φ', rfl⟩ := Multiset.exists_cons_of_mem ha
  have d : (locOf x).dim a.1 = n * (a.1.2 + 1) := by
    show ⌊(a.1.1.1 1).re⌋₊ * (a.1.2 + 1) = _
    rw [val_one b]; simp
  have e : (locOf x).dim a.1 + (φ'.map fun c => (locOf x).dim c.1).sum = 2 := by
    have h' : ((a ::ₘ φ').map fun c => (locOf x).dim c.1).sum = 2 := h
    rwa [Multiset.map_cons, Multiset.sum_cons] at h'
  have z : (φ'.map fun c => (locOf x).dim c.1).sum = 0 ∧ n = 1 ∧ a.1.2 = 1 := by
    rw [d] at e
    have : 2 ≤ n * (a.1.2 + 1) := by nlinarith [Nat.pos_of_ne_zero hj]
    have h2 : n * (a.1.2 + 1) = 2 := by omega
    refine ⟨by omega, ?_⟩
    have : a.1.2 + 1 ≤ 2 := by nlinarith
    have : a.1.2 = 1 := by omega
    rw [this] at h2
    exact ⟨by omega, this⟩
  have e0 : φ' = 0 := by
    by_contra c
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero c
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem (fun c => (locOf x).dim c.1) hu)
    have p := dim_pos u.1
    omega
  subst e0
  exact ⟨rfl, z.2.2, by rw [val_one b, z.2.1]; simp⟩
theorem chP_singleton_eq_mul_seg (y : Pt) (b : BoundedIrreducibleWeilCharacter y.k y.P) (j : ℕ) (t : ℝ) :
    chP y {((b, j), t)} = (b.1 : G → ℂ) * seg y j (t : ℂ) :=
  (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)
theorem st_c (S : SupercuspidalCorrespondenceExists) {y : Pt} (π' : Cusp y.k (Fin 2)) (cc : π'.IsCC (Hecke.one y.k)) (b : BoundedIrreducibleWeilCharacter y.k y.P) (hb : IsUnramifiedIrreducible b)
    (h : Cusp.par y π' = {((b, 1), 0)}) : ∃ (c : ℂ) (ϖ : (TameTaylorWilesSystems.Fv y.v)ˣ) (u : (π'.loc y.v).Y), TameTaylorWilesSystems.Unif ϖ ∧ u ≠ 0 ∧
      u ∈ TameTaylorWilesSystems.Iso (π'.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 ∧
      TameTaylorWilesSystems.hkR (π'.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) u = c • u ∧ c ^ 2 = 1 ∧
      ∀ φ, IsFrob y.k y.P φ → b.1 φ * c = 1 := by
  obtain ⟨a1, -, -, -, -, a6, -⟩ := LocalCoefficients.locF_holds _ 2 π' y.v
  have g : (π'.loc y.v).Good := a1.1
  have := g.2.1
  have R := recX LocalCoefficients.wlf (LocalCoefficients.Det.locP S) y
  have st : IsSt (π'.loc y.v) := ((R.2.1 2 _ two_pos g).1).2 ⟨b, 0, hb, h⟩
  obtain ⟨-, z, q⟩ := st
  obtain ⟨u, u0, iu, hk, hc⟩ := st_U q
  refine ⟨dz z (LocalHarmonicAnalysis.Jac.tG y.v ν2), SymplecticTransfer.unif y.v, u, ?_, u0, iu, hk, ?_, fun φ hφ => ?_⟩
  · exact UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
  · have e : LocalHarmonicAnalysis.Jac.tG y.v (fun _ : Fin 2 => (1 : ℤ)) = GeneralLinearGroup.scalar _ (SymplecticTransfer.unif y.v) :=
      Units.ext (by simp [LocalHarmonicAnalysis.Jac.uniformizerTorus_val])
    have h4 := (congrArg (fun g => (π'.loc y.v).π g u) e).symm.trans hc
    have h5 := smul_left_injective ℂ u0 ((LinearMap.congr_fun (a6 _ cc (SymplecticTransfer.unif y.v)) u).symm.trans h4)
    have h6 : ((Hecke.one y.k).loc y.v (SymplecticTransfer.unif y.v) : ℂ) = 1 := by
      rw [Hecke.loc_apply]; simp [Hecke.one]
    rw [h6] at h5
    rw [SteinbergAndConvergenceLemmas.dz_tG_eq_prod_norm_cpow, ν2] 
    rw [SteinbergAndConvergenceLemmas.dz_tG_eq_prod_norm_cpow] at h5
    simpa [Fin.prod_univ_two, sq] using h5.symm
  · obtain ⟨V, e1, e2, e3⟩ := LocalCoefficients.recUnramifiedTwistSteinberg_of_supercuspidal S y 1 z _ g q
    have hW : φ ∈ y.W := Subgroup.subset_closure hφ
    have d1 : deg y.k y.P φ = 1 := ((LocalCoefficients.wlf.weil.ker y φ hW).2).2 hφ
    have c2 : chP y (Cusp.par y π') = ch V.ρ := (congrArg (chP y) e3).trans (LocalCoefficients.wlf.par.chP y _ V)
    rw [h] at c2
    have c3 : b.1 φ * (nrm y.k y.P (1 / 2) φ + nrm y.k y.P (-1 / 2) φ) =
        nrm y.k y.P (z + 1 / 2) φ + nrm y.k y.P (z - 1 / 2) φ := by
      have := congrFun c2 φ
      rw [chP_singleton_eq_mul_seg, ch, subgroupExtendByZero_of_mem₂ _ hW, e1] at this
      simp [seg, Finset.sum_range_succ, Matrix.trace_fin_two, sub_eq_add_neg, add_comm, neg_div] at this
      rw [show (-1 + 2⁻¹ : ℂ) = -1 / 2 by norm_num, show (-1 + (z + 2⁻¹) : ℂ) = z - 1 / 2 by ring,
        show (2⁻¹ : ℂ) = 1 / 2 by norm_num] at this
      exact this
    have q1 := (LocalCoefficients.wlf.weil.phi y).2.2.1
    have q2 := (LocalCoefficients.wlf.weil.phi y).2.2.2
    have qR : (0 : ℝ) < y.q := by exact_mod_cast (by omega : 0 < y.q)
    have hQ : ((y.q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast qR.ne'
    have n1 : ∀ t : ℂ, nrm y.k y.P t φ = ((y.q : ℝ) : ℂ) ^ t := fun t => by simp [nrm, d1]
    have AB : ((y.q : ℝ) : ℂ) ^ (1 / 2 : ℂ) + ((y.q : ℝ) : ℂ) ^ (-1 / 2 : ℂ) ≠ 0 := by
      have : ((y.q : ℝ) : ℂ) ^ (1 / 2 : ℂ) + ((y.q : ℝ) : ℂ) ^ (-1 / 2 : ℂ) =
          (((y.q : ℝ) ^ (1 / 2 : ℝ) + (y.q : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
        push_cast [Complex.ofReal_cpow qR.le]; rfl
      rw [this]
      exact_mod_cast (add_pos (Real.rpow_pos_of_pos qR _) (Real.rpow_pos_of_pos qR _)).ne'
    simp only [n1] at c3
    rw [sub_eq_add_neg z, Complex.cpow_add _ _ hQ, Complex.cpow_add _ _ hQ, show (-(1 / 2) : ℂ) = -1 / 2 by ring,
      ← mul_add] at c3
    have bq : b.1 φ = ((y.q : ℝ) : ℂ) ^ z := mul_right_cancel₀ AB c3
    have dzc : ((dz z (LocalHarmonicAnalysis.Jac.tG y.v ν2) : ℂˣ) : ℂ) = (((y.q : ℝ)⁻¹ : ℝ) : ℂ) ^ z := by
      rw [dz_tG_eq_prod_norm_cpow]
      simp [ν2, Fin.prod_univ_two, SymplecticTransfer.norm_unif, q2]
      simp [SymplecticTransfer.qv]
    rw [bq, dzc, ← Complex.mul_cpow_ofReal_nonneg qR.le (inv_nonneg.2 qR.le)]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast qR.ne'), Complex.one_cpow]
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {x y : Pt} {s : G}
theorem exists_finite_inertia_trivial {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) (hW : LocalInertiaGroup k P ≤ WW k P) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ LocalInertiaGroup k P, g ∈ Gal N → a.1 g = a.1 1 := by
  obtain ⟨n, n0, ρ, ⟨N, fd, h⟩, -, e⟩ := a.isB (b := False)
  refine ⟨N, fd, fun g hg hN => ?_⟩
  rw [e, ch, subgroupExtendByZero_of_mem₂ _ (hW hg), subgroupExtendByZero_of_mem₂ _ (one_mem _), h ⟨g, hW hg⟩ hg hN]
  show _ = (ρ 1).trace
  rw [map_one]
theorem kill (φ : Par x) : ∃ N : Fld, FiniteDimensional ℚ N ∧ (Gal N).Normal ∧
    ∀ a ∈ φ, ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1.1.1 g = a.1.1.1 1 := by
  choose Nc f c using fun a : φ.toFinset => exists_finite_inertia_trivial (a.1.1.1) (LocalCoefficients.wlf.weil.le x).1
  obtain ⟨N, n1, n2, n3⟩ := exists_big (fun c : φ.toFinset => Nc c) f
  exact ⟨N, n1, n2, fun a ha g hg hN => c ⟨a, Multiset.mem_toFinset.2 ha⟩ g hg (n3 _ hN)⟩
theorem hom1 {k : Fld} {P : Ideal Zb} (a : BoundedIrreducibleWeilCharacter k P) (h : a.1 1 = 1) :
    ∀ g ∈ WW k P, ∀ g' ∈ WW k P, a.1 (g * g') = a.1 g * a.1 g' := by
  obtain ⟨n, n0, b⟩ := a.isB (b := False)
  have n1 : n = 1 := by
    have := val_one b
    rw [h] at this
    exact_mod_cast this.symm
  subst n1
  obtain ⟨ρ, -, -, e⟩ := b
  intro g hg g' hg'
  rw [e, ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg', subgroupExtendByZero_of_mem₂ _ (mul_mem hg hg')]
  have : ρ ⟨g * g', mul_mem hg hg'⟩ = ρ ⟨g, hg⟩ * ρ ⟨g', hg'⟩ := map_mul ρ ⟨g, hg⟩ ⟨g', hg'⟩
  rw [this]
  simp [Matrix.trace_fin_one, Matrix.mul_apply]
theorem character_conj_decomposition (a : BoundedIrreducibleWeilCharacter x.k x.P) (h : a.1 1 = 1) {N : Fld} (fN : FiniteDimensional ℚ N) (nN : (Gal N).Normal)
    (k : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1 g = a.1 1) {d g : G} (hd : d ∈ x.D) (hg : g ∈ x.W) :
    a.1 (d * g * d⁻¹) = a.1 g := by
  have W := LocalCoefficients.wlf.weil
  have hm := hom1 a h
  have conjW : ∀ c ∈ x.D, c * g * c⁻¹ ∈ x.W ∧ deg x.k x.P (c * g * c⁻¹) = deg x.k x.P g := fun c hc => by
    have t := W.conj x c (c * g * c⁻¹) hc.2
    rw [show c • x.P = x.P from hc.1, show c⁻¹ * (c * g * c⁻¹) * c = g by group] at t
    exact ⟨t.1.2 hg, t.2⟩
  obtain ⟨w, hw, hh⟩ := W.dense x N fN d hd
  set u := w⁻¹ * d with hu
  have uD : u ∈ x.D := mul_mem (inv_mem ((W.le x).2 hw)) hd
  have e0 : (u * g * u⁻¹) * g⁻¹ ∈ LocalInertiaGroup x.k x.P := by
    have m := mul_mem (conjW u uD).1 (inv_mem hg)
    refine ((W.ker x _ m).1).1 ?_
    rw [W.mul x _ (conjW u uD).1 _ (inv_mem hg), (conjW u uD).2, ← W.mul x _ hg _ (inv_mem hg), mul_inv_cancel]
    exact ((W.ker x 1 (one_mem _)).1).2 (one_mem _)
  have e1 : (u * g * u⁻¹) * g⁻¹ ∈ Gal N := by
    have := mul_mem hh (nN.conj_mem _ (inv_mem hh) g)
    simpa [hu, mul_assoc] using this
  have ag : a.1 (u * g * u⁻¹) = a.1 g := by
    have := hm _ (W.le x |>.1 e0) _ hg
    rw [inv_mul_cancel_right, k _ e0 e1, h, one_mul] at this
    exact this
  have hcw := (conjW u uD).1
  have e2 : d * g * d⁻¹ = w * (u * g * u⁻¹) * w⁻¹ := by simp [hu, mul_assoc]
  rw [e2, hm _ (mul_mem hw hcw) _ (inv_mem hw), hm _ hw _ hcw, ag]
  have aw : a.1 w * a.1 w⁻¹ = 1 := by rw [← hm _ hw _ (inv_mem hw), mul_inv_cancel, h]
  linear_combination a.1 g * aw
theorem sq1 (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) (a : BoundedIrreducibleWeilCharacter x.k x.P) (a1 : a.1 1 = 1)
    (h : Cusp.par x π = {((a, 1), 0)}) {w : G} (hw : w ∈ x.W) : a.1 w ^ 2 = 1 := by
  have W := LocalCoefficients.wlf.weil
  obtain ⟨V, e⟩ := LocalCoefficients.Det.ex_wd (n := 2) (Cusp.par x π) ((LocalCoefficients.Det.parOps S 2 x π).2.2.2.2.1)
  obtain ⟨L1, -, -, -, -, L6, -⟩ := LocalCoefficients.locF_holds _ 2 π x.v
  have ct := (LocalCoefficients.wlf.par.chP x _ V).symm.trans (congrArg _ e)
  have d := ((LocalCoefficients.recs S).1 x).cc _ _ _ 2 V.ρ L1.1 (L6 _ cc) V.smooth ct ⟨w, hw⟩
  have d1 : (V.ρ ⟨w, hw⟩).det = 1 := by
    rw [d, Hecke.loc_apply]; simp [Hecke.one]
  have c2 : ch V.ρ = (a.1 : G → ℂ) * seg x 1 ((0 : ℝ) : ℂ) := by
    rw [ct, h]; exact chP_singleton_eq_mul_seg x a 1 0
  have hq : ((x.q : ℕ) : ℂ) ≠ 0 := by
    have := (W.phi x).2.2.1
    exact_mod_cast (by omega : x.q ≠ 0)
  set A := nrm x.k x.P (1 / 2) w with hA
  set B := nrm x.k x.P (-1 / 2) w with hB
  have AB : A * B = 1 := by
    rw [hA, hB, nrm, nrm, ← Complex.cpow_add _ _ hq,
      show ((deg x.k x.P w : ℂ) * (1 / 2) + (deg x.k x.P w : ℂ) * (-1 / 2)) = 0 by ring, Complex.cpow_zero]
  have hs : ∀ g, seg x 1 ((0 : ℝ) : ℂ) g = nrm x.k x.P (1 / 2) g + nrm x.k x.P (-1 / 2) g := fun g => by
    simp only [seg, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_apply, Complex.ofReal_zero]
    congr 2 <;> norm_num
  have tr0 : ∀ g (hg : g ∈ x.W), (V.ρ ⟨g, hg⟩).trace = a.1 g * seg x 1 ((0 : ℝ) : ℂ) g := fun g hg => by
    have := congrFun c2 g
    rwa [ch, subgroupExtendByZero_of_mem₂ _ hg] at this
  have tr1 : (V.ρ ⟨w, hw⟩).trace = a.1 w * (A + B) := by rw [tr0 w hw, hs]
  have nn : ∀ t : ℂ, nrm x.k x.P t (w * w) = nrm x.k x.P t w ^ 2 := fun t => by
    rw [nrm, nrm, W.mul x _ hw _ hw, sq, ← Complex.cpow_add _ _ hq]
    push_cast; ring_nf
  have tr2 : (V.ρ ⟨w, hw⟩ * V.ρ ⟨w, hw⟩).trace = a.1 w ^ 2 * (A ^ 2 + B ^ 2) := by
    have e2 : V.ρ ⟨w, hw⟩ * V.ρ ⟨w, hw⟩ = V.ρ ⟨w * w, mul_mem hw hw⟩ := (map_mul V.ρ ⟨w, hw⟩ ⟨w, hw⟩).symm
    rw [e2, tr0 _ (mul_mem hw hw), hs, nn, nn, hom1 a a1 _ hw _ hw]; ring
  have id2 : ∀ M : Mat 2 ℂ, M.trace ^ 2 - (M * M).trace = 2 * M.det := fun M => by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have := id2 (V.ρ ⟨w, hw⟩)
  rw [tr1, tr2, d1] at this
  linear_combination (1 / 2) * this - a.1 w ^ 2 * (AB - 1) + (a.1 w ^ 2 - 1) * 0
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open PolarisedDeformation (pt)
variable {k : Fld} [NumberField k]
def AuxOut (k : Fld) [NumberField k] (π : Cusp k (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) (g : G) (N : Fld) : Prop :=
  ∃ (K : Fld) (_ : NumberField K) (h : k ≤ K) (πK : Cusp K (Fin 2)) (f : ℕ) (φ : G), πK.IsCC (Hecke.one K) ∧
    (∀ v w, PlaceLiesOver₆ h v w → Cusp.par (ptV K w) πK = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (Cusp.par (ptV k v) π)) ∧
    Odd f ∧ IsFrob K P φ ∧ (g ^ f)⁻¹ * φ ∈ LocalInertiaGroup k P ∧ (g ^ f)⁻¹ * φ ∈ Gal N ∧ Ine P ⊓ Gal K ≤ Gal N ∧
    ¬ (πK.loc (pl K P hP)).Sph ∧ ∀ (c : ℂ) ϖ y, TameTaylorWilesSystems.Unif ϖ → y ≠ 0 →
      y ∈ TameTaylorWilesSystems.Iso (πK.loc (pl K P hP)).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) 1 →
      TameTaylorWilesSystems.hkR (πK.loc (pl K P hP)).π (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ (pl K P hP) 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y = c • y → c ≠ -1
theorem place (v : Pl k) {K : Fld} [NumberField K] (h : k ≤ K) :
    PlaceLiesOver₆ h v (pl K (ptV k v).P (ptV k v).max) ∧
      Ov (ptV k v) (ptV K (pl K (ptV k v).P (ptV k v).max)) (mv (ptV k v) (ptV K (pl K (ptV k v).P (ptV k v).max))) ∧
      ∃ t ∈ Gal K, (ptV K (pl K (ptV k v).P (ptV k v).max)).P = t • (ptV k v).P := by
  have hw : (ptV k v).P.under (𝓞 K) = (pl K (ptV k v).P (ptV k v).max).asIdeal := rfl
  have o : PlaceLiesOver₆ h v (pl K (ptV k v).P (ptV k v).max) := (AutomorphicRepresentationsGL.CM.over_iff h _ _ hw).2 (ptV k v).ov
  have := (ptV k v).max
  have := (ptV K (pl K (ptV k v).P (ptV k v).max)).max
  exact ⟨o, AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o, trans_primes K _ _ (hw.trans (ptV K _).ov.symm)⟩
theorem res_mem {x y : Pt} {s : G} {φ : Par x} {e : IrrF y × ℝ} (he : e ∈ resP x y s φ) :
    ∃ b ∈ φ, ∃ c ∈ boundedConstituents y.k y.P (restrictConjCharacter y.W s b.1.1.1), e = ((c, b.1.2), b.2) := by
  obtain ⟨b, hb, h1⟩ := Multiset.mem_bind.1 he
  obtain ⟨c, h2, rfl⟩ := Multiset.mem_map.1 h1
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 h2
  exact ⟨b, hb, c', hc', rfl⟩
theorem conj_mem_inertia_and_gal {x y : Pt} {s t : G} {K N : Fld} (o : Ov x y s) (nN : (Gal N).Normal) (ht : t ∈ Gal K) (hy : y.k = K)
    (e : y.P = t • x.P) (hI : Ine x.P ⊓ Gal K ≤ Gal N) {g : G} (hg : g ∈ LocalInertiaGroup y.k y.P) :
    s⁻¹ * g * s ∈ LocalInertiaGroup x.k x.P ∧ s⁻¹ * g * s ∈ Gal N := by
  subst hy
  have a : t⁻¹ * g * t ∈ Ine x.P := by
    have := hg.1
    rw [e] at this
    exact mem_Ine_smul.1 this
  have b : t⁻¹ * g * t ∈ Gal y.k := mul_mem (mul_mem (inv_mem ht) hg.2) ht
  have c : g ∈ Gal N := by
    have := nN.conj_mem _ (hI ⟨a, b⟩) t
    simpa [mul_assoc] using this
  have c' := nN.conj_mem _ c s⁻¹
  rw [inv_inv] at c'
  refine ⟨o.memI.1 ?_, c'⟩
  exact ⟨hg.1, Gal_anti o.le hg.2⟩
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.FrobeniusRootsBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k]
theorem exists_frob (x : Pt) : ∃ g, IsFrob x.k x.P g := by
  have W := LocalCoefficients.wlf.weil
  obtain ⟨a, b, -⟩ := W.phi x
  refine ⟨(Phi x.k x.P)⁻¹, ((W.ker x _ (inv_mem a)).2).1 ?_⟩
  have e := W.mul x _ a _ (inv_mem a)
  rw [mul_inv_cancel, ((W.ker x 1 (one_mem _)).1).2 (one_mem _), b] at e
  omega
theorem entry (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin 2)) (v : Pl k)
    (aux : ∀ (g : G) (N : Fld), IsFrob k (ptV k v).P g → FiniteDimensional ℚ N → (Gal N).Normal →
      AuxOut k π (ptV k v).P (ptV k v).max g N) : ∃ a ∈ Cusp.par (ptV k v) π, a.1.2 ≠ 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨N, fN, nN, kN⟩ := kill (Cusp.par (ptV k v) π)
  obtain ⟨g0, hg0⟩ := exists_frob (ptV k v)
  obtain ⟨K, _, h, πK, f, φ, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := aux g0 N hg0 fN nN
  obtain ⟨o, ov, t, ht, e⟩ := place v h
  refine c8 (((LocalCoefficients.Det.parOps S 2 (ptV K _) πK).2.2.2.2.2.1).2 fun e' he' => ?_)
  have he2 : e' ∈ Cusp.par (ptV K (pl K (ptV k v).P (ptV k v).max)) πK := he'
  rw [c2 _ _ o] at he2
  obtain ⟨b, hb, c, hc, rfl⟩ := res_mem he2
  refine ⟨hn b hb, res_unr ov b.1.1 (fun g hg => ?_) c hc⟩
  have := conj_mem_inertia_and_gal ov nN ht rfl e c7 hg
  exact kN b hb _ this.1 this.2
theorem frob_core (S : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} (ov : Ov x y s) (πK : Cusp y.k (Fin 2)) (c1 : πK.IsCC (Hecke.one y.k))
    (a : BoundedIrreducibleWeilCharacter x.k x.P) (a1 : a.1 1 = 1) (r : Cusp.par y πK = resP x y s {((a, 1), 0)})
    (hI : ∀ g ∈ LocalInertiaGroup y.k y.P, a.1 (s⁻¹ * g * s) = a.1 1)
    (c9 : ∀ (c : ℂ) ϖ u, TameTaylorWilesSystems.Unif ϖ → u ≠ 0 → u ∈ TameTaylorWilesSystems.Iso (πK.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 →
      TameTaylorWilesSystems.hkR (πK.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) u = c • u → c ≠ -1)
    {φ : G} (hφ : IsFrob y.k y.P φ) : a.1 (s⁻¹ * φ * s) = 1 := by
  have W := LocalCoefficients.wlf.weil
  let M := boundedConstituents y.k y.P (restrictConjCharacter y.W s a.1)
  have r2 : Cusp.par y πK = M.map fun c => ((c, 1), 0) :=
    r.trans ((Multiset.singleton_bind _ _).trans (Multiset.map_map _ _ _))
  obtain ⟨n, n0, b⟩ := a.isB (b := True)
  have n1 : n = 1 := by
    have := val_one b
    rw [a1] at this
    exact_mod_cast this.symm
  subst n1
  have bd := (ov.res W b).sum_boundedConstituents
  have M0 : M ≠ 0 := fun z => by
    have h1 : restrictConjCharacter y.W s a.1 = 0 := by rw [← bd]; show (Multiset.map _ M).sum = _; rw [z]; simp
    have h2 := congrFun h1 1
    rw [restrictConjCharacter_of_mem (one_mem _)] at h2
    simp [a1] at h2
  obtain ⟨c', hc'⟩ := Multiset.exists_mem_of_ne_zero M0
  have mem : (((c', 1), 0) : IrrF y × ℝ) ∈ Cusp.par y πK := by
    rw [r2]; exact Multiset.mem_map_of_mem (fun c => (((c, 1), 0) : IrrF y × ℝ)) hc'
  have sh := shape ((LocalCoefficients.Det.parOps S 2 y πK).2.2.2.2.1) mem (by simp)
  have hun : IsUnramifiedIrreducible c' := res_unr ov a hI c' hc'
  obtain ⟨c₀, ϖ, u, u1, u2, u3, u4, u5, u6⟩ := st_c S πK c1 c' hun sh.1
  have cne := c9 c₀ ϖ u u1 u2 u3 u4
  have cone : c₀ = 1 := by
    have : (c₀ - 1) * (c₀ + 1) = 0 := by linear_combination u5
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (eq_neg_of_add_eq_zero_left h) cne
  obtain ⟨c'', e1, e2⟩ := Multiset.map_eq_singleton.1 (r2.symm.trans sh.1)
  have e3 : c'' = c' := congrArg (fun p : IrrF y × ℝ => p.1.1) e2
  subst e3
  have vc : c''.1 = restrictConjCharacter y.W s a.1 := by
    have : (Multiset.map (fun a => a.1) M).sum = restrictConjCharacter y.W s a.1 := bd
    rw [show M = {c''} from e1] at this
    simpa using this
  have v1 := u6 _ hφ
  rw [cone, mul_one, vc, restrictConjCharacter_of_mem (mem_weilGroup_of_isFrob hφ)] at v1
  exact v1
theorem frob_tail (S : SupercuspidalCorrespondenceExists) {x : Pt} (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k)) (a : BoundedIrreducibleWeilCharacter x.k x.P)
    (a1 : a.1 1 = 1) (hφ : Cusp.par x π = {((a, 1), 0)}) {g φ : G} {f : ℕ} (gk : g ∈ x.W) (hf : Odd f)
    (c5 : (g ^ f)⁻¹ * φ ∈ LocalInertiaGroup x.k x.P) (ki : a.1 ((g ^ f)⁻¹ * φ) = a.1 1) (v2 : a.1 φ = 1) : a.1 g = 1 := by
  have W := LocalCoefficients.wlf.weil
  have hm := hom1 a a1
  have pw : ∀ m : ℕ, a.1 (g ^ m) = a.1 g ^ m := fun m => by
    induction m with
    | zero => simpa using a1
    | succ m ih => rw [pow_succ, hm _ (pow_mem gk m) _ gk, ih, pow_succ]
  have e4 : φ = g ^ f * ((g ^ f)⁻¹ * φ) := by group
  rw [e4, hm _ (pow_mem gk f) _ ((W.le _).1 c5), ki, a1, mul_one, pw] at v2
  obtain ⟨m, rfl⟩ := hf
  have s2 := sq1 S π cc a a1 hφ gk
  rw [pow_succ, pow_mul, s2, one_pow, one_mul] at v2
  exact v2
theorem character_eq_one_of_iwahori_eigenvalue (S : SupercuspidalCorrespondenceExists) {x y : Pt} {s t : G} (ov : Ov x y s) (π : Cusp x.k (Fin 2)) (cc : π.IsCC (Hecke.one x.k))
    (a : BoundedIrreducibleWeilCharacter x.k x.P) (a1 : a.1 1 = 1) (hφ : Cusp.par x π = {((a, 1), 0)}) {N : Fld} (fN : FiniteDimensional ℚ N)
    (nN : (Gal N).Normal) (kA : ∀ g ∈ LocalInertiaGroup x.k x.P, g ∈ Gal N → a.1 g = a.1 1) (πK : Cusp y.k (Fin 2))
    (c1 : πK.IsCC (Hecke.one y.k)) (r : Cusp.par y πK = resP x y s (Cusp.par x π)) (ht : t ∈ Gal y.k)
    (e : y.P = t • x.P) {g φ : G} {f : ℕ} (gk : g ∈ x.W) (hf : Odd f) (c4 : IsFrob y.k x.P φ)
    (c5 : (g ^ f)⁻¹ * φ ∈ LocalInertiaGroup x.k x.P) (c6 : (g ^ f)⁻¹ * φ ∈ Gal N) (c7 : Ine x.P ⊓ Gal y.k ≤ Gal N)
    (c9 : ∀ (c : ℂ) ϖ u, TameTaylorWilesSystems.Unif ϖ → u ≠ 0 → u ∈ TameTaylorWilesSystems.Iso (πK.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 →
      TameTaylorWilesSystems.hkR (πK.loc y.v).π (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ y.v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) u = c • u → c ≠ -1) : a.1 g = 1 := by
  have W := LocalCoefficients.wlf.weil
  rw [hφ] at r
  have fy : IsFrob y.k y.P (t * φ * t⁻¹) := e ▸ WeilDeligneTheory.IsFrob.conj c4 ht
  have hI : ∀ g ∈ LocalInertiaGroup y.k y.P, a.1 (s⁻¹ * g * s) = a.1 1 := fun g hg => by
    have := conj_mem_inertia_and_gal ov nN ht rfl e c7 hg
    exact kA _ this.1 this.2
  have v1 := frob_core S ov πK c1 a a1 r hI c9 fy
  have hd : s⁻¹ * t ∈ x.D := ⟨mem_Dec.2 (by rw [mul_smul, ← e, ov.eq, inv_smul_smul]),
    (Gal x.k).mul_mem ((Gal x.k).inv_mem ov.mem) (Gal_anti ov.le ht)⟩
  let z : Pt := ⟨y.k, y.fd, y.v, x.P, x.max, (Same.under ⟨t, ht, e⟩).trans y.ov⟩
  have gW : φ ∈ x.W := by
    have le : x.IsLocalExtension z := ⟨ov.le, rfl⟩
    have m : φ ∈ z.W := mem_weilGroup_of_isFrob c4
    rw [(W.sub _ _ le).1] at m
    exact m.1
  have v2 := character_conj_decomposition a a1 fN nN kA hd gW
  rw [show s⁻¹ * t * φ * (s⁻¹ * t)⁻¹ = s⁻¹ * (t * φ * t⁻¹) * s by group, v1] at v2
  exact frob_tail S π cc a a1 hφ gk hf c5 (kA _ c5 c6) v2.symm
theorem character_frobenius_eq_one (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin 2)) (cc : π.IsCC (Hecke.one k)) (v : Pl k) (a : BoundedIrreducibleWeilCharacter k (ptV k v).P)
    (a1 : a.1 1 = 1) (hφ : Cusp.par (ptV k v) π = {((a, 1), 0)})
    (aux : ∀ (g : G) (N : Fld), IsFrob k (ptV k v).P g → FiniteDimensional ℚ N → (Gal N).Normal →
      AuxOut k π (ptV k v).P (ptV k v).max g N) {g : G} (hg : IsFrob k (ptV k v).P g) : a.1 g = 1 := by
  obtain ⟨N, fN, nN, kN⟩ := kill (Cusp.par (ptV k v) π)
  have kA : ∀ g ∈ LocalInertiaGroup k (ptV k v).P, g ∈ Gal N → a.1 g = a.1 1 := fun g h1 h2 =>
    kN ((a, 1), 0) (by rw [hφ]; exact Multiset.mem_singleton_self _) g h1 h2
  obtain ⟨K, _, h, πK, f, φ, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := aux g N hg fN nN
  obtain ⟨o, ov, t, ht, e⟩ := place v h
  exact character_eq_one_of_iwahori_eigenvalue S ov π cc a a1 hφ fN nN kA πK c1 (c2 _ _ o) ht e (mem_weilGroup_of_isFrob hg) c3 c4 c5 c6 c7 c9
theorem split_par (S : SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) [IsTotallyReal k] (π : Cusp k (Fin 2)) (hw : QuaternionJacquetLanglands.IsWeightTwo π)
    (cc : π.IsCC (Hecke.one k)) (v : Pl k)
    (aux : ∀ (g : G) (N : Fld), IsFrob k (ptV k v).P g → FiniteDimensional ℚ N → (Gal N).Normal →
      AuxOut k π (ptV k v).P (ptV k v).max g N) :
    Cusp.par (ptV k v) π = {((trivialIrreducibleWeilCharacter k (ptV k v).P, 1), 0)} := by
  obtain ⟨⟨⟨a, j⟩, t⟩, ha, hj⟩ := entry S π v aux
  obtain ⟨e1, e2, e3⟩ := shape ((LocalCoefficients.Det.parOps S 2 (ptV k v) π).2.2.2.2.1) ha hj
  have e2' : j = 1 := e2
  subst e2'
  let u : UC k := ⟨⟨2, π⟩, two_pos, hw.1⟩
  have T := (C.c3a k u (by show 2 ≤ 5; omega)).1 v
  have t0 : t = 0 := T _ ha
  subst t0
  have hg := fun g (h : IsFrob k (ptV k v).P g) => character_frobenius_eq_one S π cc v a e3 e1 aux h
  have : a = trivialIrreducibleWeilCharacter k (ptV k v).P := by
    have W := LocalCoefficients.wlf.weil
    have hm := hom1 a e3
    have ex : ∀ g ∈ WW k (ptV k v).P, a.1 g = 1 := fun g hW => by
      induction hW using Subgroup.closure_induction with
      | mem g h => exact hg g h
      | one => exact e3
      | mul x y hx hy ihx ihy => rw [hm _ hx _ hy, ihx, ihy, one_mul]
      | inv x hx ih =>
        have := hm _ hx _ (inv_mem hx)
        rwa [mul_inv_cancel, e3, ih, one_mul, eq_comm] at this
    refine Subtype.ext (funext fun g => ?_)
    obtain ⟨n, n0, ρ, -, -, e⟩ := a.isB (b := False)
    have t1 : (trivialIrreducibleWeilCharacter k (ptV k v).P).1 g = subgroupExtendByZero₃ (fun _ : WW k (ptV k v).P => (1 : ℂ)) g := rfl
    by_cases h : g ∈ WW k (ptV k v).P
    · exact (ex g h).trans (t1.trans (subgroupExtendByZero_of_mem₂ _ h)).symm
    · have a0 : a.1 g = 0 := by rw [e]; exact subgroupExtendByZero_of_not_mem _ h
      exact a0.trans (t1.trans (subgroupExtendByZero_of_not_mem _ h)).symm
  rw [e1, this]
  rfl
end TotallyRealModularity.FrobeniusRootsBaseChange
end
end
