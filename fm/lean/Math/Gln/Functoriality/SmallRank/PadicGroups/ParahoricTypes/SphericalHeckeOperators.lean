import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.HeckeData
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)

namespace TameTaylorWilesSystems
noncomputable section
namespace ParahoricBlocks
open IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ UnitarySimilitudeShimura.HeckePolynomialTransfer UnitaryFormTowers
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem heckeOperator_eq_sum_representatives₃ {U : Subgroup (Gv v a)} {g t : Gv v a} (hfin : Finite (U ⧸ cap U U g)) {k1 k2 : Gv v a} (h1 : k1 ∈ U) (h2 : k2 ∈ U)
    (e : g = k1 * t * k2) : ∃ J : Finset (Gv v a), DefiniteUnitaryGroup.IsReps U t J ∧ ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (Gv v a) V) (y : V), hkR ρ U U 1 g y = ∑ x ∈ J, ρ x y := by
  classical
  have := Fintype.ofFinite (U ⧸ cap U U g)
  let f : U ⧸ cap U U g → Gv v a := fun c => (c.out : U).val * g
  have finj : Function.Injective f := fun c d h => by
    have : (c.out : U) = d.out := Subtype.ext (mul_right_cancel h)
    simpa using congrArg (fun z : U => (z : U ⧸ cap U U g)) this
  refine ⟨Finset.univ.image f, ⟨fun j hj => ?_, fun u hu w hw => ?_⟩, fun ρ y => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨(c.out : U).val * k1, U.mul_mem c.out.2 h1, k2, h2, by simp only [f, e, mul_assoc]⟩
  ·
    let u' : U := ⟨u * k1⁻¹, U.mul_mem hu (U.inv_mem h1)⟩
    have ew : u * t * w = u'.1 * g * (k2⁻¹ * w) := by simp only [u', e]; group
    have key : ∀ c : U ⧸ cap U U g, (f c)⁻¹ * (u * t * w) ∈ U ↔ c = (u' : U ⧸ cap U U g) := fun c => by
      have e1 : (f c)⁻¹ * (u * t * w) = (g⁻¹ * ((c.out : U)⁻¹ * u').1 * g) * (k2⁻¹ * w) := by
        rw [ew]; simp only [f, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have hk : k2⁻¹ * w ∈ U := U.mul_mem (U.inv_mem h2) hw
      rw [e1, Subgroup.mul_mem_cancel_right _ hk]
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rw [QuotientGroup.eq, mem_cap]
    refine ⟨f (u' : U ⧸ cap U U g), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (key _).2 rfl⟩, ?_⟩
    rintro _ ⟨hj, hj2⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
    rw [(key c).1 hj2]
  · rw [Finset.sum_image fun c _ d _ h => finj h, hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [f]

variable (hF : T.FinIdx)
include hF

theorem unif_conj {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) (j : ℕ) : ∃ e ∈ Kx v a,
    diagonalPowerOnSet ϖ (firstS a j) = SymplecticTransfer.tμ a v (LocalHarmonicAnalysis.Sph.ind (FirstIndices₂ a j)) * e := by
  have hn : ∀ i : Fin a, LocalHarmonicAnalysis.Sph.ind (FirstIndices₂ a j) i = nj a j i := fun i => by
    simp [LocalHarmonicAnalysis.Sph.ind, nj, FirstIndices₂, firstS]
  have hu : Unif (v := v) (SymplecticTransfer.unif v) := val_unif
  let e : Fin a → (Fv v)ˣ := fun i => (SymplecticTransfer.unif v ^ nj a j i)⁻¹ * ϖ ^ nj a j i
  refine ⟨dgU e, parahoric_le_integral (fun i => i.val) (localDiagonal_mem_iwahoriSubgroup hF fun i => ?_), ?_⟩
  · simp only [e, Units.val_mul, map_mul, v_zpow hϖ, Units.val_inv_eq_inv_val, map_inv₀, v_zpow hu]
    rw [inv_mul_cancel₀ WithZero.exp_ne_zero]
  · have : SymplecticTransfer.tμ a v (LocalHarmonicAnalysis.Sph.ind (FirstIndices₂ a j)) = dgU fun i => SymplecticTransfer.unif v ^ nj a j i := Units.ext (by
      refine Matrix.ext fun i k => ?_
      simp only [SymplecticTransfer.tμ, localDiagonal_val, hn]
      rfl)
    rw [this, ← localDiagonal_mul, diagonalPowerOnSet_eq_uniformiserDiagonal, uniformiserDiagonal_eq]
    congr 1
    funext i
    simp [e]

theorem sph_j {ρ : Rp (GLv (Fin a) v)} {α : Fin a → ℂ} (hα : HeckeM ρ α) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {j : ℕ}
    (hj : j ≤ a) {y : ρ.Y} (hy : y ∈ Iso ρ.π (Kx v a) 1) :
    hkR ρ.π (Kx v a) (Kx v a) 1 (diagonalPowerOnSet ϖ (firstS a j)) y =
      ((SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (Lj a j)) : ℂ) * ∑ S ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ S, α i) • y := by
  obtain ⟨e, he, h1⟩ := unif_conj (a := a) hF hϖ j
  obtain ⟨k, hk, k', hk', h2⟩ := exists_ind_Fj_eq_mul_ind_Lj_mul (w := v) (N := a) hj
  rw [← maximalCompact_eq_integralGL₃] at hk hk'
  have hfin := (hF K v a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a j))).1
  obtain ⟨J, hJ, hs⟩ := heckeOperator_eq_sum_representatives₃ (U := Kx v a) (t := SymplecticTransfer.tμ a v (LocalHarmonicAnalysis.Sph.ind (Lj a j))) hfin hk ((Kx v a).mul_mem hk' he)
    (by rw [h1, h2]; group)
  rw [hs ρ.π y]
  rw [maximalCompact_eq_integralGL₃] at hJ
  refine sat_rep hα hj hJ y fun u hu => ?_
  rw [← maximalCompact_eq_integralGL₃] at hu
  simpa using (mem_Iso ρ.π).1 hy u hu
end ParahoricBlocks
end
end TameTaylorWilesSystems
end
section

open scoped Matrix NumberField
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

namespace TameTaylorWilesSystems
noncomputable section
open ParahoricBlocks IwahoriCharacters IntegralUnitriangular₂ DoubleCosetRepresentatives₅ UnitarySimilitudeShimura.HeckePolynomialTransfer UnitaryFormTowers

theorem ParahoricBlocks.nu_unif {x : Pt} {ϖ : (Fv x.v)ˣ} (hϖ : Unif ϖ) (z : ℂ) :
    ((BaseChangeAndInduction.nu x z ϖ : ℂˣ) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := by
  show ((WeilDeligneTheory.E.om x z ϖ : ℂˣ) : ℂ) = _
  have h1 : WeilDeligneTheory.E.F.od ϖ = 1 := WeilDeligneTheory.E.F.ord_eq_iff_valued_eq.2 hϖ
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, h1, AutomorphicRepresentationsGL.Lc.q_eq]; simp

theorem ParahoricBlocks.delta_one {K : Fld} [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {a : ℕ} (ha : 0 < a) :
    ((SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (Lj a 1)) : ℝ) : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) ^ (((a : ℂ) - 1) / 2) := by
  let l : Fin a := ⟨a - 1, by omega⟩
  have e : LocalHarmonicAnalysis.Sph.ind (Lj a 1) = Pi.single l 1 := funext fun i => by
    have h : i ∈ Lj a 1 ↔ i = l := by
      simp only [Lj, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, l]
      omega
    simp only [LocalHarmonicAnalysis.Sph.ind, h, Pi.single_apply]
  rw [e, LocalHarmonicAnalysis.Sph.δnh_single]
  have hq : (0 : ℝ) ≤ SymplecticTransfer.qv v := (SymplecticTransfer.residueCard_pos₃ v).le
  rw [Complex.ofReal_cpow hq]
  have e2 : (SymplecticTransfer.qv v : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  rw [e2]
  congr 1
  have e3 : ((l.val : ℕ) : ℂ) = (a : ℂ) - 1 := by
    simp only [l]; rw [Nat.cast_sub (by omega)]; simp
  push_cast
  simp only [l] at e3 ⊢
  rw [e3]; ring

theorem sphT' (hF : T.FinIdx) : T.SphericalHeckeEigenvalueSupport := by
  intro x a ρ ϖ hg hϖ ha hne
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 hne
  have s : ρ.Sph := ⟨y0, y00, fun k hk => by
    have := (mem_Iso ρ.π).1 hy0 k (by rw [maximalCompact_eq_integralGL₃]; exact hk)
    simpa using this⟩
  obtain ⟨z0, s', z, hsub, -⟩ := ParahoricBlocks.exists_hecke hg s
  have hα : HeckeM ρ fun i => (SymplecticTransfer.qv x.v : ℂ) ^ (- z i) := ⟨s, z, hsub, fun _ => rfl⟩
  refine ⟨z, ?_, fun y hy => ?_⟩
  · rw [BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel hg hsub, Multiset.map_map]; rfl
  · rw [ParahoricBlocks.sph_j hF hα hϖ (j := 1) ha hy, ParahoricBlocks.delta_one x.v ha]
    congr 2
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ParahoricBlocks.nu_unif hϖ]

theorem sphT : T.SphericalHeckeEigenvalueSupport := sphT' ParahoricHeckeTheory.finIdx
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem sat_spec {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) v)} (hg : ρ.Good) (hs : ρ.Sph) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ AutomorphicTensorProduct.sat ρ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex hg hs
  exact Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, hα, rfl⟩

theorem spherical_hecke_eq_esymm_satake {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) v)} (hg : ρ.Good) (hs : ρ.Sph) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {j : ℕ}
    (hj : j ≤ a) {y : ρ.Y} (hy : y ∈ Iso ρ.π (Kx v a) 1) :
    hkR ρ.π (Kx v a) (Kx v a) 1 (diagonalPowerOnSet ϖ (firstS a j)) y =
      ((SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) * (AutomorphicTensorProduct.sat ρ).esymm j) • y := by
  obtain ⟨α, hα, e⟩ := sat_spec hg hs
  rw [TameTaylorWilesSystems.ParahoricBlocks.sph_j TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx hα hϖ hj hy, e, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val]
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {K : Fld} [NumberField K] {a : ℕ}

theorem residueCard_cast_eq_of_over {w : Pl K} {P : Ideal Zb} (h : Ov w P) : ((GaloisComparison.qq K P : ℕ) : ℂ) = (SymplecticTransfer.qv w : ℂ) := by
  simp only [GaloisComparison.qq, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  norm_cast
  exact congrArg (fun I : Ideal (𝓞 K) => Nat.card (𝓞 K ⧸ I)) h.2

theorem esymm_map_mul (s : Multiset ℂ) (c : ℂ) (j : ℕ) :
    (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [← (Multiset.mem_powersetCard.1 ht).2]
  clear ht
  induction t using Multiset.induction_on with
  | empty => simp
  | cons x t ih => simp only [Function.comp_apply, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢; rw [ih, pow_succ]; ring

theorem hp_coeff (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) {s : Multiset ℂ}
    (hs : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) = s) (hc : Multiset.card s = a) {k : ℕ} (hk : k ≤ a) :
    (PolarisedDeformation.hp π e P hP).coeff k = (-1) ^ (a - k) * (((GaloisComparison.qq K P : ℕ) : ℂ) ^ e) ^ (a - k) * s.esymm (a - k) := by
  rw [PolarisedDeformation.hp, hs]
  have := Multiset.prod_X_sub_C_coeff (s.map fun α => ((GaloisComparison.qq K P : ℕ) : ℂ) ^ e * α)
    (k := k) (by rw [Multiset.card_map, hc]; exact hk)
  rw [Multiset.map_map] at this
  simp only [Function.comp_def, Multiset.card_map, hc] at this
  rw [this, esymm_map_mul, mul_assoc]

theorem hp_coeff_big (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) {s : Multiset ℂ}
    (hs : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) = s) (hc : Multiset.card s = a) {k : ℕ} (hk : a < k) :
    (PolarisedDeformation.hp π e P hP).coeff k = 0 := by
  rw [PolarisedDeformation.hp, hs]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt (Polynomial.natDegree_multiset_prod_le _) ?_
  simp only [Multiset.map_map, Function.comp_def]
  refine lt_of_le_of_lt (Multiset.sum_le_card_nsmul _ 1 fun x hx => ?_) ?_
  · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact Polynomial.natDegree_X_sub_C_le _
  · simpa [hc] using hk

theorem norm_nat_le {l : ℕ} [Fact l.Prime] (n : ℕ) : ‖(n : Ql l)‖ ≤ 1 :=
  IsUltrametricDist.norm_natCast_le_one (Ql l) n

theorem cg_place {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (ha : Odd a) {π π' : AutomorphicRepresentationsGL.Cusp K (Fin a)}
    {P : Ideal Zb} (hP : P.IsMaximal) {w : Pl K} (hw : Ov w P) (hpt : (PolarisedDeformation.pt K P hP).v = w)
    (hg : (π.loc w).Good) (hs : (π.loc w).Sph) (hg' : (π'.loc w).Good) (hs' : (π'.loc w).Sph)
    (hcong : ∀ j ≤ a, ‖ι.symm ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) * (AutomorphicTensorProduct.sat (π.loc w)).esymm j) -
      ι.symm ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) * (AutomorphicTensorProduct.sat (π'.loc w)).esymm j)‖ < 1) (i : ℕ) :
    ‖ι.symm ((PolarisedDeformation.hp π (PolarisedDeformation.hf a) P hP).coeff i) - ι.symm ((PolarisedDeformation.hp π' (PolarisedDeformation.hf a) P hP).coeff i)‖ < 1 := by
  obtain ⟨α, -, e⟩ := sat_spec hg hs
  obtain ⟨α', -, e'⟩ := sat_spec hg' hs'
  have c1 : Multiset.card (AutomorphicTensorProduct.sat (π.loc w)) = a := by rw [e]; simp [AutomorphicRepresentationsGL.ms]
  have c2 : Multiset.card (AutomorphicTensorProduct.sat (π'.loc w)) = a := by rw [e']; simp [AutomorphicRepresentationsGL.ms]
  have hs1 : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) = AutomorphicTensorProduct.sat (π.loc w) := by rw [hpt]
  have hs2 : AutomorphicTensorProduct.sat (π'.loc (PolarisedDeformation.pt K P hP).v) = AutomorphicTensorProduct.sat (π'.loc w) := by rw [hpt]
  rcases le_or_gt i a with hi | hi
  · rw [hp_coeff π _ P hP hs1 c1 hi, hp_coeff π' _ P hP hs2 c2 hi]
    set j := a - i
    have hj : j ≤ a := Nat.sub_le a i
    have key : (((GaloisComparison.qq K P : ℕ) : ℂ) ^ PolarisedDeformation.hf a) ^ j =
        (SymplecticTransfer.qv w : ℂ) ^ (j * (j - 1) / 2) * (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) := by
      rw [UnitarySimilitudeShimura.HeckePolynomialTransfer.pow_mul_modulusChar_lastIndices ha hj, residueCard_cast_eq_of_over hw, PolarisedDeformation.hf, zpow_natCast]
    rw [key]
    have hq : (SymplecticTransfer.qv w : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) := by simp [SymplecticTransfer.qv]
    rw [hq, ← Nat.cast_pow]
    simp only [mul_assoc, map_mul, map_pow, map_neg, map_one, map_natCast, ← mul_sub]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le _)) ?_
    have := hcong j hj
    rwa [map_mul, map_mul, ← mul_sub] at this
  · rw [hp_coeff_big π _ P hP hs1 c1 hi, hp_coeff_big π' _ P hP hs2 c2 hi]
    simp
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.HeckeCosetRepresentatives₃

theorem reps_uniq {H : Type} [Group H] {U : Subgroup H} {t : H} {J : Finset H} (h : DefiniteUnitaryGroup.IsReps U t J) {x : H}
    (hx : ∃ u ∈ U, ∃ v ∈ U, x = u * t * v) {a b : H} (ha : a ∈ J) (hb : b ∈ J) (ha' : a⁻¹ * x ∈ U)
    (hb' : b⁻¹ * x ∈ U) : a = b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  exact (h.2 u hu v hv).unique ⟨ha, ha'⟩ ⟨hb, hb'⟩

theorem reps_ex {H : Type} [Group H] {U : Subgroup H} {t : H} {J J' : Finset H} (h : DefiniteUnitaryGroup.IsReps U t J)
    (h' : DefiniteUnitaryGroup.IsReps U t J') {x : H} (hx : x ∈ J) : ∃ y ∈ J', y⁻¹ * x ∈ U := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h.1 x hx
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := h'.2 u hu v hv
  exact ⟨y, hy, hy'⟩

theorem reps_sum {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V)
    {U : Subgroup H} {t : H} {J J' : Finset H} (h : DefiniteUnitaryGroup.IsReps U t J) (h' : DefiniteUnitaryGroup.IsReps U t J') {y : V}
    (hy : ∀ k ∈ U, ρ k y = y) : ∑ x ∈ J, ρ x y = ∑ x ∈ J', ρ x y := by
  have sw : ∀ {a b : H}, a⁻¹ * b ∈ U → b⁻¹ * a ∈ U := fun {a b} e => by
    simpa using U.inv_mem e
  choose! f hf hf' using fun x (hx : x ∈ J) => reps_ex h h' hx
  refine Finset.sum_bij (fun x _ => f x) (fun x hx => hf x hx) (fun a ha b hb e => ?_) (fun b hb => ?_)
    (fun x hx => ?_)
  · have e1 := hf' a ha
    have e2 := hf' b hb
    rw [e] at e1
    exact reps_uniq h (h'.1 _ (hf b hb)) ha hb (sw e1) (sw e2)
  · obtain ⟨a, ha, e⟩ := reps_ex h' h hb
    refine ⟨a, ha, reps_uniq h' (h.1 _ ha) (hf a ha) hb (hf' a ha) (sw e)⟩
  · have : ρ x y = ρ (f x) (ρ ((f x)⁻¹ * x) y) := by
      rw [← Module.End.mul_apply, ← map_mul]; simp
    rw [this, hy _ (hf' x hx)]

variable {K : Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}

theorem exists_hecke_eigenvalue_of_isReps {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin a) v)} (hg : ρ.Good) (hs : ρ.Sph) {ϖ : Fv v}
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {j : ℕ} {g : GL (Fin a) (Fv v)} (hj : SupercuspidalCongruence.IsMinusculeDiagonal ϖ j g)
    {J : Finset (GL (Fin a) (Fv v))} (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) g J) :
    ∃ t, DefiniteUnitaryGroup.IsHeckeSumScalarOnFixed ρ (SymplecticTransfer.IntegralGLSubgroup v (Fin a)) J t := by
  have ϖ0 : ϖ ≠ 0 := fun e => by
    rw [e, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  let u : (Fv v)ˣ := Units.mk0 ϖ ϖ0
  have hu : Unif u := hϖ
  have eg : g = diagonalPowerOnSet u (firstS a (min j a)) := Units.ext (by
    rw [hj]
    simp only [diagonalPowerOnSet, uniformiserDiagonal₂, firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    congr 1
    funext i
    have : (i.val < min j a) ↔ i.val < j := by have := i.2; omega
    simp only [this]
    split_ifs <;> simp [u])
  subst eg
  refine ⟨(SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a (min j a))) : ℂ) * (AutomorphicTensorProduct.sat ρ).esymm (min j a), fun y hy => ?_⟩
  have hfin : Finite (Kx v a ⧸ cap (Kx v a) (Kx v a) (diagonalPowerOnSet u (firstS a (min j a)))) :=
    (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx K v a _ _ _).1
  obtain ⟨J₀, h0, e0⟩ := ParahoricBlocks.heckeOperator_eq_sum_representatives₃ (g := diagonalPowerOnSet u (firstS a (min j a))) (t := diagonalPowerOnSet u (firstS a (min j a))) hfin
    (Kx v a).one_mem (Kx v a).one_mem (by simp)
  rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at h0
  have hI : y ∈ Iso ρ.π (Kx v a) 1 := by
    simp only [Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro k hk
    rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk
    simp [hy k hk]
  rw [reps_sum ρ.π hJ h0 hy, ← e0]
  exact spherical_hecke_eq_esymm_satake hg hs hu (min_le_right j a) hI

end TameTaylorWilesSystems.HeckeCosetRepresentatives₃
end
