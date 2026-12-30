import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace HeckeCosetSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)

theorem mc {H : Type} [Group H] {U : Subgroup H} {g : H} (x : U) : x ∈ TameTaylorWilesSystems.cap U U g ↔ g⁻¹ * x.1 * g ∈ U := by
  rw [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
    rw [← e]; simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem reps {H : Type} [Group H] {U : Subgroup H} {g t k1 k2 : H} (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U U g)) (h1 : k1 ∈ U) (h2 : k2 ∈ U)
    (e : g = k1 * t * k2) : ∃ J : Finset H, DefiniteUnitaryGroup.IsReps U t J := by
  have := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U U g)
  let f : U ⧸ TameTaylorWilesSystems.cap U U g → H := fun c => (c.out : U).val * g
  refine ⟨Finset.univ.image f, ⟨fun j hj => ?_, fun u hu w hw => ?_⟩⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨(c.out : U).val * k1, U.mul_mem c.out.2 h1, k2, h2, by simp only [f, e, mul_assoc]⟩
  · let u' : U := ⟨u * k1⁻¹, U.mul_mem hu (U.inv_mem h1)⟩
    have ew : u * t * w = u'.1 * g * (k2⁻¹ * w) := by simp only [u', e]; group
    have key : ∀ c : U ⧸ TameTaylorWilesSystems.cap U U g, (f c)⁻¹ * (u * t * w) ∈ U ↔ c = (u' : U ⧸ TameTaylorWilesSystems.cap U U g) := fun c => by
      have e1 : (f c)⁻¹ * (u * t * w) = (g⁻¹ * ((c.out : U)⁻¹ * u').1 * g) * (k2⁻¹ * w) := by
        rw [ew]; simp only [f, Subgroup.coe_mul, Subgroup.coe_inv]; group
      have hk : k2⁻¹ * w ∈ U := U.mul_mem (U.inv_mem h2) hw
      rw [e1, Subgroup.mul_mem_cancel_right _ hk]
      conv_rhs => rw [← QuotientGroup.out_eq' c]
      rw [QuotientGroup.eq, mc]
    refine ⟨f (u' : U ⧸ TameTaylorWilesSystems.cap U U g), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (key _).2 rfl⟩, ?_⟩
    rintro _ ⟨hj, hj2⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
    rw [(key c).1 hj2]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}

theorem nle (x : v.adicCompletion K) : ‖x‖ ≤ 1 ↔ x ∈ v.adicCompletionIntegers K := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valued.toNormedField.norm_le_one_iff]

theorem integralGeneralLinearAt_eq_integralGL : KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => (nle _).2 (γ.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (nle _).2 (γ⁻¹.val i j).2
  · intro g hg
    obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
    let f := (v.adicCompletionIntegers K).subtype
    let M : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun i j => ⟨g.val i j, (nle _).1 (a i j)⟩
    let M' : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) := fun i j => ⟨(g⁻¹).val i j, (nle _).1 (b i j)⟩
    have e : M.map f = g.val := rfl
    have e' : M'.map f = (g⁻¹).val := rfl
    have inj : Function.Injective fun N : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) => N.map f :=
      Matrix.map_injective Subtype.val_injective
    have m1 : M * M' = 1 := inj (by
      simp only [Matrix.map_mul, e, e']
      rw [Matrix.map_one _ (map_zero f) (map_one f), ← Units.val_mul]; simp)
    have m2 : M' * M = 1 := inj (by
      simp only [Matrix.map_mul, e, e']
      rw [Matrix.map_one _ (map_zero f) (map_one f), ← Units.val_mul]; simp)
    exact ⟨⟨M, M', m1, m2⟩, Units.ext e⟩

theorem delta (i : ℕ) (hi : i ≤ n) : ((SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n i)) : ℝ) : ℂ) = ((√(q v) ^ (i * (n - i)) : ℝ) : ℂ) := by
  congr 1
  have e : LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n i) = SymplecticTransfer.om n i ∘ Fin.revPerm := funext fun a => by
    have := a.2
    simp only [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Finset.mem_filter, Finset.mem_univ, true_and, SymplecticTransfer.om, Function.comp, Fin.revPerm_apply, Fin.val_rev]
    split_ifs <;> omega
  have q0 : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
  rw [e, LocalHarmonicAnalysis.Sph.δnh_rev, LocalHarmonicAnalysis.Sph.modulus_om_eq_rpow _ hi, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le]
  show q v ^ _ = _
  congr 1
  rw [Nat.cast_mul, Nat.cast_sub hi]; ring

theorem exists_dia_eq_mul_integral {ϖ : (v.adicCompletion K)ˣ} (h : Unif v ϖ) (i : ℕ) : ∃ e ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n),
    (blockScalarDiagonal i ϖ : GLv (Fin n) v) = SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂ n i)) * e := by
  have hu := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif (w := v)
  refine ⟨SymplecticTransfer.dg fun a => if a.val < i then (SymplecticTransfer.unif v)⁻¹ * ϖ else 1, SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun a => ?_, Units.ext ?_⟩
  · split_ifs
    · have : Valued.v (((SymplecticTransfer.unif v)⁻¹ * ϖ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
        rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu, show Valued.v ϖ.val = _ from h]
        exact inv_mul_cancel₀ WithZero.exp_ne_zero
      have := SymplecticTransfer.norm_of_val v (x := (((SymplecticTransfer.unif v)⁻¹ * ϖ : (v.adicCompletion K)ˣ) : v.adicCompletion K)) (k := 0) (by rw [this]; rfl)
      rw [this, zpow_zero]
    · simp
  · rw [SymplecticTransfer.tμ, ← SymplecticTransfer.diagonalGL_mul₂]
    show diagonal _ = diagonal _
    congr 1; funext a
    simp only [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.FirstIndices₂, Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply]
    split_ifs <;> simp

theorem exists_heckeDoubleCoset_reps (ϖ : (v.adicCompletion K)ˣ) (h : Unif v ϖ) (i : ℕ) (hi : i ≤ n) : ∃ (k1 k2 : GLv (Fin n) v) (J : Finset (GLv (Fin n) v)),
    k1 ∈ KO v n ∧ k2 ∈ KO v n ∧ (blockScalarDiagonal i ϖ : GLv (Fin n) v) = k1 * SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n i)) * k2 ∧
    DefiniteUnitaryGroup.IsReps (KO v n) (SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n i))) J := by
  obtain ⟨e, he, h1⟩ := exists_dia_eq_mul_integral (n := n) h i
  obtain ⟨k, hk, k', hk', h2⟩ := UnitarySimilitudeShimura.HeckePolynomialTransfer.exists_ind_Fj_eq_mul_ind_Lj_mul (w := v) (N := n) hi
  have ek : TameTaylorWilesSystems.Kx v n = KO v n := by
    rw [integralGeneralLinearAt_eq_integralGL]
    refine le_antisymm ?_ ?_
    · intro g hg
      have := ((TameTaylorWilesSystems.finIdx K v n (fun _ => 0) (fun _ => 0) 1).2.1 g).1 hg
      exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => Valued.toNormedField.norm_le_one_iff.2 (this.1 a b).1,
        fun a b => Valued.toNormedField.norm_le_one_iff.2 (this.1 a b).2⟩
    · intro g hg
      obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hg
      exact ((TameTaylorWilesSystems.finIdx K v n (fun _ => 0) (fun _ => 0) 1).2.1 g).2 ⟨fun x y =>
        ⟨Valued.toNormedField.norm_le_one_iff.1 (a x y), Valued.toNormedField.norm_le_one_iff.1 (b x y)⟩, fun _ _ h => absurd h (lt_irrefl 0)⟩
  rw [← integralGeneralLinearAt_eq_integralGL] at he hk hk'
  have hfin := (TameTaylorWilesSystems.finIdx K v n (fun _ => 0) (fun _ => 0) (blockScalarDiagonal i ϖ)).1
  rw [show TameTaylorWilesSystems.Par v (fun _ : Fin n => 0) = KO v n from ek] at hfin
  have e0 : (blockScalarDiagonal i ϖ : GLv (Fin n) v) = k * SymplecticTransfer.tμ n v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj n i)) * (k' * e) := by
    rw [h1, h2]; group
  obtain ⟨J, hJ⟩ := reps hfin hk ((KO v n).mul_mem hk' he) e0
  exact ⟨_, _, J, hk, (KO v n).mul_mem hk' he, e0, hJ⟩

end HeckeCosetSatake

theorem HeckeCosetSatake.localHeckeOperators_holds : HkL := fun K _ _ n v => by
  have hko : KO v n = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  refine ⟨hko, ?_, ⟨SymplecticTransfer.unif v, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif⟩, fun ϖ hϖ i hi => ?_⟩
  · rw [hko]; exact SymplecticTransfer.integralGLSubgroup_open
  obtain ⟨k1, k2, J, h1, h2, e, hJ⟩ := HeckeCosetSatake.exists_heckeDoubleCoset_reps ϖ hϖ i hi
  refine ⟨by rw [HeckeCosetSatake.orbit_eq h1 h2 e hJ]; exact Finset.finite_toSet _, fun ρ α y hα hy => ?_⟩
  have es : (AutomorphicRepresentationsGL.ms α).esymm i = ∑ S ∈ Finset.powersetCard i Finset.univ, ∏ a ∈ S, α a := Finset.esymm_map_val _ _ _
  rw [HeckeCosetSatake.orbit_sum ρ.π hy h1 h2 e hJ, UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hα hi (hko ▸ hJ) y (hko ▸ hy), HeckeCosetSatake.delta i hi, es]
  push_cast; rfl
end RamanujanSelberg
end
end
section
namespace RamanujanSelberg
theorem hkL : HkL := HeckeCosetSatake.localHeckeOperators_holds
theorem linkedFormLocalComparison_holds : LinkedFormLocalComparison := HeckeCosetSatake.locD0
end RamanujanSelberg
end
