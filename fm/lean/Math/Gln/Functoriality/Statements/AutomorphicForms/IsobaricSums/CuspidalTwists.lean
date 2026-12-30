import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.TransferStatements
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.IsobaricSumAutomorphicOfInputs
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem parR_tw (π : Cusp K (Fin n)) (t : ℝ) (w : RP K) :
    (π.twAbs t).parR w = (π.parR w).map fun a => (a.1, a.2 + t) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).2.2.2.1 χ false 0 t fun y => ?_, TotallyRealFunctoriality.tensorParameter_absChar]
  rw [hχ, show abI (adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
    simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  simp [chR]
theorem complexParameter_twist_abs (π : Cusp K (Fin n)) (t : ℝ) (w : CP K) :
    (π.twAbs t).parC w = (π.parC w).map fun a => (a.1, a.2 + (t : ℂ)) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.2.1 χ 0 t fun y => ?_]
  · simp
  rw [hχ, show abI (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
    simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
  rfl
theorem holomorphicExponents_shift (φ : Multiset (ℤ × ℂ)) (t : ℂ) :
    pz (φ.map fun a => (a.1, a.2 + t)) = (pz φ).map fun z => z + t := by
  simp only [pz, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]; ring
theorem antiholomorphicExponents_shift (φ : Multiset (ℤ × ℂ)) (t : ℂ) :
    antiholomorphicExponents (φ.map fun a => (a.1, a.2 + t)) = (antiholomorphicExponents φ).map fun z => z + t := by
  simp only [antiholomorphicExponents, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]; ring
theorem restrictRealToComplex_shift (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (t : ℝ) :
    restrictRealParameterToComplex (φ.map fun a => (a.1, a.2 + t)) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + (t : ℂ)) := by
  simp only [restrictRealParameterToComplex, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, y⟩ <;> simp <;> push_cast <;> ring_nf <;> simp
theorem inf_tw (π : Cusp K (Fin n)) (x : ℝ) (τ : K →+* ℂ) :
    (π.twAbs x).inf τ = (π.inf τ).map fun z => z + (x : ℂ) := by
  unfold Cusp.inf
  split_ifs
  · rw [parR_tw, restrictRealToComplex_shift, holomorphicExponents_shift]
  · rw [complexParameter_twist_abs, holomorphicExponents_shift]
  · rw [complexParameter_twist_abs, antiholomorphicExponents_shift]
theorem sat_tw (π : Cusp K (Fin n)) (v : RamanujanSelberg.Pl K) (x : ℝ) (hs : (π.loc v).Sph) :
    ((π.twAbs x).loc v).Sph ∧
      RamanujanSelberg.satR (π.twAbs x) v = (RamanujanSelberg.satR π v).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-x) : ℝ) := by
  obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K n (π.twAbs x) v).2.2.1 _ ((LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.1 (x : ℂ))
  have hs' : ((π.twAbs x).loc v).Sph := by
    obtain ⟨y, hy, hk⟩ := hs
    let y' : ((π.loc v).tw (x : ℂ)).Y := y
    refine ⟨e y', fun h => hy (e.injective (h.trans e.map_zero.symm)), fun k hk' => ?_⟩
    rw [← he k y']
    show e ((‖k.val.det‖ : ℂ) ^ (x : ℂ) • (π.loc v).π k y) = e y'
    rw [hk k hk', SymplecticTransfer.norm_det_integralGLSubgroup hk', Complex.ofReal_one, Complex.one_cpow, one_smul]
  refine ⟨hs', ?_⟩
  obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨-, -, h1', h2'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n (π.twAbs x) v
  obtain ⟨t, ht⟩ := h1.1 hs
  obtain ⟨α, hα⟩ := h1'.1 hs'
  rw [h2 t ht, h2' α hα, RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs ht hα, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have hq : (0 : ℝ) < RamanujanSelberg.q v := by
    have := SymplecticTransfer.one_lt_residueCard₇ v
    exact lt_trans one_pos this
  have hq0 : ((RamanujanSelberg.q v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [Function.comp]
  rw [Complex.ofReal_cpow hq.le]
  show α i = α i * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (x : ℂ) * ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((-x : ℝ)) : ℂ)
  rw [mul_assoc, ← Complex.cpow_add _ _ hq0]
  push_cast
  simp
end IsobaricSumTheory.IsobaricSumAutomorphicOfInputs
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.IsobaricSumAutomorphicOfInputs
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem hasInfinitesimalCharacterAt_of (E : RamanujanSelberg.G K n ≃ₜ* AutomorphicRepresentationsGL.GA K (Fin n)) (hE : RamanujanSelberg.IsAdelicModelComparison E) (σ : AutomorphicRepresentation.Rep K n) (π : Cusp K (Fin n))
    (hW : σ.W = ⊥) (hV : (σ.V : Set (AutomorphicRepresentation.AdelicFunction K n)) = (fun φ => φ ∘ E) '' π.fin) (τ : K →+* ℂ) :
    IsobaricSumTheory.HasInfinitesimalCharacterAt σ τ (π.inf τ) := by
  have key : ∀ φ ∈ σ.V, RamanujanSelberg.HasInfinitesimalCharacter τ φ (π.inf τ) := by
    intro φ hφ
    have hφ' : φ ∈ (σ.V : Set (AutomorphicRepresentation.AdelicFunction K n)) := hφ
    rw [hV] at hφ'
    obtain ⟨ψ, hψ, rfl⟩ := hφ'
    exact (RamanujanSelberg.infE RamanujanSelberg.isoB K n E ψ τ _ hE).2 (RamanujanSelberg.fin_inf K n π ψ hψ τ)
  obtain ⟨φ₀, hφ₀, -⟩ := SetLike.exists_of_lt σ.irr.2.2.1
  refine ⟨fun e => ⟨((key φ₀ hφ₀).1 e).1, fun u φ hφ => ?_⟩, fun e hc hτ => ⟨((key φ₀ hφ₀).2 e hc hτ).1, fun u φ hφ => ?_⟩⟩
  · rw [hW, Submodule.mem_bot, sub_eq_zero]
    funext g
    rw [((key φ hφ).1 e).2.2 u g]
    rfl
  · rw [hW, Submodule.mem_bot, sub_eq_zero]
    funext g
    rw [((key φ hφ).2 e hc hτ).2.2 u g]
    rfl
theorem rep_of (hUp : AutomorphicRepComparison.UpR) (hOf : AutomorphicRepComparison.FiniteVectorModuleTransfer) (f : RamanujanSelberg.Form K) (x : ℝ) :
    ∃ σ : AutomorphicRepresentation.Rep K f.n, σ.Cuspidal ∧ σ.HasCentralExponent₃ x ∧
      (∀ v a, RamanujanSelberg.Sat v f.φ a → σ.HasSatakeParameters v (a.map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-x) : ℝ))) ∧
      ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → IsobaricSumTheory.HasInfinitesimalCharacterAt σ τ (l.map fun z : ℂ => z + x) := by
  obtain ⟨π, hu, hL⟩ := RamanujanSelberg.down K f
  obtain ⟨E, hE⟩ := RamanujanSelberg.exists_adelicModelComparison K f.n
  obtain ⟨σ, hσ⟩ := hUp K f.n E hE f.pos (π.twAbs x)
  obtain ⟨hc, hV, -, hX, -, hS, -⟩ := hOf K f.n E hE f.pos σ (π.twAbs x) hσ
  refine ⟨σ, hc, (hX x).2 ?_, fun v a ha => ?_, fun τ l hl => ?_⟩
  · rw [AutomorphicRepresentationsGL.twAbs_add, show ((x : ℝ) : ℂ) + ((-x : ℝ) : ℂ) = 0 by push_cast; ring, AutomorphicRepresentationsGL.twAbs_zero]
    exact hu
  · obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K f.n f.φ π v hL).1 a ha
    obtain ⟨h3, h4⟩ := sat_tw π v x h1
    exact (hS v _).2 ⟨h3, by rw [h4, h2]⟩
  · rw [← hL.2 τ l hl, ← inf_tw]
    exact hasInfinitesimalCharacterAt_of E hE σ _ hσ.1 hV τ
end IsobaricSumTheory.IsobaricSumAutomorphicOfInputs
namespace IsobaricSumTheory
theorem cuspidal_twists_holds : IsobaricSumTheory.IsobaricSumAutomorphicOfInputs := by
  intro h0 h2 hUp hOf hL hIC F _ _ S
  choose σ hσ using fun i => IsobaricSumAutomorphicOfInputs.rep_of hUp hOf (S.f i) (S.x i)
  obtain ⟨-, P, hP, hPs⟩ := hL F S.r (fun i => (S.f i).n) σ fun i => (hσ i).1
  refine ⟨P, ⟨σ, hP, fun i => hσ i⟩, ?_, ?_⟩
  · rintro v a ⟨b, hb, rfl⟩
    exact hPs v _ fun i => (hσ i).2.2.1 v _ (hb i)
  · rintro τ l ⟨b, hb, rfl⟩
    exact hIC F S.r _ σ P (fun i => (hσ i).1) hP τ _ fun i => (hσ i).2.2.2 τ _ (hb i)
end IsobaricSumTheory
end
end
