import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace IsFiniteVectorModuleOf
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem mem_pullbackSubmodule_iff_exists_comp {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {U : Submodule ℂ (Fa K n)} {φ : RamanujanSelberg.G K n → ℂ} :
    φ ∈ pl e U ↔ ∃ ψ ∈ U, ψ ∘ e = φ := by
  simp only [pl, Submodule.mem_map]; rfl

theorem pullbackSubmodule_bot (e : RamanujanSelberg.G K n ≃ₜ* GK K n) : pl e (⊥ : Submodule ℂ (Fa K n)) = ⊥ := Submodule.map_bot _

theorem isCuspidalFunction_of_mem (π : Cusp K (Fin n)) {φ : Fa K n} (h : φ ∈ π.1) : IsCuspidalFunction φ := fun g => by
  obtain ⟨-, μ, D, -, -, hc⟩ := π.2
  exact (hc.1.1 (Submodule.mem_map_of_mem (π.rinv g _ h))).2.2.2

theorem unit_iff (π : Cusp K (Fin n)) {om : Hecke K} (h : π.IsCC om) :
    π.Unitary ↔ ∀ z, ‖(om.χ z : ℂ)‖ = 1 := by
  refine ⟨fun u z => RankinSelbergTheory.UnitaryExponents.norm_centralCharacter_eq_one_of_unitary u h z, fun hn => ?_⟩
  obtain ⟨⟨s, hs⟩, -⟩ := π.2
  refine ⟨s, ?_, hs⟩
  obtain ⟨φ, p, g, q⟩ := π.exists_ne
  have a := mul_left_injective₀ q ((h φ p _ g).symm.trans (hs φ p 1 g))
  have := hn (aI 1)
  rw [a, Complex.norm_exp] at this
  simpa using this

theorem sph_of_fix (π : Cusp K (Fin n)) (v : Pl K) {φ : Fa K n} (hφ : φ ∈ π.fin) (h0 : φ ≠ 0)
    (hf : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) : (π.loc v).Sph := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  have V := D.split LocalHarmonicAnalysis.NumberFieldFlath.tp (LocalHarmonicAnalysis.NumberFieldFlath.isLocalProductRight_finitePlace v) {a | a.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (SymplecticTransfer.IntegralGLSubgroup v _) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
    (fun _ h => h) (fun _ => LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral) fun k hk =>
      ⟨⟨k * (finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v k))⁻¹, by simp [MonoidHom.mem_ker, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self]⟩,
        mul_mem hk (inv_mem (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral ((LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.1 hk).2 v))), LocalHarmonicAnalysis.NumberFieldFlath.cA v k,
        (LocalHarmonicAnalysis.NumberFieldFlath.mem_adelicCompact_iff_components.1 hk).2 v, by simp⟩
  obtain ⟨hl, j, j0, j1, j2⟩ := (LocalHarmonicAnalysis.locAll.1 K n π v).1
  obtain ⟨y, y0, hy⟩ := V.2 (π.loc v) j hl j0 j1 j2 (D.i ⟨φ, hφ.1⟩)
    (fun e => h0 (congrArg Subtype.val (D.inj (e.trans (map_zero _).symm)))) fun k hk => by
      have e := D.eqv (finitePlaceEmbeddingGL v k) ⟨φ, hφ.1⟩
      rw [LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)] at e
      have e2 : (⟨rt (finitePlaceEmbeddingGL v k) φ, π.rinv _ _ hφ.1⟩ : π.1) = ⟨φ, hφ.1⟩ := Subtype.ext (hf k hk)
      rw [e2] at e
      simpa using e.symm
  exact ⟨y, y0, hy⟩

theorem sat_iff (π : Cusp K (Fin n)) (hU : (fin π : Set (Fa K n)) = π.fin) (v : Pl K) (a : Multiset ℂ) :
    HasSubquotientSatakeParameter ⊥ (fin π) v a ↔ (π.loc v).Sph ∧ RamanujanSelberg.satR π v = a := by
  obtain ⟨hko, hop, ⟨ϖ₀, hϖ₀⟩, hh⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨hg, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  constructor
  · rintro ⟨hc, φ, hφ, h0, hf, he⟩
    have hφ' : φ ∈ π.fin := hU ▸ (show φ ∈ (fin π : Set (Fa K n)) from hφ)
    have h0' : φ ≠ 0 := by simpa using h0
    have hf' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ := fun k hk => hf k (hko ▸ hk)
    have sp := sph_of_fix π v hφ' h0' hf'
    obtain ⟨α, hα⟩ := hsph.1 sp
    refine ⟨sp, ?_⟩
    rw [hsat α hα]
    refine RamanujanSelberg.HeckeCosetSatake.vieta (by simp [hc]) fun i hi => ?_
    have hi' : i ≤ n := by simpa using hi
    obtain ⟨g, hg0⟩ := Function.ne_iff.1 h0'
    have e1 := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα φ hφ' hf' ϖ₀ hϖ₀ i hi' g
    have e2 := congrFun (sub_eq_zero.1 (Submodule.mem_bot ℂ |>.1 (he ϖ₀ hϖ₀ i hi'))) g
    have e3 : ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * (AutomorphicRepresentationsGL.ms α).esymm i) * φ g =
        ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) * φ g := e1.symm.trans e2
    have q0 : ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i))) ≠ 0 := by
      have : 0 < RamanujanSelberg.q v := SymplecticTransfer.residueCard_pos₃ v
      exact pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 this).ne')
    exact mul_left_cancel₀ q0 (mul_right_cancel₀ hg0 e3)
  · rintro ⟨sp, rfl⟩
    obtain ⟨α, hα⟩ := hsph.1 sp
    rw [hsat α hα]
    obtain ⟨ψ, hψ, h0, hfix⟩ := RamanujanSelberg.upV K n π
    have hf' : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) ψ = ψ := hfix v sp
    refine ⟨by simp, ψ, (show ψ ∈ (fin π : Set (Fa K n)) from hU ▸ hψ), by simpa using h0,
      fun k hk => hf' k (hko ▸ hk), fun ϖ hϖ i hi => ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
    funext g
    exact RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ hf' ϖ hϖ i hi g

theorem loc_iff (π : Cusp K (Fin n)) (hU : (fin π : Set (Fa K n)) = π.fin) (v : Pl K)
    (h6 : ∃ j : (π.loc v).Y →ₗ[ℂ] Fa K n, j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧
      ∀ g y, j ((π.loc v).π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) (σ : Rp (GLv (Fin n) v)) (hσ : σ.Good) :
    IsSubquotientLocalComponent ⊥ (fin π) v σ.π ↔ IsIsomorphicRep σ (π.loc v) := by
  constructor
  · rintro ⟨T, ⟨y, hy⟩, h⟩
    refine (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.1 σ ⟨hσ, T, fun e => hy (by simp [e]), fun y => ?_,
      fun g y => sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((h y).2 g))⟩
    have : T y ∈ (fin π : Set (Fa K n)) := (h y).1
    rw [hU] at this
    exact this.1
  · rintro ⟨e, he⟩
    obtain ⟨j, j0, j1, j2⟩ := h6
    refine ⟨j ∘ₗ e.toLinearMap, ?_, fun y => ⟨?_, fun g => ?_⟩⟩
    · obtain ⟨y, hy⟩ : ∃ y, j y ≠ 0 := by
        by_contra c
        push Not at c
        exact j0 (LinearMap.ext c)
      exact ⟨e.symm y, by simpa using hy⟩
    · exact (show j (e y) ∈ (fin π : Set (Fa K n)) from hU ▸ j1 _)
    · rw [Submodule.mem_bot, sub_eq_zero]
      simp [he, j2]

theorem diff_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {π : Cusp K (Fin n)} (h : RamanujanSelberg.JOk j π)
    {φ : Fa K n} (hφ : φ ∈ π.fin) (X : Matrix (Fin n) (Fin n) 𝕜) (g : GK K n) :
    DifferentiableAt ℝ (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0 := by
  refine Submodule.span_induction (p := fun x _ => DifferentiableAt ℝ (fun t : ℝ => x (g * j (matrixExpGL X t))) 0)
    ?_ (by simp) (fun a b _ _ ha hb => ha.add hb) (fun c a _ ha => ha.const_smul c) (h.2 hφ)
  rintro _ ⟨M, T, hM, hT, hf, f, hfM, rfl⟩
  exact ((hT f hfM).2.2 X g).differentiableAt

theorem recv_iff {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {π : Cusp K (Fin n)} (h : RamanujanSelberg.JOk j π)
    (hU : (fin π : Set (Fa K n)) = π.fin)
    (h6 : ∀ P, IsGK P → Maps j P π.1 → π.fin ⊆ Submodule.span ℂ
      {φ | ∃ T, IsGKModuleMap j P π.1 T ∧ (∀ f ∈ P, T f ∈ π.fin) ∧ φ ∈ P.map T})
    (P : Submodule ℂ (GLFin n 𝕜 → ℂ)) (hP : IsGK P) :
    SubquotientReceivesModule ⊥ (fin π) j (P : Set (GLFin n 𝕜 → ℂ)) ↔ Maps j P π.1 := by
  have hm : ∀ {φ : Fa K n}, φ ∈ fin π → φ ∈ π.fin := fun {φ} hφ =>
    hU ▸ (show φ ∈ (fin π : Set (Fa K n)) from hφ)
  constructor
  · rintro ⟨T, ⟨f, hf, h0⟩, hT⟩
    refine ⟨T, fun f hf => ⟨(hm (hT f hf).1).1, fun k hk => sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hT f hf).2.1 k hk)),
      fun X g => ?_⟩, f, hf, by simpa using h0⟩
    have e := congrFun (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 ((hT f hf).2.2 X))) g
    rw [e]
    exact (diff_of h (hm (hT f hf).1) X g).hasDerivAt
  · intro hM
    obtain ⟨φ, hφ, h0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
    obtain ⟨T, hT, hf, f, hfP, e0⟩ : ∃ T, IsGKModuleMap j P π.1 T ∧ (∀ f ∈ P, T f ∈ π.fin) ∧ ∃ f ∈ P, T f ≠ 0 := by
      by_contra c
      push Not at c
      refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (h6 P hP hM hφ))
      rintro _ ⟨T, a, b, f, hf, rfl⟩
      exact c T a b f hf
    refine ⟨T, ⟨f, hfP, by simpa using e0⟩, fun f hf' => ⟨?_, fun k hk => ?_, fun X => ?_⟩⟩
    · exact (show T f ∈ (fin π : Set (Fa K n)) from hU ▸ hf f hf')
    · rw [Submodule.mem_bot, sub_eq_zero]; exact (hT f hf').2.1 k hk
    · rw [Submodule.mem_bot, sub_eq_zero]
      funext g
      exact ((hT f hf').2.2 X g).deriv.symm

theorem norm_c (x : ℝ) (g : GK K n) : ‖(abI (adelicDet g) : ℂ) ^ (x : ℂ)‖ = abI (adelicDet g) ^ x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ _), Complex.ofReal_re]

theorem centralCharacter_norm_iff_twist_unitary (hn : 0 < n) (π : Cusp K (Fin n)) (x : ℝ) {om : Hecke K} (hom : π.IsCC om)
    (hU : (fin π : Set (Fa K n)) = π.fin)
    (hU' : (fin (π.twAbs (-x : ℝ)) : Set (Fa K n)) = (π.twAbs (-x : ℝ)).fin)
    (h0 : fin (π.twAbs (-x : ℝ)) ≠ ⊥) (ht : fin (π.twAbs (-x : ℝ)) = tw (-x) (fin π)) :
    (∀ z, ‖(om.χ z : ℂ)‖ = abI z ^ (n * x)) ↔ (π.twAbs (-x : ℝ)).Unitary := by
  obtain ⟨om', h'⟩ := (π.twAbs (-x : ℝ)).exists_cc
  rw [unit_iff _ h']
  obtain ⟨ψ, hψ, ψ0⟩ := (Submodule.ne_bot_iff _).1 h0
  have hψ' : ψ ∈ (π.twAbs (-x : ℝ)).1 :=
    (show ψ ∈ (π.twAbs (-x : ℝ)).fin from hU' ▸ (show ψ ∈ (fin (π.twAbs (-x : ℝ)) : Set (Fa K n)) from hψ)).1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 ψ0
  rw [ht] at hψ
  obtain ⟨φ, hφ, rfl⟩ := hψ
  have hφ1 : φ ∈ π.1 := (show φ ∈ π.fin from hU ▸ (show φ ∈ (fin π : Set (Fa K n)) from hφ)).1
  have key : ∀ z, ‖(om'.χ z : ℂ)‖ = abI z ^ (-(n * x)) * ‖(om.χ z : ℂ)‖ := fun z => by
    have e1 := h' _ hψ' z g
    simp only [mulFn, LinearMap.coe_mk, AddHom.coe_mk] at e1 hg
    rw [hom φ hφ1 z g] at e1
    have e2 := congrArg (fun c : ℂ => ‖c‖) e1
    simp only [norm_mul] at e2
    have hg' : ((abI (adelicDet g) : ℂ) ^ ((-x : ℝ) : ℂ)) * φ g ≠ 0 := hg
    have hD := ideleNorm_pos₂ (adelicDet g)
    have ha := ideleNorm_pos₂ z
    rw [norm_c, norm_c, adelicDet_mul, ideleNorm_mul₃, adelicDet_adelicScalar, idelicNorm_pow, Fintype.card_fin,
      Real.mul_rpow (pow_pos ha _).le hD.le] at e2
    have p0 : ‖φ g‖ ≠ 0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul hg')
    have p1 : abI (adelicDet g) ^ (-x) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    have e3 : (abI z ^ n) ^ (-x) = abI z ^ (-(n * x)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; congr 1; ring
    rw [e3] at e2
    have : (‖(om'.χ z : ℂ)‖ - abI z ^ (-(n * x)) * ‖(om.χ z : ℂ)‖) * (abI (adelicDet g) ^ (-x) * ‖φ g‖) = 0 := by
      linear_combination -e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero p1 p0))
  constructor
  · intro h z
    rw [key, h, ← Real.rpow_add (ideleNorm_pos₂ z)]; simp
  · intro h z
    have := key z
    rw [h z] at this
    have p := Real.rpow_pos_of_pos (ideleNorm_pos₂ z) (-(n * x))
    rw [Real.rpow_neg (ideleNorm_pos₂ z).le] at this p
    have p' := inv_pos.1 p
    field_simp at this
    linarith
end IsFiniteVectorModuleOf
end AutomorphicRepComparison
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
theorem asOf : AsOf := by
  intro h0 h1 h2 hU1 hU2 hU4 hU5 hU6 hTw K _ _ n e he hn ρ π ⟨hW, hV⟩
  have E1' := h1 h0 K n e he
  obtain ⟨-, E2'⟩ := h2 h0 K n e he
  obtain ⟨-, -, E3⟩ := E2' ⊥ (fin π)
  obtain ⟨eL, eR, eS, -, eC⟩ := E3 ρ (hW.trans (IsFiniteVectorModuleOf.pullbackSubmodule_bot e).symm) hV
  obtain ⟨f1, f2, f3, f4, f5⟩ := hU1 K n hn π
  have hm : ∀ {φ : Fa K n}, φ ∈ fin π → φ ∈ π.fin := fun {φ} hφ =>
    f1 ▸ (show φ ∈ (fin π : Set (Fa K n)) from hφ)
  obtain ⟨om, hom⟩ := π.exists_cc
  have hcc : HasHeckeCentralCharacter (fin π) om := fun φ hφ z g => hom φ (hm hφ).1 z g
  have eCc := eC rfl om hcc
  obtain ⟨l6, i6⟩ := hU6 K n hn π
  refine ⟨⟨hn, hW, fun φ hφ => ?_⟩, ?_, ?_, fun x => ?_, fun v σ hσ => ?_, fun v a => ?_, ?_⟩
  · rw [hV] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := IsFiniteVectorModuleOf.mem_pullbackSubmodule_iff_exists_comp.1 hφ
    have hA := ρ.aut (ψ ∘ e) (hV ▸ hφ)
    exact ((E1' ψ).2.2.2 ((E1' ψ).2.1.1 hA).1).2 (IsFiniteVectorModuleOf.isCuspidalFunction_of_mem π (hm hψ).1)
  · ext φ
    rw [hV, SetLike.mem_coe, IsFiniteVectorModuleOf.mem_pullbackSubmodule_iff_exists_comp]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨ψ, hm hψ, rfl⟩
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨ψ, (show ψ ∈ (fin π : Set (Fa K n)) from f1 ▸ hψ), rfl⟩
  · exact (eCc 0).2.trans (IsFiniteVectorModuleOf.unit_iff π hom).symm
  · have g1 := hU1 K n hn (π.twAbs (-x : ℝ))
    exact (eCc x).1.trans (IsFiniteVectorModuleOf.centralCharacter_norm_iff_twist_unitary hn π x hom f1 g1.1 g1.2.2.1 (f5 (-x)))
  · exact (eL v σ.Y σ.π).trans (IsFiniteVectorModuleOf.loc_iff π f1 v (l6 v) σ hσ)
  · exact (eS v a).trans (IsFiniteVectorModuleOf.sat_iff π f1 v a)
  · intro 𝕜 _ j P hP hQ
    refine (eR 𝕜 j P).trans ?_
    refine hQ (fun 𝕜 _ j => ∀ P, IsGK P → (SubquotientReceivesModule ⊥ (fin π) j (P : Set (GLFin n 𝕜 → ℂ)) ↔ Maps j P π.1)) ?_ P hP
    obtain ⟨ja, jb⟩ := RamanujanSelberg.jAll K n π
    exact ⟨fun w => IsFiniteVectorModuleOf.recv_iff (ja w) f1 (i6.1 w), fun w =>
      ⟨IsFiniteVectorModuleOf.recv_iff (jb w).1 f1 (i6.2 w).1, IsFiniteVectorModuleOf.recv_iff (jb w).2 f1 (i6.2 w).2⟩⟩
end AutomorphicRepComparison
end
end
