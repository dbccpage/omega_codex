import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.FourierTransform.IdelesAndIndices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cj (hc : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (y : G k n) : finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v ((gv v y)⁻¹ * x * gv v y) := by
  refine hc.ext _ _ ?_ fun w => ?_
  · rw [map_mul, map_mul, (hc.jF v _).1, (hc.jF v _).1, one_mul, mul_one]
  · by_cases h : w = v
    · subst h
      rw [map_mul, map_mul, (hc.jF w _).2.1, (hc.jF w _).2.1]
      group
    · rw [map_mul, map_mul, (hc.jF v _).2.2 w h, (hc.jF v _).2.2 w h, one_mul, mul_one]

theorem cj1 (hc : AdelicGLComponentProperties k n) (v : Pl k) (x : GL (Fin n) (v.adicCompletion k)) (y : G k n) (h : gv v y = 1) : finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v x := by
  have := cj hc v x y
  rwa [h, inv_one, one_mul, mul_one] at this

theorem sat_tr (hc : AdelicGLComponentProperties k n) (u : Pl k) (y : G k n) (hy : gv u y = 1) (φ : G k n → ℂ) (a : Multiset ℂ) (h : Sat u φ a) : Sat u (fun h => φ (h * y)) a := by
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (g * finitePlaceEmbedding u κ * y) = φ (g * y)
    rw [mul_assoc, cj1 hc u κ y hy, ← mul_assoc]
    exact h.2.1 κ hκ _
  · have e := h.2.2 ϖ hϖ i hi (g * y)
    show hecke u _ (fun h => φ (h * y)) g = _ * φ (g * y)
    rw [← e]
    unfold hecke
    refine finsum_congr fun h' => finsum_congr fun _ => ?_
    show φ (g * finitePlaceEmbedding u _ * y) = φ (g * y * finitePlaceEmbedding u _)
    rw [mul_assoc, cj1 hc u _ y hy, ← mul_assoc]

theorem split (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (g0 : G k n) : ∃ y x, g0 = y * x ∧ (∀ u ∉ S, gv u y = 1) ∧ IsTrivialAtInfinityAndOn S x := by
  obtain ⟨y, hy1, hy2⟩ := hc.ex (glInfiniteComponent g0) (fun u => if u ∈ S then gv u g0 else 1) (by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with u hu
    rw [if_neg (show u ∉ S from fun h => hu h)]
    exact one_mem _)
  exact ⟨y, y⁻¹ * g0, by group, fun u hu => by rw [hy2, if_neg hu], by rw [map_mul, map_inv, hy1, inv_mul_cancel],
    fun u hu => by rw [map_mul, map_inv, hy2, if_pos hu, inv_mul_cancel]⟩

theorem lev_tr (hb : AdeleComponentProperties k) (hkcj : GeneralLinearForms.LocalZetaFunction.CongruenceSubgroupConjugate) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hMd : IsModulus₂ (S : Set (Pl k)) M) (φ : G k n → ℂ) (hL : Lev Set.univ M φ) (y : G k n)
    (hy : ∀ u ∉ S, gv u y = 1) : ∃ M', IsModulus₂ (S : Set (Pl k)) M' ∧ Lev Set.univ M' (fun h => φ (h * y)) := by
  choose t' h1 h2 h3 using fun u => hkcj k u n (pv u M.val) (gv u y)⁻¹ (GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff.idele_component_ne_zero_fourier M u)
  obtain ⟨M', a1, a2, a3⟩ := GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff.exists_idele_with_components₂ hb 1 S t' (fun u _ => h1 u)
  refine ⟨M', ⟨by rw [a1]; simp, fun u => ?_, fun u hu => by rw [a3 u (fun h => hu h)]; simp⟩, fun κ g hκ => ?_⟩
  · by_cases hu : u ∈ S
    · rw [a2 u hu]; exact (h2 u).trans (hMd.2.1 u)
    · rw [a3 u hu]; simp
  · show φ (g * κ * y) = φ (g * y)
    have e : κ * y = y * (y⁻¹ * κ * y) := by group
    rw [mul_assoc, e, ← mul_assoc]
    refine hL _ _ ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun u => ?_⟩
    · have hk : glInfiniteComponent κ = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1))
      have h0 := hκ.1
      rw [hk] at h0
      rw [map_mul, map_mul, hk, map_inv, mul_one, inv_mul_cancel]
      exact h0
    · rw [map_mul, map_mul, map_inv]
      by_cases hu : u ∈ S
      · have := h3 u (gv u κ) ⟨(hκ.2.2 u).1, by rw [← a2 u hu]; exact (hκ.2.2 u).2⟩
        rw [inv_inv] at this
        exact this
      · rw [hy u hu, inv_one, one_mul, mul_one]
        refine ⟨(hκ.2.2 u).1, fun a b => ?_⟩
        have := (hκ.2.2 u).2 a b
        rw [a3 u hu] at this
        rw [hMd.2.2 u (fun h => hu h)]
        simpa using this

theorem local_factorisation_translate [AdeleTopologyProperties k] (hc : AdelicGLComponentProperties k n) (h1 : MirabolicExpansion.St_co1) (v : Pl k) (c : k) (φ : G k n → ℂ) w κ (y : G k n) (hF : WhittakerFactorsAtPlace₂ v c φ w κ) :
    WhittakerFactorsAtPlace₂ v c (fun h => φ (h * y)) (fun x => w (x * gv v y)) (fun h => κ (h * y)) :=
  ⟨fun h => by rw [(h1 k n c).rt 0 φ y h, hF.1, map_mul], fun x h => by
    show κ (h * finitePlaceEmbedding v x * y) = κ (h * y)
    rw [mul_assoc, cj hc, ← mul_assoc]
    exact hF.2 _ _⟩

end GeneralLinearForms.Proofs₂.CuspFormAdmissibility₂
