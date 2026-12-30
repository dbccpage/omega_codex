import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.IntegralNorm
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.FiniteIndex
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.MatrixPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.CongruenceSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.LevelEstimate
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem traceClassFunctionApproximation_holds : TraceClassFunctionApproximation := by
  intro l p _ _ _ K _ E _ _ _ _ _ j W s hctx k
  obtain ⟨⟨⟨hcont, hinert⟩, h3⟩, -, -, hsq, hs2⟩ := hctx
  set c := ‖(l : EllAdicAlgClosure l)‖ with hcdef
  have hc0 : 0 < c := ellAdicAlgClosure_norm_ell_pos
  have hc1 : c < 1 := ellAdicAlgClosure_norm_ell_lt_one
  let M : HE.GK K →* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l) :=
    (j.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) E →+* Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)).toMonoidHom.comp
      ((Units.coeHom _).comp W)
  have hMa : ∀ g a b, M g a b = j ((W g : Matrix (Fin 2) (Fin 2) E) a b) := fun _ _ _ => rfl
  have hM3 : ∀ g, entriesNormLe (c ^ 3) (M g - 1) := by
    intro g a b
    have e : (M g - 1) a b = j ((W g : Matrix (Fin 2) (Fin 2) E) a b - (1 : Matrix (Fin 2) (Fin 2) E) a b) := by
      rw [Matrix.sub_apply, hMa, map_sub, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [e]
    exact norm_algHom_le_pow_of_inPowMulIntegralClosure j (h3 g a b)
  have hB : ∀ g, entriesNormLe 1 (M g) := fun g =>
    entriesNormLe_of_sub (pow_le_one₀ hc0.le hc1.le) (hM3 g)
  have hr : 0 < c ^ (k + 2) := pow_pos hc0 _
  let N := congruenceNormalSubgroup M hB (c ^ (k + 2)) hr
  have hNn : N.Normal := congruenceNormalSubgroup_normal M hB _ hr
  have hj : Continuous j := IsModuleTopology.continuous_of_linearMap j.toLinearMap
  have hopen : IsOpen (N : Set (HE.GK K)) := by
    have e : (N : Set (HE.GK K)) = ⋂ a, ⋂ b, {g | ‖(M g - 1) a b‖ < c ^ (k + 2)} := by
      ext g; simp [N, congruenceNormalSubgroup_mem, entriesNormLt]
    rw [e]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    refine isOpen_lt ?_ continuous_const
    have : (fun g => ‖(M g - 1) a b‖) =
        fun g => ‖j ((W g : Matrix (Fin 2) (Fin 2) E) a b) - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) a b‖ := by
      funext g; rw [Matrix.sub_apply, hMa]
    rw [this]
    exact ((hj.comp (hcont a b)).sub continuous_const).norm
  have hfi : N.FiniteIndex := absoluteGaloisGroup_finiteIndex_of_isOpen N hopen
  have hfin : Finite (HE.GK K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨N, hNn, Fintype.ofFinite _, hopen, ?_, ?_, ?_⟩
  · intro w hw i hi
    show entriesNormLt _ (M i - 1)
    have : M i = 1 := by
      show ((j.toRingHom.mapMatrix) (W i : Matrix (Fin 2) (Fin 2) E)) = 1
      rw [hinert w hw i hi, Units.val_one, map_one]
    rw [this, sub_self]
    intro a b; simpa using hr
  · intro a
    induction a using QuotientGroup.induction_on with | H g => ?_
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    show entriesNormLt _ (M (g ^ l ^ k) - 1)
    rw [map_pow]
    refine entriesNormLt_of_le ?_ (entriesNormLe_pow_prime_pow_sub_one (by norm_num) (M g) (hM3 g) k)
    exact pow_lt_pow_right_of_lt_one₀ hc0 hc1 (by omega)
  · have hy : ∀ g, y0 j W s g = Matrix.trace (M g) / (s g : EllAdicAlgClosure l) := by
      intro g
      simp only [y0]
      congr 1
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, hMa, hMa]
    have hdet : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = Matrix.det (M g) := by
      intro g; rw [hsq g]; exact RingHom.map_det j.toRingHom _
    let rep : HE.GK K ⧸ N → HE.GK K ⧸ N := fun a => Classical.epsilon (fun b => IsConj a b)
    have hrep : ∀ a, IsConj a (rep a) := fun a => Classical.epsilon_spec ⟨a, IsConj.refl a⟩
    have hrepc : ∀ a a', IsConj a a' → rep a = rep a' := by
      intro a a' h
      show Classical.epsilon _ = Classical.epsilon _
      congr 1
      funext x
      exact propext ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
    refine ⟨fun a => y0 j W s (Quotient.out (rep a)), ?_, ?_⟩
    · intro a b
      simp only
      rw [hrepc (b * a * b⁻¹) a (isConj_iff.2 ⟨b⁻¹, by group⟩)]
    · intro g
      obtain ⟨β, hβ⟩ := isConj_iff.1 (hrep (QuotientGroup.mk g))
      set h := Quotient.out β
      set g' := Quotient.out (rep (QuotientGroup.mk g))
      have hmk : (QuotientGroup.mk (h * g * h⁻¹) : HE.GK K ⧸ N) = QuotientGroup.mk g' := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        simp only [h, g', QuotientGroup.out_eq']
        exact hβ
      have hn := QuotientGroup.eq.1 hmk
      set n := (h * g * h⁻¹)⁻¹ * g'
      have hg' : g' = (h * g * h⁻¹) * n := by simp only [n, mul_inv_cancel_left]
      have hest := norm_traceRatio_mul_sub_le_pow M s hB hs2 hdet k (h * g * h⁻¹) n hn
      rw [← hg', trace_div_conj_eq] at hest
      show ‖y0 j W s g - y0 j W s g'‖ ≤ _
      rw [hy, hy, norm_sub_rev]
      exact hest

end FunctionFieldLFunctionRoots
end G
end PadicSections
