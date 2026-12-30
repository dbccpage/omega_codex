import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Type} [NontriviallyNormedField H]

def baseFieldToCompletion : maxUnramified p →+* completedMaxUnramified p :=
  ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (maxUnramified p).val.toRingHom).codRestrict (completedMaxUnramified p)
    (fun a => Subfield.le_topologicalClosure _ (Subfield.mem_map.2 ⟨(a : PadicAlgCl p), a.2, rfl⟩))

theorem baseFieldToCompletion_coe (a : maxUnramified p) :
    ((baseFieldToCompletion a : completedMaxUnramified p) : ℂ_[p]) = algebraMap (PadicAlgCl p) ℂ_[p] (a : PadicAlgCl p) :=
  rfl

theorem baseFieldToCompletion_alg (q : ℚ_[p]) :
    baseFieldToCompletion (algebraMap ℚ_[p] (maxUnramified p) q) = padicToCompletedUnramified q := by
  apply Subtype.ext
  show algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ_[p] (PadicAlgCl p) q) = algebraMap ℚ_[p] ℂ_[p] q
  rw [← IsScalarTower.algebraMap_apply]

variable (Cl : CompletedAlgClosure p H) (iK : completedMaxUnramified p →+* H)

def baseFieldToCompletedClosure : maxUnramified p →+* Cl.F.Cp := Cl.iH.comp (iK.comp baseFieldToCompletion)

def padicAlgClEmbedding : PadicAlgCl p →+* Cl.F.Cp :=
  letI : Algebra (maxUnramified p) Cl.F.Cp := (baseFieldToCompletedClosure Cl iK).toAlgebra
  (IsAlgClosed.lift (R := maxUnramified p) (S := PadicAlgCl p) (M := Cl.F.Cp)).toRingHom

theorem padicAlgClEmbedding_K0 (a : maxUnramified p) :
    padicAlgClEmbedding Cl iK (a : PadicAlgCl p) = Cl.iH (iK (baseFieldToCompletion a)) := by
  letI : Algebra (maxUnramified p) Cl.F.Cp := (baseFieldToCompletedClosure Cl iK).toAlgebra
  exact (IsAlgClosed.lift (R := maxUnramified p) (S := PadicAlgCl p) (M := Cl.F.Cp)).commutes a

theorem padicAlgClEmbedding_alg (q : ℚ_[p]) :
    padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) q) = Cl.iH (iK (padicToCompletedUnramified q)) := by
  have h := padicAlgClEmbedding_K0 Cl iK (algebraMap ℚ_[p] (maxUnramified p) q)
  rw [baseFieldToCompletion_alg] at h
  exact h

variable {iK}

theorem padicAlgClEmbedding_norm (hiK : ∀ x, ‖iK x‖ = ‖x‖) (a : PadicAlgCl p) :
    ‖padicAlgClEmbedding Cl iK a‖ = ‖a‖ := by
  let f : AbsoluteValue (PadicAlgCl p) ℝ :=
    { toFun := fun x => ‖padicAlgClEmbedding Cl iK x‖
      map_mul' := fun x y => by simp only [map_mul, norm_mul]
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp only [norm_eq_zero, map_eq_zero]
      add_le' := fun x y => by simp only [map_add]; exact norm_add_le _ _ }
  have h := spectralNorm_unique_field_norm_ext (K := ℚ_[p]) (f := f) (fun q => by
    show ‖padicAlgClEmbedding Cl iK (algebraMap ℚ_[p] (PadicAlgCl p) q)‖ = ‖q‖
    rw [padicAlgClEmbedding_alg, Cl.iH_norm, hiK]
    exact padicComplex_norm_algebraMap q) a
  exact h

theorem padicAlgClEmbedding_cont (hiK : ∀ x, ‖iK x‖ = ‖x‖) : Continuous (padicAlgClEmbedding Cl iK) :=
  (AddMonoidHomClass.isometry_of_norm _ (padicAlgClEmbedding_norm Cl hiK)).continuous

def padicComplexEmbedding (hiK : ∀ x, ‖iK x‖ = ‖x‖) : ℂ_[p] →+* Cl.F.Cp :=
  UniformSpace.Completion.extensionHom (padicAlgClEmbedding Cl iK) (padicAlgClEmbedding_cont Cl hiK)

theorem padicComplexEmbedding_coe (hiK : ∀ x, ‖iK x‖ = ‖x‖) (a : PadicAlgCl p) :
    padicComplexEmbedding Cl hiK (a : ℂ_[p]) = padicAlgClEmbedding Cl iK a :=
  UniformSpace.Completion.extensionHom_coe _ _ a

theorem padicComplexEmbedding_cont (hiK : ∀ x, ‖iK x‖ = ‖x‖) : Continuous (padicComplexEmbedding Cl hiK) :=
  UniformSpace.Completion.continuous_extension

theorem padicComplexEmbedding_norm (hiK : ∀ x, ‖iK x‖ = ‖x‖) (x : ℂ_[p]) :
    ‖padicComplexEmbedding Cl hiK x‖ = ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (padicComplexEmbedding_cont Cl hiK)) continuous_norm
  | ih a => rw [padicComplexEmbedding_coe, PadicComplex.norm_extends, padicAlgClEmbedding_norm Cl hiK]

theorem padicComplexEmbedding_K (hiK : ∀ x, ‖iK x‖ = ‖x‖) (x : completedMaxUnramified p) :
    padicComplexEmbedding Cl hiK (x : ℂ_[p]) = Cl.iH (iK x) := by
  have hx : (x : ℂ_[p]) ∈ closure
      (((maxUnramified p).toSubfield.map (algebraMap (PadicAlgCl p) ℂ_[p]) : Subfield ℂ_[p]) :
        Set ℂ_[p]) := x.2
  refine eq_of_forall_dist_le (fun ε hε => ?_)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (half_pos hε)
  obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.1 hy
  let k : maxUnramified p := ⟨a, ha⟩
  have e1 : padicComplexEmbedding Cl hiK (algebraMap (PadicAlgCl p) ℂ_[p] a) =
      Cl.iH (iK (baseFieldToCompletion k)) := by
    rw [← PadicComplex.coe_eq, padicComplexEmbedding_coe]
    exact padicAlgClEmbedding_K0 Cl iK k
  have e2 : ‖padicComplexEmbedding Cl hiK (x : ℂ_[p]) - padicComplexEmbedding Cl hiK (algebraMap (PadicAlgCl p) ℂ_[p] a)‖
      = dist (x : ℂ_[p]) (algebraMap (PadicAlgCl p) ℂ_[p] a) := by
    rw [← map_sub, padicComplexEmbedding_norm, dist_eq_norm]
  have e3 : ‖Cl.iH (iK (baseFieldToCompletion k)) - Cl.iH (iK x)‖ =
      dist (x : ℂ_[p]) (algebraMap (PadicAlgCl p) ℂ_[p] a) := by
    rw [← map_sub, ← map_sub, Cl.iH_norm, hiK, norm_coe_completedMaxUnramified, dist_comm, dist_eq_norm]
    rfl
  calc dist (padicComplexEmbedding Cl hiK (x : ℂ_[p])) (Cl.iH (iK x))
      ≤ dist (padicComplexEmbedding Cl hiK (x : ℂ_[p])) (padicComplexEmbedding Cl hiK (algebraMap (PadicAlgCl p) ℂ_[p] a))
        + dist (padicComplexEmbedding Cl hiK (algebraMap (PadicAlgCl p) ℂ_[p] a)) (Cl.iH (iK x)) :=
        dist_triangle _ _ _
    _ = dist (x : ℂ_[p]) (algebraMap (PadicAlgCl p) ℂ_[p] a) +
        dist (x : ℂ_[p]) (algebraMap (PadicAlgCl p) ℂ_[p] a) := by
        rw [dist_eq_norm, dist_eq_norm, e2, e1, e3]
    _ ≤ ε := by linarith

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
