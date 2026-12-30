import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.FixedIntersection

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}

def ThetaZeroImageSubmodule (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
    (E' : Submodule X.Wk (Fin n → X.A)) : Submodule X.Wk (Fin n → X.A) :=
  Submodule.map (ThetaCoordwise X n0 x0 hW 0) (ThetaWordSpan X n0 x0 E')

section
variable (hX : X.IsFrobeniusLevelData) (hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c)
  (E' : Submodule X.Wk (Fin n → X.A))
include hX

theorem Th0_Mp (v : Fin n → X.A) (hv : v ∈ ThetaWordSpan X n0 x0 E') :
    ThetaCoordwise X n0 x0 hW 0 v ∈ ThetaWordSpan X n0 x0 E' :=
  map_mem_thetaWordSpan_of_generators X n0 x0 E' _ (fun w hw => thetaWordGenerators_thetaOperator₂ X n0 x0 hX E' 0 w hw) v hv

theorem thetaZeroImageSubmodule_le_thetaWordSpan : ThetaZeroImageSubmodule X n0 x0 hW E' ≤ ThetaWordSpan X n0 x0 E' := by
  rintro _ ⟨v, hv, rfl⟩
  exact Th0_Mp X n0 x0 hX hW E' v hv

theorem thetaOperator_mem_thetaZeroImageSubmodule (m : Fin n → X.A) (hm : m ∈ ThetaZeroImageSubmodule X n0 x0 hW E') :
    (fun c => X.ThetaOperator₂ n0 x0 0 (m c)) ∈ ThetaZeroImageSubmodule X n0 x0 hW E' :=
  ⟨m, thetaZeroImageSubmodule_le_thetaWordSpan X n0 x0 hX hW E' hm, rfl⟩

theorem coordinate_mul_mem_thetaZeroImage (hG : X.Good n0 x0) (m : Fin n → X.A) (hm : m ∈ ThetaZeroImageSubmodule X n0 x0 hW E') :
    (fun c => X.Dt.y * m c) ∈ ThetaZeroImageSubmodule X n0 x0 hW E' := by
  have hZ := H_index_eq_y_pow_mul₂ X hX
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  obtain ⟨hlt, hdvd, hfix, hnot, hcusp, hi0⟩ := hG
  obtain ⟨t, ht⟩ := hdvd
  have hZR : X.H X.ist ^ (X.q * t) = (X.Dt.y ^ (X.q ^ n0)) ^ 1 := by
    rw [hZ, pow_one, ← pow_mul, ht]
    congr 1
    obtain ⟨κ', hκ'⟩ : ∃ κ', X.κ = κ' + 1 := ⟨X.κ - 1, by omega⟩
    rw [hκ', Nat.add_sub_cancel, pow_succ]
    ring
  obtain ⟨v, hv, rfl⟩ := hm
  refine ⟨fun c => X.H X.ist ^ (X.q * t) * v c,
    map_mem_thetaWordSpan_of_generators X n0 x0 E' (MulCoordwise X (X.H X.ist ^ (X.q * t)))
      (fun w hw => thetaWordGenerators_Z X n0 x0 E' _ w hw) v hv, ?_⟩
  funext c
  show X.ThetaOperator₂ n0 x0 0 (X.H X.ist ^ (X.q * t) * v c) = X.Dt.y * X.ThetaOperator₂ n0 x0 0 (v c)
  rw [hZR, thetaOperator_coordinate_pow_q_pow_mul X n0 x0 hsiy, pow_one]

theorem mem_thetaZeroImageSubmodule_of_fixed (hE'fix : ∀ m ∈ E', ∀ c, m c ∈ X.LevelThetaFixedPoints n0 x0) (e : Fin n → X.A)
    (he : e ∈ E') : e ∈ ThetaZeroImageSubmodule X n0 x0 hW E' := by
  refine ⟨fun c => X.H X.ist ^ (x0 X.ist) * e c,
    Submodule.subset_span ⟨x0 X.ist, [], e, by simp, he, by funext c; rfl⟩, ?_⟩
  funext c
  show X.ThetaOperator₂ n0 x0 0 (X.H X.ist ^ (x0 X.ist) * e c) = e c
  rw [← thetaOperator_index_add, zero_add]
  exact hE'fix e he c
end

theorem Dy_mul_eq_mul_Dy (P Q : Polynomial X.Wk) : X.EvalAtCoordinate (P * Q) = X.EvalAtCoordinate P * X.EvalAtCoordinate Q := by
  simp [EvalAtCoordinate, Polynomial.map_mul, Polynomial.eval_mul]

theorem evalAtCoordinate_mul_mem_of_coordinate_mul_mem (M : Submodule X.Wk (Fin n → X.A))
    (hy : ∀ m ∈ M, (fun c => X.Dt.y * m c) ∈ M) (P : Polynomial X.Wk) :
    ∀ m ∈ M, (fun c => X.EvalAtCoordinate P * m c) ∈ M := by
  refine Polynomial.induction_on P ?_ ?_ ?_
  · intro a m hm
    have := M.smul_mem a hm
    convert this using 1
    funext c
    simp [EvalAtCoordinate, Algebra.smul_def]
  · intro P Q hP hQ m hm
    have := M.add_mem (hP m hm) (hQ m hm)
    convert this using 1
    funext c
    simp [EvalAtCoordinate, add_mul]
  · intro k a ih m hm
    have := ih _ (hy m hm)
    convert this using 1
    funext c
    simp only [EvalAtCoordinate, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    ring

theorem nzP_iff_map_residue_ne_zero (D : Polynomial X.Wk) :
    X.NzP D ↔ D.map (IsLocalRing.residue X.Wk) ≠ 0 := by
  unfold NzP
  constructor
  · rintro ⟨j, hj⟩ h
    have := congrArg (fun P => Polynomial.coeff P j) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hj this
  · intro h
    obtain ⟨j, hj⟩ := Polynomial.ext_iff.not.mp h |> not_forall.mp
    refine ⟨j, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
    simpa using hj

theorem nzP_finset_prod {ι : Type} (s : Finset ι) (f : ι → Polynomial X.Wk)
    (h : ∀ i ∈ s, X.NzP (f i)) : X.NzP (∏ i ∈ s, f i) := by
  rw [nzP_iff_map_residue_ne_zero, Polynomial.map_prod, Finset.prod_ne_zero_iff]
  intro i hi
  exact (nzP_iff_map_residue_ne_zero X _).mp (h i hi)

end FrobeniusLevelData
end Hzk
end G
end PadicSections
