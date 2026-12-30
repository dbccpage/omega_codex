import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private theorem vecOf_sub_mem_lattice (hJ : JoinLaws) {S : Surf} {g : ℕ} (φ : Fin g → S.C → ℂ)
    {P₀ P Q : S.C} {IP IQ J : (S.C → ℂ) → (S.C → ℂ) → ℂ} (hP : S.Joins P₀ P IP)
    (hQ : S.Joins P₀ Q IQ) (h : S.Joins P Q J) :
    S.vecOf φ IQ - S.vecOf φ IP - S.vecOf φ J ∈ S.lattice φ := by
  have loop : S.Joins P₀ P₀ (IP + J + -IQ) := (hP.trans h).trans ((hJ S).2 _ _ _ hQ).1
  have hm : S.vecOf φ (IP + J + -IQ) ∈ S.lattice φ := AddSubgroup.subset_closure ⟨P₀, _, loop, rfl⟩
  have e : S.vecOf φ IQ - S.vecOf φ IP - S.vecOf φ J = -S.vecOf φ (IP + J + -IQ) := by
    ext j
    simp [Surf.vecOf]
    ring
  rw [e]
  exact neg_mem hm

private theorem cl_of_holAt {S : Surf} {a : S.C → ℂ} (h : ∀ P, S.HolAt 1 a P) : S.IsClosedForm a 0 := by
  refine ⟨fun P => (h P).smoothAt, fun P => Surf.SmoothAt.zero, ?_⟩
  funext P
  have e : S.pull 0 1 0 (S.loc P) = fun _ => 0 := by
    funext z
    simp [Surf.pull]
  rw [(h P).delBar_eq_zero_of_holAt]
  simp only [Surf.del, Surf.rd, e, wirtingerDz_const]

theorem Abel.abelMap_proof [UptoEnergy] : LocalPrim → JoinLaws → AbelMap := by
  intro hL hJ S g φ hφ
  obtain ⟨P₀⟩ : Nonempty S.C := inferInstance
  choose I hI using fun P => (hJ S).1 P₀ P
  have hrad : ∀ P, ∃ r > 0, ball (S.pt P) r ⊆ (chartAt ℂ P).target := fun P =>
    Metric.isOpen_iff.1 (chartAt ℂ P).open_target _ (S.pt_mem P)
  choose r hr0 hrsub using hrad
  have hpar : ∀ P, S.Param (S.loc P) (ball (S.pt P) (r P)) := fun P =>
    (S.param_loc P).mono isOpen_ball (hrsub P)
  choose F hFc hF using fun P j =>
    hL S (φ j) 0 (S.loc P) (S.pt P) (r P) (cl_of_holAt (hφ.hol j)) (hpar P)
  have hFan : ∀ P j, AnalyticAt ℂ (F P j) (S.pt P) := by
    intro P j
    apply analyticAt_of_dzBar_eq_zero
    filter_upwards [ball_mem_nhds (S.pt P) (hr0 P)] with u hu
    refine ⟨((hFc P j).contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp), ?_⟩
    rw [(hF P j u hu).2.1]
    simp [Surf.pull]
  have hc : ∀ P, S.pt P ∈ ball (S.pt P) (r P) := fun P => mem_ball_self (hr0 P)
  let e := (EuclideanSpace.equiv (Fin g) ℂ).symm
  let lf : S.C → ℂ → EuclideanSpace ℂ (Fin g) := fun P z =>
    S.vecOf φ (I P) + e (fun j => F P j z - F P j (S.pt P))
  have hx : ∀ P, lf P (S.pt P) = S.vecOf φ (I P) := fun P => by
    simp only [lf, sub_self]
    rw [show (fun _ : Fin g => (0 : ℂ)) = 0 from rfl, map_zero, add_zero]
  have han : ∀ P, AnalyticAt ℂ (lf P) (S.pt P) := fun P => by
    have hin : AnalyticAt ℂ (fun z => fun j => F P j z - F P j (S.pt P)) (S.pt P) :=
      analyticAt_pi_iff.2 fun j => (hFan P j).sub analyticAt_const
    exact analyticAt_const.add ((e.toContinuousLinearMap.analyticAt _).comp hin)
  have hglue : ∀ P, ∀ᶠ z in 𝓝 (S.pt P), lf P z - lf (S.loc P z) (S.pt (S.loc P z)) ∈ S.lattice φ := by
    intro P
    filter_upwards [ball_mem_nhds (S.pt P) (hr0 P)] with z hz
    have hs := Surf.Joins.step (hpar P) (hc P) hz
    rw [S.loc_pt] at hs
    have key := vecOf_sub_mem_lattice hJ φ (hI P) (hI (S.loc P z)) hs
    have hv : S.vecOf φ (S.seg (S.loc P) (S.pt P) z) = e (fun j => F P j z - F P j (S.pt P)) := by
      ext j
      exact (hF P j _ (hc P)).2.2 z hz
    rw [hv] at key
    rw [hx]
    have : lf P z - S.vecOf φ (I (S.loc P z)) = -(S.vecOf φ (I (S.loc P z)) - S.vecOf φ (I P) -
        e (fun j => F P j z - F P j (S.pt P))) := by
      simp only [lf]
      abel
    rw [this]
    exact neg_mem key
  have hvel : ∀ P, deriv (lf P) (S.pt P) = e (fun j => φ j P) := by
    intro P
    have hd : HasDerivAt (fun z => fun j => F P j z - F P j (S.pt P)) (fun j => φ j P) (S.pt P) := by
      refine hasDerivAt_pi.2 fun j => ?_
      have h1 := ((hFan P j).differentiableAt.hasDerivAt).sub_const (F P j (S.pt P))
      have h2 : deriv (F P j) (S.pt P) = φ j P := by
        rw [← dz_eq_deriv_of_holomorphic (hFan P j).differentiableAt, (hF P j _ (hc P)).1]
        exact S.chartCoeff_center 1 0 (φ j) P
      rwa [h2] at h1
    exact ((e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hd).const_add _).deriv
  let m : S.Map (S.lattice φ) := ⟨lf, han, hglue⟩
  refine ⟨m, fun v w => ?_, fun P Q J h => ?_⟩
  · have hform : ∀ u P, m.curve.form u P = ∑ j, φ j P * conj (u j) := by
      intro u P
      show ⟪u, deriv (lf P) (S.pt P)⟫_ℂ = _
      rw [hvel]
      simp [e, PiLp.inner_apply]
    have hint : ∀ i j, S.AreaIntegrable fun P => φ i P * conj (φ j P) := by
      intro i j
      refine Surf.areaIntegrable_of_surfaceContDiffAt fun P => ?_
      have hm := ((hφ.hol i P).smoothAt.surfaceContDiffAt_of_smoothAt 0).mul ((hφ.hol j P).smoothAt.surfaceContDiffAt_of_smoothAt 0).conj
      rw [add_zero, zero_add] at hm
      exact hm
    have hprod : (fun P => m.curve.form v P * conj (m.curve.form w P)) =
        fun P => ∑ i, ∑ j, (conj (v i) * w j) * (φ i P * conj (φ j P)) := by
      funext P
      rw [hform, hform, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_conj]
      ring
    have hrow : ∀ i, S.int (fun P => ∑ j, (conj (v i) * w j) * (φ i P * conj (φ j P))) =
        conj (v i) * w i := by
      intro i
      refine (Surf.int_sum Finset.univ (fun j P => (conj (v i) * w j) * (φ i P * conj (φ j P)))
        fun j _ => (hint i j).const_mul _).trans ?_
      simp [Surf.int_const_mul, hφ.on]
    show S.int (fun P => m.curve.form v P * conj (m.curve.form w P)) = ⟪v, w⟫_ℂ
    rw [hprod]
    refine (Surf.int_sum Finset.univ (fun i P => ∑ j, (conj (v i) * w j) * (φ i P * conj (φ j P)))
      fun i _ => Surf.AreaIntegrable.sum Finset.univ (fun j P => (conj (v i) * w j) * (φ i P * conj (φ j P)))
        fun j _ => (hint i j).const_mul _).trans ?_
    simp only [hrow]
    simp [PiLp.inner_apply, mul_comm]
  · show lf Q (S.pt Q) - lf P (S.pt P) - S.vecOf φ J ∈ S.lattice φ
    rw [hx, hx]
    exact vecOf_sub_mem_lattice hJ φ (hI P) (hI Q) h

end AbcNumberFields.Torelli
