import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.VisiblePoints
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.Commutators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.PairsTwistedInvariants


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem ab_surjective_on_subgroup_atEveryPrime (M : ModAtEveryPrime X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).2 a

theorem conj_mem_of_isModPowerKernel₂_atEveryPrime {k : ℕ} (hV : M.IsModPowerKernel k M'.V) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M'.V) : v * w * v⁻¹ ∈ M'.V := by
  obtain ⟨h1, h2⟩ := (hV w).mp hw
  refine (hV _).mpr ⟨M.V.mul_mem (M.V.mul_mem hv h1) (M.V.inv_mem hv), ?_⟩
  rwa [TowerLatticeConjugation.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).1 hv h1]

theorem tw_comp_mul₂_atEveryPrime (q q' : M'.B →ₗ[ℤ_[p]] M'.B) (γ γ' : RingAut z'.G.CC) (hγ : ∀ a, γ (z'.G.io a) = z'.G.io a)
    (y : Fin M'.h → z'.G.CC) : twAtEveryPrime z' (q.comp q') (γ * γ') y = twAtEveryPrime z' q γ (twAtEveryPrime z' q' γ' y) := by
  funext i
  have h1 : ∀ a, γ (z'.G.zp a) = z'.G.zp a := fun a => hγ _
  simp only [twAtEveryPrime, map_sum, map_mul, h1, Finset.mul_sum, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padicInt_linearMap_apply_eq_sum_single q, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]; rfl

theorem tw_id_one₂_atEveryPrime (y : Fin M'.h → z'.G.CC) : twAtEveryPrime z' LinearMap.id 1 y = y := by
  funext i
  simp [twAtEveryPrime, Pi.single_apply, apply_ite z'.G.zp]

theorem tw_const_mul₂_atEveryPrime (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (c : z'.G.CC) (y : Fin M'.h → z'.G.CC) (i) :
    twAtEveryPrime z' q γ (fun i => c * y i) i = γ c * twAtEveryPrime z' q γ y i := by
  simp only [twAtEveryPrime, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem frm_tw_of_invariant_atEveryPrime (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (hγ : ∀ a, γ (z'.G.io a) = z'.G.io a)
    (c : Fin M'.h → ℂ_[p]) (hc : ∀ a, form c (q a) = form c a) (y : Fin M'.h → z'.G.CC) :
    z'.G.frm c (twAtEveryPrime z' q γ y) = γ (z'.G.frm c y) := by
  simp only [GF.frm, twAtEveryPrime, map_sum, map_mul, hγ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrArg z'.G.io (hc (Pi.single j 1))
  simp only [form, map_sum, map_mul, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [← this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, mul_comm (z'.G.io _)]; rfl
variable (s : StepAtEveryPrime z z') {q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)}
  (hq : ∀ v ∈ M.V, ∀ w ∈ M'.V, q v (M'.ab w) = M'.ab (v * w * v⁻¹))
include s hq

theorem conj_lattice_action_mul_atEveryPrime {v v' : X.F} (hv : v ∈ M.V) (hv' : v' ∈ M.V) : q (v * v') = (q v).comp (q v') :=
  LinearMap.ext fun a => by
    obtain ⟨w, hw, rfl⟩ := ab_surjective_on_subgroup_atEveryPrime M' a
    rw [LinearMap.comp_apply, hq _ (M.V.mul_mem hv hv') _ hw, hq _ hv' _ hw, hq _ hv _ (conj_mem_of_isModPowerKernel₂_atEveryPrime s.hV hv' hw)]
    congr 1; group

omit s in
theorem conj_lattice_action_one_atEveryPrime : q 1 = LinearMap.id := LinearMap.ext fun a => by
  obtain ⟨w, hw, rfl⟩ := ab_surjective_on_subgroup_atEveryPrime M' a
  rw [hq _ M.V.one_mem _ hw]; simp

theorem form_conj_lattice_action_eq_atEveryPrime {v : X.F} (hv : v ∈ M.V) (j : Fin (M.d + 1)) (a : M'.B) :
    form (z'.c (s.ι j)) (q v a) = form (z'.c (s.ι j)) a := by
  obtain ⟨w, hw, rfl⟩ := ab_surjective_on_subgroup_atEveryPrime M' a
  rw [hq _ hv _ hw, s.hc, s.hc, ← s.hπ _ hw, ← s.hπ _ (conj_mem_of_isModPowerKernel₂_atEveryPrime s.hV hv hw),
    TowerLatticeConjugation.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M).1 hv ((s.hV w).mp hw).1]

theorem ab_rho_eq_id_sub_conj_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {g : X.F} (hg : g ∈ M.V) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M'.V, ∀ w ∈ M'.V,
      M'.ab w = (LinearMap.id - q g : M'.B →ₗ[ℤ_[p]] M'.B) (M'.ab v) →
      M'.ab (X.ρ u w) = (LinearMap.id - q g : M'.B →ₗ[ℤ_[p]] M'.B) (M'.ab (X.ρ u v)) := by
  obtain ⟨H, h1, -, h2⟩ := Ps.ps_ev_u_atEveryPrime hC z' g
  obtain ⟨c, hc, hc'⟩ := (hC X M' z').2.1
  refine ⟨H, h1, fun u hu v hv w hw e => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := h2 u hu
  have hn := conj_mem_of_isModPowerKernel₂_atEveryPrime s.hV hg hv
  have m1 := M'.V.mul_mem (M'.V.mul_mem hw (M'.V.inv_mem hv)) hn
  have e1 : M'.ab (w * v⁻¹ * (g * v * g⁻¹)) = 0 := by
    rw [ab_mul_eq_add₃_atEveryPrime _ (M'.V.mul_mem hw (M'.V.inv_mem hv)) hn, ab_mul_eq_add₃_atEveryPrime _ hw (M'.V.inv_mem hv), ab_inv_eq_neg₂_atEveryPrime _ hv, e, ← hq _ hg _ hv]
    simp only [LinearMap.sub_apply, LinearMap.id_apply]
    abel
  have e2 : M'.ab (X.ρ u (w * v⁻¹ * (g * v * g⁻¹))) = 0 := by
    refine et_inj_atEveryPrime z' hc hc' ?_
    rw [et_zero_atEveryPrime, PtAtEveryPrime.β]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := k2 _ m1 j
    simp only [Ps.ps_f_atEveryPrime, e1] at this
    rw [this]
    simp [form, padicAbsGalois_smul_def]
  have r1 := (k1 w).mpr hw
  have r2 := (k1 v).mpr hv
  have r3 := (k1 _).mpr hn
  have e3 : M'.ab (X.ρ u (g * v * g⁻¹)) = q g (M'.ab (X.ρ u v)) := by
    rw [← TowerLatticeConjugation.isHom_apply_conj₂ (TowerLatticeConjugation.isHom_ab_and_ab_surjective₂_atEveryPrime M').1 k3 r2,
      hq _ hg _ (M'.V.mul_mem (M'.V.mul_mem k3 r2) (M'.V.inv_mem k3))]
    congr 1
    simp only [map_mul, map_inv]
    group
  rw [map_mul, map_mul, map_inv, ab_mul_eq_add₃_atEveryPrime _ (M'.V.mul_mem r1 (M'.V.inv_mem r2)) r3,
    ab_mul_eq_add₃_atEveryPrime _ r1 (M'.V.inv_mem r2), ab_inv_eq_neg₂_atEveryPrime _ r2, e3] at e2
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  linear_combination e2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem eta_eq_E_mul_div_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) {x1 x : z'.G.CC} {y : Fin (M'.d + 1) → z'.G.CC}
    (h1 : z'.Cl x1) (h : z'.Cl x) (a1 : z'.BlockHasPointAt x1 y) (a : z'.BlockHasPointAt x y) {o : Fin (M'.d + 1)} (ho : z'.E x1 o o ≠ 0)
    (i : Fin M'.h) (k : Fin (M'.d + 1)) : z'.eta x i k = z'.E x o k * (z'.eta x1 i o / z'.E x1 o o) := by
  obtain ⟨l1, e1⟩ := a1.2 o
  obtain ⟨l, e⟩ := a.2 k
  refine sub_eq_zero.mp (congrFun ((hO X M' z').1
    (fun i => z'.eta x i k - z'.E x o k * (z'.eta x1 i o / z'.E x1 o o)) (fun j => ?_) fun c hc => ?_) i)
  · rw [form_sub_mul_div]
    show z'.E x j k - _ * (z'.E x1 j o / _) = 0
    rw [e1 o] at ho
    rw [e j, e o, e1 j, e1 o]
    have := right_ne_zero_of_mul ho
    have := left_ne_zero_of_mul ho
    field_simp
    ring
  · rw [form_sub_mul_div, ((hC X M' z').2.2.2.2.2.2.2.2 x h).2.2.1 c hc, ((hC X M' z').2.2.2.2.2.2.2.2 x1 h1).2.2.1 c hc]
    simp
variable {s : StepAtEveryPrime z z'} {Γ : Subgroup (X.F × RingAut z'.G.CC)} {mp : Γ →* Equiv.Perm z'.G.CC}
  {q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)}

theorem tw_eq_self_of_fixed₂_atEveryPrime (hP : IsPairGroupActionAtEveryPrime s Γ mp q) {x : z'.G.CC} (h : z'.Cl x) {Y : Fin M'.h → z'.G.CC} {j0 j : Fin (M.d + 1)}
    (hY : ∀ i, z'.eta x i (s.ι j) = z'.E x (s.ι j0) (s.ι j) * Y i) (h0 : z'.E x (s.ι j0) (s.ι j) ≠ 0) {g : Γ}
    (hg : mp g x = x) : twAtEveryPrime z' (q g.1.1) g.1.2 Y = Y := by
  obtain ⟨g1, -, g2, g3, -⟩ := hP.2.1 g
  have e1 : twAtEveryPrime z' (q g.1.1) g.1.2 (fun i => z'.eta x i (s.ι j)) = fun i => z'.eta x i (s.ι j) :=
    funext fun i => by rw [← g3 x h i j, hg]
  have e2 := frm_tw_of_invariant_atEveryPrime _ _ g2 _ (form_conj_lattice_action_eq_atEveryPrime s hP.1 g1 j0) fun i => z'.eta x i (s.ι j)
  rw [e1] at e2
  funext i
  have e3 := congrFun e1 i
  rw [funext hY, tw_const_mul₂_atEveryPrime] at e3
  exact mul_left_cancel₀ h0 ((congrArg (· * _) e2).trans (e3.trans (hY i)))

theorem visible_point_class_comparison_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hK : CommutingEndomorphismKillsPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) (hP : IsPairGroupActionAtEveryPrime s Γ mp q)
    {x1 x2 : z'.G.CC} {y : Fin (M'.d + 1) → z'.G.CC} (h1 : z'.Cl x1) (h2 : z'.Cl x2) (a1 : z'.BlockHasPointAt x1 y)
    (a2 : z'.BlockHasPointAt x2 y) {κ1 κ2 : z.G.CC} (c1 : z.Cl κ1) (c2 : z.Cl κ2) (u1 : s.Clu x1 κ1) (u2 : s.Clu x2 κ2)
    {j0 : Fin (M.d + 1)} (ho : z'.E x1 (s.ι j0) (s.ι j0) ≠ 0) (ho2 : ∃ i j, z'.eta x2 i (s.ι j) ≠ 0)
    (hB : ∀ γ : RingAut z'.G.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (s.φ a) = s.φ a) →
      (∀ j, γ (z'.E x1 (s.ι j) (s.ι j0) / z'.E x1 (s.ι j0) (s.ι j0)) =
        z'.E x1 (s.ι j) (s.ι j0) / z'.E x1 (s.ι j0) (s.ι j0)) →
      ∀ i, γ (z'.eta x1 i (s.ι j0) / z'.E x1 (s.ι j0) (s.ι j0)) = z'.eta x1 i (s.ι j0) / z'.E x1 (s.ι j0) (s.ι j0))
    {δ δ1 δ2 : z.G.De} (d1 : Eqv z.β κ1 (δ.1 κ1)) (d2 : Eqv z.β κ2 (δ.1 κ2)) (d3 : Eqv z.β κ1 (δ1.1 κ1))
    (d4 : Eqv z.β κ1 (δ2.1 κ1))
    (hI : ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V, Cong s.k (M.ab g1) (-((M.R.factorial : ℤ_[p]) • z.P κ1 δ1)) →
      Cong s.k (M.ab g2) (-((M.R.factorial : ℤ_[p]) • z.P κ1 δ2)) →
      Cong s.k (M.ab v) ((M.R.factorial : ℤ_[p]) • (z.P κ2 δ - z.P κ1 δ)) →
      M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹)) : False := by
  obtain ⟨t1, b1, b2, b3⟩ := hP.2.2 x1 κ1 h1 c1 u1 δ d1
  obtain ⟨t2, b4, b5, b6⟩ := hP.2.2 x2 κ2 h2 c2 u2 δ d2
  obtain ⟨g1, b7, -, b8⟩ := hP.2.2 x1 κ1 h1 c1 u1 δ1 d3
  obtain ⟨g2, b9, -, b10⟩ := hP.2.2 x1 κ1 h1 c1 u1 δ2 d4
  set Y : Fin M'.h → z'.G.CC := fun i => z'.eta x1 i (s.ι j0) / z'.E x1 (s.ι j0) (s.ι j0) with hY
  have l1 := eta_eq_E_mul_div_atEveryPrime hC hO h1 h1 a1 a1 ho
  have l2 := eta_eq_E_mul_div_atEveryPrime hC hO h1 h2 a1 a2 ho
  have f1 : twAtEveryPrime z' (q t1.1.1) t1.1.2 Y = Y := tw_eq_self_of_fixed₂_atEveryPrime hP h1 (fun i => l1 i _) ho b1
  have f2 : twAtEveryPrime z' (q t2.1.1) t2.1.2 Y = Y := by
    obtain ⟨i, j, hij⟩ := ho2
    exact tw_eq_self_of_fixed₂_atEveryPrime hP h2 (fun i => l2 i _) (left_ne_zero_of_mul (l2 i _ ▸ hij)) b4
  have cmp : ∀ a b : Γ, ∀ w, twAtEveryPrime z' (q (a * b).1.1) (a * b).1.2 w =
      twAtEveryPrime z' (q a.1.1) a.1.2 (twAtEveryPrime z' (q b.1.1) b.1.2 w) := fun a b w => by
    rw [← tw_comp_mul₂_atEveryPrime _ _ _ _ (hP.2.1 a).2.2.1, ← conj_lattice_action_mul_atEveryPrime s hP.1 (hP.2.1 a).1 (hP.2.1 b).1]
    rfl
  have f3 : twAtEveryPrime z' (q (t2⁻¹ * t1).1.1) (t2⁻¹ * t1).1.2 Y = Y := by
    rw [cmp, f1]
    conv_lhs => rw [← f2]
    rw [← cmp, inv_mul_cancel]
    exact (congrArg (fun r => twAtEveryPrime z' r 1 Y) (conj_lattice_action_one_atEveryPrime hP.1)).trans (tw_id_one₂_atEveryPrime Y)
  obtain ⟨n1, n2, n3, -⟩ := hP.2.1 (t2⁻¹ * t1)
  set g := t2⁻¹ * t1 with hg
  have f4 : ∀ i, g.1.2 (Y i) = Y i := hB _ n2 (fun a => by
      show t2.1.2.symm (t1.1.2 (s.φ a)) = _
      rw [b2, ← b5, RingEquiv.symm_apply_apply]) fun j => by
    have := frm_tw_of_invariant_atEveryPrime _ _ n3 _ (form_conj_lattice_action_eq_atEveryPrime s hP.1 n1 j) Y
    rw [f3, hY, frm_div] at this
    exact this.symm
  obtain ⟨H, H1, H2⟩ := ab_rho_eq_id_sub_conj_atEveryPrime (z' := z') s hP.1 hC n1
  have f5 := hK X M' z' x1 (LinearMap.id - q g.1.1) H h1 H1 H2 fun i k => by
    have e := congrFun f3 i
    simp only [twAtEveryPrime, f4] at e
    have e' := congrFun (tw_id_one₂_atEveryPrime (z' := z') Y) i
    simp only [twAtEveryPrime, RingAut.one_apply] at e'
    simp only [LinearMap.sub_apply, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, l1 _ k]
    simp only [mul_left_comm _ (z'.E x1 (s.ι j0) k), ← Finset.mul_sum]
    exact sub_eq_zero.mpr (congrArg _ (e'.trans e.symm))
  have v1 := (hP.2.1 g1).1
  have v2 := (hP.2.1 g2).1
  obtain ⟨m1, m2⟩ := commutator_mem_and_ab_eq_zero₃_atEveryPrime M v1 v2
  have m3 : (g1 * g2 * g1⁻¹ * g2⁻¹).1.1 ∈ M'.V := (s.hV _).mpr ⟨m1, fun i => by
    show _ ∣ M.ab (g1.1.1 * g2.1.1 * g1.1.1⁻¹ * g2.1.1⁻¹) i
    rw [m2]; simp⟩
  obtain ⟨-, n4, -, -, n5⟩ := hP.2.1 (g1 * g2 * g1⁻¹ * g2⁻¹)
  obtain ⟨n6, n7⟩ := n5 m3
  have f6 : mp (g1 * g2 * g1⁻¹ * g2⁻¹) x1 = x1 := by
    have i1 : (mp g1)⁻¹ x1 = x1 := Equiv.Perm.inv_eq_iff_eq.mpr b7.symm
    have i2 : (mp g2)⁻¹ x1 = x1 := Equiv.Perm.inv_eq_iff_eq.mpr b9.symm
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, i1, i2, b7, b9]
  let σ : z'.G.De := ⟨_, n4, n6⟩
  have f7 : σ.1 x1 = x1 + z'.β (-M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹).1.1) := by
    rw [et_neg_atEveryPrime]
    exact eq_add_neg_of_add_eq ((n7 x1).symm.trans f6)
  obtain ⟨c, hc, hc'⟩ := (hC X M' z').2.1
  have f8 : z'.P x1 σ = -M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹).1.1 :=
    et_inj_atEveryPrime z' hc hc' (by rw [et_P_atEveryPrime z' ⟨_, f7⟩, f7]; ring)
  have f9 := f5 σ ⟨_, f7⟩
  rw [f8, map_neg, neg_eq_zero, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hP.1 _ n1 _ m3] at f9
  refine hI _ v1 _ v2 _ n1 b8 b10 (fun i => ?_) f9.symm
  show _ ∣ M.ab (t2.1.1⁻¹ * t1.1.1) i - _
  rw [ab_mul_eq_add₃_atEveryPrime M (M.V.inv_mem (hP.2.1 t2).1) (hP.2.1 t1).1, ab_inv_eq_neg₂_atEveryPrime M (hP.2.1 t2).1]
  convert dvd_sub (b3 i) (b6 i) using 1
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Step AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem vc_P_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {x κ : z.G.CC} (h : Eqv z.β x κ) {δ : z.G.De} (hδ : Eqv z.β x (δ.1 x)) :
    Eqv z.β κ (δ.1 κ) ∧ z.P κ δ = z.P x δ := by
  have h1 : Eqv z.β κ (δ.1 κ) := et_trans_atEveryPrime z (et_symm_atEveryPrime z h) (et_trans_atEveryPrime z hδ (et_map_atEveryPrime z δ h))
  obtain ⟨c, hc, hc'⟩ := (hC X M z).2.1
  refine ⟨h1, et_inj_atEveryPrime z hc hc' ?_⟩
  rw [et_P_atEveryPrime z h1, et_P_atEveryPrime z hδ]
  obtain ⟨a, rfl⟩ := h
  rw [map_add, et_β_fix_atEveryPrime]; ring

theorem vc_E_atEveryPrime (s : StepAtEveryPrime z z') (y : Fin M'.h → z'.G.CC) (j : Fin (M.d + 1)) :
    z'.G.frm (z'.c (s.ι j)) y = z'.G.frm (z.c j) (s.πC y) := by
  simp only [GF.frm, StepAtEveryPrime.πC, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg z'.G.io (s.hc j (Pi.single i 1))
  simp only [form, map_sum, map_mul, Pi.single_apply, apply_ite (GaussFieldAbelConverse.zc p), map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, mul_comm (z'.G.io (z.c j l))]; rfl

theorem vc_near_atEveryPrime (s : StepAtEveryPrime z z') {x' : z'.G.CC} {x : z.G.CC} {μ : ℝ} (hμ : 0 ≤ μ) (j : Fin (M.d + 1))
    (h : ∀ i, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ)
    (hs : ‖z.c j‖ * μ < ‖z.E x j j‖) : ‖z'.E x' (s.ι j) (s.ι j)‖ = ‖z.E x j j‖ := by
  have e : z'.E x' (s.ι j) (s.ι j) = s.φ (z.E x j j) +
      z'.G.frm (z.c j) fun i => s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j) := by
    rw [PtAtEveryPrime.E, vc_E_atEveryPrime]
    simp only [PtAtEveryPrime.E, GF.frm, map_sum, map_mul, s.mapCompEmbedding, mul_sub, Finset.sum_sub_distrib]
    ring
  have h2 := (vc_frm_le z'.G _ _ (norm_nonneg _) hμ (norm_le_pi_norm (z.c j)) h).trans_lt hs
  rw [← s.φ_norm] at h2 ⊢
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne', max_eq_left h2.le]

theorem vc_data_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hH : EtaExistsUnique p) (hC : ClassesOfPointAtEveryPrime p) (hR : LevelEtaRankOneAtEveryPrime p) (hI : I_Cut_atEveryPrime p)
    (hrk : 3 ≤ M.h) (hF : M.IsFull) (hL : z.Level) (x1 x2 : z.G.CC) : ∃ k0 : ℕ, z.Cl x1 → z.Cl x2 → z.eta x1 ≠ z.eta x2 →
    ∃ δ δ1 δ2 : z.G.De, Eqv z.β x1 (δ.1 x1) ∧ Eqv z.β x2 (δ.1 x2) ∧ Eqv z.β x1 (δ1.1 x1) ∧ Eqv z.β x1 (δ2.1 x1) ∧
      ∀ k, k0 ≤ k → ∀ M' : ModAtEveryPrime X, M'.IsFull → M.IsModPowerKernel k M'.V → ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V,
      Cong k (M.ab g1) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) →
      Cong k (M.ab g2) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2)) →
      Cong k (M.ab v) ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) →
      M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹) := by
  by_cases h : z.Cl x1 ∧ z.Cl x2 ∧ z.eta x1 ≠ z.eta x2
  swap
  · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ h⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨δ1, δ2, a1, a2, a3⟩ := (hR X M z hF hL x1 h1).2 _ (et_ev_atEveryPrime' hC h1)
  obtain ⟨δ, b1, b2, b3⟩ : ∃ δ : z.G.De, δ ∈ et_St_atEveryPrime z x1 ∧ δ ∈ et_St_atEveryPrime z x2 ∧ z.P x2 δ ≠ z.P x1 δ := by
    by_contra hn
    push Not at hn
    obtain ⟨T, hT, e⟩ := et_ev_and z.G (et_ev_atEveryPrime' hC h1) (et_ev_atEveryPrime' hC h2)
    exact h3 (((hH _ _ z.G).2.1 _ ((hC X M z).2.2.2.2.2.2.2.2 x1 h1).1).2.1 (z.P x2)
      ⟨T, hT, fun σ hσ => hn σ (e σ hσ).1 (e σ hσ).2⟩).2.symm
  have hf : (M.R.factorial : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨k0, hk⟩ := hI X M z hrk hF hL (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2))
    ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) (by
      rw [LinearIndependent.pair_iff] at a3 ⊢
      intro s t e
      have := a3 (-(s * M.R.factorial)) (-(t * M.R.factorial)) (by
        rw [← e]; simp only [neg_smul, smul_neg, mul_smul])
      simpa [hf] using this) (smul_ne_zero hf (sub_ne_zero.mpr b3))
  exact ⟨k0, fun _ _ _ => ⟨δ, δ1, δ2, b1, b2, a1, a2, hk⟩⟩

theorem vc_diag_atEveryPrime (hR : LevelEtaRankOneAtEveryPrime p) (hF : M.IsFull) (hL : z.Level) {x : z.G.CC} (hx : z.Cl x) :
    ∃ j, z.E x j j ≠ 0 := by
  obtain ⟨r, y, hr, e⟩ := (hR X M z hF hL x hx).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hL x hx)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hi
  rw [e] at hk
  have h1 := right_ne_zero_of_mul hk
  refine ⟨k, ?_⟩
  have : z.E x k k = r * z.G.frm (z.c k) y * z.G.frm (z.c k) y := by
    simp only [PtAtEveryPrime.E, e]
    rw [mul_assoc, mul_comm (z.G.frm (z.c k) y), ← mul_assoc]
    conv_rhs => rw [AbsoluteGrothendieck.L0.GaussField₂.frm.eq_1 z.G (z.c k) y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [← AbsoluteGrothendieck.L0.GaussField₂.frm.eq_1]; ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero hr h1) h1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Step AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {s : StepAtEveryPrime z z'}
  {XX : Finset z.G.CC} {μ C la : ℝ}

theorem visible_point_isometric_aut_step_atEveryPrime (hEx : ClosedGroupDataExist₂AtEveryPrime p) (hC : ClassesOfPointAtEveryPrime p) (hK : CommutingEndomorphismKillsPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) (hX : z.Reps XX) (hμ : 0 < μ)
    (hN : s.Fine μ C) (hF' : M'.IsFull) (hLN : z'.Level) {Γ : Subgroup (X.F × RingAut z'.G.CC)}
    {mp : Γ →* Equiv.Perm z'.G.CC} {q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)} (hP : IsPairGroupActionAtEveryPrime s Γ mp q)
    (g1 : ∀ x ∈ XX, (∃ j, ‖z.c j‖ * μ < ‖z.E x j j‖ ∧ C * μ < la * ‖z.E x j j‖) ∧
      ∃ i j, ∀ w ∈ Finset.Icc 1 M'.R, 1 * μ < ‖(w : z.G.CC)‖ * ‖z.eta x i j‖)
    (hB' : ∀ (X : CtxAtEveryPrime p) (M M1 : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M1)
      (s : StepAtEveryPrime z z') (x' : z'.G.CC) (j0 : Fin (M.d + 1)), M1.R ≤ M'.R → M1.IsFull → z'.Level → z'.Cl x' →
      z'.E x' (s.ι j0) (s.ι j0) ≠ 0 →
      (∀ l, l ∉ Set.range s.ι → ‖z'.E x' l (s.ι j0)‖ ≤ la * ‖z'.E x' (s.ι j0) (s.ι j0)‖) →
      ∀ γ : RingAut z'.G.CC, (∀ a, ‖γ a‖ = ‖a‖) → (∀ a, γ (s.φ a) = s.φ a) →
      (∀ j, γ (z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) =
        z'.E x' (s.ι j) (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) →
      ∀ i, γ (z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0)) = z'.eta x' i (s.ι j0) / z'.E x' (s.ι j0) (s.ι j0))
    (hk0 : ∀ x1 ∈ XX, ∀ x2 ∈ XX, z.eta x1 ≠ z.eta x2 →
      ∃ δ δ1 δ2 : z.G.De, Eqv z.β x1 (δ.1 x1) ∧ Eqv z.β x2 (δ.1 x2) ∧ Eqv z.β x1 (δ1.1 x1) ∧ Eqv z.β x1 (δ2.1 x1) ∧
      ∀ g1 ∈ M.V, ∀ g2 ∈ M.V, ∀ v ∈ M.V,
      Cong s.k (M.ab g1) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ1)) →
      Cong s.k (M.ab g2) (-((M.R.factorial : ℤ_[p]) • z.P x1 δ2)) →
      Cong s.k (M.ab v) ((M.R.factorial : ℤ_[p]) • (z.P x2 δ - z.P x1 δ)) →
      M'.ab (v * (g1 * g2 * g1⁻¹ * g2⁻¹) * v⁻¹) ≠ M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹)) :
    ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), z'.Cl x1' →
      z'.Cl x2' → z'.BlockHasPointAt x1' y → z'.BlockHasPointAt x2' y → s.Par x1' x1 → s.Par x2' x2 → z.eta x1 = z.eta x2 := by
  have hm := (hC X M z).2.2.2.2.2.2.1
  rintro y x1' x2' x1 x2 c1 c2 a1 a2 ⟨κ1, n1, e1⟩ ⟨κ2, n2, e2⟩
  obtain ⟨X1, m1, f1⟩ := hX.2.2 κ1 n1.1
  obtain ⟨X2, m2, f2⟩ := hX.2.2 κ2 n2.1
  rw [((hm κ1).2.2.2.1 x1 e1).2, ((hm κ2).2.2.2.1 x2 e2).2, ((hm X1).2.2.2.1 κ1 f1).2,
    ((hm X2).2.2.2.1 κ2 f2).2]
  by_contra hne
  obtain ⟨δ, δ1, δ2, d1, d2, d3, d4, d5⟩ := hk0 X1 m1 X2 m2 hne
  obtain ⟨⟨j, b1, b2⟩, -⟩ := g1 X1 m1
  obtain ⟨-, i', j', b3⟩ := g1 X2 m2
  obtain ⟨u1, -, u3⟩ := hN.2.2.2.2.2 x1' X1 c1 ⟨κ1, n1, et_symm_atEveryPrime z f1⟩
  obtain ⟨u4, -, -⟩ := hN.2.2.2.2.2 x2' X2 c2 ⟨κ2, n2, et_symm_atEveryPrime z f2⟩
  have e0 := vc_near_atEveryPrime s hμ.le j (fun i => u1 i j) b1
  have ho : z'.E x1' (s.ι j) (s.ι j) ≠ 0 := norm_pos_iff.mp
    (e0 ▸ lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hμ.le) b1)
  refine visible_point_class_comparison_atEveryPrime hC hK hO hP c1 c2 a1 a2 n1.1 n2.1 ⟨κ1, 0, n1, by simp [et_zero_atEveryPrime]⟩ ⟨κ2, 0, n2, by simp [et_zero_atEveryPrime]⟩
    (j0 := j) ho ?_ (hB' X M M' z z' s x1' j le_rfl hF' hLN c1 ho fun l hl => ?_)
    (vc_P_atEveryPrime hC f1 d1).1 (vc_P_atEveryPrime hC f2 d2).1 (vc_P_atEveryPrime hC f1 d3).1 (vc_P_atEveryPrime hC f1 d4).1 ?_
  · by_contra hn
    push Not at hn
    have h2 := u4 i' j'
    have h3 := b3 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_trans one_le_two ((hEx.2.2.2 X).2.2 M').1⟩)
    simp only [StepAtEveryPrime.πC, hn, mul_zero, Finset.sum_const_zero, zero_sub, norm_neg, s.φ_norm] at h2
    simp only [Nat.cast_one, norm_one, one_mul] at h3
    exact absurd h3 (not_lt.mpr h2)
  · refine le_trans (vc_frm_le z'.G _ _ hμ.le ((norm_nonneg _).trans (u3 ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)⟩ 0))
      (hN.2.2.1 l hl) fun i => u3 i _) ?_
    rw [e0, mul_comm]
    exact b2.le
  · rw [(vc_P_atEveryPrime hC f1 d1).2, (vc_P_atEveryPrime hC f2 d2).2, (vc_P_atEveryPrime hC f1 d3).2, (vc_P_atEveryPrime hC f1 d4).2]
    exact d5

theorem visible_of_at_of_eta_eq_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hO : ClosedFormWeightSeparationAtEveryPrime p) (hX : z.Reps XX) (hμ : 0 < μ) (hN : s.Fine μ C)
    (g1 : ∀ x ∈ XX, (∃ j, ‖z.c j‖ * μ < ‖z.E x j j‖ ∧ C * μ < la * ‖z.E x j j‖) ∧
      ∃ i j, ∀ w ∈ Finset.Icc 1 M'.R, 1 * μ < ‖(w : z.G.CC)‖ * ‖z.eta x i j‖)
    (part1 : ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x1' x2' : z'.G.CC) (x1 x2 : z.G.CC), z'.Cl x1' →
      z'.Cl x2' → z'.BlockHasPointAt x1' y → z'.BlockHasPointAt x2' y → s.Par x1' x1 → s.Par x2' x2 → z.eta x1 = z.eta x2) :
    ∀ (y : Fin (M'.d + 1) → z'.G.CC) (x' : z'.G.CC), z'.Cl x' → z'.BlockHasPointAt x' y → z'.IsVisiblePoint₂ y := by
  classical
  refine fun y x' c1 a1 => ⟨fun hy => a1.1 (funext fun i => funext fun k => ?_), ?_⟩
  · obtain ⟨l, e⟩ := a1.2 k
    exact congrFun ((hO X M' z').1 (fun i => z'.eta x' i k) (fun j => (e j).trans (by simp [hy]))
      fun c hc => ((hC X M' z').2.2.2.2.2.2.2.2 x' c1).2.2.1 c hc k) i
  obtain ⟨-, -, -, ⟨XX', hX'⟩, hs, -, hm', -⟩ := hC X M' z'
  refine ⟨XX', hX', fun h0 => ?_⟩
  obtain ⟨κ, n1, -⟩ := hN.2.2.2.1 x' c1
  obtain ⟨X1, m1, f1⟩ := hX.2.2 κ n1.1
  obtain ⟨-, i, j, b3⟩ := g1 X1 m1
  set S := XX'.filter fun x => z'.BlockHasPointAt x y with hSS
  have hw : ∑ x ∈ S, z'.m x ∈ Finset.Icc 1 M'.R := by
    obtain ⟨x0, hx0, e⟩ := hX'.2.2 x' c1
    have : z'.BlockHasPointAt x0 y := by
      have e' := ((hm' x0).2.2.2.1 x' e).2
      unfold PtAtEveryPrime.BlockHasPointAt PtAtEveryPrime.E at a1 ⊢
      rwa [← e']
    refine Finset.mem_Icc.mpr ⟨le_trans (hX'.1 x0 hx0) (Finset.single_le_sum (f := z'.m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hx0, this⟩)), ?_⟩
    rw [← hs XX' hX']
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (Nat.le_succ _)
  have h2 : ∑ x ∈ S, (z'.m x : z'.G.CC) * s.πC (fun i' => z'.eta x i' (s.ι j)) i = 0 := by
    simp only [StepAtEveryPrime.πC, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i' _ => ?_
    have := congrFun (congrFun h0 i') (s.ι j)
    simp only [PtAtEveryPrime.etaAt, Pi.zero_apply] at this
    simp only [mul_left_comm (z'.m _ : z'.G.CC), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ this
  have h3 : ‖((∑ x ∈ S, z'.m x : ℕ) : z'.G.CC) * s.φ (z.eta X1 i j)‖ ≤ μ := by
    rw [← norm_neg, ← zero_add (-_), ← h2, Nat.cast_sum, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ.le fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨κ', n2, -⟩ := hN.2.2.2.1 x (hX'.1 x hx1)
    rw [← mul_sub, norm_mul, ← part1 y x x' κ' X1 (hX'.1 x hx1) c1 hx2 a1 ⟨κ', n2, et_refl_atEveryPrime z _⟩
      ⟨κ, n1, et_symm_atEveryPrime z f1⟩]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans
      ((hN.2.2.2.2.2 x κ' (hX'.1 x hx1) ⟨κ', n2, et_refl_atEveryPrime z _⟩).1 i j)
  rw [← map_natCast s.φ, ← map_mul, s.φ_norm, norm_mul] at h3
  exact absurd (b3 _ hw) (by rw [one_mul]; exact not_lt.mpr h3)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W80.V

end
