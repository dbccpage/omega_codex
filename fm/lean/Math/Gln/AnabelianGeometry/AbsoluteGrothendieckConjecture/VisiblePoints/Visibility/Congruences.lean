import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.Commutation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Main

namespace AbsoluteGrothendieck.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W80.I
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem form_sub_mul_div {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (a b : Fin h → G.CC) (t e : G.CC) :
    G.frm c (fun i => a i - t * (b i / e)) = G.frm c a - t * (G.frm c b / e) := by
  simp only [GaussField₂.frm, mul_sub, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem frm_div {g h : ℕ} (G : GaussField₂ p g) (c : Fin h → ℂ_[p]) (b : Fin h → G.CC) (e : G.CC) :
    G.frm c (fun i => b i / e) = G.frm c b / e := by
  simp only [GaussField₂.frm, Finset.sum_div, mul_div_assoc]

theorem eta_eq_mul_div_of_same_point (hC : ClassesOfPoint p) (hO : ClosedFormWeightSeparation p) {x1 x : z'.G.CC} {y : Fin (M'.d + 1) → z'.G.CC}
    (h1 : z'.Cl x1) (h : z'.Cl x) (a1 : z'.HasBlockPointAt x1 y) (a : z'.HasBlockPointAt x y) {o : Fin (M'.d + 1)} (ho : z'.E x1 o o ≠ 0)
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

variable {s : Step z z'} {Γ : Subgroup (X.F × RingAut z'.G.CC)} {mp : Γ →* Equiv.Perm z'.G.CC}
  {q : X.F → (M'.B →ₗ[ℤ_[p]] M'.B)}

theorem twist_fixes_normalised_eta (hP : IsPairGroupAction₂ s Γ mp q) {x : z'.G.CC} (h : z'.Cl x) {Y : Fin M'.h → z'.G.CC} {j0 j : Fin (M.d + 1)}
    (hY : ∀ i, z'.eta x i (s.ι j) = z'.E x (s.ι j0) (s.ι j) * Y i) (h0 : z'.E x (s.ι j0) (s.ι j) ≠ 0) {g : Γ}
    (hg : mp g x = x) : tw z' (q g.1.1) g.1.2 Y = Y := by
  obtain ⟨g1, -, g2, g3, -⟩ := hP.2.1 g
  have e1 : tw z' (q g.1.1) g.1.2 (fun i => z'.eta x i (s.ι j)) = fun i => z'.eta x i (s.ι j) :=
    funext fun i => by rw [← g3 x h i j, hg]
  have e2 := form_twist_of_invariant _ _ g2 _ (form_conjugation_map_eq s hP.1 g1 j0) fun i => z'.eta x i (s.ι j)
  rw [e1] at e2
  funext i
  have e3 := congrFun e1 i
  rw [funext hY, twist_const_mul] at e3
  exact mul_left_cancel₀ h0 ((congrArg (· * _) e2).trans (e3.trans (hY i)))

theorem visibility_congruences_core (hC : ClassesOfPoint p) (hK : CommutingEndomorphismKillsPoint p) (hO : ClosedFormWeightSeparation p) (hP : IsPairGroupAction₂ s Γ mp q)
    {x1 x2 : z'.G.CC} {y : Fin (M'.d + 1) → z'.G.CC} (h1 : z'.Cl x1) (h2 : z'.Cl x2) (a1 : z'.HasBlockPointAt x1 y)
    (a2 : z'.HasBlockPointAt x2 y) {κ1 κ2 : z.G.CC} (c1 : z.Cl κ1) (c2 : z.Cl κ2) (u1 : s.Clu x1 κ1) (u2 : s.Clu x2 κ2)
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
  have l1 := eta_eq_mul_div_of_same_point hC hO h1 h1 a1 a1 ho
  have l2 := eta_eq_mul_div_of_same_point hC hO h1 h2 a1 a2 ho
  have f1 : tw z' (q t1.1.1) t1.1.2 Y = Y := twist_fixes_normalised_eta hP h1 (fun i => l1 i _) ho b1
  have f2 : tw z' (q t2.1.1) t2.1.2 Y = Y := by
    obtain ⟨i, j, hij⟩ := ho2
    exact twist_fixes_normalised_eta hP h2 (fun i => l2 i _) (left_ne_zero_of_mul (l2 i _ ▸ hij)) b4
  have cmp : ∀ a b : Γ, ∀ w, tw z' (q (a * b).1.1) (a * b).1.2 w =
      tw z' (q a.1.1) a.1.2 (tw z' (q b.1.1) b.1.2 w) := fun a b w => by
    rw [← twist_comp_mul _ _ _ _ (hP.2.1 a).2.2.1, ← conjugation_map_mul s hP.1 (hP.2.1 a).1 (hP.2.1 b).1]
    rfl
  have f3 : tw z' (q (t2⁻¹ * t1).1.1) (t2⁻¹ * t1).1.2 Y = Y := by
    rw [cmp, f1]
    conv_lhs => rw [← f2]
    rw [← cmp, inv_mul_cancel]
    exact (congrArg (fun r => tw z' r 1 Y) (conjugation_map_one hP.1)).trans (twist_id_one Y)
  obtain ⟨n1, n2, n3, -⟩ := hP.2.1 (t2⁻¹ * t1)
  set g := t2⁻¹ * t1 with hg
  have f4 : ∀ i, g.1.2 (Y i) = Y i := hB _ n2 (fun a => by
      show t2.1.2.symm (t1.1.2 (s.φ a)) = _
      rw [b2, ← b5, RingEquiv.symm_apply_apply]) fun j => by
    have := form_twist_of_invariant _ _ n3 _ (form_conjugation_map_eq s hP.1 n1 j) Y
    rw [f3, hY, frm_div] at this
    exact this.symm
  obtain ⟨H, H1, H2⟩ := id_sub_conjugation_commutes_with_action (z' := z') s hP.1 hC n1
  have f5 := hK X M' z' x1 (LinearMap.id - q g.1.1) H h1 H1 H2 fun i k => by
    have e := congrFun f3 i
    simp only [tw, f4] at e
    have e' := congrFun (twist_id_one (z' := z') Y) i
    simp only [tw, RingAut.one_apply] at e'
    simp only [LinearMap.sub_apply, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, l1 _ k]
    simp only [mul_left_comm _ (z'.E x1 (s.ι j0) k), ← Finset.mul_sum]
    exact sub_eq_zero.mpr (congrArg _ (e'.trans e.symm))
  have v1 := (hP.2.1 g1).1
  have v2 := (hP.2.1 g2).1
  obtain ⟨m1, m2⟩ := commutator_mem_and_ab_eq_zero₅ M v1 v2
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
    rw [et_neg]
    exact eq_add_neg_of_add_eq ((n7 x1).symm.trans f6)
  obtain ⟨c, hc, hc'⟩ := (hC X M' z').2.1
  have f8 : z'.P x1 σ = -M'.ab (g1 * g2 * g1⁻¹ * g2⁻¹).1.1 :=
    et_inj z' hc hc' (by rw [et_P z' ⟨_, f7⟩, f7]; ring)
  have f9 := f5 σ ⟨_, f7⟩
  rw [f8, map_neg, neg_eq_zero, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, hP.1 _ n1 _ m3] at f9
  refine hI _ v1 _ v2 _ n1 b8 b10 (fun i => ?_) f9.symm
  show _ ∣ M.ab (t2.1.1⁻¹ * t1.1.1) i - _
  rw [level_ab_mul_eq_add M (M.V.inv_mem (hP.2.1 t2).1) (hP.2.1 t1).1, level_ab_inv_eq_neg M (hP.2.1 t2).1]
  convert dvd_sub (b3 i) (b6 i) using 1
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring
end
end AbsoluteGrothendieck.W80.V
