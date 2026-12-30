import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Visibility.Commutation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.LevelSubgroups.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.Cocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.VisiblePoints.Statement


namespace AbsoluteGrothendieck.W80.V
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W80.I

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem exists_mem_level_ab_eq_atEveryPrime (M : ModAtEveryPrime X) (a : M.B) : ∃ v ∈ M.V, M.ab v = a := (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).2 a

theorem conj_mem_of_isModPowerKernel₅_atEveryPrime {k : ℕ} (hV : M.IsModPowerKernel k M'.V) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M'.V) : v * w * v⁻¹ ∈ M'.V := by
  obtain ⟨h1, h2⟩ := (hV w).mp hw
  refine (hV _).mpr ⟨M.V.mul_mem (M.V.mul_mem hv h1) (M.V.inv_mem hv), ?_⟩
  rwa [Sex.isHom_apply_conj₂ (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1 hv h1]

theorem twist_comp_mul_atEveryPrime (q q' : M'.B →ₗ[ℤ_[p]] M'.B) (γ γ' : RingAut z'.G.CC) (hγ : ∀ a, γ (z'.G.io a) = z'.G.io a)
    (y : Fin M'.h → z'.G.CC) : twAtEveryPrime z' (q.comp q') (γ * γ') y = twAtEveryPrime z' q γ (twAtEveryPrime z' q' γ' y) := by
  funext i
  have h1 : ∀ a, γ (z'.G.zp a) = z'.G.zp a := fun a => hγ _
  simp only [twAtEveryPrime, map_sum, map_mul, h1, Finset.mul_sum, LinearMap.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padicInt_linearMap_apply_eq_sum_single q, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_assoc]; rfl

theorem twist_id_one_atEveryPrime (y : Fin M'.h → z'.G.CC) : twAtEveryPrime z' LinearMap.id 1 y = y := by
  funext i
  simp [twAtEveryPrime, Pi.single_apply, apply_ite z'.G.zp]

theorem twist_const_mul_atEveryPrime (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (c : z'.G.CC) (y : Fin M'.h → z'.G.CC) (i) :
    twAtEveryPrime z' q γ (fun i => c * y i) i = γ c * twAtEveryPrime z' q γ y i := by
  simp only [twAtEveryPrime, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem form_twist_of_invariant_atEveryPrime (q : M'.B →ₗ[ℤ_[p]] M'.B) (γ : RingAut z'.G.CC) (hγ : ∀ a, γ (z'.G.io a) = z'.G.io a)
    (c : Fin M'.h → ℂ_[p]) (hc : ∀ a, form c (q a) = form c a) (y : Fin M'.h → z'.G.CC) :
    z'.G.frm c (twAtEveryPrime z' q γ y) = γ (z'.G.frm c y) := by
  simp only [GaussField₂.frm, twAtEveryPrime, map_sum, map_mul, hγ, Finset.mul_sum]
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

theorem conjugation_map_mul_atEveryPrime {v v' : X.F} (hv : v ∈ M.V) (hv' : v' ∈ M.V) : q (v * v') = (q v).comp (q v') :=
  LinearMap.ext fun a => by
    obtain ⟨w, hw, rfl⟩ := exists_mem_level_ab_eq_atEveryPrime M' a
    rw [LinearMap.comp_apply, hq _ (M.V.mul_mem hv hv') _ hw, hq _ hv' _ hw, hq _ hv _ (conj_mem_of_isModPowerKernel₅_atEveryPrime s.hV hv' hw)]
    congr 1; group

omit s in
theorem conjugation_map_one_atEveryPrime : q 1 = LinearMap.id := LinearMap.ext fun a => by
  obtain ⟨w, hw, rfl⟩ := exists_mem_level_ab_eq_atEveryPrime M' a
  rw [hq _ M.V.one_mem _ hw]; simp

theorem form_conjugation_map_eq_atEveryPrime {v : X.F} (hv : v ∈ M.V) (j : Fin (M.d + 1)) (a : M'.B) :
    form (z'.c (s.ι j)) (q v a) = form (z'.c (s.ι j)) a := by
  obtain ⟨w, hw, rfl⟩ := exists_mem_level_ab_eq_atEveryPrime M' a
  rw [hq _ hv _ hw, s.hc, s.hc, ← s.hπ _ hw, ← s.hπ _ (conj_mem_of_isModPowerKernel₅_atEveryPrime s.hV hv hw),
    Sex.isHom_apply_conj₂ (Sex.isHom_and_surjective_abelianisation_atEveryPrime M).1 hv ((s.hV w).mp hw).1]

theorem id_sub_conjugation_commutes_with_action_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {g : X.F} (hg : g ∈ M.V) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M'.V, ∀ w ∈ M'.V,
      M'.ab w = (LinearMap.id - q g : M'.B →ₗ[ℤ_[p]] M'.B) (M'.ab v) →
      M'.ab (X.ρ u w) = (LinearMap.id - q g : M'.B →ₗ[ℤ_[p]] M'.B) (M'.ab (X.ρ u v)) := by
  obtain ⟨H, h1, -, h2⟩ := Ps.ps_ev_u_atEveryPrime hC z' g
  obtain ⟨c, hc, hc'⟩ := (hC X M' z').2.1
  refine ⟨H, h1, fun u hu v hv w hw e => ?_⟩
  obtain ⟨⟨k1, k2⟩, k3⟩ := h2 u hu
  have hn := conj_mem_of_isModPowerKernel₅_atEveryPrime s.hV hg hv
  have m1 := M'.V.mul_mem (M'.V.mul_mem hw (M'.V.inv_mem hv)) hn
  have e1 : M'.ab (w * v⁻¹ * (g * v * g⁻¹)) = 0 := by
    rw [level_ab_mul_eq_add_atEveryPrime _ (M'.V.mul_mem hw (M'.V.inv_mem hv)) hn, level_ab_mul_eq_add_atEveryPrime _ hw (M'.V.inv_mem hv), level_ab_inv_eq_neg_atEveryPrime _ hv, e, ← hq _ hg _ hv]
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
    rw [← Sex.isHom_apply_conj₂ (Sex.isHom_and_surjective_abelianisation_atEveryPrime M').1 k3 r2,
      hq _ hg _ (M'.V.mul_mem (M'.V.mul_mem k3 r2) (M'.V.inv_mem k3))]
    congr 1
    simp only [map_mul, map_inv]
    group
  rw [map_mul, map_mul, map_inv, level_ab_mul_eq_add_atEveryPrime _ (M'.V.mul_mem r1 (M'.V.inv_mem r2)) r3,
    level_ab_mul_eq_add_atEveryPrime _ r1 (M'.V.inv_mem r2), level_ab_inv_eq_neg_atEveryPrime _ r2, e3] at e2
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  linear_combination e2

end

end AbsoluteGrothendieck.W80.V
