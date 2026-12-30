import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexMapExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GluingToPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.FlowCharacter

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem sum_mul_cocycle_mul {F X R : Type} [Group F] [MulAction F X] [Fintype X] [CommRing R] {μ : F → X → R} (a : ovA μ) (κ : X → R) (g h) : ∑ x, κ x * μ (g * h) x = ∑ x, κ x * μ g x + ∑ x, κ (g • x) * μ h x := by
  simp only [a g h, mul_add, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp (MulAction.toPerm g) fun x => κ x * μ h (g⁻¹ • x)]
  simp
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {W : Subgroup Y.Q} {y g} (gd : G.Good p y g)
include gd
theorem sum_vertex_relation_eq_zero (w) {L : Y.Q → ℤ_[p]} (h : IsHom p (G.D w) L) : ∑ b : {b // G.vx b = w}, L (G.y b.1) = 0 := by
  obtain ⟨u, hu⟩ := gd.2.2.2.2.2.1
  let l : G.D w →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (L d)) fun a b => h.2 _ a.2 _ b.2
  have h1 := congrArg (fun d => (l d).toAdd) (gd.1.1 w).2.1.2.2.1
  simp only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, mul_inv_cancel_comm, mul_inv_cancel, List.prod_ofFn, Finset.prod_const_one, one_mul, toAdd_prod, map_one, toAdd_one] at h1
  refine mul_left_cancel₀ (u w).ne_zero ?_
  rw [mul_zero, ← h1, ← Equiv.sum_comp (G.ev w), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨d, a, b⟩ := hu w j
  have := Ps.character_padicPower (l := fun d : G.D w => (l d).toAdd) ⟨(h.1.comp_continuous continuous_subtype_val Subtype.property).continuousOn, fun a _ b _ => h.2 _ a.2 _ b.2⟩
    (Ps.padicPower_restrict_closed (gd.1.1 w).1 (by have := G.hy (G.ev w j).1; rwa [(G.ev w j).2] at this) (⟨d, a⟩⁻¹ * G.z w j * ⟨d, a⟩).2 b)
  refine this.symm.trans (show (l (⟨d, a⟩⁻¹ * G.z w j * ⟨d, a⟩)).toAdd = _ by simp)
theorem sum_relations_eq_zero {X : Type} [MulAction Y.Q X] [Fintype X] {μ : Y.Q → X → ℤ_[p]} (c : Continuous μ) (a : ovA μ) (κ : _ → X → ℤ_[p]) (i : ∀ w, ∀ d ∈ G.D w, ∀ x, κ w (d • x) = κ w x) :
    ∑ e, ∑ x, (κ (G.vo e) ((G.t e)⁻¹ • x) - κ (G.vt e) x) * μ (G.c e) x = 0 := by
  have := Fintype.sum_fiberwise G.vx fun b => ∑ x, κ (G.vx b) x * μ (G.y b) x
  rw [Finset.sum_eq_zero fun w _ => Eq.trans (Finset.sum_congr rfl fun b _ => by rw [b.2]) (sum_vertex_relation_eq_zero gd w (L := fun d => ∑ x, κ w x * μ d x) ⟨by fun_prop, fun g m h _ => by simp only [sum_mul_cocycle_mul a, i w g m]⟩)] at this
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
  rw [← neg_eq_zero, this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have s := sum_mul_cocycle_mul a (fun x => κ (G.vo e) ((G.t e)⁻¹ • x)) (G.t e) (G.y (.inl (e, false)))
  have t := sum_mul_cocycle_mul a (fun x => κ (G.vo e) ((G.t e)⁻¹ • x)) (G.c e) (G.t e * G.y (.inl (e, false)))
  have r : ∀ x, κ (G.vo e) ((G.t e)⁻¹ • G.c e • x) = κ (G.vo e) ((G.t e)⁻¹ • x) := fun x => by simpa [mul_smul] using i _ _ ((edge_generator_eq_and_zpowers_mem gd.1 e).2 _ (Subgroup.mem_zpowers _)).2 ((G.t e)⁻¹ • x)
  rw [show G.c e * (G.t e * G.y (.inl (e, false))) = G.t e by rw [(edge_generator_eq_and_zpowers_mem gd.1 e).1]; group] at t
  simp only [r, inv_smul_smul] at s t
  simp only [sub_mul, Finset.sum_sub_distrib]
  show _ = ∑ x, κ (G.vt e) x * μ (G.c e) x + ∑ x, κ (G.vo e) x * μ _ x
  linear_combination s + t
variable {I} (hI : IsIntersectionPairingFamily (Y := Y) I) (cr : IsOpenCharacteristicSubgroup W)
include hI cr
theorem pairing_conj_vertex_edge_pow_index_eq_zero (e) {w z d} (a : z ∈ G.D w) (b : d * z * d⁻¹ ∈ W) : I W (d * z * d⁻¹) (G.c e ^ W.index) = 0 := by_contra fun n0 => by
  have nm := normal_of_Cr cr
  have o := cr.1
  have := QuotientGroup.discreteTopology o
  have := W.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Y.Q ⧸ W)
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  let S := (Subgroup.zpowers (G.c e)).map (QuotientGroup.mk' W)
  let α i (x : Y.Q ⧸ W) : ℤ_[p] := if i = e ∧ x ∈ S then 1 else 0
  have α1 : ∀ i, ∀ s ∈ Subgroup.zpowers (G.c i), ∀ x, α i (s • x) = α i x := fun i s m x => if_congr (and_congr_right fun t => smul_mem_map_mk_iff (t ▸ m) x) rfl rfl
  have α2 : ∀ i, ∀ s ∈ Subgroup.zpowers (G.c i), ∀ x, ovE (A := Multiplicative ℤ_[p]) ovT G 1 (fun i x => ofAdd (α i x)) i s x := fun i s m x => by simp [ovE, ovT, α1 i _ (inv_mem m)]
  obtain ⟨φ, κ, cφ, φ1, φ2, φ3⟩ : ∃ (φ : Y.Q → Y.Q ⧸ W → ℤ_[p]) (κ : _ → _ → ℤ_[p]), Continuous φ ∧ ovA φ ∧ (∀ w, ∀ d ∈ G.D w, ∀ x, φ d x + κ w (d⁻¹ • x) = κ w x) ∧
      ∀ i x, φ (G.t i) x + κ (G.vo i) ((G.t i)⁻¹ • x) = κ (G.vt i) x + α i x := by
    obtain ⟨H, κ, c, h1, -, h2, h3⟩ := exists_glue_vertex_cochains ovT (proP_surfaceGroup Y) gd.1 (Pt.lim_main p _ _ _ G gd.2.2.2.2.1) proP_multiplicative_padicInt₃ (fun _ => continuous_const) 1 _ (fun _ => continuousOn_const)
      (fun _ => isCochainWithBoundary_ovT_iff_ovZ.2 fun _ _ _ _ _ => (one_mul 1).symm) (fun i s m x _ => α2 i s m x) 0
    exact ⟨H, κ, c, fun g h => isCochainWithBoundary_ovT_iff_ovZ.1 h1 g trivial h trivial, fun w d m x => (h2 w d m x).trans (mul_one _), fun i x => h3 i x fun s m => α2 i s m _⟩
  have φ4 : ∀ w, ∀ d ∈ G.D w, d ∈ W → ∀ x, φ d x = 0 := fun w d m t x => by simpa [(smul_quotient_eq_self_iff x).2 (inv_mem t)] using φ2 w d m x
  have ih : IsHom p W (φ · 1) := ⟨by fun_prop, fun g m h _ => (φ1 g h 1).trans (by rw [(smul_quotient_eq_self_iff _).2 (inv_mem m)])⟩
  have cm : ∀ {m : Y.Q → ℤ_[p]} {μ : Y.Q → Y.Q ⧸ W → ℤ_[p]}, (∀ z ∈ W, ∀ g : Y.Q, μ z g = m (g⁻¹ * z * g)) → ∀ i, ∀ s ∈ Subgroup.zpowers (G.c i), s ∈ W → ∀ x, α i x * μ s x = α i x * m s := fun h i s m t x => by
    simp only [α]
    split_ifs with u
    · obtain ⟨rfl, _, ⟨j, rfl⟩, rfl⟩ := u
      obtain ⟨j', rfl⟩ := m
      exact congrArg _ ((h _ t _).trans (by congr 1; group))
    simp
  have ho := u_ho hI o b
  have pw := W.pow_index_mem
  obtain ⟨h, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨ε, he⟩ := pairing_dual_to_system_form hI o s
  have δ0 : ∀ v ∈ W, φ v 1 = 0 := fun v m => by
    have hv := u_ho hI o m
    generalize he0 : I W (d * z * d⁻¹) = f at ho n0
    have hm : IsZeroExtendedHom W fun u => f (G.c e ^ W.index) * I W v u - I W v (G.c e ^ W.index) * f u := ⟨(continuous_const.mul hv.1).sub (continuous_const.mul ho.1), fun u t => by simp [hv.2.1 u t, ho.2.1 u t],
      fun u i t j => by simp only [hv.2.2 u i t j, ho.2.2 u i t j]; ring⟩
    obtain ⟨μ, cμ, μ1, μ2⟩ := exists_shapiro_cocycle_of_isHom o (isHom_of_Ho_of_le hm le_rfl)
    have := product_eq_zero_of_split_vertices_edges gd o cφ cμ φ1 μ1 κ (fun _ _ => True) (by simp) (fun w d m x _ => φ2 w d m x) (by simp) (fun i s m t x => ⟨φ4 _ _ ((edge_generator_eq_and_zpowers_mem gd.1 i).2 s m).1 t x, by
      rw [φ3, add_sub_cancel_left, cm (m := fun u => f (G.c e ^ W.index) * I W v u - I W v (G.c e ^ W.index) * f u) μ2 i s m t]
      obtain rfl | n := eq_or_ne i e
      · have := kf_l pw hm (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _) (Subgroup.le_topologicalClosure _ m) (gd.2.1.1 i).1.1 (by ring)
        rw [form_pow_eq_mul hm t] at this
        exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (index_cast_padicInt_ne_zero o))
      simp [α, n]⟩) _ _ s.2.1
    have μ3 : ∀ u : W, μ u 1 = _ := fun u => (μ2 u u.2 1).trans (by rw [inv_one, one_mul, mul_one])
    have u1 := he _ b _ ih
    have u2 := he _ m _ ih
    rw [he0, ← additive_cocycle_inv_conj φ1 d b, φ4 w _ (by simpa [mul_assoc] using a) (nm.conj_mem' _ b d)] at u1
    refine mul_left_cancel₀ n0 ?_
    have u3 : ∀ (a b : Fin h → Y.Q) (l f m : Y.Q → ℤ_[p]) r t, familySymplecticForm a b l (fun u => r * m u - t * f u) = t * familySymplecticForm a b f l - r * familySymplecticForm a b m l := fun _ _ _ _ _ _ _ => by
      simp only [familySymplecticForm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    replace this := (u3 _ _ (φ · 1) f (I W v) _ _).symm.trans (Eq.trans (by simp only [familySymplecticForm, μ3]; rfl) this)
    linear_combination f (G.c e ^ W.index) * u2 + ε * this - I W v (G.c e ^ W.index) * u1
  obtain ⟨β, β1, -⟩ := cochains_conj_of_eq_on_stabilizers (A := Multiplicative ℤ_[p]) ovT (Z := ⊤) (u := φ) (u' := 1) (isCochainWithBoundary_ovT_iff_ovZ.2 fun g _ h _ => φ1 g h) (isCochainWithBoundary_ovT_iff_ovZ.2 fun _ _ _ _ _ => (one_mul 1).symm) fun v _ x t => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have m := (smul_quotient_eq_self_iff _).1 t
    exact (additive_cocycle_inv_conj φ1 x m _).symm.trans ((congrArg _ (by simp [smul_quotient_eq_mul])).trans (δ0 _ (nm.conj_mem' _ m x)))
  replace β1 : ∀ g x, (β x).toAdd + φ g x = (β (g⁻¹ • x)).toAdd := fun g x => (β1 g trivial x).trans (one_mul _)
  obtain ⟨μ, cμ, μ1, μ2⟩ := exists_shapiro_cocycle_of_isHom o (isHom_of_Ho_of_le ho le_rfl)
  have t := sum_relations_eq_zero gd cμ μ1 (fun w x => κ w x + (β x).toAdd) fun w d m x => by
    have i := φ2 w _ (inv_mem m) x
    have j := β1 d⁻¹ x
    rw [inv_inv] at i j
    linear_combination i - j
  have r : ∀ i x, κ (G.vo i) ((G.t i)⁻¹ • x) + (β ((G.t i)⁻¹ • x)).toAdd - (κ (G.vt i) x + (β x).toAdd) = α i x := fun i x => by linear_combination φ3 i x - β1 (G.t i) x
  simp only [r] at t
  rw [Finset.sum_eq_single e (fun i _ n => by simp [α, n]) (by simp)] at t
  have u : ∀ n : ℕ, ∑ x, α e x * μ (G.c e ^ n) x = 0 := fun n => by
    induction n with
    | zero => simpa using sum_mul_cocycle_mul μ1 (α e) 1 1
    | succ n ih => simp only [pow_succ', sum_mul_cocycle_mul μ1, t, α1 e _ (Subgroup.mem_zpowers _), ih, add_zero]
  replace u := u W.index
  simp only [cm μ2 e _ (pow_mem (Subgroup.mem_zpowers _) _) (pw _), ← Finset.sum_mul] at u
  exact Finset.filter_eq_empty_iff.1 (by simpa [α, -Finset.filter_eq_empty_iff] using (mul_eq_zero.1 u).resolve_right n0) (Finset.mem_univ (1 : Y.Q ⧸ W)) (one_mem S)
theorem pairing_vertex_edge_eq_zero {w z d} (a : z ∈ G.D w) (b : d * z * d⁻¹ ∈ W) {c} (m : c ∈ W) {e f} (h : f * c * f⁻¹ ∈ Cyc (G.c e)) : I W (d * z * d⁻¹) c = 0 := by
  have nm := normal_of_Cr cr
  have b' : f * d * z * (f * d)⁻¹ ∈ W := by simpa [mul_assoc] using nm.conj_mem _ b f
  have := kf_l W.pow_index_mem (u_ho hI cr.1 b') (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.self_mem_cyc₃ _) h (gd.2.1.1 e).1.1 (pairing_conj_vertex_edge_pow_index_eq_zero gd hI cr e a b')
  rw [form_pow_eq_mul (u_ho hI cr.1 b') (nm.conj_mem _ m f)] at this
  have t := (hI W cr.1).2.2.1 (MulAut.conj f) 1 ⟨(continuous_const.mul continuous_id).mul continuous_const, fun l m _ _ => by simp [om]⟩ (Ke_of_Cr cr ((continuous_const.mul continuous_id).mul continuous_const)) (d * z * d⁻¹) c
  rw [← (mul_eq_zero.1 this).resolve_left (index_cast_padicInt_ne_zero cr.1)]
  simpa [mul_assoc] using t.symm
end ProPGrothendieck.SO.FiniteOrbits₃
