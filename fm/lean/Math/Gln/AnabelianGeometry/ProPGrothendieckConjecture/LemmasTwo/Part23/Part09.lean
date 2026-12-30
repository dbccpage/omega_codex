import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroupNormalizer

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open Subgroup (centralizer)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p}
theorem g2_pro (h : ProP p Q) (D : Subgroup Q) : ProP p D := fun N o _ => by
  obtain ⟨W, ow, e⟩ := isOpen_induced_iff.1 o
  have m : ∀ x : D, x.1 ∈ W ↔ x ∈ N := fun x => Set.ext_iff.1 e x
  obtain ⟨O, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ow ((m 1).2 N.one_mem)
  obtain ⟨n, hn⟩ := h O.toSubgroup O.isOpen inferInstance
  have d : N.index ∣ p ^ n := hn ▸ (Subgroup.index_dvd_of_le (show O.toSubgroup.subgroupOf D ≤ N from fun x a => (m x).1 (l a))).trans (Subgroup.relIndex_dvd_index_of_normal _ D)
  exact ((Nat.dvd_prime_pow Fact.out).1 d).imp fun _ o => o.2
theorem g2_sub {D : Subgroup Q} (y d : D) : d ∈ Cyc y ↔ d.1 ∈ Cyc y.1 := by
  change d ∈ closure (Subgroup.zpowers y : Set D) ↔ d.1 ∈ closure (Subgroup.zpowers y.1 : Set Q)
  rw [closure_subtype, show Subgroup.zpowers y.1 = (Subgroup.zpowers y).map D.subtype from (MonoidHom.map_zpowers D.subtype y).symm]
  rfl
theorem g2_self (y : Q) : y ∈ Cyc y := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
def g2N (j : Q →* E) (D : Subgroup Q) : Subgroup E := Subgroup.normalizer (D.map j : Set E)
abbrev g2c (j : Q →* E) (q : Q) (S : Subgroup E) : Subgroup E := S.map (MulAut.conj (j q)).toMonoidHom
omit [TopologicalSpace Q] [Pf Q] [TopologicalSpace E] [Pf E] in
theorem g2_back (q : Q) (S : Subgroup E) : g2c j q⁻¹ (g2c j q S) = S := by
  ext x
  simp only [Subgroup.mem_map_equiv]
  simp [mul_assoc]
variable (H : IsFiniteIndexLocalAction j κ r)
include H
theorem mem_normalizer_image_iff (D : Subgroup Q) (e : E) : e ∈ g2N j D ↔ ∀ d, d ∈ D ↔ κ e d ∈ D := MarkedSurfaceGroups.mem_normalizer_map_iff H.2.2.2.1 H.2.2.2.2.2.2.2.1 D e
theorem continuous_outer_action_uncurry : Continuous fun z : E × Q => κ z.1 z.2 := MarkedSurfaceGroups.wd_orb j κ H.2.2.1 H.2.2.2.1 H.2.2.2.2.2.2.2.1
theorem action_image_eq_conj (q : Q) : κ (j q) = MulAut.conj q := MulEquiv.ext fun z => H.2.2.2.1 (by rw [H.2.2.2.2.2.2.2.1, MulAut.conj_apply, map_mul, map_mul, map_inv])
theorem projection_image_eq_one (q : Q) : r (j q) = 1 := DFunLike.congr_fun H.2.2.2.2.2.2.1 q
theorem g2_cl {D : Subgroup Q} (hD : IsClosed (D : Set Q)) : IsClosed (g2N j D : Set E) := by
  have ce : ∀ d, Continuous fun e => κ e d := fun d => (continuous_outer_action_uncurry H).comp (.prodMk_left d)
  have : (g2N j D : Set E) = ⋂ d ∈ D, (fun e => κ e d) ⁻¹' D ∩ (fun e => κ e⁻¹ d) ⁻¹' D := by
    ext e
    simp only [SetLike.mem_coe, mem_normalizer_image_iff H, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by simpa using (h _ a).2⟩⟩
  rw [this]
  exact isClosed_biInter fun d _ => (hD.preimage (ce d)).inter (hD.preimage ((ce d).comp continuous_inv))
theorem mem_procyclic_iff_apply_mem (e : E) (y d : Q) : d ∈ Cyc y ↔ κ e d ∈ Cyc (κ e y) :=
  ⟨map_mem_cyc_map₄ (κ e) ((continuous_outer_action_uncurry H).comp (.prodMk_right e)), fun h => by simpa using map_mem_cyc_map₄ (κ e⁻¹) ((continuous_outer_action_uncurry H).comp (.prodMk_right e⁻¹)) h⟩
theorem procyclic_apply_eq_of_eq (e : E) {a b : Q} (h : Cyc a = Cyc b) : Cyc (κ e a) = Cyc (κ e b) := by
  ext d
  obtain ⟨d, rfl⟩ := (κ e).surjective d
  rw [← mem_procyclic_iff_apply_mem H, ← mem_procyclic_iff_apply_mem H, h]
theorem g2_nz (y : Q) (e : E) : e ∈ AssociatedSubgroup j y ↔ Cyc (κ e y) = Cyc y := by
  refine (mem_normalizer_image_iff H (Cyc y) e).trans ⟨fun h => Subgroup.ext fun d => ?_, fun h d => by rw [mem_procyclic_iff_apply_mem H e, h]⟩
  obtain ⟨d, rfl⟩ := (κ e).surjective d
  rw [← mem_procyclic_iff_apply_mem H, h]
theorem section_conj (q : Q) {S : Subgroup E} (h : FirstSubgroupCondition r S) : FirstSubgroupCondition r (g2c j q S) := by
  refine ⟨(h.1.isCompact.image (show Continuous fun x : E => j q * x * (j q)⁻¹ by fun_prop)).isClosed, mem_of_superset h.2 ?_⟩
  rintro _ ⟨x, m, rfl⟩
  exact ⟨_, ⟨x, m, rfl⟩, by simp [projection_image_eq_one H]⟩
omit H in
variable (j κ r) in
def g2S {k n : ℕ} (G : CuspidalGraphOfGroups Q k n) (v : Fin (G.r + 1)) (S : Subgroup E) : Prop := S ≤ g2N j (G.D v) ∧ FirstSubgroupCondition r S ∧
  ((∃ t ∈ g2N j (G.D v), Tq κ r t ∧ S ≤ centralizer {t}) ∨ ∃ b, G.vx b = v ∧ G.y b ≠ 1 ∧ S ≤ AssociatedSubgroup j (G.y b))
theorem g2_loc (vt : SingleCurveClaim) {k n : ℕ} {G : CuspidalGraphOfGroups Q k n} {v} (hD : IsClosed (G.D v : Set Q)) (rg : G.Rig) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (U : OpenSubgroup E)
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (fL : FiniteDimensional ℚ_[p] L)
    (cm : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) fun (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) c => ∃ e ∈ U, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d)
    {ψ : Q → ℂ_[p]} (w : SubgroupFunctionCondition κ r ⊤ 0 ψ) {S S' : Subgroup E} (s : g2S j κ r G v S) (s' : g2S j κ r G v S') : DifferenceIsCoboundary j r ψ S S' := by
  obtain ⟨hp, pro, hj, hi, hr, -, -, hκ, n1, n2⟩ := id H
  obtain ⟨c1, jN, -, c4⟩ := MarkedSurfaceGroups.vertexGroup_normalizer_spec hi hκ hj G v hD rg nat (g2N j (G.D v)) rfl
  have nm := mem_normalizer_image_iff H (G.D v)
  unfold g2S at s s'
  generalize g2N j (G.D v) = N at *
  have : Pf N := { toCompactSpace := isCompact_iff_compactSpace.1 c1.isCompact }
  have : Pf (G.D v) := { toCompactSpace := isCompact_iff_compactSpace.1 hD.isCompact }
  let i : G.D v →* N := (j.comp (G.D v).subtype).codRestrict _ fun d => (jN _).2 d.2
  have ii : Injective i := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  have ir : ∀ e : N, e.1 ∈ j.range → e ∈ i.range := fun e ⟨q, a⟩ => ⟨⟨q, (jN q).1 (a ▸ e.2)⟩, Subtype.ext a⟩
  obtain ⟨κ', hκ'⟩ := exists_mulAut_conj_of_normal_range i ii ⟨by rintro _ ⟨d, rfl⟩ e; exact ir _ ⟨κ e d, hκ e d⟩⟩
  have kk : ∀ e d, (κ' e d).1 = κ e d := fun e d => hi ((congrArg Subtype.val (hκ' e d)).trans (hκ _ _).symm)
  have tv : Tendsto (Subtype.val : N → E) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto 1
  have H' : IsFiniteIndexLocalAction i κ' (r.comp N.subtype) := ⟨hp, g2_pro pro _, (hj.comp continuous_subtype_val).subtype_mk _, ii, hr.comp continuous_subtype_val,
    Subgroup.isOpen_of_mem_nhds _ (mem_of_superset s.2.1.2 (by rintro _ ⟨x, m, rfl⟩; exact ⟨⟨x, s.1 m⟩, rfl⟩)), MonoidHom.ext fun d => projection_image_eq_one H d, hκ',
    (tv.eventually n1).mono fun e a b => ir e (a b), fun e a => (n2 e a).imp fun _ b => ir _ b⟩
  have sp : ∀ S : Subgroup E, ((∃ t ∈ N, Tq κ r t ∧ S ≤ centralizer {t}) ∨ ∃ b, G.vx b = v ∧ G.y b ≠ 1 ∧ S ≤ AssociatedSubgroup j (G.y b)) → SetFamilySubgroupCondition i κ' (r.comp N.subtype) (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) (S.subgroupOf N) := by
    rintro S (⟨t, m, ⟨⟨t1, t2⟩, t3⟩, le⟩ | ⟨b, e, ne, le⟩)
    · refine .inl ⟨⟨t, m⟩, ⟨⟨t1, (Subgroup.orderOf_mk t m).trans t2⟩, fun d a => Subtype.ext (t3 _ ((kk ⟨t, m⟩ d).symm.trans (congrArg Subtype.val a)))⟩, fun x a => ?_⟩
      exact Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (le a)))
    · refine .inr ⟨⟨G.y b, e ▸ G.hy b⟩, ⟨_, .inr ⟨b, e, 1, one_mem _, rfl⟩, by simpa using g2_self (G.y b)⟩, fun a => ne (congrArg Subtype.val a), fun x a => (mem_normalizer_image_iff H' _ x).2 fun d => ?_⟩
      rw [g2_sub, g2_sub, kk]
      exact (mem_normalizer_image_iff H _ _).1 (le a) _
  obtain ⟨Ω, a1, a2, a3, M, C, θ, h, mc, law⟩ := cm
  obtain ⟨b, hb⟩ := vt p (G.D v) N i κ' _ H' (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) (ψ ∘ Subtype.val) _ _
    ⟨fun e x hx => c4 e e.2 x _ (kk e x) hx, U.comap N.subtype continuous_subtype_val, L, fL, Ω, a1, a2, a3, M, C, θ, h, mc, fun z σ c a ⟨e, e1, e2, e3⟩ => law z σ c a ⟨e, e1, e2, e3 ▸ kk e⟩⟩
    ⟨⟨w.1.1.comp continuous_subtype_val, fun x a => (a trivial).elim, fun x _ y _ => w.1.2.2 _ trivial _ trivial⟩, (tv.eventually w.2).mono fun e a y => by
      rw [Function.comp_apply, kk]; exact a y⟩ (sp S s.2.2) (sp S' s'.2.2)
  rw [(IsInducing.subtypeVal.prodMap IsInducing.subtypeVal).nhds_eq_comap, eventually_comap] at hb
  refine ⟨b, Eventually.mono hb fun z a m m' => ?_⟩
  exact a (⟨z.1, s.1 m⟩, ⟨z.2, (jN _).1 ((mul_mem_cancel_right (s.1 m)).1 (s'.1 m'))⟩) rfl m m'
theorem action_conj_image_apply (q : Q) (x : E) (d : Q) : κ ((MulAut.conj (j q)).toMonoidHom x) d = q * κ x (q⁻¹ * d * q) * q⁻¹ := by
  change κ (j q * x * (j q)⁻¹) d = _
  rw [← map_inv j, map_mul, map_mul, action_image_eq_conj H, action_image_eq_conj H]
  simp
omit H [TopologicalSpace Q] [Pf Q] in
theorem conj_mem_iff_of_mem {D : Subgroup Q} {s : Q} (m : s ∈ D) (x : Q) : s * x * s⁻¹ ∈ D ↔ x ∈ D := by
  rw [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m]
theorem section_at_flag {k n : ℕ} {G : CuspidalGraphOfGroups Q k n} (b) (hD : IsClosed (G.D (G.vx b) : Set Q)) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) : FirstSubgroupCondition r (AssociatedSubgroup j (G.y b) ⊓ g2N j (G.D (G.vx b))) := by
  have cl : IsClosed ((AssociatedSubgroup j (G.y b) ⊓ g2N j (G.D (G.vx b)) : Subgroup E) : Set E) := (g2_cl H (Subgroup.isClosed_topologicalClosure _)).inter (g2_cl H hD)
  have no : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, H.2.2.2.2.2.2.2.1 e q⟩⟩
  have key : ∀ a, ∃ β q, (∀ d, d ∈ G.D (G.vx b) ↔ κ (j q * a) d ∈ G.D (G.vx β)) ∧ Cyc (κ (j q * a) (G.y b)) = Cyc (G.y β) := fun a => by
    obtain ⟨u, I, f, n1, n2⟩ := nat a
    obtain ⟨s, s1, s2⟩ := n2 b
    refine ⟨I.τ b, (f (G.vx b) * s)⁻¹, fun d => ?_, ?_⟩
    · rw [n1, I.hvx, ← conj_mem_iff_of_mem (inv_mem s1), map_mul, action_image_eq_conj H]
      simp [mul_assoc]
    · rw [← MarkedGraphOfGroups.cyc_eq_of_padicPower_unit s2, map_mul, action_image_eq_conj H]
      simp [mul_assoc]
  choose β q h1 h2 using key
  have op := NodalFibres.isOpen_of_isClosed_of_finite_cosets ((AssociatedSubgroup j (G.y b) ⊓ g2N j (G.D (G.vx b))) ⊔ j.range) (by
    rw [Subgroup.mul_normal]
    exact (cl.isCompact.mul (isCompact_range H.2.2.1)).isClosed) β fun a c e => by
      have : (j (q a) * a)⁻¹ * (j (q c) * c) ∈ AssociatedSubgroup j (G.y b) ⊓ g2N j (G.D (G.vx b)) := by
        have u1 := h1 a
        have u2 := h1 c
        have u3 := (h2 c).trans (e ▸ h2 a).symm
        generalize j (q a) * a = x at *
        generalize j (q c) * c = y at *
        refine ⟨(g2_nz H _ _).2 (by simpa using procyclic_apply_eq_of_eq H x⁻¹ u3), (mem_normalizer_image_iff H _ _).2 fun d => ?_⟩
        rw [u2, u1, e]
        simp
      rw [show a⁻¹ * c = (j (q a) * a)⁻¹ * (j (q c) * c) * (c⁻¹ * ((j (q c))⁻¹ * j (q a)) * c⁻¹⁻¹) by group]
      exact mul_mem (Subgroup.mem_sup_left this) (Subgroup.mem_sup_right (no.1 _ (mul_mem (inv_mem ⟨_, rfl⟩) ⟨_, rfl⟩) _))
  refine ⟨cl, mem_of_superset ((MarkedSurfaceGroups.wd_open r H.2.2.2.2.1 H.2.2.2.2.2.1 _ op).mem_nhds ⟨1, one_mem _, map_one r⟩) ?_⟩
  rw [Subgroup.mul_normal]
  rintro _ ⟨_, ⟨x, m, _, ⟨z, rfl⟩, rfl⟩, rfl⟩
  exact ⟨x, m, by simp [projection_image_eq_one H]⟩
theorem exists_section_special_at_edge_ends {k n : ℕ} {G : CuspidalGraphOfGroups Q k n} {x} (st : G.Str p x) (cs : G.Cls x) (rg : G.Rig) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (a : Fin k) :
    ∃ S, g2S j κ r G (G.vt a) S ∧ g2S j κ r G (G.vo a) (g2c j (G.t a)⁻¹ S) := by
  have se := section_at_flag H (.inl (a, true)) (st.1 _).1 nat
  have c1 : G.c a ≠ 1 := (cs.1 a).1.1
  have ry : G.y (.inl (a, false)) = (G.t a)⁻¹ * (G.c a)⁻¹ * G.t a := by
    rw [show (G.c a)⁻¹ = _ from (eq_inv_of_mul_eq_one_left (st.2.1 a)).symm]; group
  refine ⟨_, ⟨inf_le_right, se, .inr ⟨_, rfl, c1, inf_le_left⟩⟩, ?_, section_conj H _ se, .inr ⟨_, rfl, fun o => c1 ?_, ?_⟩⟩
  · rintro _ ⟨e, ⟨m, m'⟩, rfl⟩
    replace m' := (mem_normalizer_image_iff H (G.D (G.vt a)) e).1 m'
    obtain ⟨u, I, f, n1, -⟩ := nat e
    replace n1 := n1 (G.vo a)
    have y0 : (G.y (.inl (a, false)))⁻¹ ∈ G.D (G.vo a) := inv_mem (G.hy _)
    rcases rg.2.1 a (I.σ (G.vo a)) (κ e (G.t a) * f (G.vo a)) (κ e (G.c a)) (by simpa using c1) (((mem_normalizer_image_iff H _ e).1 m _).1 (g2_self _))
      (by simpa [ry, mul_assoc] using (n1 _).1 y0) with ⟨o, s⟩ | ⟨o, s⟩
    · rw [o] at s n1
      obtain ⟨o1, o2⟩ := rg.1 (G.vo a) (G.vt a) (G.t a)⁻¹ fun d hd => (m' _).2 (by simpa [mul_assoc] using (conj_mem_iff_of_mem s _).2 ((n1 d).1 hd))
      exact (rg.2.2.1 a o1 (inv_mem_iff.1 o2)).elim
    · rw [o] at s n1
      refine (mem_normalizer_image_iff H _ _).2 fun d => ?_
      rw [n1, ← conj_mem_iff_of_mem s, action_conj_image_apply H]
      simp [mul_assoc]
  · simpa [o, CuspidalGraphOfGroups.c] using st.2.1 a
  · rintro _ ⟨e, ⟨m, -⟩, rfl⟩
    have ci : ∀ y : Q, Cyc y⁻¹ = Cyc y := fun y => congrArg Subgroup.topologicalClosure Subgroup.zpowers_inv
    have := procyclic_apply_eq_of_eq H (j (G.t a)⁻¹) (((ci _).trans ((g2_nz H (G.c a) e).1 m)).trans (ci _).symm)
    rw [action_image_eq_conj H] at this
    rw [g2_nz H, action_conj_image_apply H, ry]
    simpa [mul_assoc] using this
end
theorem centralizer_special_at_vertex (fv : FV) {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] [Pf E] [Pf Y.Q] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} {r : E →* padicAbsGaloisGroup p} (H : IsFiniteIndexLocalAction j κ r)
    {k : ℕ} {G : CuspidalGraphOfGroups Y.Q (k + 1) 0} (gd : G.Good p Fin.elim0 Y.g) (rg : G.Rig) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) {t : E} (tq : Tq κ r t) (se : FirstSubgroupCondition r (centralizer {t})) :
    ∃ v q, g2S j κ r G v (g2c j q (centralizer {t})) := by
  obtain ⟨u, I, nb⟩ := nat t
  obtain ⟨_, ⟨fx, v, f, rfl⟩, uq⟩ := fv p Y k G (κ t) u I gd rg ((continuous_outer_action_uncurry H).comp (.prodMk_right t)) (by rw [← map_pow, (orderOf_dvd_iff_pow_eq_one.1 tq.1.2.dvd), map_one]) tq.2 nb
  have le : g2c j f⁻¹ (centralizer {t}) ≤ g2N j (G.D v) := by
    rintro _ ⟨e, m, rfl⟩
    obtain ⟨u', I', g, n1, -⟩ := nat e
    have cm : (κ t).toMonoidHom.comp (κ e).toMonoidHom = (κ e).toMonoidHom.comp (κ t).toMonoidHom := MonoidHom.ext fun d => by
      change (κ t * κ e) d = (κ e * κ t) d
      rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 m]
    have := uq (((G.D v).map (MulAut.conj f).toMonoidHom).map (κ e).toMonoidHom) ⟨by rw [Subgroup.map_map _ (κ t).toMonoidHom, cm, ← Subgroup.map_map, fx], I'.σ v, κ e f * g v, Subgroup.ext fun d => by
      rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, n1 v, MulAut.conj_symm_apply, MulAut.conj_symm_apply]
      simp [mul_assoc]⟩
    refine (mem_normalizer_image_iff H _ _).2 fun d => ?_
    replace this := SetLike.ext_iff.1 this (κ e (f * d * f⁻¹))
    simp only [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at this
    rw [action_conj_image_apply H]
    simpa [mul_assoc] using this
  refine ⟨v, f⁻¹, le, section_conj H _ se, .inl ⟨_, le ⟨t, Subgroup.mem_centralizer_singleton_iff.2 rfl, rfl⟩, ⟨⟨by simp [projection_image_eq_one H, tq.1.1], ((MulAut.conj (j f⁻¹)).orderOf_eq t).trans tq.1.2⟩, fun d a => ?_⟩, ?_⟩⟩
  · rw [action_conj_image_apply H] at a
    have := tq.2 (f⁻¹⁻¹ * d * f⁻¹) (by
      generalize κ t (f⁻¹⁻¹ * d * f⁻¹) = z at a
      rw [← a]; group)
    simpa using this
  · rintro _ ⟨e, m, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 m]
theorem g2_of (nt : CurveGraphClaim) (fv : FV) (vt : SingleCurveClaim) : G2 := by
  classical
  intro p _ Y E _ _ _ j κ r H hy ψ t t' w ⟨a, se⟩ ⟨a', se'⟩
  have : Pf Y.Q := {}
  rcases hy with fn | ⟨k, G, U, gd, rg, nat, cm⟩
  · exact vt p Y.Q E j κ r H _ ψ _ _ fn w (.inl ⟨t, a, le_rfl⟩) (.inl ⟨t', a', le_rfl⟩)
  have n := fun S S' => nt p Y.Q E j κ r H ψ S S' w
  have bk : ∀ S S' q, DifferenceIsCoboundary j r ψ S (g2c j q S') → DifferenceIsCoboundary j r ψ S S' := fun S S' q h => g2_back (j := j) q S' ▸ (n _ _ h).2.2 q⁻¹
  have lc : ∀ v S S', g2S j κ r G v S → g2S j κ r G v S' → DifferenceIsCoboundary j r ψ S S' := fun v S S' s s' =>
    (cm v).elim fun L o => g2_loc H vt (gd.1.1 v).1 rg nat U L o.1 o.2 w s s'
  let P := fun v => ∀ S, g2S j κ r G v S → DifferenceIsCoboundary j r ψ (centralizer {t}) S
  have ed : ∀ e, P (G.vo e) ↔ P (G.vt e) := fun e => by
    obtain ⟨S, s, s'⟩ := exists_section_special_at_edge_ends H gd.1 gd.2.1 rg nat e
    exact ⟨fun h T o => (n _ _ (bk _ _ _ (h _ s'))).2.1 T s.2.1 (lc _ _ _ s o), fun h T o => (n _ _ ((n _ _ (h _ s)).2.2 _)).2.1 T s'.2.1 (lc _ _ _ s' o)⟩
  obtain ⟨v, q, s⟩ := centralizer_special_at_vertex fv H gd rg nat a se
  obtain ⟨v', q', s'⟩ := centralizer_special_at_vertex fv H gd rg nat a' se'
  have pv : P v := fun S o => (n _ _ (bk _ _ _ (lc _ _ _ o s))).1
  have e := gd.2.2.1 (fun v _ => if P v then 1 else 0) (fun _ => .const _) (fun _ _ _ _ => rfl) (fun e _ => by simp only [ed]) v v' 1 1
  have pv' : P v' := by
    by_contra o
    simp only [if_pos pv, if_neg o] at e
    exact one_ne_zero e
  exact bk _ _ _ (pv' _ s')
end ProPGrothendieck.MotivicMarkedExtensions.W
