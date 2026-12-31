import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FreeBasis

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Function AbsoluteGrothendieck
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.NodalFibres AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
variable {p : ℕ} [Fact p.Prime]
theorem exists_generators_once_punctured_torus {D : Type} [Group D] [TopologicalSpace D] [Pf D] {g m : ℕ} {a b : Fin g → D} {z : Fin m → D} (ms : CuspedSurfaceGroupWeights.MarkSys p a b z) (pro : ProP p D) (hg : g = 1) (hm : m = 1) (j) :
    ∃ α β : D, α * β * α⁻¹ * β⁻¹ = (z j)⁻¹ ∧ ∀ H : Subgroup D, IsClosed (H : Set D) → α ∈ H → β ∈ H → ∀ x, x ∈ H := by
  subst hg hm
  have r : a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ = (z 0)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [CuspedSurfaceGroupWeights.rel] using ms.2.2.1)
  choose e he h1 using fun j => (CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p pro (z j)).imp fun _ h => And.intro h.1 h.2.1
  obtain rfl : (fun j => e j (ofAdd 1)) = z := funext h1
  refine ⟨a 0, b 0, Subsingleton.elim 0 j ▸ r, fun H c u v => mem_closed_subgroup_of_generators_mem₅ ⟨a, b, fun j => ⟨e j, he j⟩, fun U => ?_, ms.2.2.1, ms.2.2.2⟩ H c (fun i => Subsingleton.elim 0 i ▸ u) (fun i => Subsingleton.elim 0 i ▸ v)
    fun i => Subsingleton.elim 0 i ▸ inv_mem_iff.1 (r ▸ mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v) : (e 0 (ofAdd 1))⁻¹ ∈ H)⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.toSubgroup.one_mem
  obtain ⟨n, hn⟩ := pro W.toSubgroup W.isOpen inferInstance
  exact exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out (hn ▸ Subgroup.index_dvd_of_le hW)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] {k : ℕ}
omit [Fact p.Prime] [Pf Q] in
theorem isFreeProPOn_top_of_isFreeProPOn {r : ℕ} {x : Fin (r + 2) → Q} (h : CurveTowers.A.IsFreeProPOn₂ p x) : AbsoluteGenusZero.IsFreeProPOn p ⊤ x := by
  refine ⟨fun _ => trivial, fun D _ _ d v => ?_⟩
  obtain ⟨t, ⟨l, a⟩, u⟩ := h.2 D d v
  refine ⟨t.comp (Subgroup.subtype _), ⟨l.comp_continuous continuous_subtype_val, fun i y e => (congrArg t e).trans (congrFun a i)⟩, fun s ⟨m, b⟩ => ?_⟩
  rw [← u (s.comp Subgroup.topEquiv.symm.toMonoidHom) ⟨m.comp_continuous (continuous_id.subtype_mk _), funext fun i => b i _ rfl⟩]
  rfl
theorem exists_tripod_marking_closure_pair_eq_vertex (S : CuspidalExtension.ProPSurfaceGroup p 1 2 Q) (G : CuspidalGraphOfGroups Q k 2) (gd : G.Good p (fun i => S.c i (ofAdd 1)) 1) {e : Fin k} {s : Bool} {v v' : Fin (G.r + 1)} [Pf (G.D v')] (ne : v ≠ v') (al : ∀ w, w = v ∨ w = v') (e1 : ∀ e', e' = e)
    (hv : G.vx (.inl (e, s)) = v) (hv' : G.vx (.inl (e, !s)) = v') (lg : ∀ i, G.vx (.inr i) = v') (g1 : G.gv v = 1) (n1 : G.nv v = 1) {t₀ : Q} (ht : t₀ = if s then (G.t e)⁻¹ else G.t e)
    {u : Fin (G.r + 1) → ℤ_[p]ˣ} (hu : ∀ v (j : Fin (G.nv v)), ∃ d ∈ G.D v, MarkedGraphOfGroups.IsPadicPower₄ p (G.y (G.ev v j).1) (u v) (d⁻¹ * G.z v j * d)) (T : CuspidalExtension.ProPSurfaceGroup p 0 3 (G.D v')) (ε : Fin 3 ≃ {b // G.vx b = v'})
    (e0 : ε 0 = ⟨_, hv'⟩) (hT : ∀ j, ∃ d ∈ G.D v', MarkedGraphOfGroups.IsPadicPower₄ p (G.y (ε j).1) (u v') (d⁻¹ * (T.c j (ofAdd 1)).1 * d)) :
    ∃ (a b : Q) (u : ℤ_[p]ˣ), ∃ d₀ ∈ G.D v', AbsoluteGenusZero.IsFreeProPOn p ⊤ ![a, b, (T.c 1 (ofAdd 1)).1] ∧ (T.c 0 (ofAdd u.1)).1 = a * b * a⁻¹ * b⁻¹ ∧
      (∀ y, y ∈ ⋃₀ CuspGroups₄ S ↔ ∃ i ≠ 0, ∃ t, IsConj (T.c i t).1 y) ∧ closure (Subgroup.closure {a, b} : Set Q) = {y | (d₀ * t₀)⁻¹ * y * (d₀ * t₀) ∈ G.D v} := by
  classical
  obtain ⟨cl, ms, -⟩ := gd.1.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 cl.isCompact
  have : Pf (G.D v) := {}
  obtain ⟨α, β, r, ge⟩ := exists_generators_once_punctured_torus ms (proP_subgroup₂ (fun U o _ => S.pro ⟨U, o⟩) _) g1 n1 ((G.ev v).symm ⟨_, hv⟩)
  obtain ⟨d₁, m₁, p1⟩ := hu v ((G.ev v).symm ⟨_, hv⟩)
  obtain ⟨d₀, m₀, p0⟩ := hT 0
  rw [Equiv.apply_symm_apply] at p1
  rw [e0] at p0
  have pc : ∀ j t, MarkedGraphOfGroups.IsPadicPower₄ p (T.c j (ofAdd 1)).1 t (T.c j (ofAdd t)).1 := fun j t => ⟨(G.D v').subtype.comp (T.c j).toMonoidHom, continuous_subtype_val.comp (T.c j).continuous, rfl, rfl⟩
  have cj : ∀ d x : Q, d * (d⁻¹ * x * d) * d⁻¹ = x := fun d x => by group
  have q : (t₀ * G.y (.inl (e, s)) * t₀⁻¹)⁻¹ = G.y (.inl (e, !s)) := by
    have := eq_inv_of_mul_eq_one_right (gd.1.2.1 e)
    cases s
    · exact ht ▸ this.symm
    · rw [ht, this]; simp [mul_assoc]
  have p2 := MarkedGraphOfGroups.padicPower_conj d₀ (MarkedGraphOfGroups.padicPower_trans (MarkedGraphOfGroups.padicPower_symm p0) (q ▸ MarkedGraphOfGroups.padicPower_inv_inv (MarkedGraphOfGroups.padicPower_conj t₀ p1)))
  rw [cj, ← Units.val_mul] at p2
  obtain ⟨w, hw⟩ : ∃ w, w = d₀ * t₀ * d₁⁻¹ := ⟨_, rfl⟩
  have c0 : (T.c 0 (ofAdd ((u v')⁻¹ * u v).1)).1 = w * α * w⁻¹ * (w * β * w⁻¹) * (w * α * w⁻¹)⁻¹ * (w * β * w⁻¹)⁻¹ := by
    rw [MarkedGraphOfGroups.padicPower_unique (pc 0 _) p2, show (G.z v _).1 = _ from congrArg Subtype.val (inv_eq_iff_eq_inv.1 r.symm), hw]
    push_cast
    group
  have gw : ∀ H : Subgroup Q, IsClosed (H : Set Q) → w * α * w⁻¹ ∈ H → w * β * w⁻¹ ∈ H → ∀ x : G.D v, w * x * w⁻¹ ∈ H := fun H c =>
    ge (H.comap ((MulAut.conj w).toMonoidHom.comp (G.D v).subtype)) (c.preimage (show Continuous fun x : G.D v => w * x.1 * w⁻¹ by fun_prop))
  have key : ∀ j i, (ε j).1 = .inr i → ∃ g, ∀ t, (T.c j (ofAdd t)).1 = g * S.c i (ofAdd (u v' * t)) * g⁻¹ := fun j i h => by
    obtain ⟨d, -, a⟩ := hT j
    obtain ⟨c, hc⟩ := isConj_iff.1 (gd.2.2.2.2.2.2 i).symm
    replace a := MarkedGraphOfGroups.padicPower_conj d a
    rw [cj, h, ← hc, show ∀ x : Q, d * (c * x * c⁻¹) * d⁻¹ = d * c * x * (d * c)⁻¹ from fun x => by group] at a
    exact ⟨d * c, fun t => MarkedGraphOfGroups.padicPower_unique (MarkedGraphOfGroups.padicPower_trans a (pc j t)) (MarkedGraphOfGroups.padicPower_conj _ ⟨(S.c i).toMonoidHom, (S.c i).continuous, rfl, rfl⟩)⟩
  refine ⟨_, _, _, d₀, m₀, AbsoluteGenusZero.freeBasisChange_holds p Q _ _ ⊤ _ _ (isFreeProPOn_top_of_isFreeProPOn (CurveTowers.A.P.isFreeProPOn_of_surfaceGroup_with_cusp (N := 1) S (Fintype.equivOfCardEq (by simp)))) le_rfl (fun _ => trivial) fun t l h => ?_, c0, fun y => ⟨?_, ?_⟩,
    subset_antisymm (closure_minimal ((Subgroup.closure_le ((G.D v).comap (MulAut.conj (d₀ * t₀)).symm.toMonoidHom)).2 ?_) (cl.preimage (by fun_prop))) fun y m => ?_⟩
  · let τ := t.comp Subgroup.topEquiv.symm.toMonoidHom
    have lτ : IsLocallyConstant τ := l.comp_continuous (continuous_id.subtype_mk _)
    have c : IsClosed (τ.ker : Set Q) := lτ.isClosed_fiber 1
    have a : w * α * w⁻¹ ∈ τ.ker := h 0 _ rfl
    have b : w * β * w⁻¹ ∈ τ.ker := h 1 _ rfl
    have x1 : (T.c 1 (ofAdd 1)).1 ∈ τ.ker := h 2 _ rfl
    have x0 : (T.c 0 (ofAdd 1)).1 ∈ τ.ker := cyc_le_of_isClosed_of_mem c (c0 ▸ mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)) (MarkedGraphOfGroups.power_mem_aux (MarkedGraphOfGroups.padicPower_symm (pc 0 ((u v')⁻¹ * u v).1)))
    have x2 : (T.c 2 (ofAdd 1)).1 ∈ τ.ker := by
      have : T.c 0 (ofAdd 1) * (T.c 1 (ofAdd 1) * T.c 2 (ofAdd 1)) = 1 := by simpa [CuspidalExtension.rel, List.ofFn_succ] using T.one
      exact (mul_mem_cancel_left x1).1 ((mul_mem_cancel_left x0).1 ((congrArg (fun z : G.D v' => τ z.1) this).trans τ.map_one))
    have dk : ∀ x, ∀ d ∈ G.D x, τ d = 1 := fun x d m => by
      rcases al x with rfl | rfl
      · exact τ.normal_ker.mem_comm_iff.1 (gw _ c a b ⟨d, m⟩) |> (by simpa using ·)
      · exact mem_closed_subgroup_of_generators_mem₅ T (τ.ker.comap (G.D x).subtype) (c.preimage continuous_subtype_val) (·.elim0) (·.elim0) (fun i => by fin_cases i; exacts [x0, x1, x2]) ⟨d, m⟩
    have ot : G.vt e ≠ G.vo e := by
      cases s
      exacts [fun o => ne (hv.symm.trans (o.symm.trans hv')), fun o => ne (hv.symm.trans (o.trans hv'))]
    ext y
    have := gd.2.2.1 (fun x f => (τ f).toAdd - if x = G.vo e then (τ (G.t e)).toAdd else 0) (fun x => lτ.comp fun z => z.toAdd - _) (fun x f d m => by rw [map_mul, dk x d m, mul_one])
      (fun e' f => by rw [e1 e']; simp [ot]) v v y 1
    rw [map_one] at this
    exact sub_left_injective this
  · rintro ⟨_, rfl | ⟨i, g, rfl⟩, m⟩
    · exact ⟨1, by decide, 1, by rw [map_one, m]; exact .refl _⟩
    obtain ⟨t, rfl⟩ := m
    obtain ⟨j, hj⟩ := ε.surjective ⟨_, lg i⟩
    obtain ⟨g', h⟩ := key j i (congrArg Subtype.val hj)
    refine ⟨j, fun o => ?_, ofAdd ((u v')⁻¹.1 * t.toAdd), isConj_iff.2 ⟨g * g'⁻¹, ?_⟩⟩
    · rw [o, e0] at hj
      cases hj
    · rw [h, Units.mul_inv_cancel_left, ofAdd_toAdd]
      group
  · rintro ⟨j, o, t, c⟩
    obtain ⟨g, rfl⟩ := isConj_iff.1 c
    rcases h : (ε j).1 with ⟨e', b⟩ | i
    · obtain rfl := e1 e'
      by_cases bs : b = s
      · exact (ne (hv.symm.trans (bs ▸ h ▸ (ε j).2))).elim
      · exact (o (ε.injective (Subtype.ext (by rw [h, e0, Bool.eq_not.2 bs])))).elim
    obtain ⟨g', a⟩ := key j i h
    exact ⟨_, .inr ⟨i, g * g', rfl⟩, _, by rw [show T.c j t = T.c j (ofAdd t.toAdd) from rfl, a]; beta_reduce; rw [mul_inv_rev]; simp only [mul_assoc]; rfl⟩
  · have : ∀ x : G.D v, (d₀ * t₀)⁻¹ * (w * x * w⁻¹) * (d₀ * t₀) ∈ G.D v := fun x => by
      rw [show (d₀ * t₀)⁻¹ * (w * x * w⁻¹) * (d₀ * t₀) = d₁⁻¹ * x * d₁ by rw [hw]; group]
      exact mul_mem (mul_mem (inv_mem m₁) x.2) m₁
    rintro _ (rfl | rfl)
    exacts [this α, this β]
  · have := gw (Subgroup.closure {w * α * w⁻¹, w * β * w⁻¹}).topologicalClosure (Subgroup.isClosed_topologicalClosure _) (subset_closure (Subgroup.subset_closure (by simp)))
      (subset_closure (Subgroup.subset_closure (by simp))) ⟨_, mul_mem (mul_mem m₁ m) (inv_mem m₁)⟩
    rwa [show w * (d₁ * ((d₀ * t₀)⁻¹ * y * (d₀ * t₀)) * d₁⁻¹) * w⁻¹ = y by rw [hw]; group] at this
end ProPGrothendieck.MotivicMarkedExtensions.G
