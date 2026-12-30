import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Subgroup
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
variable {p : ℕ} [Fact p.Prime]
theorem exists_complement_to_inner_automorphisms (pz : ComplementsStatement) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Subgroup (MulAut Y.Q)) (c : ∀ e ∈ E, Continuous e) (l : MulAut.conj.range ≤ E) (n : ¬ p ∣ MulAut.conj.range.relIndex E) :
    ∃ H ≤ E, ¬ p ∣ Nat.card H ∧ ∀ e ∈ E, ∃ u, ∃ h ∈ H, e = MulAut.conj u * h := by
  have : MeasureValuedCocycles.Pf Y.Q := {}
  obtain ⟨ce, s, hs⟩ := B.center_eq_bot_and_topologically_fg Y
  obtain ⟨C, c1, c2, c3⟩ := TowerLevels₃.exists_antitone_characteristic_openNormal_basis (Q := Y.Q) ⟨s, (top_le_iff.1 fun y _ => hs y).symm⟩
  let ι : Y.Q →* E := MulAut.conj.codRestrict E fun u => l ⟨u, rfl⟩
  have i : Function.Injective ι := (injective_iff_map_eq_one _).2 fun x o => ce.le (mem_center_iff.2 fun g =>
    (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun (congrArg Subtype.val o) g)).symm)
  obtain ⟨D, d0, d1, d2⟩ : ∃ D : ℕ → Subgroup Y.Q, D 0 = ⊤ ∧ (∀ j, IsOpen (D j : Set Y.Q) ∧ D (j + 1) ≤ D j ∧ ∀ e ∈ E, ∀ x ∈ D j, e x ∈ D j) ∧ ∀ x, (∀ j, x ∈ D j) → x = 1 :=
    ⟨fun j => j.casesOn ⊤ fun j => (C j).toSubgroup, rfl, fun j => j.casesOn ⟨isOpen_univ, le_top, fun _ _ _ _ => trivial⟩ fun j => ⟨(C j).isOpen, c1 j.le_succ, fun e m => c2 j e (c e m)⟩,
      fun x m => CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => let ⟨j, o⟩ := c3 V.toOpenSubgroup; (QuotientGroup.eq_one_iff _).2 (o (m (j + 1)))⟩
  have a0 : (D 0).map ι = MulAut.conj.range.subgroupOf E := by
    rw [d0]
    exact Subgroup.ext fun e => ⟨fun ⟨u, _, o⟩ => ⟨u, congrArg Subtype.val o⟩, fun ⟨u, o⟩ => ⟨u, trivial, Subtype.ext o⟩⟩
  obtain ⟨H, h⟩ := pz p E (fun j => (D j).map ι) (fun j => ⟨⟨by
      rintro _ ⟨u, m, rfl⟩ e
      exact ⟨e.1 u, (d1 j).2.2 e e.2 u m, Subtype.ext (MulEquiv.ext fun y => by simp [ι])⟩⟩, map_mono (d1 j).2.1, by
      rw [relIndex_map_map_of_injective _ _ i, d0, relIndex_top_right]
      exact Y.pro ⟨_, (d1 j).1⟩⟩) (by rw [a0]; exact n) fun x m => existsUnique_of_exists_of_unique (by
      have : ∀ j, ∃ u, x j = x 0 * ι u := fun j => j.rec ⟨1, by simp⟩ fun j ⟨u, e⟩ => let ⟨w, _, o⟩ := m j; ⟨u * w, by rw [map_mul, o, ← mul_assoc, ← e, mul_inv_cancel_left]⟩
      choose u hu using this
      obtain ⟨w, o⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {w | (u j)⁻¹ * w ∈ D j}) (fun j w o => by
        have k := m j
        rw [hu j, hu (j + 1), mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, mem_map_iff_mem i] at k
        simpa using mul_mem k ((d1 j).2.1 o)) (fun j => ⟨u j, by simp⟩) (by simpa [d0] using isCompact_univ)
        fun j => ((D j).isClosed_of_isOpen (d1 j).1).preimage (continuous_const_mul _)
      exact ⟨x 0 * ι w, fun j => ⟨_, Set.mem_iInter.1 o j, by rw [hu j]; simp [mul_assoc]⟩⟩) fun y z a b => by
      have k : ∀ j, y⁻¹ * z ∈ (D j).map ι := fun j => by simpa using mul_mem (inv_mem (a j)) (b j)
      obtain ⟨d, -, e⟩ := k 0
      rw [← e] at k
      rwa [d2 d fun j => (mem_map_iff_mem i).1 (k j), map_one, eq_comm, inv_mul_eq_one] at e
  refine ⟨H.map E.subtype, map_subtype_le _, ?_, fun e m => ?_⟩
  · rwa [card_subtype, ← h.symm.index_eq_card, a0]
  · obtain ⟨⟨⟨_, u, _, rfl⟩, k⟩, o, -⟩ := h.existsUnique ⟨e, m⟩
    exact ⟨u, k.1.1, ⟨_, k.2, rfl⟩, (congrArg Subtype.val o).symm⟩
omit [Fact p.Prime] in
theorem Kn_top_eq_sInf_pcS (P : Type) [Group P] [TopologicalSpace P] : ProPQuotientKernel p ⊤ = sInf (pcS p P) := by
  refine le_antisymm ?_ fun x m => ⟨⟨x, trivial⟩, mem_sInf.2 fun O o => ?_, rfl⟩
  · rintro _ ⟨x, m, rfl⟩
    exact mem_sInf.2 fun U ⟨a, b, c⟩ => mem_sInf.1 m (U.comap (⊤ : Subgroup P).subtype) ⟨b.preimage continuous_subtype_val, a.comap _, by rwa [index_comap_of_surjective _ fun y => ⟨⟨y, trivial⟩, rfl⟩]⟩
  · exact mem_sInf.1 m (O.comap ((MonoidHom.id P).codRestrict (⊤ : Subgroup P) mem_top)) ⟨o.2.1.comap _, o.1.preimage (continuous_id.subtype_mk mem_top), by rw [index_comap_of_surjective _ fun y => ⟨y.1, rfl⟩]; exact o.2.2⟩
theorem Hm_apply_conj {P : Type} [Group P] [TopologicalSpace P] {E : P → ℤ_[p]} (m : E ∈ HomClassModule p) (u y : P) : E (u * y * u⁻¹) = E y := by
  have k := (mem_Hm_iff_continuous_additive.1 m).2
  linear_combination k (u * y) u⁻¹ + k u y - k u u⁻¹ + congrArg E (mul_inv_cancel u) - k 1 1 + congrArg E (mul_one 1)
section
variable {P Q : Type} [Group P] [TopologicalSpace P] [CompactSpace P] [Group Q] [TopologicalSpace Q] [T2Space Q] {r : P →* Q} (c : Continuous r) (s : Function.Surjective r)
include c s
theorem comp_mem_Hm_iff {E : Q → ℤ_[p]} : E ∘ r ∈ HomClassModule p ↔ E ∈ HomClassModule p := by
  rw [mem_Hm_iff_continuous_additive, mem_Hm_iff_continuous_additive, ← (c.isClosedMap.isQuotientMap c s).continuous_iff, s.forall₂]
  simp
omit [Fact p.Prime] in
theorem Fq_comap_iff (k : ProPQuotientKernel p ⊤ = r.ker) (k' : ProPQuotientKernel p (⊤ : Subgroup Q) = ⊥) {N : Subgroup Q} : QuotientIsFreeProP p (N.comap r) ↔ QuotientIsFreeProP p N := by
  have key (n) (x : Fin n → P) (G : Type) [Group G] (α) : (∃! t : P →* G, IsLocallyConstant t ∧ N.comap r ≤ t.ker ∧ t ∘ x = α) ↔ ∃! t : Q →* G, IsLocallyConstant t ∧ N ≤ t.ker ∧ t ∘ r ∘ x = α := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    have up (t : Q →* G) (h : IsLocallyConstant t ∧ N ≤ t.ker ∧ t ∘ r ∘ x = α) : IsLocallyConstant (t.comp r) ∧ N.comap r ≤ (t.comp r).ker ∧ t.comp r ∘ x = α := ⟨h.1.comp_continuous c, comap_mono h.2.1, h.2.2⟩
    have dn (t : P →* G) (h : IsLocallyConstant t ∧ N.comap r ≤ t.ker ∧ t ∘ x = α) : ∃ q : Q →* G, (IsLocallyConstant q ∧ N ≤ q.ker ∧ q ∘ r ∘ x = α) ∧ t = q.comp r := by
      obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift r t c s h.1.continuous fun γ o => h.2.1 (ker_le_comap _ _ o)
      exact ⟨q, ⟨(IsLocallyConstant.iff_continuous _).2 q1, s.forall.2 fun y m => (q2 y).trans (h.2.1 m), (funext fun i => q2 _).trans h.2.2⟩, MonoidHom.ext fun y => (q2 y).symm⟩
    refine ⟨fun ⟨t, a, b⟩ => ?_, fun ⟨t, a, b⟩ => ⟨_, up t a, fun t' a' => ?_⟩⟩
    · obtain ⟨q, o, rfl⟩ := dn t a
      exact ⟨q, o, fun q' a' => (MonoidHom.cancel_right s).1 (b _ (up q' a'))⟩
    · obtain ⟨q, o, rfl⟩ := dn t' a'
      rw [b q o]
  refine ⟨fun ⟨a, b, _, n, x, h⟩ => ⟨map_comap_eq_self_of_surjective s N ▸ a.map r s, (c.isClosedMap.isQuotientMap c s).isClosed_preimage.1 b, k'.trans_le bot_le, n, r ∘ x, fun G _ _ g α => (key n x G α).1 (h G g α)⟩,
    fun ⟨a, b, _, n, x, h⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := s.comp_left x
  exact ⟨a.comap r, b.preimage c, k.trans_le (ker_le_comap _ _), n, x, fun G _ _ g α => (key n x G α).2 (h G g α)⟩
theorem Kd_comap_iff (f : ∀ E ∈ HomClassModule p, ∃ E', E = E' ∘ r) {N : Subgroup Q} {Λ : Submodule ℤ_[p] (P → ℤ_[p])} (l : Λ ≤ HomClassModule p) : IsClassesKilling (N.comap r) Λ ↔ IsClassesKilling N (Λ.comap (LinearMap.funLeft ℤ_[p] _ r)) := by
  have key (E : Q → ℤ_[p]) : (E ∘ r ∈ HomClassModule p ∧ ∀ d ∈ N.comap r, (E ∘ r) d = 0) ↔ E ∈ HomClassModule p ∧ ∀ d ∈ N, E d = 0 := and_congr (comp_mem_Hm_iff c s) (s.forall (p := fun d => d ∈ N → E d = 0)).symm
  refine ⟨fun h E => (h _).trans (key E), fun h E => ⟨fun m => ?_, fun m => ?_⟩⟩
  · obtain ⟨E, rfl⟩ := f E (l m)
    exact (key E).2 ((h E).1 m)
  · obtain ⟨E, rfl⟩ := f E m.1
    exact (h E).2 ((key E).1 m)
end
theorem aux_statement_of_classesAndPairing (om : ClassesAndPairing) (pz : ComplementsStatement) (_ : ProPQuotientCocyclesPass) (g1 : G1) : GG := by
  intro p _ P _ _ _ _ _ g a b p2 sf A ta N₀ Λ₀ Λ fq kd le is st
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨Y, r, ρ, c, s, k, sf', hρ, cρ⟩ : ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (r : P →* Y.Q) (ρ : A →* MulAut Y.Q), Continuous r ∧ Function.Surjective r ∧ ProPQuotientKernel p ⊤ = r.ker ∧ IsProPSurfaceGroup p (r ∘ a) (r ∘ b) ∧
      (∀ e y, r (e.1 y) = ρ e (r y)) ∧ ∀ e, Continuous (ρ e) := by
    have := normal_sInf_pcS (p := p) (V := P)
    have := isClosed_sInf_pcS (p := p) (V := P)
    have := totallyDisconnected_quotient_sInf_pcS (p := p) (V := P)
    obtain ⟨ρ, c, h⟩ := exists_continuous_action_proP_quotient (p := p) A.subtype (continuous_prod_of_discrete_left.2 fun e => ta.1 e e.2)
    exact ⟨{ Q := P ⧸ sInf (pcS p P), g := g, a := QuotientGroup.mk' _ ∘ a, b := QuotientGroup.mk' _ ∘ b, odd := p2, pro := index_eq_prime_pow_quotient_sInf_pcS, sf := sf_quotient_sInf_pcS sf }, QuotientGroup.mk' _, ρ, continuous_quot_mk,
      QuotientGroup.mk'_surjective _, (Kn_top_eq_sInf_pcS P).trans (QuotientGroup.ker_mk' _).symm, sf_quotient_sInf_pcS sf, h, fun e => c.comp (Continuous.prodMk_right e)⟩
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have k' : ProPQuotientKernel p (⊤ : Subgroup Y.Q) = ⊥ := (Kn_top_eq_sInf_pcS _).trans (eq_bot_iff.2 fun x m => CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => (QuotientGroup.eq_one_iff _).2 (mem_sInf.1 m _ ⟨V.isNormal', V.isOpen, Y.pro V.toOpenSubgroup⟩))
  obtain ⟨o1, o2⟩ := om p P g a b p2 sf
  obtain ⟨o3, o4⟩ := om p Y.Q g _ _ p2 sf'
  have f : ∀ E ∈ HomClassModule p, ∃ E', E = E' ∘ r := fun E m => (o3 (E ∘ a) (E ∘ b)).exists.imp fun E' o => (o1 _ _).unique ⟨m, rfl, rfl⟩ ⟨(comp_mem_Hm_iff c s).2 o.1, o.2⟩
  have : (MulAut.conj (G := Y.Q)).range.Normal := ⟨by
    rintro _ ⟨u, rfl⟩ e
    exact ⟨e u, MulEquiv.ext fun y => by simp⟩⟩
  have d : ∀ e ∈ MulAut.conj.range ⊔ ρ.range, ∃ u e', e = MulAut.conj u * ρ e' := fun e m => by
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨e', rfl⟩, rfl⟩ := (normal_mul _ _).le m
    exact ⟨u, e', rfl⟩
  obtain ⟨H, h1, h2, h3⟩ := exists_complement_to_inner_automorphisms pz Y (MulAut.conj.range ⊔ ρ.range) (fun e m => by
    obtain ⟨u, e, rfl⟩ := d e m
    exact (continuous_const.mul (cρ e)).mul continuous_const) le_sup_left (by
    rw [relIndex_sup_left, ← index_comap]
    refine ta.2 _ fun e => s.exists.trans (exists_congr fun u => ⟨fun o y => ?_, fun o => MulEquiv.ext (s.forall.2 fun y => ?_)⟩)
    · rw [k, MonoidHom.mem_ker, map_mul, map_inv, hρ, ← o]
      simp
    · have := o y
      rw [k, MonoidHom.mem_ker, map_mul, map_inv, hρ, mul_inv_eq_one] at this
      simp [this])
  obtain ⟨N₁, rfl⟩ : ∃ N₁ : Subgroup Y.Q, N₁.comap r = N₀ := ⟨_, comap_map_eq_self (k ▸ fq.2.2.1)⟩
  replace fq := (Fq_comap_iff c s k k').1 fq
  obtain ⟨N, n1, n2, n3, n4⟩ := g1 p Y.Q g _ _ p2 sf' k' H (fun e m => by
    obtain ⟨u, e, rfl⟩ := d e (h1 m)
    exact (continuous_const.mul (cρ e)).mul continuous_const) h2 N₁ _ (Λ.comap (LinearMap.funLeft ℤ_[p] _ r)) fq ((Kd_comap_iff c s f (le.trans is.1)).1 kd) (Submodule.comap_mono le)
    ⟨fun E m => (comp_mem_Hm_iff c s).1 (is.1 m), fun E => ⟨(is.2 (E ∘ r)).1, fun m E' m' => (o4 _ ((comp_mem_Hm_iff c s).1 (is.1 m)) _ ((comp_mem_Hm_iff c s).1 (is.1 m'))).2 ((o2 _ (is.1 m) _ (is.1 m')).1 ((is.2 _).2 m _ m'))⟩⟩ fun e m => by
    obtain ⟨u, e, rfl⟩ := d e (h1 m)
    refine ⟨s.forall.2 fun y o => fq.1.conj_mem _ (hρ e y ▸ (st e e.2).1 y o) u, fun E o => ?_⟩
    have := (st e e.2).2 _ o
    rwa [show LinearMap.funLeft ℤ_[p] _ r E ∘ e.1 = LinearMap.funLeft ℤ_[p] _ r (E ∘ (MulAut.conj u * ρ e : MulAut _)) from
      funext fun y => (congrArg E (hρ e y)).trans (Hm_apply_conj ((comp_mem_Hm_iff c s).1 (is.1 o)) u _).symm] at this
  refine ⟨N.comap r, comap_mono n1, (Fq_comap_iff c s k k').2 n2, (Kd_comap_iff c s f is.1).2 n3, fun e m y o => ?_⟩
  obtain ⟨u, h, m', e'⟩ := h3 (ρ ⟨e, m⟩) (mem_sup_right ⟨_, rfl⟩)
  rw [mem_comap, hρ ⟨e, m⟩, e']
  exact n2.1.conj_mem _ (n4 h m' _ o) u
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
