import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Centre
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.CircleDivisible
import Gln.GaussianModel.Foundations.Hecke.CompactDual

open Filter Topology Function
open Subgroup (center centralizer zpowers normalizer)

noncomputable section
namespace GeneralLinearForms.Unique.TateP
open CentreP

theorem sep (G : Cpt) (x : G0 G) (h : x.1 ∉ Der G) : ∃ χ : G0 G →ₜ* Circle, χ x ≠ 1 := by
  let N := (Der G).subgroupOf (G0 G)
  have : CompactSpace (G0 G) := isCompact_iff_compactSpace.1 (closed0 G).isCompact
  have : IsClosed (N : Set (G0 G)) := (closedD G).preimage continuous_subtype_val
  let : CommGroup (G0 G ⧸ N) := { (inferInstance : Group _) with
    mul_comm := QuotientGroup.forall_mk.2 fun a => QuotientGroup.forall_mk.2 fun b =>
      commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff (a * b * a⁻¹ * b⁻¹)).2 (comm_mem G a.2 b.2)) }
  obtain ⟨χ, k⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (a := (x : G0 G ⧸ N)) fun e => h ((QuotientGroup.eq_one_iff x).1 e)
  exact ⟨χ.comp (proj N), k⟩

theorem extend {C : Type} [Group C] {V : Subgroup C} {g : C} (n : Normalises g V) (ξ : V →* Circle) (h : ∀ v x : V, x.1 = g⁻¹ * v * g → ξ x = ξ v) :
    ∃ ξ' : ↥(zpowers g ⊔ V) →* Circle, ∀ (v : V) u, u.1 = v.1 → ξ' u = ξ v := by
  let U := zpowers g ⊔ V
  let j : V →* U := Subgroup.inclusion le_sup_right
  let g' : U := ⟨g, Subgroup.mem_sup_left (Subgroup.mem_zpowers g)⟩
  have gen (S : Subgroup U) (a : g' ∈ S) (b : ∀ v, j v ∈ S) (u : U) : u ∈ S := by
    obtain ⟨w, m, e⟩ := (sup_le (Subgroup.zpowers_le.2 ⟨g', a, rfl⟩) fun v m => ⟨j ⟨v, m⟩, b _, rfl⟩ : U ≤ S.map U.subtype) u.2
    exact Subtype.ext e ▸ m
  have n' (v : V) : g⁻¹ * v * g ∈ V := (n _).1 (by simp [mul_assoc])
  let N := ξ.ker.map j
  have : N.Normal := Subgroup.normalizer_eq_top_iff.1 <| top_unique fun u _ => gen _ ((Subgroup.mem_normalizer_iff (H := N)).2 fun x => ⟨by
      rintro ⟨v, m, rfl⟩
      exact ⟨⟨_, (n v).2 v.2⟩, (h _ v (by simp [mul_assoc])).symm.trans m, rfl⟩, fun ⟨v, m, e⟩ =>
      ⟨⟨_, n' v⟩, (h v _ rfl).trans m, Subtype.ext (by have : v.1 = g * x * g⁻¹ := congrArg Subtype.val e; show g⁻¹ * v * g = x; rw [this]; group)⟩⟩)
    (fun v => Subgroup.le_normalizer_map j ⟨v, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) u
  let q := QuotientGroup.mk' N
  have c (v) (u : U) : q (j v) * q u = q u * q (j v) := Subgroup.mem_centralizer_singleton_iff.1 (gen ((centralizer {q (j v)}).comap q) (Subgroup.mem_centralizer_singleton_iff.2
      (QuotientGroup.eq.2 ⟨v⁻¹ * ⟨_, n' v⟩, by simp [h v ⟨_, n' v⟩ rfl], Subtype.ext (by simp [j, g', mul_assoc])⟩))
    (fun w => Subgroup.mem_centralizer_singleton_iff.2 (QuotientGroup.eq.2 ⟨(w * v)⁻¹ * (v * w), show ξ _ = 1 by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (ξ v), inv_mul_cancel], by simp⟩)) u) |>.symm
  have c' (u : U) : q u ∈ center _ := gen ((center _).comap q) (Subgroup.mem_center_iff.2 (QuotientGroup.forall_mk.2 fun w => Subgroup.mem_centralizer_singleton_iff.1
      (gen ((centralizer {q g'}).comap q) (Subgroup.mem_centralizer_singleton_iff.2 rfl) (fun v => Subgroup.mem_centralizer_singleton_iff.2 (c v g')) w)))
    (fun v => Subgroup.mem_center_iff.2 (QuotientGroup.forall_mk.2 fun w => (c v w).symm)) u
  let : CommGroup (U ⧸ N) := { (inferInstance : Group _) with mul_comm := fun a => QuotientGroup.forall_mk.2 fun b => Subgroup.mem_center_iff.1 (c' b) a }
  let r := (q.comp j).rangeRestrict
  let φ := r.liftOfSurjective (q.comp j).rangeRestrict_surjective ⟨ξ, fun a m => by
    obtain ⟨b, k, e⟩ := (QuotientGroup.eq_one_iff (j a)).1 (congrArg Subtype.val m)
    exact Subgroup.inclusion_injective _ e ▸ k⟩
  obtain ⟨t, k, -⟩ := GeneralLinearForms.Proofs₂.CircleDivisible.main _ _ ⊥ φ fun x m => by rw [show x = 1 from Subtype.ext m, map_one]
  refine ⟨t.comp q, fun v u e => ?_⟩
  rw [show u = j v from Subtype.ext e]
  exact (k (r v)).trans (r.liftOfRightInverse_comp_apply _ _ _ v)

theorem cont_of_open {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] {V U : Subgroup C} (o : IsOpen (V : Set C)) {ξ : V →* Circle} (c : Continuous ξ)
    (ξ' : U →* Circle) (h : ∀ (v : V) u, u.1 = v.1 → ξ' u = ξ v) : Continuous ξ' :=
  continuous_of_continuousAt_one ξ' (ContinuousOn.continuousAt (s := Subtype.val ⁻¹' V) (continuousOn_iff_continuous_domRestrict.2
    ((c.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr fun _ => (h _ _ rfl).symm)) ((o.preimage continuous_subtype_val).mem_nhds V.one_mem))

theorem cont_transfer {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] {V : Subgroup C} [V.FiniteIndex] (o : IsOpen (V : Set C)) {ξ : V →* Circle} (c : Continuous ξ) :
    Continuous ξ.transfer := by
  have := QuotientGroup.discreteTopology o
  refine continuous_finsetProd _ fun q _ => c.comp (Continuous.subtype_mk ?_ _)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, smul_eq_mul]
  exact continuous_const.mul (continuous_id.mul ((continuous_of_discreteTopology (α := C ⧸ V) (f := fun x => ((default : V.LeftTransversal).2.leftQuotientEquiv x : C))).comp
    (continuous_inv.smul continuous_const : Continuous fun a : C => a⁻¹ • q)))

theorem step {Q : Type} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime] {H : Subgroup Q} (h : IsPGroup p H) (d : p ∣ H.index) :
    ∃ g ∈ normalizer (H : Set Q), g ∉ H ∧ g ^ p ∈ H ∧ IsPGroup p ↥(zpowers g ⊔ H) := by
  obtain ⟨n, e⟩ := IsPGroup.iff_card.1 h
  obtain ⟨x, k⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (H : Set Q) ⧸ H.subgroupOf (normalizer (H : Set Q))) p (Sylow.prime_dvd_card_quotient_normalizer (by rw [← H.card_mul_index, e, pow_succ]; exact mul_dvd_mul_left _ d) e)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have m : g.1 ^ p ∈ H := (QuotientGroup.eq_one_iff (g ^ p)).1 (k ▸ pow_orderOf_eq_one _)
  refine ⟨g, g.2, fun a => ?_, m, .to_sup_of_normal_right' ?_ h (Subgroup.zpowers_le.2 g.2)⟩
  · rw [(QuotientGroup.eq_one_iff g).2 a, orderOf_one] at k
    exact (Fact.out : p.Prime).ne_one k.symm
  · obtain ⟨k, e⟩ := h ⟨_, m⟩
    rintro ⟨_, i, rfl⟩
    have e : (g.1 ^ p) ^ p ^ k = 1 := congrArg Subtype.val e
    exact ⟨k + 1, Subtype.ext (show (g.1 ^ i) ^ p ^ (k + 1) = 1 by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_succ', pow_mul, e, one_zpow])⟩

variable {G C : Cpt} {f : C →ₜ* G} {i : Circle →ₜ* C}
variable (i) in
def W (V : Subgroup C) : Prop := ∃ ξ : V →ₜ* Circle, ∀ z (v : V), v.1 = i z → ξ v = z

theorem up (hi : Hilbert G) (o : IsOpen (Set.range f)) (k : componentMapKernel f = i.toMonoidHom.range) (c : componentMapKernel f ≤ center C) {V : Subgroup C} (oV : IsOpen (V : Set C)) (l : componentMapKernel f ≤ V)
    {g : C} {p : ℕ} (n : Normalises g V) (a : g ∉ V) (pp : p.Prime) (b : g ^ p ∈ V) (w : W i V) : W i (zpowers g ⊔ V) := by
  obtain ⟨ξ, w⟩ := w
  let V' := V.map f.toMonoidHom
  have m x : f x ∈ V' ↔ x ∈ V := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self l) x
  have n' (v : V) : g⁻¹ * v * g ∈ V := (n _).1 (by simp [mul_assoc])
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen oV).isCompact
  let κ : V →ₜ* V := ⟨⟨⟨fun v => ⟨_, n' v⟩, Subtype.ext (by simp)⟩, fun a b => Subtype.ext (by simp [mul_assoc])⟩, Continuous.subtype_mk (by fun_prop) _⟩
  obtain ⟨η, hη⟩ := factor (f.comp (incl V)) (incl V') (ξ.comp κ / ξ) (fun x e => by
    have : κ x = x := Subtype.ext (show g⁻¹ * x * g = x by rw [Subgroup.mem_center_iff.1 (c (x := x.1) e)]; group)
    show ξ (κ x) / ξ x = 1
    rw [this, div_self']) fun ⟨_, x, m, rfl⟩ => ⟨⟨x, m⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ := hi V' (f g) p η (by
      convert o.sdiff (oV.isClosed_compl.isCompact.image f.continuous).isClosed
      ext y
      refine ⟨fun h => ⟨h.imp fun _ => And.right, fun ⟨x, a, e⟩ => a ((m x).1 (e ▸ h))⟩, ?_⟩
      rintro ⟨⟨x, rfl⟩, h⟩
      exact (m x).2 (not_not.1 fun a => h ⟨x, a, rfl⟩))
    (fun y => ⟨fun ⟨x, a, e⟩ => ⟨_, n' ⟨x, a⟩, by rw [map_mul, map_mul, e, map_inv]; show (f g)⁻¹ * _ * f g = y; group⟩,
      fun ⟨x, a, e⟩ => ⟨_, (n x).2 a, by rw [map_mul, map_mul, e, map_inv]; rfl⟩⟩) (mt (m g).1 a) pp (map_pow f g p ▸ (m _).2 b) (by
      rintro ⟨_, v, mv, rfl⟩ x e
      have e : f ((g * v) ^ p) = x.1 := by rw [e, map_pow, map_mul]; rfl
      let y : V := ⟨_, (m _).1 (e ▸ x.2)⟩
      have : κ y = ⟨v, mv⟩ * y * ⟨v, mv⟩⁻¹ := Subtype.ext (by
        show g⁻¹ * (g * v) ^ p * g = v * (g * v) ^ p * v⁻¹
        calc _ = g⁻¹ * ((g * v) ^ p * (g * v)) * v⁻¹ := by group
          _ = _ := by rw [← pow_succ, pow_succ', mul_assoc g, inv_mul_cancel_left])
      rw [hη y x e]
      show ξ (κ y) / ξ y = 1
      simp [this])
  let φ : V →ₜ* V' := ⟨f.toMonoidHom.subgroupMap V, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ξ', h⟩ := extend n (ξ / ψ.comp φ).toMonoidHom fun v x e => by
    have := hψ (φ v) (φ x) (show f x = (f g)⁻¹ * f v * f g by rw [e, map_mul, map_mul, map_inv])
    rw [hη v _ rfl] at this
    obtain rfl : x = κ v := Subtype.ext e
    exact div_eq_div_iff_div_eq_div.1 this
  refine ⟨⟨ξ', cont_of_open oV (ξ / ψ.comp φ).continuous ξ' h⟩, fun z u e => ?_⟩
  have kz : i z ∈ componentMapKernel f := k ▸ ⟨z, rfl⟩
  refine (h ⟨_, l kz⟩ u e).trans (show ξ _ / ψ (φ _) = z from ?_)
  rw [w z _ rfl, show φ ⟨_, l kz⟩ = 1 from Subtype.ext kz, map_one, div_one]

theorem one (h44 : St_dual) {B : Type} [Group B] [TopologicalSpace B] (i : Circle →ₜ* B) (h : ∀ z ≠ 1, ∃ χ : B →ₜ* Circle, χ (i z) ≠ 1) : ∃ χ : B →ₜ* Circle, ∀ z, χ (i z) = z := by
  let r : (B →ₜ* Circle) →* Circle →* Circle := ⟨⟨fun χ => (χ.comp i).toMonoidHom, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨χ, e⟩ := (h44 ⟨Circle⟩ r.range (by rintro _ ⟨χ, rfl⟩; exact (χ.comp i).continuous)).2
    (fun z k => not_not.1 fun n => (h z n).elim fun χ e => e (k _ ⟨χ, rfl⟩)) (.id _) continuous_id
  exact ⟨χ, DFunLike.congr_fun e⟩

end TateP
open TateP CentreP
theorem s_tate (h44 : St_dual) (h45 : St_centre) : St_tate := by
  intro G C f i hi o k c s
  have i0 z : i z ∈ G0 C := (isPreconnected_range i.continuous).subset_connectedComponent ⟨1, map_one i⟩ ⟨z, rfl⟩
  obtain ⟨χ, hχ⟩ := one h44 (⟨i.toMonoidHom.codRestrict _ i0, i.continuous.subtype_mk i0⟩ : Circle →ₜ* G0 C) fun z n => sep C _ (mt (s z) n)
  obtain ⟨V₀, ψ, ⟨_, o₀⟩, hψ⟩ := (h45.2 C).2.2.2.2.2.2.2 χ
  have l₀ : componentMapKernel f ≤ V₀ := by
    rw [k]; rintro _ ⟨z, rfl⟩
    exact IsClopen.connectedComponent_subset ⟨V₀.isClosed_of_isOpen o₀, o₀⟩ V₀.one_mem (i0 z)
  have := V₀.quotient_finite_of_isOpen o₀
  have := V₀.finiteIndex_of_finite_quotient
  refine one h44 i fun z n => ?_
  obtain ⟨p, pp, d⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have := Fact.mk pp
  let q := QuotientGroup.mk' V₀
  obtain ⟨V, ⟨l, w, P⟩, mi⟩ := (measure Subgroup.index).wf.has_min {V : Subgroup C | V₀ ≤ V ∧ W i V ∧ IsPGroup p (V.map q)}
    ⟨V₀, le_rfl, ⟨ψ, fun z v e => (hψ ⟨_, i0 z⟩ v e).trans (hχ z)⟩, by rw [QuotientGroup.map_mk'_self]; exact .of_bot⟩
  have := Subgroup.finiteIndex_of_le l
  have oV := Subgroup.isOpen_mono l o₀
  have l' : q.ker ≤ V := by rwa [QuotientGroup.ker_mk']
  have nd : ¬p ∣ V.index := fun d => by
    obtain ⟨g, n, a, b, P'⟩ := step P (by rwa [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective V₀) l'])
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V₀ g
    have m x : q x ∈ V.map q ↔ x ∈ V := SetLike.ext_iff.1 (Subgroup.comap_map_eq_self l') x
    have a := mt (m g).2 a
    refine mi (zpowers g ⊔ V) ⟨l.trans le_sup_right, up hi o k c oV (l₀.trans l) (fun x => ?_) a pp ((m _).1 b) w, by rwa [Subgroup.map_sup, MonoidHom.map_zpowers]⟩
      (Subgroup.index_strictAnti (right_lt_sup.2 (mt Subgroup.zpowers_le.1 a)))
    rw [← m, ← m]; exact (Subgroup.mem_normalizer_iff.1 n (q x)).symm
  obtain ⟨ξ, w⟩ := w
  refine ⟨⟨ξ.toMonoidHom.transfer, cont_transfer oV ξ.continuous⟩, fun e => nd (d.trans (orderOf_dvd_of_pow_eq_one ?_))⟩
  have := ξ.toMonoidHom.transfer_eq_pow (i z) fun n g _ => by rw [Subgroup.mem_center_iff.1 (pow_mem (c (k ▸ ⟨z, rfl⟩)) n)]; group
  exact (w _ _ (map_pow i _ _).symm).symm.trans (this.symm.trans e)
end GeneralLinearForms.Unique
