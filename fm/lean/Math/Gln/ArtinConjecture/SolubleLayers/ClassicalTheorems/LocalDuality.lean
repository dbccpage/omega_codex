import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.SecondCohomologyCoinvariants

set_option linter.unusedSectionVars false

namespace ArtinSoluble.PoitouTate₃
namespace Hom

variable {G M M' A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {p : ℕ} [hp : Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  {ρ : G → M →+ M} {H D U : Subgroup G} {i : InvMap G}

variable (ε ρ H i) in
def HasInv (c : G → G → M) (x : M) : Prop :=
  ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A → ∀ φ : M →+ A, Eqv ρ H (tw ε A) φ → i A (fun a b => φ (c a b)) = φ x

variable (ε ρ H i) in
structure Coinv : Prop where
  onto : ∀ x, ∃ c, Z2 ρ H c ∧ HasInv ε ρ H i c x
  inj : ∀ c, Z2 ρ H c → ∃ x, HasInv ε ρ H i c x ∧ (x ∈ aug ε ρ H → IsContinuousCoboundary2 ρ H c)

theorem exists_sylow (D : Subgroup G) {N : OpenNormalSubgroup G} (l : N.toSubgroup ≤ U) :
    ∃ W, N.toSubgroup ≤ W ∧ W ≤ U ∧ ¬ p ∣ (D ⊓ W).relIndex (D ⊓ U) ∧ ∀ g ∈ D ⊓ W, ∃ n, g ^ p ^ n ∈ D ⊓ N.toSubgroup := by
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S⟩ : Nonempty (Sylow p (↥(D ⊓ U) ⧸ N.toSubgroup.subgroupOf (D ⊓ U))) := inferInstance
  let P := S.1.comap (QuotientGroup.mk' _)
  have e : D ⊓ (P.map (D ⊓ U).subtype ⊔ N.toSubgroup) = P.map (D ⊓ U).subtype := by
    refine le_antisymm (fun x hx => ?_) (le_inf ((Subgroup.map_subtype_le _).trans inf_le_left) le_sup_left)
    obtain ⟨a, ha, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx.2
    refine mul_mem ha ⟨⟨n, (D.mul_mem_cancel_left (Subgroup.map_subtype_le _ ha).1).1 hx.1, l hn⟩, ?_, rfl⟩
    exact QuotientGroup.le_comap_mk' _ S.1 hn
  refine ⟨P.map (D ⊓ U).subtype ⊔ N.toSubgroup, le_sup_right, sup_le ((Subgroup.map_subtype_le _).trans inf_le_right) l, ?_, ?_⟩
  · rw [e, Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _),
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact S.not_dvd_index
  · rw [e]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨n, hn⟩ := S.2 ⟨_, hg⟩
    exact ⟨n, D.pow_mem g.2.1 _,
      (QuotientGroup.eq_one_iff (N := N.toSubgroup.subgroupOf (D ⊓ U)) (g ^ p ^ n)).1 (congrArg Subtype.val hn)⟩

theorem coinv {inv : Subgroup G → InvMap G}
    (E : ∀ {V U : Subgroup G}, IsOpen (V : Set G) → V ≤ U → Pair ε (D ⊓ V) (D ⊓ U) (inv V) (inv U))
    (hU : IsOpen (U : Set G)) (m : IsMod ρ (D ⊓ U) p) : Coinv ε ρ (D ⊓ U) (inv U) := by
  obtain ⟨N, l, hN⟩ : ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ U ∧ ∀ g ∈ D ⊓ N.toSubgroup, ρ g = tw ε M g := by
    obtain ⟨N₀, h0⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
      ⟨U.isClosed_of_isOpen hU, hU⟩ U.one_mem
    obtain ⟨N₁, h1⟩ := m.sm
    obtain ⟨N₂, h2⟩ := (E hU le_rfl).big.sm M
    refine ⟨N₀ ⊓ (N₁ ⊓ N₂), fun _ h => h0 h.1, fun g hg => AddMonoidHom.ext fun x => ?_⟩
    rw [← one_mul g, h1 1 g hg.2.2.1, h2 1 g hg.2.2.2, m.act.one, tw_one m.tors]
  have F := E (V := N.toSubgroup) N.isOpen l
  have := Subgroup.fintypeOfIndexNeZero F.ne
  have T := isTr_out (D ⊓ N.toSubgroup) (D ⊓ U)
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · obtain ⟨u, u1, rfl⟩ := F.small.surj m.tors x
    have u2 : u ∈ HomogeneousCocycles ρ _ := comp_mem_homogeneousCocycles (φ := .id M) u1 fun g hg x => by rw [hN g hg]; rfl
    exact ⟨_, twoCocycle_inhomogeneous m.act (T.hz m.act F.le u2), fun a φ e => F.inv_comp T m.tors a e u1⟩
  obtain ⟨W, w1, w2, w3, w4⟩ := exists_sylow (p := p) D l
  obtain ⟨f, f1, f2⟩ := exists_homogeneousCocycle m.act m.sm hc
  obtain ⟨u, u1, u2⟩ := (E (V := N.toSubgroup) N.isOpen w1).onto (inf_le_inf_left D w2) w3 T w4 m hN f1
  have u3 : u ∈ HomogeneousCocycles (tw ε M) _ := comp_mem_homogeneousCocycles (φ := .id M) u1 fun g hg x => by rw [hN g hg]; rfl
  refine ⟨inv N.toSubgroup M (inh u), fun a φ e => ?_, fun h => ?_⟩
  · rw [← F.inv_comp T m.tors a e u3, ← (F.big.eq_iff a (comp_mem_homogeneousCocycles f1 e) (comp_mem_homogeneousCocycles (T.hz m.act F.le u1) e)).2
      (by rw [← map_comp_sub]; exact homogeneousCoboundary_map u2 e)]
    exact F.big.isInv.congr a (hc.map φ e) (twoCocycle_inhomogeneous (isAct_tw a) (comp_mem_homogeneousCocycles f1 e))
      fun x hx y hy => congrArg φ (f2 x hx y hy).symm
  · refine ((homogeneousCoboundary_iff m.act m.sm f1).1 ?_).congr fun x hx y hy => (f2 x hx y hy).symm
    simpa using add_mem u2 (F.norm_mem_homogeneousCoboundaries T (fun g hg x => and_congr
      ((D.mul_mem_cancel_right (D.inv_mem hg.1)).trans (D.mul_mem_cancel_left hg.1))
      (N.isNormal'.mem_comm_iff.trans (by rw [inv_mul_cancel_left]; rfl))) m hN u3 h)

theorem Coinv.bd (h : Coinv ε ρ H i) (m : IsMod ρ H p) (a : IsTorsionKilledByPow p A) [Finite A] [cy : IsAddCyclic A]
    (k : ∀ x : M, Nat.card A • x = 0) {c} (hc : Z2 ρ H c)
    (z : ∀ φ : M →+ A, Eqv ρ H (tw ε A) φ → i A (fun a b => φ (c a b)) = 0) : IsContinuousCoboundary2 ρ H c := by
  obtain ⟨x, x1, x2⟩ := h.inj c hc
  have := m.finite
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  refine x2 ((QuotientAddGroup.eq_zero_iff x).1 (eq_zero_of_hom (n := Nat.card A)
    (QuotientAddGroup.forall_mk.2 fun x => congrArg QuotientAddGroup.mk (k x)) _ fun f => ?_))
  let ψ := (zmodAddCyclicAddEquiv cy).toAddMonoidHom.comp f
  have e : Eqv ρ H (tw ε A) (ψ.comp (QuotientAddGroup.mk' _)) := fun g hg y => by
    rw [← eqv_tw m.tors a _ g hg]
    exact congrArg ψ (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure ⟨g, hg, y, rfl⟩))
  exact (zmodAddCyclicAddEquiv cy).map_eq_zero_iff.1 ((x1 a _ e).symm.trans (z _ e))

variable {ρ' : G → M' →+ M'} {B : M →+ M' →+ A}

theorem finite_of_dual (d : IsDual ε H ρ ρ' B) : Finite A := by
  obtain ⟨g, hg⟩ := d.cyclic
  have : AddGroup.FG A := AddGroup.fg_of_surjective (f := zmultiplesHom A g) hg
  exact d.tors.finite

theorem card_smul (d : IsDual ε H ρ ρ' B) (x : M) : Nat.card A • x = 0 := d.sepLeft _ fun y => by simp

theorem duality (I : Inv ε H i) (C : ∀ {M : Type} [AddCommGroup M] {ρ : G → M →+ M}, IsMod ρ H p → Coinv ε ρ H i) :
    LocalDuality ε H i where
  toIsInv := I.isInv
  zero d y hy h := d.sepRight y fun x => by
    obtain ⟨c, c1, c2⟩ := (C d.left).onto x
    exact (c2 d.tors _ (d.equiv_inv hy)).symm.trans (h c c1)
  two {M M' A _ _ _ ρ ρ' B} d c hc h := by
    have := finite_of_dual d; have := d.cyclic; have := d.left.finite
    refine (C d.left).bd d.left d.tors (card_smul d) hc fun φ e => ?_
    obtain ⟨y, rfl⟩ := surjective_of_sep B.flip d.sepLeft φ
    refine h y fun g hg => sub_eq_zero.1 (d.sepRight _ fun x => ?_)
    rw [← d.left.act.one x, ← mul_inv_cancel g, d.left.act.mul g hg _ (inv_mem hg), map_sub, d.equiv g hg]
    exact sub_eq_zero.2 (e g hg _).symm
  one {M M' A _ _ _ ρ ρ' B} d h hh z := by
    have := finite_of_dual d; have := d.cyclic; have := d.right.finite
    obtain ⟨σ, s1, s2⟩ : ∃ σ : G → A × M' →+ A × M', IsContinuousCochain1 σ ∧ ∀ g x, σ g x = (tw ε A g x.1 + B (h g) (ρ' g x.2), ρ' g x.2) :=
      ⟨_, ((I.sm A).comp₂ hh.sm Prod.mk).comp₂ d.right.sm fun a r =>
        (a.1.coprod ((B a.2).comp r)).prod (r.comp (.snd _ _)), fun _ _ => rfl⟩
    have h1 : h 1 = 0 := by simpa [d.left.act.one] using hh.cyc 1 H.one_mem 1 H.one_mem
    have m : IsMod σ H p := ⟨inferInstance, d.tors.prod d.right.tors, s1,
      fun x => by simp [s2, h1, tw_one d.tors, d.right.act.one], fun a ha b hb x => by
        simp [s2, hh.cyc a ha b hb, tw_mul d.tors, d.right.act.mul a ha b hb, d.equiv a ha]; abel⟩
    let Y : AddSubgroup (A × M' →+ A) := .ofSub {φ | Eqv σ H (tw ε A) φ} ⟨0, fun _ _ _ => by simp⟩
      fun a ha b hb g hg x => by simp [ha g hg, hb g hg]
    obtain ⟨⟨φ, e⟩, hφ⟩ := surjective_of_sep ((AddMonoidHom.compHom' (.inl A M')).comp Y.subtype) (fun a ha => by
      obtain ⟨c, c1, rfl⟩ := I.isInv.surj d.tors a
      obtain ⟨u, u1, u2⟩ := (C m).bd m d.tors (fun x => Prod.ext card_nsmul_eq_zero' (card_smul d.flip _))
        (c1.map (.inl A M') fun g _ x => by simp [s2])
        fun φ e => (I.isInv.map d.tors d.tors (φ.comp (.inl A M')) c1).trans (ha ⟨φ, e⟩)
      have k : Z1 ρ' H fun g => (u g).2 := ⟨u1.comp _, fun a ha b hb => by
        have := congrArg Prod.snd (u2 a ha b hb)
        simp only [d1, s2, AddMonoidHom.inl_apply, Prod.snd_add, Prod.snd_sub] at this
        rw [eq_comm, ← sub_eq_zero, this]; abel⟩
      rw [← z _ k]
      refine I.isInv.eq_of_bd d.tors c1 (hh.cup k d.equiv) ⟨fun g => (u g).1, u1.comp _, fun a ha b hb => ?_⟩
      have := congrArg Prod.fst (u2 a ha b hb)
      simp only [d1, s2, AddMonoidHom.inl_apply, Prod.fst_add, Prod.fst_sub] at this
      simp only [Pi.sub_apply, k.cup_eq ha hb, this, d1]; abel) (.id A)
    obtain ⟨x, hx⟩ := surjective_of_sep B d.sepRight (φ.comp (.inr A M'))
    have f : ∀ a y, φ (a, y) = a + B x y := fun a y => by
      have : φ (a, 0) = a := DFunLike.congr_fun hφ a
      conv_rhs => rw [hx, ← this]
      simp [← map_add]
    refine ⟨x, fun g hg => sub_eq_zero.1 (d.sepLeft _ fun y => ?_)⟩
    rw [← d.right.act.one y, ← mul_inv_cancel g, d.right.act.mul g hg _ (inv_mem hg)]
    have := e g hg (0, ρ' g⁻¹ y)
    simp only [s2, f, map_zero, zero_add] at this
    simp [d.equiv g hg, ← this]

end Hom

theorem localDuality_of_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {p : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} {D : Subgroup G} {inv : Subgroup G → InvMap G}
    (sm : ∀ (A : Type) [AddCommGroup A], IsContinuousCochain1 (tw ε A))
    (isInv : ∀ U : Subgroup G, IsOpen (U : Set G) → IsInv ε (D ⊓ U) (inv U))
    (res : ∀ {U U' : Subgroup G}, IsOpen (U' : Set G) → U' ≤ U → ∀ {A : Type} [AddCommGroup A], IsTorsionKilledByPow p A →
      ∀ {c}, Z2 (tw ε A) (D ⊓ U) c → inv U' A c = U'.relIndex (D ⊓ U) • inv U A c)
    {U : Subgroup G} (hU : IsOpen (U : Set G)) : LocalDuality ε (D ⊓ U) (inv U) := by
  refine Hom.duality ⟨isInv U hU, sm⟩ fun m => Hom.coinv (fun {V U} o l => ?_) hU m
  have e : (D ⊓ V).relIndex (D ⊓ U) = V.relIndex (D ⊓ U) :=
    congrArg Subgroup.index (Subgroup.ext fun x => and_iff_right x.2.1)
  have := V.quotient_finite_of_isOpen o
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨⟨isInv V o, sm⟩, ⟨isInv U (Subgroup.isOpen_mono l o), sm⟩, inf_le_inf_left D l,
    e ▸ Subgroup.FiniteIndex.index_ne_zero (H := V.subgroupOf (D ⊓ U)), fun a _ z => e ▸ res o l a z⟩

theorem _root_.ArtinSoluble.ClassicalResults.localDuality {p : ℕ} [Fact p.Prime] {inv : Subgroup GQ → QPlace → InvMap GQ}
    (loc : ∀ U : Subgroup GQ, IsOpen (U : Set GQ) → ∀ v, IsInv (ratCyclotomicCharacter p) (v.D ⊓ U) (inv U v))
    (res : ∀ {U U' : Subgroup GQ}, IsOpen (U' : Set GQ) → U' ≤ U → ∀ (v : QPlace) {A : Type} [AddCommGroup A],
      IsTorsionKilledByPow p A → ∀ {c}, Z2 (tw (ratCyclotomicCharacter p) A) (v.D ⊓ U) c → inv U' v A c = U'.relIndex (v.D ⊓ U) • inv U v A c)
    (U : Subgroup GQ) (hU : IsOpen (U : Set GQ)) (v : QPlace) : LocalDuality (ratCyclotomicCharacter p) (v.D ⊓ U) (inv U v) :=
  localDuality_of_inv (inv := (inv · v)) (fun A _ => isContinuousCochain1_of_isLocallyConstant (f := tw (ratCyclotomicCharacter p) A)
    (((Qb.isLocallyConstant_toZModPow (p := p) _).comp fun x => x.val • AddMonoidHom.id A).comp_continuous
      (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb)))) (fun U o => loc U o v)
    (fun o l => res o l v) hU

end ArtinSoluble.PoitouTate₃
