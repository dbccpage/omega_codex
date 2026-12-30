import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
theorem a6_sep {p : ℕ} (hp : p.Prime) {C S : Type} [Group C] [Nonempty S] (K : S → Subgroup C) (k : ℕ) (L : Subgroup C) (c : Nat.card L ∣ p ^ k)
    (h : ∀ l ∈ L, (∀ s, l ∈ K s) → l = 1) : ∃ z : Fin k → S, ∀ l ∈ L, (∀ i, l ∈ K (z i)) → l = 1 := by
  induction k generalizing L with
  | zero =>
    rw [pow_zero, Nat.dvd_one, Subgroup.card_eq_one] at c
    exact ⟨Fin.elim0, fun l m _ => by simpa [c] using m⟩
  | succ k ih =>
    by_cases e : ∀ s, L ≤ K s
    · exact ⟨fun _ => Classical.arbitrary S, fun l m _ => h l m fun s => e s m⟩
    obtain ⟨s, hs⟩ := not_forall.1 e
    have f : Finite L := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne_zero) c)
    obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow hp).1 ((Subgroup.card_dvd_of_le (inf_le_left (a := L) (b := K s))).trans c)
    have n : j ≠ k + 1 := fun o => hs (inf_eq_left.1 (Subgroup.eq_of_le_of_card_ge inf_le_left (by
      rw [ej, o]; exact Nat.le_of_dvd (pow_pos hp.pos _) c)))
    obtain ⟨z, hz⟩ := ih (L ⊓ K s) (ej ▸ pow_dvd_pow _ (by omega)) fun l m => h l m.1
    exact ⟨Fin.cons s z, fun l m a => hz l ⟨m, a 0⟩ fun i => a i.succ⟩
theorem card_continuous_characters_mul_pow_index_le {H A : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] {g : ℕ} (z : Fin g → H)
    (hz : ∀ K : Subgroup H, IsClosed (K : Set H) → (∀ i, z i ∈ K) → K = ⊤) (U : Subgroup H) [U.FiniteIndex] (oU : IsOpen (U : Set H)) :
    Finite {l : U →* A // Continuous l} ∧ Nat.card {l : U →* A // Continuous l} * Nat.card A ^ U.index ≤ Nat.card A ^ (U.index * g + 1) := by
  have : DiscreteTopology (H ⧸ U) := QuotientGroup.discreteTopology oU
  let w : H → U := fun x => ⟨((x : H ⧸ U).out)⁻¹ * x, QuotientGroup.eq.1 (Quotient.out_eq _)⟩
  have cw : Continuous w := Continuous.subtype_mk (((continuous_of_discreteTopology (f := fun q : H ⧸ U => q.out⁻¹)).comp QuotientGroup.continuous_mk).mul continuous_id) _
  let φ : {l : U →* A // Continuous l} × (H ⧸ U → A) → H → A := fun a x => a.1.1 (w x) * a.2 x
  have cφ : ∀ a, Continuous (φ a) := fun a => (a.1.2.comp cw).mul ((continuous_of_discreteTopology (f := a.2)).comp QuotientGroup.continuous_mk)
  have m : ∀ a x (u : U), φ a (x * u) = φ a x * a.1.1 u := fun a x u => by
    have e : w (x * u) = w x * u := Subtype.ext (by simp [w, mul_assoc])
    simp only [φ, e, map_mul, QuotientGroup.mk_mul_of_mem x u.2, mul_right_comm]
  let Φ : {l : U →* A // Continuous l} × (H ⧸ U → A) → (Fin g → H ⧸ U → A) × A := fun a => (fun i q => φ a (z i * q.out) / φ a q.out, φ a 1)
  have i : Function.Injective Φ := fun a b e => by
    let K : Subgroup H := { carrier := {h | ∀ x, φ a (h * x) / φ b (h * x) = φ a x / φ b x}
                            one_mem' := fun x => by rw [one_mul]
                            mul_mem' := fun {h k} s t x => by rw [mul_assoc, s, t]
                            inv_mem' := fun {h} s x => by rw [← s, mul_inv_cancel_left] }
    have k := hz K (by
      simp only [K, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (((cφ a).div' (cφ b)).comp (continuous_mul_const x)) continuous_const) fun i x => by
      have r : φ a (z i * _) / φ a _ = φ b (z i * _) / φ b _ := congrFun₂ (congrArg Prod.fst e) i (x : H ⧸ U)
      have y : x = (x : H ⧸ U).out * w x := by simp [w]
      rw [y, ← mul_assoc, m, m, m, m, mul_div_mul_comm (φ a _), mul_div_mul_comm (φ a _), div_eq_div_iff_div_eq_div.1 r]
    have k' : ∀ x, φ a x = φ b x := fun x => by
      have := k.ge (Subgroup.mem_top x) 1
      rwa [mul_one, show φ a 1 = φ b 1 from congrArg Prod.snd e, div_self', div_eq_one] at this
    have l : a.1 = b.1 := Subtype.ext (MonoidHom.ext fun u => by
      have := k' (1 * u)
      rwa [m, m, k', mul_right_inj] at this)
    refine Prod.ext l (funext fun q => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    simpa only [φ, l, mul_right_inj] using k' x
  have f := Finite.of_injective Φ i
  refine ⟨Finite.prod_left (H ⧸ U → A), ?_⟩
  have := Nat.card_le_card_of_injective Φ i
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin g), Fintype.card_fin, ← pow_mul, ← pow_succ, Subgroup.index] using this
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
theorem a6_char {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : K →* Y.Q) (cf : Continuous f) (V : OpenNormalSubgroup Y.Q) (M : Subgroup K)
    (h : V.toSubgroup.comap f ≤ M) (n : M ≠ ⊤) : ∃ l : K →* Multiplicative (ZMod p), Continuous l ∧ M ≤ l.ker ∧ l.ker ≠ ⊤ := by
  obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
  let φ := ((QuotientGroup.mk' V.toSubgroup).comp f).rangeRestrict
  have k : φ.ker ≤ M := by
    rwa [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char (((IsPGroup.of_card (G := Y.Q ⧸ V.toSubgroup) he)).to_subgroup _) (K := M.map φ) fun o => n (by
    rw [← Subgroup.comap_map_eq_self k, o, Subgroup.comap_top])
  have c : M ≤ (ψ.comp φ).ker := Subgroup.map_le_iff_le_comap.1 a
  refine ⟨ψ.comp φ, continuous_of_continuousAt_one _ (continuousAt_const (y := 1) |>.congr ?_), c, fun o => b (top_unique fun x _ => ?_)⟩
  · filter_upwards [(V.isOpen.preimage cf).mem_nhds (x := 1) (by simp [one_mem])] with x hx using (c (h hx)).symm
  · obtain ⟨y, rfl⟩ := MonoidHom.rangeRestrict_surjective _ x
    exact o.ge (Subgroup.mem_top y)
def charactersTrivialOn (I O : Subgroup Y.Q) : Subgroup (O →* Multiplicative (ZMod p)) where
  carrier := {l | Continuous l ∧ ∀ d : O, d.1 ∈ I → l d = 1}
  one_mem' := ⟨continuous_const, fun _ _ => rfl⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun d m => by simp [a.2 d m, b.2 d m]⟩
  inv_mem' a := ⟨a.1.inv, fun d m => by simp [a.2 d m]⟩
theorem a6_holds : A6 := by
  intro p hp Y I nI cI hc S hS
  have g2 := Y.sf.1
  obtain ⟨z, hz⟩ := a6_sep hp.out (fun s : S.toSubgroup => (MonoidHom.eval (⟨s.1, trivial⟩ : (⊤ : Subgroup Y.Q))).ker) Y.g (charactersTrivialOn Y I ⊤)
    (((hc ⊤ le_top).trans (by rw [OpenSubgroup.toSubgroup_top, Subgroup.index_top]; congr 1; omega)).dvd) fun l m a => MonoidHom.ext fun x => by
      have : S.toSubgroup ⊔ I ≤ l.ker.map (Subgroup.subtype ⊤) := sup_le (fun s h => ⟨_, a ⟨s, h⟩, rfl⟩) fun s h => ⟨⟨s, trivial⟩, m.2 _ h, rfl⟩
      obtain ⟨y, b, c⟩ := this (hS.ge x.2)
      exact Subtype.ext c ▸ b
  let H := (Subgroup.closure (Set.range fun i => (z i : Y.Q))).topologicalClosure
  have mn : ∀ K : Subgroup Y.Q, IsClosed (K : Set Y.Q) → (∀ i, (z i).1 ∈ K) → H ≤ K := fun K c a =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 a)) c
  have zH : ∀ i, (z i).1 ∈ H := fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have cH : IsClosed (H : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
  have : CompactSpace H := isCompact_iff_compactSpace.1 cH.isCompact
  let π := (QuotientGroup.mk' I).comp H.subtype
  have cπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have cl : ∀ U : Subgroup H, IsClosed (U : Set H) → IsClosed ((U.map π).comap (QuotientGroup.mk' I) : Set Y.Q) := fun U c =>
    (c.isCompact.image cπ).isClosed.preimage QuotientGroup.continuous_mk
  have le : ∀ U : Subgroup H, I ≤ (U.map π).comap (QuotientGroup.mk' I) := fun U => (QuotientGroup.ker_mk' I).ge.trans (MonoidHom.ker_le_comap _ _)
  have sj : Function.Surjective π := by
    have e := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, cl ⊤ isClosed_univ⟩
    have t : ((⊤ : Subgroup H).map π).comap (QuotientGroup.mk' I) = ⊤ := e.trans (sInf_eq_top.2 fun N ⟨o, hN⟩ => by
      by_contra n
      obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o N.one_mem
      obtain ⟨l, c, a, b⟩ := a6_char Y (.id _) continuous_id V N hV n
      have := hz (l.comp (Subgroup.subtype ⊤)) ⟨c.comp continuous_subtype_val, fun d m => a (hN (le ⊤ m))⟩ fun i => a (hN ⟨⟨_, zH i⟩, trivial, rfl⟩)
      exact b (top_unique fun x _ => (DFunLike.congr_fun this ⟨x, trivial⟩ :)))
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, -, h⟩ := t.ge (Subgroup.mem_top x)
    exact ⟨y, h⟩
  have ij : Function.Injective π := (injective_iff_map_eq_one π).2 fun n hn => by
    by_contra n1
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := n.1)) fun o => n1 (Subtype.ext (Eq.symm o))
    let U := π.ker ⊔ V.toSubgroup.comap H.subtype
    have oU : IsOpen (U : Set H) := Subgroup.isOpen_mono le_sup_right (V.isOpen.preimage continuous_subtype_val)
    have := U.quotient_finite_of_isOpen oU
    have := U.finiteIndex_of_finite_quotient
    let O := (U.map π).comap (QuotientGroup.mk' I)
    have ix : O.index = U.index := by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I), ← Subgroup.index_comap_of_surjective _ sj, Subgroup.comap_map_eq_self le_sup_left]
    have : O.FiniteIndex := ⟨ix ▸ Subgroup.FiniteIndex.index_ne_zero⟩
    have c := hc ⟨O, O.isOpen_of_isClosed_of_finiteIndex (cl U (U.isClosed_of_isOpen oU))⟩ (le U)
    obtain ⟨f, b⟩ := card_continuous_characters_mul_pow_index_le (A := Multiplicative (ZMod p)) (fun i => (⟨_, zH i⟩ : H)) (fun K k a => top_unique fun x _ => by
      obtain ⟨y, s, t⟩ := mn (K.map H.subtype) (k.isCompact.image continuous_subtype_val).isClosed (fun i => ⟨_, a i, rfl⟩) x.2
      exact Subtype.ext t ▸ s) U oU
    rw [Nat.card_congr toAdd, Nat.card_zmod, show U.index * Y.g + 1 = U.index * (Y.g - 1) + 1 + U.index by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' g2; rw [hr]; simp [mul_add]; omega, pow_add] at b
    let j : U →* O := (H.subtype.comp U.subtype).codRestrict O fun u => ⟨u.1, u.2, rfl⟩
    have cj : Continuous j := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    let ρ : charactersTrivialOn Y I O → {l : U →* Multiplicative (ZMod p) // Continuous l} := fun l => ⟨l.1.comp j, l.2.1.comp cj⟩
    have iρ : Function.Injective ρ := fun l m e => Subtype.ext (MonoidHom.ext fun o => by
      obtain ⟨u, s, t⟩ := o.2
      have r : ((j ⟨u, s⟩)⁻¹ * o).1 ∈ I := QuotientGroup.eq.1 t
      have r' : l.1 (j ⟨u, s⟩) = m.1 (j ⟨u, s⟩) := DFunLike.congr_fun (congrArg Subtype.val e) ⟨u, s⟩
      rw [← mul_inv_cancel_left (j ⟨u, s⟩) o, map_mul, map_mul m.1, l.2.2 _ r, m.2.2 _ r, r'])
    have bρ := iρ.bijective_of_nat_card_le ((Nat.le_of_mul_le_mul_right b (pow_pos hp.out.pos _)).trans (ix ▸ c.ge))
    obtain ⟨l, c, a, b⟩ := a6_char Y (H.subtype.comp U.subtype) (continuous_subtype_val.comp continuous_subtype_val) V _ le_rfl fun o =>
      hV (o.ge (Subgroup.mem_top ⟨n, Subgroup.mem_sup_left hn⟩)) rfl
    obtain ⟨m, hm⟩ := bρ.2 ⟨l, c⟩
    obtain rfl : m.1.comp j = l := congrArg Subtype.val hm
    have : U ≤ (m.1.comp j).ker.map U.subtype := sup_le (fun s h => ⟨⟨s, Subgroup.mem_sup_left h⟩, m.2.2 _ ((QuotientGroup.eq_one_iff _).1 h), rfl⟩)
      fun s h => ⟨⟨s, Subgroup.mem_sup_right h⟩, a h, rfl⟩
    refine b (top_unique fun x _ => ?_)
    obtain ⟨y, s, t⟩ := this x.2
    exact Subtype.ext t ▸ s
  let E := MulEquiv.ofBijective π ⟨ij, sj⟩
  have cE : Continuous E.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cπ
  let t := (H.subtype.comp E.symm.toMonoidHom).comp (QuotientGroup.mk' I)
  have fx : ∀ h : H, t h = h := fun h => congrArg Subtype.val (E.symm_apply_apply h)
  have r : t.range = H := le_antisymm (by rintro _ ⟨x, rfl⟩; exact Subtype.prop _) fun h m => ⟨h, fx ⟨h, m⟩⟩
  refine ⟨t, ⟨continuous_subtype_val.comp (cE.comp QuotientGroup.continuous_mk), fun y => fx _, _, congrArg _ r⟩, ?_, r.le.trans (mn _ S.isClosed fun i => (z i).2)⟩
  ext x
  simp [t]
end ProPGrothendieck.CurveTowers.G
