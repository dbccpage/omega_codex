import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.SliceHypotheses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa

attribute [local instance] instFintypeQuot

variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} {K L L₁ : LimitField p} {S : Set (Place p)}

theorem isSeqChar_of_fixed (hK : IsFixedField K.toSubgroup) (hL : L ≤ K) (χ : K.toSubgroup →* ℂ_[p]) (hc : Continuous χ)
    (h1 : ∀ g : K.toSubgroup, toAbsoluteGalois p g = 1 → χ g = 1) (hu : UnrOut (pPlaces p) χ) (hS : pPlaces p ⊆ S) :
    IsSeqChar S (χ.comp (incl hL).toMonoidHom) := by
  classical
  have q : IsQuotientMap (toAbsoluteGalois p) := .of_surjective_continuous toAbsGaloisRat_surjective (toAbsoluteGalois p).continuous
  have mem : ∀ g, ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ K.toSubgroup ↔ g ∈ K.toSubgroup := fun g => by
    simpa using K.toSubgroup.mul_mem_cancel_right (hK (g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g)) (by simp)) (y := g)
  have pre : toAbsoluteGalois p ⁻¹' (K.toSubgroup.comap (ofAbsGaloisRat p)) = K.toSubgroup := Set.ext mem
  let K₀ : OpenSubgroup GQ := ⟨K.toSubgroup.comap (ofAbsGaloisRat p), q.isOpen_preimage.1 (by convert K.isOpen)⟩
  let f (g : GQ) : ℂ_[p] := if h : ofAbsGaloisRat p g ∈ K.toSubgroup then χ ⟨_, h⟩ else 1
  have e : ∀ (g : K.toSubgroup) a, toAbsoluteGalois p g = a → f a = χ g := by
    rintro g _ rfl
    refine (dif_pos ((mem g).2 g.2)).trans ?_
    rw [← mul_inv_cancel_left g ⟨_, (mem g).2 g.2⟩, map_mul, h1 (_ * _) (by simp), mul_one]
  have cf : ContinuousOn f K₀ := (q.continuousOn_isOpen_iff K₀.isOpen).2 <| ContinuousOn.mono (s := K.toSubgroup)
    (continuousOn_iff_continuous_restrict.2 (hc.congr fun g => (e g _ rfl).symm)) pre.le
  refine ⟨hc.comp (incl hL).continuous, fun G S' hG hS' => ⟨fun _ => f, ?_, fun s hs => ?_⟩⟩
  · have a : ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, ofAbsGaloisRat p g ∈ K.toSubgroup :=
      los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually K₀ s).1 ((mem _).2 (hL ((hG s).2 hs)))
    have b : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
      (hS' v).1 (hS ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
    filter_upwards [a, b] with m a b
    refine ⟨cf.mono a, (e 1 1 (by simp)).trans χ.map_one, fun g hg h hh => ?_, fun v hv g hg hI => ?_⟩
    · rw [e ⟨_, a g hg⟩ g (by simp), e ⟨_, a h hh⟩ h (by simp), ← map_mul]; exact e _ _ (by simp)
    · exact (e ⟨_, a g hg⟩ g (by simp)).trans (hu (Place.ofQ p v)
        (fun h => hv (b v (Germ.const_inj.1 ((Place.char_ofSeq _).symm.trans h)))) _ (ofSeq_mem_I (.of_forall fun _ => hI)))
  · have t := (cf.continuousAt (K₀.isOpen.mem_nhds ((mem _).2 (hL hs)))).tendsto.comp
      ((toAbsGaloisRat_ofSeq (p := p) s).symm ▸ tendsto_ultralimit s)
    rw [e ⟨_, hL hs⟩ _ rfl] at t
    exact .of_approx fun r hr => ⟨_, _, HasLim.const (χ ⟨_, hL hs⟩), (norm_eq_zero.2 (sub_self _)).trans_le hr.le,
      (t.eventually (Metric.closedBall_mem_nhds _ hr)).mono fun _ h => mem_closedBall_iff_norm.1 h⟩

theorem eta_val (b) (h : L ≤ D.K) (g : L.toSubgroup) :
    (eta D b h g : ℤ_[p]) = D.sqrtEps (incl h g) * if b then ((D.ω g : ℤ) : ℤ_[p]) else 1 := by cases b <;> rfl

theorem eta_comp (b) (h : L ≤ D.K) (le : L₁ ≤ L) : (eta D b h).comp (incl le) = eta D b (le.trans h) :=
  DFunLike.ext _ _ fun _ => congrArg (D.sqrtEps * D.branch ℤ_[p] b) rfl

theorem eta_eq_one (b) (h : L ≤ D.K) {g : L.toSubgroup} (e : eps p g = 1) (k : ↑g ∈ D.K1) : eta D b h g = 1 := by
  ext; simp [eta_val, D.sqrtEps_eq_one (g := incl h g) e, (D.mem_Kω.1 (D.K1_le_Kω k)).2]

theorem eta_unr (b) (h : L ≤ D.K) (hS : pPlaces p ⊆ S) : UnrOut S (eta D b h) := fun w hw g hg =>
  eta_eq_one b h (Place.eps_eq_one_of_mem_I (mt (@hS w) hw) hg) (D.K1_unram w ⟨hg, D.K_le_F (h g.2)⟩)

theorem eta_seq (b) (h : L ≤ D.K) (hS : pPlaces p ⊆ S) : IsSeqChar S (toPadicComplexChar (eta D b h)) :=
  isSeqChar_of_fixed D.K_fixed h (toPadicComplexChar (eta D b le_rfl)) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp
    (continuous_subtype_val.comp ((Units.continuous_val (M := ℤ_[p])).comp (eta D b le_rfl).continuous)))
    (fun g e => by
      simp [toPadicComplexChar, eta_eq_one b le_rfl (g := g) (by rw [eps, ContinuousMonoidHom.coe_comp, Function.comp, e, map_one])
        (D.K1_fixed _ e)])
    (fun w hw g hg => by simp [toPadicComplexChar, eta_unr b le_rfl le_rfl w hw g hg]) hS

theorem eta_central (b) (h : L ≤ D.K) : IsCentral D.c (eta D b h) := by
  have s : ∀ g : L.toSubgroup, (D.sqrtEps (incl h g) : ℤ_[p]) ^ 2 = eps p g := fun g => congrArg Units.val (D.sqrtEps_spec.1 _)
  refine ⟨fun g => Units.ext ?_, eta_unr b h le_rfl, fun g x e => Units.ext ?_⟩
  · rw [Units.val_pow_eq_pow_val, eta_val, mul_pow, s]
    rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [e]
  have := s x
  rw [e, map_mul, Units.val_mul, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at this
  rw [eta_val, e, map_mul D.ω, Int.units_mul_self, this.resolve_left]
  · simp
  intro k
  have : Fact (2 < p) := ⟨by have := D.seven_le; omega⟩
  exact ZMod.neg_one_ne_one (n := p) (by simpa [k, D.eps_K g (h g.2)] using D.sqrtEps_spec.2.1 (incl h x))

theorem exists_step (h : IsGalPExt p K.toSubgroup L) (ne : ¬ K ≤ L) :
    ∃ M : LimitField p, L ≤ M ∧ IsGaloisExt K.toSubgroup M ∧ M.toSubgroup.relIndex K = p := by
  have := h.normal
  have hp : p.Prime := Fact.out
  obtain ⟨_ | n, e⟩ := h.isPGroup.exists_card_eq
  · exact (ne (Subgroup.relIndex_eq_one.1 e)).elim
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime p (e ▸ pow_dvd_pow p n.le_succ)
  have i : H.index = p := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) (by rw [← pow_succ, ← e, ← hH, H.card_mul_index])
  have N : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [i, e, hp.pow_minFac n.succ_ne_zero])
  let H' := H.comap (QuotientGroup.mk' _)
  have le : L.toSubgroup ≤ H'.map K.toSubgroup.subtype := fun g hg => ⟨⟨g, h.le hg⟩, QuotientGroup.le_comap_mk' _ H hg, rfl⟩
  refine ⟨⟨_, Subgroup.isOpen_mono le L.isOpen⟩, le, ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro g hg _ ⟨x, hx, rfl⟩; exact ⟨_, (N.comap _).conj_mem x hx ⟨g, hg⟩, rfl⟩
  · exact (congrArg Subgroup.index (H'.comap_map_eq_self_of_injective Subtype.val_injective)).trans
      ((H.index_comap_of_surjective (QuotientGroup.mk'_surjective _)).trans i)

theorem step_induction {P : LimitField p → Prop} (h : IsGalPExt p K.toSubgroup L) (base : P K)
    (step : ∀ M M' : LimitField p, L ≤ M' → IsGaloisExt M.toSubgroup M' → M'.toSubgroup.relIndex M = p → P M → P M') : P L := by
  induction e : L.toSubgroup.relIndex K using Nat.strong_induction_on generalizing K with | _ n ih
  by_cases ne : K ≤ L
  · exact le_antisymm ne h.le ▸ base
  obtain ⟨M, a, b, c⟩ := exists_step h ne
  refine ih _ ?_ (K := M) { h with le := a, conj_mem := fun g hg => h.conj_mem g (b.le hg),
                                   pow_mem := h.pow_mem.imp fun _ k g hg => k g (b.le hg) } (step _ _ a b c base) rfl
  rw [← e, ← Subgroup.relIndex_mul_relIndex L.toSubgroup M K a b.le, c]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Fact.out : p.Prime).one_lt

theorem Reached.step (h : Reached D L) (g : IsGaloisExt L.toSubgroup L₁) (e : L₁.toSubgroup.relIndex L = p) (n : ¬ L₁ ≤ D.K1) :
    Reached D L₁ := ⟨h.1.tail ⟨g, by rw [e]; exact Fact.out⟩, n⟩

variable (D) in
theorem relIndex_Kω : D.Kω.toSubgroup.relIndex D.K = 2 := Subgroup.relIndex_eq_two_iff.2 ⟨D.σ, D.σ_mem_K, fun g hg => by
  have hg : g ∈ D.K := hg
  rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [D.mem_Kω, e, hg, mul_mem hg D.σ_mem_K]⟩

variable (D) in
theorem reached_Kω : Reached D D.Kω :=
  ⟨.single ⟨⟨D.Kω_le_K, fun _ hg _ => D.conj_mem_Kω (D.K_le_F hg)⟩, relIndex_Kω D ▸ Nat.prime_two⟩, fun h => by
    obtain ⟨g, hg, e⟩ := D.rot_surj 1
    simpa [e] using (D.mem_K1.1 (h hg)).2⟩

theorem reached_of_safe {L : D.Layer} (h : L.Safe) : Reached D L.U :=
  step_induction (R.Setting.Layer.isGalPExt (le_top : L ≤ ⊤)) (reached_Kω D) fun M M' a b c r => r.step b c fun k => by
    obtain ⟨g, hg, e⟩ := D.rot_surj 1
    obtain ⟨l, hl, e', -⟩ := h g hg
    simpa [e, e'] using (D.mem_K1.1 (k (a hl))).2

variable (L L₁ S) in
def clSub : OpenSubgroup (Cl L.toSubgroup S) :=
  ⟨(L₁.toSubgroup.subgroupOf L).map (toCl _ S).toMonoidHom,
    QuotientGroup.isOpenMap_coe (N := clKer L.toSubgroup S) _ (L₁.isOpen.preimage continuous_subtype_val)⟩

theorem comap_clSub (g : IsGaloisExt L.toSubgroup L₁) (e : L₁.toSubgroup.relIndex L = p) (u : UnramOutside L L₁ S) :
    (clSub L L₁ S).toSubgroup.comap (toCl _ S).toMonoidHom = L₁.toSubgroup.subgroupOf L := by
  have N : (L₁.toSubgroup.subgroupOf L).Normal := ⟨fun x hx a => g.conj_mem a a.2 x hx⟩
  have : IsCyclic (_ ⧸ L₁.toSubgroup.subgroupOf L) := isCyclic_of_prime_card e
  refine Subgroup.comap_map_eq_self <| (QuotientGroup.ker_mk' _).trans_le <| sInf_le ⟨L₁.isOpen.preimage continuous_subtype_val,
    N.quotient_commutative_iff_commutator_le.1 inferInstance, ⟨1, fun a => ?_⟩, fun w hw a ha => u w hw ⟨ha, a.2⟩⟩
  convert (L₁.toSubgroup.subgroupOf L).pow_index_mem a
  exact (pow_one p).trans e.symm

namespace Tower

variable {A : Type} [CommRing A] (T : Tower B D A) (h : Reached D L) (h₁ : Reached D L₁)

theorem «at» (z : OneFormMeasureTheorem B) (hS : IsLevel L S) (hR : D.R ⊆ S) : (T.fam L h).At S :=
  (T.measures L h).at z hS (T.level L h ▸ Set.union_subset hS.pPlaces_subset hR)

theorem isBC (le : L₁ ≤ L) : (T.fam L h).IsBC (T.fam L₁ h₁) := fun a k => by
  obtain ⟨d, hd, b⟩ := T.bc L h
  obtain ⟨d₁, hd₁, b₁⟩ := T.bc L₁ h₁
  refine (mul_mem hd hd₁).2 a ((T.fam _ (reached_K D)).dense _ fun x hx => ?_)
  by_contra n
  simp only [map_mul, mul_eq_zero, not_or] at n
  obtain ⟨m, b⟩ := b x hx n.2.1
  obtain ⟨m₁, b₁⟩ := b₁ x hx n.2.2
  refine n.1 (k x m m₁ ?_)
  filter_upwards [b, b₁, ((T.fam L h).field x m).le ((T.fam L₁ h₁).field x m₁) le] with _ a b c using a.of_le b c

omit [Fact p.Prime] in
theorem _root_.ArtinSoluble.Z.conj_mem_iff {a : 𝔾 p} (k : ∀ g ∈ L, a * g * a⁻¹ ∈ L) (g) : a * g * a⁻¹ ∈ L ↔ g ∈ L := by
  have le : L.toSubgroup ≤ L.toSubgroup.comap (MulAut.conj a).toMonoidHom := k
  exact (SetLike.ext_iff.1 (le.eq_of_not_lt fun lt => (Subgroup.index_strictAnti lt).ne
    (Subgroup.index_comap_of_surjective _ (MulAut.conj a).surjective)) g).symm

theorem ae_isConj {x} (hx : x ∈ (T.fam _ (reached_K D)).pts) (m : x ∈ (T.fam L h).pts)
    (b : ∀ᶠ m in NatHyperfilter, ((T.fam _ (reached_K D)).π x m).IsBC ((T.fam L h).π x m)) {s : ℕ → GQ} (hs : ofSeq p s ∈ D.K)
    (k : ∀ g ∈ L, ofSeq p s * g * (ofSeq p s)⁻¹ ∈ L) : ∀ᶠ m in NatHyperfilter, ((T.fam L h).π x m).IsConj (s m) ((T.fam L h).π x m) := by
  have f := (T.fam L h).field x m
  have : ∀ᶠ m in NatHyperfilter, ∀ g, s m * g * (s m)⁻¹ ∈ ((T.fam L h).π x m).G ↔ g ∈ ((T.fam L h).π x m).G := los fun t => by
    have e := (f (s * t * s⁻¹)).symm.trans (.trans (by simpa using conj_mem_iff k (ofSeq p t)) (f t))
    exact ((los_eventually_imp e.1).and (los_eventually_imp e.2)).mono fun _ h => ⟨h.1, h.2⟩
  filter_upwards [b, ((T.fam _ (reached_K D)).field x hx s).1 hs, this] with _ a b c using a.isConj b c

theorem isConj {g : 𝔾 p} (hg : g ∈ D.K) (k : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (s) (hs : g⁻¹ * ofSeq p s ∈ L) :
    (T.fam L h).Shares (T.fam L h) fun m π => π.IsConj (s m) := fun a z => by
  obtain ⟨d, hd, b⟩ := T.bc L h
  refine hd.2 a ((T.fam _ (reached_K D)).dense _ fun x hx => ?_)
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  intro n
  obtain ⟨m, b⟩ := b x hx n
  exact z x m m (T.ae_isConj h hx m b (by simpa using mul_mem hg (h.le hs)) fun y hy => by
    simpa [mul_assoc] using k _ (mul_mem (mul_mem hs hy) (inv_mem hs)))

def Θ (t b : Bool) (S : Set (Place p)) : Iwasawa A (Cl L.toSubgroup S) := (T.fam L h).meas t S (eta D b h.le) (toCl _ S)

variable [PComplete p A] (z : OneFormMeasureTheorem B) (t : Bool) (le : L₁ ≤ L) (hS : IsLevel L S) (hR : D.R ⊆ S)
include z hS hR

theorem artin [IsFiniteZpModule p (Cl L.toSubgroup S)] {U : OpenSubgroup (Cl L.toSubgroup S)}
    (hU : U.toSubgroup.comap (toCl _ S).toMonoidHom = L₁.toSubgroup.subgroupOf L) :
    push A (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) le (subset_refl S)) (T.Θ h₁ t false S) =
      groupDet fun c => (parts U (T.Θ h t false S)).coeff c := by
  rw [Θ, Θ, ← eta_comp false h.le le]
  exact Family.artin_det hU le (T.isBC h h₁ le) (T.at h z hS hR) (T.at h₁ z (hS.mono le) hR) (eta_unr false h.le hS.pPlaces_subset)
    (eta_seq false h.le hS.pPlaces_subset)

theorem congruence (g : IsGalPExt p L.toSubgroup L₁) (u : UnramOutside L L₁ S) : (p : Iwasawa A (Cl L.toSubgroup S)) ∣
    push A (Cl.map (K := L.toSubgroup) (L := L₁.toSubgroup) le (subset_refl S)) (T.Θ h₁ t false S) -
      T.Θ h t false S ^ L₁.toSubgroup.relIndex L := by
  refine (step_induction (P := fun M => ∃ (r : Reached D M) (le : M.toSubgroup ≤ L.toSubgroup),
    (p : Iwasawa A (Cl L.toSubgroup S)) ∣ push A (Cl.map le (subset_refl S)) (T.Θ r t false S) -
      T.Θ h t false S ^ M.toSubgroup.relIndex L) g ⟨h, le_rfl, by simp⟩ ?_).elim fun _ k => k.elim fun _ k => k
  rintro M M' a b c ⟨r, l, ih⟩
  have r' := r.step b c fun k => h₁.2 (a.trans k)
  refine ⟨r', b.le.trans l, ?_⟩
  have := System.zpFinite (hS.mono l)
  have hU := comap_clSub (S := S) b c fun w hw x hx => a (u w hw ⟨hx.1, l hx.2⟩)
  have d := dvd_groupDet_sub (p := p) (n := 1) ((card_eq_relIndex hU).trans (c.trans (pow_one p).symm))
    fun c => (parts (clSub M M' S) (T.Θ r t false S)).coeff c
  have := (PComplete.out : IsAdicComplete (Ideal.span {(p : A)}) A)
  have hp := Ideal.mem_span_singleton_self (p : A)
  have := isAdicComplete (Cl M.toSubgroup S) _ hp
  have s := sum_parts (clSub M M' S) _ (.id _) (.id _) 1 (adicCont_univChar _ _ hp) (by simp) (by simp) (T.Θ r t false S)
  simp only [RingHom.id_apply, MonoidHom.one_apply, mul_one] at s
  rw [← T.artin r r' z t b.le (hS.mono l) hR hU, s, pow_one] at d
  have := (map_dvd (push A (Cl.map l (subset_refl S))) d)
  rw [map_natCast, map_sub, map_pow, System.push_push_map l b.le] at this
  rw [← Subgroup.relIndex_mul_relIndex M'.toSubgroup M L b.le l, c, pow_mul']
  simpa using this.add (ih.trans (sub_dvd_pow_sub_pow _ _ p))

end Tower

end ArtinSoluble.Z
