import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {G X Y Z M M' A A' : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] [AddCommGroup A'] {p : ℕ} [Fact p.Prime]

instance instNonemptyOpenNormalSubgroup : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, by simp only [OpenSubgroup.toSubgroup_top]; infer_instance⟩⟩

section smooth
variable {N : OpenNormalSubgroup G} {f : G → X} {g : G → Y} {c : G → G → X} {e : G → G → Y} {a b a' b' : G}

theorem IsRightInvariantOneCochain.eq (h : IsRightInvariantOneCochain N f) (e : (a : G ⧸ N.toSubgroup) = b) : f a = f b := by
  simpa using (h a _ (QuotientGroup.eq.1 e)).symm
theorem IsRightInvariantTwoCochain.eq (h : IsRightInvariantTwoCochain N c) (e : (a : G ⧸ N.toSubgroup) = a') (e' : (b : G ⧸ N.toSubgroup) = b') :
    c a b = c a' b' := by rw [h.1.eq e, (h.2 a').eq e']
theorem rightInvariantOneCochain_of_quotient (h : ∀ a b : G, (a : G ⧸ N.toSubgroup) = b → f a = f b) : IsRightInvariantOneCochain N f :=
  fun a _ hj => h _ _ (QuotientGroup.mk_mul_of_mem a hj)
theorem rightInvariantTwoCochain_of_quotient (h : ∀ a a' b b' : G, (a : G ⧸ N.toSubgroup) = a' → (b : G ⧸ N.toSubgroup) = b' → c a b = c a' b') :
    IsRightInvariantTwoCochain N c := ⟨rightInvariantOneCochain_of_quotient fun _ _ e => funext fun _ => h _ _ _ _ e rfl, fun _ => rightInvariantOneCochain_of_quotient fun _ _ e => h _ _ _ _ rfl e⟩

theorem IsContinuousCochain1.ev (h : IsContinuousCochain1 f) : ∀ᶠ N : OpenNormalSubgroup G in atBot, IsRightInvariantOneCochain N f :=
  h.elim fun N h => (eventually_le_atBot N).mono fun _ l a j hj => h a j (l hj)
theorem IsContinuousCochain2.ev (h : IsContinuousCochain2 c) : ∀ᶠ N : OpenNormalSubgroup G in atBot, IsRightInvariantTwoCochain N c :=
  h.elim fun N h => (eventually_le_atBot N).mono fun _ l =>
    ⟨fun a j hj => h.1 a j (l hj), fun a b j hj => h.2 a b j (l hj)⟩

theorem IsContinuousCochain1.const (x : X) : IsContinuousCochain1 fun _ : G => x := ⟨Classical.arbitrary _, fun _ _ _ => rfl⟩
theorem IsContinuousCochain1.comp₂ (h : IsContinuousCochain1 f) (h' : IsContinuousCochain1 g) (F : X → Y → Z) : IsContinuousCochain1 fun a => F (f a) (g a) :=
  (h.ev.and h'.ev).exists.imp fun _ h => rightInvariantOneCochain_of_quotient fun _ _ e => by rw [h.1.eq e, h.2.eq e]
theorem IsContinuousCochain1.comp (h : IsContinuousCochain1 f) (F : X → Y) : IsContinuousCochain1 fun a => F (f a) := h.comp₂ h fun x _ => F x
theorem IsContinuousCochain2.comp₂ (h : IsContinuousCochain2 c) (h' : IsContinuousCochain2 e) (F : X → Y → Z) : IsContinuousCochain2 fun a b => F (c a b) (e a b) :=
  (h.ev.and h'.ev).exists.imp fun _ h => rightInvariantTwoCochain_of_quotient fun _ _ _ _ e e' => by rw [h.1.eq e e', h.2.eq e e']
theorem IsContinuousCochain2.comp (h : IsContinuousCochain2 c) (F : X → Y) : IsContinuousCochain2 fun a b => F (c a b) := h.comp₂ h fun x _ => F x
theorem IsContinuousCochain1.fst (h : IsContinuousCochain1 f) : IsContinuousCochain2 fun a _ => f a := h.imp fun _ h => rightInvariantTwoCochain_of_quotient fun _ _ _ _ e _ => h.eq e
theorem IsContinuousCochain1.snd (h : IsContinuousCochain1 f) : IsContinuousCochain2 fun _ b => f b := h.imp fun _ h => rightInvariantTwoCochain_of_quotient fun _ _ _ _ _ e => h.eq e
theorem IsContinuousCochain1.mul (h : IsContinuousCochain1 f) : IsContinuousCochain2 fun a b => f (a * b) :=
  h.imp fun _ h => rightInvariantTwoCochain_of_quotient fun _ _ _ _ e e' => h.eq (by simp only [QuotientGroup.mk_mul, e, e'])
theorem IsContinuousCochain2.apply (h : IsContinuousCochain2 c) (a : G) : IsContinuousCochain1 (c a) := h.imp fun _ h => h.2 a

theorem exists_rep (H : Subgroup G) (N : OpenNormalSubgroup G) :
    ∃ r : G → G, IsRightInvariantOneCochain N r ∧ (∀ a, r a ∈ H) ∧ ∀ a ∈ H, (r a : G ⧸ N.toSubgroup) = a :=
  ⟨fun a => (Function.invFun (fun x : H => ((x : G) : G ⧸ N.toSubgroup)) a : H), rightInvariantOneCochain_of_quotient fun a b e => by rw [e],
    fun _ => Subtype.prop _, fun a ha => Function.invFun_eq (f := fun x : H => ((x : G) : G ⧸ N.toSubgroup)) ⟨⟨a, ha⟩, rfl⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G]

theorem IsContinuousCochain1.isLocallyConstant (h : IsContinuousCochain1 f) : IsLocallyConstant f := by
  obtain ⟨N, h⟩ := h
  refine (IsLocallyConstant.iff_exists_open _).2 fun a =>
    ⟨(a⁻¹ * ·) ⁻¹' N, N.isOpen.preimage (by fun_prop), by simp, fun b hb => ?_⟩
  simpa using h a _ hb

theorem isContinuousCochain1_of_isLocallyConstant [TotallyDisconnectedSpace G] (h : IsLocallyConstant f) : IsContinuousCochain1 f := by
  have : ∀ᶠ j in nhds (1 : G), ∀ a ∈ Set.univ, f (a * j) = f a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    filter_upwards [(h.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, a),
      (h.comp_continuous continuous_snd).eventually_eq ((1 : G), a)] with z h1 h2
    simp_all
  obtain ⟨t, ht, ho, h1⟩ := eventually_nhds_iff.1 this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨N, fun a j hj => ht j (hN hj) a trivial⟩

theorem IsContinuousCochain2.finite (h : IsContinuousCochain2 c) : (Set.range fun x : G × G => c x.1 x.2).Finite := by
  obtain ⟨N, h⟩ := h
  refine (Set.finite_range fun x : (G ⧸ N.toSubgroup) × (G ⧸ N.toSubgroup) => c x.1.out x.2.out).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(x.1, x.2), h.eq (Quotient.out_eq _) (Quotient.out_eq _)⟩
end smooth

variable {ρ : G → M →+ M} {ρ' : G → M' →+ M'} {α : G → A →+ A} {H H' : Subgroup G} {h k u : G → M} {h' k' : G → M'}
  {c e : G → G → M} {B : M →+ M' →+ A} {ε : G →* ℤ_[p]ˣ} {J : Set G}

theorem IsContinuousCochain1.d1 (hu : IsContinuousCochain1 u) (hρ : IsContinuousCochain1 ρ) : IsContinuousCochain2 (d1 ρ u) :=
  ((hρ.fst.comp₂ hu.snd fun f x => f x).comp₂ hu.mul (· - ·)).comp₂ hu.fst (· + ·)
theorem IsContinuousCochain1.cup (a : IsContinuousCochain1 h) (b : IsContinuousCochain1 h') (B : M →+ M' →+ A) : IsContinuousCochain2 (cupOneOne B h h') :=
  a.fst.comp₂ (b.mul.comp₂ b.fst (· - ·)) fun x y => B x y

theorem IsAct.mono (h : IsAct ρ H) (l : H' ≤ H) : IsAct ρ H' := ⟨h.1, fun a ha b hb => h.2 a (l ha) b (l hb)⟩
theorem IsMod.mono (h : IsMod ρ H p) (l : H' ≤ H) : IsMod ρ H' p := ⟨h.1, h.2, h.3, h.4.mono l⟩
theorem IsDual.mono (h : IsDual ε H ρ ρ' B) (l : H' ≤ H) : IsDual ε H' ρ ρ' B :=
  ⟨h.1.mono l, h.2.mono l, h.3, h.4, fun g hg => h.5 g (l hg), h.6, h.7⟩
theorem IsDual.flip (h : IsDual ε H ρ ρ' B) : IsDual ε H ρ' ρ B.flip :=
  ⟨h.2, h.1, h.3, h.4, fun g hg x y => h.5 g hg y x, h.7, h.6⟩
theorem Z1.mono (z : Z1 ρ H h) (l : H' ≤ H) : Z1 ρ H' h := ⟨z.1, fun a ha b hb => z.2 a (l ha) b (l hb)⟩
theorem Z2.mono (z : Z2 ρ H c) (l : H' ≤ H) : Z2 ρ H' c := ⟨z.1, fun a ha b hb e he => z.2 a (l ha) b (l hb) e (l he)⟩
theorem OneCoboundary.mono (z : OneCoboundary ρ H h) (l : H' ≤ H) : OneCoboundary ρ H' h := z.imp fun _ z a ha => z a (l ha)
theorem IsContinuousCoboundary2.mono (z : IsContinuousCoboundary2 ρ H c) (l : H' ≤ H) : IsContinuousCoboundary2 ρ H' c := z.imp fun _ z => ⟨z.1, fun a ha b hb => z.2 a (l ha) b (l hb)⟩

theorem Z1.zero : Z1 ρ H 0 := ⟨.const _, by simp [IsOneCocycleOn]⟩
theorem Z1.sub (x : Z1 ρ H h) (y : Z1 ρ H k) : Z1 ρ H (h - k) :=
  ⟨x.1.comp₂ y.1 (· - ·), fun a ha b hb => by simp only [Pi.sub_apply, x.2 a ha b hb, y.2 a ha b hb, map_sub]; abel⟩
theorem Z1.neg (x : Z1 ρ H h) : Z1 ρ H (-h) := by simpa using Z1.zero.sub x
theorem Z1.add (x : Z1 ρ H h) (y : Z1 ρ H k) : Z1 ρ H (h + k) := by simpa using x.sub y.neg
theorem OneCoboundary.zero : OneCoboundary ρ H 0 := ⟨0, by simp⟩
theorem OneCoboundary.sub (x : OneCoboundary ρ H h) (y : OneCoboundary ρ H k) : OneCoboundary ρ H (h - k) := by
  obtain ⟨m, x⟩ := x; obtain ⟨n, y⟩ := y
  exact ⟨m - n, fun a ha => by simp only [Pi.sub_apply, x a ha, y a ha, map_sub]; abel⟩
theorem OneCoboundary.neg (x : OneCoboundary ρ H h) : OneCoboundary ρ H (-h) := by simpa using OneCoboundary.zero.sub x
theorem OneCoboundary.add (x : OneCoboundary ρ H h) (y : OneCoboundary ρ H k) : OneCoboundary ρ H (h + k) := by simpa using x.sub y.neg
theorem Z2.zero : Z2 ρ H 0 := ⟨(IsContinuousCochain1.const _).fst, by simp [IsTwoCocycleOn, d2]⟩
theorem Z2.sub (x : Z2 ρ H c) (y : Z2 ρ H e) : Z2 ρ H (c - e) :=
  ⟨x.1.comp₂ y.1 (· - ·), fun a ha b hb g hg => by
    have h1 := x.2 a ha b hb g hg; have h2 := y.2 a ha b hb g hg
    simp only [d2, Pi.sub_apply, map_sub] at *
    linear_combination (norm := abel) h1 - h2⟩
theorem Z2.neg (x : Z2 ρ H c) : Z2 ρ H (-c) := by simpa using Z2.zero.sub x
theorem Z2.add (x : Z2 ρ H c) (y : Z2 ρ H e) : Z2 ρ H (c + e) := by simpa using x.sub y.neg
theorem IsContinuousCoboundary2.zero : IsContinuousCoboundary2 ρ H 0 := ⟨0, .const _, by simp [d1]⟩
theorem IsContinuousCoboundary2.sub (x : IsContinuousCoboundary2 ρ H c) (y : IsContinuousCoboundary2 ρ H e) : IsContinuousCoboundary2 ρ H (c - e) := by
  obtain ⟨m, s, x⟩ := x; obtain ⟨n, t, y⟩ := y
  exact ⟨m - n, s.comp₂ t (· - ·), fun a ha b hb => by
    simp only [Pi.sub_apply, x a ha b hb, y a ha b hb, map_sub, d1]; abel⟩
theorem IsContinuousCoboundary2.neg (x : IsContinuousCoboundary2 ρ H c) : IsContinuousCoboundary2 ρ H (-c) := by simpa using IsContinuousCoboundary2.zero.sub x
theorem IsContinuousCoboundary2.add (x : IsContinuousCoboundary2 ρ H c) (y : IsContinuousCoboundary2 ρ H e) : IsContinuousCoboundary2 ρ H (c + e) := by simpa using x.sub y.neg
theorem IsContinuousCoboundary2.congr (x : IsContinuousCoboundary2 ρ H c) (h : ∀ a ∈ H, ∀ b ∈ H, e a b = c a b) : IsContinuousCoboundary2 ρ H e :=
  x.imp fun _ x => ⟨x.1, fun a ha b hb => (h a ha b hb).trans (x.2 a ha b hb)⟩

theorem Z2.map (x : Z2 ρ H c) (f : M →+ M') (hf : ∀ g ∈ H, ∀ m, f (ρ g m) = ρ' g (f m)) :
    Z2 ρ' H fun a b => f (c a b) :=
  ⟨x.1.comp f, fun a ha b hb g hg => by simpa [d2, hf a ha] using congrArg f (x.2 a ha b hb g hg)⟩
theorem IsContinuousCoboundary2.map (x : IsContinuousCoboundary2 ρ H c) (f : M →+ M') (hf : ∀ g ∈ H, ∀ m, f (ρ g m) = ρ' g (f m)) :
    IsContinuousCoboundary2 ρ' H fun a b => f (c a b) := by
  obtain ⟨u, s, x⟩ := x
  exact ⟨_, s.comp f, fun a ha b hb => by simp [d1, x a ha b hb, hf a ha]⟩

theorem z2_d1 (s : IsContinuousCochain1 ρ) (hρ : IsAct ρ H) (hu : IsContinuousCochain1 u) : Z2 ρ H (d1 ρ u) :=
  ⟨hu.d1 s, fun a ha b hb g _ => by simp only [d2, d1, map_add, map_sub, hρ.mul a ha b hb, mul_assoc]; abel⟩

theorem Z1.cup_eq (y : Z1 ρ' H h') {a b : G} (ha : a ∈ H) (hb : b ∈ H) : cupOneOne B h h' a b = B (h a) (ρ' a (h' b)) := by
  rw [cupOneOne, y.2 a ha b hb, add_sub_cancel_left]

theorem Z1.cup (x : Z1 ρ H h) (y : Z1 ρ' H h') (hB : ∀ g ∈ H, ∀ x y, B (ρ g x) (ρ' g y) = α g (B x y)) :
    Z2 α H (cupOneOne B h h') :=
  ⟨x.1.cup y.1 B, fun a ha b hb g hg => by
    simp only [d2, cupOneOne, mul_assoc, y.2 a ha _ (H.mul_mem hb hg), y.2 a ha b hb, x.2 a ha b hb, map_sub, ← hB a ha,
      map_add, AddMonoidHom.add_apply]
    abel⟩

theorem Z1.cup_flip (x : Z1 ρ H h) (y : Z1 ρ' H h') (hB : ∀ g ∈ H, ∀ x y, B (ρ g x) (ρ' g y) = α g (B x y)) :
    IsContinuousCoboundary2 α H (cupOneOne B.flip h' h + cupOneOne B h h') :=
  ⟨_, x.1.comp₂ y.1 fun x y => -B x y, fun a ha b hb => by
    simp only [Pi.add_apply, x.cup_eq ha hb, y.cup_eq ha hb, d1, y.2 a ha b hb, x.2 a ha b hb, map_neg, ← hB a ha,
      map_add, AddMonoidHom.add_apply, AddMonoidHom.flip_apply]
    abel⟩

theorem cup_add_left : cupOneOne B (h + k) h' = cupOneOne B h h' + cupOneOne B k h' := by
  ext a b; simp only [cupOneOne, Pi.add_apply, map_add, AddMonoidHom.add_apply]
theorem cup_add_right : cupOneOne B h (h' + k') = cupOneOne B h h' + cupOneOne B h k' := by
  ext a b; simp only [cupOneOne, Pi.add_apply, map_add, map_sub]; abel

theorem IsDual.equiv_inv (d : IsDual ε H ρ ρ' B) {y : M'} (hy : y ∈ H0 ρ' H) :
    ∀ g ∈ H, ∀ m, B.flip y (ρ g m) = tw ε A g (B.flip y m) := fun g hg m => by
  simpa [hy g hg] using d.equiv g hg m y
theorem IsDual.z2 (d : IsDual ε H ρ ρ' B) {y : M'} (hy : y ∈ H0 ρ' H) (x : Z2 ρ H c) :
    Z2 (tw ε A) H fun a b => B (c a b) y := x.map (B.flip y) (d.equiv_inv hy)

theorem _root_.ArtinSoluble.IsTorsionKilledByPow.prod (h : IsTorsionKilledByPow p A) (h' : IsTorsionKilledByPow p A') : IsTorsionKilledByPow p (A × A') :=
  (h.both h').imp fun _ h _ => Prod.ext (h.1 _) (h.2 _)
theorem _root_.ArtinSoluble.IsTorsionKilledByPow.of_injective (h : IsTorsionKilledByPow p A') (f : A →+ A') (hf : Function.Injective f) : IsTorsionKilledByPow p A :=
  h.imp fun _ h a => hf (by rw [map_nsmul, h, map_zero])
theorem _root_.ArtinSoluble.IsTorsionKilledByPow.of_surjective (h : IsTorsionKilledByPow p A) (f : A →+ A') (hf : Function.Surjective f) : IsTorsionKilledByPow p A' :=
  h.imp fun _ h => hf.forall.2 fun a => by rw [← map_nsmul, h, map_zero]
theorem _root_.ArtinSoluble.IsTorsionKilledByPow.sub (h : IsTorsionKilledByPow p A) (S : AddSubgroup A) : IsTorsionKilledByPow p S := h.of_injective S.subtype Subtype.val_injective
theorem _root_.ArtinSoluble.IsTorsionKilledByPow.finite (h : IsTorsionKilledByPow p A) [AddGroup.FG A] : Finite A :=
  h.elim fun n h => AddCommGroup.finite_of_fg_torsion A fun a =>
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p ^ n, NeZero.pos _, h a⟩
theorem _root_.ArtinSoluble.IsTorsionKilledByPow.finite_closure (h : IsTorsionKilledByPow p A) {s : Set A} (hs : s.Finite) : Finite (AddSubgroup.closure s) :=
  haveI := hs.to_subtype; (h.sub _).finite

namespace IsInv
variable {inv : InvMap G} (I : IsInv ε H inv) (t : IsTorsionKilledByPow p M)
include I t

theorem zero : inv M 0 = 0 := (I.eq_zero t Z2.zero).2 IsContinuousCoboundary2.zero

theorem add (x : Z2 (tw ε M) H c) (y : Z2 (tw ε M) H e) : inv M (c + e) = inv M c + inv M e := by
  have z : Z2 (tw ε (M × M)) H fun a b => (c a b, e a b) := ⟨x.1.comp₂ y.1 _, fun a ha b hb g hg => by
    have : ∀ m : M × M, tw ε _ a m = (tw ε _ a m.1, tw ε _ a m.2) := fun m =>
      Prod.ext (map_pmul (t.prod t) t (.fst M M) _ m) (map_pmul (t.prod t) t (.snd M M) _ m)
    rw [d2, this]
    exact Prod.ext (x.2 a ha b hb g hg) (y.2 a ha b hb g hg)⟩
  have := fun f => I.map (t.prod t) t f z
  exact (this (.fst M M + .snd M M)).trans (congrArg₂ (· + ·) (this (.fst M M)) (this (.snd M M))).symm

theorem eq_of_bd (x : Z2 (tw ε M) H c) (y : Z2 (tw ε M) H e) (b : IsContinuousCoboundary2 (tw ε M) H (c - e)) : inv M c = inv M e := by
  simpa [(I.eq_zero t (x.sub y)).2 b] using I.add t (x.sub y) y

theorem congr (x : Z2 (tw ε M) H c) (y : Z2 (tw ε M) H e) (h : ∀ a ∈ H, ∀ b ∈ H, c a b = e a b) : inv M c = inv M e :=
  I.eq_of_bd t x y (IsContinuousCoboundary2.zero.congr fun a ha b hb => sub_eq_zero.2 (h a ha b hb))

theorem mem (x : Z2 (tw ε M) H c) (S : AddSubgroup M) (h : ∀ a b, c a b ∈ S) : inv M c ∈ S := by
  have t' := t.of_surjective _ (QuotientAddGroup.mk'_surjective S)
  rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply, ← I.map t t' _ x, ← I.zero t']
  congr 1; ext a b; exact (QuotientAddGroup.eq_zero_iff _).2 (h a b)
end IsInv

def Kills (M : Type) [AddCommGroup M] (H : Subgroup G) (J : Set G) (N N' : Subgroup G) : Prop :=
  ∀ f : G → M, IsContinuousCochain1 f → (∀ a ∈ H ⊓ N, ∀ b ∈ H ⊓ N, f (a * b) = f a + f b) → (∀ j ∈ J, j ∈ H ⊓ N → f j = 0) →
    ∀ n ∈ H ⊓ N, n ∈ N' → f n = 0

theorem Kills.one {N N' : Subgroup G} (K : Kills M H J N N') (hρ : Triv ρ ↑(H ⊓ N)) (s : IsContinuousCochain1 u)
    (hl : ∀ j ∈ J, j ∈ H → u j = u 1) (h : ∀ a ∈ H, ∀ n ∈ H ⊓ N, d1 ρ u a n = d1 ρ u a 1) :
    IsRightInvariantOneCochainOn H ↑(H ⊓ N ⊓ N') u := by
  have key : ∀ a ∈ H, ∀ n ∈ H ⊓ N, u (a * n) = u a + ρ a (u n - u 1) := fun a ha n hn => by
    have := h a ha n hn
    simp only [d1, mul_one, map_sub] at this ⊢
    linear_combination (norm := abel) -this
  intro a ha n hn
  have : u n - u 1 = 0 := K (fun n => u n - u 1) (s.comp (· - u 1))
    (fun a ha b hb => by simp only [key a ha.1 b hb, hρ a ha]; abel) (fun j hj h => sub_eq_zero.2 (hl j hj h.1)) n hn.1 hn.2
  rw [key a ha n hn.1, this, map_zero, add_zero]

theorem Kills.two {N : OpenNormalSubgroup G} {N' : Subgroup G} (K : Kills M H J N.toSubgroup N') (m : IsMod ρ H p)
    (hρ : Triv ρ ↑(H ⊓ N.toSubgroup)) (hJ : ∀ g, ∀ j ∈ J, g * j * g⁻¹ ∈ J) (z : Z2 ρ H c) (hl : IsRightInvariantTwoCochainOn H (J ∩ H) c)
    (s : IsContinuousCochain1 u) (lu : IsRightInvariantOneCochainOn (H ⊓ N.toSubgroup) (J ∩ ↑(H ⊓ N.toSubgroup)) u)
    (hu : ∀ a ∈ H ⊓ N.toSubgroup, ∀ b ∈ H ⊓ N.toSubgroup, c a b = u b - u (a * b) + u a) :
    ∃ b, IsContinuousCochain1 b ∧ IsRightInvariantOneCochainOn H (J ∩ ↑(H ⊓ N.toSubgroup)) b ∧ IsRightInvariantTwoCochainOn H ↑(H ⊓ N.toSubgroup ⊓ N') (c - d1 ρ b) := by
  obtain ⟨r, rf, rH, re⟩ := exists_rep H N
  have cj : ∀ g ∈ H, ∀ n ∈ H ⊓ N.toSubgroup, g * n * g⁻¹ ∈ H ⊓ N.toSubgroup := fun g hg n hn =>
    ⟨H.mul_mem (H.mul_mem hg hn.1) (H.inv_mem hg), N.isNormal'.conj_mem _ hn.2 _⟩
  have hν : ∀ a ∈ H, a * (r a)⁻¹ ∈ H ⊓ N.toSubgroup := fun a ha => ⟨H.mul_mem ha (H.inv_mem (rH a)),
    (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).1 (by simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, re a ha, mul_inv_cancel])⟩
  have rl : ∀ n ∈ N.toSubgroup, ∀ a, r (n * a) = r a := fun n hn a =>
    rf.eq (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hn, one_mul])
  let b : G → M := fun a => u (a * (r a)⁻¹) - c (a * (r a)⁻¹) (r a) + u (r 1)
  have sb : IsContinuousCochain1 b := (s.ev.and (z.1.ev.and (IsContinuousCochain1.ev ⟨N, rf⟩))).exists.imp fun V h => rightInvariantOneCochain_of_quotient fun x y e => by
    have : ((x * (r y)⁻¹ : G) : G ⧸ V.toSubgroup) = (y * (r y)⁻¹ : G) := by simp only [QuotientGroup.mk_mul, e]
    simp only [b, h.2.2.eq e, h.1.eq this, h.2.1.1.eq this]
  have lb : IsRightInvariantOneCochainOn H (J ∩ ↑(H ⊓ N.toSubgroup)) b := fun a ha j hj => by
    have e : a * j * (r a)⁻¹ = a * (r a)⁻¹ * (r a * j * (r a)⁻¹) := by group
    have h1 := cj _ (rH a) j hj.2
    simp only [b, rf a j hj.2.2]
    rw [e, lu _ (hν a ha) _ ⟨hJ _ j hj.1, h1⟩, (hl _ (hν a ha).1 _ (rH a) _ ⟨hJ _ j hj.1, h1.1⟩).1]
  refine ⟨b, sb, lb, ?_⟩
  have ze := z.sub (z2_d1 m.sm m.act sb)
  have e0 : ∀ n ∈ H ⊓ N.toSubgroup, ∀ g ∈ H, (c - d1 ρ b) n g = 0 := fun n hn g hg => by
    have r1 : r n = r 1 := by simpa using rl n hn.2 1
    have h0 : r 1 ∈ H ⊓ N.toSubgroup := by simpa only [one_mul, inv_mem_iff] using hν 1 H.one_mem
    have h1 := z.2 n hn.1 _ (hν g hg).1 _ (rH g)
    have h2 := hu n hn _ (hν g hg)
    have h3 := hu _ (hν n hn.1) _ h0
    simp only [d2, hρ n hn, inv_mul_cancel_right, r1] at h1 h3
    simp only [Pi.sub_apply, d1, hρ n hn, b, rl n hn.2, r1, mul_assoc n g]
    linear_combination (norm := abel) h1 + h2 + h3
  have ej : ∀ g ∈ H, ∀ j ∈ J, j ∈ H ⊓ N.toSubgroup → (c - d1 ρ b) g j = (c - d1 ρ b) g 1 := fun g hg j hj h => by
    have h1 := (hl g hg 1 H.one_mem j ⟨hj, h.1⟩).2
    have h2 := lb 1 H.one_mem j ⟨hj, h⟩
    rw [one_mul] at h1 h2
    simp only [Pi.sub_apply, d1, h1, h2, lb g hg j ⟨hj, h⟩, mul_one]
  generalize c - d1 ρ b = e at ze e0 ej
  have e1 : ∀ g ∈ H, ∀ x ∈ H, ∀ n ∈ H ⊓ N.toSubgroup, e (g * n) x = e g x := fun g hg x hx n hn => by
    have h := cj g hg n hn
    have := ze.2 _ h.1 g hg x hx
    rw [d2, hρ _ h, e0 _ h g hg, e0 _ h _ (H.mul_mem hg hx), inv_mul_cancel_right] at this
    linear_combination (norm := abel) -this
  have e2 : ∀ g ∈ H, ∀ n ∈ H ⊓ N.toSubgroup, ∀ x ∈ H ⊓ N.toSubgroup, e g (n * x) = e g n + e g x := fun g hg n hn x hx => by
    have := ze.2 g hg n hn.1 x hx.1
    rw [d2, e0 n hn x hx.1, map_zero, e1 g hg x hx.1 n hn] at this
    linear_combination (norm := abel) this
  have e3 := fun g hg => K (e g) (ze.1.apply g) (e2 g hg) fun j hj h => by
    rw [ej g hg j hj h]; simpa using e2 g hg 1 (one_mem _) 1 (one_mem _)
  refine fun g hg x hx n hn => ⟨e1 g hg x hx n hn.1, ?_⟩
  have := ze.2 g hg x hx n hn.1.1
  rw [d2, e3 x hx n hn.1 hn.2, e3 _ (H.mul_mem hg hx) n hn.1 hn.2, map_zero] at this
  linear_combination (norm := abel) this

end ArtinSoluble.PoitouTate₃
