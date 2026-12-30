import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Approximation
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {p : ℕ} [Fact p.Prime] {X Y Z M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {H : Subgroup (𝔾 p)} {U U' : Idx p → Subgroup GQ} {J : Set (𝔾 p)} {JJ : Idx p → Set GQ}

structure ApproximatesOneCochain (U : Idx p → Subgroup GQ) (f : 𝔾 p → X) (F : Idx p → GQ → X) : Prop where
  sm : IsContinuousCochain1 f
  ev : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCochain1 (F i) ∧ ∀ x ∈ U i, F i x = f (sec i x)
structure ApproximatesTwoCochain (U : Idx p → Subgroup GQ) (c : 𝔾 p → 𝔾 p → X) (C : Idx p → GQ → GQ → X) : Prop where
  sm : IsContinuousCochain2 c
  ev : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCochain2 (C i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, C i x y = c (sec i x) (sec i y)

def CurriedApproximationFilter (p : ℕ) : Filter (LimitOpenNormalSubgroup p × Idx p) := atBot.curry (ApproximationUltrafilter p)
def Approximates₂ (U : Idx p → Subgroup GQ) (j : LimitOpenNormalSubgroup p × Idx p) (a : 𝔾 p) (x : GQ) : Prop := x ∈ U j.2 ∧ Near j.1 j.2 a x
theorem Approximates₂.mul {j a b x y} (r : Approximates₂ U j a x) (s : Approximates₂ U j b y) : Approximates₂ U j (a * b) (x * y) := ⟨mul_mem r.1 s.1, r.2.mul s.2⟩

theorem eventually_approximationUltrafilter_of_snd {P : Idx p → Prop} (h : ∀ᶠ j in CurriedApproximationFilter p, P j.2) : ∀ᶠ i in ApproximationUltrafilter p, P i :=
  (eventually_curry_iff.1 h).exists.elim fun _ h => h

theorem Sub.all (h : Sub J JJ) : ∀ᶠ j in CurriedApproximationFilter p, ∀ {P : 𝔾 p → Prop} {Q : GQ → Prop},
    (∀ a x, x ∈ JJ j.2 ∧ Near j.1 j.2 a x → (P a ↔ Q x)) → ((∀ a ∈ J, P a) ↔ ∀ x ∈ JJ j.2, Q x) :=
  eventually_curry_iff.2 <| .of_forall fun N => (h N).mono fun _ h _ _ e =>
    ⟨fun k x hx => (h.2 x hx).elim fun a r => (e a x ⟨hx, r.2⟩).1 (k a r.1),
      fun k a ha => (h.1 a ha).elim fun x r => (e a x r).2 (k x r.1)⟩

abbrev ApproximatesSubgroup (H : Subgroup (𝔾 p)) (U : Idx p → Subgroup GQ) : Prop := Sub (H : Set (𝔾 p)) fun i => U i

theorem Sub.eventually_forall_mem_iff_of_approximates (h : ApproximatesSubgroup H U) : ∀ᶠ j in CurriedApproximationFilter p, ∀ {P : 𝔾 p → Prop} {Q : GQ → Prop},
    (∀ a x, Approximates₂ U j a x → (P a ↔ Q x)) → ((∀ a ∈ H, P a) ↔ ∀ x ∈ U j.2, Q x) := by
  filter_upwards [Sub.all h] with j h P Q e
  exact h e

section
variable {f : 𝔾 p → X} {F : Idx p → GQ → X} {g : 𝔾 p → Y} {G : Idx p → GQ → Y}
  {c : 𝔾 p → 𝔾 p → X} {C : Idx p → GQ → GQ → X} {e : 𝔾 p → 𝔾 p → Y} {E : Idx p → GQ → GQ → Y}

theorem IsContinuousCochain1.app (s : IsContinuousCochain1 f) : ApproximatesOneCochain U f fun i x => f (sec i x) := ⟨s, .of_forall fun i => ⟨(isContinuousCochain1_sec i).comp f, fun _ _ => rfl⟩⟩
theorem IsContinuousCochain2.app (s : IsContinuousCochain2 c) : ApproximatesTwoCochain U c fun i x y => c (sec i x) (sec i y) :=
  ⟨s, .of_forall fun i => ⟨(isContinuousCochain1_sec i).fst.comp₂ (isContinuousCochain1_sec i).snd c, fun _ _ _ _ => rfl⟩⟩

theorem ApproximatesOneCochain.rl (h : ApproximatesOneCochain U f F) : ∀ᶠ j in CurriedApproximationFilter p, IsContinuousCochain1 (F j.2) ∧ ∀ {a x}, Approximates₂ U j a x → f a = F j.2 x :=
  eventually_curry_iff.2 <| h.sm.ev.mono fun _ n => h.ev.mono fun _ h => ⟨h.1, fun r => (n.eq r.2.2).trans (h.2 _ r.1).symm⟩
theorem ApproximatesTwoCochain.rl (h : ApproximatesTwoCochain U c C) :
    ∀ᶠ j in CurriedApproximationFilter p, IsContinuousCochain2 (C j.2) ∧ ∀ {a x b y}, Approximates₂ U j a x → Approximates₂ U j b y → c a b = C j.2 x y :=
  eventually_curry_iff.2 <| h.sm.ev.mono fun _ n => h.ev.mono fun _ h =>
    ⟨h.1, fun r s => (n.eq r.2.2 s.2.2).trans (h.2 _ r.1 _ s.1).symm⟩

theorem ApproximatesOneCochain.inf (h : ApproximatesOneCochain U f F) : ApproximatesOneCochain (fun i => U' i ⊓ U i) f F := ⟨h.1, h.2.mono fun _ h => ⟨h.1, fun x hx => h.2 x hx.2⟩⟩
theorem ApproximatesTwoCochain.inf (h : ApproximatesTwoCochain U c C) : ApproximatesTwoCochain (fun i => U' i ⊓ U i) c C :=
  ⟨h.1, h.2.mono fun _ h => ⟨h.1, fun x hx y hy => h.2 x hx.2 y hy.2⟩⟩
theorem ApproximatesOneCochain.comp₂ (h : ApproximatesOneCochain U f F) (k : ApproximatesOneCochain U g G) (Φ : X → Y → Z) :
    ApproximatesOneCochain U (fun a => Φ (f a) (g a)) fun i x => Φ (F i x) (G i x) :=
  ⟨h.1.comp₂ k.1 Φ, by filter_upwards [h.2, k.2] with i h k using ⟨h.1.comp₂ k.1 Φ, fun x hx => by rw [h.2 x hx, k.2 x hx]⟩⟩
theorem ApproximatesTwoCochain.comp₂ (h : ApproximatesTwoCochain U c C) (k : ApproximatesTwoCochain U e E) (Φ : X → Y → Z) :
    ApproximatesTwoCochain U (fun a b => Φ (c a b) (e a b)) fun i x y => Φ (C i x y) (E i x y) :=
  ⟨h.1.comp₂ k.1 Φ, by
    filter_upwards [h.2, k.2] with i h k using ⟨h.1.comp₂ k.1 Φ, fun x hx y hy => by rw [h.2 x hx y hy, k.2 x hx y hy]⟩⟩
theorem ApproximatesTwoCochain.comp (h : ApproximatesTwoCochain U c C) (Φ : X → Y) : ApproximatesTwoCochain U (fun a b => Φ (c a b)) fun i x y => Φ (C i x y) :=
  h.comp₂ h fun x _ => Φ x
theorem ApproximatesOneCochain.fst (h : ApproximatesOneCochain U f F) : ApproximatesTwoCochain U (fun a _ => f a) fun i x _ => F i x :=
  ⟨h.1.fst, h.2.mono fun _ h => ⟨h.1.fst, fun x hx _ _ => h.2 x hx⟩⟩
theorem ApproximatesOneCochain.snd (h : ApproximatesOneCochain U f F) : ApproximatesTwoCochain U (fun _ a => f a) fun i _ x => F i x :=
  ⟨h.1.snd, h.2.mono fun _ h => ⟨h.1.snd, fun _ _ x hx => h.2 x hx⟩⟩
theorem ApproximatesOneCochain.mul (h : ApproximatesOneCochain U f F) : ApproximatesTwoCochain U (fun a b => f (a * b)) fun i x y => F i (x * y) := by
  refine ⟨h.1.mul, ?_⟩
  obtain ⟨N, n⟩ := h.1
  filter_upwards [h.2, eventually_AF_fst_le N] with i h l
  exact ⟨h.1.mul, fun x hx y hy => (h.2 _ (mul_mem hx hy)).trans (n.eq (Near.mul (N := N) ⟨l, rfl⟩ ⟨l, rfl⟩).2).symm⟩

theorem ev_rep (U : Idx p → Subgroup GQ) (N : LimitOpenNormalSubgroup p) :
    ∀ᶠ i in ApproximationUltrafilter p, ∃ r : 𝔾 p ⧸ N.toSubgroup → GQ, ∀ x ∈ U i, ∃ n ∈ U i ⊓ fld N.toSubgroup i, r (sec i x) = x * n := by
  filter_upwards [eventually_AF_fst_le N] with i l
  let s := fun x : U i => (sec i x : 𝔾 p ⧸ N.toSubgroup)
  exact ⟨fun b => (Function.invFun s b : U i), fun x hx => ⟨x⁻¹ * (Function.invFun s (sec i x) : U i),
    ⟨(U i).mul_mem (inv_mem hx) (Subtype.prop _),
      Near.diff (N := N) ⟨l, rfl⟩ ⟨l, (Function.invFun_eq (f := s) ⟨⟨x, hx⟩, rfl⟩).symm⟩⟩, (mul_inv_cancel_left _ _).symm⟩⟩

theorem exists_approximatesOneCochain [Finite X] (N : LimitOpenNormalSubgroup p) (h : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCochain1 (F i) ∧ IsRightInvariantOneCochainOn (U i) ↑(U i ⊓ fld N.toSubgroup i) (F i)) :
    ∃ f, ApproximatesOneCochain U f F := by
  have : ∀ᶠ i in ApproximationUltrafilter p, ∃ T : 𝔾 p ⧸ N.toSubgroup → X, IsContinuousCochain1 (F i) ∧ ∀ x ∈ U i, F i x = T (sec i x) := by
    filter_upwards [h, ev_rep U N] with i h ⟨r, hr⟩
    refine ⟨fun b => F i (r b), h.1, fun x hx => ?_⟩
    obtain ⟨n, hn, e⟩ := hr x hx
    simp only [e, h.2 x hx n hn]
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 this
  exact ⟨fun a => T a, ⟨N, rightInvariantOneCochain_of_quotient fun _ _ e => by rw [e]⟩, hT⟩

theorem exists_approximatesTwoCochain [Finite X] (N : LimitOpenNormalSubgroup p) (h : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCochain2 (C i) ∧ IsRightInvariantTwoCochainOn (U i) ↑(U i ⊓ fld N.toSubgroup i) (C i)) :
    ∃ c, ApproximatesTwoCochain U c C := by
  have : ∀ᶠ i in ApproximationUltrafilter p, ∃ T : 𝔾 p ⧸ N.toSubgroup → 𝔾 p ⧸ N.toSubgroup → X,
      IsContinuousCochain2 (C i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, C i x y = T (sec i x) (sec i y) := by
    filter_upwards [h, ev_rep U N] with i h ⟨r, hr⟩
    refine ⟨fun a b => C i (r a) (r b), h.1, fun x hx y hy => ?_⟩
    obtain ⟨n, hn, e⟩ := hr x hx
    obtain ⟨n', hn', e'⟩ := hr y hy
    simp only [e, e', (h.2 x hx y hy n hn).1, (h.2 _ ((U i).mul_mem hx hn.1) y hy n' hn').2]
  obtain ⟨T, hT⟩ := Ultrafilter.eventually_exists_iff.1 this
  exact ⟨fun a b => T a b, ⟨N, rightInvariantTwoCochain_of_quotient fun _ _ _ _ e e' => by rw [e, e']⟩, hT⟩

theorem tr_of {P : Prop} {Q : Idx p → Prop} (h : ∀ᶠ j in CurriedApproximationFilter p, P ↔ Q j.2) : P ↔ ∀ᶠ i in ApproximationUltrafilter p, Q i :=
  eventually_const.symm.trans (eventually_congr (eventually_approximationUltrafilter_of_snd (P := fun i => P ↔ Q i) h))

theorem tr_all (s : Sub J JJ) (l : ∀ i, JJ i ⊆ U i) (a : ApproximatesOneCochain U f F) (P : X → Prop) :
    (∀ j ∈ J, P (f j)) ↔ ∀ᶠ i in ApproximationUltrafilter p, ∀ j ∈ JJ i, P (F i j) := tr_of <| by
  filter_upwards [s.all, a.rl] with j s a
  exact s fun _ _ r => by rw [a.2 ⟨l _ r.1, r.2⟩]

theorem rightInvariantOneCochainOn_iff_eventually (t : ApproximatesSubgroup H U) (s : Sub J JJ) (l : ∀ i, JJ i ⊆ U i) (a : ApproximatesOneCochain U f F) :
    IsRightInvariantOneCochainOn H J f ↔ ∀ᶠ i in ApproximationUltrafilter p, IsRightInvariantOneCochainOn (U i) (JJ i) (F i) := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, s.all, a.rl] with j t s a
  exact t fun _ _ q => s fun _ _ r => by rw [a.2 q, a.2 (q.mul ⟨l _ r.1, r.2⟩)]

theorem rightInvariantTwoCochainOn_iff_eventually (t : ApproximatesSubgroup H U) (s : Sub J JJ) (l : ∀ i, JJ i ⊆ U i) (a : ApproximatesTwoCochain U c C) :
    IsRightInvariantTwoCochainOn H J c ↔ ∀ᶠ i in ApproximationUltrafilter p, IsRightInvariantTwoCochainOn (U i) (JJ i) (C i) := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, s.all, a.rl] with j t s a
  exact t fun _ _ q => t fun _ _ q' => s fun _ _ r => by
    rw [a.2 q q', a.2 (q.mul ⟨l _ r.1, r.2⟩) q', a.2 q (q'.mul ⟨l _ r.1, r.2⟩)]

theorem tr_eq2 {e : 𝔾 p → 𝔾 p → X} {E} (t : ApproximatesSubgroup H U) (a : ApproximatesTwoCochain U c C) (b : ApproximatesTwoCochain U e E) :
    (∀ x ∈ H, ∀ y ∈ H, c x y = e x y) ↔ ∀ᶠ i in ApproximationUltrafilter p, ∀ x ∈ U i, ∀ y ∈ U i, C i x y = E i x y := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, a.rl, b.rl] with j t a b
  exact t fun _ _ q => t fun _ _ q' => by rw [a.2 q q', b.2 q q']
end

variable {ρ : 𝔾 p → M →+ M} {R : Idx p → GQ → M →+ M} {ρ' : 𝔾 p → M' →+ M'} {f : 𝔾 p → M} {F : Idx p → GQ → M}
  {f' : 𝔾 p → M'} {F' : Idx p → GQ → M'} {c : 𝔾 p → 𝔾 p → M} {C : Idx p → GQ → GQ → M} {B : M →+ M' →+ A}

theorem ApproximatesOneCochain.d1 (a : ApproximatesOneCochain U f F) (r : ApproximatesOneCochain U ρ R) : ApproximatesTwoCochain U (d1 ρ f) fun i => d1 (R i) (F i) :=
  ((r.fst.comp₂ a.snd fun f x => f x).comp₂ a.mul (· - ·)).comp₂ a.fst (· + ·)
theorem ApproximatesOneCochain.cup (a : ApproximatesOneCochain U f F) (b : ApproximatesOneCochain U f' F') (B : M →+ M' →+ A) :
    ApproximatesTwoCochain U (cupOneOne B f f') fun i => cupOneOne B (F i) (F' i) := a.fst.comp₂ (b.mul.comp₂ b.fst (· - ·)) fun x y => B x y

def epsL (p : ℕ) [Fact p.Prime] : 𝔾 p →* ℤ_[p]ˣ := (eps p).toMonoidHom

theorem lc_tw : IsLocallyConstant (tw (ratCyclotomicCharacter p) A) :=
  ((Qb.isLocallyConstant_toZModPow (p := p) _).comp fun x => x.val • AddMonoidHom.id A).comp_continuous
    (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb))
theorem isContinuousCochain1_twist : IsContinuousCochain1 (tw (epsL p) A) := isContinuousCochain1_of_isLocallyConstant ((lc_tw (p := p)).comp_continuous (toAbsoluteGalois p).continuous)

theorem app_tw : ApproximatesOneCochain U (tw (epsL p) A) fun _ => tw (ratCyclotomicCharacter p) A := by
  refine ⟨isContinuousCochain1_twist, (ev_sec (F := fun _ => tw (ratCyclotomicCharacter p) A) isContinuousCochain1_twist fun s => ?_).mono fun i h =>
    ⟨isContinuousCochain1_of_isLocallyConstant lc_tw, fun x _ => h x⟩⟩
  have := eventually_apply_ultralimit (lc_tw (p := p) (A := A)) s
  rwa [← toAbsGaloisRat_ofSeq (p := p)] at this

section
variable (t : ApproximatesSubgroup H U) (r : ApproximatesOneCochain U ρ R)
include t r

theorem tr_z1 (a : ApproximatesOneCochain U f F) : Z1 ρ H f ↔ ∀ᶠ i in ApproximationUltrafilter p, Z1 (R i) (U i) (F i) := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl, a.rl] with j t r b
  have : IsOneCocycleOn ρ H f ↔ IsOneCocycleOn (R j.2) (U j.2) (F j.2) := t fun _ _ x => t fun _ _ y => by rw [b.2 x, b.2 y, b.2 (x.mul y), r.2 x]
  exact ⟨fun z => ⟨b.1, this.1 z.2⟩, fun z => ⟨a.1, this.2 z.2⟩⟩

theorem tr_z2 (a : ApproximatesTwoCochain U c C) : Z2 ρ H c ↔ ∀ᶠ i in ApproximationUltrafilter p, Z2 (R i) (U i) (C i) := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl, a.rl] with j t r b
  have : IsTwoCocycleOn ρ H c ↔ IsTwoCocycleOn (R j.2) (U j.2) (C j.2) := t fun _ _ x => t fun _ _ y => t fun _ _ z => by
    rw [d2, d2, b.2 x y, b.2 y z, b.2 (x.mul y) z, b.2 x (y.mul z), r.2 x]
  exact ⟨fun z => ⟨b.1, this.1 z.2⟩, fun z => ⟨a.1, this.2 z.2⟩⟩

theorem oneCoboundary_iff_eventually (a : ApproximatesOneCochain U f F) : OneCoboundary ρ H f ↔ ∀ᶠ i in ApproximationUltrafilter p, OneCoboundary (R i) (U i) (F i) := tr_of <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl, a.rl] with j t r b
  exact exists_congr fun m => t fun _ _ x => by rw [b.2 x, r.2 x]

theorem ev_H0 : ∀ᶠ i in ApproximationUltrafilter p, H0 (R i) (U i) = H0 ρ H := eventually_approximationUltrafilter_of_snd <| by
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl] with j t r
  exact Set.ext fun m => Iff.symm <| t fun _ _ x => by rw [r.2 x]

theorem ev_bd2 (a : ApproximatesTwoCochain U c C) (b : IsContinuousCoboundary2 ρ H c) : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCoboundary2 (R i) (U i) (C i) := by
  obtain ⟨u, s, h⟩ := b
  exact ((tr_eq2 t a (s.app.d1 r)).1 h).mono fun i h => ⟨_, (isContinuousCochain1_sec i).comp u, h⟩

theorem ev_isMod (m : IsMod ρ H p) : ∀ᶠ i in ApproximationUltrafilter p, IsMod (R i) (U i) p := eventually_approximationUltrafilter_of_snd <| by
  have : ∀ᶠ j in CurriedApproximationFilter p, Approximates₂ U j 1 1 := eventually_curry_iff.2 <| .of_forall fun N => (eventually_AF_fst_le N).mono fun _ l => ⟨one_mem _, .one l⟩
  filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl, this] with j t r o
  refine ⟨m.1, m.2, r.1, r.2 o ▸ m.act.one, Iff.mp ?_ m.act.mul⟩
  exact t fun _ _ x => t fun _ _ y => by rw [r.2 x, r.2 y, r.2 (x.mul y)]
end

theorem ev_isDual {R'} (t : ApproximatesSubgroup H U) (r : ApproximatesOneCochain U ρ R) (r' : ApproximatesOneCochain U ρ' R') (d : IsDual (epsL p) H ρ ρ' B) :
    ∀ᶠ i in ApproximationUltrafilter p, IsDual (ratCyclotomicCharacter p) (U i) (R i) (R' i) B := by
  have : ∀ᶠ i in ApproximationUltrafilter p, ∀ g ∈ U i, ∀ x y, B (R i g x) (R' i g y) = tw (ratCyclotomicCharacter p) A g (B x y) := eventually_approximationUltrafilter_of_snd <| by
    filter_upwards [Sub.eventually_forall_mem_iff_of_approximates t, r.rl, r'.rl, (app_tw (U := U) (A := A)).rl] with j t r r' w
    exact Iff.mp (t fun _ _ x => by rw [r.2 x, r'.2 x, w.2 x]) d.equiv
  filter_upwards [ev_isMod t r d.1, ev_isMod t r' d.2, this] with i a b c using ⟨a, b, d.3, d.4, c, d.6, d.7⟩

theorem ApproximatesOneCochain.triv (r : ApproximatesOneCochain U ρ R) (h1 : ∀ m, ρ 1 m = m) :
    ∀ᶠ N : LimitOpenNormalSubgroup p in atBot, ∀ᶠ i in ApproximationUltrafilter p, Triv (R i) ↑(U i ⊓ fld N.toSubgroup i) := by
  filter_upwards [r.1.ev] with N n
  filter_upwards [r.2, eventually_AF_fst_le N] with i h l x hx m
  rw [h.2 x hx.1, ← n.eq (Near.of_mem l hx.2).2, h1]

def Bdd (U : Idx p → Subgroup GQ) (JJ : Idx p → Set GQ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Finite M], IsTorsionKilledByPow p M → ∃ᶠ N : LimitOpenNormalSubgroup p in atBot, ∃ N' ≤ N,
    ∀ᶠ i in ApproximationUltrafilter p, Kills M (U i) (JJ i) (fld N.toSubgroup i) (fld N'.toSubgroup i)

theorem Bdd.lev (b : Bdd U JJ) (m : IsMod ρ H p) (r : ApproximatesOneCochain U ρ R) (a : ApproximatesTwoCochain U c C) :
    ∃ N : LimitOpenNormalSubgroup p, ∀ᶠ i in ApproximationUltrafilter p, ∀ u, IsContinuousCochain1 u → (∀ j ∈ JJ i, u j = u 1) → (∀ x ∈ U i, ∀ y ∈ U i, C i x y = d1 (R i) u x y) →
      IsRightInvariantOneCochainOn (U i) ↑(U i ⊓ fld N.toSubgroup i) u := by
  have := m.1
  obtain ⟨N, ⟨N', l, k⟩, tr, n⟩ := ((b M m.2).and_eventually ((r.triv m.act.one).and a.1.ev)).exists
  refine ⟨N', ?_⟩
  filter_upwards [k, tr, a.2, eventually_AF_fst_le N] with i k tr a l' u s hl h x hx y hy
  refine k.one tr s (fun j hj _ => hl j hj) (fun x hx y hy => ?_) x hx y ⟨⟨hy.1, fld_mono l i hy.2⟩, hy.2⟩
  rw [← h x hx y hy.1, ← h x hx 1 (one_mem _), a.2 x hx y hy.1, a.2 x hx 1 (one_mem _)]
  exact n.eq rfl ((Near.of_mem l' hy.2).2.symm.trans (Near.one l').2)

theorem Bdd.up (b : Bdd U JJ) (m : IsMod ρ H p) (r : ApproximatesOneCochain U ρ R) (a : ApproximatesTwoCochain U c C)
    (h : ∀ᶠ i in ApproximationUltrafilter p, IsContinuousCochain1 (F i) ∧ IsRightInvariantOneCochainOn (U i) (JJ i) (F i) ∧ ∀ x ∈ U i, ∀ y ∈ U i, C i x y = d1 (R i) (F i) x y) :
    ∃ f, ApproximatesOneCochain U f F := by
  obtain ⟨N, k⟩ := b.lev m r a
  have := m.1
  refine exists_approximatesOneCochain N ?_
  filter_upwards [k, h] with i k h using ⟨h.1, k _ h.1 (fun j hj => by simpa using h.2.1 1 (one_mem _) j hj) h.2.2⟩

theorem Z1.map_one {G : Type} [Group G] [TopologicalSpace G] {ρ : G → M →+ M} {H h} (z : Z1 ρ H h) (a : IsAct ρ H) :
    h 1 = 0 := by simpa [a.one] using z.2 1 H.one_mem 1 H.one_mem

theorem Bdd.lev_z1 (b : Bdd U JJ) (t : ApproximatesSubgroup H U) (m : IsMod ρ H p) (r : ApproximatesOneCochain U ρ R) :
    ∃ N : LimitOpenNormalSubgroup p, ∀ᶠ i in ApproximationUltrafilter p, ∀ u, Z1 (R i) (U i) u → (∀ j ∈ JJ i, u j = 0) → IsRightInvariantOneCochainOn (U i) ↑(U i ⊓ fld N.toSubgroup i) u := by
  refine (b.lev m r (IsContinuousCochain1.const 0).fst.app).imp fun N k => ?_
  filter_upwards [k, ev_isMod t r m] with i k m u z h
  exact k u z.1 (by rwa [z.map_one m.act]) fun x hx y hy => by rw [d1, z.2 x hx y hy]; abel

theorem Bdd.up_z1 (b : Bdd U JJ) (t : ApproximatesSubgroup H U) (m : IsMod ρ H p) (r : ApproximatesOneCochain U ρ R)
    (z : ∀ᶠ i in ApproximationUltrafilter p, Z1 (R i) (U i) (F i)) (h : ∀ᶠ i in ApproximationUltrafilter p, ∀ j ∈ JJ i, F i j = 0) : ∃ f, ApproximatesOneCochain U f F := by
  obtain ⟨N, k⟩ := b.lev_z1 t m r
  have := m.1
  refine exists_approximatesOneCochain N ?_
  filter_upwards [k, z, h] with i k z h using ⟨z.1, k _ z h⟩

theorem Bdd.lev_limit (b : Bdd U JJ) (t : ApproximatesSubgroup H U) (s : Sub J JJ) (l : ∀ i, JJ i ⊆ U i) (m : IsMod ρ H p) :
    ∃ N : LimitOpenNormalSubgroup p, ∀ h, Z1 ρ H h → (∀ j ∈ J, h j = 0) → IsRightInvariantOneCochainOn H ↑(H ⊓ N.toSubgroup) h := by
  refine (b.lev_z1 t m m.sm.app).imp fun N k h z h0 => ?_
  refine (rightInvariantOneCochainOn_iff_eventually t (Sub.inter t N.toOpenSubgroup) (fun _ _ h => h.1) z.1.app).2 ?_
  filter_upwards [k, (tr_z1 t m.sm.app z.1.app).1 z, (tr_all s l z.1.app (· = 0)).1 h0] with i k z h using k _ z h

end ArtinSoluble.PoitouTate₃
