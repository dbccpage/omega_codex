import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GlobalDuality
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open DiscreteCohomology (SmoothOn SmoothOn₂)
variable {R R' X Y Z M M' A : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup A]

section
variable {G : Type} [Group G] [TopologicalSpace G] {K H H' : Subgroup G}

def E1 (H : Subgroup G) (h : K → X) (f : G → X) : Prop := IsContinuousCochain1 f ∧ ∀ a : K, (a : G) ∈ H → f a = h a
def E2 (H : Subgroup G) (c : K → K → X) (f : G → G → X) : Prop := IsContinuousCochain2 f ∧ ∀ a b : K, (a : G) ∈ H → (b : G) ∈ H → f a b = c a b
def ExtendsAction (ρ : Representation R K M) (σ : G → M →+ M) : Prop := ∀ (g : K) m, σ g m = ρ g m

open Classical in
def amb (ρ : Representation R K M) (g : G) : M →+ M := if h : g ∈ K then (ρ ⟨g, h⟩).toAddMonoidHom else 0
theorem ag_self_amb (ρ : Representation R K M) : ExtendsAction ρ (amb ρ) := fun g m => by simp [amb]

section
variable {h : K → X} {f : G → X} {k : K → Y} {g : G → Y} {c : K → K → X} {C : G → G → X} {d : K → K → Y} {D : G → G → Y}
theorem IsContinuousCochain1.e1 (s : IsContinuousCochain1 f) : E1 H (fun a : K => f a) f := ⟨s, fun _ _ => rfl⟩
theorem IsContinuousCochain2.e2 (s : IsContinuousCochain2 C) : E2 H (fun a b : K => C a b) C := ⟨s, fun _ _ _ _ => rfl⟩
theorem E1.res (e : E1 ⊤ h f) : E1 H h f := ⟨e.1, fun a _ => e.2 a trivial⟩
theorem E2.res (e : E2 ⊤ c C) : E2 H c C := ⟨e.1, fun a b _ _ => e.2 a b trivial trivial⟩
theorem E1.comp₂ (e : E1 H h f) (e' : E1 H k g) (F : X → Y → Z) : E1 H (fun a => F (h a) (k a)) fun a => F (f a) (g a) :=
  ⟨e.1.comp₂ e'.1 F, fun a ha => congrArg₂ F (e.2 a ha) (e'.2 a ha)⟩
theorem E2.comp₂ (e : E2 H c C) (e' : E2 H d D) (F : X → Y → Z) : E2 H (fun a b => F (c a b) (d a b)) fun a b => F (C a b) (D a b) :=
  ⟨e.1.comp₂ e'.1 F, fun a b ha hb => congrArg₂ F (e.2 a b ha hb) (e'.2 a b ha hb)⟩
theorem E2.comp (e : E2 H c C) (F : X → Y) : E2 H (fun a b => F (c a b)) fun a b => F (C a b) := e.comp₂ e fun x _ => F x

theorem exists_retr (H K : Subgroup G) (N : OpenNormalSubgroup G) :
    ∃ r : G → K, IsContinuousCochain1 r ∧ ∀ a : K, (a : G) ∈ H → ∃ u : K, (u : G) ∈ H ∧ (u : G) ∈ N ∧ r a = a * u := by
  obtain ⟨r, rf, rH, re⟩ := exists_rep (H ⊓ K) N
  exact ⟨fun a => ⟨r a, (rH a).2⟩, ⟨N, fun a j h => Subtype.ext (rf a j h)⟩, fun a ha => ⟨a⁻¹ * ⟨r a, (rH a).2⟩,
    H.mul_mem (H.inv_mem ha) (rH a).1, QuotientGroup.eq.1 (re a ⟨ha, a.2⟩).symm, (mul_inv_cancel_left _ _).symm⟩⟩

theorem exists_e1 (s : SmoothOn H h) : ∃ f, E1 H h f := by
  obtain ⟨N, s⟩ := s
  obtain ⟨r, sr, hr⟩ := exists_retr H K N
  refine ⟨_, sr.comp h, fun a ha => ?_⟩
  obtain ⟨u, h1, h2, e⟩ := hr a ha
  simp only [e, s a u ha h1 h2]

theorem exists_e2 (s : SmoothOn₂ H c) : ∃ C, E2 H c C := by
  obtain ⟨N, s⟩ := s
  obtain ⟨r, sr, hr⟩ := exists_retr H K N
  refine ⟨_, sr.fst.comp₂ sr.snd c, fun a b ha hb => ?_⟩
  obtain ⟨u, h1, h2, e⟩ := hr a ha
  obtain ⟨u', h1', h2', e'⟩ := hr b hb
  simp only [e, e', s a b u u' ha hb h1 h1' h2 h2']

theorem E1.smooth (e : E1 H h f) : SmoothOn H h := e.1.imp fun N s a u ha hu n => by
  rw [← e.2 a ha, ← e.2 (a * u) (H.mul_mem ha hu)]; exact s a u n
theorem E2.smooth (e : E2 H c C) : SmoothOn₂ H c := e.1.imp fun N s a b u v ha hb hu hv n n' => by
  rw [← e.2 a b ha hb, ← e.2 (a * u) (b * v) (H.mul_mem ha hu) (H.mul_mem hb hv)]
  exact (congrFun (s.1 a u n) _).trans (s.2 a b v n')
end

variable {ρ : Representation R K M} {σ : G → M →+ M} {h : K → M} {f : G → M} {c : K → K → M} {C : G → G → M}

theorem E1.cup {h' : K → M'} {f'} (e : E1 H h f) (e' : E1 H h' f') (B : M →+ M' →+ A) : E2 H (cupOneOne B h h') (cupOneOne B f f') :=
  ⟨e.1.cup e'.1 B, fun a b ha hb => by rw [cupOneOne, cupOneOne, e.2 a ha, e'.2 a ha, ← e'.2 (a * b) (H.mul_mem ha hb)]; rfl⟩

variable (i : H ⊓ K = H')
include i

theorem all_iff {P : G → Prop} : (∀ g ∈ H', P g) ↔ ∀ a : K, (a : G) ∈ H → P a :=
  i ▸ ⟨fun h a ha => h a ⟨ha, a.2⟩, fun h g hg => h ⟨g, hg.2⟩ hg.1⟩

variable (r : ExtendsAction ρ σ)
include r

theorem h0_eq : H0 σ H' = DiscreteCohomology.Z0 ρ H := Set.ext fun m => (all_iff i).trans (forall₂_congr fun a _ => by rw [r])

theorem b1_iff (e : E1 H h f) : h ∈ DiscreteCohomology.B1 ρ H ↔ OneCoboundary σ H' f :=
  exists_congr fun m => Iff.symm <| (all_iff i).trans (forall₂_congr fun a ha => by rw [r, e.2 a ha])

theorem z1_iff (e : E1 H h f) : h ∈ DiscreteCohomology.Z1 ρ H ↔ Z1 σ H' f := by
  have : IsOneCocycleOn σ H' f ↔ ∀ a : K, (a : G) ∈ H → ∀ b : K, (b : G) ∈ H → h (a * b) = h a + ρ a (h b) :=
    (all_iff i).trans <| forall₂_congr fun a ha => (all_iff i).trans <| forall₂_congr fun b hb => by
      rw [r, e.2 a ha, e.2 b hb, ← e.2 (a * b) (H.mul_mem ha hb)]; rfl
  exact ⟨fun z => ⟨e.1, this.2 fun a ha b hb => z.2 a b ha hb⟩, fun z => ⟨e.smooth, fun a b ha hb => this.1 z.2 a ha b hb⟩⟩

theorem z2_iff (e : E2 H c C) : c ∈ DiscreteCohomology.Z2 ρ H ↔ Z2 σ H' C := by
  have : IsTwoCocycleOn σ H' C ↔ ∀ a : K, (a : G) ∈ H → ∀ b : K, (b : G) ∈ H → ∀ g : K, (g : G) ∈ H →
      c (a * b) g + c a b = ρ a (c b g) + c a (b * g) :=
    (all_iff i).trans <| forall₂_congr fun a ha => (all_iff i).trans <| forall₂_congr fun b hb =>
    (all_iff i).trans <| forall₂_congr fun g hg => by
      rw [d2, r, e.2 a b ha hb, e.2 b g hb hg, ← e.2 (a * b) g (H.mul_mem ha hb) hg, ← e.2 a (b * g) ha (H.mul_mem hb hg),
        Subgroup.coe_mul, Subgroup.coe_mul]
      constructor <;> intro h <;> linear_combination (norm := abel) -h
  exact ⟨fun z => ⟨e.1, this.2 fun a ha b hb g hg => z.2 a b g ha hb hg⟩,
    fun z => ⟨e.smooth, fun a b g ha hb hg => this.1 z.2 a ha b hb g hg⟩⟩

theorem d1_iff (e : E2 H c C) (e' : E1 H h f) : (∀ a ∈ H', ∀ b ∈ H', C a b = d1 σ f a b) ↔
    ∀ a : K, (a : G) ∈ H → ∀ b : K, (b : G) ∈ H → c a b = ρ a (h b) - h (a * b) + h a :=
  (all_iff i).trans <| forall₂_congr fun a ha => (all_iff i).trans <| forall₂_congr fun b hb => by
    rw [d1, r, e.2 a b ha hb, e'.2 a ha, e'.2 b hb, ← e'.2 (a * b) (H.mul_mem ha hb)]; rfl

theorem b2_iff (e : E2 H c C) : c ∈ DiscreteCohomology.B2 ρ H ↔ IsContinuousCoboundary2 σ H' C :=
  ⟨fun ⟨_, s, h⟩ => (exists_e1 s).imp fun _ e' => ⟨e'.1, (d1_iff i r e e').2 fun a ha b hb => h a b ha hb⟩,
    fun ⟨_, s, h⟩ => ⟨_, s.e1.smooth, fun a b ha hb => (d1_iff i r e s.e1).1 h a ha b hb⟩⟩

theorem exists_z1 (z : h ∈ DiscreteCohomology.Z1 ρ H) : ∃ f, E1 H h f ∧ Z1 σ H' f := (exists_e1 z.1).imp fun _ e => ⟨e, (z1_iff i r e).1 z⟩
theorem exists_z2 (z : c ∈ DiscreteCohomology.Z2 ρ H) : ∃ C, E2 H c C ∧ Z2 σ H' C := (exists_e2 z.1).imp fun _ e => ⟨e, (z2_iff i r e).1 z⟩
end

open Dual
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'}
  {B : M →+ M' →+ A} {w : Place p} {S : Set (Place p)} {ι : Type} {v : ι → Place p}

theorem _root_.ArtinSoluble.Dual.IsTwist.ag (h : IsTwist ρ) : ExtendsAction ρ (tw (epsL p) M) := fun g m => (h.2 g m).symm

theorem _root_.ArtinSoluble.Dual.IsPairing.amb (h : IsPairing ρ ρ' B) {H : Subgroup (𝔾 p)} :
    ∀ g ∈ H ⊓ K, ∀ x y, B (amb ρ g x) (amb ρ' g y) = tw (epsL p) A g (B x y) :=
  (all_iff rfl).2 fun g _ x y => by rw [ag_self_amb, ag_self_amb]; exact h.2 g x y

theorem isMod_amb_of_isFin (h : DiscreteCohomology.IsFin p ρ) : IsMod (amb ρ) K.toSubgroup p := by
  have := h.1
  obtain ⟨U, hU⟩ := h.2.trivialOn
  obtain ⟨N, l, l'⟩ := ((ev_le K).and (Filter.eventually_le_atBot U)).exists
  have m : ∀ a ∈ K.toSubgroup, ∀ b ∈ K.toSubgroup, ∀ m, amb ρ (a * b) m = amb ρ a (amb ρ b m) := fun a ha b hb m => by
    rw [ag_self_amb ρ ⟨a, ha⟩, ag_self_amb ρ ⟨b, hb⟩, ← Module.End.mul_apply, ← map_mul, ← ag_self_amb]; rfl
  refine ⟨h.1, h.3, ⟨N, fun a j hj => ?_⟩, fun x => (ag_self_amb ρ 1 x).trans (by simp), m⟩
  by_cases ha : a ∈ K.toSubgroup
  · ext x; rw [m a ha j (l hj), ag_self_amb ρ ⟨j, l hj⟩, hU _ (l' hj)]
  · rw [amb, amb, dif_neg ha, dif_neg (mt (mul_mem_cancel_right (l hj)).1 ha)]

theorem _root_.ArtinSoluble.Dual.IsDual.pt (h : Dual.IsDual ρ ρ' B) : PoitouTate₃.IsDual (epsL p) K (amb ρ) (amb ρ') B :=
  ⟨isMod_amb_of_isFin h.left, isMod_amb_of_isFin h.right, h.tors, h.cyclic, fun g hg => h.amb (H := ⊤) g ⟨trivial, hg⟩, h.sepLeft, h.sepRight⟩

theorem E2.inv {c : K.toSubgroup → K.toSubgroup → A} {C} (e : E2 w.D c C) (t : IsTorsionKilledByPow p A) (z : Z2 (tw (epsL p) A) (w.D ⊓ K) C) :
    inv w c = limitLocalInvariant K w A C := by
  have e' : E2 w.D c (ext2 w.D c) := Classical.epsilon_spec (p := E2 w.D c) ⟨C, e⟩
  have a := (isTwist_twist K.toSubgroup t).ag
  exact (isInvL K w).congr t ((z2_iff rfl a e').1 ((z2_iff rfl a e).2 z)) z <|
    (all_iff rfl).2 fun x hx => (all_iff rfl).2 fun y hy => (e'.2 x y hx hy).trans (e.2 x y hx hy).symm

section
variable (hS : IsStable K.toSubgroup S) (hv : IsReps K S v)
include hS hv

theorem out_iff {P : 𝔾 p → Prop} : (∀ j ∈ Out K v, P j) ↔ ∀ w ∉ S, ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → P g := by
  simp only [mem_out hS hv]
  exact ⟨fun h w hw g hg => h g ⟨g.2, w, hw, hg⟩, fun h j ⟨a, w, b, c⟩ => h w b ⟨j, a⟩ c⟩

theorem triv_amb_of_trivialOn_inertia (hu : ∀ w ∉ S, DiscreteCohomology.TrivialOn ρ w.I) : Triv (amb ρ) (Out K v) :=
  (out_iff hS hv).2 fun w hw g hg m => (ag_self_amb ρ g m).trans (hu w hw g hg m)

theorem mem_Z1S_iff_Z1_and_vanish {h f} (e : E1 ⊤ h f) : h ∈ Z1S ρ S ↔ Z1 (amb ρ) K.toSubgroup f ∧ ∀ j ∈ Out K v, f j = 0 :=
  and_congr (z1_iff (top_inf_eq _) (ag_self_amb ρ) e) (by simp only [out_iff hS hv, e.2 _ trivial])

theorem resSet_selmer_eq (Z : Finset ι) : resSet K.toSubgroup (SelmerCocycles₃ (amb ρ) K.toSubgroup (Out K v) (fun k => (v k).D ⊓ K) Z) =
    {h | h ∈ Z1S ρ S ∧ ∀ k ∈ Z, h ∈ DiscreteCohomology.B1 ρ (v k).D} := by
  ext h; constructor
  · rintro ⟨f, ⟨z, u, b⟩, rfl⟩
    exact ⟨(mem_Z1S_iff_Z1_and_vanish hS hv z.1.e1).2 ⟨z, u⟩, fun k hk => (b1_iff rfl (ag_self_amb ρ) z.1.e1).2 (b k hk)⟩
  · rintro ⟨z, b⟩
    obtain ⟨f, e⟩ := exists_e1 z.1.1
    have := (mem_Z1S_iff_Z1_and_vanish hS hv e).1 z
    exact ⟨f, ⟨this.1, this.2, fun k hk => (b1_iff rfl (ag_self_amb ρ) e.res).1 (b k hk)⟩, funext fun a => e.2 a trivial⟩

theorem card_pairs_eq (Z : Finset ι) : Nat.card (Pairs ρ S v Z) =
    Nat.card (resSet K.toSubgroup (SelmerCocycles₃ (amb ρ) K.toSubgroup (Out K v) (fun k => (v k).D ⊓ K) Z)) *
      ∏ k ∈ Z, Nat.card (H0 (amb ρ) ((v k).D ⊓ K)) := by
  simp only [h0_eq rfl (ag_self_amb ρ)]
  rw [resSet_selmer_eq hS hv, ← Finset.prod_coe_sort, ← Nat.card_pi, ← Nat.card_prod]
  choose m hm using fun (h : {h | h ∈ Z1S ρ S ∧ ∀ k ∈ Z, h ∈ DiscreteCohomology.B1 ρ (v k).D}) (k : Z) =>
    show ∃ m, ∀ a : K.toSubgroup, (a : 𝔾 p) ∈ (v k).D → h.1 a = ρ a m - m from h.2.2 k k.2
  symm
  refine (Nat.card_eq_of_bijective (fun x => ⟨(x.1.1, fun k => m x.1 k + x.2 k), x.1.2.1, fun k g hg => ?_⟩) ⟨?_, ?_⟩)
  · simp only [map_add, (x.2 k).2 g hg, hm x.1 k g hg]; abel
  · rintro ⟨a, x⟩ ⟨b, y⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain rfl : a = b := Subtype.ext e1
    exact Prod.ext rfl (funext fun k => Subtype.ext (add_left_cancel (congrFun e2 k)))
  · rintro ⟨⟨h, x⟩, z, b⟩
    let a : {h | h ∈ Z1S ρ S ∧ ∀ k ∈ Z, h ∈ DiscreteCohomology.B1 ρ (v k).D} := ⟨h, z, fun k hk => ⟨_, b ⟨k, hk⟩⟩⟩
    refine ⟨(a, fun k => ⟨x k - m a k, fun g hg => ?_⟩), Subtype.ext (Prod.ext rfl (funext fun k => add_sub_cancel _ _))⟩
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact (b k g hg).symm.trans (hm a k g hg)
end

theorem b1_smul {h} (z : h ∈ DiscreteCohomology.Z1 ρ ⊤) (b : h ∈ DiscreteCohomology.B1 ρ w.D) (g : K.toSubgroup) : h ∈ DiscreteCohomology.B1 ρ ((g : 𝔾 p) • w).D := by
  obtain ⟨m, b⟩ := b
  refine ⟨ρ g m - h g, fun a ha => ?_⟩
  have := z.2 g (g⁻¹ * a * g) trivial trivial
  rw [b (g⁻¹ * a * g) (Place.mem_D_smul.1 ha), map_sub, ← Module.End.mul_apply, ← map_mul,
    show g * (g⁻¹ * a * g) = a * g by group, z.2 a g trivial trivial, map_mul, Module.End.mul_apply] at this
  rw [map_sub]
  linear_combination (norm := abel) this

theorem exists_level_rightInvariantTwoCochainOn {C : 𝔾 p → 𝔾 p → A} (t : IsTorsionKilledByPow p A) (s : IsContinuousCochain2 C) : ∃ S, IsLevel K.toSubgroup S ∧
    ∀ {T ι} {v : ι → Place p}, S ⊆ T → IsStable K.toSubgroup T → IsReps K T v →
      IsRightInvariantTwoCochainOn K.toSubgroup (Out K v) C ∧ Triv (tw (epsL p) A) (Out K v) := by
  obtain ⟨N, f, tr⟩ := (s.ev.and (ev_tw t)).exists
  obtain ⟨S, hS, h⟩ := LimitField.exists_level N.toOpenSubgroup
  refine ⟨S, hS.mono le_top, fun {T ι v} l hT hv => ?_⟩
  have : ∀ j ∈ Out K v, j ∈ N := (out_iff hT hv).2 fun w hw g hg => h w (fun h => hw (l h)) hg
  exact ⟨fun a _ b _ j hj => ⟨congrFun (f.1 a j (this j hj)) b, f.2 a b j (this j hj)⟩, fun j hj => tr j (this j hj)⟩

theorem coinv_induction (t : IsTorsionKilledByPow p M) {P : M → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (gen : ∀ (g : K.toSubgroup) m, (g : 𝔾 p) ∈ w.D → P (ρ g m - pmul (eps p g : ℤ_[p]) m)) {x} (hx : x ∈ coinvRel ρ w) : P x := by
  refine Submodule.closure_induction (p := fun x _ => P x) (by simpa using gen 1 0 (one_mem _)) (fun x y _ _ => add x y) ?_ hx
  rintro r _ ⟨g, m, hg, rfl⟩
  rw [smul_sub, ← map_smul, show r • pmul (eps p g : ℤ_[p]) m = _ from map_pmul t t (DistribSMul.toAddMonoidHom M r) _ m]
  exact gen g _ hg

theorem mkQ_equiv (t : IsTorsionKilledByPow p M) (g : K.toSubgroup) (hg : (g : 𝔾 p) ∈ w.D) (m : M) :
    (coinvRel ρ w).mkQ (ρ g m) = pmul (eps p g : ℤ_[p]) ((coinvRel ρ w).mkQ m) :=
  Eq.trans ((Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨g, m, hg, rfl⟩))
    (map_pmul t (t.of_surjective (coinvRel ρ w).mkQ.toAddMonoidHom (Submodule.mkQ_surjective _)) (coinvRel ρ w).mkQ.toAddMonoidHom _ m)

theorem z2_map {H : Subgroup (𝔾 p)} {c} (z : c ∈ DiscreteCohomology.Z2 ρ H) (f : M →+ M')
    (hf : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ H → ∀ m, f (ρ g m) = ρ' g (f m)) : (fun a b => f (c a b)) ∈ DiscreteCohomology.Z2 ρ' H :=
  ⟨z.1.comp₂ z.1 fun x _ => f x, fun a b g ha hb hg => by simpa only [map_add, hf a ha] using congrArg f (z.2 a b g ha hb hg)⟩

theorem b2_map {H : Subgroup (𝔾 p)} {c} (z : c ∈ DiscreteCohomology.B2 ρ H) (f : M →+ M')
    (hf : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ H → ∀ m, f (ρ g m) = ρ' g (f m)) : (fun a b => f (c a b)) ∈ DiscreteCohomology.B2 ρ' H := by
  obtain ⟨u, s, h⟩ := z
  exact ⟨_, s.comp₂ s fun x _ => f x, fun a b ha hb => by simpa only [map_add, map_sub, hf a ha] using congrArg f (h a b ha hb)⟩

theorem _root_.ArtinSoluble.IsTorsionKilledByPow.quot (t : IsTorsionKilledByPow p M) (N : Submodule R M) : IsTorsionKilledByPow p (M ⧸ N) :=
  t.of_surjective N.mkQ.toAddMonoidHom N.mkQ_surjective

theorem z2_mkQ (t : IsTorsionKilledByPow p M) {c} (z : c ∈ DiscreteCohomology.Z2 ρ w.D) :
    (fun a b => (coinvRel ρ w).mkQ (c a b)) ∈ DiscreteCohomology.Z2 (twist K.toSubgroup (t.quot (coinvRel ρ w))) w.D :=
  z2_map z (coinvRel ρ w).mkQ.toAddMonoidHom (mkQ_equiv t)

theorem exists_fin (hρ : DiscreteCohomology.Smooth ρ) (t : IsTorsionKilledByPow p M) {s : Set M} (hs : s.Finite) :
    ∃ (N : AddSubgroup M) (σ : Representation ℤ K.toSubgroup N), s ⊆ N ∧ DiscreteCohomology.IsFin p σ ∧ ∀ g m, (σ g m : M) = ρ g m := by
  have fin : ∀ m, (Set.range fun g => ρ g m).Finite := fun m => by
    obtain ⟨f, e⟩ := exists_e1 (H := ⊤) (h := fun g => ρ g m) ((hρ m).imp fun U h a u _ _ hu => by simp [h u hu])
    exact e.1.isLocallyConstant.range_finite.subset (Set.range_subset_iff.2 fun g => ⟨g, e.2 g trivial⟩)
  let N := AddSubgroup.closure (⋃ m ∈ s, Set.range fun g => ρ g m)
  have mem : ∀ m ∈ s, ∀ g, ρ g m ∈ N := fun m hm g => AddSubgroup.subset_closure (Set.mem_iUnion₂.2 ⟨m, hm, g, rfl⟩)
  have st : ∀ g, N ≤ N.comap (ρ g).toAddMonoidHom := fun g => (AddSubgroup.closure_le _).2 <|
    Set.iUnion₂_subset fun m hm => Set.range_subset_iff.2 fun g' => by simpa using mem m hm (g * g')
  exact ⟨N, ⟨⟨fun g => (AddMonoidHom.mk' (fun m : N => (⟨ρ g m, st g m.2⟩ : N)) fun a b => Subtype.ext (map_add _ _ _)).toIntLinearMap,
    by ext; simp⟩, fun a b => by ext; simp⟩, fun m hm => by simpa using mem m hm 1,
    ⟨t.finite_closure (hs.biUnion fun m _ => fin m), fun m => (hρ m).imp fun U h g hg => Subtype.ext (h g hg), t.sub N⟩, fun _ _ => rfl⟩

end ArtinSoluble.PoitouTate₃
