import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Hull
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Subdivision
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.TopHomology
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.EquivariantFunctions
noncomputable section
open Filter Function Topology Set
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.Ch.PD
variable {Γ G I V M : Type} [Group Γ] [Group G] [AddCommGroup M] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} [MulAction Γ X] [MulAction Γ I]
  [MulAction G X] {D n : ℕ} {B U : Set X} {p : X} {x : List I → M} {ρ : Representation ℤ Γ M} {ok bnd S Z : List I → Prop} {Sm : List X → Prop}

def dg (o : Orient X D) (b : I → X) (p : X) (x : List I → M) : M := pair (fun s => o.θ p (s.map b)) x

theorem off_map {b : I → X} (k : ∀ s, x s ≠ 0 → ∀ p ∈ B, p ∉ hull (s.map b)) : Off B (push (fun s => dl (s.map b)) x) :=
  fun _ p u v => pair_eq_zero fun s m => by_contra fun e => k s m p u (kroneckerDelta_ne_zero_iff.1 e ▸ v)

namespace IsProper
variable (h : IsProper Γ X) (o : Orient X D) {b b' : I → X}
include h

theorem off_orbit {z : List X → M} (ch : IsCh ρ n z) (off : Off B z) {s} (m : z s ≠ 0) (k : p ∈ hull s) (γ : Γ) : γ • p ∉ B := fun e =>
  m ((ρ.apply_bijective γ).1 (by rw [← ch.eqv, off _ _ e ((h.hull_smul γ).2 k), map_zero]))

omit h in
theorem _root_.ArtinAllFields.Ch.PD.IsCh.bdry (ch : IsCh ρ (n + 1) x) : IsCh ρ n (bdry x) := by
  rw [bdry_eq_push]
  refine ch.push equivariant_kroneckerDelta.cob fun s t m l => ?_
  rw [cob_app] at m
  obtain ⟨r, -, a, e⟩ := cob_ne m
  rw [← kroneckerDelta_ne_zero_iff.1 e]; omega

theorem exists_small [FiniteDimensional ℝ V] (inv : o.Inv Γ) (sm : IsSmall Γ Sm) (cp : IsCompact B) (m : p ∈ B) :
    ∃ z : List X → ℤ, IsCh (1 : Representation ℤ Γ ℤ) (D + 1) z ∧ (∀ s, z s ≠ 0 → Sm s) ∧
      (∀ s, bdry z s ≠ 0 → ∀ y ∈ s, ∀ γ : Γ, γ • y ∉ B) ∧ pair (o.θ p) z = 1 := by
  have := h.cancel
  obtain ⟨S, op, hS⟩ := h.exists_sub h.free sm
  obtain ⟨z, ch, off, deg⟩ := h.exists_cycle o inv cp
  refine ⟨_, ch.op op, fun t e => ?_, fun t e y hy => ?_, ?_⟩
  · obtain ⟨s, u, v⟩ := pair_ne e
    exact (hS s t (List.ne_nil_of_length_eq_add_one (ch.len s u)) v).1
  · rw [ch.cof.bdry_push op (List.ne_nil_of_mem hy)] at e
    obtain ⟨s, u, v⟩ := pair_ne e
    exact h.off_orbit ch.bdry off u ((hS s t (List.ne_nil_of_length_pos (op.len _ _ v ▸ List.length_pos_of_mem hy)) v).2 y hy)
  have e := ch.cof.pair_htpy (h.of_θ o p) equivariant_kroneckerDelta op.eqv op.eqv.ht op.bd_ht
  rw [pair_eq_zero (by simp [o.closed, ex]), pair_eq_zero (c := bdry z), sub_zero, eq_comm, sub_eq_zero] at e
  · rw [ch.cof.pair_push (h.of_θ o p) op.eqv, ← e]; simpa using deg p m
  refine fun s u => by_contra fun v => u (off s p m ?_)
  obtain ⟨r, a, k⟩ := ex_ne v
  exact hull_le (fun y hy => ((ht_ne op.len a).1 y hy).elim mem_hull fun ⟨f, a, n, t, b, c⟩ => hull_mono a ((hS f t n b).2 y c)) (o.mem k)

variable (hb : ∀ (γ : Γ) v, b (γ • v) = γ • b v)
include hb

theorem localDegree_congr (hb' : ∀ (γ : Γ) v, b' (γ • v) = γ • b' v) (cof : Cof Γ x) (k : ∀ s, bdry x s ≠ 0 → p ∉ hull (s.map b ++ s.map b')) :
    dg o b p x = dg o b' p x := by
  obtain ⟨H, eH, d, car⟩ := exists_prism hb hb'
  have e := cof.pair_htpy (h.of_θ o p) (isOp_map hb).eqv (isOp_map hb').eqv eH d
  rw [pair_eq_zero (by simp [o.closed, ex]), pair_eq_zero (c := bdry x), sub_zero, eq_comm, sub_eq_zero] at e
  · simpa [dg] using e
  exact fun s u => by_contra fun v => let ⟨r, a, m⟩ := ex_ne v; k s u (hull_mono (car s r a).1 (o.mem m))

theorem off_bdry (cof : Cof Γ x) (k : ∀ s, bdry x s ≠ 0 → ∀ p ∈ B, p ∉ hull (s.map b)) : Off B (bdry (push (fun s => dl (s.map b)) x)) := fun t p u v =>
  have := h.cancel; (cof.bdry_push (isOp_map hb) (ne_nil_of_hull v)).trans (off_map k t p u v)

theorem pair_eq_localDegree (cof : Cof Γ x) (cp : IsCompact B) (cv : Cvx B) (k : ∀ s, bdry x s ≠ 0 → ∀ p ∈ B, p ∉ hull (s.map b)) {α} (sup : CochainSupportedOn B α) (cl : cob α = 0)
    (m : p ∈ B) (e : o.tr α = 1) : pair (fun s => α (s.map b)) x = dg o b p x := by
  have q := (isOp_map hb).eqv
  simpa [dg, e, cof.pair_push (h.of_on cp sup) q, cof.pair_push (h.of_θ o p) q] using h.pair_eq o (cof.push q) cp cv (h.off_bdry hb cof k) sup cl m

theorem localDegree_smul (lin : IsLin G X) (inv : o.Inv G) (g : G) (cof : Cof Γ x) (k : ∀ s, bdry x s ≠ 0 → ∀ q ∈ ({p} : Set X), q ∉ hull (s.map b)) :
    dg o (g • b ·) (g • p) x = dg o b p x := by
  rw [← h.pair_eq_localDegree o hb cof isCompact_singleton (isConvex_singleton p) k ((lin.on_mv g (o.supp (g • p))).mono (by simp))
    (funext fun s => by rw [← cob_map, o.closed]; rfl) rfl (inv _ _)]
  simp [dg, comp_def]

theorem kill [FiniteDimensional ℝ V] [IsCancelSMul Γ I] {f : X → I} (hf : ∀ (γ : Γ) y, f (γ • y) = γ • f y) (sm : IsSmall Γ Sm) (cp : IsCompact B)
    (fw : ∀ t, Sm t → ∀ y ∈ t, ok (t.map f) ∧ ((∀ γ : Γ, γ • y ∉ B) → bnd (t.map f))) (ch : IsCh ρ n x) (lt : D < n)
    (car : ∀ s r : List I, (∀ v ∈ r, v ∈ s ∨ v ∈ f '' hull (s.map b)) → (x s ≠ 0 → ok r) ∧ (bdry x s ≠ 0 → bnd r))
    (off : ∀ s, bdry x s ≠ 0 → ∀ p ∈ B, p ∉ hull (s.map b)) (deg : ∀ p ∈ B, dg o b p x = 0) :
    ∃ y, IsCh ρ (n + 1) y ∧ ∀ r, r ≠ [] → (¬ ok r → y r = 0) ∧ (¬ bnd r → bdry y r = x r) := by
  obtain ⟨F, oF, hF⟩ : ∃ F, IsOp Γ F ∧ ∀ s r, r ≠ [] → F s r ≠ 0 → ∃ t, Sm t ∧ (∀ y ∈ t, y ∈ hull s) ∧ t.map f = r ∧ ∃ y, y ∈ t := by
    obtain ⟨S, op, hS⟩ := h.exists_sub h.free sm
    refine ⟨_, (isOp_map hf).comp op, fun s r ne m => ?_⟩
    obtain ⟨t, a, rfl⟩ := mp_ne m
    have ne : t ≠ [] := by simpa using ne
    have k := hS s t (List.ne_nil_of_length_pos (op.len _ _ a ▸ List.length_pos_iff.2 ne)) a
    exact ⟨t, k.1, k.2, rfl, _, t.head_mem ne⟩
  have ob := isOp_map hb
  obtain ⟨y, cy, hy⟩ := h.bounds o cp (ch.op ob) lt (h.off_bdry hb ch.cof off) fun p m => by
    simpa [dg, ch.cof.pair_push (h.of_θ o p) ob.eqv] using deg p m
  have oG := oF.comp ob
  have cH := ch.push (k := n + 1) oG.eqv.ht fun s t m l => l ▸ (ht_ne oG.len m).2
  have car' := fun s r m => car s r fun v hv => ((ht_ne oG.len m).1 v hv).imp_right fun ⟨u, sub, _, t, a, k⟩ => by
    rw [extend_delta] at a
    obtain ⟨t, -, c, rfl, -⟩ := hF _ _ (List.ne_nil_of_mem k) a
    exact (List.mem_map.1 k).imp fun y => And.imp_left fun m => hull_mono (List.map_subset b sub) (c y m)
  refine ⟨_, cH.add (cy.op oF), fun r ne => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine (congrArg₂ (· + ·) (pair_eq_zero ?_) (pair_eq_zero ?_)).trans (add_zero (0 : M)) <;> refine fun s u => by_contra fun v => k ?_
    · exact (car' s r v).1 u
    · obtain ⟨t, a, -, rfl, y, m⟩ := hF s r ne v
      exact (fw t a y m).1
  have e : push F (push (fun s => dl (s.map b)) x) r = push F (bdry y) r := by
    refine sub_eq_zero.1 (((ch.op ob).cof.sub_pair cy.cof.bdry (oF.eqv.of ne)).symm.trans (pair_eq_zero fun s u => by_contra fun v => k ?_))
    obtain ⟨t, a, c, rfl, p, m⟩ := hF s r ne v
    exact (fw t a p m).2 (h.off_orbit ((ch.op ob).sub cy.bdry) hy u (c p m))
  rw [cH.cof.bdry_add (cy.op oF).cof ne, ch.cof.bdry_htpy equivariant_kroneckerDelta oG.eqv oG.eqv.ht oG.bd_ht ne, cy.cof.bdry_push oF ne, ← e,
    ch.cof.push_push oF.eqv ob.eqv ne, push_kroneckerDelta, sub_right_comm, sub_add_cancel, sub_eq_self]
  exact pair_eq_zero fun s u => by_contra fun v => k ((car' s r v).2 u)

end IsProper

variable (Γ) in
structure Back (U : Set X) (b : ℕ → I → X) (Z : List I → Prop) : Prop where
  proper : IsProper Γ X
  eqv : ∀ u (γ : Γ) v, b u (γ • v) = γ • b u v
  conn : ∀ p ∈ U, ∀ q ∈ U, ∃ r, hull [p, r] ⊆ U ∧ hull [q, r] ⊆ U
  far : ∀ B ⊆ U, IsCompact B → ∀ᶠ u in atTop, ∀ u' ≥ u, ∀ s, Z s → ∀ p ∈ B, p ∉ hull (s.map (b u) ++ s.map (b u'))

namespace Back
variable {b : ℕ → I → X} (h : Back Γ U b Z) (o : Orient X D)
include h

theorem mono (k : ∀ s, S s → Z s) : Back Γ U b S := { h with far := fun B a c => (h.far B a c).mono fun _ e u l s m => e u l s (k s m) }

theorem off (sub : B ⊆ U) (cp : IsCompact B) : ∀ᶠ u in atTop, ∀ s, Z s → ∀ p ∈ B, p ∉ hull (s.map (b u)) :=
  (h.far B sub cp).mono fun u e s z p m k => e u le_rfl s z p m (hull_mono (by simp) k)

theorem off₁ (m : p ∈ U) : ∀ᶠ u in atTop, ∀ s, Z s → ∀ q ∈ ({p} : Set X), q ∉ hull (s.map (b u)) := h.off (by simpa) isCompact_singleton

theorem congr (m : p ∈ U) {y} (k : ∀ s, x s ≠ y s → Z s) : ∀ᶠ u in atTop, dg o (b u) p x = dg o (b u) p y :=
  (h.off₁ m).mono fun u e => finsum_congr fun s => by
    by_cases a : x s = y s
    · rw [a]
    · simp [not_not.1 (mt o.mem (e s (k s a) p rfl))]

omit h

theorem const (h : Back Γ U b (bdry x · ≠ 0)) (cof : Cof Γ x) (m : p ∈ U) {q} (m' : q ∈ U) : ∀ᶠ u in atTop, dg o (b u) p x = dg o (b u) q x := by
  have cp := isCompact_hull h.proper.convex
  have k {p r} (sub : hull [p, r] ⊆ U) : ∀ᶠ u in atTop, dg o (b u) p x = dg o (b u) r x := (h.off sub (cp _)).mono fun u e =>
    h.proper.pair_eq_localDegree o (h.eqv u) cof (cp _) (isConvex_hull h.proper.convex _) e ((o.supp p).mono (singleton_subset_iff.2 (mem_hull (by simp))))
      (o.closed p) (mem_hull (by simp)) (o.tr_θ p)
  obtain ⟨r, a, c⟩ := h.conn p m q m'
  filter_upwards [k a, k c] with u a c using a.trans c.symm

theorem unif (h : Back Γ U b (bdry x · ≠ 0)) (cof : Cof Γ x) (m : p ∈ U) {a} (e : ∀ᶠ u in atTop, dg o (b u) p x = a) (sub : B ⊆ U) (cp : IsCompact B) :
    ∀ᶠ u in atTop, ∀ q ∈ B, dg o (b u) q x = a := (h.far B sub cp).mono fun u k q hq => by
  obtain ⟨v, l, c, e⟩ := ((eventually_ge_atTop u).and ((h.const o cof m (sub hq)).and e)).exists
  rw [← e, c]; exact h.proper.localDegree_congr o (h.eqv u) (h.eqv v) cof fun s z => k v l s z q hq

theorem exists_deg (h : Back Γ U b (bdry x · ≠ 0)) (inv : o.Inv Γ) (ch : IsCh ρ n x) (st : ∀ γ : Γ, γ • p ∈ U) :
    ∃ a, (∀ γ, ρ γ a = a) ∧ ∀ᶠ u in atTop, dg o (b u) p x = a := by
  have m : p ∈ U := by simpa using st 1
  obtain ⟨u, k⟩ := (h.far {p} (by simpa) isCompact_singleton).exists
  have e := (eventually_ge_atTop u).mono fun v l => (h.proper.localDegree_congr o (h.eqv u) (h.eqv v) ch.cof fun s z => k v l s z p rfl).symm
  refine ⟨_, fun γ => ?_, e⟩
  obtain ⟨v, e, c, k⟩ := (e.and ((h.const o ch.cof (st γ) m).and (h.off₁ m))).exists
  rw [← e]
  refine .trans ?_ ((ch.pair_mv γ).trans c)
  rw [← h.proper.localDegree_smul o (h.eqv v) h.proper.toIsLin inv γ ch.cof k]; simp [dg, comp_def, h.eqv]

end Back

variable (Γ) in
structure Geo (ok bnd S : List I → Prop) (U : Set X) (b : ℕ → I → X) : Prop extends Back Γ U b fun s => S s ∧ bnd s where
  ne : ∃ p : X, ∀ γ : Γ, γ • p ∈ U
  fwd : ∃ (f : X → I) (Sm : _) (B : _), (∀ (γ : Γ) y, f (γ • y) = γ • f y) ∧ IsSmall Γ Sm ∧ B ⊆ U ∧ IsCompact B ∧
    (∀ t : List X, Sm t → ∀ y ∈ t, ok (t.map f) ∧ ((∀ γ : Γ, γ • y ∉ B) → bnd (t.map f))) ∧
    ∀ u s r, S s → (∀ v ∈ r, v ∈ s ∨ v ∈ f '' hull (s.map (b u))) → (ok s → ok r) ∧ (bnd s → bnd r)

variable [MulAction G I] {Δ : Subgroup G}

theorem _root_.ArtinAllFields.Ch.Fn.Sup.cof (h : Fn.Sup (⟨(· • ·), ok, bnd⟩ : Fib G I) Δ n x) : Cof Δ x :=
  h.fin.imp fun _ k t m => let ⟨γ, a, b⟩ := k t m; ⟨⟨γ, a⟩, b⟩

theorem IsCh.sup_keep {ρ : Representation ℤ Δ M} (h : IsCh ρ n x) (ok bnd) : Fn.Sup (⟨(· • ·), ok, bnd⟩ : Fib G I) Δ n (Fib.keep (G := G) ⟨(· • ·), ok, bnd⟩ x) := by
  classical
  exact ⟨fun t m => ⟨h.len t (ite_ne_right_iff.1 m).2, (ite_ne_right_iff.1 m).1⟩,
    h.cof.imp fun _ k t m => let ⟨γ, b⟩ := k t (ite_ne_right_iff.1 m).2; ⟨γ, γ.2, b⟩⟩

omit [MulAction G I] in
theorem bdry_keep {𝔉 : Fib G I} (v : 𝔉.Valid) (k : ∀ s, x s ≠ 0 → 𝔉.ok s ∨ 𝔉.bd s) {t} (nb : ¬ 𝔉.bd t) : bdry (𝔉.keep x) t = bdry x t :=
  Fn.bdry_congr fun s a _ => by have := k s; have := v.bd_anti a; unfold Fib.keep; grind

theorem isDual [FiniteDimensional ℝ V] {𝔉 : Fib G I} (act : 𝔉.act = (· • ·)) (v : 𝔉.Valid) (nil : 𝔉.bd []) (o : Orient X D) (inv : o.Inv Δ)
    (ok₁ : ∀ s, 𝔉.ok s → ok s) (ok₂ : ∀ s, ok s → 𝔉.ok s ∨ 𝔉.bd s) {c} (per : 𝔉.IsPer Δ (D + 1) c) (cl : ∀ t, ¬ 𝔉.bd t → bdry c t = 0)
    {S : ℕ → List I → Prop} (hS : ∀ s : List I, ∀ᶠ t in atTop, ∀ γ : Δ, S t (s.map (γ • ·)))
    (geo : ∀ᶠ t in atTop, ∃ U b, Geo Δ ok 𝔉.bd (S t) U b ∧ ∀ p ∈ U, ∀ᶠ u in atTop, dg o (b u) p c = 1) : 𝔉.IsDual Δ D c := by
  suffices k : ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ Δ M), (∀ n > (D : ℤ), ExactAt (𝔉.loc Δ ρ).Ch n) ∧
    ∀ x, x ∈ DifferentialGrading.X D → d x = 0 → ∃! a, (∀ γ, ρ γ a = a) ∧ ∃ y, x = 𝔉.cyc Δ ρ c a + d y from
      ⟨per, fun t _ => cl t, fun M _ ρ => (k M ρ).1, fun M _ ρ => (k M ρ).2⟩
  intro M _ ρ
  have v' := Fn.valid_res v Δ
  let 𝔊 := 𝔉.res Δ.subtype
  obtain ⟨_, ok', bnd⟩ := 𝔉
  obtain rfl := act
  have : IsCancelSMul Δ I := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ i e => Subtype.ext (v.free γ i e)
  have st : ∀ γ, ∀ b ∈ (⊤ : Submodule ℤ M), ρ γ b ∈ (⊤ : Submodule ℤ M) := by simp
  have cv {n z} (h : Fn.IsCh 𝔊 ρ ⊤ n z) : IsCh ρ n z := ⟨fun t m => (h.sup.supp t m).1, h.eqv, (Fn.sup_res.1 h.sup).cof⟩
  have del {z : List I → M} {t} (h : ¬ bnd t) : Fn.del 𝔊 z t = bdry z t := Fn.del_eq (by rintro rfl; exact h nil) h
  have ev {A : Type} [AddCommGroup A] {z : List I → A} (h : Cof Δ z) := (h.eventually fun s _ => hS s).and (h.bdry.eventually fun s _ => hS s)
  have kill {S U b n z p} (g : Geo Δ ok bnd S U b) (h : Fn.IsCh 𝔊 ρ ⊤ (n + 1) z) (le : D ≤ n) (s₁ : ∀ s, z s ≠ 0 → S s)
      (s₂ : ∀ s, s ≠ [] → bdry z s ≠ 0 → S s ∧ bnd s) (s₀ : S []) (m : p ∈ U) (e : ∀ᶠ u in atTop, dg o (b u) p z = 0) :
      ∃ w, Fn.IsCh 𝔊 ρ ⊤ (n + 2) w ∧ ∀ t, z t = Fn.del 𝔊 w t := by
    replace s₂ (s) (m : bdry z s ≠ 0) : S s ∧ bnd s := (em (s = [])).elim (· ▸ ⟨s₀, nil⟩) (s₂ s · m)
    obtain ⟨f, Sm, B, hf, sm, sub, cp, fw, car⟩ := g.fwd
    obtain ⟨u, deg, off⟩ := (((g.mono s₂).unif o (cv h).cof m e sub cp).and ((g.mono s₂).off sub cp)).exists
    obtain ⟨y, cy, k⟩ := g.proper.kill o (g.eqv u) hf sm cp fw (cv h) (by omega) (fun s r k =>
      ⟨fun m => (car u s r (s₁ s m) k).1 (ok₁ s (h.sup.supp s m).2.1), fun m => (car u s r (s₂ s m).1 k).2 (s₂ s m).2⟩) off deg
    refine ⟨_, ⟨Fn.sup_res.2 (cy.sup_keep ok' bnd), by simp, fun γ t => ?_⟩, h.sup.eq_del fun t ne nb => ?_⟩
    · classical
      exact (if_congr ((Fn.ok_map_act_iff v (γ := γ.1)).and (Fn.bd_mv v).not) (cy.eqv γ t) (map_zero (ρ γ)).symm).trans (apply_ite ..).symm
    · rw [bdry_keep v (fun s m => ok₂ s (not_imp_comm.1 (k s (List.ne_nil_of_length_eq_add_one (cy.len s m))).1 m)) nb, (k t ne).2 nb]
  refine ⟨fun n lt => ?_, fun x hx dx => ?_⟩
  · lift n to ℕ using by omega
    refine (Fn.exactAt_iff v' st).2 fun z h dz => ?_
    obtain ⟨t, ⟨U, b, g, -⟩, ⟨s₁, s₂⟩, s₀⟩ := (geo.and ((ev (cv h).cof).and (hS []))).exists
    obtain ⟨p, m⟩ := g.ne
    refine kill g h (by omega) s₁ (fun s _ m => ⟨s₂ s m, by_contra fun k => m ((del k).symm.trans (dz s))⟩) (s₀ 1) (m 1)
      (.of_forall fun u => pair_eq_zero fun s a => by_contra fun k => ?_)
    have := o.len _ _ k
    rw [List.length_map, (cv h).len s a] at this; omega
  obtain ⟨z, h, rfl⟩ := Fn.exists_isEquivariantChain_chainOfFun_eq v' st hx
  have ca {a} (ia : ∀ γ, ρ γ a = a) : Fn.IsCh 𝔊 ρ ⊤ (D + 1) (c · • a) :=
    ⟨Fn.sup_res.2 (per.toSup.smul a), by simp, fun γ t => by rw [map_zsmul, ia, ← per.inv γ γ.2 t]; rfl⟩
  have cc := per.toSup.cof
  have pa {η} (k : IsOrientationForm Δ η) (a : M) : pair η (z - (c · • a)) = pair η z - pair η c • a := by
    rw [(cv h).cof.sub_pair (per.toSup.smul a).cof k]; exact congrArg _ (cc.map_pair k (zmultiplesHom M a))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨t, ⟨U, b, g, one⟩, ⟨s₁, s₂⟩, ⟨c₁, c₂⟩, s₀⟩ := (geo.and ((ev (cv h).cof).and ((ev cc).and (hS [])))).exists
    obtain ⟨p, m⟩ := g.ne
    replace s₂ (s) (m : bdry z s ≠ 0) : S t s ∧ bnd s := ⟨s₂ s m, by_contra fun k => m ((del k).symm.trans ((h.closed v' st).1 dx s))⟩
    obtain ⟨a, ia, e⟩ := (g.mono s₂).exists_deg o inv (cv h) m
    replace m : p ∈ U := by simpa using m 1
    refine ⟨a, ia, (h.homol v' st (ca ia)).2 ((kill (z := z - (c · • a)) g ⟨h.sup.sub (ca ia).sup, by simp, ((cv h).sub (cv (ca ia))).eqv⟩ le_rfl
      (fun s m => ?_) (fun s ne m => ?_) (s₀ 1) m ?_).imp fun w k => ⟨k.1, fun t => sub_eq_iff_eq_add'.1 (k.2 t)⟩)⟩
    · exact (em (c s = 0)).elim (fun e => s₁ s (by simpa [e] using m)) (c₁ s)
    · rw [bdry_eq_pair, pa (of_delta ne).cob, ← bdry_eq_pair, ← bdry_eq_pair] at m
      exact (em (bdry c s = 0)).elim (fun e => s₂ s (by simpa [e] using m)) fun e => ⟨c₂ s e, not_imp_comm.1 (cl s) e⟩
    · filter_upwards [e, one p m] with u e k
      rw [dg, pa ((g.proper.of_θ o p).map (g.eqv u)), ← dg, ← dg, e, k]; simp
  have key {a} (k : (∀ γ, ρ γ a = a) ∧ ∃ y, Fn.ch 𝔊 ρ ⊤ z = Fn.ch 𝔊 ρ ⊤ (c · • a) + d y) :
      ∀ᶠ t in atTop, ∀ U b, Geo Δ ok bnd (S t) U b → ∀ p ∈ U, ∀ᶠ u in atTop, dg o (b u) p z = dg o (b u) p c • a := by
    obtain ⟨w, hw, e⟩ := (h.homol v' st (ca k.1)).1 k.2
    filter_upwards [ev (((cv h).sub (cv (ca k.1))).cof.sub (cv hw).cof.bdry)] with t s₁ U b g p m
    filter_upwards [g.congr o m (x := z - (c · • a)) (y := bdry w) fun s k =>
      ⟨s₁.1 s (sub_ne_zero.2 k), by_contra fun nb => k (sub_eq_iff_eq_add'.2 (del (z := w) nb ▸ e s))⟩] with u e
    have of := (g.proper.of_θ o p).map (g.eqv u)
    refine sub_eq_zero.1 ((pa of a).symm.trans (e.trans (((cv hw).cof.pair_bdry of).trans (pair_eq_zero fun s _ => ?_))))
    rw [← cob_map, o.closed]; rfl
  intro a a' k k'
  obtain ⟨t, ⟨U, b, g, one⟩, k, k'⟩ := (geo.and ((key k).and (key k'))).exists
  obtain ⟨p, m⟩ := g.ne
  obtain ⟨u, e, k, k'⟩ := ((one _ (m 1)).and ((k U b g _ (m 1)).and (k' U b g _ (m 1)))).exists
  simpa only [e, one_zsmul] using k.symm.trans k'

end ArtinAllFields.Ch.PD
