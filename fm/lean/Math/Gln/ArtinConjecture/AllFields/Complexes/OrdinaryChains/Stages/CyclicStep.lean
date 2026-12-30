import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stages.CyclicStepOneStage
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageFunctoriality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
noncomputable section
open scoped Classical
open ArtinSoluble NumberField Function Filter
open ArtinSoluble.C.Zeta (pl grp)
namespace ArtinAllFields.StageFunctoriality
open Cx Cx.Lc Fld

namespace IsCyc
variable {Γ : Type} [Group Γ] {G G' G'' : Subgroup Γ} {γ δ : Γ} {d e : ℕ}

theorem of_hom [NeZero d] (ψ : G → ZMod d) (add : ∀ a b, ψ (a * b) = ψ a + ψ b) (le : G' ≤ G) (ker : ∀ g : G, ↑g ∈ G' ↔ ψ g = 0) {γ : G} (one : ψ γ = 1) :
    IsCyc G G' γ d := by
  let f : G →* Multiplicative (ZMod d) := .mk' ψ add
  have i (a) : ψ a⁻¹ = -ψ a := f.map_inv a
  have w (j : ℕ) : ψ (γ ^ j) = j • ψ γ := f.map_pow γ j
  exact ⟨le, γ.2, fun g m a k => (ker (⟨g, m⟩ * ⟨a, le k⟩ * ⟨g, m⟩⁻¹)).2 (by rw [add, add, i, (ker ⟨a, le k⟩).1 k]; simp),
    fun j => (ker (γ ^ j)).trans (by simp [w, one, ZMod.natCast_eq_zero_iff]),
    fun g m => ⟨(ψ ⟨g, m⟩).val, ZMod.val_lt _, (ker ((γ ^ (ψ ⟨g, m⟩).val)⁻¹ * ⟨g, m⟩)).2 (by simp [add, i, w, one])⟩⟩

theorem step (h : IsCyc G G' γ d) (k : IsCyc G G'' γ (d * e)) (le : G'' ≤ G') : IsCyc G' G'' (γ ^ d) e := by
  refine ⟨le, (h.pow d).2 dvd_rfl, fun g m => k.conj g (h.le m), fun j => by rw [← pow_mul, k.pow, Nat.mul_dvd_mul_iff_left h.pos], fun g m => ?_⟩
  obtain ⟨j, l, a⟩ := k.gen g (h.le m)
  obtain ⟨j, rfl⟩ := (h.pow j).1 (inv_mem_iff.1 ((mul_mem_cancel_right m).1 (le a)))
  exact ⟨j, Nat.lt_of_mul_lt_mul_left l, by rwa [← pow_mul]⟩

theorem congr (h : IsCyc G G' γ d) (e : γ⁻¹ * δ ∈ G') : IsCyc G G' δ d := by
  have k (j : ℕ) : (γ ^ j)⁻¹ * δ ^ j ∈ G' := by
    induction j with
    | zero => simp
    | succ j ih => simpa [pow_succ, mul_assoc] using mul_mem (h.conj' h.mem _ ih) e
  exact ⟨h.le, by simpa using mul_mem h.mem (h.le e), h.conj, fun j => .trans (by simpa using mul_mem_cancel_right (y := γ ^ j) (k j)) (h.pow j),
    fun g m => (h.gen g m).imp fun j a => ⟨a.1, by simpa [mul_assoc] using mul_mem (inv_mem (k j)) a.2⟩⟩
end IsCyc

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} (S : F.Lev) (S' : F'.Lev) {γ δ : 𝔾 p} {d r M : ℕ} {V W : Set (Place p)}

abbrev inc : S.H →ₜ* S'.H := limitTorusMap S S' 1

@[elab_as_elim] theorem loc_ind {P : S.H → Prop} (one : P 1) (mul : ∀ x y, P x → P y → P (x * y)) (loc : ∀ w ∈ S, ∀ a ∈ w.D, a ∈ F.G → P (S.loc w a)) (x) : P x := by
  obtain ⟨a, k, rfl⟩ := S.exists_prod_loc x
  exact Finset.prod_induction _ P mul one fun v _ => loc _ (S.mem_primes.1 v.2) _ (k v).1 (k v).2

theorem part_part_eq_part_inter (x) : prt S V (prt S W x) = prt S (V ∩ W) x := S.ext_proj fun v => by simp [proj_prt_eq_ite, ite_and]

theorem iter_loc (hg) (st : ∀ w ∈ S, γ • w ∈ S) (j : ℕ) {w a} (m : w ∈ S) (k : a ∈ F.G) :
    (S.levelConjugationHom S γ hg)^[j] (S.loc w a) = S.loc (γ ^ j • w) (γ ^ j * a * (γ ^ j)⁻¹) := by
  induction j generalizing w a with
  | zero => simp
  | succ j ih => rw [iterate_succ_apply, S.levelConjugationHom_loc S hg m k, ih (st w m) (hg a k)]; simp [pow_succ, mul_smul, mul_assoc]

theorem conj_iterate_eq_conj_pow (hg) (st : ∀ w ∈ S, γ • w ∈ S) (j : ℕ) (hj x) : (S.levelConjugationHom S γ hg)^[j] x = S.levelConjugationHom S (γ ^ j) hj x :=
  loc_ind S (by simp) (by simp +contextual) (fun w m a _ k => by rw [iter_loc S hg st j m k, S.levelConjugationHom_loc S hj m k]) x

theorem conj_eq_self_of_mem (hg) (h : γ ∈ F.G) (x) : S.levelConjugationHom S γ hg x = x :=
  loc_ind S (by simp) (by simp +contextual) (fun w m a _ k => by rw [S.levelConjugationHom_loc S hg m k, S.loc_smul h]) x

theorem conj_congr_of_inv_mul_mem (hg hd) (h : γ⁻¹ * δ ∈ F.G) (x) : S.levelConjugationHom S γ hg x = S.levelConjugationHom S δ hd x :=
  loc_ind S (by simp) (by simp +contextual) (fun w m a _ k => by
    rw [S.levelConjugationHom_loc S hg m k, S.levelConjugationHom_loc S hd m k, ← S.loc_smul (hg _ h)]; simp [mul_smul, mul_assoc]) x

theorem mem_of_pow {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup H} (c : IsClosed (N : Set H)) {x}
    (h : ∀ j : ℕ, ∃ a ∈ N, ∃ y, a * y ^ p ^ j = x) : x ∈ N :=
  (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, c⟩).ge <| Subgroup.mem_sInf.2 fun U k =>
    let ⟨j, l⟩ := IsFiniteZpModule.exists_pow_mem ⟨U, k.1⟩; let ⟨_, a, y, e⟩ := h j; e ▸ U.mul_mem (k.2 a) (l y)

theorem prt_pow_of_isStable {T} (h : IsStable F.G V) (k : IsSt (F := F) V T) (le : V ⊆ S.set) {x} (e : prt S V (S.localArtinSymbol x) = 1) (j : ℕ) :
    ∀ᶠ m in NatHyperfilter, ∃ y ∈ (part (B := Af (F.StageField m)) (T m)).range, y ^ p ^ j = part (T m) (x m) := by
  rw [prt_recH_eq_recH_part S h k] at e
  have : ∀ᶠ m in NatHyperfilter, ∀ u, F.under m u ∈ T m → F.under m u ∈ S.st m := Z.los_eventually_forall fun u a => (isSt_lev S u).1 (le ((k u).2 a))
  filter_upwards [(S.exists_pow_eq_localArtinSymbol_iff j _).1 ⟨1, (one_pow _).trans e.symm⟩, this] with m ⟨y, a⟩ b
  exact ⟨_, ⟨y, rfl⟩, by rw [← map_pow, a, part_part, Set.inter_eq_left.2 (under_surj.forall.2 b), part_part, Set.inter_self]⟩

theorem tame_torsion {K : Type} [Field K] [NumberField K] {v : Pl K} (t : v ∉ wild p K) {j c : ℕ} {x : v.adicCompletion K} (h : x ^ p ^ j = 1)
    (l : Ideal.absNorm v.asIdeal ≤ c) : x ^ p ^ c = 1 := by
  lift x to v.adicCompletionIntegers K using (pow_le_one_iff (x := Valued.v x) (NeZero.ne (p ^ j))).1 (by rw [← map_pow, h, map_one])
  replace h : x ^ p ^ j = 1 := Subtype.ext h
  let e := (IsDedekindDomain.HeightOneSpectrum.ResidueFieldEquivCompletionResidueField K v).symm.toRingHom.comp (IsLocalRing.residue _)
  obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one (x := e x) (n := p ^ j) (by rw [← map_pow, h, map_one]))
  have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have k : x ^ p ^ i = 1 := by_contra fun n => t <| Ideal.Quotient.eq_zero_iff_mem.1 <| by
    have := map_dvd e (sub_one_dvd_natCast_of_pow_eq_one (n := p ^ j) (by rw [pow_right_comm, h, one_pow]) n)
    rw [map_sub, map_pow, ← o, pow_orderOf_eq_one, map_one, sub_self, zero_dvd_iff, map_natCast, Nat.cast_pow] at this
    exact eq_zero_of_pow_eq_zero this
  rw [← pow_mul_pow_sub p ((Nat.lt_pow_self hp.out.one_lt).le.trans (o.ge.trans (orderOf_le_card.trans l))), pow_mul,
    show x.1 ^ p ^ i = 1 from congrArg Subtype.val k, one_pow]

theorem fixed_torsion {T} (k : IsSt (F := F) V T) (le : V ⊆ S.set) (fx : ∀ w ∈ V, w.IsFixed) :
    ∃ c : ℕ, ∀ᶠ m in NatHyperfilter, ∀ y ∈ (part (B := Af (F.StageField m)) (T m)).range, ∀ j : ℕ, y ^ p ^ j = 1 → y ^ p ^ c = 1 := by
  obtain ⟨c, h⟩ := wild_torsion F
  obtain ⟨M, b⟩ := ((S.primes.finite_toSet.image (·.place.char)).preimage (f := fun l : ℕ => Germ.const l) fun _ _ _ _ => Germ.const_inj.1).bddAbove
  have b : ∀ᶠ m in NatHyperfilter, ∀ u, F.under m u ∈ T m → u.char ≤ M := Z.los_eventually_forall fun u a => by
    obtain ⟨l, e⟩ := fx _ ((k u).2 a)
    refine (Cheb.char_eq_const.1 e).mono fun _ q => q.trans_le (b ⟨_, S.prime_mem_primes.2 (le ((k u).2 a)), .trans ?_ e⟩)
    simp only [← F.mover_smul, Place.char_smul]
  refine ⟨c + M ^ F.G.relIndex ⊤, ?_⟩
  filter_upwards [h, b, Z.IsFieldSeq.relIndex (L := ⊤) (G := fun _ => ⊤) (fun s => by simp) (fieldSeq F)] with m h b dg y r j e
  refine idele_ext fun v => ?_
  by_cases t : v ∈ T m; swap
  · obtain ⟨y, rfl⟩ := r; simp [t]
  rw [map_pow, map_one]
  by_cases w : v ∈ wild p _
  · have : evU v y ^ p ^ c = 1 := by simpa [w] using congrArg (evU v) (h _ ⟨y, rfl⟩ j (by rw [← map_pow, e, map_one]))
    rw [pow_add, pow_mul, this, one_pow]
  refine Units.ext (tame_torsion w (j := j) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one]; rfl) (le_add_left ?_))
  obtain ⟨u, rfl⟩ := under_surj v
  have := Fact.mk u.char_prime
  have q := Ideal.absNorm_dvd_absNorm_of_le ((F.under m u).asIdeal.span_singleton_le_iff_mem (x := u.char).2 ((place_mem_wild_iff (F.field m) u).2 rfl))
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, show Module.finrank ℚ (F.StageField m) = F.G.relIndex ⊤ from
    (F.field m).finrank_eq_fixingSubgroup_index.trans ((Subgroup.relIndex_top_right _).symm.trans dg)] at q
  exact (Nat.le_of_dvd (pow_pos u.char_prime.pos _) q).trans (Nat.pow_le_pow_left (b u t) _)

variable {S S'}

theorem inc_inc {S'' : F''.Lev} (h : F' ≤ F) (k : F'' ≤ F') (e : S'.set = S.set) (e' : S''.set = S'.set) (x) : inc S' S'' (inc S S' x) = inc S S'' x :=
  (into_one k e').limitTorusMap_limitTorusMap (into_one h e) x

theorem inc_self (x) : inc S S x = x := by rw [inc, (into_one le_rfl rfl).limitTorusMap_eq_conj (by simp), conj_eq_self_of_mem _ _ (by simp)]

theorem norm_norm {S'' : F''.Lev} (h : F' ≤ F) (k : F'' ≤ F') (e : S''.set = S'.set) (x) : S'.mapH S h (S''.mapH S' k x) = S''.mapH S (k.trans h) x :=
  loc_ind S'' (by simp) (by simp +contextual) (fun w m a _ g => by rw [S''.levelNormHom_loc _ _ m g, S''.levelNormHom_loc _ _ m g, S'.levelNormHom_loc _ _ (e.le m) (k g)]) x

theorem mapH_prt_comm (h : F' ≤ F) (k : IsStable F.G V) (x) : S'.mapH S h (prt S' V x) = prt S V (S'.mapH S h x) :=
  loc_ind S' (by simp) (by simp +contextual) (fun w m a _ g => by
    rw [prt_loc_eq_ite S' fun g m => k g (h m), apply_ite (S'.mapH S h), S'.levelNormHom_loc _ _ m g, prt_loc_eq_ite S k, map_one]) x

namespace IsCyc
section
variable (h : IsCyc F.G F'.G γ d) (e : S'.set = S.set)

variable (S') in
abbrev act : S'.H →ₜ* S'.H := S'.levelConjugationHom S' γ (h.conj γ h.mem)

theorem act_prt_comm (k : IsStable F.G V) (x) : h.act S' (prt S' V x) = prt S' V (h.act S' x) :=
  loc_ind S' (by simp) (by simp +contextual) (fun w m a _ g => by
    simp only [prt_loc_eq_ite S' fun g m => k g (h.le m), apply_ite (h.act S'), S'.levelConjugationHom_loc _ _ m g, map_one, k.smul_mem_iff h.mem]) x

include h e

theorem lev (w : Place p) : γ • w ∈ S' ↔ w ∈ S' := show _ ∈ S'.set ↔ _ ∈ S'.set from e ▸ S.isLevel.stable.smul_mem_iff h.mem

theorem norm_act (x) : S'.mapH S h.le (h.act S' x) = S'.mapH S h.le x :=
  loc_ind S' (by simp) (by simp +contextual) (fun w m a _ g => by
    rw [S'.levelConjugationHom_loc _ _ m g, S'.levelNormHom_loc S h.le m g, S'.levelNormHom_loc S h.le ((h.lev e w).2 m) (h.conj _ h.mem a g), S.loc_smul h.mem]) x

theorem act_localArtinSymbol {s} (k : γ⁻¹ * ofSeq p s ∈ F'.G) (x) : h.act S' (S'.localArtinSymbol x) = S'.localArtinSymbol fun m => up F' F' m (s m) (x m) := by
  have c := h.congr k
  have i : Into S' S' s := ⟨c.conj' c.mem, c.lev e⟩
  rw [← i.limitTorusMap_localArtinSymbol, i.limitTorusMap_eq_conj (c.conj _ c.mem)]; exact conj_congr_of_inv_mul_mem _ _ _ k _

theorem exists_seq : ∃ s : ℕ → GQ, ofSeq p s ∈ F.G ∧ (∀ x, h.act S' (S'.localArtinSymbol x) = S'.localArtinSymbol fun m => up F' F' m (s m) (x m)) ∧
    ∀ᶠ m in NatHyperfilter, IsCycMod (up F F' m 1) (nm F F' m) (up F' F' m (s m)) d :=
  (F'.K.exists_ofSeq γ).imp fun _ k => ⟨(h.congr k).mem, h.act_localArtinSymbol e k, (h.congr k).stage.mono fun _ c => c.ideles⟩

theorem act_inc (x) : h.act S' (inc S S' x) = inc S S' x := by
  obtain ⟨s, -, a, k⟩ := h.exists_seq e
  obtain ⟨x, rfl⟩ := S.localArtinSymbol_surjective x
  rw [(into_one h.le e).limitTorusMap_localArtinSymbol, a]; exact localArtinSymbol_congr _ (k.mono fun _ k => k.act_inc _)

theorem norm_inc (x) : S'.mapH S h.le (inc S S' x) = x ^ d := by
  obtain ⟨s, -, a, k⟩ := h.exists_seq e
  obtain ⟨x, rfl⟩ := S.localArtinSymbol_surjective x
  rw [(into_one h.le e).limitTorusMap_localArtinSymbol, map_localArtinSymbol_eq_norm h.le e, ← map_pow]; exact localArtinSymbol_congr _ (k.mono fun _ k => k.norm_inc _)

theorem inc_norm (x) : inc S S' (S'.mapH S h.le x) = ∏ j ∈ Finset.range d, (h.act S')^[j] x := by
  obtain ⟨s, -, a, k⟩ := h.exists_seq e
  have it (j x) : (h.act S')^[j] (S'.localArtinSymbol x) = S'.localArtinSymbol fun m => (up F' F' m (s m))^[j] (x m) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [iterate_succ_apply', ih, a]
  obtain ⟨x, rfl⟩ := S'.localArtinSymbol_surjective x
  simp only [map_localArtinSymbol_eq_norm h.le e, (into_one h.le e).limitTorusMap_localArtinSymbol, it, ← map_prod]
  exact localArtinSymbol_congr _ (k.mono fun _ k => by rw [Pi.one_apply, k.sum, Finset.prod_apply])

theorem split (st : IsStable F.G V) (sp : ∀ w ∈ V, w.D ⊓ F.G ≤ F'.G) :
    (∀ x, inc S S' x = 1 → prt S V x = 1) ∧ ∀ x, h.act S' x = x → ∃ y, inc S S' y = prt S' V x := by
  let Z := {w ∈ V | F.mover w ∈ F'.G}
  have z {g w} (k : g ∈ F.G) (m : w ∈ V) : g • w ∈ Z ↔ g⁻¹ * F.mover w ∈ F'.G := by
    have := sp w m (x := (F.mover w)⁻¹ * F.mover (g • w) * g) ⟨show _ • w = w by
      rw [mul_smul, mul_smul, inv_smul_eq_iff, F.mover_smul, F.mover_smul, F.prime_smul k], F.G.mul_mem (mul_mem (inv_mem (F.mover_mem _)) (F.mover_mem _)) k⟩
    rw [← mul_mem_cancel_right this]
    exact ⟨fun a => by simpa [mul_assoc] using h.conj' k _ a.2, fun a => ⟨st g k w m, by simpa [mul_assoc] using h.conj g k _ a⟩⟩
  have sZ : IsStable F'.G Z := fun g k w m => (z (h.le k) m.1).2 (mul_mem (inv_mem k) m.2)
  have key (x) : ∏ j ∈ Finset.range d, (h.act S')^[d - 1 - j] (prt S' Z ((h.act S')^[j] x)) = (h.act S')^[d - 1] (prt S' V x) := by
    refine loc_ind S' (by simp) (by simp +contextual [Finset.prod_mul_distrib]) (fun w m a _ g => ?_) x
    have q (j) : prt S' Z ((h.act S')^[j] (S'.loc w a)) = if γ ^ j • w ∈ Z then (h.act S')^[j] (S'.loc w a) else 1 := by
      rw [iter_loc S' _ (fun w => (h.lev e w).2) j m g, prt_loc_eq_ite S' sZ]; congr
    simp only [q, prt_loc_eq_ite S' fun g m => st g (h.le m)]
    split_ifs with v
    · obtain ⟨j, l, k⟩ := h.gen _ (F.mover_mem w)
      simp only [z (pow_mem h.mem _) v]
      rw [Finset.prod_eq_single_of_mem j (Finset.mem_range.2 l) fun i a n => by rw [if_neg fun b => n (h.uniq (Finset.mem_range.1 a) l b k)]; simp,
        if_pos k, ← iterate_add_apply, Nat.sub_add_cancel (by omega)]
    · simp [Z, st.smul_mem_iff (pow_mem h.mem _), v]
  refine ⟨fun x k => ?_, fun x k => ⟨S'.mapH S h.le (prt S' Z x), ?_⟩⟩
  · obtain ⟨y, (a : S'.mapH S h.le y = _)⟩ : prt S V x ∈ (S'.mapH S h.le).toMonoidHom.range := by
      refine loc_ind S (by rw [map_one]; exact one_mem _) (fun _ _ => by rw [map_mul]; exact mul_mem) (fun w m a d g => ?_) x
      rw [prt_loc_eq_ite S st]; split_ifs with v
      exacts [⟨_, S'.levelNormHom_loc S h.le (e.ge m) (sp w v ⟨d, g⟩)⟩, one_mem _]
    have n (j y) : S'.mapH S h.le ((h.act S')^[j] y) = S'.mapH S h.le y := congrFun (iterate_invariant (g := S'.mapH S h.le) (funext (h.norm_act e)) j) y
    have := congrArg (S'.mapH S h.le) (key y)
    simp only [map_prod, n] at this
    rwa [← map_prod, ← map_prod, ← h.inc_norm e, mapH_prt_comm h.le st, a, limH_prt_comm h.le e st, k, map_one, map_one, map_one, part_part_eq_part_inter, Set.inter_self, eq_comm] at this
  · rw [h.inc_norm e, ← Finset.prod_range_reflect, ← iterate_fixed (f := h.act S') (x := prt S' V x) (by rw [h.act_prt_comm st, k]) (d - 1), ← key]
    simp only [iterate_fixed k]
end

variable (h : IsCyc F.G F'.G γ (p ^ r)) (e : S'.set = S.set) (st : IsStable F.G V)
include h e st

theorem bounded (le : V ⊆ S.set) (bd : ∀ T, IsSt (F := F') V T →
    ∃ c : ℕ, ∀ᶠ m in NatHyperfilter, ∀ y ∈ (part (B := Af (F'.StageField m)) (T m)).range, ∀ j : ℕ, y ^ p ^ j = 1 → y ^ p ^ c = 1) :
    (∀ x, inc S S' x = 1 → prt S V x = 1) ∧ ∀ x, h.act S' x = x → ∃ y, inc S S' y = prt S' V x := by
  obtain ⟨s, ms, a, k⟩ := h.exists_seq e
  have P : IsPrimeSet F.G V := ⟨st, S.isLevel.finite.subset (Set.image_mono le)⟩
  have P' : IsPrimeSet F'.G V := P.mono (show F' ≤ F from h.le)
  obtain ⟨T, t⟩ := exists_isSt P
  obtain ⟨T', t'⟩ := exists_isSt P'
  obtain ⟨c, tor⟩ := bd _ t'
  have i := into_one h.le e
  have u := Into.up_part (S := S') (S' := S') ⟨h.conj' ms, fun _ => show _ ∈ S'.set ↔ _ ∈ S'.set from e ▸ S.isLevel.stable.smul_mem_iff ms⟩ t' t' fun _ => st.smul_mem_iff ms
  refine ⟨S.localArtinSymbol_surjective.forall.2 fun x q => eq_one_of_pow fun j => ?_, S'.localArtinSymbol_surjective.forall.2 fun x q =>
    mem_of_pow (N := (inc S S').toMonoidHom.range) (isCompact_range (inc S S').continuous).isClosed fun j => ?_⟩
  · rw [prt_recH_eq_recH_part S st t, S.exists_pow_eq_localArtinSymbol_iff]
    filter_upwards [k, tor, u, i.up_part t t' (by simp), prt_pow_of_isStable S' P'.stable t' (e ▸ le) (x := fun m => up F F' m ((1 : ℕ → GQ) m) (x m))
      (by rw [← i.limitTorusMap_localArtinSymbol, q, map_one]) (c + j)] with m k tor u v ⟨y, b, q⟩
    obtain ⟨z, q⟩ := k.root (by rintro _ ⟨z, rfl⟩; exact ⟨_, (u z).symm⟩) tor b (q.trans (v _).symm)
    exact ⟨_, by rw [← q, map_pow]⟩
  have : ∀ᶠ m in NatHyperfilter, ∃ z : _ × _, up F F' m 1 z.1 * z.2 ^ p ^ j = part (T' m) (x m) := by
    filter_upwards [k, tor, u, prt_pow_of_isStable S' P'.stable t' (e ▸ le) (x := (fun m => up F' F' m (s m) (x m)) / x)
      (by rw [map_div, ← a, q, div_self', map_one]) (r + c + j)] with m k tor u ⟨y, b, q⟩
    exact k.near (by rintro _ ⟨z, rfl⟩; exact ⟨_, (u z).symm⟩) tor b rfl (by rw [q, u, Pi.div_apply, map_div])
  obtain ⟨z, q⟩ := skolem.1 this
  refine ⟨_, ⟨_, i.limitTorusMap_localArtinSymbol fun m => (z m).1⟩, S'.localArtinSymbol fun m => (z m).2, ?_⟩
  rw [prt_recH_eq_recH_part S' P'.stable t', ← map_pow, ← map_mul]; exact localArtinSymbol_congr _ q

theorem fixed (le : V ⊆ S.set) (fx : ∀ w ∈ V, w.IsFixed) : (∀ x, inc S S' x = 1 → prt S V x = 1) ∧ ∀ x, h.act S' x = x → ∃ y, inc S S' y = prt S' V x :=
  h.bounded e st le fun _ t => fixed_torsion S' t (e ▸ le) fx

variable (ok : ∀ w ∈ S, w ∈ V → w.IsFixed ∨ w.D ⊓ F.G ≤ F'.G)
include ok

theorem both : (∀ x, inc S S' x = 1 → prt S V x = 1) ∧ ∀ x, h.act S' x = x → ∃ y, inc S S' y = prt S' V x := by
  let X := {w : Place p | w.IsFixed}
  have x (g : 𝔾 p) (w) : g • w ∈ X ↔ w ∈ X := by simp [X, Place.IsFixed]
  have a := h.fixed e (V := S.set ∩ V ∩ X) (fun g k w m => ⟨⟨S.isLevel.stable g k w m.1.1, st g k w m.1.2⟩, (x g w).2 m.2⟩) (fun _ m => m.1.1) fun _ m => m.2
  have b := h.split e (V := (S.set ∩ V) \ X) (fun g k w m => ⟨⟨S.isLevel.stable g k w m.1.1, st g k w m.1.2⟩, mt (x g w).1 m.2⟩)
    fun w m => (ok w m.1.1 m.1.2).resolve_left m.2
  have c {F' : Fld E} (S' : F'.Lev) (e : S'.set = S.set) (x) : prt S' V x = prt S' (S.set ∩ V ∩ X) x * prt S' ((S.set ∩ V) \ X) x := S'.ext_proj fun v => by
    have : v.1.place ∈ S.set := e.le (S'.mem_primes.1 v.2)
    by_cases k : v.1.place ∈ X <;> simp [proj_prt_eq_ite, k, this]
  exact ⟨fun x k => by rw [c S rfl, a.1 x k, b.1 x k, mul_one], fun x k =>
    let ⟨y, a⟩ := a.2 x k; let ⟨z, b⟩ := b.2 x k; ⟨y * z, by rw [map_mul, a, b, c S' e]⟩⟩

theorem inj {x} (k : prt S' V (inc S S' x) = 1) : prt S V x = 1 := by
  simpa [part_part_eq_part_inter] using (h.both e st ok).1 _ ((limH_prt_comm h.le e st x).trans k)

theorem inv {x} (k : prt S' V (h.act S' x) = prt S' V x) : ∃ y, inc S S' y = prt S' V x := by
  simpa [part_part_eq_part_inter] using (h.both e st ok).2 _ ((h.act_prt_comm st x).trans k)

end ArtinAllFields.StageFunctoriality.IsCyc
