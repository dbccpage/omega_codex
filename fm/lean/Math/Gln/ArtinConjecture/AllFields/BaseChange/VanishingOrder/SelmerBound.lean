import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.TruncatedPolynomials
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
noncomputable section
namespace ArtinAllFields.BaseChange₃.Probe
open ArtinSoluble Fld DiscreteCohomology Dual Module Q
variable {p m : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {R : Type} [CommRing R]

def rep (χ : F.G →* R) : Representation R F.G R := (Algebra.lmul R R).toMonoidHom.comp χ
@[simp] theorem rep_apply (χ : F.G →* R) (g x) : rep χ g x = χ g * x := rfl

theorem isPairing (hp : (p : R) = 0) {χ χ' : F.G →* R} (h : ∀ g, χ g * χ' g = 1) : IsPairing (rep χ) (rep χ') AddMonoidHom.mul := by
  have t (a : R) : p ^ 1 • a = 0 := by simp [hp]
  refine ⟨⟨1, t⟩, fun g x y => ?_⟩
  rw [pmul_eq_of_cast t (k := 1), one_smul]
  · show χ g * x * (χ' g * y) = x * y
    rw [mul_mul_mul_comm, h, one_mul]
  · rw [Nat.cast_one, ← map_one (PadicInt.toZModPow 1), ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
    exact F.mu g g.2

theorem isReps {u : S.primes → Place p} (h : ∀ v, F.prime (u v) = v) : IsReps F.G S.set u where
  mem v := S.prime_mem_primes.1 (h v ▸ v.2)
  surj w hw := ⟨⟨_, S.prime_mem_primes.2 hw⟩, F.prime_eq_iff.1 (by rw [h])⟩
  inj i j g hg e := Subtype.ext (by rw [← h i, ← h j, ← e, F.prime_smul hg])

theorem exists_open {P : F.G → Prop} (h : ∀ᶠ g in nhds 1, P g) : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g : F.G, ↑g ∈ U → P g := by
  obtain ⟨t, ht, k⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨o, a, b, c⟩ := mem_nhds_iff.1 ht
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨U, fun g hg => k (a (hU hg))⟩

theorem mem_rankOneForms_of_cocycle {χ : F.G →* R} {H : Subgroup (𝔾 p)} {h : F.G → R} (mul : ∀ a b : F.G, ↑a ∈ H → ↑b ∈ H → h (a * b) = h a + χ a * h b)
    (c : ∀ᶠ g : F.G in nhds 1, ↑g ∈ H → h g = 0) : h ∈ Z1 (rep χ) H :=
  ⟨(exists_open c).imp fun U k a u ha hu e => by rw [mul a u ha hu, k u e hu]; simp, mul⟩

theorem mem_Z1S_of_unramified_cocycle {χ : F.G →* R} {h : F.G → R} (mul : ∀ a b, h (a * b) = h a + χ a * h b) (c : IsLocallyConstant h)
    (u : ∀ w ∉ S, ∀ g : F.G, ↑g ∈ w.I → h g = 0) : h ∈ Z1S (rep χ) S.set :=
  ⟨mem_rankOneForms_of_cocycle (fun a b _ _ => mul a b) ((c.eventually_eq 1).mono fun g e _ => e.trans (by simpa using mul 1 1)), u⟩

theorem van_smul {a : F.G → R} (ha : a ∈ S.homs R) {w w' : Place p} (e : F.prime w = F.prime w') (h : Van a w) : Van a w' := by
  obtain ⟨c, hc, rfl⟩ := F.prime_eq_iff.1 e
  intro g hg
  have := ha.1 (⟨c, hc⟩ * g * ⟨c, hc⟩⁻¹) ⟨c, hc⟩
  rwa [h (⟨c, hc⟩ * g * ⟨c, hc⟩⁻¹) (Place.conj_mem_D_smul.2 hg), inv_mul_cancel_right, ha.1, zero_add, add_eq_left] at this

theorem cup_smul {a b : F.G → ZMod p} (ha : a ∈ S.homs _) (hb : b ∈ S.homs _) {w : Place p} (hw : w ∈ S) :
    cup w a b = cup (F.prime w).place a b := by
  have z {a} (ha : a ∈ S.homs (ZMod p)) : a ∈ Z1S (rep 1) S.set :=
    have k := S.mem_homs_zmod.1 ha
    mem_Z1S_of_unramified_cocycle (by simp [ha.1]) ((IsLocallyConstant.iff_continuous _).2 k.2.1) k.2.2
  have k (u : S.primes → Place p) (h : ∀ v, F.prime (u v) = v) : ∑ v, cup (u v) a b = 0 :=
    sum_pair (K := F.K) (E.complex.mono F.le) S.isLevel (isReps h) (isPairing (by simp) (by simp)) (z ha) (z hb)
  obtain ⟨o, ho⟩ : ∃ o : S.primes, F.prime w = o := ⟨⟨_, S.prime_mem_primes.2 hw⟩, rfl⟩
  have := (k (fun v => if v = o then w else v.1.place) fun v => by split_ifs <;> simp [*]).trans (k (·.1.place) (by simp)).symm
  rwa [← sub_eq_zero, ← Finset.sum_sub_distrib, Fintype.sum_eq_single o fun v h => by simp [h], if_pos rfl, sub_eq_zero, ← ho] at this

theorem place_mem_P {w : Place p} : (F.prime w).place ∈ E.P ↔ w ∈ E.P := by
  rw [← F.mover_smul]; exact (E.isPrimeSet_P (K := F.G) F.le).1.smul_mem_iff (F.mover_mem w)

theorem onLine_of_place {a l : F.G → ZMod p} (ha : a ∈ S.homs _) (hl : l ∈ S.homs _) {w : Place p} (hw : w ∈ S)
    (h : OnLine a l (F.prime w).place) : OnLine a l w :=
  ⟨fun k => (cup_smul ha hl hw).trans (h.1 (place_mem_P.2 k)),
    fun k => (h.2 (mt place_mem_P.1 k)).imp fun c => van_smul (sub_mem ha (Submodule.smul_mem _ c hl)) (by simp)⟩

structure Arc (χ : F.G →* Q p m) (t : F.G → ZMod p) (k : S.primes → ℕ) (l : S.primes → F.G → ZMod p) where
  c : F.G → Q p m
  d : S.primes → F.G → Q p m
  c_mem : c ∈ Z1S (rep χ) S.set
  d_mem : ∀ v, d v ∈ Z1 (rep χ) v.1.place.D
  eq : ∀ g, χ g = 1 + s * c g
  low_c : ∀ g, low (c g) = t g
  c_eq : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → c g = s ^ k v * d v g
  low_d : ∀ (v : S.primes) (g : F.G), ↑g ∈ v.1.place.D → low (d v g) = l v g

structure Rigid (t : F.G → ZMod p) (l : S.primes → F.G → ZMod p) : Prop where
  ne : ∀ v, ¬ Van (l v) v.1.place
  line : ∀ a ∈ S.homs (ZMod p), (∀ v, OnLine a (l v) v.1.place) → ∃ c : ZMod p, a = c • t

variable (S) in
theorem exists_P : ∃ v : S.primes, v.1.place ∈ E.P :=
  let ⟨_, h⟩ := E.P_nonempty; ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.2 (E.P_subset h))⟩, place_mem_P.2 h⟩
variable (S) in
theorem exists_not_P : ∃ v : S.primes, v.1.place ∉ E.P :=
  let ⟨_, h⟩ := E.nonempty_Pbar; ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.2 h.1)⟩, mt place_mem_P.1 h.2⟩

namespace Arc
variable {χ χ' : F.G →* Q p m} {t : F.G → ZMod p} {k : S.primes → ℕ} {l : S.primes → F.G → ZMod p} (A : Arc χ t k l) (A' : Arc χ' (-t) k (-l))
  (r : Rigid t l) (B : IsPairing (rep χ) (rep χ') AddMonoidHom.mul) {v : S.primes} {x : Q p m}

def ob (v : S.primes) : Z1S (rep χ) S.set →ₗ[Q p m] Q p m where
  toFun h := pair v.1.place AddMonoidHom.mul h.1 (A'.d v)
  map_add' a b := pair_add_left (K := F.K) B (Z1_anti le_top a.2.1) (Z1_anti le_top b.2.1) (A'.d_mem v)
  map_smul' x a := pair_map (K := F.K) B (Z1_anti le_top a.2.1) (A'.d_mem v) B.tors (.mulLeft x) _ _ _ fun _ _ _ _ => mul_assoc ..

theorem pair_eq_mul_ob (h : Z1S (rep χ) S.set) (f : F.G → Q p m) (e : ∀ g : F.G, ↑g ∈ v.1.place.D → f g = x * A'.d v g) :
    pair v.1.place AddMonoidHom.mul h.1 f = x * A'.ob B v h :=
  pair_map (K := F.K) B (Z1_anti le_top h.2.1) (A'.d_mem v) B.tors (.mulLeft x) _ _ _ fun _ g _ hg => by
    rw [e g hg]; exact mul_left_comm ..

theorem ob_eq_zero_of_mem_B1 {h : Z1S (rep χ) S.set} (b : h.1 ∈ B1 (rep χ) v.1.place.D) : A'.ob B v h = 0 :=
  pair_eq_zero_left (K := F.K) B b (A'.d_mem v)

include r in
theorem cancel (h : ∀ g : F.G, ↑g ∈ v.1.place.D → x * A.d v g = 0) : x = 0 := by
  by_contra c
  exact r.ne v fun g hg => by_contra fun e => c ((Q.isUnit (A.low_d v g hg ▸ e)).mul_left_eq_zero.1 (h g hg))

include A r in
theorem ann (h : ∀ g : F.G, ↑g ∈ v.1.place.D → χ g * x = x) : s ^ (k v + 1) * x = 0 :=
  A.cancel r fun g hg => by have := h g hg; rw [A.eq, A.c_eq v g hg] at this; linear_combination this

include A r in
theorem socle (hm : m ≠ 0) (h : Z1S (rep χ) S.set) (hs : ∀ g, s * h.1 g = 0) (hP : ∀ v, A'.ob B v h = 0)
    (hZ : ∀ v : S.primes, v.1.place ∉ E.P → h.1 ∈ B1 (rep χ) v.1.place.D) : h.1 ∈ B1 (rep χ) ⊤ := by
  have mul (a b) : top (h.1 (a * b)) = top (h.1 a) + top (h.1 b) := by
    rw [h.2.1.2 a b trivial trivial, map_add, rep_apply, mul_comm (χ a), Q.top_mul (hs b), A.eq]; simp
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, (fun g => top (h.1 g)) = c • t := by
    refine r.line _ (S.mem_homs_zmod.2 ⟨mul, ?_, fun w hw g hg => by rw [h.2.2 w hw g hg, map_zero]⟩) fun v => ⟨fun _ => ?_, fun hv => ?_⟩
    · obtain ⟨U, hU⟩ := h.2.1.1
      refine (IsLocallyConstant.comp ((IsLocallyConstant.iff_exists_open h.1).2 fun a => ?_) top).continuous
      exact ⟨{g | ((a⁻¹ * g : F.G) : 𝔾 p) ∈ U}, U.isOpen.preimage (by fun_prop), by simp, fun g hg => by simpa using hU a _ trivial trivial hg⟩
    · refine (pair_map (K := F.K) B (Z1_anti le_top h.2.1) (A'.d_mem v) ⟨1, by simp⟩ (-top) _ _ _ fun a b _ hb => ?_).trans
        ((congrArg _ (hP v)).trans (map_zero _))
      simp [Q.top_mul (hs a), A'.low_d v b hb]
    · obtain ⟨x, hx⟩ := hZ v hv
      have e (g : F.G) (hg : ↑g ∈ v.1.place.D) : h.1 g = s ^ (k v + 1) * x * A.d v g := by rw [hx g hg, rep_apply, A.eq, A.c_eq v g hg]; ring
      have z : s * (s ^ (k v + 1) * x) = 0 := A.cancel r (v := v) fun g hg => by rw [mul_assoc, ← e g hg, hs]
      exact ⟨top (s ^ (k v + 1) * x), fun g hg => by simp [e g hg, Q.top_mul z, A.low_d v g hg]⟩
  refine ⟨s ^ (m - 1) * (c.val : Q p m), fun g _ => ?_⟩
  have : h.1 g - s ^ m * ((c.val : Q p m) * A.c g) = 0 := Q.eq_zero (by linear_combination hs g - c.val * A.c g * s_pow (p := p) (m := m))
    (by rw [map_sub, top_pow_mul, congrFun hc g, map_mul, map_natCast, A.low_c]; simp)
  rw [← pow_sub_one_mul hm] at this
  rw [rep_apply, A.eq]; linear_combination this

include A r in
theorem mem_B1 (hm : ∀ v, k v < m) (h : Z1S (rep χ) S.set) (hP : ∀ v, A'.ob B v h = 0)
    (hZ : ∀ v : S.primes, v.1.place ∉ E.P → h.1 ∈ B1 (rep χ) v.1.place.D) : h.1 ∈ B1 (rep χ) ⊤ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (s ^ n : Q p m) • h.1 = 0 := ⟨m + 1, by rw [s_pow, zero_smul]⟩
  induction n generalizing h with
  | zero => rw [pow_zero, one_smul] at hn; rw [hn]; exact zero_mem _
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih ((s : Q p m) • h) (fun v => by rw [map_smul, hP, smul_zero])
      (fun v hv => Submodule.smul_mem _ _ (hZ v hv)) (by rwa [pow_succ, mul_smul] at hn)
    replace hy (g : F.G) (_ : True) : s * h.1 g = χ g * y - y := hy g trivial
    obtain ⟨o, ho⟩ := exists_not_P S
    obtain ⟨x, hx⟩ : ∃ x : Q p m, ∀ g : F.G, ↑g ∈ o.1.place.D → h.1 g = χ g * x - x := by exact hZ o ho
    obtain ⟨z, hz⟩ := pow_dvd (i := 1) (Nat.succ_le_succ (hm o))
      (A.ann r (v := o) (x := y - s * x) fun g hg => by linear_combination s * hx g hg - hy g trivial)
    let b : Z1S (rep χ) S.set := y • ⟨A.c, A.c_mem⟩
    have hb (H) : b.1 ∈ B1 (rep χ) H := ⟨x + z, fun g _ => show y * A.c g = _ by rw [rep_apply, A.eq]; linear_combination A.c g * hz⟩
    exact (Submodule.sub_mem_iff_left _ (hb _)).1 (A.socle A' r B (hm o).ne_bot (h - b)
      (fun g => show s * (h.1 g - y * A.c g) = 0 by linear_combination hy g trivial + y * A.eq g)
      (fun v => by rw [map_sub, hP, A'.ob_eq_zero_of_mem_B1 B (hb _), sub_zero]) fun v hv => sub_mem (hZ v hv) (hb _))

include A A' r B in
theorem finrank_le (hm : ∀ v, k v < m) :
    finrank (ZMod p) ((MatRep.ofChar χ.toHomUnits).H1 (PowerSeries (ZMod p)) S.set (S.set \ E.P) (Q p m)) + 2 ≤ ∑ v, (k v + 1) := by
  classical
  obtain ⟨o, ho⟩ := exists_not_P S
  obtain ⟨o', ho'⟩ := exists_P S
  have rp := isReps (S := S) (u := (·.1.place)) (by simp)
  have st (g : F.G) (z) (h : z ∈ S.set \ E.P) : g • z ∈ S.set \ E.P := (IsBalanced.xi F.le S.isLevel).stable g g.2 z h
  have mem (v : S.primes) (h : v.1.place ∉ E.P) : v.1.place ∈ S.set \ E.P := ⟨rp.mem v, h⟩
  have act (g x) : (MatRep.ofChar χ.toHomUnits).tensor (Q p m) g x () = χ g * x () := by simp [Matrix.mulVec, dotProduct]
  generalize MatRep.ofChar χ.toHomUnits = ρ at act
  have sy (b : ρ.H1 (PowerSeries (ZMod p)) S.set (S.set \ E.P) (Q p m)) := mem_symbols.1 b.2
  generalize ρ.H1 (PowerSeries (ZMod p)) S.set (S.set \ E.P) (Q p m) = H at sy
  by_cases fin : FiniteDimensional (ZMod p) H
  swap
  · rw [finrank_of_not_finite fin]
    exact le_trans (by omega) (Finset.add_le_sum (f := fun v => k v + 1) (by simp) (Finset.mem_univ o) (Finset.mem_univ o') (by rintro rfl; exact ho ho'))
  have := Module.finite_of_finite (ZMod p) (M := H)
  obtain ⟨c, hc⟩ : ∃ c : H →+ Z1S (rep χ) S.set, ∀ b g, (c b).1 g = b.1 (o.1.place, g • o.1.place) () := by
    refine ⟨.mk' (fun b => ⟨fun g => b.1 (o.1.place, g • o.1.place) (), ?_⟩) ?_, fun _ _ => rfl⟩
    swap; exact fun _ _ => Subtype.ext rfl
    have a := (sy b).cocycle st (mem o ho)
    refine mem_Z1S_of_unramified_cocycle (fun g h => by rw [← act]; exact congrFun (a.mul g h) ()) ((a.cont.apply ()).isLocallyConstant (n := m + 1) fun f hf x => ?_)
      fun w hw g hg => congrFun (a.unr g ⟨w, hw, hg⟩) ()
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
    exact mul_eq_zero_of_left (mk_eq_zero.2 hf) x
  have loc (b) (v : S.primes) (hv : v.1.place ∉ E.P) (g : F.G) (hg : ↑g ∈ v.1.place.D) :
      (c b).1 g = χ g * b.1 (v.1.place, o.1.place) () - b.1 (v.1.place, o.1.place) () := by
    rw [hc, (sy b).cocycle_eq st (mem o ho) (mem v hv), show g • v.1.place = v.1.place from hg, Pi.sub_apply, act]
  have obZ (b v hv) : A'.ob B v (c b) = 0 := A'.ob_eq_zero_of_mem_B1 B ⟨_, loc b v hv⟩
  obtain ⟨N, hN⟩ : ∃ N : AddSubgroup (H × Q p m), ∀ x, x ∈ N ↔ ∀ g, (c x.1).1 g = χ g * x.2 - x.2 :=
    ⟨((Z1S (rep χ) S.set).subtype.toAddMonoidHom.comp (c.comp (.fst H (Q p m)))).eqLocus ((cobd (rep χ)).toAddMonoidHom.comp (.snd _ _)), fun _ => by exact funext_iff⟩
  rw [← Fintype.sum_subtype_add_sum_subtype fun v : S.primes => v.1.place ∈ E.P]
  refine Q.count _ _ (fun v => (A'.ob B v.1).toAddMonoidHom.comp c) N
    (fun v => .mk' (fun x => x.1.1 (v.1.1.place, o.1.place) () - x.2) fun _ _ => add_sub_add_comm ..) ⟨o', ho'⟩ (hm _).le
    (fun v b => ?_) (fun b => ?_) ((hN _).2 fun g => ?_) (fun b h => ?_) (fun v x hx => ?_) fun x hx h => ?_
  · exact (A'.pair_eq_mul_ob B (c b) (fun g => χ' g * 1 - 1) fun g hg => by rw [A'.eq, A'.c_eq _ g hg]; ring).symm.trans
      (pair_eq_zero_right (K := F.K) B (Z1_anti le_top (c b).2.1) ⟨1, fun _ _ => rfl⟩)
  · have := sum_pair (K := F.K) (E.complex.mono F.le) S.isLevel rp B (c b).2 A'.c_mem
    rwa [Fintype.sum_congr _ _ fun v => A'.pair_eq_mul_ob B (c b) _ (A'.c_eq v), ← Fintype.sum_subtype_add_sum_subtype fun v : S.primes => v.1.place ∈ E.P,
      Fintype.sum_eq_zero (α := {v : S.primes // v.1.place ∉ E.P}) _ fun v => mul_eq_zero_of_right (s ^ k v.1) (obZ b v.1 v.2), add_zero] at this
  · rw [map_zero, A.eq]; show (0 : Q p m) = _; linear_combination -A.c g * s_pow (p := p) (m := m)
  · obtain ⟨y, hy⟩ := A.mem_B1 A' r B hm (c b) (fun v => if hv : _ then h ⟨v, hv⟩ else obZ b v hv) fun v hv => ⟨_, loc b v hv⟩
    exact ⟨y, (hN _).2 fun g => hy g trivial⟩
  · exact A.ann r fun g hg => by rw [AddMonoidHom.mk'_apply]; linear_combination (hN x).1 hx g - loc x.1 v.1 v.2 g hg
  · have e (v : S.primes) (hv : v.1.place ∉ E.P) : x.1.1 (v.1.place, o.1.place) () = x.2 := sub_eq_zero.1 (h ⟨v, hv⟩)
    have y : x.2 = 0 := by rw [← e o ho, (sy _).self]; rfl
    refine Prod.ext (Subtype.ext ((sy _).ext (sy 0) st (mem o ho) (fun g => funext fun _ => ?_) fun z hz => ⟨⟨_, F.mover_mem z⟩, funext fun _ => ?_⟩)) y
    · exact (hc _ g).symm.trans (((hN x).1 hx g).trans (by simp [y]))
    · rw [Subgroup.mk_smul, F.mover_smul]
      exact (e ⟨_, S.prime_mem_primes.2 hz.1⟩ (mt place_mem_P.1 hz.2)).trans y
end Arc
end ArtinAllFields.BaseChange₃.Probe
