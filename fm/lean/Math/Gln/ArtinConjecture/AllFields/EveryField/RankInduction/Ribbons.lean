import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
namespace ArtinAllFields.EF
open LocalRingUniversalProperty
variable {R U R' U' : Type} [CommRing R] [CommRing U] [CommRing R'] [CommRing U'] {J J' 𝔭 𝔮 : Ideal R} {w r a b : R}

theorem mem_sat (h : 𝔭.IsPrime) : r ∈ sat J 𝔭 ↔ ∃ u ∉ 𝔭, u * r ∈ J := sat_iff h
theorem le_sat (h : 𝔭.IsPrime) : J ≤ sat J 𝔭 := fun _ m => (mem_sat h).2 ⟨1, h.one_notMem, of_eq m⟩
theorem sat_mono (h : J ≤ J') (l : 𝔮 ≤ 𝔭) : sat J 𝔭 ≤ sat J' 𝔮 := Ideal.span_mono fun _ ⟨u, a, b⟩ => ⟨u, mt (@l u) a, h b⟩
theorem sat_le (h : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : sat J 𝔭 ≤ 𝔮 := Ideal.span_le.2 fun _ ⟨u, a, b⟩ => (h.mem_or_mem (l b)).resolve_left (mt (@l' u) a)
theorem RegAt.le (h : RegAt J 𝔭) : J ≤ 𝔭 := have ⟨_, _, _, _, _, g⟩ := exists_germ h; g.le
theorem RegAt.isPrime_sat (h : RegAt J 𝔭) : (sat J 𝔭).IsPrime := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ h
  exact (Ideal.ext fun _ => g.ker : RingHom.ker φ = sat J 𝔭) ▸ RingHom.ker_isPrime φ
theorem RegAt.sat_eq (h : RegAt J 𝔭) (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : sat J 𝔮 = sat J 𝔭 := 
  (sat_le h.isPrime_sat (le_sat h.1) (sat_le q l l')).antisymm (sat_mono le_rfl l')
theorem RegAt.mono (h : RegAt J 𝔭) (q : 𝔮.IsPrime) (l : J ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : RegAt J 𝔮 := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ h
  have p := g.isPrime q l l'
  have := RegularLocalRings.isRegularRing A
  have k := germ_bot p
  refine (IsGerm.regAt (φ := (algebraMap A (Localization.AtPrime (𝔮.map φ))).comp φ) ⟨q, k.unit.trans (g.mem_prime q l l').not, fun x => ?_, fun {r} => ?_⟩).2 inferInstance
  · obtain ⟨y, z, hz, e⟩ := k.surj x
    obtain ⟨⟨a, u, hu, ea⟩, b, v, hv, eb⟩ := And.intro (g.surj y) (g.surj z)
    refine ⟨v * a, u * b, q.mul_notMem (mt (@l' u) hu) ?_, by simp only [RingHom.comp_apply, map_mul, ← ea, ← eb, ← e]; ring⟩
    rw [← g.mem_prime q l l', ← eb]
    rwa [Ideal.unit_mul_mem_iff_mem _ (g.unit.2 hv)]
  · rw [h.sat_eq q l l', ← g.ker]; simp
theorem RegAt.congr (h : RegAt J 𝔭) (l : J ≤ sat J' 𝔭) (l' : J' ≤ sat J 𝔭) : RegAt J' 𝔭 := by
  obtain ⟨A, _, a, _, φ, g⟩ := exists_germ h
  exact (IsGerm.regAt (φ := φ) ⟨g.1, g.2, g.3, (sat_sat g.1 l).antisymm (sat_sat g.1 l') ▸ g.4⟩).2 a
theorem RegAt.hartogs (h : RegAt J 𝔭) (q : J.IsPrime) {Φ} (hΦ : IsRat J Φ) (H : InCodimOne J 𝔭 (DefAt Φ)) : DefAt Φ 𝔭 := by
  obtain ⟨A, _, _, _, φ, g⟩ := exists_germ h
  have := RegularLocalRings.ufd A
  have z {r} : φ r = 0 ↔ r ∈ J := ⟨fun e => sat_le q le_rfl h.le (g.ker.1 e), g.zero⟩
  obtain ⟨a, b, hb, e⟩ := hΦ
  obtain ⟨y, x, c, cop, ey, ex⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ (z.not.2 hb) (φ a)
  obtain ⟨c0, y0⟩ := mul_ne_zero_iff.1 (ey ▸ z.not.2 hb)
  replace e (a' b') : Φ a' b' ↔ φ a' * y = x * φ b' := by
    rw [e, ← z, map_sub, sub_eq_zero, map_mul, map_mul, ← ex, ← ey, mul_left_comm, mul_assoc, mul_right_inj' c0]
  obtain ⟨y, rfl⟩ : IsUnit y := by_contra fun n => by
    obtain ⟨π, ir, d⟩ := WfDvdMonoid.exists_irreducible_factor n y0
    have := (Ideal.span_singleton_prime ir.ne_zero).2 ir.prime
    let 𝔮 := (Ideal.span {π}).comap φ
    have m {r} : r ∈ 𝔮 ↔ π ∣ φ r := Ideal.mem_span_singleton
    have l : J ≤ 𝔮 := fun r k => by simp [m, z.2 k]
    have l' : 𝔮 ≤ 𝔭 := fun r k => by_contra fun n => ir.not_isUnit (isUnit_of_dvd_unit (m.1 k) (g.unit.2 n))
    suffices codim J 𝔮 ≤ 1 by
      obtain ⟨a', b', hb', k⟩ := H 𝔮 inferInstance l l' this
      exact ir.not_isUnit (cop d ((ir.prime.dvd_or_dvd ((e _ _).1 k ▸ d.mul_left _)).resolve_right (m.not.1 hb')))
    have := Ideal.isPrime_map_quotientMk_of_isPrime l
    refine (Ideal.height_le_iff (n := 1)).2 fun Q _ lt => ?_
    suffices Q = ⊥ by simp [this]
    let P := Q.comap (Ideal.Quotient.mk J)
    have lP : J ≤ P := fun r k => by simp [P, Ideal.Quotient.eq_zero_iff_mem.2 k]
    have lq : P ≤ 𝔮 := fun r k => (Ideal.mem_quotient_iff_mem l).1 (lt.le k)
    refine eq_bot_iff.2 (Ideal.Quotient.mk_surjective.forall.2 fun r k => Ideal.Quotient.eq_zero_iff_mem.2 (z.1 (by_contra fun n => ?_)))
    obtain ⟨ρ, mρ, pρ⟩ := (g.isPrime inferInstance lP (lq.trans l')).exists_mem_prime_of_ne_bot fun e => n (e.le (Ideal.mem_map_of_mem (I := P) φ k))
    have := ir.dvd_symm pρ.irreducible (Ideal.mem_span_singleton.1 (Ideal.map_le_iff_le_comap.2 lq mρ))
    exact lt.not_ge (Ideal.map_le_iff_le_comap.2 fun s k => (g.mem_prime inferInstance lP (lq.trans l')).1 (Ideal.mem_of_dvd _ (this.trans (m.1 k)) mρ))
  obtain ⟨r, u, hu, k⟩ := g.surj (x * y⁻¹)
  exact ⟨r, u, hu, (e _ _).2 (by rw [← k, mul_assoc, Units.inv_mul_cancel_right, mul_comm])⟩

variable {I : ℕ → Ideal R} {G : ℕ → Ideal U} {Y : Ideal U} {m : ℕ}
theorem FlatAt.mono (h : FlatAt w I 𝔭) (l : 𝔮 ≤ 𝔭) : FlatAt w I 𝔮 := fun k r m => (h k r m).imp fun u h => ⟨mt (@l u) h.1, h.2⟩

namespace IsRibbon
variable (h : IsRibbon w I J)
include h
theorem pow_mul (m k r) : w ^ m * r ∈ I (m + k) ↔ r ∈ I k := by
  induction m with
  | zero => simp
  | succ m ih => rwa [add_right_comm, pow_succ', mul_assoc, h.mul]
theorem le_sat (f : FlatAt w I 𝔭) (q : 𝔭.IsPrime) (m k) : I m ≤ sat (I k ⊔ .span {w ^ m}) 𝔭 := by
  intro r hr
  rw [sat_sup q]
  induction m generalizing k with
  | zero => exact ⟨1, q.one_notMem, r, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, s, e⟩ := ih (max k (m + 1)) (h.anti m.le_succ hr)
    obtain ⟨v, hv, t, e'⟩ := f k s ((h.pow_mul m 1 s).1 (of_eq (sub_mem (Ideal.mul_mem_left _ u hr) (h.anti le_sup_right e))))
    exact ⟨_, q.mul_notMem hv hu, t, of_eq (add_mem (Ideal.mul_mem_left _ v (h.anti le_sup_left e)) (Ideal.mul_mem_left _ (w ^ m) e'))⟩
theorem isRat_jet (hr : r ∈ I m) : IsRat J (Jet w I m r) := by
  obtain ⟨b, hb, a, e⟩ := (sat_sup h.1).1 (h.le_sat h.flat h.1 m (m + 1) hr)
  refine ⟨a, b, hb, fun a' b' => ?_⟩
  rw [← h.one, ← h.pow_mul m, Jet]
  have := Ideal.mul_mem_left _ b' e
  exact ⟨fun k => of_eq (sub_mem this (Ideal.mul_mem_left _ b k)), fun k => h.cancel _ _ b hb (of_eq (sub_mem this k))⟩
theorem defAt_jet (hr : r ∈ I m) (f : FlatAt w I 𝔭) (q : 𝔭.IsPrime) : DefAt (Jet w I m r) 𝔭 := 
  have ⟨b, hb, a, e⟩ := (sat_sup q).1 (h.le_sat f q m (m + 1) hr); ⟨a, b, hb, of_eq e⟩

variable {f : R →+* U} (g : IsRibbon (f w) G Y) (e : Y.comap f = J) (l : I m ≤ (G m).comap f)
include g e l
theorem comap_eq {k} (hk : k ≤ m) : (G k).comap f = I k := by
  induction k with
  | zero => simp [h.zero, g.zero]
  | succ k ih =>
    ext r
    suffices r ∈ I k → (r ∈ (G (k + 1)).comap f ↔ r ∈ I (k + 1)) from
      ⟨fun a => (this ((ih (by omega)).le (g.anti k.le_succ a))).1 a, fun a => (this (h.anti k.le_succ a)).2 a⟩
    intro hr
    obtain ⟨u, hu, s, x⟩ := (sat_sup h.1).1 (h.le_sat h.flat h.1 k m hr)
    have key {R : Type} [CommRing R] {w u r s : R} {I J} (h : IsRibbon w I J) (hu : u ∉ J) (x : u * r - w ^ k * s ∈ I m) : r ∈ I (k + 1) ↔ s ∈ J := by
      rw [← h.one, ← h.pow_mul k 1]
      exact ⟨fun a => of_eq (sub_mem (Ideal.mul_mem_left _ u a) (h.anti hk x)), fun a => h.cancel _ _ u hu (of_eq (add_mem a (h.anti hk x)))⟩
    subst e
    exact (key (r := f r) (s := f s) g hu (by simpa using l x)).trans (key h hu x).symm
private theorem err_aux {u s a b} (hu : u ∉ J) (hs : u * r - w * s ∈ I (m + 1)) :
    Err w I f G m r a b ↔ Jet (f w) G m (f (u * r - w * s)) (a * f u) b := by
  subst e
  refine ⟨fun H => H u s hs, fun H u' s' hs' => g.cancel _ _ (f u) hu ?_⟩
  have := (g.mul m _).2 (l ((h.mul m (u' * s - u * s')).1 (of_eq (sub_mem (Ideal.mul_mem_left _ u hs') (Ideal.mul_mem_left _ u' hs)))))
  exact of_eq (add_mem (Ideal.mul_mem_left _ (f u') H) (Ideal.mul_mem_left _ b this)) (by simp only [map_sub, map_mul]; ring)
theorem isRat_err (hr : r ∈ J) : IsRat Y (Err w I f G m r) := by
  obtain ⟨u, hu, s, hs⟩ := h.flat (m + 1) r (h.one.ge hr)
  obtain ⟨a, b, hb, H⟩ := g.isRat_jet (l (h.anti m.le_succ hs))
  exact ⟨a, f u * b, g.1.mul_notMem (fun k => hu (e.le k)) hb, fun a' b' => by rw [err_aux h g e l hu hs, H, mul_assoc]⟩
theorem err_iff {u s a b} (hu : u ∉ J) (hs : u * r - w * s ∈ I (m + 1)) :
    Err w I f G m r a b ↔ Jet (f w) G m (f (u * r - w * s)) (a * f u) b := err_aux h g e l hu hs
theorem defAt_err (hr : r ∈ J) {𝔭 : Ideal U} (q : 𝔭.IsPrime) (hY : Y ≤ 𝔭) (a : FlatAt w I (𝔭.comap f)) (b : FlatAt (f w) G 𝔭) :
    DefAt (Err w I f G m r) 𝔭 := by
  obtain ⟨u, hu, s, hs⟩ := a (m + 1) r (h.one.ge hr)
  obtain ⟨a, b, hb, H⟩ := g.defAt_jet (l (h.anti m.le_succ hs)) b q
  exact ⟨a, f u * b, q.mul_notMem hu hb, (h.err_iff g e l (fun k => hu (hY (e.ge k))) hs).2 (of_eq (Ideal.mul_mem_left _ (f u) H))⟩
theorem le_succ_iff : I (m + 1) ≤ (G (m + 1)).comap f ↔ ∀ r ∈ J, Err w I f G m r 0 1 := 
  ⟨fun H r _ u s k => of_eq (Ideal.mem_comap.1 (H k)), fun H r k => by simpa [Jet] using H r (h.one.le (h.anti m.succ_pos k)) 1 0 (of_eq k)⟩
theorem exists_err [IsNoetherianRing (R ⧸ I (m + 1))] [IsNoetherianRing (U ⧸ G (m + 1))] :
    ∃ b ∉ Y, ∃ ν : J →ₛₗ[(Ideal.Quotient.mk Y).comp f] U ⧸ Y, ∀ (r : J) a, Err w I f G m r a b ↔ ν r = Ideal.Quotient.mk Y a := by
  obtain ⟨u, hu, A⟩ := uniform h.1 (h.le_sat h.flat h.1 1 (m + 1))
  obtain ⟨v, hv, B⟩ := uniform g.1 (g.le_sat g.flat g.1 m (m + 1))
  simp only [LocalRingUniversalProperty.mem_sup, h.one, pow_one] at A B
  choose s hs using fun r : J => A r r.2
  choose t ht using fun r => B _ (Ideal.mem_comap.1 (l (h.anti m.le_succ (hs r))))
  have fu : f u ∉ Y := fun k => hu (e.le k)
  have key {r} (s t) (hs : u * r - w * s ∈ I (m + 1)) (ht : v * f (u * r - w * s) - f w ^ m * t ∈ G (m + 1)) (a) :
      Err w I f G m r a (f u * v) ↔ Ideal.Quotient.mk Y t = Ideal.Quotient.mk Y a := by
    rw [h.err_iff g e l hu hs, Ideal.Quotient.eq, ← g.one, ← g.pow_mul m, Jet]
    exact ⟨fun k => g.cancel _ _ _ fu (of_eq (sub_mem k (Ideal.mul_mem_left _ (f u) ht))), fun k => of_eq (Ideal.mul_mem_left _ (f u) (add_mem ht k))⟩
  have k (r) := key _ _ (hs r) (ht r)
  refine ⟨_, g.1.mul_notMem fu hv, ⟨⟨fun r => Ideal.Quotient.mk Y (t r), fun x y => (k _ (t x + t y)).1 ?_⟩, fun c x => (k _ (f c * t x)).1 ?_⟩, k⟩
  · exact (key (r := x.1 + y.1) (s x + s y) (t x + t y) (of_eq (add_mem (hs x) (hs y))) (of_eq (add_mem (ht x) (ht y)) (by simp only [map_add, map_sub, map_mul]; ring)) _).2 rfl
  · exact (key (r := c * x.1) (c * s x) (f c * t x) (of_eq (Ideal.mul_mem_left _ c (hs x))) (of_eq (Ideal.mul_mem_left _ (f c) (ht x)) (by simp only [map_sub, map_mul]; ring)) _).2 rfl
theorem err_map {I' : ℕ → Ideal R'} {G' : ℕ → Ideal U'} {f' : R' →+* U'} {w' r a b} (φ : R' →+* R) (ψ : U' →+* U)
    (c : ∀ x, ψ (f' x) - f (φ x) ∈ G (m + 1)) (hw : φ w' - w ∈ I (m + 1)) (hw' : f (φ w') = f w)
    (lI : I' (m + 1) ≤ (I (m + 1)).comap φ) (lG : G' (m + 1) ≤ (G (m + 1)).comap ψ) (fl : FlatAt w' I' (J.comap φ)) (hr : r ∈ I' 1)
    (H : Err w' I' f' G' m r a b) : Err w I f G m (φ r) (ψ a) (ψ b) := by
  obtain ⟨u, hu, s, hs⟩ := fl (m + 1) r hr
  rw [h.err_iff (u := φ u) (s := φ s) g e l hu (of_eq (add_mem (Ideal.mem_comap.1 (lI hs)) (Ideal.mul_mem_left _ (φ s) hw)) (by simp only [map_sub, map_mul]; ring)),
    Jet, ← Ideal.Quotient.eq_zero_iff_mem]
  simpa only [map_sub, map_mul, map_pow, Ideal.Quotient.eq.2 (c _), hw'] using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 (lG (H u s hs)))
end IsRibbon

variable (hJ : RegAt J 𝔭) (hJ' : RegAt J' 𝔭)
include hJ hJ'
theorem exists_ribbon (q : J.IsPrime) (l : J' ≤ J) (hw : w ∈ J) (n : w ∉ sat (J' ⊔ 𝔭 ^ 2) 𝔭) :
    ∃ I, IsRibbon w I J ∧ FlatAt w I 𝔭 ∧ ∀ m, J' ≤ I m := by
  obtain ⟨S, -, gen, H⟩ := exists_params hJ hJ' q l hw le_rfl (le_sup_left.trans (le_sat hJ.1)) l
    fun k => n (sat_mono (sup_le_sup_left ((Ideal.mul_mono_right hJ.le).trans (sq 𝔭).ge) _) le_rfl k)
  obtain ⟨P, p, a, b, c, d⟩ := H 1 hJ.1.one_notMem 0
  have k := ribbon_of_prime hJ.1 q p b hJ.le hw c (gen.trans (sat_mono (sup_le_sup_right (sup_le a (Ideal.span_le.2 fun x m => by simpa using d x m)) _) le_rfl))
  exact ⟨_, k.1, k.2, fun m => (le_sup_of_le_left a).trans (le_sat q)⟩
theorem IsRibbon.adjust (h : IsRibbon w I J) (f : FlatAt w I 𝔭) (l : ∀ m, J' ≤ I m) (m0 : 0 < m) (ν : J →ₗ[R] R ⧸ J)
    (h0 : ∀ r : J, r.1 ∈ J' ∨ r.1 = w → ν r = 0) (hb : b ∉ 𝔭) : ∃ I', IsRibbon w I' J ∧ FlatAt w I' 𝔭 ∧ (∀ m, J' ≤ I' m) ∧
      (∀ k ≤ m, I' k = I k) ∧ ∀ (r : J) a, ν r = Ideal.Quotient.mk J a → Err w I id I' m r a b := by
  have p := hJ.1
  have q := h.1
  have hw : w ∈ J := by simpa [h.one, h.zero] using h.mul 0 1
  have lJ := (l 1).trans h.one.le
  have lK := (h.anti m.succ_pos).trans h.one.le
  obtain ⟨S, hS, gen, H⟩ := exists_params hJ hJ' q lJ hw lK (by simpa [h.one] using h.le_sat f p 1 (m + 1)) (l _) fun k => by
    obtain ⟨u, hu, k⟩ := (mem_sat p).1 (sat_sat (K := I 2 ⊔ 𝔭 * .span {w}) p (sup_le ((le_sup_of_le_left (l 2)).trans (EF.le_sat p)) (Ideal.mul_le.2 fun x hx r hr => by
      obtain ⟨u, hu, s, e⟩ := f 2 r (h.one.ge hr)
      exact (mem_sat p).2 ⟨u, hu, of_eq (Submodule.add_mem_sup (Ideal.mul_mem_left _ x e) (Ideal.mul_mem_mul (𝔭.mul_mem_left s hx) (Ideal.mem_span_singleton_self w)))⟩)) k)
    obtain ⟨y, hy, _, hx, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.1 hx
    exact hu (of_eq (add_mem hz (hJ.le (h.one.le ((h.mul 1 (u - z)).1 (of_eq hy (by linear_combination -e)))))))
  choose! t ht using fun r (k : r ∈ J) => Ideal.Quotient.mk_surjective (ν ⟨r, k⟩)
  obtain ⟨P, hP, l1, l2, n, d⟩ := H b hb fun x => w ^ (m - 1) * t x
  obtain ⟨g, fl⟩ := ribbon_of_prime p q hP l2 hJ.le hw n (gen.trans (sat_sat p (sup_le (sup_le ((le_sup_of_le_left l1).trans (EF.le_sat p))
    (Ideal.span_le.2 fun x k => (sat_sup p).2 ⟨b, hb, _, d x k⟩)) (le_sup_right.trans (EF.le_sat p)))))
  simp only [← mul_assoc, mul_pow_sub_one m0.ne'] at d
  obtain ⟨G, g, fl, lP⟩ : ∃ G, IsRibbon w G J ∧ FlatAt w G 𝔭 ∧ ∀ k, P ≤ G k := ⟨_, g, fl, fun k => le_sup_left.trans (EF.le_sat q)⟩
  have lS : J' ⊔ .span S ≤ I (m + 1) := sup_le (l _) (Ideal.span_le.2 hS)
  have key {x} (k : x ∈ J' ⊔ .span S) : ∃ c a, ν ⟨x, c⟩ = Ideal.Quotient.mk J a ∧ b * x - w ^ m * a ∈ P := by
    rw [← J'.span_eq, ← Ideal.span_union] at k
    induction k using Submodule.span_induction with
    | mem x k => exact k.elim (fun k => ⟨lJ k, 0, h0 _ (.inl k), of_eq (P.mul_mem_left b (l1 k))⟩) fun k => ⟨lK (hS k), _, (ht ..).symm, d x k⟩
    | zero => exact ⟨zero_mem _, 0, ν.map_zero, by simp⟩
    | add x y _ _ i j =>
      obtain ⟨⟨c, a, e, k⟩, c', a', e', k'⟩ := And.intro i j
      exact ⟨add_mem c c', a + a', by rw [map_add, ← e, ← e', ← map_add]; rfl, of_eq (add_mem k k')⟩
    | smul z x _ i =>
      obtain ⟨c, a, e, k⟩ := i
      exact ⟨J.mul_mem_left z c, z * a, (ν.map_smul z ⟨x, c⟩).trans (congrArg _ e), of_eq (P.mul_mem_left z k) (by rw [smul_eq_mul]; ring)⟩
  have le (k) (hk : k ≤ m) : I k ≤ G k := by
    induction k with
    | zero => simp [g.zero]
    | succ k ih =>
      intro r hr
      obtain ⟨u, hu, s, x⟩ := (sat_sup p).1 (gen (h.one.le (h.anti k.succ_pos hr)))
      obtain ⟨_, a, -, y⟩ := key x
      have := (g.mul k s).2 (ih (by omega) ((h.mul k s).1 (of_eq (sub_mem (Ideal.mul_mem_left _ u hr) (h.anti (by omega) (lS x))))))
      exact g.cancel _ _ _ (mt (hJ.le ·) (p.mul_notMem hb hu))
        (of_eq (add_mem (add_mem (lP _ y) (Ideal.mul_mem_left _ b this)) (g.anti hk ((g.pow_mul m 0 a).2 (g.zero.ge trivial)))))
  refine ⟨G, g, fl, fun k => l1.trans (lP k), fun k => h.comap_eq (f := .id R) g rfl (le m le_rfl), fun r a e => ?_⟩
  obtain ⟨u, hu, s, x⟩ := (sat_sup p).1 (gen r.2)
  obtain ⟨c, a', e', y⟩ := key x
  change ν (u • r - ⟨w * s, J.mul_mem_right s hw⟩) = _ at e'
  rw [show (⟨w * s, _⟩ : J) = s • ⟨w, hw⟩ from Subtype.ext (mul_comm _ _), map_sub, map_smul, map_smul, e, h0 _ (.inr rfl), smul_zero, sub_zero] at e'
  exact (h.err_iff (f := .id R) g rfl (le m le_rfl) (mt (hJ.le ·) hu) (lS x)).2
    (of_eq (sub_mem (lP _ y) ((g.pow_mul m 1 (u * a - a')).2 (g.one.ge (Ideal.Quotient.eq.1 e')))) (by simp only [RingHom.id_apply]; ring))

end ArtinAllFields.EF
