import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.RationalSections
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Place
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety MvPowerSeries Filter
variable {k Z A Ω : Type} [Field k] {P : Variety k} {d : ℕ} (T : Z → Germ P d) [CommRing A] [Algebra k A] [Field Ω] [Algebra k Ω]
  (F : P.A →ₐ[k] MvPowerSeries (Fin d) A) (α : A →ₐ[k] Ω) {S : Set Z} {q : Place k Ω} {z : Z}

def Sees (q : Place k Ω) (z : Z) : Prop := ∃ c : A →ₐ[k] k, (∀ a, (α a, c a) ∈ q.graph) ∧ ∀ f, map c.toRingHom (F f) = (T z).eval f

variable {T F}

variable {α} in
theorem Sees.value (h : Sees T F α q z) (a : P.A) : (α (constantCoeff (F a)), constantCoeff ((T z).eval a)) ∈ q.graph :=
  let ⟨_, h, e⟩ := h; e a ▸ h _

namespace IsFamily
variable (hF : IsFamily T S F)
include hF

theorem sees (h : ∃ c : A →ₐ[k] k, ∀ a, (α a, c a) ∈ q.graph) : ∃ z ∈ S, Sees T F α q z :=
  let ⟨c, h⟩ := h; let ⟨z, m, e⟩ := hF.2 c; ⟨z, m, c, h, e⟩

theorem eventually : ∀ᶠ q in Place.generic k Ω, ∃ z ∈ S, Sees T F α q z := have := hF.1; (Place.eventually_hom α).mono fun _ => hF.sees α

variable [IsAlgClosed k]

theorem exists_series {f} (hf : f ∈ sums T) : ∃ Φ : MvPowerSeries (Fin d) A,
    ∀ (c : A →ₐ[k] k) z, (∀ f, map c.toRingHom (F f) = (T z).eval f) → map c.toRingHom Φ = f z := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap x => exact ⟨F (algebraMap k _ x), fun c z e => (e _).trans (AlgHom.commutes ..)⟩
  | add _ _ _ _ u v => exact ⟨u.choose + v.choose, fun c z e => by rw [map_add, u.choose_spec c z e, v.choose_spec c z e]; rfl⟩
  | mul _ _ _ _ u v => exact ⟨u.choose * v.choose, fun c z e => by rw [map_mul, u.choose_spec c z e, v.choose_spec c z e]; rfl⟩
  | mem f hf =>
  obtain ⟨g, hf⟩ := hf
  let I (m : Fin d →₀ ℕ) : Ideal A :=
    { carrier := {t | ∃ w, ∀ (c : A →ₐ[k] k) z, (∀ f, map c.toRingHom (F f) = (T z).eval f) → c w = c t * coeff m (f z)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨v, a⟩ ⟨w, b⟩ => ⟨v + w, fun c z e => by simp [a c z e, b c z e, add_mul]⟩
      smul_mem' t _ := fun ⟨v, a⟩ => ⟨t * v, fun c z e => by simp [a c z e, mul_assoc]⟩ }
  suffices ∀ m, 1 ∈ I m by
    choose Φ h using this
    exact ⟨Φ, fun c z e => ext fun m => (h m c z e).trans (by simp)⟩
  refine fun m => (Ideal.eq_top_iff_one _).1 (by_contra fun ne => ?_)
  have := hF.1
  obtain ⟨c, zero⟩ := exists_point (k := k) ne
  obtain ⟨z, -, e⟩ := hF.2 c
  obtain ⟨n, lt⟩ := exists_gt m.degree
  obtain ⟨s, hs, a, -, near⟩ := hf z n
  obtain ⟨Q, hQ⟩ := sub_dvd_pow_sub_pow (C (constantCoeff (F s.val))) (C (constantCoeff (F s.val)) - F s.val) n
  refine hs (((T z).mem_pt s.mem).2 (eq_zero_of_pow_eq_zero (n := n) ?_))
  rw [← e, constantCoeff_map, ← map_pow]
  refine zero _ ⟨coeff m (Q * F a), fun c z e => ?_⟩
  have hQ := congrArg (MvPowerSeries.map c.toRingHom) hQ
  simp only [map_sub, map_pow, map_mul, e, map_C] at hQ
  have : C (c.toRingHom (constantCoeff (F s.val))) ^ n * f z - map c.toRingHom (Q * F a) ∈ small n := by
    convert add_mem (Ideal.mul_mem_left _ (map c.toRingHom Q) (mem_small.2 (near z))) (Ideal.mul_mem_left _ (f z)
      (pow_mem_small (f := C (c.toRingHom (constantCoeff (F s.val))) - (T z).eval s.val) (by simp [← e]) n)) using 1
    rw [map_mul, e]
    linear_combination f z * hQ
  have := mem_small_iff.1 this m lt
  rw [map_sub, ← map_pow, ← map_pow, coeff_C_mul, coeff_map, sub_eq_zero] at this
  exact this.symm

variable (E : Ext T) [Module.Finite P.A E.A]

theorem exists_values : ∃ v : E.A →ₐ[k] Ω, ∀ q z, Sees T F α q z → ∀ a x, (v a, x) ∈ q.graph → x = constantCoeff (E.val a z) := by
  obtain ⟨b, ne, hb⟩ := E.exists_conductor
  have coef (a m) : ∃ u, ∀ q z, Sees T F α q z → (u, coeff m (b z * E.val a z)) ∈ q.graph :=
    (hF.exists_series (hb a)).elim fun Φ h => ⟨α (coeff m Φ), fun q z ⟨c, t, e⟩ => by rw [← Pi.mul_apply, ← h c z e]; exact t _⟩
  have see := hF.eventually α
  obtain ⟨v, hv⟩ := exists_algHom (k := k) (fun a w => ∀ᶠ q in Place.generic k Ω, ∀ z, Sees T F α q z → (w, constantCoeff (E.val a z)) ∈ q.graph)
    (fun a => by
      choose β hβ using coef 1
      simp only [map_one, Pi.one_apply, mul_one] at hβ
      obtain ⟨m, nm, min⟩ := exists_minimalFor_of_wellFoundedLT (β · ≠ 0) Finsupp.degree <| by
        by_contra! zero
        obtain ⟨q, z, -, h⟩ := see.exists
        exact ne z (ext fun m => q.eq_zero (zero m ▸ hβ m q z h))
      obtain ⟨u, hu⟩ := coef a m
      refine ⟨(β m)⁻¹ * u, (Place.defined k (β m)⁻¹).mono fun q ⟨x, hx⟩ z h => ?_⟩
      have one : x * coeff m (b z) = 1 := Place.unique (by simpa [nm] using mul_mem hx (hβ m q z h)) q.graph.one_mem
      have : coeff m (b z * (E.val a z - C (constantCoeff (E.val a z)))) = 0 := by
        refine mem_small_iff.1 (mem_small.2 (le_trans ?_ le_order_mul)) m (Nat.lt_add_one _)
        refine add_le_add (nat_le_order fun l lt => q.eq_zero ?_) (one_le_order_iff_constCoeff_eq_zero.2 (by simp))
        exact (by_contra fun n => lt.not_ge (min n lt.le) : β l = 0) ▸ hβ l q z h
      rw [mul_sub, map_sub, coeff_mul_C, sub_eq_zero] at this
      simpa [this, ← mul_assoc, one] using mul_mem hx (hu q z h))
    (fun a _ _ u v => Place.eq_of_eventually (k := k) (by filter_upwards [u, v, see] with q u v ⟨z, _, h⟩ using ⟨_, u z h, v z h⟩))
    (fun c => .of_forall fun q z _ => by simpa [MvPowerSeries.algebraMap_apply] using q.graph.algebraMap_mem c)
    fun _ _ _ _ u v => ⟨(u.and v).mono fun q u z h => by simpa using add_mem (u.1 z h) (u.2 z h),
      (u.and v).mono fun q u z h => by simpa using mul_mem (u.1 z h) (u.2 z h)⟩
  refine ⟨v, fun q z h a x hx => ?_⟩
  have pow (m) (n : ℕ) (e) : ∃ u, ∀ q z x, Sees T F α q z → (v a, x) ∈ q.graph → (u, coeff m (b z * E.val e z * (E.val a z - C x) ^ n)) ∈ q.graph := by
    induction n generalizing e with
    | zero => exact (coef e m).imp fun u hu q z _ h _ => by simpa using hu q z h
    | succ n ih =>
      obtain ⟨⟨u, hu⟩, w, hw⟩ := And.intro (ih (e * a)) (ih e)
      refine ⟨u - v a * w, fun q z x h hx => Place.congr (q.graph.sub_mem (hu q z x h hx) (q.graph.mul_mem hx (hw q z x h hx))) rfl ?_⟩
      simp only [Prod.snd_sub, Prod.snd_mul, ← coeff_C_mul, ← map_sub, map_mul, Pi.mul_apply]
      congr 1; ring
  by_contra n
  refine ne z (ext fun m => mem_small_iff.1 ((Ideal.mul_unit_mem_iff_mem _ (IsUnit.pow (a := E.val a z - C x) (m.degree + 1) ?_)).1
    (mem_small_iff.2 fun l lt => ?_)) m (Nat.lt_add_one _))
  · simpa [isUnit_iff_constantCoeff, sub_eq_zero] using Ne.symm n
  obtain ⟨u, hu⟩ := pow l (m.degree + 1) 1
  simp only [map_one, Pi.one_apply, mul_one] at hu
  obtain rfl : u = 0 := Place.eq_of_eventually (k := k) <| by
    filter_upwards [hv a, see] with q t ⟨z, _, h⟩
    have := hu q z _ h (t z h)
    rw [mem_small_iff.1 (Ideal.mul_mem_left _ _ (pow_mem_small (by simp) _)) l lt] at this
    exact ⟨0, this, zero_mem _⟩
  exact q.eq_zero (hu q z x h hx)

end IsFamily

namespace Ext
variable [IsAlgClosed k] [P.Projective] (E : Ext T) [Module.Finite P.A E.A]

def IsGeneric (v : E.A →ₐ[k] Ω) : Prop := ∀ᶠ q in Place.generic k Ω, ∃ z, ∀ a, (v a, constantCoeff (E.val a z)) ∈ q.graph

theorem exists_generic (hF : IsFamily T S F) : ∃ v, E.IsGeneric v ∧ (∀ a, v (E.ι a) = α (constantCoeff (F a))) ∧
    ∀ q z, Sees T F α q z → ∀ a x, (v a, x) ∈ q.graph → x = constantCoeff (E.val a z) := by
  obtain ⟨v, hv⟩ := hF.exists_values α E
  have : Algebra.FiniteType k E.A := Projective.finiteType (X := E.X)
  have : ∀ᶠ q in Place.generic k Ω, ∃ z, Sees T F α q z ∧ ∀ a, (v a, constantCoeff (E.val a z)) ∈ q.graph := by
    filter_upwards [Place.eventually_hom v, hF.eventually α] with q ⟨c, t⟩ ⟨z, _, h⟩ using ⟨z, h, fun a => hv q z h a _ (t a) ▸ t a⟩
  exact ⟨v, this.mono fun q => .imp fun _ => And.right, fun a => Place.eq_of_eventually
    (this.mono fun q ⟨z, h, t⟩ => ⟨_, by simpa using t (E.ι a), h.value a⟩), hv⟩

variable (H : IsTube T)
include H

omit [Module.Finite P.A E.A] in
variable {E} in
theorem IsGeneric.unique {v w : E.A →ₐ[k] Ω} (hv : E.IsGeneric v) (hw : E.IsGeneric w) {χ : AddChar P.G Ω}
    (e : ∀ s : P.Form, w (E.ι s.val) = χ s.deg * v (E.ι s.val)) {g a} (ha : a ∈ E.deg g) : w a = χ g * v a := by
  have : AddMonoid.FG P.G := AddGroup.fg_iff_addMonoid_fg.1 inferInstance
  refine Place.eq_of_eventually (k := k) ?_
  filter_upwards [hv, hw, Place.eventually_hom (AddMonoidAlgebra.lift k Ω P.G χ.toMonoidHom)] with q ⟨y, hy⟩ ⟨z, hz⟩ ⟨c, hc⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : AddChar P.G k, ∀ g, (χ g, ξ g) ∈ q.graph :=
    ⟨⟨fun g => c (.single g 1), map_one c, fun _ _ => by simp [← map_mul]⟩, fun g => by simpa using hc (.single g 1)⟩
  have e (s : P.Form) : constantCoeff ((T z).eval s.val) = ξ s.deg * constantCoeff ((T y).eval s.val) := by
    simpa using Place.unique (hz (E.ι s.val)) (Place.congr (q.graph.mul_mem (hξ s.deg) (hy (E.ι s.val))) (e s).symm rfl)
  have pt : (T y).pt = (T z).pt := Point.ext_forms fun s => by simp [Germ.mem_pt _ s.mem, e, (ξ.val_isUnit _).ne_zero]
  obtain ⟨l, ⟨s, hs, ns⟩, t, ht, nt⟩ := (T y).pt.exists_add_mem_cone g
  rw [Germ.mem_pt _ ‹_›] at ns nt
  have := (H.value_eq_zero (E.val_mem (sub_mem (Submodule.smul_mem _ (constantCoeff ((T y).eval t)) (SetLike.mul_mem_graded ha (E.ι_mem hs)))
    (Submodule.smul_mem _ (constantCoeff (E.val a y * (T y).eval s)) (E.ι_mem ht)))) pt).1 (by simp [mul_comm])
  simp [e ⟨_, s, hs⟩, e ⟨_, t, ht⟩, ξ.map_add_eq_mul] at this
  refine ⟨_, hz a, Place.congr (q.graph.mul_mem (hξ g) (hy a)) rfl (.symm ?_)⟩
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ns nt) (ξ.val_isUnit l).ne_zero) (by dsimp; linear_combination this)

theorem closed (hS : IsProper T S) : ∃ W : Set E.X.Point, IsClosed W ∧ ∀ x, IsMax x → (x ∈ W ↔ ∃ z ∈ S, (E.germ z).pt = x) := by
  refine ⟨closure ((fun z => (E.germ z).pt) '' S), isClosed_closure, fun x max => ⟨fun mem => ?_, fun h => subset_closure h⟩⟩
  rw [closure_eq_zeros] at mem
  obtain ⟨A, _, _, F, hF, onto, proper⟩ := hS
  obtain ⟨I, _, hI⟩ : ∃ I : Ideal A, I.IsPrime ∧ ∀ s : E.X.Form, (∀ (c : A →ₐ[k] k) z, I ≤ RingHom.ker c →
      (∀ f, MvPowerSeries.map c.toRingHom (F f) = (T z).eval f) → s.val ∈ (E.germ z).pt.ideal) → s.val ∈ x.ideal := by
    by_contra! h
    have := hF.1
    have := Algebra.FiniteType.isNoetherianRing k A
    have := (minimalPrimes.finite_of_isNoetherianRing A).fintype
    choose s hs ns using fun I : minimalPrimes A => h I I.2.1.1
    refine (x.isPrime.prod_mem_iff (s := .univ)).1 (mem (mem_vanishing.2 ?_)) |>.elim fun I h => ns I h.2
    rintro _ ⟨y, m, rfl⟩
    obtain ⟨c, hc⟩ := onto y m
    obtain ⟨z, -, e⟩ := hF.2 c
    have := RingHom.ker_isPrime c
    obtain ⟨I, m, l⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker c))
    beta_reduce
    rw [E.pt_eq H (z := z) (Point.ext_forms fun s => by simp [← hc, Germ.mem_pt _ s.mem, ← e])]
    exact Ideal.prod_mem _ (Finset.mem_univ ⟨I, m⟩) (hs _ c z l e)
  let α := IsScalarTower.toAlgHom k A I.ResidueField
  obtain ⟨v, gen, ev, hv⟩ := E.exists_generic α hF
  obtain ⟨V, centre⟩ := Dim.exists_valuation E.deg v.toRingHom x.ideal (hp := x.isPrime) fun g a ha zero => hI ⟨g, a, ha⟩ fun c z l e => by
    obtain ⟨q, t⟩ := Place.exists_of_ker α c fun a h => l (Ideal.algebraMap_residueField_eq_zero.1 h)
    exact (E.mem_pt ha).2 (hv q z ⟨c, t, e⟩ a 0 ((show v a = 0 from zero) ▸ zero_mem _)).symm
  obtain ⟨B, F', χ, le, hF', eχ⟩ := proper _ α V fun c => V.mem_of_valuation_le_one _ <| by
    simpa using (centre (SetLike.algebraMap_mem_graded E.deg c) E.X.one_mem x.ideal.one_notMem).1
  obtain ⟨w, gen', ew, hw⟩ := E.exists_generic B.val hF'
  have int (a) : w a ∈ V := by
    let f : P.A →+* V := (w.comp E.ι).toRingHom.codRestrict V fun a => le _ (by simp [ew])
    obtain ⟨u, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := P.A) a).map_of_comp_eq f w.toRingHom rfl)
    exact Set.mem_of_eq_of_mem e.symm u.2
  have : Algebra.FiniteType k E.A := Projective.finiteType (X := E.X)
  obtain ⟨q, hq⟩ := Place.exists_centre (C := B ⊔ w.range) (((Subalgebra.fg_iff_finiteType _).2 hF'.1).sup (Algebra.map_top w ▸ this.out.map w)) V
    (sup_le (c := ⟨V.toSubsemiring, fun c => le _ (B.algebraMap_mem c)⟩) (a := B) le (Set.range_subset_iff.2 int))
  obtain ⟨z, m, see⟩ := hF'.sees B.val (Place.exists_hom _ fun b => (hq _ (Algebra.mem_sup_left b.2)).imp fun _ => And.left)
  refine ⟨z, m, max.eq_of_ge (le_of_forms fun s hs => ?_)⟩
  obtain ⟨h, amp⟩ := E.X.exists_ample
  obtain ⟨n, ⟨u, hu, nu⟩, b, hb, nb⟩ := ((amp (E.germ z).pt (-s.deg)).and (amp x 0)).exists
  have m : u * s.val ∈ E.X.deg (0 + n • h) := E.X.mul_mem hu s.mem
  obtain ⟨c, t, zero⟩ := hq (w (u * s.val)) (Algebra.mem_sup_right ⟨_, rfl⟩)
  refine ((E.germ z).pt.isPrime.mem_or_mem ((E.mem_pt m).2 ((hw q z see _ _ t).symm.trans (zero ?_)))).resolve_left nu
  refine lt_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (int b))
  have e {g a} := gen.unique H gen' (χ := χ) (fun s => by rw [ew, ev, ← eχ]; rfl) (g := g) (a := a)
  rw [e m, e hb, V.valuation.map_mul, V.valuation.map_mul]
  exact mul_lt_mul_of_pos_left ((centre m hb nb).2 (Ideal.mul_mem_left _ _ hs)) (V.valuation.pos_iff.2 (χ.val_isUnit _).ne_zero)

end Ext
end ArthurParameters.Carrier.Germs
