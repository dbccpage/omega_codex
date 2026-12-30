import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ZetaFunction.Counts
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import Gln.AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.PeriodicPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalClass

noncomputable section
namespace PadicSections
namespace G
namespace FrobeniusFixedPlacesFinite₂
open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B PadicSections.O WeilBoundSetting

variable {p : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L] {g d : ℕ} {s : ConstantPreservingAut₃ k L}

theorem exists_transcendental_iterate_eq (hs : Frob p k L g d s) :
    ∃ x : L, Transcendental k x ∧ ∃ a : ℕ, 1 ≤ a ∧ (⇑s.σ)^[a] x = x := by
  obtain ⟨x, hx, -⟩ := hs.fun_field.2.1
  refine ⟨x, hx, ?_⟩
  have hmem : ∀ m : ℕ, (⇑s.σ)^[m] x ∈ {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y} := fun m => ⟨m, rfl⟩
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem (hs.orb x)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨e + 1, by omega, ?_⟩
  apply (s.σ.injective.iterate i)
  rw [← Function.iterate_add_apply]
  convert heq.symm using 2

theorem finite_fixed_places (hs : Frob p k L g d s) : FunctionFieldChebotarev.FinFix (HPlace k L) (K.PlacePermOfAut s) := by
  have := hs.closed
  obtain ⟨x, hx, a, ha, hxa⟩ := exists_transcendental_iterate_eq hs
  have hQ : ∀ m : ℕ, 1 ≤ m → 1 < (p ^ d) ^ (a * m) := fun m hm =>
    Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega))
      (Nat.one_lt_pow (by have := hs.d_pos; omega) hs.prime.one_lt)
  have hb : x ∉ Set.range (algebraMap k L) := by
    rintro ⟨c, rfl⟩; exact hx (isAlgebraic_algebraMap c)
  have hb0 : x ≠ 0 := fun h => hb ⟨0, by rw [h, map_zero]⟩
  intro m hm
  refine ((finite_places_valuation_lt_one₅ hs.fun_field (inv_ne_zero hb0)).union
    (Set.Finite.biUnion (ChebotarevSmallDegreeRoots.rt k ((p ^ d) ^ (a * m))).finite_toSet fun c _ =>
      finite_places_valuation_lt_one₅ hs.fun_field (y := x - algebraMap k L c)
        (sub_ne_zero.2 fun h => hb ⟨c, h.symm⟩))).subset ?_
  intro V hV
  simp only [Set.mem_ofPred_eq] at hV
  have hV' : (K.PlacePermOfAut s ^ (a * m)) V = V := by
    rw [mul_comm, pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hV a
  have hxam : (⇑s.σ)^[a * m] x = x := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hxa m
  by_cases hbV : x ∈ V.1
  · right
    have hc := fontaineMazurCompatibleSystem₂_value hs.fun_field hbV
    have e := ChebotarevFixedPlaceResidue.fix_val s hs.const hV' hxam hc
    simp only [Set.mem_iUnion]
    exact ⟨_, (ChebotarevSmallDegreeRoots.mem_powFixedRoots_iff (hQ m hm) _).2 e, hc⟩
  · left; exact TwistedFrobeniusFixedPlaces.inv_lt V hbV

theorem per_place (hs : Frob p k L g d s) :
    ∃ V : HPlace k L, ∃ m : ℕ, 1 ≤ m ∧ (K.PlacePermOfAut s ^ m) V = V := by
  have := hs.closed
  obtain ⟨x, hx, a, ha, hxa⟩ := exists_transcendental_iterate_eq hs
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  obtain ⟨V, hV⟩ := PadicSections.Y.exists_zero_of_transcendental₂ hx
  have hfin := finite_places_valuation_lt_one₅ hs.fun_field hx0
  set τ := K.PlacePermOfAut s ^ a with hτ
  have hsymm : (ConstantPreservingAutPowers.pow s a).σ.symm x = x := by
    rw [RingEquiv.symm_apply_eq, constantPreservingAut_pow_apply₂]; exact hxa.symm
  have hstep : ∀ W : HPlace k L, W.1.valuation x < 1 → (τ W).1.valuation x < 1 := by
    intro W hW
    rw [hτ, K.placePermOfAut_pow_eq_push_pow, ← map_one (HPlace.push (ConstantPreservingAutPowers.pow s a) W).1.valuation,
      HPlace.push_lt_iff, hsymm, map_one, map_one]
    exact hW
  have hmem : ∀ n : ℕ, (⇑τ)^[n] V ∈ {W : HPlace k L | W.1.valuation x < 1} := by
    intro n
    induction n with
    | zero => exact hV
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hfin
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hinj : Function.Injective (⇑τ)^[i] := τ.injective.iterate i
  refine ⟨V, a * (e + 1), Nat.mul_pos (by omega) (by omega), ?_⟩
  rw [pow_mul, ← hτ, Equiv.Perm.coe_pow]
  apply hinj
  rw [← Function.iterate_add_apply]
  convert heq.symm using 2

theorem class_setting_and_finite_fixed_classes (hs : Frob p k L g d s) :
    FunctionFieldChebotarev.PowerClassCountsInvariantDegree (HPlace k L) (K.PlacePermOfAut s) (p ^ d) g
      (fun r => Nat.card (InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L))) ∧
    ∀ r : ℕ, 1 ≤ r → Finite (InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L)) := by
  have hk : IsAlgClosed k := hs.closed
  have hFL := hs.fun_field
  have hp := hs.prime
  have : CharP k p := hs.char
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hFL
  have hrk : ringChar k = p := ringChar.eq k p
  have he0 : 0 < d := hs.d_pos
  have hQ2 : 2 ≤ p ^ d := le_trans hp.two_le (Nat.le_self_pow he0.ne' p)
  have hfin : ∀ r : ℕ, 1 ≤ r → Finite (InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L)) := by
    intro r hr
    rw [FunctionFieldChebotarev.placePermOfAut_pow]
    refine finite_invariant_classes₂ hk hFL ((p ^ d) ^ r) (ConstantPreservingAutPowers.pow s r)
      ⟨d * r, Nat.mul_pos he0 hr, by rw [hrk]; exact (pow_mul p d r).symm⟩ (fun c => ?_)
      (FunctionFieldChebotarev.finite_orbit_pow s hs.orb r)
    rw [pow_algebraMap_const_frobenius s (p ^ d) hs.const r c, map_pow]
  refine ⟨fun r hr => ⟨?_, ?_⟩, hfin⟩
  · have := hfin r hr
    exact Nat.card_pos
  · intro m hm ⟨D0, hD0, hd0⟩
    have hcnt := count_invariant_class_large_degree hFL p hp s d he0 hs.const g hs.genus r hr
    have hpr : ∀ D ∈ Prin k L, dg D = 0 := by
      intro D hD
      rw [dg_eq_deg_of_places_deg_one hdeg D]
      exact PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k L hFL D hD
    have h := ncard_effective_mul_eq_card_classes (K.PlacePermOfAut s ^ r) (Prin k L) ((p ^ d) ^ r) g
      (le_trans hQ2 (Nat.le_self_pow (by omega) _)) hpr (hfin r hr) hcnt m hm D0 hD0 hd0
    push_cast at h ⊢
    exact h

theorem mapDomain_iterate_eq {X : Type} (f : X → X) (r : ℕ) (E : X →₀ ℤ) :
    (Finsupp.mapDomain.addMonoidHom f)^[r] E = Finsupp.mapDomain (f^[r]) E := by
  induction r generalizing E with
  | zero => simp [Finsupp.mapDomain_id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ', Finsupp.mapDomain_comp]
    rfl

theorem push_iterate_eq_push_pow (s : ConstantPreservingAut₃ k L) (r : ℕ) (E : HDiv k L) :
    (HDiv.push s)^[r] E = HDiv.push (ConstantPreservingAutPowers.pow s r) E := by
  have e : HPlace.push (ConstantPreservingAutPowers.pow s r) = (HPlace.push s)^[r] := funext (place_push_pow_eq_iterate_push s r)
  show (Finsupp.mapDomain.addMonoidHom (HPlace.push s))^[r] E =
    Finsupp.mapDomain (HPlace.push (ConstantPreservingAutPowers.pow s r)) E
  rw [e, mapDomain_iterate_eq]

theorem pic_iter (s : ConstantPreservingAut₃ k L) (r : ℕ) (E : HDiv k L) :
    (Pic.push s)^[r] (QuotientAddGroup.mk E : Pic k L) = QuotientAddGroup.mk ((HDiv.push s)^[r] E) := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

theorem inv_mem (hs : Frob p k L g d s) (r : ℕ) (hr : 1 ≤ r) (D : HDiv k L)
    (hD : HDiv.push (ConstantPreservingAutPowers.pow s r) D - D ∈ Prin k L) (hL : LSp D ≠ ⊥) :
    ∃ E : HDiv k L, Inv (K.PlacePermOfAut s ^ r) E ∧ 0 ≤ E ∧ E - D ∈ Prin k L := by
  have := hs.closed
  have : CharP k p := hs.char
  obtain ⟨-, hU, hDiv, hL0, -, -, -⟩ := PadicSections.V.CBaseT_base k L hs.fun_field
  have : FiniteDimensional k (LSp D) := (hs.genus.1 D).1
  have hcst : ∀ c : k, (ConstantPreservingAutPowers.pow s r).σ (algebraMap k L c) = algebraMap k L (c ^ (p ^ (d * r))) := by
    intro c; rw [pow_algebraMap_const_frobenius s (p ^ d) hs.const r c, pow_mul]
  have hdr : 0 < d * r := Nat.mul_pos hs.d_pos hr
  have h := card_invariant_effective_mul_eq p hs.prime hU hDiv hL0 (ConstantPreservingAutPowers.pow s r) (d * r) hdr hcst D hD hL
  have hpos : 0 < Module.finrank k (LSp D) := by
    rw [Nat.pos_iff_ne_zero]; intro h0; exact hL (Submodule.finrank_eq_zero.1 h0)
  obtain ⟨⟨E, hE1, hE2, hE3⟩⟩ : Nonempty {E : HDiv k L // HDiv.push (ConstantPreservingAutPowers.pow s r) E = E ∧
      (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k L} := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h2 := h.2
    rw [Nat.card_of_isEmpty, zero_mul] at h2
    have : 1 < (p ^ (d * r)) ^ Module.finrank k (LSp D) :=
      Nat.one_lt_pow hpos.ne' (Nat.one_lt_pow hdr.ne' hs.prime.one_lt)
    omega
  refine ⟨E, fun x => ?_, Finsupp.le_def.2 fun V => by simpa using hE2 V, hE3⟩
  rw [FunctionFieldChebotarev.placePermOfAut_pow]
  conv_lhs => rw [← hE1]
  exact HDiv.push_apply _ E x

theorem classes_eq_coe_addSubgroup_of_deg_one (hs : Frob p k L g d s) (r : ℕ) (hr : 1 ≤ r) (D1 : HDiv k L)
    (hD1 : Inv (K.PlacePermOfAut s) D1) (hd1 : dg D1 = 1) :
    FixedDegreeZeroClasses s r = ((InvariantDegreeZeroClasses (K.PlacePermOfAut s ^ r) (Prin k L) : AddSubgroup (HDiv k L ⧸ Prin k L)) :
      Set (HDiv k L ⧸ Prin k L)) := by
  have := hs.closed
  have hFL := hs.fun_field
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k L hFL
  have hdp := PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k L hFL
  have hD1r : Inv (K.PlacePermOfAut s ^ r) D1 := AbsoluteGrothendieck.ClassGroupPTorsion.invariant_perm_pow (fun x => by simp [hD1 x]) r
  have hD1p : HDiv.push (ConstantPreservingAutPowers.pow s r) D1 = D1 := by
    apply push_eq_self_of_invariant; rw [← FunctionFieldChebotarev.placePermOfAut_pow]; exact hD1r
  have hdeg1 : HDiv.deg D1 = 1 := by rw [← dg_eq_deg_of_places_deg_one hdeg]; exact hd1
  ext x
  constructor
  · rintro ⟨⟨D, rfl⟩, hx⟩
    rw [pic_iter, push_iterate_eq_push_pow, QuotientAddGroup.eq_iff_sub_mem] at hx
    set N : ℕ := 2 * g with hN
    set D' : HDiv k L := (D : HDiv k L) + N • D1 with hD'
    have hD0 : HDiv.deg (D : HDiv k L) = 0 := D.2
    have hdD' : HDiv.deg D' = N := by
      change degHom k L D' = N
      rw [hD', map_add, map_nsmul]
      change HDiv.deg (D : HDiv k L) + N • HDiv.deg D1 = N
      rw [hD0, hdeg1]; simp
    have hpD : HDiv.push (ConstantPreservingAutPowers.pow s r) D' - D' ∈ Prin k L := by
      have e : HDiv.push (ConstantPreservingAutPowers.pow s r) D' - D' = HDiv.push (ConstantPreservingAutPowers.pow s r) (D : HDiv k L) - D := by
        rw [hD', map_add, map_nsmul, hD1p]; abel
      rw [e]; exact hx
    have hdim := K.finrank_LSp_of_large_degree PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed hFL hs.genus D'
      (by rw [hdD', hN]; push_cast; omega)
    have hL : LSp D' ≠ ⊥ := by
      intro h
      rw [h, finrank_bot, hdD', hN] at hdim
      push_cast at hdim; omega
    obtain ⟨E, hE, -, hEP⟩ := inv_mem hs r hr D' hpD hL
    refine ⟨E - N • D1, ⟨fun y => ?_, ?_⟩, ?_⟩
    · simp only [Finsupp.sub_apply, Finsupp.smul_apply, hE y, hD1r y]
    · have hE0 := hdp _ hEP
      rw [dg_eq_deg_of_places_deg_one hdeg]
      change degHom k L (E - N • D1) = 0
      have e1 : degHom k L (E - D') = HDiv.deg E - HDiv.deg D' := map_sub _ _ _
      rw [map_sub, map_nsmul]
      change HDiv.deg E - N • HDiv.deg D1 = 0
      change degHom k L (E - D') = 0 at hE0
      rw [hdeg1]
      rw [e1, hdD'] at hE0
      simp; omega
    · show QuotientAddGroup.mk (E - N • D1) = QuotientAddGroup.mk (D : HDiv k L)
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have e : E - N • D1 - (D : HDiv k L) = E - D' := by rw [hD']; abel
      rw [e]; exact hEP
  · rintro ⟨F, ⟨hFi, hF0⟩, rfl⟩
    have hFd : HDiv.deg F = 0 := by rw [← dg_eq_deg_of_places_deg_one hdeg]; exact hF0
    refine ⟨⟨⟨F, hFd⟩, rfl⟩, ?_⟩
    show (Pic.push s)^[r] (QuotientAddGroup.mk F : Pic k L) = QuotientAddGroup.mk F
    rw [pic_iter, push_iterate_eq_push_pow, push_eq_self_of_invariant]
    rw [← FunctionFieldChebotarev.placePermOfAut_pow]; exact hFi

end FrobeniusFixedPlacesFinite₂
end G
end PadicSections
