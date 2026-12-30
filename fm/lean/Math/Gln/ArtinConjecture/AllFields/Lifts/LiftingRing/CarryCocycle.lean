import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.DeepPrimeGenerators
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Gal.Univ (ext_coord map_comp map_o o_mem eq_bot_of_le_sq ev_mem poly_mem integral_of_nil proj oIdeal oIdeal_le oIdeal_map der_fg toDer not_wild)
variable {P : GPt F n R} {t : Fin n → R} {κ : F.Prime → El n R} {g h : F.G} {v w : F.Prime}

def groupBaseChange (f : R →+* R') (t : Fin n → R) : TriangularMonoid t →* TriangularMonoid (f ∘ t) := ⟨⟨El.map f, El.map_one f⟩, fun x y => map_groupMul t f x y⟩

theorem map_kappa (f : R →+* R') (P : GPt F n R) (w) : (kappa P.t P.x w).map f = kappa (P.map f).t (P.map f).x w := map_groupMul ..

theorem central_inv (u : ∀ j a, IsUnit (1 - t j * a)) {c : El n R} (y : c.y = 1) : ∃ d, groupLaw₂ t c d = 1 := by
  choose a e using fun j => (u j (c.e j)).exists_right_inv
  refine ⟨⟨1, -c.e * a⟩, El.ext (by simp [y]) (funext fun j => ?_)⟩
  simp [groupLaw₂, y, defect_one]; linear_combination -c.e j * e j

theorem el_gmul_assoc (x y z : El n R) : groupLaw₂ t (groupLaw₂ t x y) z = groupLaw₂ t x (groupLaw₂ t y z) := mul_assoc (G := TriangularMonoid t) x y z

theorem place_mem {w : Place p} : (F.prime w).place ∈ S ↔ w ∈ S := S.mem_primes.symm.trans Univ.prime_mem

namespace Base
variable (b)
theorem r_lt (m : w ∈ b.null) (g) : b.r w g < Δ w := by
  rw [← mul_one g, b.r_mul w m]
  refine Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => ?_)
  have x := b.r_mul w m 1 1
  have y := b.r_mul w m (tau w) (tau w)⁻¹
  simp only [e, Nat.mod_zero, mul_one, mul_inv_cancel, (b.r_self w m).1] at x y
  omega

def hom : F.G →* ∀ w : b.null, Multiplicative (ZMod (Δ w.1)) := .mk' (fun g w => .ofAdd (b.r w g)) fun g h => funext fun w => by simp [b.r_mul w w.2]

theorem mem_ker : g ∈ b.hom.ker ↔ ∀ w ∈ b.null, b.r w g = 0 := funext_iff.trans <| Subtype.forall.trans <| forall₂_congr fun w m =>
  (ZMod.natCast_eq_zero_iff (b.r w g) (Δ w)).trans ⟨fun d => Nat.eq_zero_of_dvd_of_lt d (b.r_lt m g), fun e => e ▸ dvd_zero _⟩

theorem exists_pow : ∃ a : ℕ, ∀ g, g ^ p ^ a ∈ b.hom.ker := by
  have (w : b.null) : ∃ a : ℕ, Δ w.1 ∣ p ^ a := by
    obtain ⟨q, le⟩ := Nat.div_pos_iff.1 (Nat.zero_lt_of_lt (b.r_lt w.2 1))
    have := Nat.finite_of_card_ne_zero (q.trans_le le).ne'
    obtain ⟨a, e⟩ := (IsPGroup.iff_card (p := p) (G := CommGroup.torsion w.1.H)).1 fun g => (IsFiniteZpModule.exists_pow_eq_one (p := p) g.2).imp fun _ e => Subtype.ext e
    obtain ⟨c, -, q⟩ := F.q_spec
    unfold Δ; rw [e, q] at le ⊢
    exact ⟨a, Nat.div_dvd_of_dvd (pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 le))⟩
  choose a d using this
  obtain ⟨c, le⟩ := Finite.exists_le a
  refine ⟨c, fun g => (map_pow b.hom ..).trans (funext fun w => ?_)⟩
  change p ^ c • (b.r w g : ZMod (Δ w.1)) = 0
  rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).2 ((d w).trans (pow_dvd_pow p (le w))), zero_mul]

theorem map_carry (f : R →+* R') : (b.carry t κ g h).map f = b.carry (f ∘ t) (fun w => (κ w).map f) g h :=
  (map_list_prod (groupBaseChange f t) _).trans (congrArg List.prod List.map_map)

theorem carry_mem (M : Submonoid (TriangularMonoid t)) (m : ∀ w ∈ b.null, Δ w ≤ b.r w g + b.r w h → TriangularMonoid.of t (κ w) ∈ M) : TriangularMonoid.of t (b.carry t κ g h) ∈ M :=
  M.list_prod_mem (List.forall_mem_map.2 fun w a => (Finset.mem_filter.1 (Finset.mem_toList.1 a)).elim (m w))

theorem carry_one (m : ∀ w ∈ b.null, Δ w ≤ b.r w g + b.r w h → κ w = 1) : b.carry t κ g h = 1 := b.carry_mem ⊥ m

theorem carry_y (m : ∀ w ∈ b.null, (κ w).y = 1) : (b.carry t κ g h).y = 1 :=
  b.carry_mem ⟨⟨{z | El.y z = 1}, fun x y => (congrArg₂ (triangularAlgebraMul t) x y).trans (by simp)⟩, rfl⟩ fun w a _ => m w a

theorem carry_ram (m : v ∈ b.ram) (a : g ∈ Dec v) (c : h ∈ Dec v) : b.carry t κ g h = if v ∈ b.null ∧ Δ v ≤ b.r v g + b.r v h then κ v else 1 := by
  have e w (k : w ∈ b.null ∧ Δ w ≤ b.r w g + b.r w h) : v = w := by
    by_contra ne
    have := b.r_other w k.1 v ne g a (.inl m)
    have := b.r_lt k.1 h
    omega
  split_ifs with k
  · rw [carry, (Finset.eq_singleton_iff_unique_mem (s := {w ∈ b.null | Δ w ≤ b.r w g + b.r w h})).2 ⟨Finset.mem_filter.2 k, fun w m => (e w (Finset.mem_filter.1 m)).symm⟩]; simp
  · exact b.carry_one fun w x y => (k (e w ⟨x, y⟩ ▸ ⟨x, y⟩)).elim
end Base

namespace IsLift
variable [Algebra A R]

theorem of_isPt' (h : IsPt b.frame T A P) (d : T.IsDeep) (l : T ≤ S) (e : ∀ w ∈ b.loose, P.η w = 0) : IsLift b S A P := by
  have k v (m : v ∈ b.ram) : tau v ∈ (Univ.hom h.1).ker :=
    have s := b.shallow v m; h.unr _ ⟨v.place, fun a => (d _ a).elim s.1 s.2, (isTau_tau s.1).1.1.1⟩
  refine { h with
    mul_y := fun _ _ => congrArg El.y (h.mul _ _), mul := fun g g' => ?_, dets := fun v m => ?_, chart := fun w c => by simpa using h.chart w c.1
    unr := fun g ⟨w, a, i⟩ => h.unr g ⟨w, fun m => a ⟨l (place_mem.2 m), (d _ (place_mem.2 m)).imp_right .inl⟩, i⟩
    η_zero := fun w a => if m : w ∈ b.loose then e w m else h.η_zero w fun c => a ⟨⟨c.1, m⟩, l c.2⟩ }
  · rw [b.carry_one fun w m _ => ?_, groupMul_one, h.mul]
    have k := k w (b.null_le m)
    rw [kappa, (Univ.mem_ker _).1 k, (Univ.mem_ker _).1 (inv_mem k), groupMul_one]
  · rw [sigma, (Univ.mem_ker _).1 (pow_mem (k v m) _)]
    ext i; cases i using Fin.cases <;> simp [LiftingRing.dets]

theorem of_isPt (h : IsPt b.frame T A P) (d : T.IsDeep) (l : T ≤ S) (e : b.loose = ∅) : IsLift b S A P := of_isPt' h d l (by simp [e])

theorem _root_.ArtinAllFields.GaloisLifts.LiftingRing.dets_map (f : R →+* R') (x : El n R) : LiftingRing.dets (f ∘ t) (x.map f) = f ∘ LiftingRing.dets t x := by
  ext i; cases i using Fin.cases <;> simp [LiftingRing.dets, f.map_det, map_toMat, El.a, map_minor]

variable (H : IsLift b S A P)
include H

theorem map' {A' : Type} [CommRing A'] [Algebra A' R'] (φ : A →+* A') (hφ : Ring.jacobson A ≤ (Ring.jacobson A').comap φ) (f : R →+* R')
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (φ a)) : IsLift b S A' (P.map f) where
  mul g k := by simpa only [map_groupMul, b.map_carry, map_kappa] using! congrArg (El.map f) (H.mul g k)
  mul_y g k := (congrArg (Matrix.map · f) (H.mul_y g k)).trans (map_orderMul ..)
  dets v m := (dets_map f _).trans (by rw [H.dets v m]; exact funext fun _ => f.map_one)
  one := by simp [H.one]
  cont_y i k := Univ.cont_map φ hφ f hf (H.cont_y i k)
  cont_e j := Univ.cont_map φ hφ f hf (H.cont_e j)
  unr g m := by simp [H.unr g m]
  uni v := ⟨fun i k o => by simp [(H.uni v).1 i k o], fun i => by simp [(H.uni v).2]⟩
  k_tame v w := by simp [H.k_tame v w]
  tri v w g m i k o := by simp [H.tri v w g m i k o]
  tors v w g m := ⟨by simp [(H.tors v w g m).1], funext fun j => by simp [(H.tors v w g m).2]⟩
  chart w d := by simp [GPt.map, H.chart w d, Matrix.map_add, map_orderPolyShift]
  η_zero w d := funext fun i => by simp [H.η_zero w d]

theorem map [Algebra A R'] (f : R →ₐ[A] R') : IsLift b S A (P.map f) := H.map' (.id A) le_rfl f.toRingHom f.commutes

theorem kappa_y (w) : (kappa P.t P.x w).y = 1 := (H.mul_y _ _).symm.trans (by simp [H.one])

theorem mul_of (k : g ∈ b.hom.ker ∨ h ∈ b.hom.ker) : P.x (g * h) = groupLaw₂ P.t (P.x g) (P.x h) := by
  rw [← H.mul, b.carry_one fun w m l => ?_, groupMul_one]
  have := k.imp (b.mem_ker.1 · w m) (b.mem_ker.1 · w m)
  have := b.r_lt m g
  have := b.r_lt m h
  omega

theorem unr' : ∀ g ∈ inertiaOff F.G S.set, P.x g = 1 := fun g ⟨w, a, i⟩ => H.unr g ⟨w, fun m => a (place_mem.1 m.1), i⟩

theorem isFlagged_of_kappa_eq_one (e : ∀ w ∈ b.null, kappa P.t P.x w = 1) : IsFlagged S A P :=
  { H with unr := H.unr', mul := fun g h => by rw [← H.mul, b.carry_one fun w m _ => e w m, groupMul_one] }

theorem tau_pow {v} (m : v ∈ b.ram) : TriangularMonoid.of P.t (P.x (tau v)) ^ Δ v = TriangularMonoid.of P.t (P.x (sigma v)) * TriangularMonoid.of P.t (kappa P.t P.x v) := by
  have d := tau_mem (b.shallow v m).1
  have step (a : ℕ) := b.carry_ram (t := P.t) (κ := kappa P.t P.x) m (pow_mem d a) d ▸ H.mul (tau v ^ a) (tau v)
  have r (k : v ∈ b.null) (a) (l : a < Δ v) : b.r v (tau v ^ a) = a := by
    induction a with
    | zero => exact b.mem_ker.1 (by simp) v k
    | succ a ih => rw [pow_succ, b.r_mul v k, ih (by omega), (b.r_self v k).1, Nat.mod_eq_of_lt l]
  have pow (a) (l : v ∈ b.null → a < Δ v) : TriangularMonoid.of P.t (P.x (tau v)) ^ a = TriangularMonoid.of P.t (P.x (tau v ^ a)) := by
    induction a with
    | zero => rw [pow_zero, pow_zero, H.one]; rfl
    | succ a ih =>
      have s := step a
      rw [if_neg fun ⟨k, e⟩ => by have := l k; rw [r k a (by omega), (b.r_self v k).1] at e; omega, groupMul_one] at s
      rw [pow_succ, pow_succ, s, ih fun k => (l k).le]; rfl
  by_cases k : v ∈ b.null
  · obtain ⟨a, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt (b.r_lt k 1))
    have s := step a
    rw [r k a e.ge, (b.r_self v k).1, if_pos ⟨k, e.le⟩] at s
    rw [sigma, e, pow_succ, pow_succ, pow a fun _ => e.ge]; exact s.symm
  · rw [pow _ (absurd · k), kappa, ← H.mul, b.carry_ram m d (inv_mem d), if_neg (k ·.1), mul_inv_cancel, H.one, groupMul_one]; exact (mul_one _).symm

def ker : Subgroup F.G where
  carrier := {g | g ∈ b.hom.ker ∧ P.x g = 1}
  one_mem' := ⟨one_mem _, H.one⟩
  mul_mem' x y := ⟨mul_mem x.1 y.1, by rw [H.mul_of (.inl x.1), x.2, y.2, groupMul_one]⟩
  inv_mem' {g} x := ⟨inv_mem x.1, by simpa [x.2, H.one] using (H.mul_of (h := g⁻¹) (.inl x.1)).symm⟩

theorem coe_ker : (H.ker : Set F.G) = (⋂ w : b.null, {g | b.r w g = 0}) ∩ ((⋂ i, ⋂ k, {g | (P.x g).y i k = (1 : Mat n R) i k}) ∩ ⋂ j, {g | (P.x g).e j = 0}) :=
  Set.ext fun g => and_congr (b.mem_ker.trans (by simp)) (by simp [El.ext_iff, ← Matrix.ext_iff, funext_iff])

theorem closed_ker [IsNoetherianRing A] : IsClosed (H.ker.map F.G.subtype : Set (𝔾 p)) := by
  refine F.K.isClosed.isClosedMap_subtype_val (H.ker : Set F.G) ?_
  rw [coe_ker]
  exact (isClosed_iInter fun w : b.null => (b.r_cont w w.2).isClosed_fiber _).inter <|
    (isClosed_iInter fun i => isClosed_iInter fun k => (H.cont_y i k).isClosed_eq (.const _)).inter (isClosed_iInter fun j => (H.cont_e j).isClosed_zero)

theorem exists_inv (u : ∀ j a, IsUnit (1 - P.t j * a)) (g) : ∃ d, groupLaw₂ P.t (P.x g) d = 1 :=
  (central_inv u (c := groupLaw₂ P.t (P.x g) (P.x g⁻¹)) ((H.mul_y _ _).symm.trans (by simp [H.one]))).elim fun _ e => ⟨_, (el_gmul_assoc ..).symm.trans e⟩

theorem normal_ker (u : ∀ j a, IsUnit (1 - P.t j * a)) : H.ker.Normal := ⟨fun h m g => by
  have c := b.hom.normal_ker.conj_mem h m.1 g
  obtain ⟨d, e⟩ := H.exists_inv u g
  have k := congrArg (groupLaw₂ P.t · d) (H.mul_of (h := g) (.inl c))
  simp only [inv_mul_cancel_right, H.mul_of (.inr m.1), m.2, groupMul_one, el_gmul_assoc, e] at k
  exact ⟨c, k.symm⟩⟩
end IsLift

theorem IsNilLift.eq_one_of_pow (h : IsNilLift b S P) (r : g ∈ b.hom.ker) {m : ℕ} (hm : ¬ p ∣ m) (e : P.x (g ^ m) = 1) : P.x g = 1 := by
  have u : IsUnit (m : R) := by
    obtain ⟨a, ha⟩ := h.nil_p
    have := ((((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm).cast (R := R)).pow_left (m := a)
    rwa [ha, isCoprime_zero_left] at this
  have y1 : (P.x g).y = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, (P.x g).y = 1 + d := ⟨_, (add_sub_cancel _ _).symm⟩
    let I : Ideal R := .span (Set.range fun a : _ × _ => d a.1 a.2)
    have dI (i k) : d i k ∈ I := Ideal.subset_span ⟨(i, k), rfl⟩
    have K (m : ℕ) : ∃ c : Mat n R, (P.x (g ^ m)).y = 1 + c ∧ ∀ i k, c i k - m * d i k ∈ I * I := by
      induction m with
      | zero => exact ⟨0, by simp [h.one], by simp⟩
      | succ m ih =>
        obtain ⟨c, e, H⟩ := ih
        refine ⟨c + d + triangularAlgebraMul P.t c d, by simp only [pow_succ, h.mul_of (.inr r), groupMul_y_eq_algebraMul, e, hd, orderMul_add, add_orderMul, one_orderMul, orderMul_one]; abel, fun i k => ?_⟩
        have : triangularAlgebraMul P.t c d i k ∈ I * I := Ideal.sum_mem (t := .univ) _ fun a _ => Ideal.mul_mem_mul (I.mul_mem_left (cst P.t i a k)
          ((Submodule.sub_mem_iff_left I (I.mul_mem_left m (dI i a))).1 (Ideal.mul_le_left (H i a)))) (dI a k)
        convert add_mem (H i k) this using 1
        simp; ring
    obtain ⟨c, e', H⟩ := K m
    obtain rfl : c = 0 := by simpa [e] using e'
    obtain ⟨r, hr⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := ⊥) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a =>
      show IsNilpotent _ by simpa [GPt.coord, Frame.o, hd] using h.nil (.y g a.1 a.2))) (Submodule.fg_span (Set.finite_range _))
    have := eq_bot_of_le_sq hr (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by
      simpa [Ideal.unit_mul_mem_iff_mem _ u] using H a.1 a.2))
    rw [hd, add_eq_left]
    exact Matrix.ext fun i k => this.le (dI i k)
  refine El.ext y1 (funext fun j => ?_)
  have K (m : ℕ) : (P.x (g ^ m)).y = 1 ∧ ∃ c, (P.x (g ^ m)).e j = (m + P.t j * c) * (P.x g).e j := by
    induction m with
    | zero => exact ⟨by simp [h.one], 0, by simp [h.one]⟩
    | succ m ih =>
      obtain ⟨e, c, H⟩ := ih
      refine ⟨by simp [pow_succ, h.mul_of (.inr r), e, y1], c - (P.x (g ^ m)).e j, ?_⟩
      simp [pow_succ, h.mul_of (.inr r), e, y1, groupLaw₂, defect_one, H]; ring
  obtain ⟨-, c, H⟩ := K m
  have t : IsNilpotent (P.t j) := by simpa [GPt.coord, Frame.o] using h.nil (.t j)
  rw [e] at H
  exact (((Commute.all _ c).isNilpotent_mul_right t).isUnit_add_left_of_commute u (.all _ _)).mul_right_eq_zero.1 H.symm

theorem IsNilLift.galPExt (h : IsNilLift b S P) : IsGalPExt p F.G (h.1.ker.map F.G.subtype) := by
  have N := h.1.normal_ker fun j a => ((Commute.all _ a).isNilpotent_mul_right (by simpa [GPt.coord, Frame.o] using h.nil (.t j))).isUnit_one_sub
  have o : IsOpen (h.1.ker : Set F.G) := by
    rw [IsLift.coe_ker]
    exact (isOpen_iInter_of_finite fun w : b.null => (b.r_cont w w.2).isOpen_fiber _).inter <|
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => (isCont_int_iff.1 (h.cont_y i k)).isOpen_fiber _).inter
      (isOpen_iInter_of_finite fun j => (isCont_int_iff.1 (h.cont_e j)).isOpen_fiber _)
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Subgroup.index_ne_zero_of_finite (H := h.1.ker)) p (Fact.out : p.Prime).ne_one
  obtain ⟨c, r⟩ := b.exists_pow
  refine ⟨F.K.isOpen.isOpenMap_subtype_val _ o, Subgroup.map_subtype_le _, ?_, c + a, fun g hg => ⟨⟨g, hg⟩ ^ p ^ (c + a), ?_, rfl⟩⟩
  · rintro g hg _ ⟨u, hu, rfl⟩
    exact ⟨_, N.conj_mem u hu ⟨g, hg⟩, rfl⟩
  · rw [pow_add, pow_mul]
    exact ⟨pow_mem (r _) _, h.eq_one_of_pow (pow_mem (r _) _) hm (by rw [← pow_mul _ _ m, ← e]; exact (h.1.ker.pow_index_mem _).2)⟩

end ArtinAllFields.GaloisLifts.LiftingRing
