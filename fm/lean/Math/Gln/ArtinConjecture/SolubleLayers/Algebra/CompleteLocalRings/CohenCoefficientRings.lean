import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinSoluble.CA
open IsLocalRing
namespace CohenRing
variable (p : ℕ) [hp : Fact p.Prime] {R k : Type} [CommRing R] [Field k]

open Polynomial in
theorem exists_field (f : R →+* k) (su : Function.Surjective f) (p0 : (p : R) = 0) (nil : ∀ x, f x = 0 → x ^ p = 0) :
    ∃ S : Subring R, (∀ x ∈ S, f x = 0 → x = 0) ∧ ∀ x, ∃ s ∈ S, f s = f x := by
  have := f.domain_nontrivial
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.1).2 p0
  obtain ⟨S, le, inj, mx⟩ := zorn_le_nonempty₀ {S : Subring R | ∀ x ∈ S, f x = 0 → x = 0} (fun c l ch S m => ⟨sSup c, fun x h =>
    let ⟨_, a, b⟩ := (Subring.mem_sSup_of_directedOn ⟨S, m⟩ ch.directedOn).1 h; l a x b, fun _ => le_sSup⟩) (frobenius R p).range
    (by rintro _ ⟨x, rfl⟩ h; exact nil x (eq_zero_of_pow_eq_zero ((f.map_pow x p).symm.trans h)))
  have pw (x : R) : x ^ p ∈ S := le ⟨x, rfl⟩
  let : Field S := IsField.toField ⟨exists_pair_ne _, mul_comm, fun {s} s0 => by
    obtain ⟨t, h⟩ := su (f s)⁻¹
    have := nil (s * t - 1) (by simp [h, mt (inj s s.2) (by simpa)])
    rw [sub_pow_char, one_pow, sub_eq_zero, mul_pow, ← mul_pow_sub_one hp.1.ne_zero, mul_assoc] at this
    exact ⟨s ^ (p - 1) * ⟨_, pw t⟩, Subtype.ext this⟩⟩
  refine ⟨S, inj, fun x => by_contra fun n => n ⟨x, ?_, rfl⟩⟩
  have irr := X_pow_sub_C_irreducible_of_prime hp.1 (a := (⟨_, pw x⟩ : S)) fun s h => n ⟨s, s.2, sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := p) (by
    rw [← map_sub, ← map_pow, sub_pow_char, ← Subring.coe_pow, h, sub_self, map_zero]))⟩
  refine mx (y := (eval₂RingHom S.subtype x).range) ?_ (fun s m => ⟨C ⟨s, m⟩, eval₂_C _ _⟩) ⟨X, eval₂_X _ _⟩
  have z : eval₂RingHom S.subtype x (X ^ p - C ⟨_, pw x⟩) = 0 := by rw [map_sub]; simp
  rintro _ ⟨q, rfl⟩ h
  obtain c | ⟨r, rfl⟩ := irr.isCoprime_or_dvd q
  · have := (c.map (eval₂RingHom S.subtype x)).map f
    rw [h, z] at this; simp at this
  · rw [map_mul, z, zero_mul]

section
variable [IsLocalRing R]

structure Stage (n : ℕ) (A : Subring R) : Prop where
  le : ∀ x ∈ maximalIdeal R ^ (n + 1), x ∈ A
  surj : ∀ y, ∃ x ∈ A, residue R x = y
  ker : ∀ x ∈ A, residue R x = 0 → ∃ a ∈ A, x - p * a ∈ maximalIdeal R ^ (n + 1)

theorem Stage.next (pm : (p : R) ∈ maximalIdeal R) {n} {A : Subring R} (h : Stage p n A) :
    ∃ B, Stage p (n + 1) B ∧ B ≤ A ∧ ∀ x ∈ A, ∃ b ∈ B, x - b ∈ maximalIdeal R ^ (n + 1) := by
  let J : Ideal A := .span {(p : A)} ⊔ (maximalIdeal R ^ (n + 2)).comap A.subtype
  have p0 : (p : A ⧸ J) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have m0 (x : A) (m : x.1 ∈ maximalIdeal R ^ (n + 2)) : Ideal.Quotient.mk J x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right m)
  have l : J ≤ RingHom.ker ((residue R).comp A.subtype) := sup_le ((Ideal.span_singleton_le_iff_mem _).2 ((residue_eq_zero_iff _).2 pm))
    fun x m => (residue_eq_zero_iff x.1).2 (Ideal.pow_le_self (Nat.succ_ne_zero _) m)
  obtain ⟨S, inj, su⟩ := exists_field p (Ideal.Quotient.lift J ((residue R).comp A.subtype) l)
    (fun y => let ⟨x, m, e⟩ := h.surj y; ⟨Ideal.Quotient.mk J ⟨x, m⟩, e⟩) p0 (Ideal.Quotient.mk_surjective.forall.2 fun x e => by
      obtain ⟨a, m, k⟩ := h.ker x x.2 e
      refine pow_eq_zero_of_le hp.1.two_le ?_
      simpa [p0, sq] using m0 ((x - p * ⟨a, m⟩) * (x - p * ⟨a, m⟩)) (Ideal.mul_mem_mul k (Ideal.pow_le_self n.succ_ne_zero k)))
  let B := (S.comap (Ideal.Quotient.mk J)).map A.subtype
  have le : B ≤ A := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have su y : ∃ x ∈ B, residue R x = y := by
    obtain ⟨x, m, rfl⟩ := h.surj y
    obtain ⟨s, k, e⟩ := Ideal.Quotient.mk_surjective.exists.1 (su (Ideal.Quotient.mk J ⟨x, m⟩))
    exact ⟨s, ⟨s, k, rfl⟩, e⟩
  have near : ∀ i ≤ n + 1, ∀ x ∈ A, ∃ b ∈ B, x - b ∈ maximalIdeal R ^ i := fun i => by
    induction i with
    | zero => exact fun _ _ _ => ⟨0, zero_mem _, by simp⟩
    | succ i ih =>
      intro l x m
      obtain ⟨b, mb, e⟩ := su (residue R x)
      obtain ⟨a, ma, k⟩ := h.ker (x - b) (sub_mem m (le mb)) (by rw [map_sub, e, sub_self])
      obtain ⟨c, mc, k'⟩ := ih (by omega) a ma
      exact ⟨b + p * c, add_mem mb (mul_mem (natCast_mem _ _) mc), by
        convert (maximalIdeal R ^ (i + 1)).add_mem (Ideal.pow_le_pow_right l k) (Ideal.mul_mem_mul k' pm) using 1; ring⟩
  refine ⟨B, ⟨fun x m => ⟨⟨x, h.le x (Ideal.pow_le_pow_right (Nat.le_succ _) m)⟩, Subring.mem_comap.2 (by rw [m0 _ m]; exact zero_mem S), rfl⟩, su, ?_⟩,
    le, near _ le_rfl⟩
  rintro _ ⟨x, m, rfl⟩ e
  obtain ⟨a, y, k, rfl⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 (inj _ m e))
  obtain ⟨b, mb, k'⟩ := near _ le_rfl a a.2
  exact ⟨b, mb, by convert (maximalIdeal R ^ (n + 2)).add_mem k (Ideal.mul_mem_mul k' pm) using 1; simp; ring⟩

theorem exists_lim {I : Ideal R} [IsAdicComplete I R] (x : ℕ → R) (h : ∀ n, x n - x (n + 1) ∈ I ^ n) : ∃ y, ∀ n, y - x n ∈ I ^ n := by
  obtain ⟨y, h⟩ := IsPrecomplete.prec' (I := I) x ((AdicCompletion.isAdicCauchy_iff I R x).2 (by simpa [SModEq.sub_mem]))
  exact ⟨y, fun n => by simpa [SModEq.sub_mem] using (h n).symm⟩

theorem exists_closed [IsAdicComplete (maximalIdeal R) R] (pm : (p : R) ∈ maximalIdeal R) : ∃ V : Subring R,
    (∀ x : R, (∀ n, ∃ v : V, x - v ∈ maximalIdeal R ^ n) → x ∈ V) ∧ (∀ y, ∃ v : V, residue R v = y) ∧
      ∀ x : V, residue R x = 0 → ∀ n, ∃ v : V, x.1 - p * v ∈ maximalIdeal R ^ n := by
  choose! F st le f mem near using @Stage.next p _ R _ _ pm
  let A (n : ℕ) : Subring R := n.rec ⊤ @F
  have h (n : ℕ) : Stage p n (A n) := n.rec ⟨fun _ _ => trivial, fun y => (residue_surjective y).imp fun _ e => ⟨trivial, e⟩,
    fun x _ e => ⟨0, trivial, by simpa using e⟩⟩ fun _ k => st k
  have dense n x (m : x ∈ A n) : ∃ v : (⨅ n, A n : Subring R), v - x ∈ maximalIdeal R ^ n := by
    let y (i : ℕ) : R := i.rec x fun i z => if i < n then x else @f i (A i) z
    have ys i : y (i + 1) = if i < n then x else @f i (A i) (y i) := rfl
    have y0 : ∀ i ≤ n, y i = x := by rintro (_ | i) l; exacts [rfl, if_pos l]
    have ym (i : ℕ) : y i ∈ A i := i.rec trivial fun i k => by
      rw [ys]; split_ifs with l; exacts [antitone_nat_of_succ_le (f := A) (fun i => le (h i)) l m, mem (h i) _ k]
    obtain ⟨v, k⟩ := exists_lim (I := maximalIdeal R) y fun i => by
      rw [ys]; split_ifs with l; exacts [by simp [y0 i l.le], Ideal.pow_le_pow_right i.le_succ (near (h i) _ (ym i))]
    exact ⟨⟨v, Subring.mem_iInf.2 fun i => by simpa using add_mem ((h i).le _ (k (i + 1))) (le (h i) (ym (i + 1)))⟩, y0 n le_rfl ▸ k n⟩
  refine ⟨⨅ n, A n, fun x k => Subring.mem_iInf.2 fun n => (k (n + 1)).elim fun v k => ?_, fun y => ?_, fun x e n => ?_⟩
  · simpa using add_mem ((h n).le _ k) (Subring.mem_iInf.1 v.2 n)
  · obtain ⟨x, m, rfl⟩ := (h 1).surj y
    exact (dense 1 x m).imp fun v k => Ideal.Quotient.eq.2 (pow_one (maximalIdeal R) ▸ k)
  · obtain ⟨a, m, k⟩ := (h n).ker x (Subring.mem_iInf.1 x.2 n) e
    exact (dense n a m).imp fun v k' => by convert sub_mem (Ideal.pow_le_pow_right n.le_succ k) (Ideal.mul_mem_left _ (p : R) k') using 1; ring

theorem closed_mul [IsDomain R] [IsNoetherianRing R] {V : Subring R} (cl : ∀ x : R, (∀ n, ∃ v : V, x - v ∈ maximalIdeal R ^ n) → x ∈ V) (c x : V)
    (h : ∀ n, ∃ v : V, x.1 - c * v ∈ maximalIdeal R ^ n) : c ∣ x := by
  obtain ⟨y, e⟩ : c.1 ∣ x.1 := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 <|
    ((maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ Ideal.span {c.1}) Ideal.IsPrime.ne_top').le <| (Submodule.mem_iInf _).2 fun n =>
      (h n).elim fun v k => by
        convert Submodule.smul_mem_smul k (Submodule.mem_top (R := R) (x := (1 : R ⧸ Ideal.span {c.1}))) using 1
        simp [Algebra.smul_def]
  obtain c0 | c0 := eq_or_ne c.1 0
  · exact ⟨0, Subtype.ext (by simp [e, c0])⟩
  obtain ⟨k, ar⟩ := (maximalIdeal R).exists_pow_inf_eq_pow_smul (Ideal.span {c.1})
  refine ⟨⟨y, cl y fun n => (h (n + k)).imp fun v m => ?_⟩, Subtype.ext e⟩
  rw [e, ← mul_sub] at m
  have := Ideal.mul_mono_right inf_le_right ((ar (n + k) (by omega)).le ⟨by simpa using m, Ideal.mem_span_singleton.2 (dvd_mul_right _ (y - v))⟩)
  obtain ⟨z, m, e⟩ := Ideal.mem_mul_span_singleton.1 this
  rwa [mul_left_cancel₀ c0 ((mul_comm _ _).trans e), Nat.add_sub_cancel] at m

end
end CohenRing

theorem exists_cohenRing (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsCNL R]
    (hp : (p : R) ∈ maximalIdeal R) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsNormalCompleteNoetherianLocal V) (g : V →+* R), Function.Injective g ∧
      maximalIdeal V = Ideal.span {(p : V)} ∧ Function.Surjective ((residue R).comp g) := by
  obtain ⟨V, cl, su, ker⟩ := CohenRing.exists_closed p hp
  have unit (x : V) : ¬ IsUnit x ↔ residue R x = 0 := not_iff_comm.1 ⟨fun n => by
    obtain ⟨y, e⟩ := su (residue R x)⁻¹
    refine isUnit_of_dvd_one (CohenRing.closed_mul cl _ _ fun i => ?_)
    obtain ⟨v, h⟩ := one_sub_dvd_one_sub_pow (1 - x * y) i
    refine ⟨y * v, ?_⟩
    convert Ideal.pow_mem_pow ((residue_eq_zero_iff (1 - x * y : R)).1 (by rw [map_sub, map_mul, e, mul_inv_cancel₀ n, map_one, sub_self])) i using 1
    exact congrArg Subtype.val (show 1 - x * (y * v) = (1 - x * y) ^ i by linear_combination h), fun u => (u.map ((residue R).comp V.subtype)).ne_zero⟩
  have : IsLocalRing V := .of_nonunits_add fun a b => by simp +contextual only [mem_nonunits_iff, unit, Subring.coe_add, map_add, add_zero, implies_true]
  have dv (x : V) (n : ¬ IsUnit x) : (p : V) ∣ x := CohenRing.closed_mul cl _ _ (ker x ((unit x).1 n))
  have mx : maximalIdeal V = .span {(p : V)} := le_antisymm (fun x m => Ideal.mem_span_singleton.2 (dv x m))
    ((Ideal.span_singleton_le_iff_mem _).2 ((unit _).2 ((residue_eq_zero_iff _).2 hp)))
  have sm {n} {x : V} (h : (p : V) ^ n ∣ x) : x.1 ∈ maximalIdeal R ^ n := Ideal.mem_of_dvd _ (map_dvd V.subtype h) (Ideal.pow_mem_pow hp n)
  have haus (x : V) (h : ∀ n, (p : V) ^ n ∣ x) : x = 0 := zero_dvd_iff.1 (CohenRing.closed_mul cl _ _ fun n => ⟨0, by simpa using sm (h n)⟩)
  have : IsPrincipalIdealRing V := .of_prime fun I pr => by
    by_cases m : (p : V) ∈ I
    · exact ⟨p, le_antisymm ((le_maximalIdeal pr.1).trans mx.le) ((Ideal.span_singleton_le_iff_mem _).2 m)⟩
    refine (eq_bot_iff.2 fun x k => haus x fun n => ?_ : I = ⊥) ▸ bot_isPrincipal
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, rfl⟩ := ih
      rw [pow_succ]
      exact mul_dvd_mul_left _ (dv y (le_maximalIdeal pr.1 ((pr.mem_or_mem k).resolve_left (mt (pr.mem_of_pow_mem n) m))))
  have E (x y : V) n : x ≡ y [SMOD (maximalIdeal V ^ n • ⊤ : Ideal V)] ↔ (p : V) ^ n ∣ x - y := by
    simp [SModEq.sub_mem, mx, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have : IsAdicComplete (maximalIdeal V) V := {
    haus' := by simpa only [E, sub_zero]
    prec' := fun x h => by
      simp only [E] at h ⊢
      obtain ⟨y, k⟩ := CohenRing.exists_lim (I := maximalIdeal R) (x ·) fun n => sm (h n.le_succ)
      refine ⟨⟨y, cl y fun n => ⟨_, k n⟩⟩, fun n => CohenRing.closed_mul cl _ _ fun i => (h (n.le_add_right i)).imp fun v e => ?_⟩
      rw [← Subring.coe_mul, ← e]
      simpa using neg_mem (Ideal.pow_le_pow_right (i.le_add_left n) (k _)) }
  exact ⟨V, inferInstance, {}, V.subtype, V.subtype_injective, mx, su⟩
end ArtinSoluble.CA
