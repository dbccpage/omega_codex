import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.UniformRank
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
noncomputable section
namespace ArtinAllFields.OperatorCalculus.RieszCalculus
open CategoryTheory Polynomial Filter

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {Y : Cx A} {z w f : End Y} {j : ℤ} {r : R}

theorem exists_coh (x : A →+* R) (Y : Cx A) (j : ℤ) : ∃ (E : Type) (_ : Ring E) (_ : Algebra R E) (H : End Y →+* E),
    (∀ (a : A) f, H (a • f) = x a • H f) ∧ (∀ f : End Y, RankAt x f j 0 → H f = 0) ∧
    ∀ z f r, Val x z j f r ↔ ∃ n : ℕ, H z ^ n * H f * H z ^ n = r • (H z ^ n * H z ^ n) := by
  let _ := x.toAlgebra
  let Z := LinearMap.ker ((Y.d j (j + 1)).hom.baseChange R)
  let D := (LinearMap.range ((Y.d (j - 1) j).hom.baseChange R)).comap Z.subtype
  have comm : ∀ (f : End Y) i k y, (Y.d i k).hom.baseChange R ((f.f i).hom.baseChange R y) =
      (f.f k).hom.baseChange R ((Y.d i k).hom.baseChange R y) := fun f i k y => by
    simpa only [ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply] using congr($(f.comm i k).hom.baseChange R y)
  obtain ⟨V, _, _, π, sur, ker, H, hH⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (π : Z →ₗ[R] V), Function.Surjective π ∧
      (∀ y, π y = 0 ↔ y.1 ∈ LinearMap.range ((Y.d (j - 1) j).hom.baseChange R)) ∧
      ∃ H : End Y → Module.End R V, ∀ f y, ∃ y', H f (π y) = π y' ∧ y'.1 = (f.f j).hom.baseChange R y.1 := by
    refine ⟨Z ⧸ D, _, _, D.mkQ, D.mkQ_surjective, fun _ => Submodule.Quotient.mk_eq_zero _,
      fun f => D.mapQ D (((f.f j).hom.baseChange R).restrict (p := Z) (q := Z) fun y hy => ?_) ?_, fun f y => ⟨_, rfl, rfl⟩⟩
    · rw [LinearMap.mem_ker, comm, hy, map_zero]
    · rintro y ⟨v, e⟩; exact ⟨_, (comm f _ _ v).trans (congrArg _ e)⟩
  choose act hH val using hH
  have ext : ∀ F G : Module.End R V, F = G ↔ ∀ y, F (π y) = G (π y) := fun _ _ => LinearMap.ext_iff.trans sur.forall
  let K : End Y →+* Module.End R V := RingHom.mk' ⟨⟨H, (ext _ _).2 fun y => by
    rw [hH]; exact congrArg π (Subtype.ext ((val _ _).trans (LinearMap.congr_fun LinearMap.baseChange_id _)))⟩,
    fun f g => (ext _ _).2 fun y => by
      simp only [Module.End.mul_apply, hH]
      exact congrArg π (Subtype.ext (by simp only [val]; exact LinearMap.congr_fun (LinearMap.baseChange_comp _ _) _))⟩
    fun f g => (ext _ _).2 fun y => by
      change H _ _ = H _ _ + H _ _
      simp only [hH, ← map_add]
      exact congrArg π (Subtype.ext (by simp only [Submodule.coe_add, val]; exact LinearMap.congr_fun (LinearMap.baseChange_add _ _) _))
  have hK : ∀ f y, K f (π y) = π (act f y) := hH
  clear_value K
  have sm : ∀ (a : A) f, K (a • f) = x a • K f := fun a f => (ext _ _).2 fun y => by
    rw [LinearMap.smul_apply, hK, hK, ← map_smul]
    refine congrArg π (Subtype.ext ?_)
    rw [Submodule.coe_smul, val, val]
    exact (LinearMap.congr_fun (LinearMap.baseChange_smul a (f.f j).hom) y.1).trans (algebraMap_smul R a _).symm
  refine ⟨_, _, _, K, sm, ?_, fun z f r => exists_congr fun n => ?_⟩
  · rintro f ⟨c, u, a, b, s, t, h⟩
    have zero : ∀ F ∈ RingHom.ker x • (⊤ : Submodule A (Y.X j ⟶ Y.X j)), F.hom.baseChange R = 0 := fun F m =>
      Submodule.smul_induction_on m (fun a (ha : algebraMap A R a = 0) F _ => by
        rw [ModuleCat.hom_smul, LinearMap.baseChange_smul, ← algebraMap_smul R, ha, zero_smul]) fun _ _ a b => by simp [a, b]
    obtain rfl : s = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := Fin 0 → A) _ _)
    rw [← u.smul_eq_zero, ← sm, ext]
    intro y
    have e := LinearMap.congr_fun (zero _ h) y.1
    simp only [Limits.zero_comp, sub_zero, ModuleCat.hom_sub, ModuleCat.hom_comp, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 y.2, map_zero, LinearMap.zero_apply, sub_eq_zero] at e
    rw [hK, LinearMap.zero_apply, ker, val]
    exact ⟨_, e.symm⟩
  · simp only [← map_pow, ← map_mul]
    rw [ext, Subtype.forall]
    refine forall₂_congr fun y hy => ?_
    rw [LinearMap.smul_apply, hK, hK, ← π.map_smul, ← sub_eq_zero (a := π _), ← map_sub, ker, Submodule.coe_sub, Submodule.coe_smul, val, val]

theorem val_of_dvd {x : A →+* R} (h : Val x z j f r) {u : End Y} (cm : Commute z u) {c : A} (hc : IsUnit (x c)) {k : ℕ}
    (e : RankAt x (c • w ^ k - z * u : End Y) j 0) : Val x w j f r := by
  obtain ⟨E, _, _, H, sm, zero, iff⟩ := exists_coh x Y j
  obtain ⟨n, h⟩ := (iff ..).1 h
  replace e := zero _ e
  rw [map_sub, sub_eq_zero, sm, map_pow, map_mul] at e
  have e₁ : x c ^ n • H w ^ (k * n) = H z ^ n * H u ^ n := by rw [pow_mul, ← _root_.smul_pow, e, (cm.map H).mul_pow]
  have e₂ := e₁.trans ((cm.map H).pow_pow n n)
  refine (iff ..).2 ⟨k * n, ((hc.pow n).mul (hc.pow n)).smul_left_cancel.1 ?_⟩
  rw [smul_comm _ r, ← smul_mul_smul_comm, ← smul_mul_smul_comm, ← smul_mul_assoc]
  nth_rw 1 3 [e₂]
  rw [e₁]
  simpa only [mul_assoc, mul_smul_comm, smul_mul_assoc] using congr(H u ^ n * $h * H u ^ n)

theorem val_pows {P : Ideal A} [hP : P.IsPrime] {y : (ℕ → A) →+* R} (mv : IsMove P y) {n : ℕ} {Q : A[X]} (u : Q.coeff 0 ∉ P)
    (e : RankAt (y.comp (Pi.constRingHom ℕ A)) (aeval z (X ^ n * Q) : End Y) j 0) (f) :
    Val y (seq fun m => z ^ m) j f r ↔ Val y (seq fun _ => z) j f r := by
  have key : ∀ (c : ℕ → A) (w z u : ℕ → End Y) (k : ℕ), c • seq w ^ k - seq z * seq u = seq fun m => c m • w m ^ k - z m * u m :=
    fun _ _ _ _ _ => by rw [← map_pow]; rfl
  have cm : ∀ a b : ℕ → End Y, (∀ m, Commute (a m) (b m)) → Commute (seq a) (seq b) := fun a b h =>
    (show Commute a b from _root_.funext h).map (piEnd fun _ : ℕ => Y)
  constructor <;> intro h
  · obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
    replace e := L.rankAt e
    rw [hL] at e
    choose t ht using sub_dvd_pow_sub_pow (C (Q.coeff 0)) (X * -Q.divX)
    rw [show C (Q.coeff 0) - X * -Q.divX = Q by linear_combination Q.X_mul_divX_add] at ht
    generalize -Q.divX = v at ht
    refine val_of_dvd (u := seq fun m => aeval z (X ^ n * v ^ m)) (k := n) h (cm _ _ fun m => ?_)
      (mv.unit (Q.coeff 0 ^ ·) fun m k => u (hP.mem_of_pow_mem m k)) ?_
    · have := (Commute.all (X ^ m) (X ^ n * v ^ m)).map (aeval (R := A) z)
      rwa [aeval_X_pow] at this
    have : ∀ m, Q.coeff 0 ^ m • z ^ n - z ^ m * aeval z (X ^ n * v ^ m) = aeval z (X ^ n * Q) * aeval z (t m) := fun m => by
      rw [← map_mul, show X ^ n * Q * t m = Q.coeff 0 ^ m • X ^ n - X ^ m * (X ^ n * v ^ m) by
        rw [smul_eq_C_mul, map_pow]; linear_combination -X ^ n * ht m]
      simp only [map_sub, map_smul, map_mul, aeval_X_pow]
    simp only [key, this]
    exact e.precomp (seq fun m => aeval z (t m))
  · refine val_of_dvd (u := seq fun m => if m = 0 then 0 else z ^ (m - 1)) (c := fun m => if m = 0 then 0 else 1) (k := 1) h
      (cm _ _ fun m => ?_) ?_ ?_
    · split_ifs; exacts [Commute.zero_right z, Commute.self_pow z _]
    · have := mv.zero ((fun m => if m = 0 then 0 else 1) - 1) fun k => (eventually_ne_atTop 0).mono fun m h => by simp [h]
      rw [map_sub, sub_eq_zero] at this
      simp [this]
    have : ∀ m, (if m = 0 then 0 else 1 : A) • (z ^ m) ^ 1 - z * (if m = 0 then 0 else z ^ (m - 1)) = 0 := fun m => by
      split_ifs with k
      · rw [zero_smul, mul_zero, sub_self]
      · rw [one_smul, pow_one, mul_pow_sub_one k, sub_self]
    simp only [key, this]
    exact rankAt_iff.2 ⟨1, by simp, (HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal HasRankModuloIdeal.zero).smul 1⟩

theorem val_seq {x : A →+* B} (h : Cuts x z j) {y : (ℕ → B) →+* R} {f : ℕ → End Y} {v : ℕ → B} (hv : ∀ m, Val x z j (f m) (v m)) :
    Val (y.comp (x.compLeft ℕ)) (seq fun _ => z) j (seq f) (y v) := by
  obtain ⟨n, o⟩ := h.one
  obtain ⟨c, u, o⟩ := rankAt_iff.1 o
  obtain ⟨𝔞, fg, le, o⟩ := o.fg
  obtain ⟨_, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  choose a ha using fun m => o.sandwich (f m)
  have key : ∀ {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y : Cx A} {z f : End Y} {c a : A} {r s : R}, IsUnit (x c) →
      RankAt x (c • z ^ n * f * c • z ^ n + a • c • z ^ n : End Y) j 0 → Val x z j (z ^ n) s →
      (Val x z j f r ↔ x c * s * r + x a ∈ ideal x z j) := by
    intro A R _ _ x Y z f c a r s u e hs
    obtain ⟨E, _, _, H, sm, zero, iff⟩ := exists_coh x Y j
    obtain ⟨k, hs⟩ := (iff ..).1 hs
    replace e := zero _ e
    simp only [mem_ideal, iff, map_add, map_mul, sm, map_pow, map_zero, mul_zero, zero_mul, smul_mul_assoc, mul_smul_comm] at e hs ⊢
    generalize H z = Z, H f = F at e hs
    rw [smul_comm (x a), ← smul_add, u.smul_eq_zero] at e
    have up : ∀ {G : E} {t : R} {m : ℕ} (l : ℕ), Z ^ m * G * Z ^ m = t • (Z ^ m * Z ^ m) → m ≤ l →
        Z ^ l * G * Z ^ l = t • (Z ^ l * Z ^ l) := by
      intro G t m l e le
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
      nth_rw 1 3 [add_comm]
      simpa only [pow_add, mul_assoc, mul_smul_comm, smul_mul_assoc] using congr(Z ^ l * $e * Z ^ l)
    have main : ∀ l ≥ k, x c • (Z ^ (l + n) * F * Z ^ (l + n) - r • (Z ^ (l + n) * Z ^ (l + n))) = -((x c * s * r + x a) • Z ^ (l + n + l)) := by
      intro l hl
      have e₁ : x c • (Z ^ (l + n) * F * Z ^ (n + l)) + x a • Z ^ (l + n + l) = 0 := by
        simpa only [pow_add, mul_add, add_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul] using congr(Z ^ l * $e * Z ^ l)
      have e₂ : Z ^ (l + n) * Z ^ (l + n) = s • Z ^ (l + n + l) := by
        have := congr($(up l hs hl) * Z ^ n)
        simp only [smul_mul_assoc, ← pow_add] at this ⊢
        rwa [add_assoc (l + n), add_right_comm l l] at this
      rw [add_comm n] at e₁
      rw [e₂]; linear_combination (norm := module) e₁
    constructor <;> rintro ⟨m, hm⟩
    · have := main (m + k) (by omega)
      rw [up _ hm (by omega), sub_self, smul_zero, zero_eq_neg] at this
      exact ⟨_, by rw [← smul_mul_assoc, this, zero_mul]⟩
    · have := main (m + k) (by omega)
      rw [show m + k + n + (m + k) = m + m + (k + k + n) by omega, pow_add _ (m + m), pow_add _ m m, ← smul_mul_assoc (_ + _), ← hm, zero_mul,
        neg_zero, u.smul_eq_zero, sub_eq_zero] at this
      exact ⟨_, this⟩
  obtain ⟨s, hs⟩ := h.exists_val (z ^ n)
  obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
  let G := y.comp (Pi.constRingHom ℕ B)
  have h' : Cuts ((y.comp (x.compLeft ℕ)).comp (Pi.constRingHom ℕ A)) z j := h.map G
  have hs' := (h'.val_lift L).2 (h.val_map G hs)
  have hI := (h'.ideal_lift L).trans (h.ideal_map G)
  rw [map_pow, hL] at hs'
  rw [hL] at hI
  refine (key (c := fun _ => c) (a := a) (u.map G) ?_ hs').2 ?_
  · rw [← map_pow]
    refine rankAt_iff.2 ⟨1, by simp, ((HasRankModIdealHomotopy.pi (fun k _ => g k) ha).le (Ideal.span_le.2 ?_)).smul 1⟩
    rintro _ ⟨k, rfl⟩
    exact (congrArg G (le (Ideal.subset_span ⟨k, rfl⟩))).trans (map_zero G)
  have mem := fun m => (key u (rankAt_iff.2 ⟨1, by simp, ((ha m).le le).smul 1⟩) hs).1 (hv m)
  obtain ⟨I, fg, e⟩ := h.exists_ideal
  obtain ⟨_, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (fg.map x)
  rw [hI]
  rw [e, ← hb] at mem ⊢
  choose t ht using fun m => Ideal.mem_span_range_iff_exists_fun.1 (mem m)
  have := congrArg y (show ∑ k, (fun m => t m k) * Pi.constRingHom ℕ B (b k) = (fun _ => x c) * (fun _ => s) * v + x.compLeft ℕ a from
    funext fun m => (Finset.sum_apply ..).trans (ht m))
  simp only [map_sum, map_mul, map_add] at this
  exact Set.mem_of_eq_of_mem this.symm (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem G (Ideal.subset_span ⟨k, rfl⟩)))

end ArtinAllFields.OperatorCalculus.RieszCalculus
