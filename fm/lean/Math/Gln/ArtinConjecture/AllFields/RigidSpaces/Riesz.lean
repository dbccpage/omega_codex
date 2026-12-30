import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory Polynomial IsLocalRing RieszCalculus

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S] {x : A →+* R} {y : A →+* S} {W Y Y' Y'' : Cx A} {i : ℤ} {r r' n : ℕ}

section
variable {f g : Y ⟶ Y'}

theorem RieszCalculus.HasRankModIdealHomotopy.rankAt (h : HasRankModIdealHomotopy (RingHom.ker x) r f i) : RankAt x f i r := rankAt_iff.2 ⟨1, by simp, h.smul 1⟩

theorem RankAt.mono (h : RankAt x f i r) (hr : r ≤ r') : RankAt x f i r' :=
  rankAt_iff.2 ((rankAt_iff.1 h).imp fun _ k => ⟨k.1, k.2.mono hr⟩)

theorem RankAt.of_ker (h : RankAt x f i r) (hk : ∀ a, x a = 0 → y a = 0) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) :
    RankAt y f i r := rankAt_iff.2 ((rankAt_iff.1 h).imp fun _ k => ⟨hu _ k.1, k.2.le hk⟩)

theorem RankAt.add (h : RankAt x f i r) (h' : RankAt x g i r') : RankAt x (f + g) i (r + r') := by
  obtain ⟨a, u, h⟩ := rankAt_iff.1 h
  obtain ⟨b, v, h'⟩ := rankAt_iff.1 h'
  exact rankAt_iff.2 ⟨a * b, map_mul x a b ▸ u.mul v, ((h.smul b).add (h'.smul a)).of_eq (by module)⟩

theorem RankAt.smul (h : RankAt x f i r) (a : A) : RankAt x (a • f) i r :=
  rankAt_iff.2 ((rankAt_iff.1 h).imp fun _ k => ⟨k.1, (k.2.smul a).of_eq (smul_comm ..)⟩)

theorem RankAt.of_smul {a : A} (h : RankAt x (a • f) i r) (u : IsUnit (x a)) : RankAt x f i r :=
  let ⟨b, v, h⟩ := rankAt_iff.1 h; rankAt_iff.2 ⟨b * a, map_mul x b a ▸ v.mul u, h.of_eq (smul_smul ..)⟩

theorem RankAt.precomp (h : RankAt x f i r) (k : W ⟶ Y) : RankAt x (k ≫ f) i r :=
  rankAt_iff.2 ((rankAt_iff.1 h).imp fun _ e => ⟨e.1, (e.2.pre k).of_eq (Linear.comp_smul ..)⟩)

theorem RankAt.postcomp (h : RankAt x f i r) (k : Y' ⟶ W) : RankAt x (f ≫ k) i r :=
  rankAt_iff.2 ((rankAt_iff.1 h).imp fun _ e => ⟨e.1, (e.2.post k).of_eq (Linear.smul_comp ..)⟩)

variable (x) in
theorem Htpy.null (h : Htpy f g) : Null x (f - g) := fun _ => (HasRankModIdealHomotopy.of_htpy h).rankAt

theorem null_smul {a : A} (h : x a = 0) (f : Y ⟶ Y') : Null x (a • f) := fun i =>
  (HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (f := a • f) (.of_mem (Submodule.smul_mem_smul (n := f.f i) h trivial))).rankAt

variable (x f i) in
theorem exists_rankAt [Module.Finite A (Y.X i)] [Module.Projective A (Y.X i)] : ∃ r, RankAt x f i r := by
  obtain ⟨r, t, s, -, -, e⟩ := Module.Finite.exists_comp_eq_id_of_projective A (Y.X i)
  refine ⟨r, (HasRankModIdealHomotopy.hasRankModIdealHomotopy_of_rankModIdeal (HasRankModuloIdeal.post (g := 𝟙 (Y.X i)) ⟨ModuleCat.ofHom s, ModuleCat.ofHom t, ?_⟩ (f.f i))).rankAt⟩
  convert Submodule.zero_mem _
  exact sub_eq_zero.2 (ModuleCat.hom_ext e.symm)

end

variable {z w : End Y} {z' : End Y'} {z'' : End Y''}

namespace RieszCalculus

theorem of_eq {f g : Y ⟶ Y'} (h : RankAt x f i r) (e : f = g) : RankAt x g i r := e ▸ h

theorem near {f g : Y ⟶ Y'} (e : RankAt x (f - g) i 0) : RankAt x f i r ↔ RankAt x g i r :=
  ⟨fun h => of_eq (h.add (e.smul (-1))) (by module), fun h => of_eq (h.add e) (by module)⟩

theorem of_dvd {p q : A[X]} (h : RankAt x (aeval z p : End Y) i r) (e : p ∣ q) : RankAt x (aeval z q : End Y) i r := by
  obtain ⟨k, rfl⟩ := e
  rw [map_mul]; exact h.precomp _

theorem comm_aeval {a : Y ⟶ Y'} (h : Null x (z ≫ a - a ≫ z')) (q : A[X]) :
    Null x ((aeval z q : End Y) ≫ a - a ≫ (aeval z' q : End Y')) := fun i => by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C]
    exact Htpy.null x ⟨.ofEq (Linear.smul_comp _ _ _ c (𝟙 Y) a)⟩ i
  | add p q s t =>
    have e : ∀ (u v : Y ⟶ Y) (u' v' : Y' ⟶ Y'), u ≫ a - a ≫ u' + (v ≫ a - a ≫ v') = (u + v) ≫ a - a ≫ (u' + v') := by
      intros; simp; abel
    rw [map_add, map_add]; exact of_eq (s.add t) (e ..)
  | monomial n c k =>
    have e : ∀ (u v : Y ⟶ Y) (u' v' : Y' ⟶ Y'), v ≫ (u ≫ a - a ≫ u') + (v ≫ a - a ≫ v') ≫ u' = (v ≫ u) ≫ a - a ≫ v' ≫ u' := by
      intros; simp
    rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X]
    exact of_eq ((k.precomp z).add ((h i).postcomp _)) (e ..)

theorem thick (h : RankAt x z i r) (hk : ∀ a, x a = 0 → IsNilpotent (y a)) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) :
    ∀ᶠ n in Filter.atTop, RankAt y (z ^ n : End Y) i (r * n) := by
  obtain ⟨c, u, h⟩ := rankAt_iff.1 h
  obtain ⟨I, fg, le, h⟩ := h.fg
  obtain ⟨k, e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := RingHom.ker y)
    (fun a m => (hk a (le m)).imp fun n e => (map_pow y a n).trans e) fg
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact rankAt_iff.2 ⟨c ^ n, map_pow y c n ▸ (hu _ u).pow n,
    ((HasRankModIdealHomotopy.pow (z := c • z) h n).le ((Ideal.pow_le_pow_right hn).trans e)).of_eq (_root_.smul_pow c z n)⟩

theorem splitAt_iff : SplitAt x z i n ↔ (∃ r, RankAt x (aeval z (X ^ n : A[X]) : End Y) i r) ∧
    ∃ Q : A[X], IsUnit (x (Q.coeff 0)) ∧ RankAt x (aeval z (X ^ n * Q) : End Y) i 0 := by
  simp only [SplitAt, map_mul, map_pow, aeval_X]

variable (x z z' i n) in
def Dom : Prop := ∀ (q : A[X]) r, RankAt x (aeval z' q : End Y') i r → RankAt x (aeval z (X ^ n * q) : End Y) i r

theorem transfer {m : ℕ} (h : SplitAt x z' i m) (k : Dom x i n z z') : SplitAt x z i (n + m) := by
  obtain ⟨⟨r, a⟩, Q, u, b⟩ := splitAt_iff.1 h
  exact splitAt_iff.2 ⟨⟨r, of_dvd (k _ _ a) ⟨1, by ring⟩⟩, Q, u, of_dvd (k _ _ b) ⟨1, by ring⟩⟩

theorem transfer_nil (h : ∃ m : ℕ, RankAt x (z' ^ m : End Y') i r) (k : Dom x i n z z') : ∃ m : ℕ, RankAt x (z ^ m : End Y) i r := by
  obtain ⟨m, h⟩ := h
  have := k (X ^ m) r (by rwa [map_pow, aeval_X])
  rw [← pow_add, map_pow, aeval_X] at this
  exact ⟨_, this⟩

theorem dom_congr (e : Null x (z - w : End Y)) : Dom x i 0 w z := fun q _ h => by
  rw [pow_zero, one_mul]; exact (near (comm_aeval (z := z) (z' := w) (a := 𝟙 Y) e q i)).1 h

theorem dom_factor (a : Y ⟶ Y') (b : Y' ⟶ Y) (e : Null x (z ^ n - End.of (a ≫ b) : End Y))
    (c : Null x (z ≫ a - a ≫ z') ∨ Null x (z' ≫ b - b ≫ z)) : Dom x i n z z' := fun q _ h => by
  rcases c with c | c
  · rw [map_mul, map_pow, aeval_X]
    exact (near (of_eq ((e i).precomp (aeval z q)) (Preadditive.comp_sub ..))).2 (((near (comm_aeval c q i)).2 (h.precomp a)).postcomp b)
  · rw [mul_comm, map_mul, map_pow, aeval_X]
    exact (near (of_eq ((e i).postcomp (aeval z q)) (Preadditive.sub_comp ..))).2 (((near (comm_aeval c q i)).1 (h.postcomp b)).precomp a)

theorem riesz_aeval (h : Riesz x z) {p : A[X]} (hp : X ∣ p)
    (k : ∀ Q : A[X], IsUnit (x (Q.coeff 0)) → ∃ Q' : A[X], IsUnit (x (Q'.coeff 0)) ∧ Q ∣ Q'.comp p) : Riesz x (aeval z p) := fun i => by
  obtain ⟨n, h⟩ := h i
  obtain ⟨⟨r, a⟩, Q, u, b⟩ := splitAt_iff.1 h
  obtain ⟨Q', u', d⟩ := k Q u
  simp only [splitAt_iff, ← aeval_comp, mul_comp, X_pow_comp]
  exact ⟨n, ⟨r, of_dvd a (pow_dvd_pow_of_dvd hp n)⟩, Q', u', of_dvd b (mul_dvd_mul (pow_dvd_pow_of_dvd hp n) d)⟩

theorem exists_norm (Q : A[X]) (hn : n ≠ 0) : ∃ Q' : A[X], Q'.coeff 0 = Q.coeff 0 ^ n ∧ Q ∣ Q'.comp (X ^ n) := by
  nontriviality A
  refine ⟨resultant (X ^ n - C X) (Q.map C) n Q.natDegree, ?_, ?_⟩
  · have e : (Q.map C).map constantCoeff = Q := by ext; simp
    rw [← constantCoeff_apply, ← resultant_map_map, e]
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, constantCoeff_apply, coeff_X_zero, map_zero, sub_zero]
    exact resultant_X_pow_left _ _ _ le_rfl
  · obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (X ^ n - C X : A[X][X]) (Q.map C) (m := n) (n := Q.natDegree)
      natDegree_X_pow_sub_C.le natDegree_map_le (.inl hn)
    have c : (compRingHom (X ^ n : A[X])).comp C = C := RingHom.ext fun _ => C_comp
    exact ⟨q.eval₂ (compRingHom (X ^ n)) X, by simpa [eval₂_map, c] using congr(eval₂ (compRingHom (X ^ n : A[X])) X $e.symm)⟩

theorem shift_aeval (k : ℤ) (q : A[X]) :
    RankAt x (aeval (End.of ((shiftFunctor (Cx A) k).map z)) q : End _) i r ↔ RankAt x (aeval z q : End Y) (i + k) r := by
  let φ : End Y →ₐ[A] End ((shiftFunctor (Cx A) k).obj Y) :=
    ⟨⟨⟨⟨(shiftFunctor (Cx A) k).map, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  change RankAt x (aeval (φ z) q : End _) i r ↔ _
  rw [aeval_algHom_apply, rankAt_iff, rankAt_iff]
  exact exists_congr fun c => and_congr_right' (HasRankModIdealHomotopy.shift (f := c • aeval z q) k)

end RieszCalculus

theorem SplitAt.mono (h : SplitAt x z i n) {m : ℕ} (hm : n ≤ m) : SplitAt x z i m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact transfer h fun q _ e => of_dvd e (dvd_mul_left ..)

theorem Nil.riesz (h : Nil x z) : Riesz x z := fun i =>
  (h i).imp fun _ k => ⟨⟨0, k⟩, 1, by simp, k.precomp _⟩

theorem Sharp.riesz (h : Sharp x z) : Riesz x z := fun i => ⟨1, h i⟩

theorem Sharp.of_ker (h : Sharp x z) (hk : ∀ a, x a = 0 → y a = 0) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) : Sharp y z := fun i =>
  ⟨(h i).1.imp fun _ k => k.of_ker hk hu, (h i).2.imp fun _ k => ⟨hu _ k.1, k.2.of_ker hk hu⟩⟩

theorem Nil.of_ker (h : Nil x z) (hk : ∀ a, x a = 0 → IsNilpotent (y a)) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) : Nil y z := fun i => by
  obtain ⟨n, h⟩ := h i
  obtain ⟨k, h⟩ := (thick h hk hu).exists
  exact ⟨n * k, by rwa [zero_mul, ← pow_mul] at h⟩

theorem Riesz.of_ker (h : Riesz x z) (hk : ∀ a, x a = 0 → IsNilpotent (y a)) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) :
    Riesz y z := fun i => by
  obtain ⟨n, h⟩ := h i
  obtain ⟨⟨r, a⟩, Q, u, b⟩ := splitAt_iff.1 h
  obtain ⟨k, a, b⟩ := ((thick a hk hu).and (thick b hk hu)).exists
  rw [← map_pow, ← pow_mul] at a
  rw [← map_pow, mul_pow, ← pow_mul, zero_mul] at b
  exact ⟨n * k, splitAt_iff.2 ⟨⟨_, a⟩, _, by simpa only [coeff_zero_eq_eval_zero, eval_pow, map_pow] using (hu _ u).pow k, b⟩⟩

theorem Riesz.map (h : Riesz x z) (g : R →+* S) : Riesz (g.comp x) z :=
  h.of_ker (fun a e => by simp [e]) fun _ u => u.map g

theorem riesz_of_rank {K : Type} [Field K] {x : A →+* K} (h : ∀ i, ∃ n r : ℕ, RankAt x (z ^ n : End Y) i r) : Riesz x z := fun i => by
  obtain ⟨n, r, h⟩ := h i
  replace h : RankAt x (aeval z (X ^ (n + 1) : A[X]) : End Y) i r := by rw [map_pow, aeval_X, pow_succ]; exact h.precomp _
  obtain ⟨c, u, G, g, s⟩ := rankAt_iff.1 h
  obtain ⟨m, Q, v, s⟩ := s.fitting (RingHom.ker_ne_top x)
  have k := HasRankModIdealHomotopy.rankAt ⟨_, CongruentModHomotopy.aeval (z := c • aeval z (X ^ (n + 1) : A[X])) g _, s⟩
  rw [← map_smul, ← aeval_comp, mul_comp, X_pow_comp, _root_.smul_pow, smul_mul_assoc, map_smul] at k
  refine ⟨(n + 1) * (m + 1), splitAt_iff.2 ⟨⟨r, of_dvd h (pow_dvd_pow _ (by nlinarith))⟩, Q.comp (c • X ^ (n + 1)), ?_,
    of_dvd (k.of_smul (map_pow x c m ▸ u.pow m)) ⟨X ^ (n + 1), by ring⟩⟩⟩
  simpa [coeff_zero_eq_eval_zero] using v

theorem riesz_of_eigenvalue {c : A} (u : IsUnit (x c)) (h : ∀ i, ∃ n r : ℕ, RankAt x (z ^ n : End Y) i r)
    (e : Nil x (z * (z - algebraMap A _ c))) : Riesz x z := fun i => by
  obtain ⟨n, r, h⟩ := h i
  obtain ⟨m, e⟩ := e i
  refine ⟨n + m, splitAt_iff.2 ⟨⟨r, of_dvd (p := X ^ n) (by rwa [map_pow, aeval_X]) (pow_dvd_pow _ (by omega))⟩, (X - C c) ^ m, ?_,
    of_dvd (p := (X * (X - C c)) ^ m) (by rwa [map_pow, map_mul, map_sub, aeval_X, aeval_C]) ⟨X ^ n, by rw [mul_pow]; ring⟩⟩⟩
  simpa [coeff_zero_eq_eval_zero] using u.neg.pow m

theorem Riesz.congr (h : Riesz x z) (e : Null x (z - w : End Y)) : Riesz x w := fun i =>
  let ⟨_, k⟩ := h i; ⟨_, transfer k (dom_congr e)⟩

theorem Nil.congr (h : Nil x z) (e : Null x (z - w : End Y)) : Nil x w := fun i =>
  transfer_nil (h i) (dom_congr e)

theorem Sharp.congr (h : Sharp x z) (e : Null x (z - w : End Y)) : Sharp x w := fun i =>
  transfer (n := 0) (m := 1) (h i) (dom_congr e)

theorem Riesz.smul (h : Riesz x z) {c : A} (u : IsUnit (x c)) : Riesz x (c • z) := by
  have := riesz_aeval h (dvd_mul_left X (C c)) fun Q v =>
    ⟨Q.scaleRoots c, by rw [coeff_scaleRoots, map_mul, map_pow]; exact v.mul (u.pow _), by
      rw [Polynomial.comp, scaleRoots_eval₂_mul, eval₂_C_X]; exact dvd_mul_left ..⟩
  rwa [← smul_eq_C_mul, map_smul, aeval_X] at this

theorem riesz_pow (hn : n ≠ 0) : Riesz x (z ^ n) ↔ Riesz x z := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨m, a, Q, u, b⟩ := h i
    exact ⟨n * m, by rwa [pow_mul], Q.comp (X ^ n), by simpa [coeff_zero_eq_eval_zero, hn] using u,
      by rwa [pow_mul, aeval_comp, map_pow, aeval_X]⟩
  · have := riesz_aeval h (dvd_pow_self X hn) fun Q v =>
      (exists_norm Q hn).imp fun _ k => ⟨by rw [k.1, map_pow]; exact v.pow _, k.2⟩
    rwa [map_pow, aeval_X] at this

theorem riesz_shift (k : ℤ) : Riesz x (End.of ((shiftFunctor (Cx A) k).map z)) ↔ Riesz x z := by
  simp only [Riesz, splitAt_iff, shift_aeval]
  exact ⟨fun h i => by simpa only [sub_add_cancel] using h (i - k), fun h i => h _⟩

theorem nil_shift (k : ℤ) : Nil x (End.of ((shiftFunctor (Cx A) k).map z)) ↔ Nil x z := by
  have := fun i n => shift_aeval (x := x) (z := z) (i := i) (r := 0) k (X ^ n)
  simp only [map_pow, aeval_X] at this
  simp only [Nil, this]
  exact ⟨fun h i => by simpa only [sub_add_cancel] using h (i - k), fun h i => h _⟩

theorem Riesz.of_factor (h : Riesz x z') (a : Y ⟶ Y') (b : Y' ⟶ Y) (e : Null x (z ^ n - End.of (a ≫ b) : End Y))
    (c : Null x (z ≫ a - a ≫ z') ∨ Null x (z' ≫ b - b ≫ z)) : Riesz x z := fun i =>
  let ⟨_, k⟩ := h i; ⟨_, transfer k (dom_factor a b e c)⟩

theorem Nil.of_factor (h : Nil x z') (a : Y ⟶ Y') (b : Y' ⟶ Y) (e : Null x (z ^ n - End.of (a ≫ b) : End Y))
    (c : Null x (z ≫ a - a ≫ z') ∨ Null x (z' ≫ b - b ≫ z)) : Nil x z := fun i =>
  transfer_nil (h i) (dom_factor a b e c)

def WeakKer (f : Y' ⟶ Y) (g : Y ⟶ Y'') : Prop := ∀ (W : Cx A) (k : W ⟶ Y), Htpy (k ≫ g) 0 → ∃ l : W ⟶ Y', Htpy k (l ≫ f)

theorem RieszCalculus.ghost {W' : Cx A} {f : Y' ⟶ Y} {g : Y ⟶ Y''} {α : W ⟶ Y} {β : Y ⟶ W'} (k : WeakKer f g) (h : RankAt x (α ≫ g) i r)
    (h' : RankAt x (f ≫ β) i r') : RankAt x (α ≫ β) i (r + r') := by
  obtain ⟨a, u, h⟩ := rankAt_iff.1 h
  obtain ⟨b, v, h'⟩ := rankAt_iff.1 h'
  rw [← Linear.smul_comp] at h
  rw [← Linear.comp_smul] at h'
  exact rankAt_iff.2 ⟨a * b, map_mul x a b ▸ u.mul v, (HasRankModIdealHomotopy.ghost k h h').of_eq (by rw [Linear.smul_comp, Linear.comp_smul, smul_smul])⟩

theorem RieszCalculus.middle {f : Y' ⟶ Y} {g : Y ⟶ Y''} (h : WeakKer f g) (cf : Null x (z' ≫ f - f ≫ z)) (cg : Null x (z ≫ g - g ≫ z''))
    {p q : A[X]} (s : RankAt x (aeval z' p : End Y') i r) (t : RankAt x (aeval z'' q : End Y'') i r') :
    RankAt x (aeval z (p * q) : End Y) i (r' + r) := by
  rw [map_mul]
  exact ghost h ((near (comm_aeval cg q i)).2 (t.precomp g)) ((near (comm_aeval cf p i)).1 (s.postcomp f))

open Pretriangulated in
theorem weakKer_of_dist {f : Y' ⟶ Y} {g : Y ⟶ Y''} {δ}
    (h : Triangle.mk ((HomotopyCategory.quotient _ _).map f) ((HomotopyCategory.quotient _ _).map g) δ ∈ distTriang _) :
    WeakKer f g := fun W k ⟨e⟩ => by
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ h ((HomotopyCategory.quotient _ _).map k)
    ((HomotopyCategory.eq_of_homotopy _ _ e).trans (Functor.map_zero ..))
  obtain ⟨l, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective l
  exact ⟨l, ⟨HomotopyCategory.homotopyOfEq _ _ hl⟩⟩

theorem WeakKer.splitAt {f : Y' ⟶ Y} {g : Y ⟶ Y''} (h : WeakKer f g) (cf : Null x (z' ≫ f - f ≫ z)) (cg : Null x (z ≫ g - g ≫ z''))
    {m : ℕ} (h' : SplitAt x z' i n) (h'' : SplitAt x z'' i m) : SplitAt x z i (n + m) := by
  obtain ⟨⟨r, a⟩, Q, u, b⟩ := splitAt_iff.1 h'
  obtain ⟨⟨r', a'⟩, Q', u', b'⟩ := splitAt_iff.1 h''
  exact splitAt_iff.2 ⟨⟨_, of_dvd (middle h cf cg a a') ⟨1, by ring⟩⟩, Q * Q', by rw [mul_coeff_zero, map_mul]; exact u.mul u',
    of_dvd (middle h cf cg b b') ⟨1, by ring⟩⟩

theorem WeakKer.nil {f : Y' ⟶ Y} {g : Y ⟶ Y''} (h : WeakKer f g) (cf : Null x (z' ≫ f - f ≫ z)) (cg : Null x (z ≫ g - g ≫ z''))
    (h' : Nil x z') (h'' : Nil x z'') : Nil x z := fun i =>
  let ⟨n, k⟩ := h' i
  transfer_nil (n := n) (h'' i) fun _ _ e => middle (r := 0) h cf cg (by rwa [map_pow, aeval_X]) e

theorem riesz_of_cross {C' C'' : Cx A} {a : C' ⟶ Y} {b : Y ⟶ C''} {f : Y' ⟶ Y} {g : Y ⟶ Y''} (ha : WeakKer a g) (hb : WeakKer f b)
    (cf : Null x (z' ≫ f - f ≫ z)) (cg : Null x (z ≫ g - g ≫ z'')) (pole : Null x (a ≫ (z ^ n : End Y) ≫ b))
    (h' : Riesz x z') (h'' : Riesz x z'') : Riesz x z := fun i => by
  have key : ∀ {p q : A[X]} {r r' : ℕ}, RankAt x (aeval z' p : End Y') i r → RankAt x (aeval z'' q : End Y'') i r' →
      RankAt x (aeval z (p * (X ^ n * q)) : End Y) i (r' + 0 + r) := by
    intro p q r r' s t
    rw [map_mul, map_mul, map_pow, aeval_X]
    have k := ghost ha ((near (comm_aeval cg q i)).2 (t.precomp g)) (pole i)
    exact ghost (α := (z ^ n * aeval z q : End Y)) hb k ((near (comm_aeval cf p i)).1 (s.postcomp f))
  obtain ⟨k, h'⟩ := h' i
  obtain ⟨m, h''⟩ := h'' i
  obtain ⟨⟨r, a⟩, Q, u, b⟩ := splitAt_iff.1 h'
  obtain ⟨⟨r', a'⟩, Q', u', b'⟩ := splitAt_iff.1 h''
  exact ⟨k + n + m, splitAt_iff.2 ⟨⟨_, of_dvd (key a a') ⟨1, by ring⟩⟩, Q * Q', by rw [mul_coeff_zero, map_mul]; exact u.mul u',
    of_dvd (key b b') ⟨1, by ring⟩⟩⟩

end ArtinAllFields.OperatorCalculus
