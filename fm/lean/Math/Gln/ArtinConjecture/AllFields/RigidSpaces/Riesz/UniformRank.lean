import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.RankModuloIdeal
noncomputable section
namespace ArtinAllFields.OperatorCalculus.RieszCalculus
open CategoryTheory Polynomial Filter

variable {A R : Type} [CommRing A] [CommRing R] {𝔞 : Ideal A} {M N : ModuleCat.{0} A} {r : ℕ} {S : Submonoid A}

theorem HasRankModuloIdeal.square {W V : M ⟶ M} {c : A} (h : HasRankModuloIdeal 𝔞 r W) (e : HasRankModuloIdeal (𝔞 * 𝔞) 0 (c • W - W ≫ V ≫ W)) : HasRankModuloIdeal (𝔞 * 𝔞) r ((c * c) • W) := by
  obtain ⟨F, f, u⟩ := h.split
  have f : HasRankModuloIdeal (𝔞 * 𝔞) r F := f.le bot_le
  have a := (f.pre (W ≫ V)).post (V ≫ W + c • 𝟙 _ - V ≫ F)
  refine ((a.add ((u.comp (u.pre V)).pre (W ≫ V))).add (e.post (V ≫ W + c • 𝟙 _ - V ≫ F))).of_eq ?_
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add, Category.assoc]
  ext m
  simp
  module

theorem HasRankModuloIdeal.powers {G : End M} (h : HasRankModuloIdeal 𝔞 r G) {n : ℕ} {Q : A[X]} (u : Q.coeff 0 ∈ S) (e : HasRankModuloIdeal 𝔞 0 (aeval G (X ^ n * Q) : End M)) (k : ℕ) :
    ∃ (n : ℕ) (Q : A[X]), ∃ c ∈ S, Q.coeff 0 ∈ S ∧ HasRankModuloIdeal (𝔞 ^ 2 ^ k) 0 (aeval G (X ^ n * Q) : End M) ∧
      HasRankModuloIdeal (𝔞 ^ 2 ^ k) r (aeval G (C c * X ^ n) : End M) := by
  have dvd : ∀ {I : Ideal A} {r} {p q : A[X]}, HasRankModuloIdeal I r (aeval G p : End M) → p ∣ q → HasRankModuloIdeal I r (aeval G q : End M) := by
    rintro I r p _ h ⟨k, rfl⟩; rw [map_mul]; exact h.pre _
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    exact ⟨n + 1, Q, 1, one_mem _, u, dvd e ⟨X, by ring⟩, dvd (p := X) (by rwa [aeval_X]) ⟨C 1 * X ^ n, by ring⟩⟩
  | succ k ih =>
    obtain ⟨n, Q, c, hc, u, e, h⟩ := ih
    rw [pow_succ, pow_mul, sq]
    generalize 𝔞 ^ 2 ^ k = I at e h
    have e : HasRankModuloIdeal (I * I) 0 (aeval G (X ^ n * Q * (X ^ n * Q)) : End M) := by rw [map_mul]; exact e.comp e
    obtain ⟨Q, u, e⟩ : ∃ Q : A[X], Q.coeff 0 ∈ S ∧ HasRankModuloIdeal (I * I) 0 (aeval G (X ^ (n + n) * Q) : End M) :=
      ⟨Q * Q, by rw [mul_coeff_zero]; exact mul_mem u u, dvd e ⟨1, by ring⟩⟩
    replace h := dvd (q := C c * X ^ (n + n)) h ⟨X ^ n, by ring⟩
    generalize n + n = m at e h
    obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (C (Q.coeff 0)) (X * -Q.divX) m
    rw [show C (Q.coeff 0) - X * -Q.divX = Q by linear_combination Q.X_mul_divX_add] at ht
    generalize -Q.divX = v at ht
    have k := dvd (q := (c * Q.coeff 0 ^ m) • (C c * X ^ m) - C c * X ^ m * v ^ m * (C c * X ^ m)) e
      ⟨C c ^ 2 * t, by rw [smul_eq_C_mul, map_mul, map_pow]; linear_combination C c ^ 2 * X ^ m * ht⟩
    rw [map_sub, map_smul, map_mul _ (_ * v ^ m), map_mul _ _ (v ^ m)] at k
    have hd := mul_mem hc (pow_mem u m)
    refine ⟨m, Q, _, mul_mem (mul_mem hd hd) hc, u, e, ?_⟩
    rw [C_mul, mul_assoc (C _), ← smul_eq_C_mul, map_smul]
    exact h.square k

variable {Y : Cx A} {z : End Y} {i : ℤ}

variable (S 𝔞 r i) in
def Bounded (w : End Y) : Prop := ∃ c ∈ S, ∃ a : ℕ → A, a (r + 1) ∈ S ∧ HasRankModIdealHomotopy 𝔞 r (c • w : End Y) i ∧
  HasRankModIdealHomotopy 𝔞 0 (w * ∑ k ∈ Finset.range (r + 2), a k • w ^ (r + 1 - k) : End Y) i

theorem bounded_pow [Nontrivial A] {n m : ℕ} {Q : A[X]} {c : A} (hc : c ∈ S) (u : Q.coeff 0 ∈ S)
    (e : HasRankModIdealHomotopy 𝔞 0 (aeval z (X ^ n * Q) : End Y) i) (h : HasRankModIdealHomotopy 𝔞 r (aeval z (C c * X ^ n) : End Y) i) (hm : n ≤ m) :
    Bounded 𝔞 r S i (z ^ m) := by
  obtain ⟨v, hv⟩ : ∃ v, AdjoinRoot.mk Q (C (Q.coeff 0)) = AdjoinRoot.mk Q (X * v) :=
    ⟨-Q.divX, AdjoinRoot.mk_eq_mk.2 ⟨1, by linear_combination Q.X_mul_divX_add⟩⟩
  obtain ⟨w, d, hd, hw, inv⟩ : ∃ w : A[X], ∃ d ∈ S, C c * X ^ n ∣ w ∧ AdjoinRoot.mk Q (C d) = AdjoinRoot.mk Q (X ^ m * w) :=
    ⟨C c * X ^ n * v ^ (n + m), _, mul_mem hc (pow_mem u (n + m)), ⟨_, rfl⟩, by simp only [map_mul, map_pow, hv]; ring⟩
  obtain ⟨G, g, s⟩ := h.dvd hw
  obtain ⟨P, mo, deg, s⟩ := s.monic
  have k : HasRankModIdealHomotopy 𝔞 0 (aeval z (P.comp w) : End Y) i := by rw [aeval_comp]; exact ⟨_, g.aeval P, s⟩
  refine ⟨c, hc, fun k => P.coeff k * d ^ k, ?_, ?_, ?_⟩
  · dsimp only; rw [← deg, mo.coeff_natDegree, one_mul]; exact pow_mem hd _
  · have := h.dvd (mul_dvd_mul_left (C c) (pow_dvd_pow X hm))
    rwa [← smul_eq_C_mul, map_smul, map_pow, aeval_X] at this
  have q : Q ∣ ∑ k ∈ Finset.range (r + 2), (P.coeff k * d ^ k) • (X ^ m) ^ (r + 1 - k) - (X ^ m) ^ (r + 1) * P.comp w := by
    rw [← AdjoinRoot.mk_eq_mk, Polynomial.comp, eval₂_eq_sum_range, deg, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hk)
    rw [hl, Nat.add_sub_cancel_left]
    simp only [smul_eq_C_mul, map_mul, map_pow, inv]; ring
  have add : ∀ {p q : A[X]}, HasRankModIdealHomotopy 𝔞 0 (aeval z p : End Y) i → HasRankModIdealHomotopy 𝔞 0 (aeval z q : End Y) i → HasRankModIdealHomotopy 𝔞 0 (aeval z (p + q) : End Y) i :=
    fun a b => by rw [map_add]; exact a.add b
  have := add (e.dvd (mul_dvd_mul (pow_dvd_pow X hm) q)) (k.dvd ((dvd_mul_left _ ((X ^ m) ^ (r + 1))).mul_left (X ^ m)))
  rw [← mul_add, sub_add_cancel] at this
  simpa only [map_mul, map_sum, map_smul, map_pow, aeval_X] using this

theorem exists_bounded {P : Ideal A} [hP : P.IsPrime] {c : A} (hc : c ∈ P.primeCompl) {n : ℕ} (h : HasRankModIdealHomotopy P r (c • z ^ n : End Y) i) :
    ∃ 𝔞 : Ideal A, 𝔞.FG ∧ 𝔞 ≤ P ∧ ∀ k : ℕ, ∀ᶠ m : ℕ in atTop, Bounded (𝔞 ^ k) r P.primeCompl i (z ^ m) := by
  have : Nontrivial A := (Ideal.Quotient.mk P).domain_nontrivial
  obtain ⟨G, g, s⟩ : HasRankModIdealHomotopy P r (aeval z (C c * X ^ (n + 1)) : End Y) i :=
    .dvd (p := C c * X ^ n) (by rwa [← smul_eq_C_mul, map_smul, map_pow, aeval_X]) ⟨X, by ring⟩
  obtain ⟨_, Q, u, e⟩ := s.fitting hP.ne_top
  obtain ⟨I, fI, lI, s⟩ := s.fg
  obtain ⟨J, fJ, lJ, e⟩ := e.fg
  refine ⟨I ⊔ J, Submodule.FG.sup fI fJ, sup_le lI lJ, fun k => ?_⟩
  obtain ⟨a, Q, d, hd, u, e, s⟩ := (s.le le_sup_left).powers (S := P.primeCompl) u (e.le le_sup_right) k
  have le : (I ⊔ J) ^ 2 ^ k ≤ (I ⊔ J) ^ k := Ideal.pow_le_pow_right Nat.lt_two_pow_self.le
  replace e : HasRankModIdealHomotopy _ _ _ _ := ⟨_, g.aeval _, e.le le⟩
  replace s : HasRankModIdealHomotopy _ _ _ _ := ⟨_, g.aeval _, s.le le⟩
  rw [← aeval_comp, mul_comp, X_pow_comp] at e s
  filter_upwards [eventually_ge_atTop ((n + 1) * a)] with m hm
  exact bounded_pow (Q := C c ^ a * Q.comp (C c * X ^ (n + 1))) (mul_mem hd (pow_mem hc a))
    (by simpa [coeff_zero_eq_eval_zero] using mul_mem (pow_mem hc a) u) (e.dvd ⟨1, by ring⟩)
    (s.dvd ⟨1, by rw [C_comp, map_mul, map_pow]; ring⟩) hm

theorem HasRankModIdealHomotopy.pi {I : Type} {A : I → Type} [∀ n, CommRing (A n)] {Y Y' : ∀ n, Cx (A n)} {f : ∀ n, Y n ⟶ Y' n} {ι : Type} [Fintype ι]
    (g : ι → ∀ n, A n) (h : ∀ n, HasRankModIdealHomotopy (.span (.range fun k => g k n)) r (f n) i) : HasRankModIdealHomotopy (.span (.range g)) r (piMap f) i := by
  simp only [hasRankModIdealHomotopy_iff rfl rfl] at h ⊢
  choose a b s t h using h
  have key : ∀ n, ∀ F ∈ Ideal.span (.range fun k => g k n) • (⊤ : Submodule (A n) ((Y n).X i ⟶ (Y' n).X i)),
      ∃ u : ι → ((Y n).X i ⟶ (Y' n).X i), F = ∑ k, g k n • u k := fun n F m => by
    refine Submodule.smul_induction_on m (fun a ha u _ => ?_) ?_
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ha
      exact ⟨fun k => c k • u, by simp only [Finset.sum_smul, smul_smul, mul_comm]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, by simp [Finset.sum_add_distrib]⟩
  choose u e using fun n => key n _ (h n)
  let φ : (∀ n, (Y n).X i ⟶ (Y' n).X i) →ₗ[∀ n, A n] ((OperatorCalculus.pi Y).X i ⟶ (OperatorCalculus.pi Y').X i) :=
    ⟨⟨fun F => piMod.map F, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let σ : (∀ n, Fin r → A n) ≃ₗ[∀ n, A n] (Fin r → ∀ n, A n) :=
    ⟨⟨⟨fun v k n => v n k, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v n k => v k n, fun _ => rfl, fun _ => rfl⟩
  refine ⟨piMod.map a, piMod.map b, piMod.map s ≫ ModuleCat.ofHom σ.toLinearMap, ModuleCat.ofHom σ.symm.toLinearMap ≫ piMod.map t, ?_⟩
  have : φ (∑ k, g k • fun n => u n k) ∈ Ideal.span (.range g) • (⊤ : Submodule (∀ n, A n) _) := by
    rw [map_sum]
    exact sum_mem fun k _ => by rw [map_smul]; exact Submodule.smul_mem_smul (Ideal.subset_span ⟨k, rfl⟩) trivial
  rw [show (∑ k, g k • fun n => u n k) = _ from funext fun n => (Finset.sum_apply ..).trans (e n).symm] at this
  exact this

theorem move {P : Ideal A} [P.IsPrime] {y : (ℕ → A) →+* R} (mv : IsMove P y) {c : A} (hc : c ∉ P) {n : ℕ}
    (h : HasRankModIdealHomotopy P r (c • z ^ n : End Y) i) : RankAt y (seq fun m => z ^ m) i r ∧ SplitAt y (seq fun m => z ^ m) i 1 := by
  classical
  obtain ⟨𝔞, ⟨s, rfl⟩, le, h⟩ := exists_bounded hc h
  let t := insert 0 s
  let T (m k : ℕ) := Bounded (.span (.range fun g : t => g.1 ^ k)) r P.primeCompl i (z ^ m)
  have T0 : ∀ m, T m 0 := fun m => by
    have e : ⊤ ≤ Ideal.span (.range fun g : t => g.1 ^ 0) :=
      ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span (by exact ⟨⟨0, s.mem_insert_self 0⟩, pow_zero _⟩))).ge
    exact ⟨1, one_mem _, 1, one_mem _, HasRankModIdealHomotopy.top.le e, HasRankModIdealHomotopy.top.le e⟩
  have Tk : ∀ k, ∀ᶠ m in atTop, T m k := fun k => by
    obtain ⟨l, e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span s) (J := .span (.range fun g : t => g.1 ^ k))
      (Ideal.span_le.2 fun g hg => ⟨k, Ideal.subset_span ⟨⟨g, Finset.mem_insert_of_mem hg⟩, rfl⟩⟩) ⟨s, rfl⟩
    exact (h l).mono fun m ⟨c, hc, a, ha, p, q⟩ => ⟨c, hc, a, ha, p.le e, q.le e⟩
  let G (g : t) (m : ℕ) := g.1 ^ Nat.findGreatest (T m) m
  have ker : Ideal.span (.range G) ≤ RingHom.ker y := by
    rw [Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    have hg : g.1 ∈ P := (Finset.mem_insert.1 g.2).elim (fun e => by rw [e]; exact zero_mem _) fun m => le (Ideal.subset_span m)
    refine mv.zero _ fun k => ?_
    filter_upwards [Tk k, eventually_ge_atTop k] with m a b
    exact Ideal.pow_le_pow_right (Nat.le_findGreatest b a) (Ideal.pow_mem_pow hg _)
  choose c hc a ha p q using fun m => Nat.findGreatest_spec (P := T m) m.zero_le (T0 m)
  have p : RankAt y (seq fun m => z ^ m) i r := rankAt_iff.2 ⟨c, mv.unit c hc, (HasRankModIdealHomotopy.pi G p).le ker⟩
  refine ⟨p, ⟨r, by rwa [pow_one]⟩, ∑ k ∈ Finset.range (r + 2), (fun m => a m k) • X ^ (r + 1 - k), ?_,
    rankAt_iff.2 ⟨1, by simp, (((HasRankModIdealHomotopy.pi G q).le ker).of_eq ?_).smul 1⟩⟩
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [coeff_smul, coeff_X_pow, if_neg (by simp at hk; omega), smul_zero]]
    simpa using mv.unit _ ha
  · have sm : ∀ (a : ℕ → A) (f : ℕ → End Y), a • piEnd (fun _ => Y) f = piEnd (fun _ => Y) fun m => a m • f m := fun _ _ => rfl
    simp only [pow_one, map_sum, map_smul, map_pow, aeval_X, OperatorCalculus.seq]
    simp only [← map_pow, sm, ← map_sum, ← map_mul]
    exact congrArg (piEnd fun _ : ℕ => Y) (funext fun m => by simp only [Pi.mul_apply, Finset.sum_apply, Pi.pow_apply])

theorem HasRankModIdealHomotopy.sandwich {w : Y ⟶ Y} (h : HasRankModIdealHomotopy 𝔞 1 w i) (f : Y ⟶ Y) : ∃ c : A, HasRankModIdealHomotopy 𝔞 0 (w ≫ f ≫ w + c • w) i := by
  obtain ⟨G, g, s, t, h⟩ := h
  have h : HasRankModuloIdeal 𝔞 0 (G - s ≫ t) := .of_mem h
  obtain ⟨c, e⟩ : ∃ c : A, ∀ v : Fin 1 → A, s.hom ((f.f i).hom (t.hom v)) = c • v := by
    refine ⟨s.hom ((f.f i).hom (t.hom fun _ => 1)) 0, fun v => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a : A, v = a • fun _ => 1 := ⟨v 0, funext fun k => by simp [Subsingleton.elim k 0]⟩
    exact funext fun k => by simp [Subsingleton.elim k 0, mul_comm]
  refine ⟨-c, HasRankModIdealHomotopy.of_eq ⟨_, g.comp (((CongruentModHomotopy.refl f).comp g).add (.refl (-c • 𝟙 Y))),
    ((h.post (f.f i ≫ G - c • 𝟙 _)).add (h.pre (s ≫ t ≫ f.f i))).of_eq ?_⟩ ?_⟩
  · ext m
    simp [e]
    module
  · rw [Preadditive.comp_add, Linear.comp_smul, Category.comp_id]

end ArtinAllFields.OperatorCalculus.RieszCalculus
