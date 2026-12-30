import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.Shift

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Finset ProPGrothendieck.SO.P Filter Topology Matrix
open scoped Classical
theorem dvd_linearMap_apply {R Y Y' : Type} [CommRing R] (T : (Y → R) →ₗ[R] Y' → R) {f : R} {c : Y → R} (o : ∀ y, f ∣ c y) (y) : f ∣ T c y := by
  choose c' e using o
  rw [show c = f • c' from funext e, map_smul]; exact dvd_mul_right ..
@[local simp] theorem scalar_end_apply {Y S : Type} [CommRing S] (f : S⟦X⟧) (c : Y → S⟦X⟧) : sc Y f c = f • c := rfl
@[local simp] theorem addMonoid_end_add_apply {M : Type} [AddCommGroup M] (a b : AddMonoid.End M) (c : M) : (a + b) c = a c + b c := rfl
@[local simp] theorem addMonoid_end_sub_apply {M : Type} [AddCommGroup M] (a b : AddMonoid.End M) (c : M) : (a - b) c = a c - b c := rfl
@[local simp] theorem addMonoid_end_neg_apply {M : Type} [AddCommGroup M] (a : AddMonoid.End M) (c : M) : (-a) c = -a c := rfl
def Bd {k : Type} [Field k] (Y : Type) (A : Subalgebra k k⟦X⟧) : Submodule k (Y → PolynomialPowerSeries k⟦X⟧) := ⟨⟨⟨{c | ∀ y j n, (coeff j (c y)).coeff n ∈ A}, fun a b y j n => by simpa using add_mem (a y j n) (b y j n)⟩, fun _ _ _ => by simp⟩, fun a c h y j n => (coeff_coeff_smul a (c y) n j).symm ▸ A.smul_mem (h y j n) a⟩
theorem pow_apply_mem_range_pow {M : Type} [AddCommGroup M] {v a : AddMonoid.End M} (h : Commute a v) {W : Set M} (g : ∀ c ∈ W, ∃ c' ∈ W, a c = v c') (n : ℕ) : ∀ c ∈ W, (a ^ n) c ∈ AddMonoidHom.range (v ^ n :) := n.rec (fun c _ => ⟨c, rfl⟩) fun n I c o => by
  obtain ⟨c', m, e⟩ := g c o
  obtain ⟨z, f⟩ := I c' m
  exact ⟨z, (((DFunLike.congr_fun (pow_succ' v n) z).trans (congrArg v f)).trans (DFunLike.congr_fun (h.pow_left n).eq c').symm).trans ((congrArg (a ^ n) e.symm).trans (DFunLike.congr_fun (pow_succ a n) c).symm)⟩
theorem exists_operator_subring_commutative_mod_X {k Y : Type} [Field k] (t : Y → Y) {s : k} {σ} (h : IsVariableShift s σ) : ∃ (τ ς ω : AddMonoid.End (Y → PolynomialPowerSeries k⟦X⟧)) (D : _), (∀ c, τ c = c ∘ t) ∧ (∀ c, ς c = σ ∘ c) ∧ (∀ c, ω c = aw ∘ c) ∧ Cv (sc Y X) D ∧ τ ∈ D ∧ ς ∈ D ∧ ω ∈ D ∧ ∀ f, sc Y f ∈ D := by
  obtain ⟨τ, ς, ω, e1, e2, e3⟩ : ∃ τ ς ω : AddMonoid.End (Y → PolynomialPowerSeries k⟦X⟧), (∀ c, τ c = c ∘ t) ∧ (∀ c, ς c = σ ∘ c) ∧ ∀ c, ω c = aw ∘ c := ⟨(LinearMap.funLeft k _ t).toAddMonoidHom, σ.toAddMonoidHom.compLeft Y, aw.toAddMonoidHom.compLeft Y, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨D, H, d1, d2, d3, d4⟩ : ∃ D, Cv (sc Y X) D ∧ τ ∈ D ∧ ς ∈ D ∧ ω ∈ D ∧ ∀ f, sc Y f ∈ D := by
    have g := fun a => Subring.subset_closure (s := {τ, ς, ω} ∪ Set.range (sc Y)) (a := a)
    refine ⟨_, commutative_mod_subring_closure (.inr ⟨X, rfl⟩) ?_, g _ (by simp), g _ (by simp), g _ (by simp), fun f => g _ (.inr ⟨f, rfl⟩)⟩
    choose d hd using fun f => (gc_s1 h f).imp fun _ => eq_add_of_sub_eq'
    have x {a b : AddMonoid.End (Y → PolynomialPowerSeries k⟦X⟧)} (o : ∀ c y, a c y = b c y) : a = b := AddMonoidHom.ext fun c => funext (o c)
    rintro a ((rfl | rfl | rfl) | ⟨f, rfl⟩) <;> refine ⟨x fun c y => by simp [e1, e2, e3, shift_commute_and_fix_X h 0, aw_mul, gc_w, mul_left_comm], ?_⟩ <;> rintro b ((rfl | rfl | rfl) | ⟨f', rfl⟩) <;>
      try (refine ⟨0, zero_mem _, x fun c y => ?_⟩; simp [e1, e2, e3, shift_commute_and_fix_X h, mul_left_comm]; done)
    exacts [⟨_, mul_mem (g _ (.inr ⟨d f', rfl⟩)) (g _ (.inl (.inr (.inl rfl)))), x fun c y => by simp [e2, hd f']; ring⟩, ⟨_, g _ (.inr ⟨dw f', rfl⟩), x fun c y => by simp [e3, aw_mul, aw_eq_X_mul_dw f']; ring⟩,
      ⟨_, neg_mem (mul_mem (g _ (.inr ⟨d f, rfl⟩)) (g _ (.inl (.inr (.inl rfl))))), x fun c y => by simp [e2, hd f]; ring⟩, ⟨_, neg_mem (g _ (.inr ⟨dw f, rfl⟩)), x fun c y => by simp [e3, aw_mul, aw_eq_X_mul_dw f]; ring⟩]
  exact ⟨τ, ς, ω, D, e1, e2, e3, H, d1, d2, d3, d4⟩
set_option maxHeartbeats 600000 in
theorem exists_stable_submodules_topologically_nilpotent {p : ℕ} [Fact p.Prime] {Y : Type} {t : Y → Y} {s : ℂ_[p]} {σ} (h : IsVariableShift s σ) {r : ℕ} (l : (Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧) →ₗ[PolynomialPowerSeries ℂ_[p]⟦X⟧] Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) (li : Function.Injective l) {Z} (hZ : LinearMap.range l = Z) (zc : IsAdicallyClosed (Z : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)))
    (zs : ∀ c, (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • c ∈ Z → c ∈ Z) (zT : ∀ c ∈ Z, σ ∘ c ∘ t ∈ Z) {A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧} (aA : ∀ f, IsAlgebraic A f → f ∈ A) {G : Polynomial A} (gm : G.Monic) (gs : G.Separable) {N : ℕ}
    (kl : ∀ c ∈ Z, ∀ y, X ∣ Polynomial.aeval (tu t) ((G ^ N).map (cc.comp A.val.toRingHom)) c y) : (∀ (a : A) {f : ℂ_[p]⟦X⟧}, f * a = 1 → f ∈ A) ∧ ∃ (J : Finset ℂ_[p]) (ρ : J → A) (η : J → Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧)) (W₀ : J → AddSubgroup (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)),
      (∀ j x, l (η j x) ∈ W₀ j) ∧ (∀ {i j x}, l x ∈ W₀ i → η j x = if i = j then x else 0) ∧ (∀ x, ∑ j, η j x = x) ∧ (∀ j x (W : AddSubgroup _), IsAdicallyClosed (W : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)) → (∀ c ∈ W, σ ∘ c ∘ t ∈ W ∧ ∀ a : A, cc a.1 • c ∈ W) → l x ∈ W → l (η j x) ∈ W) ∧
      (∀ j, IsAdicallyClosed (W₀ j : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧))) ∧ (∀ j, ∀ c ∈ W₀ j, c ∘ t ∈ W₀ j ∧ aw ∘ c ∈ W₀ j ∧ ∀ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, f • c ∈ W₀ j) ∧ ∀ {j x}, l x ∈ W₀ j → ∀ n, ∀ᶠ K : ℕ in atTop, ∀ y, X ^ n ∣ (nn t (ρ j).1 ^ K) (l x) y := by
  generalize hφ : cc.comp A.val.toRingHom = φ at kl
  replace hφ : ∀ a, φ a = cc a.1 := fun a => hφ ▸ rfl
  obtain ⟨τ, ς, ω, D, e1, e2, e3, H, d1, d2, d3, d4⟩ := exists_operator_subring_commutative_mod_X t h
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Polynomial A →+* Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧), ∀ P, Polynomial.aeval (tu t) (P.map φ) = Λ P := ⟨(Polynomial.aeval (tu t)).toRingHom.comp (Polynomial.mapRingHom φ), fun _ => rfl⟩
  let St := fun W : AddSubgroup (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧) => ∀ c ∈ W, σ ∘ c ∘ t ∈ W ∧ ∀ a, φ a • c ∈ W
  let K := fun a P => a ∈ D ∧ (∀ W, St W → ∀ c ∈ W, a c ∈ W) ∧ ∀ c y, X ∣ a c y - Λ P c y
  have kC (a) : K (sc Y (φ a)) (.C a) := ⟨d4 _, fun W o c u => (o c u).2 a, fun c y => by simp [← hΛ]⟩
  have kX : K (ς * τ) .X := ⟨mul_mem d2 d1, fun W o c u => by simpa [e1, e2] using (o c u).1, fun c y => by simpa [← hΛ, e1, e2] using gc_s1 h _⟩
  have k1 : K 1 1 := by simpa using kC 1
  have ks {a b P Q} (u : K a P) (w : K b Q) : K (a - b) (P - Q) := ⟨sub_mem u.1 w.1, fun W o c m => sub_mem (u.2.1 W o c m) (w.2.1 W o c m), fun c y => by convert (u.2.2 c y).sub (w.2.2 c y) using 1; simp; ring⟩
  have km {a b P Q} (u : K a P) (w : K b Q) : K (a * b) (P * Q) := ⟨mul_mem u.1 w.1, fun W o c m => u.2.1 W o _ (w.2.1 W o c m), fun c y => by simpa using (u.2.2 (b c) y).add (dvd_linearMap_apply (Λ P) (c := b c - Λ Q c) (w.2.2 c) y)⟩
  have kp {a P} (u : K a P) (n : ℕ) : K (a ^ n) (P ^ n) := n.rec (by simpa using k1) fun n I => by simpa only [pow_succ] using km I u
  have ka {a b P Q} (u : K a P) (w : K b Q) : K (a + b) (P + Q) := by simpa using ks u (ks (ks k1 k1) w)
  have sZ : St Z.toAddSubgroup := fun c o => ⟨zT c o, fun _ => Z.smul_mem _ o⟩
  have kz {a P} (u : K a P) (d : G ^ N ∣ P) (n : ℕ) : ∀ c ∈ Z, (a ^ n) c ∈ AddMonoidHom.range (sc Y (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ n :) := pow_apply_mem_range_pow (H.2 a u.1).1 (W := Z) (fun c o => by
    obtain ⟨Q, rfl⟩ := d
    rw [hΛ] at kl
    rw [mul_comm] at u
    choose c' e using fun y => show X ∣ a c y from (dvd_sub_left (by rw [map_mul]; exact dvd_linearMap_apply (Λ Q) (kl c o) y)).1 (u.2.2 c y)
    replace e : a c = (X : PolynomialPowerSeries ℂ_[p]⟦X⟧) • c' := funext e
    exact ⟨c', zs _ (by rw [← e]; exact u.2.1 _ sZ c o), e⟩) n
  have kn {a P} (u : K a P) (d : G ^ N ∣ P) {c} (o : c ∈ Z) : c ∈ TopologicallyNilpotentSubgroup (sc Y X) a := mem_topologicallyNilpotentSubgroup_of_range (H.2 a u.1).1 fun n => ⟨n, kz u d n c o⟩
  have iv (a : A) {f : ℂ_[p]⟦X⟧} (e : f * a = 1) : f ∈ A := aA f (.of_mul (y := a.1) (mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul_eq_one e)) (isAlgebraic_algebraMap a) (by rw [mul_comm, e]; exact isAlgebraic_one))
  obtain ⟨J, ρ, r1, r2⟩ := hensel_monic_separable_eq_prod_X_sub_C (gm.map (algebraMap A ℂ_[p]⟦X⟧)) gs.map
  lift ρ to J → A using fun j => aA _ ⟨G, gm.ne_zero, by rw [Polynomial.aeval_def, ← Polynomial.eval_map, r2, Polynomial.eval_prod]; exact prod_eq_zero (mem_univ j) (by simp)⟩
  replace r2 : G ^ N = ∏ j, (.X - .C (ρ j)) ^ N := by rw [prod_pow]; exact congrArg (· ^ N) (Polynomial.map_injective _ Subtype.val_injective (r2.trans (by simp [Polynomial.map_prod])))
  obtain ⟨e, q1, q2, q3⟩ : ∃ e : J → Polynomial A, G ^ N ∣ 1 - ∑ j, e j ∧ (∀ j, G ^ N ∣ (.X - .C (ρ j)) ^ N * e j) ∧ ∀ i j, i ≠ j → G ^ N ∣ e j * e i := by
    cases isEmpty_or_nonempty J
    · exact ⟨0, by simp [r2], by simp, by simp⟩
    obtain ⟨e, q⟩ := exists_sum_eq_one_iff_pairwise_coprime'.2 fun i j (o : i ≠ j) => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := ρ i) (b := ρ j) (by
      obtain ⟨f, u⟩ := (isUnit_iff_constantCoeff.2 (Ne.isUnit (show constantCoeff (ρ i - ρ j).1 ≠ 0 by simpa [r1, sub_eq_zero] using o))).exists_left_inv
      exact .of_mul_eq_one_right ⟨f, iv _ u⟩ (Subtype.ext u))).pow (m := N) (n := N)
    have w (j) : G ^ N ∣ (.X - .C (ρ j)) ^ N * (e j * ∏ i ∈ {j}ᶜ, (.X - .C (ρ i)) ^ N) := by rw [r2, Fintype.prod_eq_mul_prod_compl j, mul_left_comm]; exact dvd_mul_left ..
    exact ⟨_, by rw [q]; simp, w, fun i j o => (w i).trans (mul_dvd_mul_right ((dvd_prod_of_mem (fun i => (.X - .C (ρ i) : Polynomial A) ^ N) (by simpa using o)).mul_left _) _)⟩
  choose u ku using fun j => show ∃ a, K a (e j) from (e j).induction_on' (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, ka a b⟩) fun n a => ⟨_, Polynomial.C_mul_X_pow_eq_monomial (a := a) ▸ km (kC a) (kp kX n)⟩
  have ud := fun j => (ks k1 (ku j)).1
  have o1 := D.one_mem
  have zl (x) : l x ∈ Z := hZ.le ⟨x, rfl⟩
  choose η η1 η2 η3 using fun j x => show ∃ y, l y ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u j) ∧ l x - l y ∈ TopologicallyNilpotentSubgroup (sc Y X) (u j) ∧ ∀ W : AddSubgroup _, IsAdicallyClosed (W : Set (Y → PolynomialPowerSeries ℂ_[p]⟦X⟧)) → St W → l x ∈ W → l y ∈ W by
    obtain ⟨y, a, b, c⟩ := exists_projection_Nv (H.2 _ (ku j).1).1 fun n => kz (km (ku j) (ks k1 (ku j))) (by
      convert (q1.mul_left (e j)).add (dvd_sum fun i (o : i ∈ univ.erase j) => q3 i j (ne_of_mem_erase o)) using 1; rw [← mul_sum, ← add_sum_erase _ _ (mem_univ j)]; ring) n _ (zl x)
    obtain ⟨y, rfl⟩ := hZ.ge (c Z.toAddSubgroup zc ((ku j).2.1 _ sZ) (zl x))
    exact ⟨y, a, b, fun W o w => c W o ((ku j).2.1 W w)⟩
  have uq {j x y} (a : l y ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u j)) (b : l x - l y ∈ TopologicallyNilpotentSubgroup (sc Y X) (u j)) : η j x = y := li (sub_eq_zero.1 (eq_zero_of_topologically_nilpotent_one (by
    simpa using mem_topologicallyNilpotentSubgroup_combination H (ud j) (ku j).1 o1 o1 (sub_mem (η1 j x) a) (by simpa using sub_mem b (η2 j x)))))
  obtain ⟨η, rfl⟩ : ∃ η' : J → Module.End (PolynomialPowerSeries ℂ_[p]⟦X⟧) (Fin r → PolynomialPowerSeries ℂ_[p]⟦X⟧), η = fun j x => η' j x := ⟨fun j => ⟨⟨η j, fun x y => uq (map_add l .. ▸ add_mem (η1 j x) (η1 j y)) (by convert add_mem (η2 j x) (η2 j y) using 1; simp only [map_add]; abel)⟩,
    fun f x => uq (by rw [map_smul]; exact apply_mem_topologicallyNilpotentSubgroup H (ud j) (d4 f) (η1 j x)) (by simpa [smul_sub] using apply_mem_topologicallyNilpotentSubgroup H (ku j).1 (d4 f) (η2 j x))⟩, rfl⟩
  have b1 {i j x} (o : i ≠ j) (a : l x ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u i)) : l x ∈ TopologicallyNilpotentSubgroup (sc Y X) (u j) := by simpa [mul_sub] using mem_topologicallyNilpotentSubgroup_combination H (km (ku j) (ku i)).1 (ud i) o1 (ku j).1 (kn (km (ku j) (ku i)) (q3 i j o) (zl x)) a
  have η0 {i j x} (a : l x ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u i)) : η j x = if i = j then x else 0 := by
    split_ifs with o
    exacts [uq (o ▸ a) (by simp), uq (by simp) (by simpa using b1 o a)]
  have ηs (x) : ∑ j, η j x = x := (sub_eq_zero.1 (li ((eq_zero_of_topologically_nilpotent_one (by
    have w (S : Finset J) : K (∑ j ∈ S, u j) (∑ j ∈ S, e j) ∧ l (x - ∑ j, η j x) ∈ TopologicallyNilpotentSubgroup (sc Y X) (∑ j ∈ S, u j) := S.induction_on (by simpa using ⟨by simpa using ks k1 k1, mem_topologicallyNilpotentSubgroup_of_range (.zero_left _) fun n => ⟨1, by simp⟩⟩) fun j S o I => by
      rw [sum_insert o, sum_insert o]
      exact ⟨ka (ku j) I.1, by simpa only [one_mul] using mem_topologicallyNilpotentSubgroup_combination H (ku j).1 I.1.1 o1 o1 (by
        rw [← add_sum_erase _ _ (mem_univ j), ← sub_sub, map_sub, map_sub, map_sum]; exact sub_mem (η2 j x) (sum_mem fun i o => b1 (ne_of_mem_erase o) (η1 i x))) I.2⟩
    simpa only [one_mul, add_sub_cancel] using mem_topologicallyNilpotentSubgroup_combination H (w univ).1.1 (ks k1 (w univ).1).1 o1 o1 (w univ).2 (kn (ks k1 (w univ).1) q1 (zl _)))).trans (map_zero l).symm))).symm
  have b2 {j x} (a : l x ∈ TopologicallyNilpotentSubgroup (sc Y X) (1 - u j)) (n) : ∀ᶠ K : ℕ in atTop, ∀ y, X ^ n ∣ ((nn t (ρ j).1) ^ K) (l x) y := by
    have v := ks kX (kC (ρ j))
    have w := mem_topologicallyNilpotentSubgroup_combination H (km (kp v N) (ku j)).1 (ud j) o1 (kp v N).1 (kn (km (kp v N) (ku j)) (q2 j) (zl x)) a
    rw [one_mul, ← mul_add, add_sub_cancel, mul_one] at w
    have w' := mem_topologicallyNilpotentSubgroup_combination H v.1 (sub_mem d1 kX.1) o1 o1 (mem_topologicallyNilpotentSubgroup_of_range (H.2 _ v.1).1 fun n => (w n).exists.elim fun K o => ⟨N * K, by rwa [pow_mul]⟩) (subset_topologicallyNilpotentSubgroup (H.2 _ (sub_mem d1 kX.1)).1 (W := .univ) (fun c _ n => by
      choose c' e using fun y => dvd_sub_comm.1 (gc_s1 h (c (t y)))
      exact ⟨1, c', trivial, Set.mem_of_eq_of_mem (funext fun y => by simpa [e1, e2, sub_eq_zero] using e y) (zero_mem _)⟩) trivial)
    rw [one_mul, one_mul, sub_add_sub_cancel'] at w'
    exact (w' n).mono fun K o => by
      rw [Module.End.coe_pow, show ⇑(nn t (ρ j).1) = ⇑(τ - sc Y (φ (ρ j))) from funext fun c => funext fun y => by simp only [addMonoid_end_sub_apply, scalar_end_apply, e1, hφ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply, Function.comp], ← AddMonoid.End.coe_pow]; exact mem_range_X_pow_iff_dvd.1 o
  exact ⟨iv, J, ρ, η, _, η1, η0, ηs, fun j x W c w => η3 j x W c fun c o => ⟨(w c o).1, fun a => by rw [hφ]; exact (w c o).2 a⟩, fun j => isAdicallyClosed_topologicallyNilpotentSubgroup (H.2 _ (ud j)).1, fun j c o => ⟨by rw [← e1]; exact apply_mem_topologicallyNilpotentSubgroup H (ud j) d1 o, by rw [← e3]; exact apply_mem_topologicallyNilpotentSubgroup H (ud j) d3 o, fun f => apply_mem_topologicallyNilpotentSubgroup H (ud j) (d4 f) o⟩, b2⟩
end ProPGrothendieck.SO.A.U
