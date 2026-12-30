import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Basic

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Witt Matrix Gauge
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] {J : Ideal S}

section
variable {ι : 𝔖.F.𝔽 →+* S} {κ : 𝔖.F.𝔽 →+* S'} {g : S →+* S'} (h : ∀ c, g (ι c) = κ c) {A B : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (Witt ι)}

theorem tiny_of_map (k : ∀ f, g f = 0 → f ∈ J) (e : A.map (Witt.map g h) = B.map (Witt.map g h)) : Tiny J (A - B) := fun i j =>
  mem_ideal.2 fun l => k _ congr(($((map_sub (Witt.map g h) (A i j) (B i j)).trans (sub_eq_zero.2 congr($e i j)))).coeff l)

theorem tiny_map (t : Tiny J (A - B)) : Tiny (J.map g) (A.map (Witt.map g h) - B.map (Witt.map g h)) := fun i j => by
  rw [← Matrix.map_sub _ (map_sub _)]; exact mem_ideal.2 fun l => Ideal.mem_map_of_mem _ (mem_ideal.1 (t i j) l)

theorem eq_of_tiny (t : Tiny ⊥ (A - B)) : A = B := sub_eq_zero.1 (by ext i j l; exact mem_ideal.1 (t i j) l)

theorem isUnit_of_nil (sur : Function.Surjective g) (nil : ∀ f, g f = 0 → IsNilpotent f) {f : S} (u : IsUnit (g f)) : IsUnit f := by
  obtain ⟨b, e⟩ := sur.exists.1 u.exists_right_inv
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa using (nil (f * b - 1) (by simp [e])).isUnit_add_one)

theorem parahoric_units_map_surjective (T : Finset (Fin 𝔖.N)) (sur : Function.Surjective g) (nil : ∀ f, g f = 0 → IsNilpotent f) :
    Function.Surjective (Units.map (ParahoricSubring.map (T := T) g h).toMonoidHom) := fun u => by
  have (b : S') : ∃ a, g a = b ∧ (b = 0 → a = 0) := by
    obtain rfl | n := eq_or_ne b 0
    exacts [⟨0, by simp⟩, by simpa [n] using sur b]
  choose l e z using this
  let M : ParahoricSubring ι T := ⟨.of fun i j => ⟨fun n => l ((u.1.1 i j).coeff n)⟩, fun i a j b => z _ (u.1.2 i a j b)⟩
  have : IsUnit M := by
    have := u.isUnit
    rw [ParahoricSubring.isUnit_iff, isUnit_matrix_iff, isUnit_iff_isUnit_det] at this ⊢
    refine isUnit_of_nil sur nil ?_
    rw [g.map_det]; convert this; ext; exact e _
  exact ⟨this.unit, by ext; exact e _⟩
end

theorem gauge_surjective {a : S →ₐ[𝔖.k] S'} (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f) :
    Function.Surjective (Gauge.map (𝔖 := 𝔖.toLegs) a) := (parahoric_units_map_surjective (𝔖.map_ι₀ a) _ sur nil).prodMap (parahoric_units_map_surjective (𝔖.map_ι₁ a) _ sur nil)

theorem small_quotient (l : J ≤ nilradical S) : SqZero (J.map (Ideal.Quotient.mk (J * nilradical S))) ∧
    ∀ n, IsNilpotent n → ∀ b ∈ J.map (Ideal.Quotient.mk (J * nilradical S)), n * b = 0 := by
  simp only [SqZero, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun a m b n => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul m (l n)), Ideal.Quotient.mk_surjective.forall.2 fun n ⟨e, z⟩ b m => ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at z
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul_rev m (IsNilpotent.of_pow (Ideal.mul_le_inf z).2))

variable (𝔖) in
theorem nil_induction [Algebra.FiniteType 𝔖.k S] {Q : Ideal S → Prop} (base : Q J) (step : ∀ I ≤ J, Q I → Q (I * nilradical S)) : Q ⊥ := by
  have := Algebra.FiniteType.isNoetherianRing 𝔖.k S
  have (e : ℕ) : Q (J * nilradical S ^ e) := by
    induction e with
    | zero => rwa [pow_zero, mul_one]
    | succ e ih => rw [pow_succ, ← mul_assoc]; exact step _ (Ideal.mul_le_inf.trans inf_le_left) ih
  obtain ⟨e, h⟩ := IsNoetherianRing.isNilpotent_nilradical S
  simpa [h] using this e

section
variable {X : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)} {Y : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)} {h : 𝔖.Gauge S} {ι κ : 𝔖.F.𝔽 →+* S}

theorem conj_eq_one {e : ℕ} (s : Step ι κ e) (pos : 0 < e) (sq : SqZero J) {T} {A : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (Witt ι)} (t : Tiny J (A - 1)) :
    s.conj T A = 1 := by
  have key (i j l) {n} (pos : 0 < n) : (A i j).coeff l ^ 𝔖.F.p ^ n = ((1 : Matrix _ _ (Witt ι)) i j).coeff l ^ 𝔖.F.p ^ n := by
    have := Ideal.Quotient.eq.1 congr(($((RingHom.sub_mem_ker_iff _).1 (t i j))).coeff l)
    rw [← sub_eq_zero, ← frob_apply (ι := ι), ← frob_apply (ι := ι), ← map_sub]
    exact pow_eq_zero_of_le (Nat.le_self_pow pos.ne' _) (sq.pow_p this)
  have a (i j) : s.φ (A i j) = s.φ ((1 : Matrix _ _ (Witt ι)) i j) := by ext l; exact key i j l e.succ_pos
  have b (i j) : s.δ (A i j) = s.δ ((1 : Matrix _ _ (Witt ι)) i j) := by ext l; exact key i j _ pos
  exact .trans (b := s.conj T 1) (by simp only [Step.conj, a, b]) (map_one s.Φ)

theorem Φ_eq_one (sq : SqZero J) (a : Tiny J ((lin₀ h).1 - 1)) (b : Tiny J ((lin₁ h).1 - 1)) : Φ₀ h = 1 ∧ Φ₁ h = 1 :=
  ⟨Units.ext (conj_eq_one (𝔖.step₀ S) one_pos sq a), Units.ext (conj_eq_one (𝔖.step₁ S) (Nat.sub_pos_of_lt 𝔖.four_le) sq b)⟩

def off (X : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) (Y : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)) : 𝔖.Dir → S :=
  Sum.elim (fun i => res (X i.1 i.2)) fun i => res (Y i.2 i.1)

theorem off_mem (a : Tiny J X) (b : Tiny J Y) : ∀ i, off X Y i ∈ J := Sum.forall.2 ⟨fun _ => res_mem (a _ _), fun _ => res_mem (b _ _)⟩

theorem tiny_lower {w : 𝔖.Cell → S} (m : ∀ i, w i ∈ J) : Tiny J (lower fun i => teich ι (w i)) := fun i j => by
  rw [lower, of_apply]; split_ifs; exacts [teich_mem (m _), zero_mem _]

theorem mul_lower_mul {R : Type} [CommRing R] (A B : Matrix (Fin 𝔖.N) (Fin 𝔖.N) R) (w : 𝔖.Cell → R) (i j) :
    (A * lower w * B) i j = ∑ l : 𝔖.Cell, A i l.1 * w l * B l.2 j := by
  simp only [mul_apply, Finset.sum_mul]
  rw [← Fintype.sum_prod_type_right']
  refine (Fintype.sum_of_injective _ (Subtype.val_injective.prodMap Subtype.val_injective) _ _ (fun l n => ?_) (by simp)).symm
  rw [lower, of_apply]; split_ifs with h
  exacts [(n ⟨(⟨_, h.1⟩, ⟨_, h.2⟩), rfl⟩).elim, by simp]

end

namespace Display
variable {x y : 𝔖.Display S}

variable (J x y) in
structure Cong : Prop where
  g : y.g = x.g
  U : Tiny J (y.U.1 - x.U.1)
  V : Tiny J (y.V.1 - x.V.1)

theorem cong_of_map {a : S →ₐ[𝔖.k] S'} (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f) (k : ∀ f, a f = 0 → f ∈ J)
    {g : 𝔖.Gauge S'} (e : y.map a = g • x.map a) : ∃ h : 𝔖.Gauge S, Cong J x (h • y) := by
  obtain ⟨h, l⟩ := gauge_surjective sur nil g⁻¹
  replace e : (h • y).map a = x.map a := by rw [map_smul, l, e, inv_smul_smul]
  refine ⟨h, funext fun s => ?_, tiny_of_map (𝔖.map_ι₁ a) k congr(($e).U.1), tiny_of_map (𝔖.map_ι₀ a) k congr(($e).V.1)⟩
  obtain ⟨t, rfl⟩ : ∃ t : S' →ₐ[𝔖.k] 𝔖.k, t.comp a = s := ⟨_, a.liftOfSurjective_comp sur s fun f z => apply_nil s (nil f z)⟩
  exact congr(($e).g t)

theorem shift_shift {u v w : 𝔖.Dir → S} (e : ∀ i, u i = v i + w i) (z : ∀ i, v i * w i = 0) (n n' n'') :
    (x.shift v n).shift w n' = x.shift u n'' := by
  have key {ι : 𝔖.F.𝔽 →+* S} (d : 𝔖.Cell → 𝔖.Dir) :
      lower (fun i => teich ι (u (d i))) = lower (fun i => teich ι (v (d i))) + lower fun i => teich ι (w (d i)) := by
    ext1 i j; simp only [lower, Matrix.add_apply, of_apply]; split_ifs <;> simp [e, teich_add (z _)]
  refine Display.ext ?_ ?_ (funext fun _ => by rw [shift_g, shift_g, shift_g]) <;> simp only [shift_U, shift_V, ← mul_assoc] <;> congr 1 <;> ext1 <;>
    simp [move₀, move₁, key, mul_add, add_mul, ← transpose_mul, lower_mul_lower] <;> abel

theorem exists_off {X Y} (sq : SqZero J) (a : Tiny J X) (b : Tiny J Y) (g : y.g = x.g) (U : y.U.1 = (1 + Y) * x.U.1) (V : y.V.1 = (1 + X) * x.V.1) :
    ∃ h : 𝔖.Gauge S, y = h • x.shift (off X Y) fun i => sq.nil (off_mem a b i) := by
  have l : Tiny J (lower fun i => teich (𝔖.ι₀ S) (off X Y (.inl i))) := tiny_lower fun _ => off_mem a b _
  have r : Tiny J (lower fun i => teich (𝔖.ι₁ S) (off X Y (.inr i)))ᵀ := fun i j => tiny_lower (fun _ => off_mem a b _) j i
  obtain ⟨h₀, e₀⟩ := sq.exists_unit (T := 𝔖.Tᶜ) (a.sub l) fun i m j n => by simp only [Finset.mem_compl, not_not] at m n; simp [lower, off, m, n]
  obtain ⟨h₁, e₁⟩ := sq.exists_unit (T := 𝔖.T) (b.sub r) fun i m j n => by simp [lower, off, m, n]
  replace e₀ : (lin₀ (h₀, h₁)).1 = _ := e₀
  replace e₁ : (lin₁ (h₀, h₁)).1 = _ := e₁
  obtain ⟨p, q⟩ := Φ_eq_one (h := (h₀, h₁)) sq (by simpa [e₀] using a.sub l) (by simpa [e₁] using b.sub r)
  refine ⟨(h₀, h₁), Display.ext (Units.ext ?_) (Units.ext ?_) (funext fun s => ?_)⟩
  · rw [smul_U, map_inv, p, inv_one, mul_one, shift_U, ← mul_assoc, U, Units.val_mul, Units.val_mul, e₁, move₁, val_unip, mul_add, add_mul _ _ _ᵀ,
      sq.mul (b.sub r) r]
    simp [add_assoc]
  · rw [smul_V, map_inv, q, inv_one, mul_one, shift_V, ← mul_assoc, V, Units.val_mul, Units.val_mul, e₀, move₀, val_unip, mul_add,
      add_mul _ _ (lower _), sq.mul (a.sub l) l]
    simp [add_assoc]
  · have z : (lin₀ (h₀, h₁)).1.map (𝔖.val s) = 1 := by
      rw [e₀, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), add_eq_left]
      exact Matrix.ext fun i j => val_eq_zero.2 fun n => apply_nil s (sq.nil (mem_ideal.1 (a.sub l i j) n))
    have := congr($((lin₀ (h₀, h₁)).mul_inv).map (𝔖.val s))
    rw [Matrix.map_mul, z, one_mul] at this
    rw [smul_g, map_inv, this, g]; simp

theorem shift_smul (x : 𝔖.Display S) (h : 𝔖.Gauge S) {v : 𝔖.Dir → S} (sq : ∀ i j, v i * v j = 0) (n n') :
    ∃ g : 𝔖.Gauge S, (h • x).shift ((Gauge.tangent h).mulVec v) n' = g • x.shift v n := by
  have m (i) : v i ∈ Ideal.span (.range v) := Ideal.subset_span ⟨i, rfl⟩
  replace sq : SqZero (.span (.range v)) := fun a m b n => (show Ideal.span (.range v) * .span (.range v) ≤ ⊥ by
    rw [Ideal.span_mul_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact sq i j) (Ideal.mul_mem_mul m n)
  have a := ((tiny_lower fun i => m (.inl i)).mul_left (lin₀ h).1).mul_right (lin₀ h⁻¹).1
  have b := (Tiny.mul_left (X := (lower fun i => teich (𝔖.ι₁ S) (v (.inr i)))ᵀ) (fun i j => tiny_lower (fun _ => m _) j i) (lin₁ h).1).mul_right (lin₁ h⁻¹).1
  obtain ⟨g, e⟩ := exists_off (x := h • x) (y := h • x.shift v n) sq a b (funext fun s => by rw [smul_g, smul_g, shift_g])
    (by simp [-coe_units_inv, smul_U, move₁, mul_add, add_mul, mul_assoc]) (by simp [-coe_units_inv, smul_V, move₀, mul_add, add_mul, mul_assoc])
  refine ⟨g⁻¹ * h, ?_⟩
  have cong (y : 𝔖.Display S) {v w n n'} (e : v = w) : y.shift v n = y.shift w n' := by subst e; rfl
  rw [mul_smul, e, inv_smul_smul]; apply cong
  have t (A M B : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₁ S)) (i j) : (A * Mᵀ * B) i j = (Bᵀ * M * Aᵀ) j i := by
    rw [← transpose_apply (A * Mᵀ * B)]; simp only [transpose_mul, transpose_transpose, mul_assoc]
  ext (i | i) <;> simp [-map_inv, off, tangent, mulVec, dotProduct, t, mul_lower_mul, inner₀_apply, inner₁_apply, outer₀_apply, outer₁_apply] <;>
    exact Finset.sum_congr rfl fun _ _ => by ring

variable [Algebra.FiniteType 𝔖.k S]

theorem exists_shift (a : S →ₐ[𝔖.k] S') (sur : Function.Surjective a) (nil : ∀ f, a f = 0 → IsNilpotent f)
    {g : 𝔖.Gauge S'} (e : y.map a = g • x.map a) :
    ∃ (v : 𝔖.Dir → S) (z : ∀ i, a (v i) = 0) (h : 𝔖.Gauge S), y = h • x.shift v fun i => nil _ (z i) := by
  obtain ⟨v, z, h, c⟩ := 𝔖.nil_induction (J := RingHom.ker a)
    (Q := fun J => ∃ (v : 𝔖.Dir → S) (z : ∀ i, a (v i) = 0) (h : 𝔖.Gauge S), Cong J (x.shift v fun i => nil _ (z i)) (h • y))
    ⟨0, by simp, by rw [shift_eq_self _ 0 _ fun _ => rfl]; exact cong_of_map sur nil (fun _ => id) e⟩ fun J l ⟨v, z, h, c⟩ => by
      let π := Ideal.Quotient.mkₐ 𝔖.k (J * nilradical S)
      have sur : Function.Surjective π := Ideal.Quotient.mk_surjective
      obtain ⟨sq, small⟩ := small_quotient (J := J) fun f m => nil f (l m)
      obtain ⟨X, Y, s, t, g, e⟩ : ∃ (X Y : _) (s : Tiny _ X) (t : Tiny _ Y) (g : 𝔖.Gauge _),
          (h • y).map π = g • ((x.shift v fun i => nil _ (z i)).map π).shift (off X Y) fun i => sq.nil (off_mem s t i) := by
        replace c : Cong (J.map (Ideal.Quotient.mk _)) ((x.shift v fun i => nil _ (z i)).map π) ((h • y).map π) :=
          ⟨funext fun s => congr($c.g (s.comp π)), tiny_map (𝔖.map_ι₁ π) c.U, tiny_map (𝔖.map_ι₀ π) c.V⟩
        generalize (x.shift v _).map π = x, (h • y).map π = y at c
        have s := c.V.mul_right x.V⁻¹.1
        have t := c.U.mul_right x.U⁻¹.1
        exact ⟨_, _, s, t, exists_off sq s t c.g (by simp [-coe_units_inv, add_mul]) (by simp [-coe_units_inv, add_mul])⟩
      choose w m k using fun i => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (off_mem s t i)
      have z' (i) : a (v i + w i) = 0 := by rw [map_add, z, zero_add]; exact l (m i)
      have n (i) := (nil _ (z i)).map π
      rw [map_shift, shift_shift (u := fun i => π (v i + w i)) (fun i => by rw [← k, map_add]; rfl) (fun i => small _ (n i) _ (off_mem s t i)) _ _
        fun i => (nil _ (z' i)).map π, ← map_shift π x _ fun i => nil _ (z' i)] at e
      obtain ⟨h', c⟩ := cong_of_map sur (fun _ z => (Ideal.mul_le_inf (Ideal.Quotient.eq_zero_iff_mem.1 z)).2)
        (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) e
      exact ⟨_, z', h' * h, by rwa [mul_smul]⟩
  exact ⟨v, z, h⁻¹, eq_inv_smul_iff.2 (Display.ext (Units.ext (eq_of_tiny c.U)) (Units.ext (eq_of_tiny c.V)) c.g)⟩

omit [Algebra.FiniteType 𝔖.k S] in
theorem _root_.ArthurParameters.Ambient.Legs.Gauge.eq_one {h : 𝔖.Gauge S} (a : (lin₀ h).1 = 1) (b : (lin₁ h).1 = 1) : h = 1 :=
  Prod.ext (Units.ext (Subtype.ext a)) (Units.ext (Subtype.ext b))

theorem eq_one_of_reduced [IsReduced S] {h : 𝔖.Gauge S} (e : h • x = x) : h = 1 := by
  have a : (lin₀ h⁻¹).1 = 1 := Matrix.ext fun i j => eq_of_val fun s => by
    have := (x.isUnit_g s).mul_eq_left.1 congr(($e).g s)
    rw [← Matrix.map_one (𝔖.val s) (map_zero _) (map_one _)] at this; exact congr($this i j)
  have b : Φ₀ h⁻¹ = 1 := Units.ext (by rw [coe_Φ₀, a]; exact map_one (𝔖.step₀ S).Φ)
  have c : lin₁ h = 1 := by simpa only [smul_U, b, mul_one, mul_eq_right] using congr(($e).U)
  exact inv_eq_one.1 (eq_one a (by simp [c]))

theorem eq_of_Φ {v w : 𝔖.Dir → S} {n n'} {h : 𝔖.Gauge S} (e : h • x.shift v n = x.shift w n') (z : Φ₀ h = 1 ∧ Φ₁ h = 1) : v = w ∧ h = 1 := by
  have a : lin₀ h = move₀ w * (move₀ v)⁻¹ := eq_mul_inv_of_mul_eq (by simpa [smul_V, z, ← mul_assoc] using congr(($e).V))
  have b : lin₁ h = move₁ w * (move₁ v)⁻¹ := eq_mul_inv_of_mul_eq (by simpa [smul_U, z, ← mul_assoc] using congr(($e).U))
  obtain rfl : v = w := by
    have ne (i : 𝔖.Cell) : i.1.1 ≠ i.2 := fun e => i.1.2 (e ▸ i.2.2)
    ext (i | i)
    · have := res_lin₀ h i.1.2 i.2.2
      symm; simpa [-coe_units_inv, a, move₀, add_mul, mul_sub, lower_mul_lower, ne, sub_eq_zero] using this
    · have := res_lin₁ h i.2.2 i.1.2
      symm; simpa [-coe_units_inv, b, move₁, add_mul, mul_sub, ← transpose_mul, lower_mul_lower, (ne i).symm, sub_eq_zero] using this
  exact ⟨rfl, eq_one (by simp [a]) (by simp [b])⟩

theorem shift_unique {v w : 𝔖.Dir → S} {n n'} {h : 𝔖.Gauge S} (e : h • x.shift v n = x.shift w n') : v = w ∧ h = 1 := by
  have key {T : Type} [CommRing T] [Algebra 𝔖.k T] (a : S →ₐ[𝔖.k] T) {J : Ideal S} (k : ∀ f, a f = 0 → f ∈ J) (e : Gauge.map a h = 1) :
      Tiny J ((lin₀ h).1 - 1) ∧ Tiny J ((lin₁ h).1 - 1) := by
    rw [← map_one (Gauge.map a)] at e
    exact ⟨tiny_of_map (𝔖.map_ι₀ a) k congr((lin₀ $e).1), tiny_of_map (𝔖.map_ι₁ a) k congr((lin₁ $e).1)⟩
  obtain ⟨a, b⟩ := 𝔖.nil_induction (J := nilradical S) (Q := fun J => Tiny J ((lin₀ h).1 - 1) ∧ Tiny J ((lin₁ h).1 - 1))
    (by
      have : IsReduced (S ⧸ nilradical S) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
      have e := congr(($e).map (Ideal.Quotient.mkₐ 𝔖.k (nilradical S)))
      rw [map_smul, map_shift, map_shift, shift_eq_self _ _ _ fun i => Ideal.Quotient.eq_zero_iff_mem.2 (n i),
        shift_eq_self _ _ _ fun i => Ideal.Quotient.eq_zero_iff_mem.2 (n' i)] at e
      exact key _ (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) (eq_one_of_reduced e)) fun J l ⟨a, b⟩ => by
      let π := Ideal.Quotient.mkₐ 𝔖.k (J * nilradical S)
      replace a := tiny_map (𝔖.map_ι₀ π) a
      replace b := tiny_map (𝔖.map_ι₁ π) b
      rw [Matrix.map_one _ (map_zero _) (map_one _)] at a b
      have e := congr(($e).map π)
      rw [map_smul, map_shift, map_shift] at e
      exact key π (fun _ => Ideal.Quotient.eq_zero_iff_mem.1) (eq_of_Φ e (Φ_eq_one (small_quotient l).1 a b)).2
  exact eq_of_Φ e (by simp [eq_one (eq_of_tiny a) (eq_of_tiny b)])

theorem smul_injective (x : 𝔖.Display S) : Function.Injective fun h : 𝔖.Gauge S => h • x := fun g h e =>
  inv_mul_eq_one.1 (shift_unique (x := x) (v := 0) (w := 0) (n := by simp) (n' := by simp)
    (by rw [shift_eq_self _ 0 _ fun _ => rfl, mul_smul, inv_smul_eq_iff]; exact e.symm)).2

end Display
end ArthurParameters.Ambient.Setup
