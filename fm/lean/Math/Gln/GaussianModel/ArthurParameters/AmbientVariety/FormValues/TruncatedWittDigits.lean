import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Gauge

noncomputable section

namespace ArthurParameters.Ambient.Legs

open RamanujanBound RamanujanBound.Witt Matrix Filter Gauge

variable {𝔖 : Legs} {S : Type} [CommRing S] [Algebra 𝔖.k S] {ι κ : 𝔖.F.𝔽 →+* S} {e n : ℕ} {z w : Witt ι}

variable (𝔖) in
abbrev gen (s : Finset S) : Subalgebra 𝔖.k S := Algebra.adjoin 𝔖.k s

instance (s : Finset S) : Algebra.FiniteType 𝔖.k (𝔖.gen s) := .adjoin_of_finite s.finite_toSet

variable (𝔖) in
theorem eventually_gen (f : S) : ∀ᶠ s in atTop, f ∈ 𝔖.gen s := (eventually_ge_atTop {f}).mono fun _ l => Algebra.subset_adjoin (by simpa using l)

variable (ι e) in
def roots (s : Finset S) : Subring S := (𝔖.gen s).toSubring.comap (frob ι e)

variable (ι e) in
theorem eventually_roots : ∀ᶠ s in atTop, ∀ c, ι c ∈ roots ι e s := eventually_all.2 fun _ => 𝔖.eventually_gen _

theorem eventually_op {τ : Type} [Finite τ] (Φ : MvPolynomial τ 𝔖.F.O) {x : τ → Witt ι} (h : ∀ a, ∀ᶠ s in atTop, ∀ i, (x a).coeff i ∈ roots ι e s) :
    ∀ᶠ s in atTop, ∀ i, (op ι Φ x).coeff i ∈ roots ι e s := by
  filter_upwards [eventually_all.2 h, eventually_roots ι e] with s h m i
  simp only [op, MvPolynomial.coe_eval₂Hom]
  exact MvPolynomial.eval₂_mem (s := roots ι e s) (f := ι.comp (IsLocalRing.residue _)) (p := Ghost.poly Φ i) (fun _ _ => m _) fun a => h a.1 a.2

variable (ι e) in
def level : Subalgebra 𝔖.F.O (Witt ι) where
  carrier := {z | ∀ᶠ s in atTop, ∀ i, z.coeff i ∈ roots ι e s}
  add_mem' a b := eventually_op _ (Fin.forall_fin_two.2 ⟨a, b⟩)
  mul_mem' a b := eventually_op _ (Fin.forall_fin_two.2 ⟨a, b⟩)
  algebraMap_mem' _ := eventually_op (τ := Empty) _ nofun

theorem mem_level : z ∈ level ι e ↔ ∀ᶠ s in atTop, ∀ i, z.coeff i ^ 𝔖.F.p ^ e ∈ 𝔖.gen s := .rfl

theorem level_mono (l : e ≤ n) : level ι e ≤ level ι n := fun _ h => (mem_level.1 h).mono fun s m i =>
  show _ ^ _ ∈ 𝔖.gen s by rw [← pow_mul_pow_sub _ l, pow_mul]; exact pow_mem (m i) _

theorem level_of_zero (h : ∀ i, n ≤ i → z.coeff i = 0) : z ∈ level ι e := by
  refine mem_level.2 ((eventually_all.2 fun i : Fin n => 𝔖.eventually_gen (z.coeff i ^ 𝔖.F.p ^ e)).mono fun s m i => ?_)
  obtain l | l := lt_or_ge i n
  exacts [m ⟨i, l⟩, by simp [h i l]]

theorem teich_mem_level (a : S) : teich ι a ∈ level ι e := level_of_zero (n := 1) fun | _ + 1, _ => coeff_teich_succ ..

theorem ϖ_mul_mem_level : ϖ ι ^ e * z ∈ level ι 0 ↔ z ∈ level ι e := by
  simp only [mem_level, coeff_ϖ_pow_mul]
  exact eventually_congr (.of_forall fun s => ⟨fun h i => by simpa using h (i + e), fun h i => by split_ifs <;> simp [h]⟩)

theorem inv_mem_level (m : z ∈ level ι e) (h : z * w = 1) : w ∈ level ι e := by
  refine mem_level.2 ?_
  filter_upwards [m, eventually_roots ι e, 𝔖.eventually_gen (res w ^ 𝔖.F.p ^ e)] with s m c r i
  let f : Witt (ι.codRestrict _ c) →ₐ[𝔖.F.O] Witt ι := Witt.map (roots ι e s).subtype fun _ => rfl
  obtain ⟨y, k⟩ := (Witt.isUnit_iff (x := (⟨fun i => ⟨_, m i⟩⟩ : Witt (ι.codRestrict _ c))).2
    (.of_mul_eq_one ⟨_, r⟩ (Subtype.ext ((map_mul res z w).symm.trans congr(res $h))))).exists_left_inv
  obtain rfl : f y = w := left_inv_eq_right_inv ((map_mul f y _).symm.trans (congr(f $k).trans (map_one f))) h
  exact (y.coeff i).2

theorem φ_mem_level (s : Step ι κ n) (m : z ∈ level ι (e + 1)) : s.φ z ∈ level κ e := mem_level.2 <|
  (mem_level.1 (level_mono (n := n + 1 + e) (by omega) m)).mono fun _ h i => by rw [s.coeff_φ, ← pow_mul, ← pow_add]; exact h i

theorem δ_mem_level (s : Step ι κ n) (pos : 0 < n) (m : z ∈ level ι (e + 1)) : s.δ z ∈ level κ e := mem_level.2 <|
  (mem_level.1 (level_mono (n := n + e) (by omega) m)).mono fun _ h i => by rw [s.coeff_δ, ← pow_mul, ← pow_add]; exact h _

variable (ι e) in
def Level : Subgroup (GL (Fin 𝔖.N) (Witt ι)) := (GeneralLinearGroup.map (level ι e).val.toRingHom).range

theorem mem_Level {A : GL (Fin 𝔖.N) (Witt ι)} : A ∈ Level ι e ↔ ∀ i j, A i j ∈ level ι e := by
  refine ⟨by rintro ⟨B, rfl⟩ i j; exact (B i j).2, fun m => ?_⟩
  let B : Matrix _ _ (level ι e) := .of fun i j => ⟨_, m i j⟩
  obtain ⟨w, h⟩ := (isUnits_det_units A).exists_right_inv
  replace h : B.det.1 * w = 1 := congr($((level ι e).val.map_det B) * w).trans h
  exact ⟨.mk'' B (.of_mul_eq_one ⟨w, inv_mem_level B.det.2 h⟩ (Subtype.ext h)), Units.ext rfl⟩

theorem Level_mono (l : e ≤ n) : Level ι e ≤ Level ι n := fun _ m => mem_Level.2 fun i j => level_mono l (mem_Level.1 m i j)

theorem conj_mem_level (s : Step ι κ n) (pos : 0 < n) {A} (m : A ∈ Level ι (e + 1)) (T i j) : s.conj T A.1 i j ∈ level κ e := by
  replace m := mem_Level.1 m i j
  rw [s.conj_apply]; split_ifs
  exacts [φ_mem_level s m, δ_mem_level s pos m, mul_mem (algebraMap_mem _ 𝔖.F.ϖ) (φ_mem_level s m), φ_mem_level s m]

variable {h : 𝔖.Gauge S} {x : 𝔖.Window S}

theorem Φ₀_mem (m : lin₀ h ∈ Level _ (e + 1)) : Φ₀ h ∈ Level _ e := mem_Level.2 (conj_mem_level (𝔖.step₀ S) one_pos m _)
theorem Φ₁_mem (m : lin₁ h ∈ Level _ (e + 1)) : Φ₁ h ∈ Level _ e := mem_Level.2 (conj_mem_level (𝔖.step₁ S) (Nat.sub_pos_of_lt 𝔖.four_le) m _)

theorem exists_gauge {A : GL (Fin 𝔖.N) (𝔖.W₀ S)} {B : GL (Fin 𝔖.N) (𝔖.W₁ S)} (a : A.1 ∈ ParahoricSubring _ 𝔖.Tᶜ) (b : B.1 ∈ ParahoricSubring _ 𝔖.T) :
    ∃ h : 𝔖.Gauge S, lin₀ h = A ∧ lin₁ h = B :=
  ⟨((ParahoricSubring.isUnit_iff (h := ⟨_, a⟩).2 A.isUnit).unit, (ParahoricSubring.isUnit_iff (h := ⟨_, b⟩).2 B.isUnit).unit), Units.ext rfl, Units.ext rfl⟩

theorem exists_parahoric_mul_mem_level (T) (A : GL (Fin 𝔖.N) (Witt ι)) : ∃ P : GL (Fin 𝔖.N) (Witt ι), P.1 ∈ ParahoricSubring ι T ∧ ∀ e, P * A ∈ Level ι e := by
  have u : IsUnit (A.1.map fun z => teich ι (res z)) := isUnit_matrix_iff.2 (isUnit_matrix_iff (h := A.1).1 A.isUnit)
  refine ⟨u.unit * A⁻¹, fun i a j b => ?_, fun e => by rw [inv_mul_cancel_right]; exact mem_Level.2 fun _ _ => teich_mem_level _⟩
  have : (u.unit * A⁻¹).1.map res = (A * A⁻¹).1.map res := by simp only [Units.val_mul, Matrix.map_mul]; rfl
  exact congr($this i j).trans (by simp [ne_of_mem_of_not_mem a b])

theorem exists_normal (u : x.U ∈ Level _ e) (v : x.V ∈ Level _ e) :
    ∃ h : 𝔖.Gauge S, lin₀ h ∈ Level _ e ∧ (h • x).U ∈ Level _ 0 ∧ (h • x).V ∈ Level _ 0 := by
  induction e generalizing x with
  | zero => exact ⟨1, by simp [u, v]⟩
  | succ e ih =>
    obtain ⟨A, a, p⟩ := exists_parahoric_mul_mem_level 𝔖.Tᶜ x.V
    obtain ⟨B, b, q⟩ := exists_parahoric_mul_mem_level 𝔖.T x.U
    obtain ⟨h, rfl, rfl⟩ := exists_gauge a b
    replace a := (mul_mem_cancel_right v).1 (p _)
    replace b := (mul_mem_cancel_right u).1 (q _)
    obtain ⟨g, m, k⟩ := ih (x := h • x) (mul_mem (q e) (by simpa using Φ₀_mem a)) (mul_mem (p e) (by simpa using Φ₁_mem b))
    exact ⟨g * h, by rw [map_mul]; exact mul_mem (Level_mono e.le_succ m) a, by rwa [mul_smul]⟩

theorem gauge_mem_Level (u : x.U ∈ Level _ 0) (v : x.V ∈ Level _ 0) (u' : (h • x).U ∈ Level _ 0) (v' : (h • x).V ∈ Level _ 0)
    (m : lin₀ h ∈ Level _ e) : lin₀ h ∈ Level _ 0 ∧ lin₁ h ∈ Level _ 0 := by
  have key {ι : 𝔖.F.𝔽 →+* S} {e A B C} (a : A * B * C⁻¹ ∈ Level ι 0) (b : B ∈ Level ι 0) (c : C ∈ Level ι e) : A ∈ Level ι e :=
    (mul_mem_cancel_right (Level_mono e.zero_le b)).1 ((mul_mem_cancel_right (inv_mem c)).1 (Level_mono e.zero_le a))
  rw [Window.smul_U, map_inv] at u'
  rw [Window.smul_V, map_inv] at v'
  induction e with
  | zero => exact ⟨m, key u' u (Φ₀_mem (Level_mono (by omega) m))⟩
  | succ e ih => exact ih (key v' v (Φ₁_mem (key u' u (Φ₀_mem (Level_mono (by omega) m)))))

theorem eventually_unit {A} (m : A ∈ Level ι 0) :
    ∀ᶠ s : Finset S in atTop, ∀ (κ : 𝔖.F.𝔽 →+* 𝔖.gen s) c, ∃ B, GeneralLinearGroup.map (Witt.map (ι := κ) (κ := ι) (𝔖.gen s).val.toRingHom c).toRingHom B = A := by
  have (A) (m : A ∈ Level ι 0) : ∀ᶠ s in atTop, ∀ i j l, (A i j).coeff l ∈ 𝔖.gen s :=
    eventually_all.2 fun i => eventually_all.2 fun j => by simpa only [pow_zero, pow_one] using mem_level.1 (mem_Level.1 m i j)
  filter_upwards [this _ m, this _ (inv_mem m)] with s a b κ c
  refine ⟨.mkOfMulEqOne (.of fun i j => ⟨fun l => ⟨_, a i j l⟩⟩) (.of fun i j => ⟨fun l => ⟨_, b i j l⟩⟩) ?_, Units.ext rfl⟩
  refine Matrix.map_injective (Witt.map_injective c Subtype.val_injective) ?_
  simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one]; exact A.mul_inv

theorem eventually_window (u : x.U ∈ Level _ 0) (v : x.V ∈ Level _ 0) : ∀ᶠ s in atTop, ∃ y : 𝔖.Window (𝔖.gen s), y.map (𝔖.gen s).val = x := by
  filter_upwards [eventually_unit u, eventually_unit v] with s u v
  obtain ⟨⟨U, u⟩, V, v⟩ := And.intro (u _ (𝔖.map_ι₁ (𝔖.gen s).val)) (v _ (𝔖.map_ι₀ (𝔖.gen s).val))
  exact ⟨⟨U, V⟩, Window.ext u v⟩

theorem eventually_gauge (a : lin₀ h ∈ Level _ 0) (b : lin₁ h ∈ Level _ 0) :
    ∀ᶠ s : Finset S in atTop, ∃ g : 𝔖.Gauge (𝔖.gen s), Gauge.map (𝔖.gen s).val g = h := by
  filter_upwards [eventually_unit a, eventually_unit b] with s a b
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (a _ (𝔖.map_ι₀ (𝔖.gen s).val)) (b _ (𝔖.map_ι₁ (𝔖.gen s).val))
  obtain ⟨g, rfl, rfl⟩ := exists_gauge (A := A) (B := B) (fun i p j q => Subtype.ext (congr(res ($a i j)).trans (h.1.1.2 i p j q)))
    fun i p j q => Subtype.ext (congr(res ($b i j)).trans (h.2.1.2 i p j q))
  exact ⟨g, Prod.ext (Units.ext (Subtype.ext congr(($a).1))) (Units.ext (Subtype.ext congr(($b).1)))⟩

variable {R : Type} [CommRing R] [Algebra 𝔖.k R] [Algebra.FiniteType 𝔖.k R] (a : R →ₐ[𝔖.k] S)

theorem eventually_factor : ∀ᶠ s in atTop, ∃ b : R →ₐ[𝔖.k] 𝔖.gen s, (𝔖.gen s).val.comp b = a := by
  obtain ⟨t, e⟩ := (Algebra.FiniteType.out (R := 𝔖.k) (A := R)).map a
  exact (eventually_ge_atTop t).mono fun s l => ⟨a.codRestrict _ fun f => Algebra.adjoin_mono (Finset.coe_subset.2 l) (e.ge ⟨f, trivial, rfl⟩), rfl⟩

theorem level_of_range (h : ∀ i, ∃ f, a f = z.coeff i) : z ∈ level ι 0 := mem_level.2 <| (eventually_factor a).mono fun s ⟨b, e⟩ i => by
  obtain ⟨f, k⟩ := h i
  rw [← k, ← e]; exact pow_mem (b f).2 _

end ArthurParameters.Ambient.Legs
