import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.ShtukaQuasiIsogeny

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs RamanujanBound.Witt Matrix Gauge Filter
open scoped MatrixGroups DualNumber

variable {𝔖 : Setup} {m : ℕ} {Γ : Subgroup SL(𝔖.N, 𝔖.F.K)}

def conj (d : GL (Fin 𝔖.N) 𝔖.F.K) : SL(𝔖.N, 𝔖.F.K) →* SL(𝔖.N, 𝔖.F.K) :=
  .mk' (fun γ => ⟨d.1 * γ.1 * d⁻¹.1, (det_units_conj ..).trans γ.2⟩) fun γ δ => Subtype.ext congr($(map_mul (MulAut.conj d) γ.toGL δ.toGL).1)

theorem toGL_conj (d) (γ : SL(𝔖.N, 𝔖.F.K)) : (conj d γ).toGL = d * γ.toGL * d⁻¹ := Units.ext rfl

instance [h : IsSmallLattice Γ] (d) : IsSmallLattice (Γ.map (conj d)) := by
  have e (γ : SL(𝔖.N, 𝔖.F.K)) (A : Lat 𝔖.F.O 𝔖.F.K 𝔖.N) : conj d γ • d • A = d • γ • A :=
    show (conj d γ).toGL • _ = d • γ.toGL • A by rw [toGL_conj, mul_smul, mul_smul, inv_smul_smul]
  classical
  refine ⟨fun l => ?_, ?_⟩
  · obtain ⟨S, c⟩ := h.cocompact (l - (d • Lat.std 𝔖.F.O 𝔖.F.K 𝔖.N).level)
    refine ⟨S.image (d • ·), (MulAction.surjective d).forall.2 fun A l => ?_⟩
    obtain ⟨γ, m, s⟩ := c A (by rw [Lat.level_smul] at l; omega)
    exact ⟨_, ⟨γ, m, rfl⟩, e γ A ▸ S.mem_image_of_mem _ s⟩
  · rintro _ ⟨γ, m, rfl⟩
    refine (MulAction.surjective d).forall.2 fun A l => ?_
    rw [h.small γ m A (by rwa [e, ← Lat.smul_scale, Lat.smul_le_smul] at l), map_one]

variable (𝔖 m Γ) in
structure Choice where
  short : ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [IsReduced S] (x : 𝔖.Window S), x.IsNear m → 𝔖.Short x
  (count n : ℕ)
  pos : 0 < 𝔖.N * ((𝔖.F.q - 1) * n)
  dvd : 𝔖.F.p ^ 2 * 2 ∣ n
  δ : 𝔖.F.K → GL (Fin 𝔖.N) 𝔖.F.K
  δ_smul (u : 𝔖.F.Oˣ) (v) : δ (u • v) = δ v
  det {v} : v ≠ 0 → ∃ c : 𝔖.F.Oˣ, (δ v).1.det * v * 𝔖.ϖK ^ 𝔖.T.card = algebraMap _ _ c.1
  f (Δ : Subgroup SL(𝔖.N, 𝔖.F.K)) : Fin count → Form Δ ((𝔖.F.q - 1) * n)
  embeds {v} : v ≠ 0 → Form.Embeds (f (Γ.map (conj (δ v))))

theorem nonempty_choice [IsSmallLattice Γ] (pos : 0 < 𝔖.N)
    (short : ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [IsReduced S] (x : 𝔖.Window S), x.IsNear m → 𝔖.Short x)
    (h : ∀ (Δ : Subgroup SL(𝔖.N, 𝔖.F.K)) [IsSmallLattice Δ], ∀ᶠ l : ℕ in atTop, ∀ n > 0, l.factorial ∣ n → ∀ᶠ c in atTop, ∃ f : Fin c → Form Δ n, Form.Embeds f) :
    Nonempty (Choice 𝔖 m Γ) := by
  have := NeZero.of_pos pos
  let π := Units.mk0 𝔖.ϖK ϖK_ne_zero
  obtain ⟨P, hP⟩ := GeneralLinearGroup.det_surjective (n := Fin 𝔖.N) π
  let good (v) (d : GL (Fin 𝔖.N) 𝔖.F.K) := (∃ l : Fin 𝔖.N, conj d = conj (P ^ l.1)) ∧ ∃ c : 𝔖.F.Oˣ, d.1.det * v * 𝔖.ϖK ^ 𝔖.T.card = algebraMap _ _ c.1
  have ex {v} (ne : v ≠ 0) : good v (Classical.epsilon (good v)) := Classical.epsilon_spec <| by
    obtain ⟨n, u, rfl : v = u • 𝔖.ϖK ^ n⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (irreducible_unif 𝔖.F.O) ne
    obtain ⟨⟨j, l⟩, e : j * 𝔖.N + l = _⟩ := (Int.divModEquiv 𝔖.N).symm.surjective (-n - 𝔖.T.card)
    refine ⟨P ^ l.1 * GeneralLinearGroup.scalar _ (π ^ j), ⟨l, MonoidHom.ext fun γ => SpecialLinearGroup.toGL_injective ?_⟩, u, ?_⟩
    · rw [toGL_conj, toGL_conj, mul_assoc (P ^ _), GeneralLinearGroup.scalar_commute]; group
    have : (P ^ l.1 * GeneralLinearGroup.scalar _ (π ^ j)).det * π ^ n * π ^ 𝔖.T.card = 1 := by
      simp only [map_mul, map_pow, hP, GeneralLinearGroup.det_scalar, Fintype.card_fin]
      simp only [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add]; convert zpow_zero π; omega
    rw [mul_smul_comm, smul_mul_assoc, Algebra.algebraMap_eq_smul_one, ← Units.val_one, ← this]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨l, h, le⟩ := ((eventually_all.2 fun l : Fin 𝔖.N => h (Γ.map (conj (P ^ l.1)))).and (eventually_ge_atTop (𝔖.F.p ^ 2 * 2))).exists
  have p := mul_pos (Nat.sub_pos_of_lt 𝔖.F.one_lt_q) l.factorial_pos
  obtain ⟨c, h⟩ := (eventually_all.2 fun i => h i _ p (dvd_mul_left ..)).exists
  have (Δ : Subgroup SL(𝔖.N, 𝔖.F.K)) (n : ℕ) : Nonempty (Form Δ n) := ⟨⟨fun _ => 0, by simp, by simp, by simp⟩⟩
  refine ⟨short, c, _, mul_pos pos p, Nat.dvd_factorial (by have := 𝔖.F.p_pos; positivity) le,
    fun v => Classical.epsilon (good v), fun u v => ?_, fun n => (ex n).2, fun _ => Classical.epsilon Form.Embeds, fun n => ?_⟩
  · refine congrArg _ (funext fun d => propext (and_congr_right' ((mul_left_surjective u).exists.trans (exists_congr fun c => ?_))))
    rw [mul_smul_comm, smul_mul_assoc, Units.val_mul, map_mul, ← Algebra.smul_def]; exact smul_left_cancel_iff u
  · obtain ⟨l, e⟩ := (ex n).1
    exact Classical.epsilon_spec (p := Form.Embeds) (by rw [e]; exact h l)

namespace Choice

variable (C : Choice 𝔖 m Γ) {R R' : Type} [CommRing R] [Algebra 𝔖.F.𝔽 R] [Algebra 𝔖.k R] [IsScalarTower 𝔖.F.𝔽 𝔖.k R] {J : Ideal R}
  [CommRing R'] [Algebra 𝔖.k R'] {J' : Ideal R'} (x : Shtuka 𝔖.F m 𝔖.T J)

def val (i : Fin C.count) : R := Classical.epsilon fun r => (C.f (Γ.map (conj (C.δ x.volume))) i).Takes J (based (.id 𝔖.k R) x).window
  (quasi (.id 𝔖.k R) x (C.δ x.volume)) (((based (.id 𝔖.k R) x).window.unit ^ (𝔖.T.card * C.n)).1 * r)

theorem quasi_mul (a : R →ₐ[𝔖.k] R') (d) (γ : SL(𝔖.N, 𝔖.F.K)) : quasi a x (d * γ.toGL) = (conj d γ).1.map (algebraMap _ _) * quasi a x d := by
  rw [← eq_mul_inv_iff_mul_eq.1 (toGL_conj d γ)]; simp only [quasi, Units.val_mul, Matrix.map_mul, mul_assoc]; rfl

variable [IsAdicComplete J R]

theorem takes (i) : (C.f (Γ.map (conj (C.δ x.volume))) i).Takes J (based (.id 𝔖.k R) x).window
    (quasi (.id 𝔖.k R) x (C.δ x.volume)) (((based (.id 𝔖.k R) x).window.unit ^ (𝔖.T.card * C.n)).1 * C.val x i) :=
  Classical.epsilon_spec <| (Units.mulLeft_bijective _).2.exists.1 <| Form.exists_takes _ fun l => by
    rw [window_based, map_quasi]; exact isQuasi x _ (Form.map_pow_eq l) C.short (C.det (volume_ne_zero x))

variable {x}

theorem val_map [Algebra 𝔖.F.𝔽 R'] [IsScalarTower 𝔖.F.𝔽 𝔖.k R'] [IsAdicComplete J' R'] (f : R →ₐ[𝔖.k] R') {y : Shtuka 𝔖.F m 𝔖.T J'}
    (h : x.Maps (f.restrictScalars _) y) (i) : C.val y i = f (C.val x i) := by
  have b : based (.id 𝔖.k R') y = based f x := by
    have {A : GL (Fin 𝔖.N) _} {B : GL (Fin 𝔖.N) _} (e : A.1 = B.1.map (mapₐ (f.restrictScalars 𝔖.F.𝔽))) :
        A.map (conv (.id 𝔖.k R')).toRingHom = B.map (conv f).toRingHom := Units.ext congr(($e).map (conv (.id 𝔖.k R')))
    simp only [based, this h.A, this h.A', this h.B, this h.B']
  have q (d : GL _ _) : quasi (.id 𝔖.k R') y d = quasi f x d := by simp only [quasi, basis, b, h.γ, h.G]; rfl
  have s := (C.takes x i).map f h.le
  have t := C.takes y i
  rw [show y.volume = x.volume by simp only [Shtuka.volume, h.γ, h.index], b, q, ← window_based, ← map_quasi] at t
  have := s.eq (h := 1) (by rwa [one_smul]) (one_mem _) (by simp)
  rw [map_one, Units.val_one, one_pow, one_mul, Window.unit_map, ← map_pow, map_mul] at this
  exact (Units.mul_right_inj _).1 this

theorem val_iso {y} (I : x.Iso Γ y) (i) : minor 𝔖.T (y.B⁻¹ * I.upper * x.B) ^ (𝔖.N * ((𝔖.F.q - 1) * C.n)) * C.val x i =
    minor 𝔖.T (y.A⁻¹ * I.upper * x.A) ^ (𝔖.F.p ^ 2 * (𝔖.N * ((𝔖.F.q - 1) * C.n))) * C.val y i := by
  nontriviality R
  obtain ⟨c, v⟩ := exists_volume I fun e => by simpa [e] using IsAdicComplete.le_jacobson_bot J
  obtain ⟨γ, m, e⟩ := exists_basis_eq I
  obtain ⟨h, w, half, p, q⟩ := (based (.id 𝔖.k R) x).exists_gauge (y := based (.id 𝔖.k R) y) (lower := I.lower.map (conv (.id 𝔖.k R)).toRingHom)
    (upper := I.upper.map (conv (.id 𝔖.k R)).toRingHom)
    (by have := congr(($I.left).map (conv (.id 𝔖.k R))); rwa [Matrix.map_mul, Matrix.map_mul, ← left_based, ← left_based] at this)
    (by have := congr(($I.right).map (conv (.id 𝔖.k R))); rwa [Matrix.map_mul, Matrix.map_mul, ← right_based, ← right_based, conv_σ] at this)
  simp only [based, ← map_inv, ← map_mul] at p q
  have s := C.takes x i
  have t := C.takes y i
  rw [v, C.δ_smul] at s
  rw [← w] at t
  have := s.eq t ⟨γ, m, rfl⟩ fun S _ _ a l nil => by
    rw [← quasi_mul, Matrix.map_mul, map_quasi, map_quasi, ← Based.map_rat]
    have : (based a y).half * (lin₀ h).1.map (𝔖.map₀ a) = I.upper.1.map (conv a) * (based a x).half := by
      have := congr(($half).map (𝔖.map₀ a)); rwa [Matrix.map_mul, Matrix.map_mul, ← Based.half_map, ← Based.half_map] at this
    rw [quasi, mul_assoc, ← Matrix.map_mul, this, Matrix.map_mul, ← mul_assoc, mul_assoc _ (basis a y), e a l nil]
    simp only [quasi, Units.val_mul, Matrix.map_mul, mul_assoc]; rfl
  replace p {e : ℕ} : 𝔖.F.p ^ 2 ∣ e → (hodge₀ h).1 ^ e = minor 𝔖.T (y.B⁻¹ * I.upper * x.B) ^ e := by rintro ⟨e, rfl⟩; rw [pow_mul, pow_mul, p]; rfl
  rw [pow_mul _ (𝔖.F.p ^ 2), ← p (((dvd_of_mul_right_dvd C.dvd).mul_left _).mul_left _),
    ← show (hodge₁ h).1 = minor 𝔖.T (y.A⁻¹ * I.upper * x.A) ^ _ from q]
  simp only [← Units.val_pow_eq_pow_val] at this ⊢
  rw [(Units.eq_inv_mul_iff_mul_eq _).2 this]
  simp only [← mul_assoc _ _ (C.val x i), ← Units.val_mul]
  congr 2; apply Additive.ofMul.injective
  simp only [char_eq, Window.unit_smul, ofMul_mul, ofMul_pow, ofMul_inv, ofMul_div]; module

variable (x) in
theorem exists_display [Algebra.FiniteType 𝔖.k R] {l : ℕ} (nil : J ^ l = ⊥) : ∃ (u : Rˣ) (X : 𝔖.Display R), X.window = (based (.id 𝔖.k R) x).window ∧
    (∀ s, X.g s = (quasi (.id 𝔖.k R) x (C.δ x.volume)).map (Frac.val s)) ∧ ∀ i, (C.f (Γ.map (conj (C.δ x.volume))) i).val X = u * C.val x i :=
  ⟨_, Form.exists_display (isQuasi x _ (l := l) (by rw [← Ideal.map_pow, nil, Ideal.map_bot]) C.short (C.det (volume_ne_zero x))) nil (C.takes x)⟩

open TrivSqZeroExt in
def forms : Forms m 𝔖.T 𝔖.k Γ where
  count := C.count
  deg := _
  deg_pos := C.pos
  even := ((even_iff_two_dvd.2 (dvd_of_mul_left_dvd C.dvd)).mul_left _).mul_left _
  val x := C.val x
  val_map f _ _ := C.val_map f
  val_iso := C.val_iso
  exists_ne x := by
    obtain ⟨u, X, -, -, e⟩ := C.exists_display x (pow_one _)
    simpa [e] using (C.embeds (volume_ne_zero x)).exists_ne X
  separates x y o c v h := by
    obtain ⟨u, X, w, g, e⟩ := C.exists_display x (pow_one _)
    obtain ⟨u', Y, w', g', e'⟩ := C.exists_display y (pow_one _)
    rw [v, C.δ_smul] at g e
    obtain ⟨_, ⟨γ, m, rfl⟩, h, a, b⟩ := (C.embeds (volume_ne_zero y)).separates X Y (u * c / u') fun i => by
      rw [e, e', h, Pi.smul_apply, smul_eq_mul]; field_simp
    exact nonempty_iso (C.δ y.volume) m (w ▸ w' ▸ a) (by simpa [quasi_mul, g, g', Matrix.map_mul, Function.comp_def] using b (.id _ _))
  immersion x _ c h := by
    obtain ⟨u, X, w, -, e⟩ := C.exists_display x (l := 2) (by simp [Ideal.span_singleton_pow])
    have := (C.embeds (volume_ne_zero x)).immersion X (u.1 * (1 + inr c) * 𝔖.flat u⁻¹.1) fun i => by
      rw [e, mul_assoc, ← map_mul, u.inv_mul_cancel_left, mul_assoc]; congr 1; ext <;> simp [flat, algebraMap_eq_inl, h]
    have := kernel_fixed (based (.id 𝔖.k _) x) (w ▸ this)
    rwa [right_based] at this

end Choice

end ArthurParameters.Ambient.Setup
