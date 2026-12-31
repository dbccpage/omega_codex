import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  (F : Frame K) {σ : Emb p K} {δ α β χ : Kˣ →ₜ* Rˣ} {c f : weil K → Per p R} {x m X : Per p R}

@[simp] theorem div_val (u) : ((α / β) u : R) = ↑(β u)⁻¹ * α u := by rw [div_eq_inv_mul]; rfl

def d2 (δ : Kˣ →ₜ* Rˣ) (c : weil K → Per p R) (v w : weil K) : Per p R := c (v * w) - (c v + (δ (recip v) : R) • v.1 • c w)

theorem d2_sub (v w) : d2 δ (fun w => c w - dd δ w x) v w = d2 δ c v w := by
  have := (mem_oneCocycles_ofChar.1 (cob_mem (ofChar δ) fun _ => x)).2 v w
  simp only [cob_char] at this
  simp only [d2, this, smul_sub]; abel

theorem continuous_twistedCoboundary : Continuous fun w => dd δ w x := by simpa only [cob_char] using (mem_oneCocycles_ofChar.1 (cob_mem (ofChar δ) fun _ => x)).1

def Triv (m : Per p R) (α β : Kˣ →ₜ* Rˣ) (f : weil K → Per p R) : Prop :=
  ∃ z, ∀ w, m ∣ f w - ((α (recip w) : R) • w.1 • z - (β (recip w) : R) • z)

theorem smul_twistedCoboundary_div (w) : (β (recip w) : R) • dd (α / β) w x = (α (recip w) : R) • w.1 • x - (β (recip w) : R) • x := by
  rw [characterCoboundary_apply, smul_sub, div_val, smul_smul, Units.mul_inv_cancel_left]

theorem dvd_smul (u : Rˣ) : m ∣ (u : R) • x ↔ m ∣ x := by rw [Algebra.smul_def, (u.isUnit.map _).dvd_mul_left]

theorem triv_iff : Triv m α β f ↔ ∃ z, ∀ w, m ∣ (↑(β (recip w))⁻¹ : R) • f w - dd (α / β) w z :=
  exists_congr fun z => forall_congr' fun w => by rw [iff_comm, ← dvd_smul (β (recip w)), smul_sub, smul_twistedCoboundary_div, smul_smul, Units.mul_inv, one_smul]

theorem dvd_act (E : Eig χ X) (w : weil K) (h : X ∣ x) : X ∣ w.1 • x := by
  obtain ⟨y, rfl⟩ := h
  rw [smul_mul', E.1]; exact ((dvd_smul _).2 dvd_rfl).mul_right _

variable (hp : p ≠ 2)
include hp

theorem shapiro (B : Fibre R F σ) (m : ∀ v w, F.ell R σ ∣ d2 δ c v w) (h : ∀ g, B.π (c (ofI g)) = 0) :
    ∃ x, ∀ w, F.ell R σ ∣ c w - dd δ w x := by
  obtain ⟨x, hx⟩ : ∃ x, ∀ w : weil K, B.π (c w) = (δ (recip w) : R) • B.π (w.1 • x) := by
    obtain ⟨s, -, k⟩ := F.exists_interpolate (R := R) hp σ
    obtain ⟨v, hv⟩ : ∃ v : ℤ → weil K, ∀ w : weil K, deg (v (deg w.1)).1 = deg w.1 :=
      ⟨_, fun w => Function.invFun_eq (f := fun w : weil K => deg w.1) ⟨w, rfl⟩⟩
    obtain ⟨y, hy⟩ : ∃ y : weil K → Per p R, ∀ w, c w = (δ (recip w) : R) • w.1 • y w :=
      ⟨fun w => w.1⁻¹ • (↑(δ (recip w))⁻¹ : R) • c w, fun w => by rw [smul_inv_smul, smul_smul, Units.mul_inv, one_smul]⟩
    replace k := k fun d => Per.res _ (y (v (d - deg (F.pt σ))))
    generalize s _ = x at k
    refine ⟨x, fun w => ?_⟩
    have := k (deg (F.pt σ * (v (deg w.1)).1))
    obtain ⟨g, e⟩ : ∃ g, ofI g = w * (v (deg w.1))⁻¹ := ⟨⟨_, mem_inertia.2 ⟨(w * (v (deg w.1))⁻¹).2, by simp [hv]⟩⟩, rfl⟩
    rw [← map_sub, ← B.π_smul, deg_mul, add_sub_cancel_left, hv, smul_sub, map_sub, sub_eq_zero] at this
    generalize v (deg w.1) = u at e this
    obtain rfl := eq_mul_inv_iff_mul_eq.1 e
    simpa only [d2, map_sub, sub_eq_zero, map_add, h, zero_add, hy u, map_smul, coe_ofInertia, ← B.ρ_π, this, map_mul, Units.val_mul,
      Subgroup.coe_mul, mul_smul] using B.π_dvd (m (ofI g) u)
  have x0 : B.π x = 0 := by simpa [hx] using h 1
  have z (w) : B.π (c w - dd δ w x) = 0 := by simp only [characterCoboundary_apply, map_sub, map_smul, hx, x0, sub_zero, sub_self]
  refine ⟨x, fun w => B.dvd hp fun v => ?_⟩
  have := B.π_dvd (m v w)
  rw [← d2_sub (x := x), d2, map_sub, sub_eq_zero, eq_comm] at this
  simpa only [map_add, map_smul, z, zero_add, (Units.isUnit _).smul_eq_zero] using this

theorem h1_mod (ct : Continuous c) (m : ∀ v w, F.ell R σ ∣ d2 δ c v w) (u : IsUnit (wt δ σ)) : ∃ x, ∀ w, F.ell R σ ∣ c w - dd δ w x := by
  obtain ⟨B⟩ := nonempty_fibre R F σ hp
  obtain ⟨e, h⟩ := (B.isWt hp δ).h1
  obtain ⟨-, ⟨q, -, v⟩, cl⟩ := h ⟨fun g => B.π (c (ofI g)), (B.quot.continuous.comp (Per.continuous_res _)).comp (ct.comp ofI.continuous),
    fun a b => by simpa [d2, sub_eq_zero, B.ρ_π, onInertia_apply] using B.π_dvd (m (ofI a) (ofI b))⟩
  obtain ⟨y, k⟩ := cl 0 (v.trans ((Ideal.Quotient.eq_zero_iff_dvd ..).2 u.dvd))
  obtain ⟨y, rfl⟩ := B.π_surj hp y
  obtain ⟨x, d⟩ := shapiro (δ := δ) (c := fun w => c w - dd δ w y) F hp B (by simpa only [d2_sub] using m) fun g => by
    simpa [B.d_π] using (show _ ∈ closure _ from k g)
  exact ⟨y + x, by simpa only [map_add, sub_sub] using d⟩

theorem h1_pow {n : ℕ} (ct : Continuous c) (m : ∀ v w, F.ell R σ ^ n ∣ d2 δ c v w) (u : Pos δ σ) :
    ∃ x, ∀ w, F.ell R σ ^ n ∣ c w - dd δ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at m ⊢
    choose x b e using ih fun v w => dvd_of_mul_right_dvd (m v w)
    have E := (eig_ell R F σ hp).pow n
    obtain ⟨k, k0, u⟩ := u
    obtain ⟨y, d⟩ := h1_mod (δ := δ * emb R σ ^ n) (σ := σ) (c := b) F hp (E.2.continuous_iff.2 ((ct.sub continuous_twistedCoboundary).congr e))
      (fun v w => (m v w).imp fun t k => E.2.injective (by
        beta_reduce
        rw [← mul_assoc, ← k, ← d2_sub (c := c) (x := x)]
        simp only [d2, e, smul_mul', E.1, ContinuousMonoidHom.mul_apply, Units.val_mul, mul_smul, mul_sub, mul_add, mul_smul_comm, smul_mul_assoc]))
      (by rw [wt_twist, u, ← Nat.cast_add]; exact unit_nat p R (by omega))
    exact ⟨x + F.ell R σ ^ n * y, fun w => by rw [map_add, ← sub_sub, e, E.characterCoboundary_eigen_mul, ← mul_sub]; exact mul_dvd_mul_left _ (d w)⟩

theorem triv_pos {n : ℕ} (ct : Continuous f) (u : Pos (α / β) σ)
    (m : ∀ v w, F.ell R σ ^ n ∣ f (v * w) - ((α (recip v) : R) • v.1 • f w + (β (recip w) : R) • f v)) : Triv (F.ell R σ ^ n) α β f := by
  refine triv_iff.2 (h1_pow (c := fun w => (↑(β (recip w))⁻¹ : R) • f w) F hp
    ((Units.continuous_coe_inv.comp ((map_continuous β).comp (map_continuous recip))).smul ct) (fun v w => ?_) u)
  refine (dvd_smul (β (recip (v * w)))).1 ((m v w).trans (Eq.dvd ?_))
  simp only [d2, smul_sub, smul_add, smul_comm v.1 (_ : R), smul_smul, Units.mul_inv, one_smul, div_val]
  rw [add_comm, map_mul, map_mul, Units.val_mul]
  have a := (β (recip v)).mul_inv
  have b := (β (recip w)).mul_inv
  exact congr(_ - ($(by grind) • _ + $(by grind) • _))

theorem triv_lk_of_forall_triv_pow {k : Emb p K → ℕ} (h : ∀ σ, Triv (F.ell R σ ^ k σ) α β f) : Triv (lk R F k) α β f := by
  simp only [triv_iff] at h ⊢
  choose z d using h
  have cp (σ τ) (n : σ ≠ τ) : IsCoprime (F.ell R σ ^ k σ) (F.ell R τ ^ k τ) := (F.isCoprime_ell hp σ n).pow
  obtain ⟨x, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun σ => .span {F.ell R σ ^ k σ})
    (fun σ τ n => (Ideal.isCoprime_span_singleton_iff ..).2 (cp σ τ n)) z
  refine ⟨x, fun w => Fintype.prod_dvd_of_coprime cp fun σ => ?_⟩
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (e σ)
  rw [eq_add_of_sub_eq' e, map_add, ← sub_sub, ((eig_ell R F σ hp).pow _).characterCoboundary_eigen_mul]
  exact (d σ w).sub (dvd_mul_right ..)

theorem coprime_of_val (d : ∀ w, F.ell R σ ∣ dd δ w x) (u : IsUnit (val F σ x)) : wt δ σ = 0 ∧ ∃ y, F.ell R σ ∣ x * y - 1 := by
  have z : wt δ σ = 0 := u.mul_left_eq_zero.1 ((h0 F hp _).1 ⟨x, d, rfl⟩)
  obtain ⟨a, e⟩ := u.exists_right_inv
  obtain ⟨y, d', rfl⟩ := (h0 (δ := δ⁻¹) (σ := σ) F hp a).2 (by rw [wt_inv, z]; simp)
  refine ⟨z, y, h0_inj (δ := δ * δ⁻¹) F hp (fun w => ?_) (by rw [fontaineMap_pt_smul_eq_val] at e ⊢; simp [e])⟩
  rw [map_sub, show dd (δ * δ⁻¹) w 1 = 0 by simp [characterCoboundary_apply]]
  refine (((d w).mul_right (dd δ⁻¹ w y + y)).add ((d' w).mul_right x)).trans (Eq.dvd ?_)
  simp only [characterCoboundary_apply, ContinuousMonoidHom.mul_apply, Units.val_mul, Algebra.smul_def, smul_mul', map_mul]; ring

variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

theorem Triv.cancel {α β : Kˣ →ₜ* Cˣ} {f : weil K → Per p C} {k n : ℕ} (h : Triv (F.ell C σ ^ (k + n)) α β fun w => F.ell C σ ^ n * f w) :
    Triv (F.ell C σ ^ k) (α * emb C σ ^ n) β f := by
  induction n generalizing α with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', ← mul_assoc]
    refine ih ?_
    rw [triv_iff] at h ⊢
    obtain ⟨z, d⟩ := h
    simp only [pow_succ' _ n, mul_assoc, ← mul_smul_comm _ (F.ell C σ)] at d
    have d1 (w) : F.ell C σ ∣ dd (α / β) w z := (dvd_sub_right (dvd_mul_right ..)).1 ((dvd_pow_self _ (by omega)).trans (d w))
    obtain ⟨s, ds, y, e⟩ : ∃ s, (∀ w, F.ell C σ ^ (k + (n + 1)) ∣ dd (α / β) w s) ∧ F.ell C σ ∣ z - s := by
      obtain w0 | w0 := ne_or_eq (wt ⇑(α / β) σ) 0
      · exact ⟨0, by simp, by rw [sub_zero]; exact dvd_of_regular F hp d1 w0.isUnit.isRegular⟩
      obtain ⟨s, ds, v⟩ := exists_polar F hp w0 (k + (n + 1))
      have this (w) : F.ell C σ ^ (k + (n + 1)) ∣ dd (α / β) w (val F σ z • s) := by rw [map_smul, Algebra.smul_def]; exact (ds w).mul_left _
      exact ⟨_, this, h0_inj (δ := α / β) F hp (fun w => by rw [map_sub]; exact (d1 w).sub ((dvd_pow_self _ (by omega)).trans (this w)))
        (by rw [fontaineMap_pt_smul_eq_val]; simp [v])⟩
    have E := eig_ell C F σ hp
    refine ⟨y, fun w => ((d w).add (ds w)).imp fun t k => E.2.injective ?_⟩
    rw [sub_add, ← map_sub, e, E.characterCoboundary_eigen_mul, div_mul_eq_mul_div] at k
    beta_reduce
    rw [mul_sub, k]; ring

end ArtinAllFields.EF.LocalAtP.GoodPositionUniqueness
