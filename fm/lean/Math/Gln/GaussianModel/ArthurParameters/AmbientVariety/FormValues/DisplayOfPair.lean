import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.FiniteTypeModel

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs RamanujanBound.Witt Matrix Gauge

variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

theorem rat_injective [IsReduced S] : Function.Injective (rat : 𝔖.W₀ S → _) := fun _ _ e =>
  let ⟨n, e⟩ := (rat_eq.1 e).exists; (isRegular_ϖ.pow n).left e

theorem rat_ϖ_smul (M : 𝔖.Mat (𝔖.W₀ S)) : (ϖ (𝔖.ι₀ S) • M).map rat = 𝔖.ϖK • M.map rat := by ext; simp [rat_ϖ, ← Algebra.smul_def]

variable (𝔖 S) in
structure Based where
  (A A' B B' : GL (Fin 𝔖.N) (𝔖.W₀ S))

namespace Based

variable (x : 𝔖.Based S) (a : S →ₐ[𝔖.k] S')

def left : 𝔖.Mat (𝔖.W₀ S) := x.A.1 * wt (𝔖.ι₀ S) 𝔖.T * x.A'.1
def half : 𝔖.Mat (𝔖.W₀ S) := x.B.1 * wt (𝔖.ι₀ S) 𝔖.T
def right : 𝔖.Mat (𝔖.W₀ S) := x.half * x.B'.1

def window : 𝔖.Window S := ⟨.map (𝔖.step₀ S).φ.toRingHom (x.A⁻¹ * x.B), x.B' * .map σ.toRingHom x.A'⁻¹⟩

def map : 𝔖.Based S' := let f := GeneralLinearGroup.map (n := Fin 𝔖.N) (𝔖.map₀ a).toRingHom; ⟨f x.A, f x.A', f x.B, f x.B'⟩

theorem left_map : (x.map a).left = x.left.map (𝔖.map₀ a) := by simp only [left, Matrix.map_mul, map_wt]; rfl
theorem half_map : (x.map a).half = x.half.map (𝔖.map₀ a) := by simp only [half, Matrix.map_mul, map_wt]; rfl
theorem right_map : (x.map a).right = x.right.map (𝔖.map₀ a) := by simp only [right, Matrix.map_mul, half_map]; rfl

theorem window_map : (x.map a).window = x.window.map a := by
  have p (A : GL (Fin 𝔖.N) _) : (A.map (𝔖.step₀ S).φ.toRingHom).map (𝔖.map₁ a).toRingHom = (A.map (𝔖.map₀ a).toRingHom).map (𝔖.step₀ S').φ.toRingHom :=
    Units.ext (Matrix.ext fun _ _ => map₁_φ a _)
  have q (A : GL (Fin 𝔖.N) _) : (A.map σ.toRingHom).map (𝔖.map₀ a).toRingHom = (A.map (𝔖.map₀ a).toRingHom).map σ.toRingHom :=
    Units.ext (Matrix.ext fun _ _ => map_σ _ (𝔖.map_ι₀ a) _)
  simp only [window, map, Window.map, map_mul, map_inv, p, q]

theorem exists_slope : ∃ X, x.half * slope x.window.U.1 x.window.V.1 = x.right * X.map σ ∧ x.left * X = ϖ (𝔖.ι₀ S) • x.half := by
  refine ⟨x.A'⁻¹.1 * wt (𝔖.ι₀ S) 𝔖.Tᶜ * (x.A⁻¹ * x.B).1 * wt (𝔖.ι₀ S) 𝔖.T, ?_, ?_⟩
  · have : x.window.U.1.map (𝔖.step₁ S).φ = (x.A⁻¹ * x.B).1.map σ := Matrix.ext fun _ _ => φ_φ _
    rw [slope, this]; simp only [right, window, Units.val_mul, Matrix.map_mul, map_wt, mul_assoc]; rfl
  · simp only [left, half, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc (wt _ _), wt_mul_compl, smul_one_mul, mul_smul_comm, Units.mul_inv_cancel_left]

structure Near (m i : ℕ) (G : 𝔖.Mat (𝔖.W₀ S)) : Prop where
  frob : ((G * x.left).map σ).map rat = (G * x.right).map rat
  det : ∃ u, IsUnit u ∧ rat G.det = rat (ϖ _ ^ i * u)
  near : ∃ P P' : 𝔖.Mat 𝔖.F.O, P * P' = 𝔖.F.ϖ • 1 ∧ P.det ∣ 𝔖.F.ϖ ^ m ∧ ∃ H, (G * x.left * H).map rat = P.map (algebraMap _ _)

variable {x} {m i : ℕ} {G : 𝔖.Mat (𝔖.W₀ S)}

theorem map_rat (M : 𝔖.Mat (𝔖.W₀ S)) : (M.map (𝔖.map₀ a)).map rat = (M.map rat).map (Frac.map a) := by simp [Function.comp_def]
theorem σ_rat (M : 𝔖.Mat (𝔖.W₀ S)) : (M.map σ).map rat = (M.map rat).map Frac.frob := by simp [Function.comp_def]

theorem mul_eq_ϖ {P P' : 𝔖.Mat 𝔖.F.O} (e : P * P' = 𝔖.F.ϖ • 1) : P.map (algebraMap _ (𝔖.Frac S)) * P'.map (algebraMap _ _) = 𝔖.ϖK • 1 := by
  rw [← Matrix.map_mul, e, ϖK, algebraMap_smul]; exact (_root_.map_smul (Algebra.ofId _ (𝔖.Frac S)).mapMatrix ..).trans (by rw [map_one])

namespace Near

variable (h : x.Near m i G)
include h

theorem map : (x.map a).Near m i (G.map (𝔖.map₀ a)) where
  frob := by
    rw [left_map, right_map, ← Matrix.map_mul, ← Matrix.map_mul, σ_rat, map_rat, map_rat, ← h.frob, σ_rat]
    ext; exact (Frac.map_frob ..).symm
  det := let ⟨u, i, e⟩ := h.det; ⟨_, i.map (𝔖.map₀ a), by simpa [← AlgHom.mapMatrix_apply, ← AlgHom.map_det] using congr(Frac.map a $e)⟩
  near := let ⟨P, P', p, q, H, e⟩ := h.near
    ⟨P, P', p, q, H.map (𝔖.map₀ a), by
      rw [left_map, ← Matrix.map_mul, ← Matrix.map_mul, map_rat, e]; ext; exact ((Frac.map a).restrictScalars 𝔖.F.O).commutes _⟩

theorem right_mul {P : 𝔖.Mat 𝔖.F.O} {H} (e : (G * x.left * H).map rat = P.map (algebraMap _ _)) :
    (G * x.right * H.map σ).map rat = P.map (algebraMap _ _) := by
  rw [Matrix.map_mul, ← h.frob, ← Matrix.map_mul, ← Matrix.map_mul, σ_rat, e]; ext; exact (Frac.frob.restrictScalars 𝔖.F.O).commutes _

theorem slope : (ϖ (𝔖.ι₀ S) • (G * x.half).map σ).map rat = (G * x.half * Legs.slope x.window.U.1 x.window.V.1).map rat := by
  obtain ⟨X, a, b⟩ := x.exists_slope
  rw [mul_assoc, a, ← mul_assoc, Matrix.map_mul (L := G * _), ← h.frob, ← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, b, mul_smul_comm,
    Matrix.map_smul' σ _ _ (map_mul _), map_ϖ]

theorem isNear [IsReduced S] : x.window.IsNear m := by
  obtain ⟨P, P', p, q, H, e⟩ := h.near
  refine ⟨G * x.half, x.B'.1 * H.map σ, P, P', Matrix.map_injective rat_injective h.slope, fun i j m => ?_, Matrix.map_injective rat_injective ?_, p, q⟩
  · rw [half, ← mul_assoc, wt, mul_diagonal]; simp [m]
  · simpa [right, mul_assoc, Function.comp_def] using h.right_mul e

theorem finite : ∃ A : GL (Fin 𝔖.N) (𝔖.W₀ S), (G * x.half).map rat * A.1.map rat ∈ 𝔖.finiteMat S := by
  obtain ⟨P, P', p, -, H, e⟩ := h.near
  have (z : 𝔖.W₀ S) : ∃ w, σ z - ϖ _ * (ϖ _ * w) ∈ level _ 0 := by
    refine ⟨⟨fun i => z.coeff (i + 2) ^ 𝔖.F.p ^ (𝔖.F.f - 2)⟩, ?_⟩
    convert level_of_zero (z := (⟨fun i => if i < 2 then (σ z).coeff i else 0⟩ : 𝔖.W₀ S)) (n := 2) (e := 0) (by grind) using 1
    rw [sub_eq_iff_eq_add, ← mul_assoc, ← pow_two]; ext i
    rw [coeff_add_of_disjoint (by simp only [coeff_ϖ_pow_mul]; grind), coeff_ϖ_pow_mul]
    dsimp only; split_ifs with l
    · simp
    · rw [zero_add, ← pow_mul, ← pow_add, Nat.sub_add_cancel (not_lt.1 l), Nat.sub_add_cancel (le_trans (by omega) 𝔖.four_le)]; rfl
  choose X m using this
  obtain ⟨K, k⟩ : ∃ K : 𝔖.Mat (𝔖.W₀ S), (G * x.right).map rat * K.map rat = 𝔖.ϖK • 1 := ⟨H.map σ * P'.map (algebraMap _ _), by
    rw [← mul_eq_ϖ p, ← h.right_mul e]; simp [Matrix.map_mul, mul_assoc, Function.comp_def]⟩
  have u : IsUnit (1 - ϖ (𝔖.ι₀ S) • (K * (G * x.left).map X)) := isUnit_matrix_iff.2 (by convert isUnit_one; ext; simp [one_apply, apply_ite res])
  refine ⟨x.B' * u.unit, ?_⟩
  rw [← Matrix.map_mul, Units.val_mul, ← mul_assoc, mul_assoc G, ← right, u.unit_spec, mul_sub, mul_one, mul_smul_comm, ← mul_assoc,
    Matrix.map_sub _ (map_sub _), rat_ϖ_smul, Matrix.map_mul (L := _ * K), Matrix.map_mul (M := K), k, smul_one_mul, ← h.frob, ← rat_ϖ_smul,
    ← rat_ϖ_smul, ← Matrix.map_sub _ (map_sub _)]
  exact fun i j => rat_mem_finite (m _)

theorem isQuasi (short : ∀ (S : Type) [CommRing S] [Algebra 𝔖.k S] [IsReduced S] (x : 𝔖.Window S), x.IsNear m → 𝔖.Short x) {γ : 𝔖.Mat 𝔖.F.K}
    {c : 𝔖.F.Oˣ} (e : γ.det * 𝔖.ϖK ^ i * 𝔖.ϖK ^ 𝔖.T.card = algebraMap _ _ c.1) : IsQuasi x.window (γ.map (algebraMap _ _) * (G * x.half).map rat) where
  eq := by
    rw [mul_assoc, ← Matrix.map_mul, ← h.slope, rat_ϖ_smul, σ_rat, Matrix.map_mul, mul_smul_comm]
    congr 2; ext; exact Frac.frob.commutes _
  det := by
    obtain ⟨_, ⟨u, rfl⟩, d⟩ := h.det
    refine ⟨c.map (algebraMap _ (𝔖.W₀ S)).toMonoidHom * u * x.B.det, ?_⟩
    rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    simp [half, d, wt, rat_ϖ, IsScalarTower.algebraMap_apply 𝔖.F.O 𝔖.F.K (𝔖.Frac S), ← e]; ring
  finite := h.finite.imp fun _ m => by rw [mul_assoc]; exact mul_mem (fun _ _ => (𝔖.finite S).algebraMap_mem _) m
  short :=
    have : IsReduced (S ⧸ nilradical S) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
    let a := Ideal.Quotient.mkₐ 𝔖.k (nilradical S); x.window_map a ▸ short (S ⧸ nilradical S) _ (h.map a).isNear

theorem rigid {E : 𝔖.Mat (𝔖.W₀ S)} (t : Tiny (nilradical S) E) (f : ((E * x.left).map σ).map rat = (E * x.right).map rat) : E.map rat = 0 := by
  obtain ⟨P, P', p, -, H, e⟩ := h.near
  have r := h.right_mul e
  rw [mul_assoc, Matrix.map_mul] at e r
  have u : IsUnit (G.map rat * (x.left * H).map rat) := .of_mul_eq_one (𝔖.ϖK⁻¹ • P'.map (algebraMap _ _)) (by rw [e, mul_smul_comm, mul_eq_ϖ p]; simp)
  have : ((E * (x.left * H)).map rat).map Frac.frob = (E * (x.left * H)).map rat := by
    conv_rhs => rw [Matrix.map_mul, (isUnit_of_mul_isUnit_left u).mul_left_cancel (e.trans r.symm)]
    rw [← σ_rat, ← mul_assoc, Matrix.map_mul, Matrix.map_mul, f]; simp only [Matrix.map_mul, mul_assoc]
  rw [← (isUnit_of_mul_isUnit_right u).mul_left_eq_zero, ← Matrix.map_mul]
  ext i j; exact Frac.rat_eq_zero _ (t.mul_right _ i j) congr($this i j)

end Near

theorem conj_iff {R : Type} [Monoid R] {u l A A' B B' : Rˣ} {D : R} :
    u.1 * (A.1 * D * A'.1) = B.1 * D * B'.1 * l.1 ↔ (B⁻¹ * u * A).1 * D = D * (B' * l * A'⁻¹).1 := by
  simp only [Units.val_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]; simp only [mul_assoc, Units.inv_mul_eq_iff_eq_mul]

theorem of_conj {ι κ : 𝔖.F.𝔽 →+* S} {e} (s : Step ι κ e) {M M' : 𝔖.Mat (Witt ι)} (h : M * wt ι 𝔖.T = wt ι 𝔖.T * M') :
    M ∈ ParahoricSubring ι 𝔖.T ∧ M' ∈ ParahoricSubring ι 𝔖.Tᶜ ∧ s.conj 𝔖.T M = M'.map s.φ ∧ s.conj 𝔖.Tᶜ M' = M.map s.φ ∧ ∀ i j : 𝔖.T, s.φ (M' i j) = s.φ (M i j) := by
  have (i j : Fin 𝔖.N) : if i ∈ 𝔖.T then if j ∈ 𝔖.T then s.φ (M i j) = s.φ (M' i j) else M i j = ϖ ι * M' i j
      else if j ∈ 𝔖.T then M' i j = ϖ ι * M i j else M i j = M' i j := by
    have := congr($h i j)
    rw [wt, mul_diagonal, diagonal_mul, mul_comm] at this
    split_ifs at this ⊢
    exacts [by simpa using congr(s.δ $this), by simpa, by simpa using this.symm, by simpa]
  refine ⟨fun i a j b => ?_, fun i a j b => ?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_, fun i j => by simpa [eq_comm] using this i j⟩ <;>
    specialize this i j <;> clear h <;> split_ifs at this <;> simp_all [Step.conj_apply]

variable {y : 𝔖.Based S} {lower upper : GL (Fin 𝔖.N) (𝔖.W₀ S)}

theorem exists_gauge (l : upper.1 * x.left = y.left * lower.1) (r : upper.1 * x.right = y.right * lower.1.map σ) :
    ∃ h : 𝔖.Gauge S, h • x.window = y.window ∧ y.half * (lin₀ h).1 = upper.1 * x.half ∧
      (hodge₀ h).1 ^ 𝔖.F.p ^ 2 = (block (· ∈ 𝔖.T) (y.B⁻¹ * upper * x.B)).det ^ 𝔖.F.p ^ 2 ∧
      (hodge₁ h).1 = (block (· ∈ 𝔖.T) (y.A⁻¹ * upper * x.A)).det ^ 𝔖.F.p ^ 2 := by
  replace l := congr($(conj_iff.1 l).map (𝔖.step₀ S).φ)
  replace r := (conj_iff (l := lower.map σ.toRingHom)).1 r
  rw [Matrix.map_mul, Matrix.map_mul, map_wt] at l
  obtain ⟨p, -, a, -⟩ := of_conj (𝔖.step₁ S) l
  obtain ⟨-, q, -, b, c⟩ := of_conj (𝔖.step₀ S) r
  obtain ⟨h, e₀, e₁⟩ := Legs.exists_gauge (B := (y.A⁻¹ * upper * x.A).map (𝔖.step₀ S).φ.toRingHom) q p
  replace a : Φ₁ h = (y.A' * lower * x.A'⁻¹).map σ.toRingHom := Units.ext (by rw [coe_Φ₁, e₁]; exact a.trans (Matrix.ext fun _ _ => φ_φ _))
  replace b : Φ₀ h = (y.B⁻¹ * upper * x.B).map (𝔖.step₀ S).φ.toRingHom := Units.ext (by rw [coe_Φ₀, e₀]; exact b)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · ext1 <;> simp only [Window.smul_U, Window.smul_V, window, map_inv, e₀, e₁, a, b, map_mul] <;> group
  · rw [half, mul_assoc, e₀, ← r]; simp only [half, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  · simp only [← frob_apply (ι := 𝔖.ι₀ S), coe_hodge₀, RingHom.map_det]
    exact congrArg det (by ext i j; rw [RingHom.mapMatrix_apply, map_apply, inner₀_apply, e₀]; exact congr(res $(c i j)))
  · rw [← frob_apply (ι := 𝔖.ι₀ S), RingHom.map_det]; exact congrArg det (by ext i j; rw [inner₁_apply, e₁]; rfl)

theorem exists_iso {x y : 𝔖.Based 𝔖.k} {h : 𝔖.Gauge 𝔖.k} (e : h • x.window = y.window) : ∃ lower upper : GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k),
    upper.1 * x.left = y.left * lower.1 ∧ upper.1 * x.right = y.right * lower.1.map σ ∧ y.half * (lin₀ h).1 = upper.1 * x.half := by
  have bij : Function.Bijective (𝔖.step₀ 𝔖.k).φ :=
    (bijective_iterateFrobenius 𝔖.k 𝔖.F.p 2).imp (Witt.map_injective (𝔖.step₀ 𝔖.k)) (Witt.map_surjective (𝔖.step₀ 𝔖.k))
  have sur {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (b : Function.Bijective f) : Function.Surjective (GeneralLinearGroup.map (n := Fin 𝔖.N) f) :=
    (Units.mapEquiv ((RingEquiv.ofBijective f b).mapMatrix (m := Fin 𝔖.N)).toMulEquiv).surjective
  obtain ⟨upper, a⟩ := (sur (𝔖.step₀ 𝔖.k).φ.toRingHom bij).comp ((mul_right_surjective x.A).comp (mul_left_surjective y.A⁻¹)) (lin₁ h)
  obtain ⟨lower, b⟩ := ((mul_right_surjective x.B'⁻¹).comp (mul_left_surjective y.B')).comp (sur σ.toRingHom σ_bijective) (lin₀ h)
  dsimp only [Function.comp_apply] at a b
  have u : Φ₀ h = (y.B⁻¹ * upper * x.B).map (𝔖.step₀ 𝔖.k).φ.toRingHom :=
    .trans (b := y.window.U⁻¹ * lin₁ h * x.window.U) (by rw [← e, Window.smul_U, map_inv]; group) (by simp only [← a, window, map_mul, map_inv]; group)
  have v : Φ₁ h = (y.A' * lower * x.A'⁻¹).map σ.toRingHom :=
    .trans (b := y.window.V⁻¹ * lin₀ h * x.window.V) (by rw [← e, Window.smul_V, map_inv]; group) (by simp only [← b, window, map_mul, map_inv]; group)
  have r : (y.B⁻¹ * upper * x.B).1 * wt (𝔖.ι₀ 𝔖.k) 𝔖.T = wt (𝔖.ι₀ 𝔖.k) 𝔖.T * (lin₀ h).1 := Matrix.map_injective bij.1 <| by
    have : (Φ₀ h).1 * _ = _ := (𝔖.step₀ 𝔖.k).Φ_mul_wt h.1.1
    rw [u, compl_compl] at this; simp only [Matrix.map_mul, map_wt]; exact this
  refine ⟨lower, upper, conj_iff.2 (Matrix.map_injective σ_bijective.1 ?_), (conj_iff (l := lower.map σ.toRingHom)).2 (by rw [r, b]), ?_⟩
  · have : _ * (Φ₁ h).1 = (lin₁ h).1.map _ * _ := (𝔖.step₁ 𝔖.k).wt_mul_Φ h.2.1
    rw [v, ← a] at this; simp only [Matrix.map_mul, map_wt]
    exact (this.trans (congrArg (· * _) (Matrix.ext fun _ _ => φ_φ _))).symm
  · rw [half, mul_assoc, ← r]; simp only [half, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]

end Based

end ArthurParameters.Ambient.Setup
