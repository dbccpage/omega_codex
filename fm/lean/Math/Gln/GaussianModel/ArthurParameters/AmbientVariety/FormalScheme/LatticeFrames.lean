import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.DisplaysOverOpen

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Witt Matrix
variable {𝔖 : Setup} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] {n c : ℕ} {G H : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)}
  {L : (S →ₐ[𝔖.k] 𝔖.k) → 𝔖.F.WLat 𝔖.k 𝔖.N}

def Spans (n : ℕ) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)) (L : (S →ₐ[𝔖.k] 𝔖.k) → 𝔖.F.WLat 𝔖.k 𝔖.N) : Prop :=
  ∀ s, ∃ g : GL (Fin 𝔖.N) 𝔖.L, g • 𝔖.std = L s ∧ G.map (𝔖.val s) = 𝔖.ϖL ^ n • g.1

theorem Spans.map (h : Spans n G L) (a : S →ₐ[𝔖.k] T) : Spans n (G.map (𝔖.map₀ a)) fun s => L (s.comp a) := fun s => h (s.comp a)

theorem Spans.frob (h : Spans n G L) : Spans n (G.map σ) fun s => (L s).frob := fun s => by
  obtain ⟨g, l, e⟩ := h s
  refine ⟨𝔖.σGL g, by simp only [← l, Lat.frob, Lat.map_smul_std, Local.frobMap_frac, ← σL_eq], ?_⟩
  ext i j; simpa [val_σ] using congr(𝔖.σL ($e i j))

theorem map_val (s : S →ₐ[𝔖.k] 𝔖.k) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) : (G.map (𝔖.map₀ s)).map (𝔖.val (.id _ _)) = G.map (𝔖.val s) := rfl

theorem map_map_σ (a : S →ₐ[𝔖.k] T) : (G.map σ).map (𝔖.map₀ a) = (G.map (𝔖.map₀ a)).map σ := by ext; simp

def mix {I R : Type} [DecidableEq I] (P : Finset I) (A B : Matrix I I R) : Matrix I I R := .of fun i j => if j ∈ P then A i j else B i j

theorem mul_mix {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] (P) (G A B : Matrix I I R) : G * mix P A B = mix P (G * A) (G * B) := by
  ext; simp [mix, mul_apply]

theorem map_mix {I R R' : Type} [DecidableEq I] (P) (f : R → R') (A B : Matrix I I R) : (mix P A B).map f = mix P (A.map f) (B.map f) := by
  ext; exact apply_ite f ..

theorem exists_of_bases {z : _ → Pair 𝔖.kind} {g t : _ → GL (Fin 𝔖.N) 𝔖.L} (w : 𝔖.Window S)
    (eq : ∀ s, 𝔖.ϖL • (g s).1.map 𝔖.σL = (g s).1 * (Legs.slope w.U.1 w.V.1).map (𝔖.val s)) (r : ∀ s, G.map (𝔖.val s) = 𝔖.ϖL ^ n • (g s).1)
    (top : ∀ s, t s * 𝔖.drop = g s * 𝔖.toL (.map (𝔖.map₀ s).toRingHom w.V)) (l : ∀ s, g s • 𝔖.std = (z s).lower)
    (u : ∀ s, t s • 𝔖.std = (z s).upper) : ∃ x : 𝔖.Display S, ∀ s, (x.map s).pair = z s := by
  have f (s : S →ₐ[𝔖.k] 𝔖.k) : 𝔖.Fits (w.map s) (t s) (t s * 𝔖.toL (𝔖.twist (w.map s).U)) := ⟨rfl, by
    have e := eq s
    rw [← map_val, ← w.slope_map, slope_eq_iff, w.map_V, ← top, mul_inv_cancel_right] at e
    rwa [top, w.map_V, mul_inv_cancel_right]⟩
  obtain ⟨x, V, b⟩ : ∃ x : 𝔖.Display S, x.V = w.V ∧ ∀ s, x.g s = (g s).1 :=
    ⟨⟨w.U, w.V, fun s => (g s).1, eq, fun s => level_eq_zero.1 (by simp [l]), ⟨n, _, r⟩,
      fun s => ((f s).good_iff (L := (z s).lower) ⟨u s, by rw [top, mul_smul, toL_smul_std, l]⟩).1 (z s).good⟩, rfl, fun _ => rfl⟩
  replace b (s) : (x.map s).basis = g s := Units.ext (by simpa using b s)
  exact ⟨x, fun s => Pair.ext (by simp [b, l]) (by rw [Display.pair_upper, Display.top, b, Display.map_V, V, ← top, mul_inv_cancel_right, u])⟩

theorem exists_display {z : _ → Pair 𝔖.kind} (l : Spans n G fun s => (z s).lower) (u : Spans n H fun s => (z s).upper)
    {A A' B Y : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ S)} (a : IsUnit A) (a' : IsUnit A') (b : IsUnit B) (y : IsUnit Y)
    (e : H * A.map σ * wt (𝔖.ι₀ S) 𝔖.T = G * B) (e' : H * A'.map σ * wt (𝔖.ι₀ S) 𝔖.T = G.map σ * Y.map σ) :
    ∃ x : 𝔖.Display S, ∀ s, (x.map s).pair = z s := by
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, Y, rfl⟩ := And.intro a (And.intro a' (And.intro b y))
  choose g l i using l
  choose t u j using u
  let v (s : S →ₐ[𝔖.k] 𝔖.k) := 𝔖.toL.comp (GeneralLinearGroup.map (𝔖.map₀ s).toRingHom)
  have w (s) (A) : A.1.map (𝔖.val s) = (v s A).1 := rfl
  have o (s) (A) : v s A • 𝔖.std = 𝔖.std := toL_smul_std _
  let U := GeneralLinearGroup.map (𝔖.step₀ S).φ.toRingHom (A⁻¹ * A')
  have k : ϖ (𝔖.ι₀ S) • (G * Y.1).map σ = G * Y.1 * Legs.slope U.1 (Y⁻¹ * B).1 := by
    have : U.1.map (𝔖.step₁ S).φ = (A⁻¹.1 * A'.1).map σ := by ext1; exact φ_φ _
    simp only [slope, this, Units.val_mul, ← mul_assoc, Units.mul_inv_cancel_right, ← e]
    rw [mul_assoc (H * _), wt_mul_compl, Matrix.map_mul, ← e', mul_smul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc H (A.1.map σ),
      ← Matrix.map_mul, Units.mul_inv_cancel_left]
  have r (s) : (G * Y.1).map (𝔖.val s) = 𝔖.ϖL ^ n • (g s * v s Y).1 := by rw [Matrix.map_mul, i, w, smul_mul_assoc, Units.val_mul]
  have eq (s) : 𝔖.ϖL • (g s * v s Y).1.map 𝔖.σL = (g s * v s Y).1 * (Legs.slope U.1 (Y⁻¹ * B).1).map (𝔖.val s) := by
    rw [← smul_right_inj (pow_ne_zero n 𝔖.ϖL_ne_zero), ← smul_mul_assoc, ← r, ← Matrix.map_mul, ← k]
    ext i j
    have := congr($(r s) i j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, val_σ] at this ⊢
    rw [this, map_mul, map_pow, σL_ϖL, val_ϖ, mul_left_comm]
  have top (s) : t s * v s (.map σ.toRingHom A) * 𝔖.drop = g s * v s B := Units.ext <| by
    rw [← smul_right_inj (pow_ne_zero n 𝔖.ϖL_ne_zero)]
    simp only [Units.val_mul, ← smul_mul_assoc, ← i, ← j, ← w, coe_d, ← map_wt (𝔖.map₀ s), map_val, ← Matrix.map_mul]
    exact congr(($e).map _)
  exact exists_of_bases (g := fun s => g s * v s Y) ⟨U, Y⁻¹ * B⟩ eq r
    (fun s => (top s).trans (show _ = g s * v s Y * v s (Y⁻¹ * B) by rw [mul_assoc, ← map_mul, mul_inv_cancel_left]))
    (fun s => by rw [mul_smul, o, l]) fun s => by rw [mul_smul, o, u]

variable [Algebra.FiniteType 𝔖.k S] [Algebra.FiniteType 𝔖.k T] [IsReduced T] (a : S →ₐ[𝔖.k] T)

theorem matrix_dvd_of_points (r : ∀ f, ∃ t, t ^ 𝔖.F.p ^ c = a f) (w : 𝔖.W₀ S) (d : ∀ s : S →ₐ[𝔖.k] 𝔖.k, Associated (ϖ _ ^ c) (𝔖.map₀ s (w * G.det)))
    (h : ∀ s : S →ₐ[𝔖.k] 𝔖.k, G.map (𝔖.map₀ s) ∣ H.map (𝔖.map₀ s)) : G.map (𝔖.map₀ a) ∣ H.map (𝔖.map₀ a) := by
  have k (z) (h : ∀ s : S →ₐ[𝔖.k] 𝔖.k, ϖ _ ^ c ∣ 𝔖.map₀ s z) : ϖ _ ^ c ∣ 𝔖.map₀ a z := dvd_of_points a r fun s => by
    have := map_dvd (𝔖.point (.id _ _)) (h s); rwa [map_pow, map_ϖ] at this
  obtain ⟨u, e⟩ := k _ fun s => (d s).dvd
  obtain ⟨u, rfl⟩ : IsUnit u := isUnit_iff.2 <| isUnit_of_points fun s : T →ₐ[𝔖.k] 𝔖.k => by
    obtain ⟨v, i⟩ := d (s.comp a)
    replace i := i.trans congr(𝔖.map₀ s $e)
    rw [map_mul, map_pow, map_ϖ] at i
    rw [← res_map₀, ← (isRegular_ϖ.pow c).left i]; exact (v.isUnit.map res).ne_zero
  choose M m using fun i j => k ((w • G.adjugate * H) i j) fun s => by
    obtain ⟨M, e⟩ := h s
    have : (G.adjugate * H).map (𝔖.map₀ s) = 𝔖.map₀ s G.det • M := by
      rw [Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, adjugate_mul]; simp [smul_eq_diagonal_mul]
    rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, map_mul, ← map_apply (f := 𝔖.map₀ s), this]
    simpa [mul_assoc] using (d s).dvd.mul_right (M i j)
  refine ⟨u⁻¹.1 • .of M, Matrix.ext fun i j => (isRegular_ϖ.pow c).left ?_⟩
  have : (G * (w • G.adjugate * H)) i j = w * G.det * H i j := by simp [← mul_assoc, mul_adjugate]
  replace := congr(u⁻¹.1 * 𝔖.map₀ a $this)
  rw [map_mul _ (w * _), e, mul_apply] at this
  simp only [map_sum, map_mul, m] at this
  simpa [mul_apply, Finset.mul_sum, mul_assoc, mul_left_comm] using this.symm

theorem exists_adapted {L'} (l : Spans n G L) (u : Spans n H L') (h : ∀ s, (∃ t, Adapted 𝔖.T (L s) (L' s) t) ∧ (L s).level = 0)
    (r : ∀ f, ∃ t, t ^ 𝔖.F.p ^ (n * 𝔖.N) = a f) (s : T →ₐ[𝔖.k] 𝔖.k) :
    ∃ A B : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ T), s (res A.det) ≠ 0 ∧ s (res B.det) ≠ 0 ∧ H.map (𝔖.map₀ a) * A * wt (𝔖.ι₀ T) 𝔖.T = G.map (𝔖.map₀ a) * B := by
  have top (s : S →ₐ[𝔖.k] 𝔖.k) : ∃ A B : GL (Fin 𝔖.N) (𝔖.W₀ 𝔖.k), H.map (𝔖.map₀ s) * A.1 * wt (𝔖.ι₀ 𝔖.k) 𝔖.T = G.map (𝔖.map₀ s) * B.1 := by
    obtain ⟨⟨g, l, i⟩, t, u, j⟩ := And.intro (l s) (u s)
    obtain ⟨_, a, b⟩ := (h s).1
    obtain ⟨A, rfl⟩ := smul_std_eq.1 (a.trans u.symm)
    obtain ⟨B, e⟩ := smul_std_eq.1 (b.trans l.symm)
    refine ⟨A, B, Matrix.map_injective val_id_injective ?_⟩
    simp only [Matrix.map_mul, map_val, i, j, ← coe_d, ← coe_toL, smul_mul_assoc, ← Units.val_mul, e]
  have d (s : S →ₐ[𝔖.k] 𝔖.k) : Associated (ϖ _ ^ (n * 𝔖.N)) (𝔖.map₀ s G.det) := by
    obtain ⟨g, l, i⟩ := l s
    obtain ⟨u, k, e⟩ := level_eq_zero.1 (l ▸ (h s).2)
    refine ⟨((isUnit_iff (ι := 𝔖.ι₀ 𝔖.k) (x := ⟨u.coeff⟩)).2 (isUnit_iff.1 k :)).unit, val_id_injective ?_⟩
    rw [val_map₀, AlgHom.id_comp, AlgHom.map_det, AlgHom.mapMatrix_apply, i, map_mul, IsUnit.unit_spec, val_id ⟨u.coeff⟩]; simp [e, pow_mul]
  have det (s : S →ₐ[𝔖.k] 𝔖.k) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) : 𝔖.map₀ s G.det = (G.map (𝔖.map₀ s)).det := AlgHom.map_det ..
  have d' (s : S →ₐ[𝔖.k] 𝔖.k) : Associated (ϖ _ ^ (n * 𝔖.N)) (𝔖.map₀ s (ϖ _ ^ 𝔖.T.card * H.det)) := by
    obtain ⟨A, B, e⟩ := top s
    refine ((d s).trans (associated_mul_unit_right _ _ (isUnits_det_units B))).trans (.symm ⟨A.det, ?_⟩)
    simpa [det, wt, mul_rotate (ϖ _ ^ _)] using congrArg Matrix.det e
  obtain ⟨M, m⟩ := matrix_dvd_of_points a r (H := G) _ d' fun s => let ⟨A, B, e⟩ := top s; ⟨A.1 * wt (𝔖.ι₀ 𝔖.k) 𝔖.T * B⁻¹.1, by simp [← mul_assoc, e]⟩
  obtain ⟨N, k⟩ := matrix_dvd_of_points a r (G := G) (H := ϖ (𝔖.ι₀ S) • H) 1 (by simpa using d) fun s =>
    let ⟨A, B, e⟩ := top s; ⟨B.1 * wt (𝔖.ι₀ 𝔖.k) 𝔖.Tᶜ * A⁻¹.1, by
      rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (_ * A.1), wt_mul_compl]; simp [Matrix.map_smul']⟩
  obtain ⟨A, B, e⟩ := top (s.comp a)
  have sur (A : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) : ∃ A' : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _, A'.map (𝔖.map₀ s) = A := ⟨A.map (𝔖.map₀ (Algebra.ofId ..)), by ext; simp⟩
  obtain ⟨⟨A', i⟩, B', j⟩ := And.intro (sur A) (sur B)
  let X := mix 𝔖.T A' (M * B')
  let Y := mix 𝔖.T (N * A') B'
  have x : H.map (𝔖.map₀ a) * X = mix 𝔖.T (H.map (𝔖.map₀ a) * A') (G.map (𝔖.map₀ a) * B') := by rw [mul_mix, m, mul_assoc]
  have y : G.map (𝔖.map₀ a) * Y = mix 𝔖.T ((ϖ (𝔖.ι₀ S) • H).map (𝔖.map₀ a) * A') (G.map (𝔖.map₀ a) * B') := by rw [mul_mix, k, mul_assoc]
  have key : H.map (𝔖.map₀ a) * X * wt (𝔖.ι₀ T) 𝔖.T = G.map (𝔖.map₀ a) * Y := by
    rw [x, y]; ext1 i j; by_cases z : j ∈ 𝔖.T <;> simp [mix, z, wt, Matrix.map_smul', mul_comm]
  have two (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _) : (G.map (𝔖.map₀ a)).map (𝔖.map₀ s) = G.map (𝔖.map₀ (s.comp a)) := rfl
  have ne {G X : Matrix (Fin 𝔖.N) (Fin 𝔖.N) _} {A : GL (Fin 𝔖.N) _} (z : 𝔖.map₀ (s.comp a) G.det ≠ 0) (e : G.map (𝔖.map₀ (s.comp a)) * A.1 = (G.map (𝔖.map₀ a) * X).map (𝔖.map₀ s)) :
      s (res X.det) ≠ 0 := by
    replace e := congrArg Matrix.det e
    simp only [Matrix.map_mul, det_mul, two, ← det, mul_right_inj' z] at e
    rw [← res_map₀, AlgHom.map_det, AlgHom.mapMatrix_apply, ← e]; exact ((isUnits_det_units A).map res).ne_zero
  have v : H.map (𝔖.map₀ (s.comp a)) * A.1 = (H.map (𝔖.map₀ a) * X).map (𝔖.map₀ s) := by
    rw [x, map_mix, Matrix.map_mul, Matrix.map_mul, two, two, i, j, ← e]; ext1 i j; by_cases z : j ∈ 𝔖.T <;> simp [mix, z, wt]
  exact ⟨X, Y, ne (right_ne_zero_of_mul (map_mul (𝔖.map₀ (s.comp a)) .. ▸ (d' _).ne_zero_iff.1 (isRegular_ϖ.pow _).ne_zero)) v,
    ne (A := B) ((d _).ne_zero_iff.1 (isRegular_ϖ.pow _).ne_zero) (by rw [← key, Matrix.map_mul, ← v, map_wt, e]), key⟩

end ArthurParameters.Ambient.Setup
