import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Basic

noncomputable section

namespace ArthurParameters.Ambient.Hasse

open RamanujanBound Matrix Legs Setup RamanujanBound.Witt

theorem exists_mul_wt {F : Local} {R : Type} [CommRing R] [PerfectRing R F.p] {ι : F.𝔽 →+* R} {N : ℕ} {T : Finset (Fin N)}
    {G : Matrix (Fin N) (Fin N) (Witt ι)} (h : ∀ i, ∀ j ∈ T, res (G i j) = 0) : ∃ G' : Matrix _ _ _, G' * wt ι T = G := by
  choose! H e using fun i j m => dvd_iff.2 (h i j m)
  exact ⟨.of fun i j => if j ∈ T then H i j else G i j, by ext1 i j; by_cases m : j ∈ T <;> simp [wt, m, e i j, mul_comm]⟩

abbrev Mat (N : ℕ) (S : Type) := Matrix (Fin N) (Fin N) S

variable {𝔖 : Setup} {S : Type} [CommRing S] [Algebra 𝔖.k S] (x : 𝔖.Display S) {X : Mat 𝔖.N (𝔖.W₀ S)}

theorem turn_succ {𝔖 : Legs} [Algebra 𝔖.k S] (x : 𝔖.Window S) (b M) : x.turn (b + 1) M = (x.turn b M).map (frob (𝔖.ι₀ S) 𝔖.F.f) * x.back :=
  Function.iterate_succ_apply' ..

theorem turn_map {S' : Type} [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (x : 𝔖.Window S) (b) :
    (x.map a).turn b (x.map a).back = (x.turn b x.back).map a := by
  have : (x.map a).back = x.back.map a := by
    simp only [Window.back, Matrix.map_mul]
    exact congrArg₂ _ (congrArg₂ _ (Matrix.ext fun i j => (map_pow a _ _).symm) (by simp [wt, apply_ite res, apply_ite a])) rfl
  induction b with
  | zero => exact this
  | succ b ih => rw [turn_succ, turn_succ, ih, this, Matrix.map_mul]; congr 1; ext; simp

def back : Mat 𝔖.N (𝔖.W₀ S) := (x.U⁻¹).1.map (𝔖.step₁ S).φ * wt (𝔖.ι₀ S) 𝔖.T * (x.V⁻¹).1

theorem back_slope : back x * Legs.slope x.U.1 x.V.1 = ϖ (𝔖.ι₀ S) • wt (𝔖.ι₀ S) 𝔖.T := by
  simp only [back, Legs.slope, mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (wt (𝔖.ι₀ S) 𝔖.T), wt_mul_compl, smul_one_mul, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, Units.inv_mul]; simp

theorem det_slope (U : GL (Fin 𝔖.N) (𝔖.W₁ S)) (V : GL (Fin 𝔖.N) (𝔖.W₀ S)) : Associated (ϖ (𝔖.ι₀ S) ^ 𝔖.N) (Legs.slope U.1 V.1).det := by
  have e := congr($(wt_mul_compl (ι := 𝔖.ι₀ S) (T := 𝔖.T)).det)
  rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at e
  convert associated_mul_unit_right _ _ ((isUnits_det_units V).mul ((isUnits_det_units U).map (𝔖.step₁ S).φ)) using 1
  simp only [Legs.slope, det_mul, ← e, AlgHom.map_det, AlgHom.mapMatrix_apply]; ring

def divided (X : Mat 𝔖.N (𝔖.W₀ S)) : Mat 𝔖.N (𝔖.W₀ S) := .of fun i j => if j ∈ 𝔖.T then (𝔖.step₁ S).φ ((𝔖.step₀ S).δ (X i j)) else σ (X i j)

def dividedMulBack (X : Mat 𝔖.N (𝔖.W₀ S)) : Mat 𝔖.N (𝔖.W₀ S) := divided X * back x

def Stable (X : Mat 𝔖.N (𝔖.W₀ S)) : Prop := ∀ b i, ∀ j ∈ 𝔖.T, x.window.turn b (X.map res) i j = 0

theorem turn_mul (b) (A : Mat 𝔖.N S) : ∃ A' : Mat 𝔖.N S, (∀ i j, A i j = 0 → A' i j = 0) ∧ ∀ M, x.window.turn b (A * M) = A' * x.window.turn b M := by
  induction b with
  | zero => exact ⟨A, fun _ _ => id, fun _ => rfl⟩
  | succ b ih =>
    obtain ⟨A', z, e⟩ := ih
    exact ⟨A'.map (frob (𝔖.ι₀ S) 𝔖.F.f), fun i j h => by simp [z i j h], fun M => by simp only [turn_succ, e, Matrix.map_mul, mul_assoc]⟩

theorem turn_add (b) (M M' : Mat 𝔖.N S) : x.window.turn b (M + M') = x.window.turn b M + x.window.turn b M' := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [turn_succ, ih, Matrix.map_add _ (map_add _), add_mul]

theorem stable_ϖ (X : Mat 𝔖.N (𝔖.W₀ S)) : Stable x (ϖ (𝔖.ι₀ S) • X) := fun b i j _ => by
  rw [show (ϖ (𝔖.ι₀ S) • X).map res = 0 by ext; simp]; simpa using congr($(turn_add x b 0 0) i j)

variable {x}

theorem Stable.next (h : Stable x X) (z : x.window.IsBasic) : Stable x (dividedMulBack x X) := fun b i j m => by
  obtain ⟨A, k, e⟩ := turn_mul x b ((divided X).map res - (X.map res).map (frob (𝔖.ι₀ S) 𝔖.F.f))
  rw [dividedMulBack, Matrix.map_mul, ← sub_add_cancel ((divided X).map res) ((X.map res).map (frob (𝔖.ι₀ S) 𝔖.F.f)), add_mul, turn_add, e]
  rw [Matrix.add_apply, mul_apply]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => ?_) (h (b + 1) i j m)).trans (add_zero 0)
  by_cases c : a ∈ 𝔖.T
  exacts [mul_eq_zero_of_right _ (z b a c j m), mul_eq_zero_of_left (k i a (by simp [divided, c, 𝔖.F.q_eq])) _]

theorem Stable.slope (h : Stable x X) : dividedMulBack x X * Legs.slope x.U.1 x.V.1 = ϖ (𝔖.ι₀ S) • X.map σ := by
  rw [dividedMulBack, mul_assoc, back_slope, mul_smul_comm]; congr 1; ext1 i j
  by_cases e : j ∈ 𝔖.T <;> simp [wt, divided, e]
  rw [← φ_φ, ← (𝔖.step₀ S).ϖ_mul_δ (x := X i j) (h 0 i j e), map_mul, map_ϖ, mul_comm]

end ArthurParameters.Ambient.Hasse
