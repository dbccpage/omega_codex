import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Newton
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Gal.Framed Filter 
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n t : ℕ} {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

structure App (S T : F.Lev) (r : F.G → Mat n A) (φ : A →+* R) (ρ : F.G → Mat n R) (π : A) (x : F.G → Mat n A)
    (j : S.primes → Mat n A) (η : ↥(T.primes \ S.primes) → Fin (n + 1) → A) : Prop where
  sm : IsLocallyConstantOfLevel T.set fun g => x g - r g
  mul : ∀ g h, DividesMatrix π (x g * x h - x (g * h))
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, DividesMatrix π (x g * j v - j v * r g)
  chart : ∀ w : ↥(T.primes \ S.primes), DividesMatrix π (x (tau w.1) - 1 - ∑ a, η w a • (x (frob w.1) - 1) ^ a.1)
  x_red : ∀ g, φ.mapMatrix (x g) = ρ g
  unit : ∀ v, IsUnit (φ.mapMatrix (j v))
  η_red : ∀ w a, φ (η w a) = 0

local macro "expand" : tactic =>
  `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul]; module))

variable {S T : F.Lev} {r : F.G →* Mat n A} {ρ : F.G → Mat n R} {π s : A} {x : F.G → Mat n A} {j : S.primes → Mat n A}
  {η : ↥(T.primes \ S.primes) → Fin (n + 1) → A} {φ : A →+* R}

theorem App.isObs (H : App S T r φ ρ π x j η) (ψ : Mat n A →+* Mat n A')
    (sr : IsLocallyConstantOfLevel T.set fun g => ψ (r g)) {θ : Mat n A' → Mat n R} (hθ : ∀ y, θ (ψ (π • y)) = φ.mapMatrix y)
    (J : S.primes → Mat n R) (hJ : ∀ v, φ.mapMatrix (j v) * J v = 1)
    (cJ : ∀ v : S.primes, ∀ g ∈ Dec v.1, φ.mapMatrix (r g) * J v = J v * ρ g)
    (comm : ∀ w ∈ T.primes \ S.primes, tau w * frob w = frob w * tau w) :
    IsHochschildObstruction S T ρ (fun g h => θ (ψ (x g * x h - x (g * h))))
      (fun v g => θ (ψ (x g * j v - j v * r g)) * J v)
      fun w => θ (ψ (x (tau w.1) - 1 - ∑ a, η w a • (x (frob w.1) - 1) ^ a.1)) := by
  have sx : IsLocallyConstantOfLevel T.set fun g => ψ (x g) := (H.sm.comp₂ sr fun a b => ψ a + b).congr fun g => by simp
  have cancel : ∀ y y', π • y = π • y' → φ.mapMatrix y = φ.mapMatrix y' := fun (y y' : Mat n A) h => by rw [← hθ, h, hθ]
  have hx := H.x_red
  choose f hf using H.mul
  refine ⟨?_, fun v => ?_, fun g h l => ?_, fun v g hg h hh => ?_, fun w => ?_⟩
  · simp only [map_sub, map_mul]
    exact (sx.fst.comp₂ sx.snd (· * ·)).comp₂ (sx.mul T.isLevel.stable) fun a b => θ (a - b)
  · simp only [map_sub, map_mul]
    exact sx.comp₂ sr fun a b => θ (a * ψ (j v) - ψ (j v) * b) * J v
  · simp only [hf, hθ]
    simpa only [map_add, map_mul, hx] using cancel (f (g * h) l + f g h * x l) (x g * f h l + f g (h * l))
      (by linear_combination (norm := expand) x g * hf h l + hf g (h * l) - hf (g * h) l - hf g h * x l)
  · obtain ⟨a, ha⟩ := H.frame v g hg
    obtain ⟨b, hb⟩ := H.frame v h hh
    obtain ⟨c, hc⟩ := H.frame v _ (mul_mem hg hh)
    simp only [hf, ha, hb, hc, hθ]
    rw [map_mul] at hc
    have := cancel (f g h * j v) (x g * b - c + a * r h)
      (by linear_combination (norm := expand) x g * hb - hc + ha * r h - hf g h * j v)
    simpa only [map_add, map_sub, map_mul, hx, add_mul, sub_mul, mul_assoc, hJ, mul_one, cJ v h hh] using congrArg (· * J v) this
  · obtain ⟨e, he⟩ := H.chart w
    simp only [hf, he, hθ]
    have c : Commute (∑ a, η w a • (x (frob w.1) - 1) ^ a.1) (x (frob w.1)) :=
      .sum_left _ _ _ fun a _ => (((Commute.refl _).sub_left (.one_left _)).pow_left _).smul_left _
    have h1 := hf (tau w.1) (frob w.1)
    rw [comm _ w.2] at h1
    simpa only [map_sub, map_mul, hx] using cancel (f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1))
      (e * x (frob w.1) - x (frob w.1) * e)
      (by linear_combination (norm := expand) he * x (frob w.1) - x (frob w.1) * he - h1 + hf (frob w.1) (tau w.1) + c.eq)

theorem App.step (H : App S T r φ ρ (t * π) x j η) (surj : Function.Surjective φ) (ker : ∀ a, φ a = 0 → s ∣ a)
    (π0 : φ π = 0) (ψ : A →+* A') (sr : IsLocallyConstantOfLevel T.set fun g => ψ.mapMatrix (r g))
    (hψ : ∀ a, ψ (t * π * a) = 0 → φ a = 0)
    (comm : ∀ w ∈ T.primes \ S.primes, tau w * frob w = frob w * tau w) (solv : Solv S T ρ t) :
    ∃ (x' : F.G → Mat n A) (j' : S.primes → Mat n A) (η' : _ → _ → A), App S T r φ ρ (s * π) (fun g => x g - π • x' g) (fun v => j v - π • j' v) fun w a => η w a + π * η' w a := by
  have η0 := H.η_red
  have hx := H.x_red
  obtain ⟨θ, hθ⟩ : ∃ θ : Mat n A' → Mat n R, ∀ y, θ (ψ.mapMatrix ((t * π) • y)) = φ.mapMatrix y := by
    have : Function.FactorsThrough φ fun a => ψ (t * π * a) := fun a b (h : ψ _ = ψ _) => by
      rw [← sub_eq_zero, ← map_sub] at h ⊢; exact hψ _ (by rwa [mul_sub])
    exact ⟨(·.map (Function.extend (fun a => ψ (t * π * a)) φ 0)), fun y => Matrix.ext fun i l => this.extend_apply 0 (y i l)⟩
  choose J hJ using H.unit
  have cJ : ∀ v : S.primes, ∀ g ∈ Dec v.1, SemiconjBy (J v).1 (φ.mapMatrix (r g)) (ρ g) := fun v g hg => by
    have := (H.frame v g hg).red (φ := φ) (by simp [π0])
    rwa [map_mul, map_mul, hx, ← hJ, eq_comm] at this
  obtain ⟨k, sk, h1, h2, h3⟩ := solv _ _ _ (H.isObs _ sr hθ (fun v => (J v)⁻¹.1) (fun v => by rw [← hJ, Units.mul_inv])
    (fun v g hg => (cJ v g hg).units_inv_symm_left.eq.symm) comm)
  choose m h2 using h2
  choose d h3 using h3
  choose σ hσ using surj
  obtain ⟨L, hL⟩ : ∃ L : Mat n R → Mat n A, ∀ y, φ.mapMatrix (L y) = y := ⟨(·.map σ), fun y => Matrix.ext fun _ _ => hσ _⟩
  have fin : ∀ {y} (z : Mat n A), y = π • z → φ.mapMatrix z = 0 → DividesMatrix (s * π) y := fun z e h => by
    obtain ⟨z, rfl⟩ : DividesMatrix s z := dividesMatrix_iff.2 fun i l => ker _ (congrFun₂ h i l)
    exact ⟨z, by rw [e, smul_smul, mul_comm]⟩
  refine ⟨fun g => L (k g), fun v => L (m v) * j v, fun w a => σ (d w a),
    (H.sm.comp₂ sk fun a b => a - π • L b).congr fun g => sub_right_comm .., fun g h => ?_, fun v g hg => ?_, fun w => ?_,
    fun g => by rw [map_sub, red_smul, π0, zero_smul, sub_zero, hx], fun v => by rw [map_sub, red_smul, π0, zero_smul, sub_zero]; exact H.unit v,
    fun w a => by simp [η0, π0]⟩
  · obtain ⟨f, hf⟩ := H.mul g h
    have := h1 g h
    simp only [hf, hθ] at this
    refine fin (t • f - (x g * L (k h) - L (k (g * h)) + L (k g) * x h) + π • (L (k g) * L (k h)))
      (by linear_combination (norm := expand) hf) ?_
    simp only [map_add, map_sub, map_mul, map_nsmul, red_smul, π0, zero_smul, hL, hx, this, sub_self, add_zero]
  · obtain ⟨u, hu⟩ := H.frame v g hg
    have := congrArg (· * (J v).1) (h2 v g hg)
    simp only [hu, hθ, smul_mul_assoc, add_mul, sub_mul, mul_assoc, Units.inv_mul, mul_one, ← (cJ v g hg).eq] at this
    refine fin (t • u - (L (k g) * j v + (x g * (L (m v) * j v) - L (m v) * (j v * r g))) + π • (L (k g) * L (m v) * j v))
      (by linear_combination (norm := expand) hu) ?_
    simp only [map_add, map_sub, map_mul, map_nsmul, red_smul, π0, zero_smul, hL, hx, this, ← hJ, sub_self, add_zero]
  · obtain ⟨e, he⟩ := H.chart w
    have := h3 w
    simp only [he, hθ] at this
    choose z hz using pow_sub_smul π (x (frob w.1) - 1) (L (k (frob w.1)))
    refine fin (t • e - (L (k (tau w.1)) + ∑ a, (σ (d w a) • (x (frob w.1) - 1) ^ a.1 + (η w a + π * σ (d w a)) • z a))) ?_ ?_
    · have : ∀ a, (η w a + π * σ (d w a)) • (x (frob w.1) - π • L (k (frob w.1)) - 1) ^ a.1 = η w a • (x (frob w.1) - 1) ^ a.1 +
          π • (σ (d w a) • (x (frob w.1) - 1) ^ a.1 + (η w a + π * σ (d w a)) • z a) := fun a => by
        rw [sub_right_comm, hz]; module
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      linear_combination (norm := module) he
    · simp only [map_add, map_sub, map_mul, map_nsmul, map_sum, map_pow, map_one, red_smul, π0, η0, zero_mul, zero_smul, hL, hσ,
        hx, this, sub_self, add_zero]

theorem exists_limit {α β γ : Type} (ι : A →+* A') [IsPrecomplete (Ideal.span {(p : A')}) A']
    (P : ℕ → (α → Mat n A) → (β → Mat n A) → (γ → Fin (n + 1) → A) → Prop) (h0 : ∃ x j η, P 0 x j η)
    (st : ∀ m x j η, P m x j η → ∃ (x' : α → Mat n A) (j' : β → Mat n A) (η' : γ → _ → A),
      P (m + 1) (fun g => x g - ((p : A) ^ m * s) • x' g) (fun v => j v - ((p : A) ^ m * s) • j' v) fun w a => η w a + (p : A) ^ m * s * η' w a) :
    ∃ (x' : α → Mat n A') (j' : β → Mat n A') (η' : γ → _ → A'), ∀ m, ∃ x j η, P m x j η ∧ (∀ g, DividesMatrix ((p : A') ^ m) (x' g - ι.mapMatrix (x g))) ∧
      (∀ v, DividesMatrix ((p : A') ^ m) (j' v - ι.mapMatrix (j v))) ∧ ∀ w a, (p : A') ^ m ∣ η' w a - ι (η w a) := by
  have lim (f : ℕ → A) (h : ∀ m, (p : A) ^ m ∣ f (m + 1) - f m) : ∃ L, ∀ m, (p : A') ^ m ∣ L - ι (f m) := by
    have := CA.exists_lim' (Ideal.span {(p : A')}) fun m => ι (f m)
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
    exact this fun m => by simpa using map_dvd ι (h m)
  obtain ⟨x, j, η, h⟩ := h0
  choose! a b c st using st
  let z (m : ℕ) : (α → Mat n A) × (β → Mat n A) × (γ → Fin (n + 1) → A) := m.rec (x, j, η) fun m z =>
    (fun g => z.1 g - ((p : A) ^ m * s) • a m z.1 z.2.1 z.2.2 g, fun v => z.2.1 v - ((p : A) ^ m * s) • b m z.1 z.2.1 z.2.2 v,
      fun w i => z.2.2 w i + (p : A) ^ m * s * c m z.1 z.2.1 z.2.2 w i)
  have k (m : ℕ) (u v : A) : (p : A) ^ m ∣ u - (p : A) ^ m * s * v - u ∧ (p : A) ^ m ∣ u + (p : A) ^ m * s * v - u := by simp [mul_assoc]
  choose x' hx using fun g i l => lim (fun m => (z m).1 g i l) fun m => (k m _ _).1
  choose j' hj using fun g i l => lim (fun m => (z m).2.1 g i l) fun m => (k m _ _).1
  choose η' hη using fun g i => lim (fun m => (z m).2.2 g i) fun m => (k m _ _).2
  refine ⟨x', j', η', fun m => ⟨(z m).1, (z m).2.1, (z m).2.2, ?_, fun g => dividesMatrix_iff.2 fun i l => hx g i l m, fun g => dividesMatrix_iff.2 fun i l => hj g i l m, fun w i => hη w i m⟩⟩
  induction m with
  | zero => exact h
  | succ m ih => exact st _ _ _ _ ih

end ArtinAllFields.EF.MC.FlagPathCongruence
