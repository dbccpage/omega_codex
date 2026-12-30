import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.HochschildObstruction
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n t : ℕ} {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

def DividesMatrix (π : A) (y : Mat n A) : Prop := ∃ z, y = π • z

theorem dividesMatrix_iff {π : A} {y : Mat n A} : DividesMatrix π y ↔ ∀ i l, π ∣ y i l :=
  ⟨by rintro ⟨z, rfl⟩ i l; exact ⟨_, rfl⟩, fun h => by choose z h using h; exact ⟨.of z, Matrix.ext h⟩⟩

theorem pow_sub_smul (π : A) (y k : Mat n A) (a : ℕ) : ∃ z, (y - π • k) ^ a = y ^ a + π • z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨z, h⟩ := ih
    refine ⟨z * (y - π • k) - y ^ a * k, ?_⟩
    simp only [pow_succ, h, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm]; module

structure Approx (S T : F.Lev) (r : F.G → Mat n A) (j₀ : F.Prime → Mat n A) (δ π : A) (x : F.G → Mat n A)
    (j : S.primes → Mat n A) (η : ↥(T.primes \ S.primes) → Fin (n + 1) → A) : Prop where
  sm : IsLocallyConstantOfLevel T.set fun g => x g - r g
  mul : ∀ g h, DividesMatrix π (x g * x h - x (g * h))
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, DividesMatrix π (x g * j v - j v * r g)
  chart : ∀ w : ↥(T.primes \ S.primes), DividesMatrix π (x (tau w.1) - 1 - ∑ a, η w a • (x (frob w.1) - 1) ^ a.1)
  x_near : ∀ g, DividesMatrix δ (x g - r g)
  j_near : ∀ v, DividesMatrix δ (j v - j₀ v)
  η_near : ∀ w a, δ ∣ η w a

local macro "expand" : tactic =>
  `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul]; module))

variable {S T : F.Lev} {r : F.G →* Mat n A} {j₀ : F.Prime → Mat n A} {δ π s : A} {x : F.G → Mat n A} {j : S.primes → Mat n A}
  {η : ↥(T.primes \ S.primes) → Fin (n + 1) → A} {φ : A →+* R}

theorem red_smul (φ : A →+* R) (a : A) (y : Mat n A) : φ.mapMatrix (a • y) = φ a • φ.mapMatrix y := by ext; simp

theorem DividesMatrix.red {y y' : Mat n A} (h : DividesMatrix δ (y - y')) (hδ : φ δ = 0) : φ.mapMatrix y = φ.mapMatrix y' := by
  obtain ⟨z, h⟩ := h
  rw [← sub_eq_zero, ← map_sub, h, red_smul, hδ, zero_smul]

theorem DividesMatrix.idem {a : A} {m : ℕ} {y : Mat n A} (h : DividesMatrix a (y - 1)) (h' : DividesMatrix (a ^ m) (y * y - y)) : DividesMatrix (a ^ m) (y - 1) := by
  obtain ⟨z, h⟩ := h
  let φ := Ideal.Quotient.mk (Ideal.span {a ^ m})
  have h0 : φ (a ^ m) = 0 := Ideal.Quotient.mk_singleton_self _
  have i : IsIdempotentElem (φ.mapMatrix y) := (map_mul _ _ _).symm.trans (h'.red h0)
  have nil : IsNilpotent (φ.mapMatrix (y - 1)) := ⟨m, by rw [← map_pow, h, _root_.smul_pow, red_smul, h0, zero_smul]⟩
  have : φ.mapMatrix (y - 1) = 0 := by
    rw [map_sub, map_one, ← neg_sub] at nil ⊢
    rw [i.one_sub.eq_zero_of_isNilpotent (isNilpotent_neg_iff.1 nil), neg_zero]
  exact dividesMatrix_iff.2 fun i l => (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this i l)

theorem DividesMatrix.of_dvd {y : Mat n A} (h : DividesMatrix π y) (d : δ ∣ π) : DividesMatrix δ y := dividesMatrix_iff.2 fun i l => d.trans (dividesMatrix_iff.1 h i l)

theorem Approx.isObs (H : Approx S T r j₀ δ π x j η) (hδ : φ δ = 0) (ψ : Mat n A →+* Mat n A')
    (sr : IsLocallyConstantOfLevel T.set fun g => ψ (r g)) {θ : Mat n A' → Mat n R} (hθ : ∀ y, θ (ψ (π • y)) = φ.mapMatrix y)
    (J : S.primes → Mat n R) (hJ : ∀ v, φ.mapMatrix (j v) * J v = 1)
    (cJ : ∀ v : S.primes, ∀ g ∈ Dec v.1, φ.mapMatrix (r g) * J v = J v * φ.mapMatrix (r g))
    (comm : ∀ w ∈ T.primes \ S.primes, tau w * frob w = frob w * tau w) :
    IsHochschildObstruction S T (fun g => φ.mapMatrix (r g)) (fun g h => θ (ψ (x g * x h - x (g * h))))
      (fun v g => θ (ψ (x g * j v - j v * r g)) * J v)
      fun w => θ (ψ (x (tau w.1) - 1 - ∑ a, η w a • (x (frob w.1) - 1) ^ a.1)) := by
  have sx : IsLocallyConstantOfLevel T.set fun g => ψ (x g) := (H.sm.comp₂ sr fun a b => ψ a + b).congr fun g => by simp
  have cancel : ∀ y y', π • y = π • y' → φ.mapMatrix y = φ.mapMatrix y' := fun (y y' : Mat n A) h => by rw [← hθ, h, hθ]
  have hx := fun g => (H.x_near g).red hδ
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

theorem Approx.step (H : Approx S T r j₀ δ (t * π) x j η) (surj : Function.Surjective φ) (ker : ∀ a, φ a = 0 → s ∣ a)
    (hδ : φ δ = 0) (hπ : δ ∣ π) (ψ : A →+* A') (sr : IsLocallyConstantOfLevel T.set fun g => ψ.mapMatrix (r g))
    (hψ : ∀ a, ψ (t * π * a) = 0 → φ a = 0) (hj : ∀ v ∈ S.primes, IsUnit (j₀ v))
    (comm : ∀ w ∈ T.primes \ S.primes, tau w * frob w = frob w * tau w) (solv : Solv S T (fun g => φ.mapMatrix (r g)) t) :
    ∃ x j η, Approx S T r j₀ δ (s * π) x j η := by
  have π0 : φ π = 0 := zero_dvd_iff.1 (hδ ▸ map_dvd φ hπ)
  have η0 : ∀ w a, φ (η w a) = 0 := fun w a => zero_dvd_iff.1 (hδ ▸ map_dvd φ (H.η_near w a))
  have hx := fun g => (H.x_near g).red hδ
  obtain ⟨θ, hθ⟩ : ∃ θ : Mat n A' → Mat n R, ∀ y, θ (ψ.mapMatrix ((t * π) • y)) = φ.mapMatrix y := by
    have : Function.FactorsThrough φ fun a => ψ (t * π * a) := fun a b (h : ψ _ = ψ _) => by
      rw [← sub_eq_zero, ← map_sub] at h ⊢; exact hψ _ (by rwa [mul_sub])
    exact ⟨(·.map (Function.extend (fun a => ψ (t * π * a)) φ 0)), fun y => Matrix.ext fun i l => this.extend_apply 0 (y i l)⟩
  have unit : ∀ v, IsUnit (φ.mapMatrix (j v)) := fun v => (H.j_near v).red hδ ▸ (hj v v.2).map _
  choose J hJ using unit
  have cJ : ∀ v : S.primes, ∀ g ∈ Dec v.1, Commute (φ.mapMatrix (r g)) (J v) := fun v g hg => by
    have := (H.frame v g hg).red (φ := φ) (by simp [π0])
    rwa [map_mul, map_mul, hx, ← hJ] at this
  obtain ⟨k, sk, h1, h2, h3⟩ := solv _ _ _ (H.isObs hδ _ sr hθ (fun v => (J v)⁻¹.1) (fun v => by rw [← hJ, Units.mul_inv])
    (fun v g hg => (cJ v g hg).units_inv_right) comm)
  choose m h2 using h2
  choose d h3 using h3
  choose σ hσ using surj
  obtain ⟨L, hL⟩ : ∃ L : Mat n R → Mat n A, ∀ y, φ.mapMatrix (L y) = y := ⟨(·.map σ), fun y => Matrix.ext fun _ _ => hσ _⟩
  have fin : ∀ {y} (z : Mat n A), y = π • z → φ.mapMatrix z = 0 → DividesMatrix (s * π) y := fun z e h => by
    obtain ⟨z, rfl⟩ : DividesMatrix s z := dividesMatrix_iff.2 fun i l => ker _ (congrFun₂ h i l)
    exact ⟨z, by rw [e, smul_smul, mul_comm]⟩
  have near : ∀ {y y'} (z : Mat n A), DividesMatrix δ (y - y') → DividesMatrix δ (y - π • z - y') := fun z ⟨a, h⟩ => by
    obtain ⟨b, rfl⟩ := hπ
    exact ⟨a - b • z, by linear_combination (norm := module) h⟩
  refine ⟨fun g => x g - π • L (k g), fun v => j v - π • (L (m v) * j v), fun w a => η w a + π * σ (d w a),
    (H.sm.comp₂ sk fun a b => a - π • L b).congr fun g => sub_right_comm .., fun g h => ?_, fun v g hg => ?_, fun w => ?_,
    fun g => near _ (H.x_near g), fun v => near _ (H.j_near v), fun w a => (H.η_near w a).add (hπ.mul_right _)⟩
  · obtain ⟨f, hf⟩ := H.mul g h
    have := h1 g h
    simp only [hf, hθ] at this
    refine fin (t • f - (x g * L (k h) - L (k (g * h)) + L (k g) * x h) + π • (L (k g) * L (k h)))
      (by linear_combination (norm := expand) hf) ?_
    simp only [map_add, map_sub, map_mul, map_nsmul, red_smul, π0, zero_smul, hL, hx, this, sub_self, add_zero]
  · obtain ⟨u, hu⟩ := H.frame v g hg
    have := congrArg (· * (J v).1) (h2 v g hg)
    simp only [hu, hθ, smul_mul_assoc, add_mul, sub_mul, mul_assoc, Units.inv_mul, mul_one, (cJ v g hg).eq] at this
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

end ArtinAllFields.Gal.Framed
