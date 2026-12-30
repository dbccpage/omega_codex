import Gln.GaussianModel.AllRanks.Chain.Linear
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

noncomputable section

namespace Grand

open NumberField 𝔸 Filter
open Matrix hiding vec

variable {n j j' : ℕ} {N : Window}

namespace Chain.Frames

theorem map_cast {k l : ℕ} {R S : Type} [Ring R] [Ring S] (A : Matrix (Fin k) (Fin l) ℤ) (f : R →+* S) : (A.map (Int.cast : ℤ → R)).map f = A.map Int.cast := by
  ext; simp

theorem cast_mul {R : Type} [Ring R] (A B : Matrix (Fin j) (Fin j) ℤ) : (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

variable [HasField n] {a : Fld n} {A : Matrix (Fin n) (Fin n) ℤ}

theorem exists_action {g : Matrix (Fin n) (Fin j) ℝ} (inj : g.mulVec.Injective) (h : ∀ a, ∃ R : Matrix (Fin j) (Fin j) ℚ, g * R.map (algebraMap ℚ ℝ) = multIn n ℝ a * g) :
    ∃ ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ, ∀ a R, ρ a = R ↔ g * R.map (algebraMap ℚ ℝ) = multIn n ℝ a * g := by
  choose ρ r using h
  have uniq (a R) : ρ a = R ↔ g * R.map (algebraMap ℚ ℝ) = multIn n ℝ a * g := ⟨fun e => e ▸ r a, fun e =>
    map_injective (algebraMap ℚ ℝ).injective (ext_iff_mulVec.2 fun v => inj (by rw [mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ v) ((r a).trans e.symm)))⟩
  have one : ρ 1 = 1 := by rw [uniq, Matrix.map_one _ (map_zero _) (map_one _), map_one, Matrix.mul_one, Matrix.one_mul]
  have mul (a b) : ρ (a * b) = ρ a * ρ b := by rw [uniq, Matrix.map_mul, map_mul, ← Matrix.mul_assoc, r, Matrix.mul_assoc, r, Matrix.mul_assoc]
  have add (a b) : ρ (a + b) = ρ a + ρ b := by rw [uniq, Matrix.map_add _ (map_add _), map_add, Matrix.mul_add, Matrix.add_mul, r, r]
  exact ⟨(RingHom.mk' ⟨⟨ρ, one⟩, mul⟩ add).toRatAlgHom, uniq⟩

theorem multIn_of_cast (e : A.map (Int.cast : ℤ → ℚ) = mult n a) (R : Type) [CommRing R] [Algebra ℚ R] : multIn n R a = A.map Int.cast := by
  rw [multIn_eq, ← e, map_cast]

theorem isIntegral_of_cast (e : A.map (Int.cast : ℤ → ℚ) = mult n a) : IsIntegral ℤ a := by
  refine (isIntegral_algHom_iff ((mult n).restrictScalars ℤ) (mult_injective n)).1 ?_
  rw [AlgHom.restrictScalars_apply, ← e]
  convert! A.isIntegral.map (Algebra.ofId ℤ ℚ).mapMatrix

theorem exists_cast (a : Fld n) : ∃ D : ℚ, D ≠ 0 ∧ ∃ A : Matrix (Fin n) (Fin n) ℤ, A.map (Int.cast : ℤ → ℚ) = mult n (D • a) := by
  obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_isIntegral a)).exists
  choose A e using latticeDenominator_mult i
  refine ⟨latticeDenominator n * D, by simp [z, latticeDenominator_ne_zero], .of A, Matrix.ext fun i j => (e i j).trans ?_⟩
  rw [mul_smul, map_smul, Rat.smul_def, Rat.cast_natCast]; rfl

end Chain.Frames

open Chain.Frames

variable [HasField n] {ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ} {w : InfinitePlace (Fld n)}

theorem BlurredBall.IsLinear.flow {b : BlurredBall n j} (h : b.IsLinear ρ w) (r) : (b.flow r).IsLinear ρ w :=
  ⟨⟨h.g_mul, fun a => by simp only [BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, h.q_eq]; exact smul_comm ..,
    fun a => by simp only [BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, h.q'_eq]; exact smul_comm ..⟩, h.fin_eq⟩

theorem BlurredBall.IsLinear.exists_int {b : BlurredBall n j} (h : b.IsLinear ρ w) {a} {A : Matrix (Fin n) (Fin n) ℤ} (e : A.map (Int.cast : ℤ → ℚ) = mult n a) :
    ∃ R : Matrix (Fin j) (Fin j) ℤ, R.map (Int.cast : ℤ → ℚ) = ρ a ∧ b.gf * R.map (Int.cast : ℤ → Zhat) = A.map (Int.cast : ℤ → Zhat) * b.gf := by
  have ex (i) : ∃ m : Fin j → ℤ, ρ a *ᵥ Pi.single i 1 = fun k => 1 * (m k : ℚ) := b.fin_mem_lattice.1 <| by
    rw [h.fin_eq, multIn_of_cast e]
    exact mulVec_mem_of_integral (fun _ _ => intCast_mem _ _) (b.fin_mem_lattice.2 ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩)
  choose R k using ex
  have k : (of R)ᵀ.map (Int.cast : ℤ → ℚ) = ρ a := by ext l i; simpa using (congrFun (k i) l).symm
  refine ⟨_, k, Matrix.ext fun l i => Subtype.ext ?_⟩
  have := congrFun (h.fin_eq a (Pi.single i 1)) l
  rw [multIn_of_cast e, ← k] at this
  simpa [fin_apply, mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap ℚ 𝔸f)] using this

theorem BlurredBall.IsLinear.frame {b : BlurredBall n j} (h : b.IsLinear ρ w) (N) : (b.frame N).IsLinear ρ w :=
  ⟨h.forms, fun e => (h.exists_int e).imp fun R k => ⟨k.1, fun t x m => by
    have := congrArg (·.map N.residue) k.2
    simp only [Matrix.map_mul, map_cast] at this
    simp only [BlurredBall.frame, AddSubgroup.mem_bot] at m ⊢
    rw [m, add_zero, mulVec_mulVec, mulVec_mulVec, this, sub_self]⟩⟩

namespace FramedBall

theorem IsLinear.of_ball_eq {f : FramedBall n N j} {f' : FramedBall n N j'} (h : f.IsLinear ρ w) (e : f.ball = f'.ball) : ∃ ρ', f'.IsLinear ρ' w := by
  obtain rfl := (ball_eq_iff.1 e).rank_eq
  obtain ⟨q', T, γ, g, q, C⟩ := ball_eq_iff_matrix.1 e
  have C (t) : f'.cell *ᵥ t - f.cell *ᵥ γ.1.map (Int.cast : ℤ → ZMod N.size) *ᵥ t ∈ f.tors := by
    rw [mulVec_mulVec, ← sub_mulVec, mulVec_eq_sum]
    exact sum_mem fun i _ => by rw [op_smul_eq_smul]; exact ZMod.smul_mem (C i) _
  obtain ⟨ρ', k⟩ : ∃ ρ' : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ, ∀ a, ρ' a = γ⁻¹.1.map (Int.cast : ℤ → ℚ) * ρ a * γ.1.map (Int.cast : ℤ → ℚ) :=
    ⟨(MulSemiringAction.toAlgHom ℚ _ (ConjAct.toConjAct (GeneralLinearGroup.map (Int.castRingHom ℚ) γ⁻¹))).comp ρ, fun _ => rfl⟩
  have r (a) : γ.1.map (Int.cast : ℤ → ℝ) * (ρ' a).map (algebraMap ℚ ℝ) = (ρ a).map (algebraMap ℚ ℝ) * γ.1.map (Int.cast : ℤ → ℝ) := by
    rw [k, Matrix.map_mul, Matrix.map_mul, map_cast, map_cast, ← mul_assoc, ← mul_assoc, ← cast_mul, γ.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mul]
  refine ⟨ρ', ⟨fun a => ?_, fun a => ?_, q' ▸ h.q'_eq⟩, fun {a A} e => ?_⟩
  · rw [g, Matrix.mul_assoc, r, ← Matrix.mul_assoc, h.g_mul, Matrix.mul_assoc]
  · have := congrArg (fun X => Xᵀ * f.q * X) (r a)
    rw [q, ← Matrix.smul_mul, ← Matrix.mul_smul, ← h.q_eq]; simpa only [transpose_mul, mul_assoc] using this
  obtain ⟨R, e, m⟩ := h.integral e
  refine ⟨γ⁻¹.1 * R * γ.1, by rw [cast_mul, cast_mul, e, k], T ▸ fun t x o => ?_⟩
  convert sub_mem (m (γ.1.map (Int.cast : ℤ → ZMod N.size) *ᵥ t) _ (add_mem (C t) o)) (C ((γ⁻¹.1 * R * γ.1).map (Int.cast : ℤ → ZMod N.size) *ᵥ t)) using 1
  rw [mulVec_mulVec t (γ.1.map _), ← cast_mul, mul_assoc, γ.mul_inv_cancel_left, cast_mul R, ← mulVec_mulVec, ← add_assoc, add_sub_cancel, sub_sub_sub_cancel_right]

theorem exists_isLinear_of_sharp {f : FramedBall n N j} (s : f.ball.IsSharp) {H : AddSubgroup (Fin n → 𝔸)} (p : f.ball.points = N.image H)
    (h : ∀ a : 𝓞 (Fld n), ∀ x ∈ H, multIn n 𝔸 a *ᵥ x ∈ H) (w) : ∃ ρ, f.IsLinear ρ w := by
  have inj {u v} (e : f.g *ᵥ u = f.g *ᵥ v) : u = v := s.injective_pos (congrArg (WithLp.toLp 2) e)
  have key {a} {A : Matrix (Fin n) (Fin n) ℤ} (e : A.map (Int.cast : ℤ → ℚ) = mult n a) (x : f.Atom) : ∃ y : f.Atom,
      f.g *ᵥ (fun i => (y.1 i : ℝ)) = (multIn n ℝ a * f.g) *ᵥ (fun i => (x.1 i : ℝ)) ∧ (f.addr y).2 = A.map (Int.cast : ℤ → ZMod N.size) *ᵥ (f.addr x).2 := by
    obtain ⟨u, C, m⟩ := p.le ⟨x, rfl⟩
    have m : multIn n 𝔸 a *ᵥ _ ∈ H := h ⟨a, isIntegral_of_cast e⟩ _ m
    have C := Chain.inCell_mulVec C (A.map Int.cast)
    rw [map_cast, map_cast, ← multIn_of_cast e, ← map_multIn n (RingHom.snd ℝ 𝔸f)] at C
    rw [Chain.mulVec_vec] at m
    obtain ⟨y, k⟩ := p.ge (x := (_, _)) ⟨_, C, m⟩
    refine ⟨y, smul_right_injective _ (inv_ne_zero (NeZero.ne (N.den : ℝ))) ?_, congrArg Prod.snd k⟩
    simp only [← mulVec_smul, ← coord_eq_smul]
    rw [← mulVec_mulVec, ← map_multIn n (RingHom.fst ℝ 𝔸f)]; exact congrArg (·.1.ofLp) k
  have int {a} {A : Matrix (Fin n) (Fin n) ℤ} (e : A.map (Int.cast : ℤ → ℚ) = mult n a) :
      ∃ R : Matrix (Fin j) (Fin j) ℤ, f.g * R.map (Int.cast : ℤ → ℝ) = multIn n ℝ a * f.g := by
    choose y k _ using key e
    refine ⟨of fun l i => (y (Pi.single i 1, 0)).1 l, Matrix.ext fun l i => (congrFun (k (Pi.single i 1, 0)) l).trans ?_⟩
    simp [mulVec, dotProduct, Pi.single_apply]
  obtain ⟨ρ, r⟩ := exists_action @inj fun a => by
    obtain ⟨D, z, A, e⟩ := exists_cast a
    obtain ⟨R, k⟩ := int e
    rw [map_smul, Matrix.smul_mul, ← inv_smul_eq_iff₀ z, ← Matrix.mul_smul] at k
    exact ⟨D⁻¹ • R.map Int.cast, .trans (congrArg (f.g * ·) (by ext; simp [Rat.smul_def])) k⟩
  refine ⟨ρ, ⟨fun a => (r a _).1 rfl, by simp [show f.q = 0 from s.1], by simp [show f.q' = 0 from s.2]⟩, fun {a A} e => ?_⟩
  obtain ⟨R, k⟩ := int e
  refine ⟨R, ((r a _).2 (by rwa [map_cast])).symm, fun t x m => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ m : Fin j → ℤ, (fun i => (m i : ZMod N.size)) = t := ZMod.intCast_surjective.comp_left t
  obtain ⟨y, u, v⟩ := key e (t, ⟨x, m⟩)
  rw [← k, ← mulVec_mulVec, ← cast_mulVec] at u
  rw [addr_snd, addr_snd, show y.1 = R *ᵥ t from funext fun i => Int.cast_injective (congrFun (inj u) i), cast_mulVec] at v
  rw [← v, add_sub_cancel_left]; exact y.2.2

end Grand.FramedBall
