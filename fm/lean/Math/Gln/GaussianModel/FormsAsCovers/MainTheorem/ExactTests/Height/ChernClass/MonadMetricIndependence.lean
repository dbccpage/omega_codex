import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.DifferentialTypes

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {C A R U V ι : Type} [CommRing C] [CommRing A] [CommRing R] [Algebra ℂ C] [Algebra ℂ A] [Algebra ℂ R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [Fintype ι]
  {B : LinearMap.BilinForm R U} {j : ℕ}

omit [Algebra ℂ C] [Algebra ℂ A] in
theorem Monad.mul_green (m : Monad C ι) (c : C → A) (s ξ n g k) : s ^ 2 * m.green c ξ n g k = m.green (s * c ·) (s * ξ) (s * n) g k := by
  simp only [green, mixed, mul_mul_mul_comm s _ s, ← mul_sum]; ring

omit [CommRing C] [Algebra ℂ C] [Algebra ℂ A] in
theorem Monad.green_congr (m : Monad C ι) {S T} [CommRing S] [CommRing T] {Γ : Subring (S × T)} {φ ψ g g' x x' k k' ξ n} {c : S → A} {c' : T → A} (mem : ∀ f : C, ((φ : C → S) f, (ψ : C → T) f) ∈ Γ)
    (same : ∀ x ∈ Γ, c x.1 = c' x.2) (hg : (g, g') ∈ Γ) (hx : (x, x') ∈ Γ) (hk : (k, k') ∈ Γ) : (m.map φ).green c ξ n g (1 - x * k) = (m.map ψ).green c' ξ n g' (1 - x' * k') := by
  let w : Monad Γ ι := m.map fun f => ⟨_, mem f⟩
  have a := w.map_green (φ := (RingHom.fst S T).comp Γ.subtype) (π := .id A) (c := (c ·.1.1)) (c' := c) (fun _ => rfl) ξ n ⟨_, hg⟩ (1 - ⟨_, hx⟩ * ⟨_, hk⟩)
  have b := w.map_green (φ := (RingHom.snd S T).comp Γ.subtype) (π := .id A) (c := (c ·.1.1)) (c' := c') (fun x => same x.1 x.2) ξ n ⟨_, hg⟩ (1 - ⟨_, hx⟩ * ⟨_, hk⟩)
  convert a.symm.trans b using 2 <;> rfl

def Monad.twist (m : Monad C ι) (τ : C) : Monad C ι := ⟨(1 - τ * m.a) • m.A, (1 + τ * m.b) • m.B, m.l + τ * (1 - m.a)⟩

@[simp] theorem Monad.eval_a (m : Monad C ι) : m.eval free.a = m.a ∧ m.eval free.b = m.b := by simp [← map_a, ← map_b]

theorem Monad.eval_twist (m : Monad C ι) {τ} (h : τ * τ = 0) (f) : (m.twist τ).eval f = m.eval f + τ * m.eval (flow f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ x y => simp [x, y]; ring
  | mul_X f v x =>
    have : (m.twist τ).eval (.X v) = m.eval (.X v) + τ * m.eval (flow (.X v)) := by obtain _ | ⟨_ | _, _⟩ := v <;> simp [flow] <;> simp [eval, twist] <;> ring
    simp [x, this]; grobner

namespace Model

def jet (m : Model R V ι) : m.Jet →ₐ[ℂ] m.series.Jet :=
  Jet.map (IsScalarTower.toAlgHom ℂ R R⟦X⟧) (.mk' (fun v => (1 ⊗ₜ v.1, 1 ⊗ₜ v.2)) (by simp [TensorProduct.tmul_add])) X
    (fun _ _ => by rw [IsScalarTower.toAlgHom_apply, algebraMap_smul]; simp) (by simp)

@[simp] theorem jet_eq (m : Model R V ι) (x) : (m.jet x).v = .C x.v ∧ (m.jet x).d = (1 ⊗ₜ x.d.1, 1 ⊗ₜ x.d.2) ∧ (m.jet x).D = X * .C x.D := ⟨rfl, rfl, rfl⟩

omit [Algebra ℂ R] in
theorem tmul_smul (r : R) (v : V) : (1 : R⟦X⟧) ⊗ₜ[R] (r • v) = PowerSeries.C r • (1 ⊗ₜ v) := by rw [PowerSeries.C_eq_algebraMap, algebraMap_smul, TensorProduct.tmul_smul]

theorem map_ray (m : Model R V ι) {κ} (α a : κ → R) (γ γ' ξ) :
    (m.ray α a γ γ' ξ).map m.jet = m.series.ray (PowerSeries.C ∘ α) (PowerSeries.C ∘ a) (1 ⊗ₜ γ ·) (1 ⊗ₜ γ' ·) (X * .C ξ) := by
  ext : 2 <;> simp [Pairing.ray, tmul_smul, -TensorProduct.tmul_smul]; ring

variable {m : Model R V (Option ι)} {u : Monad m.Jet ι} {ξ η n : R} (h : m.Fits u ξ η n)
include h

theorem Fits.series : m.series.Fits (u.map m.jet) (X * .C ξ) (X * .C η) (X * .C n) where
  A := by rw [Monad.map_A, h.A, map_ray]; rfl
  B := by rw [Monad.map_B, h.B, transpose_map, map_ray]; rfl
  log := ⟨(congrArg _ h.log.1).trans (tmul_smul ..), (congrArg _ h.log.2.1).trans (tmul_smul ..), by simp [h.log, mul_sub]⟩
  left := (sum_congr rfl fun _ _ => m.series_B ..).trans (by rw [← mul_sum, ← map_sum, h.left]; simp [Model.series]; ring)
  right := (sum_congr rfl fun _ _ => m.series_B ..).trans (by rw [← mul_sum, ← map_sum, h.right]; simp [Model.series]; ring)

set_option maxHeartbeats 800000 in
theorem Fits.coeff_eq_zero (le : Fintype.card ι ≤ j) : coeff j (u.chern Jet.D ξ η n) = 0 := by
  classical
  rw [Monad.chern, show harmonic (1 : m.Jet).D ξ η = 1 by simp [harmonic], one_mul]
  refine m.coeff_eq_zero (Pi.single none 1) (Pi.single none 1) n (u.isUnit_denominator ..) (by simpa) ?_
  rw [show PowerSeries.C ∘ (Pi.single none 1 : Option ι → R) = Pi.single none 1 by ext1 (_ | _) <;> simp]
  intro i e
  choose g inv using fun w => (Jet.isUnit (x := 1 + .const (X * .C n) * m.jet w) (isUnit_series (by simp))).exists_right_inv
  have val w : (1 + X * .C n * .C w.v) * (g w).v = 1 := congr(($(inv w)).v)
  obtain rfl : i = (g (1 - u.a - u.b)).v := inv_unique e (.trans (by congr 3; simp [inner, h.a, h.b, Pairing.ray, Model.series, mul_comm]) (val _))
  have main := h.series.gram_eq (g := g (1 - u.a - u.b)) (k := g (1 - u.a))
  simp only [Monad.map_a, Monad.map_b, ← map_one m.jet, ← map_sub m.jet] at main
  rw [map_one] at main
  have log w : X * lift Jet.D n (logLin w) = (1 + Jet.const (X * PowerSeries.C n) * m.jet w).log (g w).v := by rw [Jet.lift_logLin w n (val w)]; simp [Jet.log]; ring
  have sub (F F' : m.Jet⟦X⟧) : lift Jet.D n (F - F') = lift Jet.D n F - lift Jet.D n F' := by ext; simp [lift, sub_mul]
  have green : X ^ 2 * (u.map PowerSeries.C).green (lift Jet.D n) (.C ξ) (.C n) (lin (1 - u.a - u.b))⁻¹ʳ (1 - X * (lin (1 - u.a))⁻¹ʳ) =
      (u.map m.jet).green Jet.D (X * .C ξ) (X * .C n) (g (1 - u.a - u.b)) (1 - .const (X * .C n) * g (1 - u.a)) :=
    (Monad.mul_green ..).trans (u.green_congr (Jet.C_mem m.jet n) (fun _ => Jet.lift_eq (c := Jet.D) (by simp)) (Jet.inverse_mem _ _ (inv _)) (Jet.X_mem m.jet n) (Jet.inverse_mem _ _ (inv _)))
  rw [Monad.denominator, show lin (-u.a) * (lin (1 - u.a))⁻¹ʳ = 1 - X * (lin (1 - u.a))⁻¹ʳ by
    have := lin_mul (1 - u.a); simp only [lin, map_sub, map_neg, map_one] at this ⊢; linear_combination this, sub, sub,
    show lift Jet.D n (logLin (1 : m.Jet)) = 0 by simp [Jet.lift_logLin 1 n (val 1)]]
  specialize main (inv _) (inv _)
  rw [← green, ← log, ← log] at main
  simp only [lin, map_neg] at main ⊢; linear_combination main

omit [Algebra ℂ R] in
theorem Fits.twist (e : R) : m.Fits (u.twist ⟨0, 0, e⟩) (ξ + e * u.a.v) (η + e * -u.b.v) (n + e) where
  A := by ext <;> simp [Monad.twist, h.A, Pairing.ray]; ring
  B := by ext <;> simp [Monad.twist, h.B, Pairing.ray]; ring
  log := by simp [Monad.twist, h.log]; ring
  left := by rw [h.left, h.a]; simp [Pairing.ray]; ring
  right := by rw [h.right, h.b]; simp [Pairing.ray]; ring

end Model

variable {G : GreenClassMap C A} {π : A ⊗[ℂ] C →ₐ[ℂ] R} {J : C →ₐ[ℂ] Jet B} {m : Monad C ι} {ξ η n : A}

theorem Splitting.same_jet {P : Pairing R V} (S : Splitting B P) {x y} (h : (x, y) ∈ S.jets) : y.v = x.v ∧ y.D = x.D := ⟨h.1, h.2.1⟩

theorem GreenClassMap.IsJet.exists_rays [IsLocalRing R] (jet : G.IsJet π J) {M N : Matrix ι ι C} (left : G.IsRay M ξ) (right : G.IsRay N η) (agree : G.Agree M N)
    (dM : IsUnit (M.map J).trace ∨ M.map J = 0) (dN : IsUnit (N.map J).trace ∨ N.map J = 0) :
    ∃ (H H' : _) (h : IsNull B H) (k : IsNull B H') (α a p q : ι → Jet B) (ρ σ : (Jet B)ˣ), (∀ i, α i ∈ Jet.hol B h ∧ p i ∈ Jet.hol B h) ∧
      (∀ i, a i ∈ Jet.hol B k ∧ q i ∈ Jet.hol B k) ∧ ρ.1.Flat (π (algebraMap A _ ξ)) ∧ σ.1.Flat (π (algebraMap A _ η)) ∧ (∀ i j, J (M i j) = ρ * a i * α j) ∧
      (∀ i j, J (N j i) = σ * q i * p j) ∧ (M.map J * N.map J = 0 → N.map J * M.map J = 0 → α ⬝ᵥ p = 0 ∧ a ⬝ᵥ q = 0) := by
  replace left := jet.isRay left; replace right := jet.isRay right; replace agree := jet.agree agree
  obtain ⟨ρ, fρ, α, a, rα, ra, eM⟩ := left.exists_ratio dM
  obtain ⟨σ, fσ, p, q, rp, rq, eN⟩ := right.transpose.exists_ratio (by simpa)
  obtain ⟨H, h, x⟩ := left.exists_hol jet.toIsBracket right.transpose agree.1 rα rp
  obtain ⟨H', k, y⟩ := left.transpose.exists_hol jet.toIsBracket right agree.2 ra rq
  exact ⟨H, H', h, k, α, a, p, q, ρ, σ, x, y, fρ, fσ, eM, eN, fun l r => ⟨rα.dot rp l, ra.dot rq (by simp [← transpose_mul, r])⟩⟩

theorem Monad.Holds.exists_fits [IsLocalRing R] (h : m.Holds G ξ η n) (jet : G.IsJet π J) (dA : IsUnit (m.A.map J).trace ∨ m.A.map J = 0) (dB : IsUnit (m.B.map J).trace ∨ m.B.map J = 0)
    (cases : IsUnit (J m.a) ∨ J m.a = 0 ∧ m.A.map J * m.B.map J = 0 ∧ m.B.map J * m.A.map J = 0 ∧ (IsUnit (J m.b) ∨ J m.b = 0)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (M : Model R V (Option ι)) (S : Splitting B M.toPairing) (u : _) (l : _), (IsUnit (J m.a) → l = J m.l) ∧
      M.Fits u (π (algebraMap A _ ξ)) (π (algebraMap A _ η)) (π (algebraMap A _ n)) ∧ ∀ f, (Monad.eval ⟨m.A.map J, m.B.map J, l⟩ f, u.eval f) ∈ S.jets := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  obtain ⟨H, H', hH, hH', α, a, p, q, ρ, σ, x, y, fρ, fσ, eA, eB, zero⟩ := jet.exists_rays h.left h.right h.agree dA dB
  have fa := jet.flat h.flat_a; have fb := jet.flat h.flat_b; have log := jet.null h.log
  simp only [jet.tmul, map_add, map_sub, jet.D] at fa fb log
  generalize π (algebraMap A _ ξ) = ξ', π (algebraMap A _ η) = η', π (algebraMap A _ n) = n' at *
  obtain ⟨e, c, r, s, fe, ec, hr, hs, z, z', ea, eb⟩ : ∃ (e : (Jet B)ˣ) (c r s : Jet B), e.1.Flat (-n') ∧ (c = 0 ∨ c = 1) ∧ r ∈ Jet.hol B hH ∧ s ∈ Jet.hol B hH' ∧
      c * r + α ⬝ᵥ p = 0 ∧ c * s + a ⬝ᵥ q = 0 ∧ J m.a = (ρ * e).1 * c * c ∧ J m.b = (σ * e⁻¹).1 * s * r := by
    obtain ⟨u, e⟩ | ⟨e, l, r, ⟨u, f⟩ | f⟩ := cases
    · refine ⟨ρ⁻¹ * u, 1, -(α ⬝ᵥ p), -(a ⬝ᵥ q), (show -ξ' + (ξ' - n') = -n' by ring) ▸ fρ.inv.mul (e ▸ fa), .inr rfl, neg_mem (sum_mem fun i _ => mul_mem (x i).1 (x i).2),
        neg_mem (sum_mem fun i _ => mul_mem (y i).1 (y i).2), by simp, by simp, by simp [e], ?_⟩
      have : u * J m.b = ρ * σ * (a ⬝ᵥ q * α ⬝ᵥ p) := by
        rw [e, ← map_mul, ← h.trace, dotProduct, dotProduct, sum_mul_sum]
        simp only [Matrix.trace, Matrix.diag, mul_apply, map_sum, map_mul, eA, eB, mul_sum]; congr! 2; ring
      simp; linear_combination u⁻¹.1 * this - J m.b * u.mul_inv
    · exact ⟨u⁻¹ * σ, 0, 1, 1, (show -(η' + n') + η' = -n' by ring) ▸ (f ▸ fb).inv.mul fσ, .inl rfl, one_mem _, one_mem _, by simp [zero l r, e, f]⟩
    · exact (Jet.exists_flat (-n')).imp fun _ k => ⟨0, 0, 0, k, .inl rfl, zero_mem _, zero_mem _, by simp [zero l r, e, f]⟩
  have const : c.d = 0 ∧ c.D = 0 := by obtain rfl | rfl := ec <;> simp
  obtain ⟨V, _, _, M, S, left, right, last⟩ := jet.toIsBracket.exists_model (h := hH) (k := hH') (α := Option.elim' c α) (a := Option.elim' c a) (p := Option.elim' r p) (q := Option.elim' s q)
    (Option.rec ⟨⟨by simp [const], const.2⟩, hr⟩ x) (Option.rec ⟨⟨by simp [const], const.2⟩, hs⟩ y) ⟨(Fintype.sum_option _).trans z, (Fintype.sum_option _).trans z'⟩ ρ σ e Option.isNone
    (by rw [Fintype.sum_option]; exact (congrArg (· + _) ea.symm).trans (by simp [Monad.a, Matrix.trace, eA]))
    (by rw [Fintype.sum_option]; exact (congrArg (· + _) eb.symm).trans (by simp [Monad.b, Matrix.trace, eB]))
  obtain ⟨l, mem, slope, e₁, e₂⟩ := last none const.1 const.1
  have mA i j : (J (m.A i j), M.ray M.α M.a M.γ M.γ' ξ' (some i) (some j)) ∈ S.jets := by simpa [eA] using left (some i) (some j) ξ' rfl (by simpa)
  have mB i j : (J (m.B j i), M.ray M.p M.q M.β M.β' η' (some i) (some j)) ∈ S.jets := by simpa [eB] using right (some i) (some j) η' rfl (by simpa)
  refine ⟨V, _, _, M, S, ⟨_, _, (J m.l).v, l.2, n' - ξ'⟩, ⟨(J m.l).v, l.1, n' - ξ'⟩, fun unit => ?_, ⟨rfl, rfl, ⟨e₁, e₂, rfl⟩, ?_, ?_⟩, fun f => ?_⟩
  · obtain rfl | rfl := ec
    · simpa [ea] using Jet.isUnit_v unit
    rw [mul_one, mul_one] at ea
    replace slope : (J m.a).d = (J m.a).v • l.1 := ea ▸ slope
    refine Jet.ext rfl (sub_eq_zero.1 (jet.ext fun f => (Jet.isUnit_v unit).mul_right_eq_zero.1 ?_)) ((Jet.isUnit_v unit).mul_left_cancel (by linear_combination -log))
    have := jet.null (h.slope f)
    simp only [map_sub, map_mul, jet.bracket, jet.tmul, map_one, slope, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply] at this ⊢
    exact (smul_right_inj (two_ne_zero' ℕ)).1 (by linear_combination this)
  · have := (left none none _ rfl (fρ.mul fe)).2.1.trans (congrArg _ ea.symm); have one := (dotProduct_comm ..).trans M.half.unit.1
    simp [Monad.a, Matrix.trace, ← (S.same_jet (mA _ _)).2, Pairing.ray, ← mul_sum, dotProduct] at this one ⊢; linear_combination this + ξ' * one
  · have := (right none none _ rfl (fσ.mul fe.inv)).2.1.trans (congrArg _ eb.symm); have one := (dotProduct_comm ..).trans M.half.unit.2.1
    simp [Monad.b, Matrix.trace, ← (S.same_jet (mB _ _)).2, Pairing.ray, ← mul_sum, dotProduct] at this one ⊢; linear_combination this + η' * one
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.algHom_C]; exact S.jets.algebraMap_mem c
  | add _ _ x y => simp only [map_add]; exact add_mem x y
  | mul_X _ v x =>
    simp only [map_mul]; refine S.jets.mul_mem (y := (_, _)) x ?_
    simp only [eval, MvPolynomial.aeval_X]
    obtain _ | ⟨_ | _, _⟩ := v
    exacts [⟨rfl, rfl, mem⟩, mA .., mB ..]

theorem mem_of_local {I : Ideal A} {x : A} (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R] (π : A →ₐ[ℂ] R), (∀ y ∈ I, π y = 0) → ∀ e, e * e = 0 → e * π x = 0) : x ∈ I := by
  have : (.eps * .inl (Ideal.Quotient.mk I x) : DualNumber (A ⧸ I)) = 0 := eq_zero_of_localization _ fun K _ => (map_mul ..).trans <|
    h (Localization.AtPrime K) ((IsScalarTower.toAlgHom ℂ (DualNumber (A ⧸ I)) _).comp ((TrivSqZeroExt.inlAlgHom ..).comp (Ideal.Quotient.mkₐ ℂ I)))
      (fun y k => by simp [Ideal.Quotient.eq_zero_iff_mem.2 k]) _ (by simp [← map_mul])
  simpa [Ideal.Quotient.eq_zero_iff_mem] using congr(($this).snd)

theorem aeval_add_mul {σ} (u v : σ → R) {e : R} (h : e * e = 0) (Φ : MvPolynomial σ ℂ) : Φ.aeval (fun i => u i + e * v i) = Φ.aeval u + e * tangent u v Φ := by
  unfold tangent
  induction Φ using MvPolynomial.induction_on with
  | C => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add _ _ x y => simp only [map_add, TrivSqZeroExt.snd_add, x, y]; ring
  | mul_X _ _ x => simp only [map_mul, DualNumber.snd_mul, fst_aeval, x]; simp; grobner

theorem Monad.chern_congr (G : GreenClassMap C A) {M N : Matrix ι ι C} (c l l' : C) (sq : M * M = M) (x : M * N = 0) (y : N * M = 0) (one : M.trace = 1) (ξ η n) :
    Monad.chern ⟨M, c • N, l⟩ G.a ξ η n = Monad.chern ⟨M, c • N, l'⟩ G.a ξ η n := by
  have (l : C) (F : C⟦X⟧) : mixed (lift G.a n) (PowerSeries.C l • M.map PowerSeries.C) (F • (c • N).map PowerSeries.C) =
      mixed (lift G.a n) (M.map PowerSeries.C) ((F * .C l) • (c • N).map PowerSeries.C) := by
    simp only [mixed, Matrix.smul_apply, map_apply, smul_eq_mul, mul_assoc, ← map_mul, lift_C]
    ext j
    simp only [map_sum, PowerSeries.coeff_C_mul, lift, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, mul_left_comm _ l, ← mul_assoc _ _ (n ^ j), ← sum_mul]
    exact congrArg (· * _) (G.mixed_smul (N := coeff j F • c • N) sq (by simp [x]) (by simp [y]) l)
  simp only [chern, denominator, green, map_a, map_b, map_A, map_B, map_l, this]
  simp [a, b, one]

variable [StarRing C]

theorem GreenClassMap.Stalk.mem_of_trace (σ : G.Stalk) {M : Matrix ι ι C} (h : (M * Mᴴ).trace ∈ σ.K) (i j) : M i j ∈ σ.K :=
  σ.real (f := fun x : ι × ι => M x.1 x.2) (by rwa [Fintype.sum_prod_type]) (i, j)

theorem GreenClassMap.IsJet.zero (jet : G.IsJet π J) {σ : G.Stalk} (kills : ∀ ω ∈ σ.J, π ω = 0) {f} (k : f ∈ σ.K) : J f = 0 := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  have both {f} (k : f ∈ σ.K) : (J f).v = 0 ∧ (J f).D = 0 := by simpa only [jet.tmul, jet.D, map_one, Jet.one_v, one_mul, mul_one] using (σ.zero k).imp (kills _) (kills _)
  refine Jet.ext (both k).1 (jet.ext fun g => ?_) (both k).2
  exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left (by simpa [both k, jet.symm (J g).d] using (both (σ.K.mul_mem_right g k)).2))

theorem GreenClassMap.IsJet.unit (jet : G.IsJet π J) {σ : G.Stalk} (kills : ∀ ω ∈ σ.J, π ω = 0) {f} (k : IsUnit (Ideal.Quotient.mk σ.K f)) : IsUnit (J f) :=
  k.map (Ideal.Quotient.lift σ.K (J : C →+* Jet B) fun _ => jet.zero kills)

omit [StarRing C] in
theorem GreenClassMap.IsRay.sq {M : Matrix ι ι C} (h : G.IsRay M ξ) : M * M = M.trace • M := by ext i j; simp [mul_apply, trace, h.rank i _ _ j, mul_sum, mul_comm]

set_option maxHeartbeats 800000 in
theorem Monad.Holds.tangent_eq_zero (h : m.Holds G ξ η n) (hA : m.A.IsHermitian) (hB : m.B.IsHermitian) (dec : G.Decides {m.a, 1 - m.a, m.b, 1 - m.b})
    (le : Fintype.card ι ≤ j) : tangent (Sum.elim (G.a ∘ m.eval) ![ξ, η, n]) (Sum.elim (G.a ∘ m.eval ∘ flow) ![G.a m.a, -G.a m.b, G.a 1]) (poly ι j) = 0 := by
  set u := Sum.elim (G.a ∘ m.eval) ![ξ, η, n]
  let v := Sum.elim (m.eval ∘ flow) ![m.a, -m.b, 1]
  refine .trans ?_ (dec (∑ i ∈ (poly ι j).vars, ((poly ι j).pderiv i).aeval u ⊗ₜ v i) (fun σ cases => mem_of_local fun R _ _ _ π kills e he => ?_) 1)
  · rw [tangent_eq _ _ _ subset_rfl, one_mul, map_sum]
    refine sum_congr rfl fun i _ => (mul_comm ..).trans (congrArg (_ * ·) ?_)
    obtain _ | i := i; · rfl
    fin_cases i <;> simp [v]
  obtain ⟨U, _, _, B, J, jet⟩ := G.exists_isJet π fun _ k => kills _ (σ.null k)
  have zero {f} := jet.zero (f := f) kills; have unit {f} := jet.unit (f := f) kills
  have matrix {M : Matrix ι ι C} (k : (M * Mᴴ).trace ∈ σ.K) : M.map J = 0 := Matrix.ext (zero <| σ.mem_of_trace k · ·)
  have ray {M : Matrix ι ι C} {c} (r : G.IsRay M c) (s : M.IsHermitian) (k : M.trace ∈ σ.K ∨ IsUnit (Ideal.Quotient.mk σ.K M.trace)) : IsUnit (M.map J).trace ∨ M.map J = 0 :=
    k.symm.imp (fun k => by simpa [Matrix.trace] using unit k) fun k => matrix (by simpa [s.eq, r.sq] using σ.K.mul_mem_left _ k)
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq] at cases
  have mul (M N : Matrix ι ι C) : M.map J * N.map J = (M * N).map J := (Matrix.map_mul (f := (J : C →+* Jet B))).symm
  have split : IsUnit (J m.a) ∨ J m.a = 0 ∧ m.A.map J * m.B.map J = 0 ∧ m.B.map J * m.A.map J = 0 ∧ (IsUnit (J m.b) ∨ J m.b = 0) := cases.1.symm.imp unit fun k => by
    have {M N : Matrix ι ι C} {c d} (r : G.IsRay M c) (s : G.IsRay N d) (x : M.IsHermitian) (y : N.IsHermitian) (e : (M * N).trace = m.a * m.b) : M.map J * N.map J = 0 := by
      refine (mul ..).trans (matrix ?_)
      rw [conjTranspose_mul, x.eq, y.eq, ← mul_assoc, trace_mul_comm, mul_assoc, ← mul_assoc, r.sq, s.sq, smul_mul_smul, trace_smul, e]
      exact σ.K.mul_mem_left _ (σ.K.mul_mem_right _ k)
    exact ⟨zero k, this h.left h.right hA hB h.trace, this h.right h.left hB hA ((trace_mul_comm ..).trans h.trace), cases.2.2.1.symm.imp unit zero⟩
  obtain ⟨V, _, _, M, S, w, l, log, fits, same⟩ := h.exists_fits jet (ray h.left hA (by simpa [a] using cases.2.1)) (ray h.right hB (by simpa [b] using cases.2.2.2)) split
  have main {e : R} (he : e * e = 0) : (poly ι j).aeval (fun i => π (algebraMap A _ (u i)) + e * (J (v i)).v) = 0 := by
    have nil {U} [AddCommGroup U] [Module R U] {B : LinearMap.BilinForm R U} : (⟨0, 0, e⟩ : Jet B) * ⟨0, 0, e⟩ = 0 := by ext <;> simp
    have swap ξ η n : ((m.map J).twist ⟨0, 0, e⟩).chern Jet.D ξ η n = (twist ⟨m.A.map J, m.B.map J, l⟩ ⟨0, 0, e⟩).chern Jet.D ξ η n := by
      obtain k | ⟨k, x, y, -⟩ := split
      · rw [log k]; rfl
      have one : (m.A.map J).trace = 1 := (sub_eq_zero.1 ((m.map_a J).trans k)).symm
      simp only [twist, a, b, map, one, sub_self, mul_zero, sub_zero, one_smul]
      exact chern_congr (Jet.greens jet.toIsBracket) _ _ _ (by rw [mul, h.left.sq]; ext : 1; simp [show J m.A.trace = 1 from (map_sum ..).trans one]) x y one ..
    have k := (fits.twist e).coeff_eq_zero le
    have eval f : (m.map J).eval f = J (m.eval f) := by
      rw [Monad.eval, Monad.eval, MvPolynomial.comp_aeval_apply]; congr 2; ext1 (_ | ⟨_ | _, _⟩) <;> rfl
    rw [← aeval_poly, show Jet.D ∘ (w.twist ⟨0, 0, e⟩).eval = Jet.D ∘ (twist ⟨m.A.map J, m.B.map J, l⟩ ⟨0, 0, e⟩).eval by
      ext f; simp [eval_twist _ nil, S.same_jet (same _)], aeval_poly, ← swap, ← aeval_poly] at k
    have ea : w.a.v = (J m.a).v := by simpa [a, Matrix.trace] using (show _ = _ from congrArg _ w.eval_a.1.symm).trans ((same free.a).1.trans (congrArg _ (eval_a _).1))
    have eb : w.b.v = (J m.b).v := by simpa [b, Matrix.trace] using (show _ = _ from congrArg _ w.eval_a.2.symm).trans ((same free.b).1.trans (congrArg _ (eval_a _).2))
    rw [← k]; congr 2; ext (f | i)
    · simp only [u, Sum.elim_inl, Function.comp, jet.D]; simp [v, eval_twist _ nil, eval, mul_comm]
    · fin_cases i <;> simp [u, v, ea, eb]
  have k := main he
  rw [aeval_add_mul _ _ he, show (poly ι j).aeval (fun i => π (algebraMap A _ (u i))) = 0 by simpa using main (mul_zero 0), zero_add, tangent_eq _ _ _ subset_rfl] at k
  rw [← k, map_sum]
  congr! 2
  rw [jet.tmul, mul_comm]; exact congrArg _ (MvPolynomial.comp_aeval_apply u (π.comp (IsScalarTower.toAlgHom ℂ A _)) _)

end FormsAsCovers.Summit.Height
