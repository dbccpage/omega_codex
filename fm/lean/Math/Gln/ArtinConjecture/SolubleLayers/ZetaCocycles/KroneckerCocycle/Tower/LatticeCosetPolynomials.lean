import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open Matrix MvPolynomial
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData.TowerAvatar
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' G : (J → ℂ) → ℂ} {P Q : MvPolynomial J ℂ} {z a v v' : J → ℂ}

theorem eval_bind {I : Type} (f : J → MvPolynomial I ℂ) (x) : eval x (bind₁ f P) = eval (fun j => eval x (f j)) P := eval₂Hom_bind₁ ..
def tr (a : J → ℂ) : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ := bind₁ fun j => X j + MvPolynomial.C (a j)
@[simp] theorem eval_tr : eval z (tr a P) = eval (z + a) P := by simp [tr, eval_bind, Pi.add_def]

def IsPoly (L : Submodule ℤ (J → ℂ)) (G : (J → ℂ) → ℂ) (z : J → ℂ) (P : MvPolynomial J ℂ) : Prop := ∀ a ∈ L, G (z + a) = eval (star (z + a)) P

theorem poly_ext (l : IsLat L) {m : ℕ} (hm : m ≠ 0) (h : ∀ a ∈ L, eval (star (z + m • a)) P = eval (star (z + m • a)) Q) : P = Q := by
  refine MvPolynomial.funext fun y => ?_
  obtain ⟨r, t, b, e⟩ := Submodule.mem_span_set'.1 (l.span.ge (x := (m : ℂ)⁻¹ • (star y - z)) trivial)
  let f (j) : MvPolynomial (Fin r) ℂ := .C (star (z j)) + .C (m : ℂ) * ∑ i, X i * .C (star ((b i).1 j))
  have ef (t : Fin r → ℝ) (P) : eval (fun i => (t i : ℂ)) (bind₁ f P) = eval (star (z + m • ∑ i, t i • (b i).1)) P := by
    rw [eval_bind]; congr 2; ext; simp [f]
  have : bind₁ f P = bind₁ f Q := funext_set (fun _ => .range fun n : ℕ => ((n : ℝ) : ℂ))
    (fun _ => Set.infinite_range_of_injective fun _ _ => by simp) fun x hx => by
      choose n hn using fun i => hx i trivial
      rw [← _root_.funext hn, ef, ef]
      exact h _ (sum_mem fun i _ => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem (b i).2 _)
  have := congrArg (eval fun i => (t i : ℂ)) this
  rwa [ef, ef, e, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (mod_cast hm), add_sub_cancel, star_star] at this

theorem IsPoly.unique (h : IsPoly L G z P) (h' : IsPoly L G z Q) (l : IsLat L) : P = Q :=
  poly_ext (z := z) l one_ne_zero fun a ha => by rw [one_smul, ← h a ha, h' a ha]
theorem IsPoly.move (h : IsPoly L G z P) (e : v - z ∈ L) : IsPoly L G v P := fun a ha => by
  simpa only [← add_assoc, add_sub_cancel] using h _ (add_mem e ha)

variable {I : Type} [Fintype I]
theorem diff_injective {b : I → ℂ} (a : I → J → ℂ) (hb : ∑ i, b i ≠ 0) (h : ∑ i, b i • tr (a i) P = 0) : P = 0 := by
  classical
  have comm (a : J → ℂ) (j P) : pderiv j (tr a P) = tr a (pderiv j P) := by
    induction P using MvPolynomial.induction_on <;> simp_all [tr, Pi.single_apply, apply_ite]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ d : J →₀ ℕ, N ≤ d.degree → P.coeff d = 0 := ⟨P.totalDegree + 1, fun d => CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt⟩
  induction N generalizing P with
  | zero => ext d; simp [hN]
  | succ N ih =>
    have dz (j) : pderiv j P = 0 := ih (by simpa [comm] using congrArg (pderiv j) h) fun d hd => by rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, hN _ (by simpa), zero_mul]
    have e : P = .C (P.coeff 0) := by
      ext d
      obtain rfl | n := eq_or_ne d 0
      · simp
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 n
      have := congrArg (coeff (d - .single j 1)) (dz j)
      rw [CompatibilityTheory.MvPolynomial.coeff_pderiv, Finsupp.sub_add_single_one_cancel hj] at this
      simpa [n.symm, Nat.cast_add_one_ne_zero] using this
    rw [e] at h ⊢
    simpa [tr, ← Finset.sum_smul, hb] using h

theorem semisimple (l : IsLat L) (l' : IsLat L') (le : L' ≤ L) (t : tors L = tors L') (b : I → ℂ) (a : I → L) {q : L → MvPolynomial J ℂ}
    (hq : ∀ x : L, IsPoly L' G (z + x) (q x)) {r} (h : ∀ x ∈ L, (fun G y => ∑ i, b i * G (y - a i))^[r] G (z + x) = 0) : ∑ i, b i • q (-a i) = 0 := by
  classical
  obtain ⟨Γ, _, _, f, sf, kf⟩ : ∃ (Γ : Type) (_ : AddCommGroup Γ) (_ : Finite Γ) (f : L →+ Γ), Function.Surjective f ∧ ∀ x y, f x = f y → x.1 - y ∈ L' := by
    have := Module.Finite.iff_fg.2 l.fg
    obtain ⟨m, hm, e⟩ := l.exists_nsmul t
    let N := L'.comap L.subtype
    exact ⟨L ⧸ N, _, Module.finite_of_fg_torsion _ (N.mkQ_surjective.forall.2 fun x => ⟨⟨m, by simpa⟩,
      (Submodule.Quotient.mk_eq_zero N).2 (by simpa [N] using e x x.2)⟩), N.mkQ.toAddMonoidHom, N.mkQ_surjective, fun _ _ => (Submodule.Quotient.eq N).1⟩
  have := Fintype.ofFinite Γ
  obtain ⟨q, rfl⟩ := (Function.factorsThrough_iff (f := f) q).1 fun x y e => (hq x).unique ((hq y).move (by simpa using kf x y e)) l'
  have key (χ : AddChar Γ ℂ) : (∑ i, b i * χ (f (a i))) • ∑ g, χ g • q g = 0 := by
    refine smul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)
    induction r generalizing G q with
    | zero =>
      have : ∀ g, q g = 0 := sf.forall.2 fun x => (hq x).unique (fun y hy => by rw [add_assoc, map_zero]; exact h _ (add_mem x.2 (le hy))) l'
      simp [this]
    | succ r ih =>
      refine diff_injective (fun i => -star (a i).1) n (Eq.trans ?_ (ih (q := fun g => ∑ i, b i • tr (-star (a i).1) (q (g - f (a i))))
        (G := fun y => ∑ i, b i * G (y - a i)) h fun x y hy => ?_))
      · simp only [map_sum, map_smul, Finset.smul_sum]
        refine (Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (.addRight (f (a i))) _ _ fun g => ?_).trans Finset.sum_comm
        simp [χ.map_add_eq_mul]; module
      · simp only [Function.comp_apply, map_sum, smul_eval, eval_tr, ← sub_eq_add_neg, ← star_sub, ← map_sub]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show z + x + y - a i = z + (x - a i).1 + y by push_cast; ring, hq _ y hy]; rfl
  have := Fintype.sum_eq_zero _ key
  simp only [Finset.sum_smul_sum, mul_smul] at this
  rw [Finset.sum_comm] at this
  rw [← smul_eq_zero_iff_right (NeZero.ne (Fintype.card Γ : ℂ)), ← this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, smul_comm]
  simp only [← Finset.smul_sum (r := b i)]
  congr 1
  simp [smul_smul, ← AddChar.map_add_eq_mul, ← Finset.sum_smul, AddChar.sum_apply_eq_ite, add_eq_zero_iff_neg_eq]

theorem deriv_period (h : θ ∈ theta L H) (ha : a ∈ L) (z v) :
    fderiv ℂ θ (z + a) v = Complex.exp (π * herm H z a + π * herm H a a / 2) * (fderiv ℂ θ z v + π * herm H v a * θ z) := by
  obtain ⟨l, e⟩ : ∃ l : (J → ℂ) →L[ℂ] ℂ, ∀ z, herm H z a = l z := ⟨((dotProductBilin ℂ ℂ).flip (H *ᵥ star a)).toContinuousLinearMap, fun _ => rfl⟩
  rw [← fderiv_comp_add_right]
  simp only [theta_add_period h ha, e]
  rw [(((l.hasFDerivAt.const_mul _).add_const _).cexp.fun_mul (h.1 z).differentiableAt.hasFDerivAt).fderiv]
  simp; ring

theorem wronskian (h : θ ∈ theta L H) (h' : θ' ∈ theta L H') (e : v ᵥ* H = v' ᵥ* H') :
    (fun z => fderiv ℂ θ z v * θ' z - θ z * fderiv ℂ θ' z v') ∈ theta L (H + H') := by
  refine ⟨fun z => ((((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (h.1 z).fderiv).mul (h'.1 z)).sub
    ((h.1 z).mul (((ContinuousLinearMap.apply ℂ ℂ v').analyticAt _).comp (h'.1 z).fderiv)), fun a ha => _root_.funext fun z => ?_⟩
  rw [shift_apply, deriv_period h ha, deriv_period h' ha, theta_add_period h ha, theta_add_period h' ha, Complex.exp_neg,
    inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), show herm H v a = herm H' v' a by simp [herm, dotProduct_mulVec, e]]
  simp only [herm_add, mul_add, add_div, Complex.exp_add]; ring
end ArtinSoluble.Z.K.CMTypeData.TowerAvatar
