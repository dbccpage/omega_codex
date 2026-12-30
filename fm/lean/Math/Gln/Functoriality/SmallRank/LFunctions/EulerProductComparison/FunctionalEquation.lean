import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open RankinSelbergTheory AutomorphicRepresentationsGL
variable {ι κ : Type} {S : Finset ι} {A Ad e A' Ad' e' : ι → ℂ → ℂ} {x y x' y' : ℂ → ℂ}
def IsEulerProductFarRight (A : ι → ℂ → ℂ) (Q f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (A v s)⁻¹) a ∧ f s = Q s * a
def Ent (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ f ≠ 0
theorem Ent.mer {f} (h : Ent f) : IsMeromorphicNowhereLocallyZero f := (Function.ne_iff.1 h.2).elim fun _ e => isMeromorphicNowhereLocallyZero_of_entire h.1 e
theorem Mer.ne0 {f} (h : IsMeromorphicNowhereLocallyZero f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨s, e⟩ := (ev_cod.1 h.ne 0).exists
  exact e rfl
theorem Ent.mul {f g} (h : Ent f) (h' : Ent g) : Ent fun s => f s * g s := ⟨h.1.mul h'.1, Mer.ne0 (h.mer.mul h'.mer)⟩
theorem ent_one : Ent fun _ => 1 := ⟨differentiable_const _, one_ne_zero⟩
theorem Ent.prod {I : Type} (t : Finset I) {F : I → ℂ → ℂ} (h : ∀ i ∈ t, Ent (F i)) : Ent fun s => ∏ i ∈ t, F i s :=
  ⟨Differentiable.fun_finsetProd fun i m => (h i m).1, Mer.ne0 (IsMeromorphicNowhereLocallyZero.prod t fun i m => (h i m).mer)⟩
theorem Ent.shift {f} (h : Ent f) (z) : Ent fun s => f (s + z) :=
  ⟨h.1.comp (differentiable_id.add_const z), Mer.ne0 (h.mer.shift z)⟩
theorem Ent.refl {f} (h : Ent f) (z) : Ent fun s => f (z - s) :=
  ⟨h.1.comp (differentiable_id.const_sub z), Mer.ne0 (h.mer.refl z)⟩
def EulerProductFunctionalEquationData (S : Finset ι) (A Ad e : ι → ℂ → ℂ) (x y : ℂ → ℂ) : Prop := (∀ v, Ent (A v) ∧ Ent (Ad v)) ∧ Ent x ∧ Ent y ∧
  ∃ f g Q : ℂ → ℂ, Ent f ∧ Differentiable ℂ g ∧ Ent Q ∧ IsEulerProductFarRight A Q f ∧ IsEulerProductFarRight Ad (fun s => Q (1 - s)) g ∧
    ∀ s, f s * y s = x s * (∏ v ∈ S, e v s) * g (1 - s)
theorem IsEulerProductFarRight.mul {Q f Q' f'} (h : IsEulerProductFarRight A Q f) (h' : IsEulerProductFarRight A' Q' f') :
    IsEulerProductFarRight (fun v s => A v s * A' v s) (fun s => Q s * Q' s) fun s => f s * f' s := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨max a b, fun s hs => ?_⟩
  obtain ⟨u, h1, h2⟩ := h s ((le_max_left _ _).trans_lt hs)
  obtain ⟨u', h3, h4⟩ := h' s ((le_max_right _ _).trans_lt hs)
  exact ⟨u * u', by simpa only [mul_inv] using h1.mul h3, by simp only [h2, h4]; ring⟩
theorem IsEulerProductFarRight.shift {Q f} (h : IsEulerProductFarRight A Q f) (z) : IsEulerProductFarRight (fun v s => A v (s + z)) (fun s => Q (s + z)) fun s => f (s + z) :=
  h.elim fun a h => ⟨a - z.re, fun s hs => h _ (by rw [Complex.add_re]; linarith)⟩
theorem IsEulerProductFarRight.fib {Q f} (h : IsEulerProductFarRight A Q f) (π : ι → κ) (F : κ → Finset ι) (hF : ∀ w v, w ∈ F v ↔ π w = v) :
    IsEulerProductFarRight (fun v s => ∏ w ∈ F v, A w s) Q f := by
  refine h.imp fun a h s hs => (h s hs).imp fun u h => ⟨?_, h.2⟩
  refine (((Equiv.sigmaFiberEquiv π).hasProd_iff).2 h.1).sigma fun v => ?_
  have : Fintype {w // π w = v} := Fintype.subtype (F v) (hF · v)
  show HasProd (fun c : {w // π w = v} => (A c s)⁻¹) (∏ w ∈ F v, A w s)⁻¹
  rw [← Finset.prod_inv_distrib, Finset.prod_subtype (F := this) _ (hF · v)]
  exact hasProd_fintype _
theorem EulerProductFunctionalEquationData.one : EulerProductFunctionalEquationData S (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 1) fun _ => 1 :=
  ⟨fun _ => ⟨ent_one, ent_one⟩, ent_one, ent_one, _, _, _, ent_one, ent_one.1, ent_one,
    ⟨0, fun _ _ => ⟨1, by simp, by simp⟩⟩, ⟨0, fun _ _ => ⟨1, by simp, by simp⟩⟩, by simp⟩
theorem EulerProductFunctionalEquationData.mul : EulerProductFunctionalEquationData S A Ad e x y → EulerProductFunctionalEquationData S A' Ad' e' x' y' → EulerProductFunctionalEquationData S (fun v s => A v s * A' v s) (fun v s => Ad v s * Ad' v s)
    (fun v s => e v s * e' v s) (fun s => x s * x' s) fun s => y s * y' s :=
  fun ⟨a, b, c, f, g, _, d1, d2, d3, d4, d5, d6⟩ ⟨a', b', c', f', g', _, e1, e2, e3, e4, e5, e6⟩ =>
  ⟨fun v => ⟨(a v).1.mul (a' v).1, (a v).2.mul (a' v).2⟩, b.mul b', c.mul c', _, fun s => g s * g' s, _, d1.mul e1, d2.mul e2, d3.mul e3,
    d4.mul e4, d5.mul e5, fun s => by
      rw [Finset.prod_mul_distrib]; linear_combination (x' s * (∏ v ∈ S, e' v s) * g' (1 - s)) * d6 s + (f s * y s) * e6 s⟩
theorem EulerProductFunctionalEquationData.prod {I : Type} (t : Finset I) {A Ad e : I → ι → ℂ → ℂ} {x y : I → ℂ → ℂ}
    (h : ∀ i ∈ t, EulerProductFunctionalEquationData S (A i) (Ad i) (e i) (x i) (y i)) : EulerProductFunctionalEquationData S (fun v s => ∏ i ∈ t, A i v s) (fun v s => ∏ i ∈ t, Ad i v s)
    (fun v s => ∏ i ∈ t, e i v s) (fun s => ∏ i ∈ t, x i s) fun s => ∏ i ∈ t, y i s := by
  induction t using Finset.induction_on with
  | empty => simpa using EulerProductFunctionalEquationData.one
  | insert i t m ih =>
    simp only [Finset.prod_insert m]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem EulerProductFunctionalEquationData.shift (z) : EulerProductFunctionalEquationData S A Ad e x y → EulerProductFunctionalEquationData S (fun v s => A v (s + z)) (fun v s => Ad v (s + -z))
    (fun v s => e v (s + z)) (fun s => x (s + z)) fun s => y (s + z) :=
  fun ⟨a, b, c, _, g, _, d1, d2, d3, d4, d5, d6⟩ =>
  ⟨fun v => ⟨(a v).1.shift z, (a v).2.shift _⟩, b.shift z, c.shift z, _, fun s => g (s + -z), _, d1.shift z,
    d2.comp (differentiable_id.add_const _), d3.shift z, d4.shift z,
    by convert d5.shift (-z) using 3; ring, fun s => by rw [d6]; congr 2; ring⟩
theorem IsEulerProductFarRight.cmp {Q f Q' f'} (h : IsEulerProductFarRight A Q f) (h' : IsEulerProductFarRight A' Q' f') (a : ∀ v, Ent (A v)) (a' : ∀ v, Ent (A' v))
    (d : Differentiable ℂ f) (d' : Differentiable ℂ f') (q : Differentiable ℂ Q) (q' : Differentiable ℂ Q')
    (E : ∀ v ∉ S, A v = A' v) (s) : f s * Q' s * ∏ v ∈ S, A v s = f' s * Q s * ∏ v ∈ S, A' v s := by
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  have p := Ent.prod S fun v _ => a v
  have p' := Ent.prod S fun v _ => a' v
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq (z₀ := ((max b b' + 1 : ℝ) : ℂ))
    (((d.mul q').mul p.1).differentiableOn.analyticOnNhd isOpen_univ)
    (((d'.mul q).mul p'.1).differentiableOn.analyticOnNhd isOpen_univ) (Eventually.frequently ?_)) s
  have : ∀ᶠ s : ℂ in 𝓝 ((max b b' + 1 : ℝ) : ℂ), max b b' < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [nhdsWithin_le_nhds this, ev_cod.1 p.mer.ne _, ev_cod.1 p'.mer.ne _] with s hs n n'
  obtain ⟨u, h1, h2⟩ := h s ((le_max_left _ _).trans_lt hs)
  obtain ⟨u', h3, h4⟩ := h' s ((le_max_right _ _).trans_lt hs)
  have k : ∀ B : ι → ℂ, HasProd (fun v => if v ∈ S then B v else 1) (∏ v ∈ S, B v) := fun B => by
    rw [show ∏ v ∈ S, B v = ∏ v ∈ S, if v ∈ S then B v else 1 from Finset.prod_congr rfl fun v m => (if_pos m).symm]
    exact hasProd_prod_of_ne_finset_one fun v m => if_neg m
  have : u * ∏ v ∈ S, A v s = u' * ∏ v ∈ S, A' v s := (h1.mul (k _)).unique (by
    convert h3.mul (k fun v => A' v s) using 2 with v
    split_ifs with m
    · rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.1 n v m), inv_mul_cancel₀ (Finset.prod_ne_zero_iff.1 n' v m)]
    · rw [E v m])
  show f s * Q' s * ∏ v ∈ S, A v s = f' s * Q s * ∏ v ∈ S, A' v s
  rw [h2, h4]; linear_combination Q s * Q' s * this
theorem EulerProductFunctionalEquationData.cmp (h : EulerProductFunctionalEquationData S A Ad e x y) (h' : EulerProductFunctionalEquationData S A' Ad' e' x' y') (E : ∀ v ∉ S, A v = A' v ∧ Ad v = Ad' v) :
    MeromorphicEq (fun s => x s * y' s * ∏ v ∈ S, e v s * A v s / Ad v (1 - s))
      fun s => x' s * y s * ∏ v ∈ S, e' v s * A' v s / Ad' v (1 - s) := by
  obtain ⟨a, b, c, f, g, Q, d1, d2, d3, d4, d5, d6⟩ := h
  obtain ⟨a', b', c', f', g', Q', e1, e2, e3, e4, e5, e6⟩ := h'
  have k1 := d4.cmp e4 (fun v => (a v).1) (fun v => (a' v).1) d1.1 e1.1 d3.1 e3.1 fun v m => (E v m).1
  have k2 := d5.cmp e5 (fun v => (a v).2) (fun v => (a' v).2) d2 e2 (d3.refl 1).1 (e3.refl 1).1 fun v m => (E v m).2
  filter_upwards [(d1.mul c).mer.ne, e3.mer.ne, ((Ent.prod S fun v _ => (a v).2).refl 1).mer.ne,
    ((Ent.prod S fun v _ => (a' v).2).refl 1).mer.ne] with s n1 n2 n3 n4
  have k1 := k1 s
  have k2 := k2 (1 - s)
  simp only [sub_sub_cancel] at k2
  have g0 : g (1 - s) ≠ 0 := right_ne_zero_of_mul (d6 s ▸ n1)
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← mul_div_assoc]
  rw [div_eq_div_iff n3 n4]
  apply mul_left_cancel₀ (mul_ne_zero g0 n2)
  have d6 := d6 s
  have e6 := e6 s
  generalize ∏ v ∈ S, A v s = PA at *
  generalize ∏ v ∈ S, A' v s = PA' at *
  generalize ∏ v ∈ S, Ad v (1 - s) = PD at *
  generalize ∏ v ∈ S, Ad' v (1 - s) = PD' at *
  generalize ∏ v ∈ S, e v s = PE at *
  generalize ∏ v ∈ S, e' v s = PE' at *
  linear_combination (-(Q' s * y' s * PA * PD')) * d6 + y s * y' s * PD' * k1 + (Q s * y s * PA' * PD') * e6 -
    x' s * y s * PE' * PA' * k2
end BaseChangeAndInduction.SupportCharacterSeparation
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)
variable {k k' : Fld} [NumberField k] [NumberField k'] {v : AutomorphicTensorProduct.Pl k} {f g : ℂ → ℂ} {n : ℕ}
theorem rat_congr (h : IsRationalInResiduePower v f) (e : MeromorphicEq g f) : IsRationalInResiduePower v g := let ⟨A, B, a, b, e'⟩ := h; ⟨A, B, a, b, e.trans e'⟩
theorem rat_mul : IsRationalInResiduePower v f → IsRationalInResiduePower v g → IsRationalInResiduePower v fun s => f s * g s := fun ⟨A, B, a, b, e⟩ ⟨A', B', a', b', e'⟩ =>
  ⟨A * A', B * B', mul_ne_zero a a', mul_ne_zero b b', (e.mul e').trans (MeromorphicEq.of_eq fun s => by
    simp only [evq, eval_mul, div_mul_div_comm])⟩
theorem rat_inv : IsRationalInResiduePower v f → IsRationalInResiduePower v fun s => (f s)⁻¹ := fun ⟨A, B, a, b, e⟩ =>
  ⟨B, A, b, a, e.inv.trans (MeromorphicEq.of_eq fun _ => inv_div _ _)⟩
theorem rat_div (h : IsRationalInResiduePower v f) (h' : IsRationalInResiduePower v g) : IsRationalInResiduePower v fun s => f s / g s := rat_mul h (rat_inv h')
theorem ratQ_evq_of_ne_zero {P : ℂ[X]} (h : P ≠ 0) : IsRationalInResiduePower v (evq v P) := ⟨P, 1, h, one_ne_zero, MeromorphicEq.of_eq fun s => by simp [evq]⟩
theorem rat_c {c : ℂ} (h : c ≠ 0) : IsRationalInResiduePower v fun _ => c := rat_congr (ratQ_evq_of_ne_zero (C_ne_zero.2 h)) (MeromorphicEq.of_eq fun s => by simp [evq])
theorem rat_prod {I : Type} (t : Finset I) {F : I → ℂ → ℂ} (h : ∀ i ∈ t, IsRationalInResiduePower v (F i)) : IsRationalInResiduePower v fun s => ∏ i ∈ t, F i s := by
  induction t using Finset.induction_on with
  | empty => simpa using rat_c one_ne_zero
  | insert i t m ih =>
    simp only [Finset.prod_insert m]
    exact rat_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem rat_of (m : IsMeromorphicNowhereLocallyZero f) {A B : ℂ[X]} (b : B ≠ 0) (e : ∀ s, f s * evq v B s = evq v A s) : IsRationalInResiduePower v f := by
  refine ⟨A, B, ?_, b, ?_⟩
  · rintro rfl
    exact Mer.ne0 (m.mul (meromorphic_eval_qpow b)) (funext fun s => (e s).trans eval_zero)
  · filter_upwards [(meromorphic_eval_qpow (v := v) b).ne] with s h using (eq_div_iff h).2 (e s)
theorem rat_shift (z) : IsRationalInResiduePower v f → IsRationalInResiduePower v fun s => f (s + z) := fun ⟨_, _, a, b, e⟩ => by
  have k : ∀ {A : ℂ[X]}, A ≠ 0 → IsRationalInResiduePower v fun s => evq v A (s + z) := fun {A} a =>
    rat_of ((meromorphic_eval_qpow a).shift z) (A := A.comp (X * C ((SymplecticTransfer.qv v : ℂ) ^ (-z)))) one_ne_zero fun s => by
      simp only [evq, eval_one, mul_one, eval_comp, eval_mul, eval_X, eval_C, qPow_neg_add]
  exact rat_congr (rat_div (k a) (k b)) (e.shift z)
theorem rat_refl {P : ℂ[X]} (h : P ≠ 0) : IsRationalInResiduePower v fun s => evq v P (1 - s) := by
  have : ∀ P : ℂ[X], ∃ (B : ℂ[X]) (n : ℕ), ∀ s, evq v P (1 - s) * evq v (X ^ n) s = evq v B s := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨B, n, e⟩ := hp
      obtain ⟨B', n', e'⟩ := hq
      refine ⟨B * X ^ n' + B' * X ^ n, n + n', fun s => ?_⟩
      have e := e s
      have e' := e' s
      simp only [evq, eval_add, eval_mul, eval_pow, eval_X] at *
      rw [← e, ← e']; ring
    | monomial n a =>
      refine ⟨C (a * ((SymplecticTransfer.qv v : ℂ) ^ (-1 : ℂ)) ^ n), n, fun s => ?_⟩
      simp only [evq, eval_monomial, eval_pow, eval_X, eval_C]
      rw [mul_assoc, ← mul_pow, ← qPow_neg_add, sub_add_cancel]
  obtain ⟨B, n, e⟩ := this P
  exact rat_of ((meromorphic_eval_qpow h).refl 1) (pow_ne_zero n X_ne_zero) e
theorem rat_mono : LocalHarmonicAnalysis.Ja.Mono v f → IsRationalInResiduePower v f := fun ⟨c, m, c0, e⟩ => by
  refine rat_congr (rat_mul (rat_c c0) (rat_div (ratQ_evq_of_ne_zero (pow_ne_zero m.toNat X_ne_zero))
    (ratQ_evq_of_ne_zero (pow_ne_zero (-m).toNat X_ne_zero)))) (MeromorphicEq.of_eq fun s => ?_)
  simp only [e, evq, eval_pow, eval_X]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (qPow_ne_zero _ _), Int.toNat_sub_toNat_neg, ← Complex.cpow_int_mul, mul_neg]
theorem rat_up (h : k ≤ k') {w} (hw : und h w = v) : IsRationalInResiduePower w f → IsRationalInResiduePower v f := fun ⟨A, B, a, b, e⟩ => by
  subst hw
  have f0 := fd_pos h w
  exact ⟨expand ℂ _ A, expand ℂ _ B, (expand_ne_zero f0).2 a, (expand_ne_zero f0).2 b,
    e.trans (MeromorphicEq.of_eq fun s => by simp only [evq, expand_eval, qv_cpow_eq_qv_placeUnder_cpow_pow h w])⟩
theorem ne_of_one {P : ℂ[X]} (h : P.eval 0 = 1) : P ≠ 0 := by rintro rfl; simp at h
theorem rat_gam {a b : Cl (ptV k v)} {ψ : AddChar (ptV k v).K Circle} (G : GoodPsi (ptV k v) ψ) (h : 0 < dm a) (h' : 0 < dm b) (g : IsGenericClass ψ a) (g' : IsGenericClass ψ b) :
    IsRationalInResiduePower v (gam a b ψ) := by
  obtain ⟨P, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G h h' g g'
  have a0 : LocalHarmonicAnalysis.Ja.Mono v ε := (BaseChangeAndInduction.G.IsClassRankinSelbergData.mono G d :)
  have a1 : IsRationalInResiduePower v ε := rat_mono a0
  have a2 : IsRationalInResiduePower v (evq v P) := ratQ_evq_of_ne_zero (ne_of_one d.one.1)
  have a3 := rat_refl (v := v) (ne_of_one d.one.2)
  have a4 : gam a b ψ = fun s => ε s * evq v P s / evq v Pd (1 - s) := (BaseChangeAndInduction.G.IsClassRankinSelbergData.gam G d :)
  rw [a4]
  exact rat_div (rat_mul a1 a2) a3
theorem pair_gamma_rational_and_shift (gl : Glob) (p : UnitaryCuspFormPair k) {χ : Chr (ptV k v)} (c : Continuous χ) :
    IsRationalInResiduePower v (p.gam v χ) ∧ ∀ z, p.gam v (χ * nu _ z) = fun s => p.gam v χ (s + z) := by
  have k : ∀ w ∈ ov p.le v, IsRationalInResiduePower v (gam (localComponentClass p.a.f w) (tw (cN p.le w χ) (localComponentClass p.b.f w)) (ψv w)) ∧ ∀ z s,
      gam (localComponentClass p.a.f w) (tw (cN p.le w (χ * nu _ z)) (localComponentClass p.b.f w)) (ψv w) s =
        gam (localComponentClass p.a.f w) (tw (cN p.le w χ) (localComponentClass p.b.f w)) (ψv w) (s + z) := fun w hw => by
    obtain ⟨-, -, g, d, a, -⟩ := gl _ _ p.a.f w p.a.2
    obtain ⟨-, -, -, d', a', -⟩ := gl _ _ p.b.f w p.b.2
    have c' := continuous_compNorm (mem_placesOver₆.1 hw) c
    have d1 := p.a.2.trans_eq d.symm
    have d2 : 0 < dm (tw (cN p.le w χ) (localComponentClass p.b.f w)) := by rw [rank_class_twist c', d']; exact p.b.2
    refine ⟨rat_up _ (mem_placesOver₆.1 hw) (rat_gam g d1 d2 a (a'.tw c')), fun z s => ?_⟩
    rw [compNorm_mul₂, compNorm_absValuePow (mem_placesOver₆.1 hw), ← tw_tw, tw_comm, ← gam_tw_move g (nu_cont z) d1 d2 a (a'.tw c'),
      gam_nu g z d1 d2 a (a'.tw c')]
  exact ⟨rat_prod _ fun w hw => (k w hw).1, fun z => funext fun s => Finset.prod_congr rfl fun w hw => (k w hw).2 z s⟩
theorem isUnitaryHeckeCharacter_of_finiteOrder {χ : Hecke k} (h : Fin0 χ) : UH χ := fun a => by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h.1
  refine Complex.norm_eq_one_of_pow_eq_one (n := n) ?_ n0.ne'
  rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, e]; rfl
theorem isUnitaryHeckeCharacter_heckeCharCompNorm (h : k ≤ k') {χ : Hecke k} (u : UH χ) : UH (heckeCharCompNorm h χ) := fun _ => u _
theorem heckeCharCompNorm_infinite_eq_one (h : k ≤ k') {χ : Hecke k} (u : ∀ x, χ.χ (x, 1) = 1) (x) : (heckeCharCompNorm h χ).χ (x, 1) = 1 := by
  let _ := (incl h).toAlgebra
  show χ.χ (nmI k (x, 1)) = 1
  rw [← u (nmI k (x, 1)).1]
  exact congrArg χ.χ (Prod.ext rfl ((relativeIdeleNorm_finite _).trans (map_one _)))
theorem same_self (π : Cusp k (Fin n)) : RankinSelbergTheory.SameInf π π := by
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GA k (Fin n)}, (∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ
      {φ | ∃ T, IsGKModuleMap j M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}) →
      ∃ M, ShintaniLocalBaseChange.Comp j π.1 M ∧ ShintaniLocalBaseChange.Comp j π.1 M := fun {_ _ j} ⟨M, i, hs⟩ => by
    obtain ⟨φ, h1, h0⟩ := (LocalHarmonicAnalysis.NumberFieldFlath.flath π).ne
    have m : Maps j M π.1 := by
      by_contra c
      refine h0 ((Submodule.span_le (p := ⊥)).2 ?_ (hs h1))
      rintro _ ⟨T, t, -, f, hf, rfl⟩
      by_contra z
      exact c ⟨T, t, f, hf, z⟩
    exact ⟨M, ⟨i, m⟩, i, m⟩
  exact ⟨fun w => key ((LocalHarmonicAnalysis.NumberFieldFlath.flath π).re w), fun w => key ((LocalHarmonicAnalysis.NumberFieldFlath.flath π).co w)⟩
theorem same_tw (π : Cusp k (Fin n)) {η : Hecke k} (u : ∀ x, η.χ (x, 1) = 1) : RankinSelbergTheory.SameInf π (π.tw η) := by
  have key : ∀ {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GA k (Fin n)}, (∀ t, (j t).2 = 1) →
      (∃ M, ShintaniLocalBaseChange.Comp j π.1 M ∧ ShintaniLocalBaseChange.Comp j π.1 M) → ∃ M, ShintaniLocalBaseChange.Comp j π.1 M ∧ ShintaniLocalBaseChange.Comp j (π.tw η).1 M := by
    rintro 𝕜 _ j hj ⟨M, ⟨i, T, t, f, m, f0⟩, -⟩
    have e : ∀ g t, η.χ (adelicDet (g * j t)) = η.χ (adelicDet g) := fun g t => by
      rw [adelicDet_mul, map_mul, show adelicDet (j t) = ((adelicDet (j t)).1, 1) from Prod.ext rfl (by simp [adelicDet, hj]), u, mul_one]
    refine ⟨M, ⟨i, T, t, f, m, f0⟩, i, mulFn (fun g => η.χ (adelicDet g)) ∘ₗ T, fun f m => ⟨?_, fun a ha => ?_, fun X g => ?_⟩, f, m, fun z => f0 ?_⟩
    · rw [Cusp.tw_val]; exact ⟨_, (t f m).1, rfl⟩
    · funext g
      show _ * T _ g = (η.χ (adelicDet (g * j a)) : ℂ) * T f (g * j a)
      rw [(t f m).2.1 a ha, e]; rfl
    · show HasDerivAt (fun s : ℝ => (η.χ (adelicDet (g * j (matrixExpGL X s))) : ℂ) * T f (g * j (matrixExpGL X s))) (_ * T _ g) 0
      simp only [e]
      exact ((t f m).2.2 X g).const_mul _
    · funext g
      exact (mul_eq_zero.1 (congrFun z g)).resolve_left (Units.ne_zero _)
  exact ⟨fun w => key (fun _ => rfl) ((same_self π).1 w), fun w => key (fun _ => rfl) ((same_self π).2 w)⟩
end BaseChangeAndInduction.SupportCharacterSeparation
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem mp_sum' {I : Type} (t : Finset I) (F : I → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ i ∈ t, F i).map g = ∑ i ∈ t, (F i).map g := map_sum (Multiset.mapAddMonoidHom g) F t
theorem pc2 {I : Type} {t : Finset I} {a b c d : I → ℂ} (H : ∀ i ∈ t, a i = b i ∧ c i = d i) :
    ∏ i ∈ t, a i = ∏ i ∈ t, b i ∧ ∏ i ∈ t, c i = ∏ i ∈ t, d i :=
  ⟨Finset.prod_congr rfl fun w hw => (H w hw).1, Finset.prod_congr rfl fun w hw => (H w hw).2⟩
theorem ent_evq_of_eval_zero_eq_one {v : AutomorphicTensorProduct.Pl k} {P : ℂ[X]} (h : P.eval 0 = 1) : Ent (evq v P) := ⟨differentiable_eval_qpow₂ P, Mer.ne0 (meromorphic_eval_qpow (ne_of_one h))⟩
variable (pt : RankinSelbergTheory.Part) (gl : Glob)
include gl
theorem LE_loc_iff_GD_localComponent {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {v P Pd ε} :
    HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε ↔ G.IsClassRankinSelbergData (ψv v) (localComponentClass π v) (localComponentClass π' v) P Pd ε := by
  obtain ⟨a, b, -⟩ := gl _ _ π v hn
  obtain ⟨a', b', -⟩ := gl _ _ π' v hm
  exact ⟨fun L => ⟨_, _, _, _, ⟨hn, a, b⟩, ⟨hm, a', b'⟩, rfl, rfl, L⟩, G.IsClassRankinSelbergData.any a a'⟩
theorem lPolynomial_eq_eulerPolynomial_of_unramified {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {v P Pd ε α β}
    (h : HeckeM (π.loc v) α) (h' : HeckeM (π'.loc v) β) (L : HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (ψv v) P Pd ε) :
    P = RankinSelbergTheory.rankinSelbergEulerPolynomial α β ∧ Pd = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ β⁻¹ ∧ (SymplecticTransfer.Unram v (ψv v) → ε = 1) := by
  obtain ⟨a, b, c, -⟩ := gl _ _ π v hn
  obtain ⟨a', b', -⟩ := gl _ _ π' v hm
  exact RankinSelbergTheory.le_unr hn hm a a' h h' c.1 c.2 b b' L
theorem exists_heckeMatrix_satake (π : Cusp k (Fin n)) (hn : 0 < n) : ∃ α : AutomorphicTensorProduct.Pl k → Fin n → ℂ, ∀ v, (π.loc v).Sph →
    HeckeM (π.loc v) (α v) ∧ sat (π.loc v) = ms (α v) := by
  have : ∀ v, ∃ α, (π.loc v).Sph → HeckeM (π.loc v) α ∧ sat (π.loc v) = ms α := fun v => by
    by_cases s : (π.loc v).Sph
    · exact ((gl k n π v hn).2.2.2.2.2.2.2.2.2.1 s).1.imp fun _ h _ => h
    · exact ⟨0, fun h => (s h).elim⟩
  exact Classical.skolem.1 this
include pt
theorem finitePart_ne_zero {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary)
    {P Pd ε Q f} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (q : Ent Q) (L : RankinSelbergTheory.HasEulerProductFarRight P Q f) : f ≠ 0 := by
  obtain ⟨α, ha⟩ := exists_heckeMatrix_satake gl π hn
  obtain ⟨β, hb⟩ := exists_heckeMatrix_satake gl π' hm
  have fi := eventually_cofinite.1 ((sph_ae gl π hn).and (sph_ae gl π' hm))
  have hS : ∀ v ∉ fi.toFinset, (π.loc v).Sph ∧ (π'.loc v).Sph := fun v h => by_contra fun e => h (fi.mem_toFinset.2 e)
  generalize fi.toFinset = S at hS
  obtain ⟨c1, c2⟩ := pt k n m π π' S α β hn hm u u' (fun v h => (ha v (hS v h).1).1) fun v h => (hb v (hS v h).2).1
  have : ∃ L, RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ ∀ s : ℂ, 1 < s.re → L s ≠ 0 := by
    by_cases d : ∃ t, RankinSelbergTheory.Du π π' t
    · obtain ⟨f, L, -, -, a, b, c⟩ := c2 _ d.choose_spec
      exact ⟨L, a, fun s h => right_ne_zero_of_mul (c s h ▸ b s h.le)⟩
    · obtain ⟨L, -, -, a, b⟩ := c1 (not_exists.1 d)
      exact ⟨L, a, fun s h => b s h.le⟩
  obtain ⟨L', l1, l2⟩ := this
  obtain ⟨x₀, L⟩ := L
  have p := Ent.prod S fun v _ => ent_evq_of_eval_zero_eq_one (v := v) ((LE_loc_iff_GD_localComponent gl hn hm).1 (J v)).one.1
  have : ∀ᶠ s : ℂ in 𝓝 ((max x₀ 1 + 1 : ℝ) : ℂ), max x₀ 1 < s.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp))
  obtain ⟨s, n1, hs⟩ := ((ev_cod.1 (q.mul p).mer.ne _).and (this.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a, h1, h2⟩ := L s ((le_max_left _ _).trans_lt hs)
  have h3 := l1 s ((le_max_right _ _).trans_lt hs)
  have h4 := (S.hasProd fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹).mul_compl (b := L' s) (by
    refine (congrArg (HasProd · (L' s)) (funext fun v : {v // v ∉ S} => ?_)).mp h3
    have := (lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha _ (hS _ v.2).1).1 (hb _ (hS _ v.2).2).1 (J v.1)).1
    simp only [Function.comp, this, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval])
  intro z
  rw [z, h1.unique h4, Finset.prod_inv_distrib] at h2
  exact mul_ne_zero (left_ne_zero_of_mul n1) (mul_ne_zero (inv_ne_zero (right_ne_zero_of_mul n1))
    (l2 s ((le_max_right _ _).trans_lt hs))) h2.symm
theorem pair_eulerProductFunctionalEquationData (p : UnitaryCuspFormPair k) {χ : Hecke k} (u : UH χ) {x y} (I : p.Inf χ x y) : ∃ A Ad e : AutomorphicTensorProduct.Pl k → ℂ → ℂ,
    (∀ v s, p.gam v (lch χ v) s = e v s * A v s / Ad v (1 - s)) ∧
    (∀ᶠ v in cofinite, ∀ s, A v s = ev (InducedTensorSatakeClass p v) (χ.loc v (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ∧
      Ad v s = ev ((InducedTensorSatakeClass p v).map (·⁻¹)) ((χ.loc v (SymplecticTransfer.unif v) : ℂ)⁻¹ * (SymplecticTransfer.qv v : ℂ) ^ (-s))) ∧
    ∀ᶠ S in atTop, EulerProductFunctionalEquationData S A Ad e x y := by
  set π' := p.b.f.tw (heckeCharCompNorm p.le χ) with hπ
  have hn := p.a.2
  have hm := p.b.2
  have t := fun w => (gl _ _ p.b.f w hm).2.2.2.2.2.2.2.1 (heckeCharCompNorm p.le χ)
  obtain ⟨w₀⟩ : Nonempty (AutomorphicTensorProduct.Pl p.K) := ⟨(WeilDeligneTheory.ptP p.K inferInstance _ (Ideal.exists_maximal Zb).choose_spec).v⟩
  have u' : π'.Unitary := (t w₀).2 (isUnitaryHeckeCharacter_heckeCharCompNorm _ u) p.ub
  have ex : ∀ w, ∃ P Pd ε, G.IsClassRankinSelbergData (ψv w) (localComponentClass p.a.f w) (localComponentClass π' w) P Pd ε := fun w => by
    obtain ⟨-, -, g, d, a, -⟩ := gl _ _ p.a.f w hn
    obtain ⟨-, -, -, d', a', -⟩ := gl _ _ π' w hm
    exact G.exists_classRankinSelbergData g (hn.trans_eq d.symm) (hm.trans_eq d'.symm) a a'
  choose P Pd ε d using ex
  have J : RankinSelbergTheory.AreFiniteLocalFactors p.a.f π' P Pd ε := fun w => (LE_loc_iff_GD_localComponent gl hn hm).2 (d w)
  obtain ⟨α, ha⟩ := exists_heckeMatrix_satake gl p.a.f hn
  obtain ⟨β, hb⟩ := exists_heckeMatrix_satake gl π' hm
  have un : ∀ᶠ w in cofinite, (p.a.f.loc w).Sph ∧ (p.b.f.loc w).Sph ∧ (π'.loc w).Sph ∧ SymplecticTransfer.Unram w (ψv w) :=
    (sph_ae gl _ hn).and ((sph_ae gl _ hm).and ((sph_ae gl _ hm).and (RankinSelbergTheory.psi_unr p.K)))
  refine ⟨fun v s => ∏ w ∈ ov p.le v, evq w (P w) s, fun v s => ∏ w ∈ ov p.le v, evq w (Pd w) s,
    fun v s => ∏ w ∈ ov p.le v, ε w s, fun v s => ?_, ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [← localCharacter_nmH_eq_characterCompNorm (mem_placesOver₆.1 hw), ← (t w).1, (d w).gam (gl _ _ π' w hm).2.2.1]; rfl
  · filter_upwards [eventually_iff_forall_placesOver.1 un, LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v h r s
    obtain ⟨z, e⟩ := ex_s v (χ.loc v (SymplecticTransfer.unif v)).ne_zero
    have e' : lch χ v = nu _ z := r.ext (fun a h => E.normQuasicharacter_eq_one_of_valued_eq_one _ (by
      rw [E.F.valued_eq_exp_neg_ord₂, show E.F.od a = 0 from LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k v) (by simpa using h)]; rfl))
      (Units.ext (e.symm.trans (nu_unif (x := ptV k v) z).symm))
    rw [InducedTensorSatakeClass, ev_sum, mp_sum', ev_sum]
    refine pc2 fun w hw => ?_
    obtain ⟨s1, s2, s3, -⟩ := h w hw
    obtain rfl := mem_placesOver₆.1 hw
    obtain ⟨l1, l2, -⟩ := lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha w s1).1 (hb w s3).1 (J w)
    have c : ((heckeCharCompNorm p.le χ).loc w (SymplecticTransfer.unif w) : ℂ) = χ.loc _ (SymplecticTransfer.unif (und p.le w)) ^ fd p.le w := by
      rw [← e, ← qv_cpow_eq_qv_placeUnder_cpow_pow]
      refine .trans ?_ (nu_unif (x := ptV p.K w) z)
      rw [← compNorm_absValuePow (h := p.le) rfl, ← e', ← localCharacter_nmH_eq_characterCompNorm rfl]; rfl
    rw [(ev_roots (fd_pos _ w) _ _).1, (ev_roots (fd_pos _ w) _ _).2, evq, evq, l1, l2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval,
      (eul_ev _ _ _).1, (eul_ev _ _ _).2, ← (ha w s1).2, ← (hb w s3).2, sat_tw gl _ hm _ s2 s3, tens_map, ev_map, c,
      mul_pow, mul_pow, ← qv_cpow_eq_qv_placeUnder_cpow_pow, inv_pow]
    refine ⟨rfl, .trans ?_ (ev_map _ _ _)⟩
    simp only [Multiset.map_map, Function.comp, mul_inv]
  · obtain ⟨x1, y1, x0, y0, H⟩ := I
    obtain ⟨f, g, Q, f1, g1, q1, q0, l1, l2, fe⟩ := H P Pd ε J
    have fi := eventually_cofinite.1 ((eventually_iff_forall_placesOver (h := p.le)).1 un)
    filter_upwards [eventually_ge_atTop fi.toFinset] with S hS
    refine ⟨fun v => ⟨Ent.prod _ fun w _ => ent_evq_of_eval_zero_eq_one (d w).one.1, Ent.prod _ fun w _ => ent_evq_of_eval_zero_eq_one (d w).one.2⟩,
      ⟨x1, x0⟩, ⟨y1, y0⟩, f, g, Q, ⟨f1, finitePart_ne_zero pt gl hn hm p.ua u' J ⟨q1, q0⟩ l1⟩, g1, ⟨q1, q0⟩,
      IsEulerProductFarRight.fib (A := fun w => evq w (P w)) l1 _ _ fun w v => mem_placesOver₆, IsEulerProductFarRight.fib (A := fun w => evq w (Pd w)) l2 _ _ fun w v => mem_placesOver₆,
      fun s => ?_⟩
    rw [fe, ← Finset.prod_biUnion fun v _ v' _ e => Finset.disjoint_left.2 fun w a b => e ((mem_placesOver₆.1 a).symm.trans (mem_placesOver₆.1 b)),
      finprod_eq_prod_of_mulSupport_subset]
    intro w hw
    by_contra c
    have : und p.le w ∉ fi.toFinset := fun m => c (Finset.mem_biUnion.2 ⟨_, hS m, mem_placesOver₆.2 rfl⟩)
    obtain ⟨s1, -, s3, s4⟩ := not_not.1 (mt fi.mem_toFinset.2 this) w (mem_placesOver₆.2 rfl)
    exact hw (congrFun ((lPolynomial_eq_eulerPolynomial_of_unramified gl hn hm (ha w s1).1 (hb w s3).1 (J w)).2.2 s4) s)
end BaseChangeAndInduction.SupportCharacterSeparation
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalCoefficients.BaseChangeRankOne (heckeCharCompNorm)
variable {k : Fld} [NumberField k] {I J : Type} [Fintype I] [Fintype J]
def MuS (p : I → UnitaryCuspFormPair k) (z : I → ℂ) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ := ∑ i, (InducedTensorSatakeClass (p i) v).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z i))
def ShiftedGammaProduct (p : I → UnitaryCuspFormPair k) (z : I → ℂ) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (s : ℂ) : ℂ := ∏ i, (p i).gam v χ (s + z i)
variable (pt : RankinSelbergTheory.Part) (gl : Glob) (p : I → UnitaryCuspFormPair k) (z : I → ℂ)
include gl
theorem familyGamma_rational_and_shift {v} {χ : Chr (ptV k v)} (c : Continuous χ) :
    IsRationalInResiduePower v (ShiftedGammaProduct p z v χ) ∧ ∀ u, ShiftedGammaProduct p z v (χ * nu _ u) = fun s => ShiftedGammaProduct p z v χ (s + u) :=
  ⟨rat_prod _ fun i _ => rat_shift _ (pair_gamma_rational_and_shift gl (p i) c).1, fun u => funext fun s => Finset.prod_congr rfl fun i _ => by
    rw [(pair_gamma_rational_and_shift gl (p i) c).2, add_right_comm]⟩
theorem eventually_familyGamma_eq_prod_tateGamma : ∀ᶠ v in cofinite, ∀ χ : Chr (ptV k v), Continuous χ →
    MeromorphicEq (ShiftedGammaProduct p z v χ) fun s => ((MuS p z v).map fun β => g1 _ (χ * nu _ s * nu _ (lq v β))).prod := by
  filter_upwards [eventually_all.2 fun i => good_ae gl (p i)] with v G χ c
  refine (MeromorphicEq.prod _ fun i _ => (gam_good gl (G i) c).shift (z i)).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [MuS, mp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun β m => ?_)
  have b0 := mu_ne gl (G i) β m
  rw [Function.comp, nu_eq (x := ptV k v) (z := lq v (β * _)) (z' := z i + lq v β)
    ((lq_spec v (mul_ne_zero b0 (qPow_ne_zero _ _))).trans (by
      refine .trans ?_ (qPow_neg_add v _ _).symm
      rw [lq_spec v b0, mul_comm])), nu_add, nu_add]
  congr 1
  exact MonoidHom.ext fun a => by simp only [MonoidHom.mul_apply, mul_assoc]
include pt
theorem family_eulerProductFunctionalEquationData {χ : Hecke k} (u : UH χ) {x y : I → ℂ → ℂ} (H : ∀ i, (p i).Inf χ (x i) (y i)) : ∃ A Ad e : AutomorphicTensorProduct.Pl k → ℂ → ℂ,
    (∀ v s, ShiftedGammaProduct p z v (lch χ v) s = e v s * A v s / Ad v (1 - s)) ∧
    (∀ᶠ v in cofinite, ∀ s, A v s = ev (MuS p z v) (χ.loc v (SymplecticTransfer.unif v) * (SymplecticTransfer.qv v : ℂ) ^ (-s)) ∧
      Ad v s = ev ((MuS p z v).map (·⁻¹)) ((χ.loc v (SymplecticTransfer.unif v) : ℂ)⁻¹ * (SymplecticTransfer.qv v : ℂ) ^ (-s))) ∧
    ∀ᶠ S in atTop, EulerProductFunctionalEquationData S A Ad e (fun s => ∏ i, x i (s + z i)) fun s => ∏ i, y i (s + z i) := by
  choose A Ad e h1 h2 h3 using fun i => pair_eulerProductFunctionalEquationData pt gl (p i) u (H i)
  refine ⟨fun v s => ∏ i, A i v (s + z i), fun v s => ∏ i, Ad i v (s + -z i), fun v s => ∏ i, e i v (s + z i),
    fun v s => ?_, ?_, (eventually_all.2 h3).mono fun S h => EulerProductFunctionalEquationData.prod _ fun i _ => (h i).shift (z i)⟩
  · rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [h1, ← sub_sub, sub_eq_add_neg (1 - s)]
  · filter_upwards [eventually_all.2 h2] with v h s
    rw [MuS, ev_sum, mp_sum', ev_sum]
    refine ⟨Finset.prod_congr rfl fun i _ => ?_, Finset.prod_congr rfl fun i _ => ?_⟩
    · rw [(h i _).1, ev_map, qPow_neg_add]; congr 1; ring
    · rw [(h i _).2, Multiset.map_map, show ((·⁻¹) ∘ (· * (SymplecticTransfer.qv v : ℂ) ^ (-z i))) = (· * ((SymplecticTransfer.qv v : ℂ) ^ (-z i))⁻¹) ∘ (·⁻¹) from
        funext fun _ => mul_inv _ _, ← Multiset.map_map, ev_map, qPow_neg_add, Complex.cpow_neg _ (-z i)]
      congr 1; ring
variable {p z} {q : J → UnitaryCuspFormPair k} {z' : J → ℂ} (E : ∀ᶠ v in cofinite, MuS p z v = MuS q z' v)
include E
theorem glob_cmp {S₀ : Finset (AutomorphicTensorProduct.Pl k)} (h0 : ∀ v ∉ S₀, ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (ShiftedGammaProduct p z v χ) (ShiftedGammaProduct q z' v χ))
    {χ : Hecke k} (u : UH χ) {x y : I → ℂ → ℂ} {x' y' : J → ℂ → ℂ} (H : ∀ i, (p i).Inf χ (x i) (y i))
    (H' : ∀ j, (q j).Inf χ (x' j) (y' j)) :
    MeromorphicEq (fun s => (∏ i, x i (s + z i)) * (∏ j, y' j (s + z' j)) * ∏ v ∈ S₀, ShiftedGammaProduct p z v (lch χ v) s / ShiftedGammaProduct q z' v (lch χ v) s)
      fun s => (∏ j, x' j (s + z' j)) * ∏ i, y i (s + z i) := by
  obtain ⟨A, Ad, e, a1, a2, a3⟩ := family_eulerProductFunctionalEquationData pt gl p z u H
  obtain ⟨A', Ad', e', b1, b2, b3⟩ := family_eulerProductFunctionalEquationData pt gl q z' u H'
  have fi := eventually_cofinite.1 (a2.and (b2.and E))
  obtain ⟨S, h1, h2, h3, h4⟩ := (a3.and (b3.and ((eventually_ge_atTop fi.toFinset).and (eventually_ge_atTop S₀)))).exists
  have c := h1.cmp h2 fun v hv => by
    obtain ⟨c1, c2, c3⟩ := not_not.1 (mt fi.mem_toFinset.2 fun m => hv (h3 m))
    exact ⟨funext fun s => by rw [(c1 s).1, (c2 s).1, c3], funext fun s => by rw [(c1 s).2, (c2 s).2, c3]⟩
  simp only [← a1, ← b1] at c
  have m := IsMeromorphicNowhereLocallyZero.prod S fun v _ => isMeromorphicNowhereLocallyZero_of_rational (familyGamma_rational_and_shift gl q z' (continuous_heckeChar_localChar χ v)).1
  have t := MeromorphicEq.prod (S \ S₀) fun v hv => h0 v (Finset.mem_sdiff.1 hv).2 _ (continuous_heckeChar_localChar χ v)
  filter_upwards [c, m.ne, t] with s c m t
  rw [← Finset.prod_sdiff h4] at m
  rw [← Finset.prod_sdiff h4, ← Finset.prod_sdiff h4, t] at c
  rw [Finset.prod_div_distrib, ← mul_div_assoc, div_eq_iff (right_ne_zero_of_mul m)]
  apply mul_left_cancel₀ (left_ne_zero_of_mul m)
  linear_combination c
theorem core (fe : RankinSelbergTheory.GlobalFunctionalEquation₂) : ∃ c : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, c v ≠ 0) ∧ (∀ᶠ v in cofinite, c v = 1) ∧
    (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (ShiftedGammaProduct p z v χ) fun s => c v * ShiftedGammaProduct q z' v χ s) ∧
    ∀ (χ : Hecke k) (x y : I → ℂ → ℂ) (x' y' : J → ℂ → ℂ), UH χ → (∀ i, (p i).Inf χ (x i) (y i)) →
      (∀ j, (q j).Inf χ (x' j) (y' j)) → MeromorphicEq (fun s => (∏ᶠ v, c v) * (∏ i, x i (s + z i)) * ∏ j, y' j (s + z' j))
        fun s => (∏ j, x' j (s + z' j)) * ∏ i, y i (s + z i) := by
  have fi := eventually_cofinite.1 ((eventually_familyGamma_eq_prod_tateGamma gl p z).and ((eventually_familyGamma_eq_prod_tateGamma gl q z').and E))
  have h0 : ∀ v ∉ fi.toFinset, ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (ShiftedGammaProduct p z v χ) (ShiftedGammaProduct q z' v χ) := fun v hv χ c => by
    obtain ⟨c1, c2, c3⟩ := not_not.1 (mt fi.mem_toFinset.2 hv)
    exact (c1 χ c).trans (c3 ▸ (c2 χ c).symm)
  generalize fi.toFinset = S at h0
  have inf : ∀ r : UnitaryCuspFormPair k, ∃ x y, ∀ χ, Fin0 χ → r.Inf χ x y := fun r => by
    obtain ⟨x, y, h⟩ := fe r.K _ _ r.a.f r.b.f r.a.2 r.b.2 r.ua r.ub
    obtain ⟨w₀⟩ : Nonempty (AutomorphicTensorProduct.Pl r.K) := ⟨(WeilDeligneTheory.ptP r.K inferInstance _ (Ideal.exists_maximal Zb).choose_spec).v⟩
    exact ⟨x, y, fun χ f => h _ _ r.ua (((gl _ _ r.b.f w₀ r.b.2).2.2.2.2.2.2.2.1 _).2 (isUnitaryHeckeCharacter_heckeCharCompNorm _ (isUnitaryHeckeCharacter_of_finiteOrder f)) r.ub)
      (same_self _) (same_tw _ (heckeCharCompNorm_infinite_eq_one _ f.2))⟩
  choose X Y hX using inf
  have f1 : Fin0 (Hecke.one k) := ⟨IsOfFinOrder.one, fun _ => rfl⟩
  have mX : IsMeromorphicNowhereLocallyZero fun s => (∏ i, X (p i) (s + z i)) * ∏ j, Y (q j) (s + z' j) :=
    ((Ent.prod _ fun i _ => Ent.shift ⟨(hX _ _ f1).1, (hX _ _ f1).2.2.1⟩ _).mul
      (Ent.prod _ fun i _ => Ent.shift ⟨(hX _ _ f1).2.1, (hX _ _ f1).2.2.2.1⟩ _)).mer
  obtain ⟨c, hc, -⟩ := sep k S (fun v χ s => ShiftedGammaProduct p z v χ s / ShiftedGammaProduct q z' v χ s)
    (fun s => ((∏ j, X (q j) (s + z' j)) * ∏ i, Y (p i) (s + z i)) / ((∏ i, X (p i) (s + z i)) * ∏ j, Y (q j) (s + z' j)))
    (fun v _ χ c => ⟨rat_div (familyGamma_rational_and_shift gl p z c).1 (familyGamma_rational_and_shift gl q z' c).1, fun u => MeromorphicEq.of_eq fun s => by
      rw [(familyGamma_rational_and_shift gl p z c).2, (familyGamma_rational_and_shift gl q z' c).2]⟩) fun χ f => by
      filter_upwards [glob_cmp pt gl E h0 (isUnitaryHeckeCharacter_of_finiteOrder f) (fun i => hX (p i) χ f) (fun j => hX (q j) χ f), mX.ne] with s a b
      rw [eq_div_iff b, mul_comm]; exact a
  refine ⟨fun v => if v ∈ S then c v else 1, fun v => ?_, S.eventually_cofinite_notMem.mono fun v h => if_neg h,
    fun v χ cχ => ?_, fun χ x y x' y' u H H' => ?_⟩
  · beta_reduce
    split_ifs with h
    exacts [(hc v h).1, one_ne_zero]
  · beta_reduce
    split_ifs with h
    · filter_upwards [(hc v h).2 χ cχ, (isMeromorphicNowhereLocallyZero_of_rational (familyGamma_rational_and_shift gl q z' cχ).1).ne] with s a b using (div_eq_iff b).1 a
    · simpa only [one_mul] using h0 v h χ cχ
  · have e : ∏ᶠ v, (fun v => if v ∈ S then c v else 1) v = ∏ v ∈ S, c v :=
      (finprod_eq_prod_of_mulSupport_subset _ (s := S) fun v hv => by_contra fun h => hv (if_neg h)).trans
        (Finset.prod_congr rfl fun v h => if_pos h)
    rw [e]
    filter_upwards [glob_cmp pt gl E h0 u H H', MeromorphicEq.prod S fun v h => (hc v h).2 _ (continuous_heckeChar_localChar χ v)] with s a b
    rw [← a, b]; ring
end BaseChangeAndInduction.SupportCharacterSeparation
namespace BaseChangeAndInduction
open SupportCharacterSeparation AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
theorem gammaComparisonOverExtensions_of_functionalEquation (fe : RankinSelbergTheory.GlobalFunctionalEquation₂) (pt : RankinSelbergTheory.Part) (gl : Glob) : GammaComparisonOverExtensions := by
  intro k _ I J _ _ p q E
  have z : ∀ {I : Type} [Fintype I] (p : I → UnitaryCuspFormPair k) v, MuS p 0 v = ∑ i, InducedTensorSatakeClass (p i) v := fun p v => by simp [MuS]
  obtain ⟨c, a1, a2, a3, a4⟩ := core pt gl (p := p) (q := q) (z := 0) (z' := 0) (by
    filter_upwards [E, eventually_all.2 fun i => good_ae gl (p i), eventually_all.2 fun i => good_ae gl (q i)] with v e G G'
    rw [z, z]
    refine eul_inj (fun a m => (Multiset.mem_sum.1 m).elim fun i h => mu_ne gl (G i) a h.2)
      (fun a m => (Multiset.mem_sum.1 m).elim fun i h => mu_ne gl (G' i) a h.2) (Polynomial.funext fun X => ?_)
    simpa only [ev_eul, ev_sum, eul_mu, Polynomial.eval_prod] using congrArg (Polynomial.eval X) e) fe
  refine ⟨c, a1, a2, fun v χ cχ => by
    have := a3 v χ cχ; unfold SupportCharacterSeparation.ShiftedGammaProduct at this; simpa only [Pi.zero_apply, add_zero] using this,
    fun χ x y x' y' u H H' => congrFun (MeromorphicEq.eq_of_cont ?_ ?_ ?_)⟩
  · simpa only [Pi.zero_apply, add_zero] using a4 χ x y x' y' u H H'
  · exact (continuous_const.mul (continuous_finsetProd _ fun i _ => (H i).1.continuous)).mul
      (continuous_finsetProd _ fun i _ => (H' i).2.1.continuous)
  · exact (continuous_finsetProd _ fun i _ => (H' i).1.continuous).mul (continuous_finsetProd _ fun i _ => (H i).2.1.continuous)
end BaseChangeAndInduction
end
end
