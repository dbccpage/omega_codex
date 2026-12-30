import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
theorem triple_relations_transfer {C K B B' : Type} [Field C] [Group K] [Ring B] [Ring B'] [Algebra C B] [Algebra C B'] {P : Subalgebra C (B × B')} {r : K →* B} {ρ : K →* B'} {N : B' → Prop} (n : ∀ x y, x ∈ groupSpanSubalgebra C r → (x, y) ∈ P → N y)
    (h : ∀ k, (r k, ρ k) ∈ P) {E F E' F'} (e : (E, E') ∈ P) (f : (F, F') ∈ P) (a : ∀ k, E * r k - r k * E ∈ groupSpanSubalgebra C r ∧ F * r k - r k * F ∈ groupSpanSubalgebra C r)
    (b : (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra C r) (c : (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ groupSpanSubalgebra C r) :
    (∀ k, N (E' * ρ k - ρ k * E') ∧ N (F' * ρ k - ρ k * F')) ∧ N ((E' * F' - F' * E') * E' - E' * (E' * F' - F' * E') - 2 • E') ∧ N ((E' * F' - F' * E') * F' - F' * (E' * F' - F' * E') + 2 • F') :=
  have g := sub_mem (mul_mem e f) (mul_mem f e)
  ⟨fun k => ⟨n _ _ (a k).1 (sub_mem (mul_mem e (h k)) (mul_mem (h k) e)), n _ _ (a k).2 (sub_mem (mul_mem f (h k)) (mul_mem (h k) f))⟩,
    n _ _ b (sub_mem (sub_mem (mul_mem g e) (mul_mem e g)) (nsmul_mem e 2)), n _ _ c (add_mem (sub_mem (mul_mem g f) (mul_mem f g)) (nsmul_mem f 2))⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (Ψ : U →* ℂ_[p]⟦X⟧)
def leC (d : ℕ) : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap ℂ_[p] (↑) ∘ₗ (coeff d).compLeft U ∘ₗ (ContinuousTwistedCocycles Ψ).subtype.restrictScalars ℂ_[p]
variable {Ψ} {W : Submodule ℂ_[p] (Q → ℂ_[p])} {m : ℕ}
theorem le_w {J : Type} (b : Basis J ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)) (h : ∀ j, ∀ d < m, leC Ψ d (b j) ∈ W) (a) : ∀ d < m, leC Ψ d a ∈ W := by
  induction b.mem_span a using Submodule.span_induction with
  | mem _ s => exact s.elim fun j e => e ▸ h j
  | zero => simp
  | add _ _ _ _ s t => exact fun d l => map_add (leC Ψ d) _ _ ▸ add_mem (s d l) (t d l)
  | smul r a _ s =>
    intro d l
    rw [show leC Ψ d (r • a) = ∑ v ∈ Finset.HasAntidiagonal.antidiagonal d, coeff v.1 r • lec a.1 v.2 from lex_ext _ (fun y => by simp [lec, lex_in, coeff_mul]) fun y n => by simp [lec, lex_out _ n]]
    exact sum_mem fun v o => W.smul_mem _ (s _ (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 o; omega))
variable (w : ∀ a, ∀ d < m, leC Ψ d a ∈ W)
def leP : Subalgebra ℂ_[p] (End ℂ_[p] W × End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)) where
  carrier := {y | ∀ a d l, y.1 ⟨_, w a d l⟩ = ⟨_, w (y.2 a) d l⟩}
  mul_mem' s t a d l := (congrArg _ (t a d l)).trans (s _ d l)
  add_mem' s t a d l := (congrArg₂ (· + ·) (s a d l) (t a d l)).trans (Subtype.ext (map_add (leC Ψ d) _ _).symm)
  algebraMap_mem' _ _ d _ := Subtype.ext (map_smul (leC Ψ d) _ _).symm
theorem le_ap {K I : Type} [Group K] (z : I → U) {r : K →* End ℂ_[p] W} {ρ : K →* End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)} (h : ∀ k, (r k, ρ k) ∈ leP w) {x y} (s : x ∈ groupSpanSubalgebra ℂ_[p] r) (t : (x, y) ∈ leP w) :
    ∃ y' ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ), ∀ a i, X ^ m ∣ leI z Ψ ((y - y') a) i := by
  obtain ⟨v, ⟨b, c⟩, rfl⟩ := mem_submodule_of_mem_groupSpanSubalgebra (D := ((leP w).toSubmodule ⊓ ((Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)).restrictScalars ℂ_[p]).comap (LinearMap.snd _ _ _)).map (LinearMap.fst _ _ _))
    (fun k => ⟨_, ⟨h k, Submodule.subset_span ⟨k, rfl⟩⟩, rfl⟩) s
  exact ⟨_, c, fun a i => X_pow_dvd_iff.2 fun d l => (lex_in _ (z i)).symm.trans ((congrFun (congrArg Subtype.val (sub_mem t b a d l)) _).symm.trans (sub_self _))⟩
omit w in
theorem le_cst (s2 : S2) {K : Subgroup (MulAut Q)} {I : Type} [Fintype I] {z : I → U} (inj : Function.Injective (leI z Ψ)) [Free ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)] [Module.Finite ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)] (pq : ∀ (c : ContinuousTwistedCocycles Ψ) d, IsPolynomialAlongLayer (lec c.1 d))
    {e f : MulAut Q →₀ ℂ_[p]} {E F : End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)} (e1 : ∀ c d, lec (E c).1 d = lw e (lec c.1 d)) (f1 : ∀ c d, lec (F c).1 d = lw f (lec c.1 d)) {ρ : K →* End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)}
    (r1 : ∀ k ∈ commutator K, IsNilpotent (ρ k - 1)) (r2 : ∀ k c d, lec (ρ k c).1 d = lec c.1 d ∘ ⇑k.1⁻¹) (iw : ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (ρ : K →* End ℂ_[p] W) (E F : End ℂ_[p] W),
      (∀ φ ∈ S, φ ∈ W) ∧ (∀ k φ, (ρ k φ).1 = φ.1 ∘ ⇑k.1⁻¹) ∧ (∀ φ, (E φ).1 = lw e φ.1 ∧ (F φ).1 = lw f φ.1) ∧ (∀ k, E * ρ k - ρ k * E ∈ groupSpanSubalgebra ℂ_[p] ρ ∧ F * ρ k - ρ k * F ∈ groupSpanSubalgebra ℂ_[p] ρ) ∧
      (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra ℂ_[p] ρ ∧ (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ groupSpanSubalgebra ℂ_[p] ρ) : ∃ n : ℤ, LinearMap.trace _ _ (leT E F) = n := by
  let v := Free.chooseBasis ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)
  choose W r A C w1 w3 w4 w6 w7 w8 using fun m : ℕ => iw ((Finset.univ ×ˢ Finset.range m).image fun j => lec (v j.1).1 j.2) fun φ o => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 o
    exact pq _ _
  have w m := le_w v (W := W m) (m := m) fun j d l => w1 m _ (Finset.mem_image_of_mem _ (a := (j, d)) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 l⟩))
  have o m k : (r m k, ρ k) ∈ leP (w m) := fun a d l => Subtype.ext ((w3 _ _ _).trans (r2 k a d).symm)
  have e' m : (A m, E) ∈ leP (w m) := fun a d l => Subtype.ext ((w4 _ _).1.trans (e1 a d).symm)
  have f' m : (C m, F) ∈ leP (w m) := fun a d l => Subtype.ext ((w4 _ _).2.trans (f1 a d).symm)
  have t m := triple_relations_transfer (N := fun y => ∃ y' ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ), ∀ a i, X ^ m ∣ leI z Ψ ((y - y') a) i) (fun _ _ => le_ap (w m) z (o m)) (o m) (e' m) (f' m) (w6 m) (w7 m) (w8 m)
  have kr {y} := krull_end_mem_of_forall_pow_dvd_sub (Y := y) (D := Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) _ X_prime.not_isUnit inj
  have := algebraRat.charZero ℂ_[p]⟦X⟧
  exact le_int s2 ρ rfl r1 (fun k => ⟨kr fun m => ((t m).1 k).1, kr fun m => ((t m).1 k).2⟩) (kr fun m => (t m).2.1) (kr fun m => (t m).2.2)
end
theorem trace_eq_pow_four_mul_of_pair_mem {C R n : Type} [CommRing C] [CommRing R] [Algebra C R] [Fintype n] [DecidableEq n] {P : Subalgebra C (R × R)} (fn : ∀ v, (0, v) ∈ P → v = 0) {A B A' B' : Matrix n n R} (a : ∀ i j, (A i j, A' i j) ∈ P) (b : ∀ i j, (B i j, B' i j) ∈ P)
    {d d' : R} (pd : (d, d') ∈ P) {k : ℤ} (h : (leT A B).trace = d ^ 4 * k) : (leT A' B').trace = d' ^ 4 * k := by
  have t (φ : P →+* R) := (AddMonoidHom.map_trace φ _).trans (congrArg Matrix.trace (ringHom_map_binaryExpression (φ.mapMatrix (m := n)) (.of fun i j => ⟨_, a i j⟩) (.of fun i j => ⟨_, b i j⟩)))
  have t1 := (t ((RingHom.fst _ _).comp P.val.toRingHom)).trans h
  refine (t ((RingHom.snd _ _).comp P.val.toRingHom)).symm.trans (sub_eq_zero.1 (fn _ ?_))
  rw [← sub_eq_zero.2 t1]
  generalize Matrix.trace (R := P) (n := n) _ = τ
  exact sub_mem τ.2 (mul_mem (pow_mem pd 4) (intCast_mem P k))
theorem le_of (hl : LogarithmsOnPolynomialFunctions) (s2 : S2) (_ : LeafTranslationRingHom) (la : LA) : IndexInvariantUnderTwist := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f U hs op K le B ζ ch x nm s3 _ ku hx xB xe xf s cs sx
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U op
  have ub := ub_of_uv h2 u
  have cx := hx.1.comp (continuous_subtype_val (p := (· ∈ U)))
  have ax (a b : U) : x ↑(a * b) = x a + x b := hx.2.2 _ a.2 _ b.2
  by_cases x0 : ∀ i, x (z i) = 0
  · have := le_inj ub (1 : U →* ℂ_[p]) (a₁ := ⟨_, Submodule.subset_span ⟨cx, fun a b => by simpa using ax a b⟩⟩) (a₂ := 0) (funext x0)
    rw [show s = 1 from MonoidHom.ext fun y => sx y (congrFun (congrArg Subtype.val this) y), mul_one]
  obtain ⟨i, x0⟩ := not_forall.1 x0
  have tp s (cs : s ∈ FiniteOrderCharacters₂ p U) (sx : ∀ t : U, x t = 0 → s t = 1) := have o := ku (ζ * s) (IsLocallyConstant.mul ch cs) fun b m => by rw [MonoidHom.mul_apply, sx b (xB b m), mul_one]
    And.intro o.1 (normalizing_triple_on_cocycles hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f U hs op K le _ (IsLocallyConstant.mul ch cs) nm s3 o.1 o.2 (.of_injective _ (le_inj ub _)))
  have iw S := normalizing_triple_on_polynomial_functions hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f K le S hs nm s3
  have lG := leafAction_condition_of_nodalCurveReduction hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7
  replace la := la p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h z χ x
  have ct : ∀ k ∈ K, Continuous k := fun k m => (le m).elim fun j o => o ▸ (h7 j).1
  have cr := exists_characteristic_le_of_isProPSurfaceGroup h2 h3
  generalize κ.range = G at *
  have eG k m := hs k (Finset.mem_union_left _ m)
  have fG k m := hs k (Finset.mem_union_right _ m)
  have cs' : ζ * s ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.mul ch cs
  obtain ⟨ev, k, q⟩ := le_ev ub cx ax ch
  obtain ⟨ev', k', q'⟩ := le_ev ub cx ax cs'
  obtain ⟨E, e1⟩ := le_op op cr ch (Ψ := ev.toMonoidHom.comp χ) (fun k m => lG k (eG k m)) hx q xe
  obtain ⟨F, f1⟩ := le_op op cr ch (Ψ := ev.toMonoidHom.comp χ) (fun k m => lG k (fG k m)) hx q xf
  obtain ⟨E', e2⟩ := le_op op cr cs' (Ψ := ev'.toMonoidHom.comp χ) (fun k m => lG k (eG k m)) hx q' xe
  obtain ⟨F', f2⟩ := le_op op cr cs' (Ψ := ev'.toMonoidHom.comp χ) (fun k m => lG k (fG k m)) hx q' xf
  obtain ⟨-, -, _, _, -, -, t1⟩ := mul_one ζ ▸ tp 1 (IsLocallyConstant.const 1) fun _ _ => rfl
  obtain ⟨-, -, _, _, -, -, t2⟩ := tp s cs sx
  rw [← le_fib h1 h2 u k q x0 e1 f1 t1, ← le_fib h1 h2 u k' q' x0 e2 f2 t2]
  obtain ⟨_, _⟩ := le_fr h2 u (ev.toMonoidHom.comp χ)
  obtain ⟨_, _⟩ := le_fr h2 u (ev'.toMonoidHom.comp χ)
  obtain ⟨ρ, r1, r2⟩ := le_act h1 h2 u k q x0 ch hx ct fun s a b => (tp s a b).imp_right fun ⟨ρ, _, _, o⟩ => ⟨ρ, o.1.1, o.2.1⟩
  obtain ⟨n, hn⟩ := le_cst s2 (le_inj ub _) (fun c => cocycle_coeff_polynomial op cr ch (le_c0 q) c.2) e1 f1 r1 r2 fun S o => by
    obtain ⟨W, r, _, A, C, w1, -, -, rfl, w3, w4, -, w⟩ := iw S o
    exact ⟨W, _, A, C, w1, fun k => w3 _, w4, w⟩
  clear iw tp ku h5 h6 h7 s3 nm hl t1 t2 r1 r2
  have := ub.1
  obtain ⟨R, P, fn, -, pχ, pa⟩ := leaf_translation_ring_map cx ax cs sx (Ψ := ev.toMonoidHom.comp χ) (Ψ' := ev'.toMonoidHom.comp χ) q q'
  obtain ⟨c, l, o⟩ := exists_universal_cocycles h1 h2 u i.swap
  obtain ⟨N, n1, n2⟩ := le_ord ub ch cs'
  have pd : (ev (leD p h i.swap), ev' (leD p h i.swap)) ∈ P := by
    have := sub_mem (pχ (z i)) (one_mem P)
    cases i
    · simpa [u.2.2.2, Prod.one_eq_mk, leD] using this
    · simpa [u.2.2.2, Prod.one_eq_mk, leD] using neg_mem this
  have lm {Ψ : U →* ℂ_[p]⟦X⟧} {θ} {T : End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)} (t : ∀ c d, lec (T c).1 d = lw θ (lec c.1 d)) c : leM (leI z Ψ) c T = .of fun y j => leL θ (c j).1 (z y) :=
    Matrix.ext fun y j => PowerSeries.ext fun d => (lex_in (fun t => coeff d ((T (c j)).1 t)) _).symm.trans ((congrFun (t _ d) _).trans (coeff_mk d fun d => lw θ (lec (c j).1 d) (z y)).symm)
  have pm (θ : MulAut Q →₀ ℂ_[p]) (m : ∀ k ∈ θ.support, k ∈ G) y j : (leL θ (ev ∘ c j) (z y), leL θ (ev' ∘ c j) (z y)) ∈ P := by
    rw [le_sum, le_sum, prod_mk_sum]
    refine sum_mem fun γ s => P.smul_mem (x := (mk fun d => lg γ (lec (ev ∘ c j) d) (z y), mk fun d => lg γ (lec (ev' ∘ c j) d) (z y))) ?_ _
    obtain ⟨_, β, M, b1, b2⟩ := la R N (c j) (z y) u hx (l j) γ (m γ s)
    have b3 (v : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧) (ψ : U →* ℂ_[p]) k n (q : ∀ t, v (χ t) = ψ t • rescale (x t) (exp ℂ_[p])) : (mk fun d => lg γ (lec (v ∘ c j) d) (z y)) = β.sum fun t g => v (χ t) * g :=
      PowerSeries.ext fun d => (coeff_mk ..).trans ((b2 v ψ k n fun t d => by rw [← coeff_def rfl, q, coeff_smul_rescale_exp]).2 (.single () d))
    rw [b3 _ _ k n1 q, b3 _ _ k' n2 q']
    exact pa β fun t => ⟨M, fun d => by simpa using (b1 t (.single () d)).2⟩
  have i1 := le_tt _ _ (o ev k) E F
  have i2 := le_tt _ _ (o ev' k') E' F'
  rw [lm e1, lm f1, hn] at i1
  rw [lm e2, lm f2] at i2
  rw [hn, mul_left_cancel₀ (pow_ne_zero 4 (show ev' (leD p h i.swap) ≠ 0 from fun o => le_nz u q' x0 (by rw [o, map_zero]))) (i2.symm.trans (trace_eq_pow_four_mul_of_pair_mem fn (pm e eG) (pm f fG) pd i1))]
end ProPGrothendieck.VirtuallySolubleAction
