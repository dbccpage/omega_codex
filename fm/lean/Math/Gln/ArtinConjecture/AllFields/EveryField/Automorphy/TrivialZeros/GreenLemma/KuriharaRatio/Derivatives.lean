import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Vanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.EulerNormRelation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
open ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Gal RankInduction₂ GenericTwists
open MC (𝕆 𝔸 measureRingMap evAt)
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O B C G : Type} [CommRing O] [CommRing B] [CommRing C] [IsCNL B] [IsCNL C] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem int_linear {f : G → C} (c : IsCont C f) : IsLinearMap C fun μ : Iwasawa C G => int μ f := by
  refine ⟨fun μ ν => TrivialZeros₂.GenericTwists.Has.eq fun e => ?_, fun a μ => TrivialZeros₂.GenericTwists.Has.eq fun e => ?_⟩
  · filter_upwards [has_int μ c e, has_int ν c e] with U a b
    simpa [riemannSum_apply, mul_add, Finset.sum_add_distrib, add_sub_add_comm] using add_mem a b
  · filter_upwards [has_int μ c e] with U h
    simpa [riemannSum_apply, mul_sub, Finset.mul_sum, mul_left_comm] using Ideal.mul_mem_left _ a h

theorem leibniz {f ψ : G → C} (c : IsCont C f) (d : IsCont C ψ) (h : ∀ a b, f (a * b) = f a * ψ b + ψ a * f b) (μ ν : Iwasawa C G) :
    int (μ * ν) f = int μ f * int ν ψ + int μ ψ * int ν f := TrivialZeros₂.GenericTwists.Has.eq fun e => by
  classical
  filter_upwards [has_int μ c e, has_int ν c e, has_int μ d e, has_int ν d e, TrivialZeros₂.GenericTwists.uniform c e, TrivialZeros₂.GenericTwists.uniform d e] with U
  simp only [← Ideal.Quotient.eq, map_add, map_mul]
  intro a₁ a₂ a₃ a₄ u v
  simp only [← a₁, ← a₂, ← a₃, ← a₄, riemannSum_apply, map_mul]
  induction Iwasawa.proj U μ using Iwasawa.Level.induction with
  | add x y a b => simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, map_add, a, b]; ring
  | single g a =>
    induction Iwasawa.proj U ν using Iwasawa.Level.induction with
    | add x y a b => simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, map_add, a, b]; ring
    | single k b => rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul]; simp [-QuotientGroup.mk_mul, Finsupp.single_apply, u, v, h]; ring

theorem int_push {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {f : G → C} (c : IsCont C f) (π : H →ₜ* G) (μ : Iwasawa C H) :
    int (Iwasawa.push C π μ) f = int μ fun h => f (π h) := GenericTwists.Has.eq fun e => (uniform c e).mono fun U u => by
  classical
  have d : IsCont C fun h => f (π h) := c.comp π.continuous
  obtain ⟨V, l, v, a⟩ := ((eventually_le_atBot (U.comap π.toMonoidHom π.continuous)).and ((uniform d e).and (has_int μ d e))).exists
  simp only [← Ideal.Quotient.eq] at u v a ⊢
  replace l : ∀ g ∈ V, π g ∈ U := fun _ m => l m
  rw [← a, riemannSum_apply, riemannSum_apply, Iwasawa.proj_push π V U l]
  induction Iwasawa.proj V μ using Iwasawa.Level.induction with
  | add x y a b => simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib, map_add, a, b]
  | single g a => simp [Finsupp.single_apply, u, v]

theorem int_of {f : G → C} (c : IsCont C f) (g : G) : int (Iwasawa.of C g) f = f g :=
  GenericTwists.Has.eq fun e => (uniform c e).mono fun U u => by classical simpa [riemannSum_apply, Finsupp.single_apply] using u g

section
variable [PComplete p B] (ξ : G →ₜ* Multiplicative ℤ_[p]) (ψ : G →* Bˣ)
def IsResiduallyTrivial₂ : Prop := ∀ g, (ψ g).1 - 1 ∈ maximalIdeal B
def fn (g : G) : B := padicIntHom p B (ξ g).toAdd * ψ g
def der (θ : 𝔸 B G) : 𝕆 B := int θ fun g => algebraMap B _ (fn ξ ψ g)
theorem fn_mul (a b) : fn ξ ψ (a * b) = fn ξ ψ a * ψ b + ψ a * fn ξ ψ b := by simp only [fn, map_mul, toAdd_mul, map_add, Units.val_mul]; ring

variable {ψ} (s : IsResiduallyTrivial₂ ψ)
include s
theorem IsResiduallyTrivial₂.cont : IsCont B (fn ξ ψ) :=
  (IsCont.padic (PComplete.mem_maximalIdeal p B) (padicIntHom p B) (continuous_toAdd.comp (map_continuous ξ))).mul (isCont_small s)
theorem IsResiduallyTrivial₂.ev (θ : 𝔸 B G) : int θ (fun g => algebraMap B (𝕆 B) (ψ g)) = evAt ψ θ :=
  int_char θ (χ := (Units.map (algebraMap B (𝕆 B)).toMonoidHom).comp ψ) fun g => MC.𝕆.maximalIdeal_eq.ge (by
    simpa using Ideal.mem_map_of_mem (algebraMap B (𝕆 B)) (s g))
theorem IsResiduallyTrivial₂.ev_of (g : G) (b : B) : evAt ψ (Iwasawa.of _ g * algebraMap B _ b) = algebraMap B _ (ψ g * b) := by
  rw [map_mul, ← s.ev, int_of (isCont_𝕆 (isCont_small s)), Iwasawa.algebraMap_apply, evAt, ArtinAllFields.Pt.ofChr_algebraMap, map_mul]; rfl
theorem IsResiduallyTrivial₂.der_add (a b) : der ξ ψ (a + b) = der ξ ψ a + der ξ ψ b := (int_linear (isCont_𝕆 (s.cont ξ))).1 a b
theorem IsResiduallyTrivial₂.der_mul (a b) : der ξ ψ (a * b) = der ξ ψ a * evAt ψ b + evAt ψ a * der ξ ψ b := by
  rw [← s.ev, ← s.ev]; exact leibniz (isCont_𝕆 (s.cont ξ)) (isCont_𝕆 (isCont_small s)) (by simp [fn_mul]) a b
theorem IsResiduallyTrivial₂.der_of (g : G) (b : B) : der ξ ψ (Iwasawa.of _ g * algebraMap B _ b) = algebraMap B _ (padicIntHom p B (ξ g).toAdd) * algebraMap B _ (ψ g * b) := by
  have c := isCont_𝕆 (s.cont ξ)
  rw [mul_comm, Iwasawa.algebraMap_apply, ← Algebra.smul_def, der, (int_linear c).2, int_of c, fn, map_mul, map_mul, smul_eq_mul]; ring
end

theorem local_of_finite {f : C →+* B} (h : f.Finite) : IsLocalHom f :=
  ⟨fun a u => by_contra fun n => (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' f h.to_isIntegral (maximalIdeal B))).ge (x := a) n u⟩

section
variable (C) [Algebra C B] [Module.Finite C B]
variable (B) in
theorem pow_le (e : ℕ) : ∃ n : ℕ, ∀ a ∈ maximalIdeal B ^ n, a ∈ maximalIdeal C ^ e • (⊤ : Submodule C B) := by
  have : maximalIdeal B ≤ ((maximalIdeal C).map (algebraMap C B)).radical := by
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨le, _⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := C) P
      ((maximalIdeal.isMaximal C).eq_of_le Ideal.IsPrime.ne_top' (Ideal.map_le_iff_le_comap.1 le) ▸ inferInstance))).ge
  obtain ⟨n, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg this (IsNoetherian.noetherian _)
  exact ⟨n * e, fun a m => by rw [Ideal.smul_top_eq_map, Ideal.map_pow]; exact Ideal.pow_right_mono h e (by rwa [← pow_mul])⟩

theorem cont_down {f : G → B} (c : IsCont B f) : IsCont C f := isCont_iff_of_finite.2 fun e g => (pow_le B C e).elim fun n h =>
  (isCont_self_iff.1 c n g).mono fun _ m => by rw [ringJacobson_eq_maximalIdeal]; exact h _ m

theorem exists_sum [IsLocalHom (algebraMap C B)] (a : 𝕆 B) : ∃ (n : ℕ) (b : Fin n → B) (x : Fin n → 𝕆 C), a = ∑ i, algebraMap B _ (b i) * MC.𝕆.map (algebraMap C B) (x i) := by
  obtain ⟨n, β, sp⟩ := Module.Finite.exists_fin (R := C) (M := B)
  have (b : B) : ∃ x : Fin n → C, ∑ i, x i • β i = b ∧ ∀ e : ℕ, b ∈ maximalIdeal C ^ e • (⊤ : Submodule C B) → ∀ i, x i ∈ maximalIdeal C ^ e := by
    by_cases! h : ∀ e : ℕ, b ∈ maximalIdeal C ^ e • (⊤ : Submodule C B) → b ∈ maximalIdeal C ^ (e + 1) • (⊤ : Submodule C B)
    · have : b = 0 := IsCont.krull (A := C) Module.Finite.fg_top (by rw [ringJacobson_eq_maximalIdeal]; exact Nat.rec (by simp [Ideal.map_top]) h)
      exact ⟨0, by simp [this]⟩
    obtain ⟨e, m, n⟩ := h
    obtain ⟨x, hx, eq⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum (maximalIdeal C ^ e) β b).1 (by rwa [sp])
    exact ⟨x, by simpa [Finsupp.sum_fintype] using eq, fun k m i => Ideal.pow_le_pow_right
      (not_lt.1 fun l => n (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.succ_le_of_lt l)) m)) (hx i)⟩
  choose x eq small using this
  choose y hy using fun i => (MC.𝕆.exists_iff (c := fun k => x (a.coeff k) i)).2 fun e => (pow_le B C e).elim fun n h =>
    (MC.𝕆.exists_iff.1 ⟨a, fun _ => rfl⟩ n).mono fun k m => small _ e (h _ m) i
  exact ⟨n, β, y, MC.𝕆.ext fun k => (eq _).symm.trans (.trans (Finset.sum_congr rfl fun i _ => by
    rw [IsLinearMap.mk'_apply, GenericTwists.coeff_mul, MC.𝕆.coeff_map, hy, Algebra.smul_def, mul_comm]) (map_sum (MC.𝕆.isLinear_coeff k).mk' ..).symm)⟩

theorem exists_hom {R X : Type} [CommRing R] [Algebra C R] [CommRing X] [Algebra R X] (i : B →ₐ[C] R) (w : 𝕆 C →+* X) :
    letI H := Submodule.span R (Set.range fun a : 𝕆 C => (w a, fun k => algebraMap C R (a.coeff k)))
    (∀ v v' c, (v, c) ∈ H → (v', c) ∈ H → v = v') →
    ∃ J : 𝕆 B →+* X, (∀ b, J (algebraMap B _ b) = algebraMap R X (i b)) ∧ ∀ a, (J a, fun k => i (a.coeff k)) ∈ H := by
  have := local_of_finite (RingHom.finite_algebraMap.2 ‹Module.Finite C B›)
  set H := Submodule.span R (Set.range fun a : 𝕆 C => (w a, fun k => algebraMap C R (a.coeff k)))
  intro un
  obtain ⟨c, hc⟩ : ∃ c : 𝕆 B →+ ℤ → R, ∀ a, c a = fun k => i (a.coeff k) :=
    ⟨.mk' (fun a k => i (a.coeff k)) fun a b => funext fun k => by simp [(MC.𝕆.isLinear_coeff k).1], fun _ => rfl⟩
  have gen (b x) : (i b • w x, c (algebraMap B _ b * MC.𝕆.map (algebraMap C B) x)) ∈ H := by
    simp only [hc, GenericTwists.coeff_mul, MC.𝕆.coeff_map, map_mul, i.commutes]; exact H.smul_mem (i b) (Submodule.subset_span ⟨x, rfl⟩)
  have ex (a) : ∃ v, (v, c a) ∈ H := by
    obtain ⟨n, b, x, rfl⟩ := exists_sum C a
    exact ⟨∑ l, i (b l) • w (x l), by rw [map_sum, prod_mk_sum]; exact H.sum_mem fun _ _ => gen _ _⟩
  obtain ⟨J, h⟩ : ∃ J : 𝕆 B →+ X, ∀ a, (J a, c a) ∈ H := by
    choose J h using ex
    exact ⟨.mk' J fun a b => un _ _ _ (h _) (by rw [map_add]; exact H.add_mem (h a) (h b)), h⟩
  have e (b x) := un _ _ _ (h _) (gen b x)
  have alg (b) : J (algebraMap B _ b) = algebraMap R X (i b) := by simpa [Algebra.smul_def] using e b 1
  refine ⟨.mk' ⟨⟨J, by simpa using alg 1⟩, fun a a' => ?_⟩ J.map_add, alg, fun a => hc a ▸ h a⟩
  obtain ⟨n, b, x, rfl⟩ := exists_sum C a
  obtain ⟨n', b', x', rfl⟩ := exists_sum C a'
  simp only [Finset.sum_mul_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_mul_mul_comm, ← map_mul, ← map_mul, e, e, e, map_mul, map_mul, smul_mul_smul_comm]
end

variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} [Algebra E.Λ B] [Module.Finite E.Λ B] (i : B →ₐ[E.Λ] R)

variable (p) in
theorem exists_integ : ∃ J : 𝕆 B →+* R ⊗[E.κ] E.W, (∀ b, IsUnit (i b) → IsUnit (J (algebraMap B _ b))) ∧ ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    (θ : 𝔸 B G) {f}, IsCont B f → integ (i ∘ meas θ) (fun g => i (f g)) = J (int θ fun g => algebraMap B _ (f g)) := by
  obtain ⟨J, alg, h⟩ := exists_hom E.Λ (X := R ⊗[E.κ] E.W) i (inW R) fun _ _ _ a b => hasCoeff_unique a b
  refine ⟨J, fun b u => alg b ▸ RingHom.isUnit_map _ u, fun θ f c => integ_eq (h _) (Submodule.fg_range i.toLinearMap) fun e k => ?_⟩
  clear h alg J
  obtain ⟨n, le⟩ := pow_le B E.Λ e
  filter_upwards [has_int θ (isCont_𝕆 c) n] with U m
  have := IsCont.map_mem_smul i.toLinearMap (P := i.toLinearMap.range) (fun x _ => ⟨x, rfl⟩) (le ((MC.𝕆.isLinear_coeff k).mk' _ _) (GenericTwists.coeff_mem m k))
  simp only [riemannSum_apply, map_sub, map_sum] at this
  simp only [IsLinearMap.mk'_apply, GenericTwists.coeff_mul, AlgHom.toLinearMap_apply, map_mul] at this
  simpa only [finsum_eq_sum_of_fintype, Function.comp_apply, meas, MC.co, QuotientGroup.out_eq'] using this

theorem exists_common [Algebra E.Λ C] [Module.Finite E.Λ C] (i' : C →ₐ[E.Λ] R) : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : Algebra E.Λ A)
    (_ : Module.Finite E.Λ A) (v : A →ₐ[E.Λ] R) (f : _) (f' : _), Function.Injective v ∧ i = v.comp f ∧ i' = v.comp f' := by
  obtain ⟨A, fin, a, a'⟩ : ∃ A : Subalgebra E.Λ R, Module.Finite E.Λ A ∧ (∀ x, i x ∈ A) ∧ ∀ x, i' x ∈ A :=
    let m := Algebra.TensorProduct.productMap i i'
    ⟨m.range, .of_surjective m.rangeRestrict.toLinearMap m.rangeRestrict_surjective, fun x => ⟨x ⊗ₜ 1, by simp [m]⟩, fun x => ⟨1 ⊗ₜ x, by simp [m]⟩⟩
  suffices ∀ (A : Type) [CommRing A] (f : E.Λ →+* A) (r : A →+* E.κ), f.Finite → (∀ x, r x = 0 → IsNilpotent x) → IsCNL A from
    ⟨A, _, this A _ (R.r.toRingHom.comp A.val.toRingHom) (RingHom.finite_algebraMap.2 fin) fun x z =>
      (IsNilpotent.map_iff (f := A.val) Subtype.val_injective).1 (Form.nil_of_r z), _, fin, A.val, i.codRestrict A a, i'.codRestrict A a', Subtype.val_injective, rfl, rfl⟩
  intro A _ f r fin nil
  have := RingHom.ker_isPrime r
  have := isCNL_of_finite_of_isDomain _ ((RingHom.Finite.of_surjective (Ideal.Quotient.mk (RingHom.ker r)) Ideal.Quotient.mk_surjective).comp fin)
  have := isLocalHom_of_le_jacobson_bot (RingHom.ker r) fun x m => Ideal.radical_le_jacobson (nil x m)
  have := (Ideal.Quotient.mk (RingHom.ker r)).domain_isLocalRing
  exact isCNL_of_finite_of_isLocalRing f fin

theorem der_model [IsScal p O] [PComplete p B] {D : Setting p} (k : Kind O D) {T n} {y : MatRep D.K.G (Fin (n + 1)) B} (h : MC.Small T y) {x : D.K.G → Mat n R}
    (e : ∀ g, (y g).map i = k.rep x g) {ψ : T.LevelClassGroup →* Bˣ} (s : IsResiduallyTrivial₂ ψ) :
    letI θ := i ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B).comp ((algebraMap O E.Λ).comp k.j)) y T)
    integ θ (fun g => i (ψ g)) = 0 → ∃ u, IsUnit u ∧ ∀ ξ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], integ (k.KuriharaMeasure T x) (fun g => i (fn ξ ψ g)) = integ θ (fun g => i (fn ξ ψ g)) * u := by
  let P (θ : Meas R T.LevelClassGroup) := ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : PComplete p B) (_ : Algebra E.Λ B) (i : B →ₐ[E.Λ] R) (y : MatRep D.K.G (Fin (n + 1)) B),
    Module.Finite E.Λ B ∧ MC.Small T y ∧ (∀ g, (y g).map i = k.rep x g) ∧ θ = i ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B).comp ((algebraMap O E.Λ).comp k.j)) y T)
  obtain ⟨C, _, _, _, _, i', y', _, h', e', eq⟩ : P (k.KuriharaMeasure T x) := Classical.epsilon_spec (p := P) ⟨_, B, _, ‹_›, ‹_›, _, i, y, ‹_›, h, e, rfl⟩
  obtain ⟨A, _, _, _, fin, v, f, f', inj, rfl, rfl⟩ := exists_common i i'
  have := local_of_finite (RingHom.finite_algebraMap.2 fin)
  have : PComplete p A := .of_mem (maximalIdeal _) (by simpa using map_nonunit (algebraMap E.Λ A) _ (PComplete.mem_maximalIdeal p E.Λ))
  generalize (algebraMap O E.Λ).comp k.j = j at eq ⊢
  have key {B : Type} [CommRing B] [IsCNL B] [PComplete p B] [Algebra E.Λ B] (f : B →ₐ[E.Λ] A) {y : MatRep D.K.G (Fin (n + 1)) B} (h : MC.Small T y) :
      IsLocalHom f.toRingHom ∧ ∃ θ, v.comp f ∘ meas (MC.Xi D.B k.t ((algebraMap E.Λ B).comp j) y T) = v ∘ meas θ ∧
        Associated θ (MC.Xi D.B k.t ((algebraMap E.Λ A).comp j) (y.map f.toRingHom) T) := by
    have c : f.toRingHom.comp (algebraMap E.Λ B) = _ := f.comp_algebraMap
    have l := local_of_finite (RingHom.Finite.of_comp_finite (g := f.toRingHom) (f := algebraMap E.Λ B) (c ▸ RingHom.finite_algebraMap.2 fin))
    obtain ⟨b, ub, H⟩ := MC.Xi_map D.B k.t ((algebraMap E.Λ B).comp j) h le_rfl f.toRingHom
    obtain ⟨u, uu, H⟩ := H T le_rfl
    refine ⟨l, _, congrArg (v ∘ ·) (TrivialZeroProductFormula.meas_amap_eq_comp f.toRingHom _).symm, ?_⟩
    rw [H, ← RingHom.comp_assoc, c]; exact associated_unit_mul_left _ _ ((uu.map _).mul (ub.map _))
  obtain ⟨l, θ, a, b⟩ := key f h
  obtain ⟨-, θ', a', b'⟩ := key f' h'
  rw [show y'.map f'.toRingHom = y.map f.toRingHom from MonoidHom.ext fun g => Matrix.map_injective inj ((e' g).trans (e g).symm)] at b'
  obtain ⟨u, rfl⟩ := b.trans b'.symm
  rw [eq, a, a']
  obtain ⟨J, -, H⟩ := exists_integ p v
  have c := (isCont_small s).localHom f.toRingHom
  refine fun z => ⟨_, J.isUnit_map ((evAt ((Units.map f.toRingHom.toMonoidHom).comp ψ)).isUnit_map u.isUnit), fun ξ => ?_⟩
  have d := (s.cont ξ).localHom f.toRingHom
  have fin {X : Type} [CommRing X] (J : 𝕆 A →+* X) {a b c d e b' x y} (h : e = a * b + c * d) (z : J c = 0) (hb : b = b') (hx : x = J e) (hy : y = J a) : x = y * J b' := by
    rw [hx, hy, h, map_add, map_mul, map_mul, z, zero_mul, add_zero, hb]
  exact fin J (leibniz (isCont_𝕆 d) (isCont_𝕆 c) (by simp [fn_mul]) θ u) ((H θ c).symm.trans z)
    (IsResiduallyTrivial₂.ev (ψ := (Units.map f.toRingHom.toMonoidHom).comp ψ) (fun g => by simpa using map_nonunit f.toRingHom _ (s g)) _) (H _ d) (H _ d)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.KuriharaRatioDerivatives
