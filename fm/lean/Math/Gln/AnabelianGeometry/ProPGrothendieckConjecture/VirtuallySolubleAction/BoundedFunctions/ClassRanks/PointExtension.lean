import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.EigenvaluesFromCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part01

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Function Polynomial MatrixRepresentation TrivSqZeroExt
open scoped Classical
variable {Γ R S S' A B Ω k : Type} [Monoid Γ] [CommRing R] [CommRing S] [CommRing S'] [CommRing A] [CommRing B] [Field Ω] [Field k]
def isDerivationAlong₃ (π : S →+* S') (d : S →+ S') : Prop := ∀ x y, d (x * y) = π x * d y + d x * π y
theorem isDerivationAlong₃.cp {π : S →+* S'} {d} (h : isDerivationAlong₃ π d) (f : S' →+* R) (e : A →+* S) : isDerivationAlong₃ (f.comp (π.comp e)) (f.toAddMonoidHom.comp (d.comp e.toAddMonoidHom)) := fun x y => by simp [h _ _]
theorem isDerivationAlong₃.one {π : S →+* S'} {d} (h : isDerivationAlong₃ π d) : d 1 = 0 := by simpa using h 1 1
theorem isDerivationAlong₃.dh {π : S →+* S'} {d} (h : isDerivationAlong₃ π d) : ∃ e : S →+* DualNumber S', ∀ x, (e x).fst = π x ∧ (e x).snd = d x :=
  ⟨⟨⟨⟨fun x => inl (π x) + inr (d x), by simp [h.one]⟩, fun x y => by ext <;> simp [h x y, mul_comm]⟩, by simp, fun x y => by ext <;> simp⟩, by simp⟩
theorem isDerivationAlong_snd_of_dualNumber (e : S →+* DualNumber S) (h : ∀ x, (e x).fst = x) : isDerivationAlong₃ (.id S) ((sndHom S S).toAddMonoidHom.comp e.toAddMonoidHom) := fun x y => by simp [h, mul_comm]
theorem exists_derivation_extension_of_injective [CharZero Ω] {f : R →+* Ω} (i : Injective f) {D} (h : isDerivationAlong₃ (.id R) D) : ∃ D', isDerivationAlong₃ (.id Ω) D' ∧ ∀ r, D' (f r) = f (D r) := by
  obtain ⟨e, q⟩ := (h.cp f (.id R)).dh
  obtain ⟨t, u, v⟩ := exists_ringHom_section_extending (fstHom Ω Ω Ω).toRingHom (fun x => ⟨inl x, rfl⟩) ⟨2, by
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun a (m : a.fst = 0) b (n : b.fst = 0) => show a * b = 0 by ext <;> simp [m, n]⟩ (fun b n => isUnit_iff_isUnit_fst.2 (Ne.isUnit n)) e fun a o => by
      rw [(map_eq_zero_iff _ i).1 ((q a).1.symm.trans o), map_zero]
  exact ⟨_, isDerivationAlong_snd_of_dualNumber t u, fun r => ((congrArg (fun z => (t z).snd) (q r).1).symm.trans (congrArg snd (v r))).trans (q r).2⟩
theorem t0_sep [CharZero k] (f : R →+* k) (y : k) (g : R[X]) (n : g.map f ≠ 0) (z : g.eval₂ f y = 0) : ∃ g : R[X], g.eval₂ f y = 0 ∧ (derivative g).eval₂ f y ≠ 0 := by
  induction r : (g.map f).natDegree using Nat.strong_induction_on generalizing g with | _ r ih
  subst r
  by_cases o : (derivative g).eval₂ f y = 0
  · have : (g.map f).natDegree ≠ 0 := fun q => n (by rw [eval₂_eq_eval_map, eq_C_of_natDegree_eq_zero q, eval_C] at z; rw [eq_C_of_natDegree_eq_zero q, z, C_0])
    exact ih _ (derivative_map g f ▸ natDegree_derivative_lt this) _ (derivative_map g f ▸ mt derivative_eq_zero.1 this) o rfl
  · exact ⟨g, z, o⟩
theorem derivation_eq_of_algebraic_root [CharZero k] {f : R →+* S} {f' : R →+* S'} {π : S →+* k} {π' : S' →+* k} {d d'} (h : isDerivationAlong₃ π d) (h' : isDerivationAlong₃ π' d') (e : ∀ r, π (f r) = π' (f' r)) (e' : ∀ r, d (f r) = d' (f' r)) (z : ∀ x, π x = 0 → d x = 0) (z' : ∀ x, π' x = 0 → d' x = 0)
    {x y} (o : π x = π' y) (g : R[X]) (n : g.map (π'.comp f') ≠ 0) (r : g.eval₂ f' y = 0) : d x = d' y := by
  obtain ⟨g, u, v⟩ := t0_sep _ (π' y) g n (by rw [← hom_eval₂, r, map_zero])
  have a : ∀ g : R[X], π (g.eval₂ f x) = π' (g.eval₂ f' y) := fun g => by rw [hom_eval₂, hom_eval₂, o, RingHom.ext (f := π.comp f) (g := π'.comp f') e]
  have : ∀ g : R[X], d (g.eval₂ f x) - d' (g.eval₂ f' y) = π' ((derivative g).eval₂ f' y) * (d x - d' y) := fun g => by
    induction g using Polynomial.induction_on with
    | C => simp [e']
    | add _ _ u v => simp only [eval₂_add, map_add]; linear_combination u + v
    | monomial n c i =>
      rw [pow_succ, ← mul_assoc]
      generalize C c * X ^ n = q at i
      simp only [eval₂_mul, eval₂_X, derivative_mul, derivative_X, eval₂_add, mul_one, h _ _, h' _ _, a, o, map_add, map_mul]
      linear_combination π' y * i
  rw [← hom_eval₂] at u v
  have := this g
  rw [z _ ((a g).trans u), z' _ u, sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at this
  exact this.resolve_left v
theorem prime_dvd_derivation_of_logarithmic [IsDomain B] [WfDvdMonoid B] {d} (h : isDerivationAlong₃ (.id B) d) {ϖ τ : B} (p : Prime ϖ) (n : τ ≠ 0) (a : ϖ ∣ τ) (b : τ ∣ d τ) (c : ∀ n : ℕ, ϖ ∣ n → n = 0) (z) (m : ϖ ∣ z) : ϖ ∣ d z := by
  obtain ⟨e, u, o, rfl⟩ := WfDvdMonoid.max_power_factor n p.irreducible
  obtain _ | e := e
  · simp [o] at a
  have : ∀ e : ℕ, d (ϖ ^ (e + 1)) = (e + 1 : ℕ) * ϖ ^ e * d ϖ := fun e => by
    induction e with
    | zero => simp
    | succ e i => rw [pow_succ, h, i]; simp; ring
  obtain ⟨w, b⟩ := b
  obtain ⟨z, rfl⟩ := m
  rw [h, this] at b
  have : ϖ ∣ (e + 1 : ℕ) * (u * d ϖ) := ⟨u * w - d u, mul_left_cancel₀ (pow_ne_zero e p.ne_zero) (by simp only [RingHom.id_apply] at b; linear_combination b)⟩
  exact h _ _ ▸ dvd_add (dvd_mul_right _ _) (((p.dvd_or_dvd ((p.dvd_or_dvd this).resolve_left fun q => e.succ_ne_zero (c _ q))).resolve_left o).mul_right _)
theorem exists_logDerivation_extension_tame [IsLocalRing A] [IsDomain B] [IsPrincipalIdealRing B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] {t : A} (t0 : t ≠ 0) (m : IsLocalRing.maximalIdeal A = .span {t}) (c : ∀ n : ℕ, t ∣ n → n = 0) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k) (π : B →+* k), (∀ a, π (algebraMap A B a) = 0 ↔ t ∣ a) ∧ ∀ D, isDerivationAlong₃ (.id A) D → t ∣ D t → ∃ D', isDerivationAlong₃ (.id B) D' ∧ (∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) ∧ ∀ z, π z = 0 → π (D' z) = 0 := by
  have i := FaithfulSMul.algebraMap_injective A B
  have i' := IsFractionRing.injective B (FractionRing B)
  have t1 := (map_ne_zero_iff _ i).2 t0
  have rs : ∀ ϖ : B, Prime ϖ → (∀ a, ϖ ∣ algebraMap A B a ↔ t ∣ a) ∧ (∀ n : ℕ, ϖ ∣ n → n = 0) ∧ ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k) (π : B →+* k), ∀ z, π z = 0 ↔ ϖ ∣ z := fun ϖ p => by
    have := PrincipalIdealRing.isMaximal_of_irreducible p.irreducible
    have e : ∀ a, ϖ ∣ algebraMap A B a ↔ t ∣ a := fun a => by
      rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← m, ← IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (.span {ϖ}))]; rfl
    have e' : ∀ n : ℕ, ϖ ∣ n → n = 0 := fun n o => c n ((e n).1 (by simpa using o))
    have q : ∀ z, (algebraMap _ (AlgebraicClosure (Ideal.span {ϖ}).ResidueField)).comp (algebraMap B (Ideal.span {ϖ}).ResidueField) z = 0 ↔ ϖ ∣ z := fun z => by
      rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero, Ideal.mem_span_singleton]
    exact ⟨e, e', _, _, inferInstance, charZero_of_inj_zero fun n o => e' n ((q n).1 ((map_natCast _ n).trans o)), _, q⟩
  obtain ⟨ϖ, p, l⟩ := WfDvdMonoid.exists_irreducible_factor (fun u => one_ne_zero (c 1 (isUnit_of_map_unit (algebraMap A B) t u).dvd)) t1
  obtain ⟨e, e', k, _, _, _, π, q⟩ := rs ϖ p.prime
  refine ⟨k, _, ‹_›, ‹_›, π, fun a => (q _).trans (e a), fun D h ht => ?_⟩
  have : CharZero (FractionRing B) := charZero_of_inj_zero fun n o => e' n (by rw [i' ((map_natCast _ n).trans (o.trans (map_zero _).symm))]; simp)
  let g := algebraMap B (FractionRing B)
  obtain ⟨D', h', hD⟩ := exists_derivation_extension_of_injective (f := g.comp (algebraMap A B)) (i'.comp i) h
  simp only [RingHom.comp_apply] at hD
  let J : Ideal B := ⟨⟨⟨{n | ∀ b, g n * D' (g b) ∈ g.range}, fun u v b => by simpa only [map_add, add_mul] using add_mem (u b) (v b)⟩, fun b => by simp⟩, fun a n u b => by
    simpa only [smul_eq_mul, map_mul, mul_assoc] using mul_mem (g.mem_range_self a) (u b)⟩
  have dJ : ∀ n ∈ J, ∃ d, isDerivationAlong₃ (.id B) d ∧ (∀ b, g (d b) = g n * D' (g b)) ∧ ∀ a, d (algebraMap A B a) = n * algebraMap A B (D a) := fun n u => by
    choose d v using u
    exact ⟨.mk' d fun x y => i' (show g _ = g _ by simp [v, mul_add]), fun x y => i' (show g _ = g _ by simp [v, h' _ _]; ring), v, fun a => i' (show g _ = g _ by simp [v, hD])⟩
  have lg : ∀ ϖ, Prime ϖ → ∀ n d, isDerivationAlong₃ (.id B) d → (∀ a, d (algebraMap A B a) = n * algebraMap A B (D a)) → ∀ z, ϖ ∣ z → ϖ ∣ d z := fun ϖ p n d u v =>
    prime_dvd_derivation_of_logarithmic u p t1 (((rs ϖ p).1 t).2 dvd_rfl) (v t ▸ (_root_.map_dvd _ ht).mul_left n) (rs ϖ p).2.1
  suffices 1 ∈ J by
    obtain ⟨d, u, -, v⟩ := dJ 1 this
    exact ⟨d, u, by simpa using v, by simpa only [q] using lg ϖ p.prime 1 d u v⟩
  obtain ⟨n, hn⟩ := (IsPrincipalIdealRing.principal J).1
  have mJ : ∀ x, x ∈ J ↔ n ∣ x := fun x => hn ▸ Ideal.mem_span_singleton
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  obtain ⟨⟨x, x0⟩, hx⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) (s.image fun b => D' (g b))
  have n0 : n ≠ 0 := ne_zero_of_dvd_ne_zero (nonZeroDivisors.ne_zero x0) ((mJ x).1 fun b => by
    induction hs.ge (trivial : b ∈ ⊤) using Submodule.span_induction with
    | mem b m => exact Algebra.smul_def x (D' (g b)) ▸ hx _ (Finset.mem_image_of_mem _ m)
    | zero => simp
    | add _ _ _ _ u v => simpa only [map_add, mul_add] using add_mem u v
    | smul a b _ u =>
      rw [Algebra.smul_def, map_mul, h', hD, mul_add, mul_left_comm]
      exact add_mem (mul_mem (g.mem_range_self _) u) (mul_mem (g.mem_range_self _) (mul_mem (g.mem_range_self _) (g.mem_range_self _))))
  refine (mJ 1).2 (IsUnit.dvd (by_contra fun u => ?_))
  obtain ⟨ϖ, p, y, rfl⟩ := WfDvdMonoid.exists_irreducible_factor u n0
  obtain ⟨d, u, v, w⟩ := dJ _ ((mJ _).2 dvd_rfl)
  obtain ⟨-, -, k, _, _, _, π, q⟩ := rs ϖ p.prime
  refine p.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right (right_ne_zero_of_mul n0)).1 (by
    rw [one_mul, ← mJ]
    intro b
    obtain ⟨f, f1, f2⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨z, hz⟩ := (q (d b)).1 (derivation_eq_of_algebraic_root (f := algebraMap A B) (d' := 0) (u.cp π (.id B)) (fun _ _ => by simp) (fun _ => rfl) (fun a => (q _).2 (Dvd.intro _ ((mul_assoc ..).symm.trans (w a).symm)))
      (fun z o => (q _).2 (lg ϖ p.prime _ d u w z ((q _).1 o))) (fun _ _ => rfl) rfl f (f1.map _).ne_zero f2)
    exact ⟨z, mul_left_cancel₀ ((map_ne_zero_iff g i').2 p.ne_zero) (by rw [← map_mul, ← hz, v, map_mul, mul_assoc])⟩)))
theorem t0_loc [IsDomain R] [IsNoetherianRing R] {t : R} (p : Prime t) : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A) (f : R →+* A), Injective f ∧ IsLocalRing.maximalIdeal A = .span {f t} ∧
    (∀ r, f t ∣ f r ↔ t ∣ r) ∧ ∀ D, isDerivationAlong₃ (.id R) D → ∃ D', isDerivationAlong₃ (.id A) D' ∧ ∀ r, D' (f r) = f (D r) := by
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  let A := Localization.AtPrime (Ideal.span {t})
  have m : IsLocalRing.maximalIdeal A = .span {algebraMap R A t} := by rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have i := IsLocalization.injective A (Ideal.span {t}).primeCompl_le_nonZeroDivisors
  have := ((IsDiscreteValuationRing.TFAE A (IsLocalRing.isField_iff_maximalIdeal_eq.not.2 (by simpa [m, map_eq_zero_iff _ i] using p.ne_zero))).out 1 5).2 (⟨_, m⟩ : (IsLocalRing.maximalIdeal A).IsPrincipal)
  refine ⟨A, _, _, this, _, i, m, fun r => by rw [← Ideal.mem_span_singleton, ← m, IsLocalization.AtPrime.to_map_mem_maximal_iff A (.span {t}), Ideal.mem_span_singleton], fun D h => ?_⟩
  obtain ⟨e, q⟩ := (h.cp (algebraMap R A) (.id R)).dh
  have u : ∀ y : (Ideal.span {t}).primeCompl, IsUnit (e y) := fun y => isUnit_iff_isUnit_fst.2 ((q y).1 ▸ IsLocalization.map_units A y)
  exact ⟨_, isDerivationAlong_snd_of_dualNumber (IsLocalization.lift u) (RingHom.congr_fun (IsLocalization.ringHom_ext (Ideal.span {t}).primeCompl (j := (fstHom A A A).toRingHom.comp (IsLocalization.lift u)) (k := .id A)
    (RingHom.ext fun r => (congrArg fst (IsLocalization.lift_eq u r)).trans (q r).1))), fun r => (congrArg snd (IsLocalization.lift_eq u r)).trans (q r).2⟩
theorem t0_fin [IsDomain A] [IsDiscreteValuationRing A] [CharZero A] (F : Set (AlgebraicClosure (FractionRing A))) (f : F.Finite) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsPrincipalIdealRing B) (_ : Algebra A B) (_ : Module.Finite A B)
    (j : B →+* AlgebraicClosure (FractionRing A)) (n : B), Injective j ∧ (∀ a, j (algebraMap A B a) = algebraMap A _ a) ∧ n ≠ 0 ∧ ∀ x ∈ F, j n * x ∈ j.range := by
  let L := IntermediateField.adjoin (FractionRing A) F
  have := f.fintype
  have : FiniteDimensional (FractionRing A) L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := integralClosure.isFractionRing_of_finite_extension (A := A) (FractionRing A) L
  have : Module.IsTorsionFree A L := .trans_faithfulSMul A (FractionRing A) L
  obtain ⟨⟨n, n0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (integralClosure A L)) (Finset.univ.image fun x : F => (⟨x, IntermediateField.subset_adjoin _ _ x.2⟩ : L))
  refine ⟨integralClosure A L, _, inferInstance, .of_finite_maximals ((IsDedekindDomain.primesOver_finite (IsLocalRing.maximalIdeal A) _).subset fun I m => ?_), _, IsIntegralClosure.finite A (FractionRing A) L _,
    L.val.toRingHom.comp (integralClosure A L).val.toRingHom, n, Subtype.val_injective.comp Subtype.val_injective, fun _ => rfl, nonZeroDivisors.ne_zero n0, fun x m => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨x, m⟩))).imp fun _ => congrArg Subtype.val⟩
  have : I.IsMaximal := m
  exact ⟨inferInstance, ⟨(IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) I)).symm⟩⟩
theorem t0_l0 [IsDomain B] [IsPrincipalIdealRing B] [Algebra B k] [IsFractionRing B k] {x : k} (τ : MatrixRepresentation Γ k) (h : ∀ g r s, τ.r g r s ∈ B ∙ x) : ∃ σ : MatrixRepresentation Γ B, (σ.mp (algebraMap B k)).ch = τ.ch := by
  let M := Submodule.span B {v | ∃ g s, v = (τ.r g).mulVec (Pi.single s 1)}
  have : M.IsLattice k := ⟨(Submodule.fg_pi (p := fun _ => B ∙ x) fun _ => Submodule.fg_span_singleton _).of_le (Submodule.span_le.2 (by
    rintro _ ⟨g, s, rfl⟩ r -; simpa using h g r s)), eq_top_iff.2 ((Pi.basisFun k _).span_eq.ge.trans (Submodule.span_mono (by rintro _ ⟨s, rfl⟩; exact Submodule.subset_span ⟨1, s, by simp [-Matrix.mulVec_single]⟩)))⟩
  have st : ∀ g, M ≤ M.comap ((τ.r g).mulVecLin.restrictScalars B) := fun g => Submodule.span_le.2 (by rintro _ ⟨g', s, rfl⟩; exact Submodule.subset_span ⟨g * g', s, by rw [map_mul, ← Matrix.mulVec_mulVec]; rfl⟩)
  obtain ⟨a, ha⟩ : ∃ a : Γ →* Module.End B M, ∀ g v, (a g v).1 = (τ.r g).mulVec v := ⟨⟨⟨fun g => LinearMap.restrict _ (st g), by ext; simp⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  clear_value M
  have β := Module.finBasis B M
  refine ⟨⟨_, (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp a⟩, funext fun g => ?_⟩
  rw [ch, ch, ← Matrix.trace_toLin'_eq (τ.r g), LinearMap.trace_eq_matrix_trace k (β.extendOfIsLattice k)]
  refine congrArg Matrix.trace (Matrix.ext fun r s => ?_)
  have : Matrix.toLin' (τ.r g) (β.extendOfIsLattice k s) = ∑ r, algebraMap B k (β.repr (a g (β s)) r) • β.extendOfIsLattice k r := by
    simp only [Module.Basis.extendOfIsLattice_apply, algebraMap_smul, ← Submodule.coe_smul, ← Submodule.coe_sum, β.sum_repr, ha, Matrix.toLin'_apply]
  rw [LinearMap.toMatrix_apply, this, Module.Basis.repr_sum_self]
  exact congrArg (algebraMap B k) (LinearMap.toMatrixAlgEquiv_apply β (a g) r s)
theorem t0_lt [IsDomain B] [IsPrincipalIdealRing B] {j : B →+* Ω} (i : Injective j) {n : B} (n0 : n ≠ 0) (ρ : MatrixRepresentation Γ Ω) (h : ∀ g r s, j n * ρ.r g r s ∈ j.range) : ∃ σ : MatrixRepresentation Γ B, (σ.mp j).ch = ρ.ch := by
  let L := FractionRing B
  obtain ⟨l, e⟩ : ∃ l : L →+* Ω, ∀ b, l (algebraMap B L b) = j b := ⟨_, IsFractionRing.lift_algebraMap i⟩
  have n1 := (map_ne_zero_iff _ i).2 n0
  choose b h using h
  have q : ∀ g, l.mapMatrix (.of fun r s => b g r s • (algebraMap B L n)⁻¹) = ρ.r g := fun g => by ext; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Algebra.smul_def, map_mul, map_inv₀ l, e, h]; field_simp
  have li : Injective (l.mapMatrix (m := Fin ρ.d)) := Matrix.map_injective l.injective
  obtain ⟨σ, s⟩ := t0_l0 (B := B) (x := (algebraMap B L n)⁻¹) ⟨ρ.d, ⟨fun g => .of fun r s => b g r s • (algebraMap B L n)⁻¹, li (by rw [q, map_one, map_one])⟩, fun _ _ => li (by rw [map_mul, q, q, q, map_mul])⟩ fun g r s => Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  exact ⟨σ, funext fun g => by rw [ch_mp_apply, ← e, ← ch_mp_apply, s, ← ch_mp_apply]; exact congrArg _ (q g)⟩
theorem exists_point_extension_off_hypersurface [IsDomain R] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω] [IsAlgClosed k] {F : Set Ω} (f : F.Finite) : ∃ d ≠ 0, ∃ (S : Subring Ω) (m : ∀ r, algebraMap R Ω r ∈ S), F ⊆ S ∧
    ∀ e : R →+* k, e d ≠ 0 → ∃ π : S →+* k, ∀ r, π ⟨_, m r⟩ = e r := by
  obtain ⟨d, d0, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R f.toFinset
  have i := FaithfulSMul.algebraMap_injective R Ω
  have u := ((map_ne_zero_iff _ i).2 d0).isUnit
  let := (IsLocalization.Away.lift (S := Localization.Away d) d u).toAlgebra
  have q : ∀ r, algebraMap (Localization.Away d) Ω (algebraMap R _ r) = algebraMap R Ω r := IsLocalization.Away.lift_eq d u
  have : IsScalarTower R (Localization.Away d) Ω := .of_algebraMap_eq fun r => (q r).symm
  refine ⟨d, d0, (integralClosure (Localization.Away d) Ω).toSubring, fun r => q r ▸ isIntegral_algebraMap, fun x m => ?_, fun e n => ?_⟩
  · have := (h x (f.mem_toFinset.2 m)).tower_top (A := Localization.Away d) |>.smul (IsLocalization.Away.invSelf (S := Localization.Away d) d)
    rwa [← algebraMap_smul (Localization.Away d) d, smul_smul, mul_comm, IsLocalization.Away.mul_invSelf, one_smul] at this
  · obtain ⟨π, w⟩ := t0_ex (S := integralClosure (Localization.Away d) Ω) (IsLocalization.Away.lift (S := Localization.Away d) d n.isUnit) fun x o => by
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) x
      rw [(map_eq_zero_iff _ i).1 (((IsLocalization.lift_mk'_spec _ r 0 s).1 (congrArg Subtype.val o)).trans (mul_zero _))]
      simp
    exact ⟨π, fun r => ((congrArg π (Subtype.ext (q r))).symm.trans (w _)).trans (IsLocalization.Away.lift_eq d n.isUnit r)⟩
end ProPGrothendieck.VirtuallySolubleAction
