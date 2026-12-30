import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.FrobeniusCriterion
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale.GroupRing
import Gln.ArtinConjecture.AllFields.RigidSpaces.FFinite
namespace ArtinAllFields
open IsLocalRing ArtinSoluble

variable {p : ℕ} {A B C R S : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing S]

namespace PEtale
variable {f : A →+* B} {g : B →+* C}

theorem of_bijective (h : Function.Bijective f) : PEtale p f := by
  intro R S _ _ π _ _ _ a b e
  have : (a.comp (RingEquiv.ofBijective f h).symm.toRingHom).comp f = a :=
    RingHom.ext fun x => congrArg a ((RingEquiv.ofBijective f h).symm_apply_apply x)
  exact ⟨_, ⟨this, (RingHom.cancel_right h.2).1 (by rw [RingHom.comp_assoc, this, e])⟩,
    fun y hy => (RingHom.cancel_right h.2).1 (hy.1.trans this.symm)⟩

theorem comp (hg : PEtale p g) (hf : PEtale p f) : PEtale p (g.comp f) :=
  fun R S _ _ π a b c => RelPerf.Lifts.comp (hg R S π a b c) (hf R S π a b c)

theorem of_comp (h : PEtale p (g.comp f)) (hf : PEtale p f) : PEtale p g :=
  fun R S _ _ π a b c => RelPerf.Lifts.of_comp (h R S π a b c) fun _ _ => RelPerf.Lifts.ext (hf R S π a b c)

theorem of_formallyEtale [Algebra A B] [Algebra.FormallyEtale A B] : PEtale p (algebraMap A B) := by
  intro R S _ _ π hπ hI _ a b e
  let _ := a.toAlgebra
  let _ := (π.comp a).toAlgebra
  let π' : R →ₐ[A] S := ⟨π, fun _ => rfl⟩
  let b' : B →ₐ[A] S := ⟨b, RingHom.congr_fun e⟩
  let x := Algebra.FormallySmooth.liftOfSurjective b' π' hπ hI
  have hx : ∀ t, π (x t) = b t := Algebra.FormallySmooth.liftOfSurjective_apply b' π' hπ hI
  refine ⟨x.toRingHom, ⟨RingHom.ext x.commutes, RingHom.ext hx⟩, fun y hy => ?_⟩
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext' π hI (⟨y, RingHom.congr_fun hy.1⟩ : B →ₐ[A] R) x
    fun t => (RingHom.congr_fun hy.2 t).trans (hx t).symm)

theorem quotient (h : PEtale p f) (I : Ideal A) : PEtale p (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) := by
  intro R S _ _ π hπ hI hp a b e
  obtain ⟨x, ⟨h1, h2⟩, u⟩ := h R S π hπ hI hp (a.comp (Ideal.Quotient.mk _)) (b.comp (Ideal.Quotient.mk _))
    (RingHom.ext fun t => RingHom.congr_fun e (Ideal.Quotient.mk I t))
  have le : I.map f ≤ RingHom.ker x := Ideal.map_le_iff_le_comap.2 fun t ht =>
    (RingHom.congr_fun h1 t).trans (by simp [Ideal.Quotient.eq_zero_iff_mem.2 ht])
  exact ⟨Ideal.Quotient.lift _ x le, ⟨Ideal.Quotient.ringHom_ext h1, Ideal.Quotient.ringHom_ext h2⟩, fun y hy =>
    Ideal.Quotient.ringHom_ext (u _ ⟨RingHom.ext fun t => RingHom.congr_fun hy.1 (Ideal.Quotient.mk I t), by rw [← hy.2]; rfl⟩)⟩

theorem baseChange [Algebra A B] [Algebra A C] (h : PEtale p (algebraMap A B)) :
    PEtale p (algebraMap C (TensorProduct A C B)) := by
  intro R S _ _ π hπ hI hp a b e
  let i : B →+* TensorProduct A C B := Algebra.TensorProduct.includeRight.toRingHom
  have hi : i.comp (algebraMap A B) = (algebraMap C _).comp (algebraMap A C) := Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm
  have ext {T : Type} [CommRing T] {x y : TensorProduct A C B →+* T} (h : x.comp (algebraMap C _) = y.comp (algebraMap C _))
    (h' : x.comp i = y.comp i) : x = y := Algebra.TensorProduct.ringHom_ext h h'
  obtain ⟨x, ⟨h1, h2⟩, u⟩ := h R S π hπ hI hp (a.comp (algebraMap A C)) (b.comp i)
    (by rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, e]; rfl)
  obtain ⟨z, z1, z2⟩ : ∃ z : TensorProduct A C B →+* R, z.comp (algebraMap C _) = a ∧ z.comp i = x :=
    let _ := (a.comp (algebraMap A C)).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (R := A) ⟨a, fun _ => rfl⟩ ⟨x, RingHom.congr_fun h1⟩).toRingHom,
      RingHom.ext fun t => show a t * x 1 = _ by simp, RingHom.ext fun t => show a 1 * x t = _ by simp⟩
  subst z1 z2
  exact ⟨z, ⟨rfl, ext e.symm h2⟩, fun y hy =>
    ext hy.1 (u _ ⟨by rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc, hy.1], by rw [← hy.2]; rfl⟩)⟩

theorem ext (h : PEtale p f) (I : Ideal R) [IsHausdorff I R] (hp : (p : R) ∈ I.radical) {x y : B →+* R}
    (e : x.comp f = y.comp f) (c : ∀ b, x b - y b ∈ I) : x = y :=
  RingHom.ext fun b => sub_eq_zero.1 <| CA.eq_zero_of_mem_pow I fun n =>
    RelPerf.eq_mod h (Ideal.Quotient.mk_surjective (I := I)) (by rw [Ideal.mk_ker]; exact .pow hp n) e (fun b => Ideal.Quotient.eq.2 (c b)) b

theorem lift (h : PEtale p f) (π : R →+* S) (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) R]
    (hp : IsNilpotent (p : S)) (a : A →+* R) (b : B →+* S) (e : b.comp f = π.comp a) :
    ∃! x : B →+* R, x.comp f = a ∧ π.comp x = b := by
  refine RelPerf.lifts_lim h hπ (RingHom.ker π ^ ·) (fun n => Ideal.pow_le_pow_right n.le_succ)
    (RelPerf.NilMod.pow (hp.imp fun n hn => by simpa using hn)) (fun r _ => CA.eq_zero_of_mem_pow _) (fun s u h1 h2 => ?_) a b e
  obtain ⟨L, hL⟩ := CA.exists_lim' _ u h2
  exact ⟨L, by simpa [h1, sub_eq_zero] using hL 1, hL⟩

theorem derivation [Algebra A B] (h : PEtale p (algebraMap A B)) {M : Type} [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [IsAdicComplete (Ideal.span {(p : B)}) M] (D : Derivation ℤ A M) :
    ∃! D' : Derivation ℤ B M, ∀ a, D' (algebraMap A B a) = D a := by
  let _ : Module Bᵐᵒᵖ M := Module.compHom M ((RingHom.id B).fromOpposite mul_comm)
  have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  let a : A →+* TrivSqZeroExt B M :=
    { toFun t := .inl (algebraMap A B t) + .inr (D t)
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp
      map_mul' _ _ := by ext <;> simp }
  simpa [RingHom.ext_iff, TrivSqZeroExt.ext_iff, a] using RelPerf.exists_graph h a fun _ => add_zero _

variable [Fact p.Prime]

theorem of_perfect (reg : (p : A) ∈ nonZeroDivisors A) (inj : ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a)
    (surj : ∀ a : A, ∃ b, (p : A) ∣ a - b ^ p) : PEtale p (Int.castRingHom A) :=
  RelPerf.of_basis (RelPerf.gens_one RelPerf.Perf.int.surj) reg (fun c h _ => inj _ (by simpa using h))
    fun a => let ⟨b, h⟩ := surj a; ⟨fun _ => b, by simpa using h⟩

theorem of_pBasis {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → A) (reg : (p : A) ∈ nonZeroDivisors A)
    (inj : ∀ c : (ι → Fin p) → A, (p : A) ∣ ∑ e, c e ^ p * ∏ i, t i ^ (e i).1 → ∀ e, (p : A) ∣ c e)
    (surj : ∀ a : A, ∃ c : (ι → Fin p) → A, (p : A) ∣ a - ∑ e, c e ^ p * ∏ i, t i ^ (e i).1) :
    PEtale p (MvPolynomial.eval₂Hom (Int.castRingHom A) t) :=
  RelPerf.of_basis (RelPerf.gens_monomial p ι) reg (by simpa only [map_prod, map_pow, MvPolynomial.eval₂Hom_X'] using inj)
    (by simpa only [map_prod, map_pow, MvPolynomial.eval₂Hom_X'] using surj)

variable (p A)

theorem padicInt : PEtale p (Int.castRingHom ℤ_[p]) :=
  of_perfect (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)) RelPerf.Perf.padicInt.inj RelPerf.Perf.padicInt.surj

theorem wittVector [CharP A p] [PerfectRing A p] : PEtale p (Int.castRingHom (WittVector p A)) :=
  of_perfect (mem_nonZeroDivisors_iff_right.2 WittVector.eq_zero_of_p_mul_eq_zero) RelPerf.Perf.wittVector.inj RelPerf.Perf.wittVector.surj

variable [IsNoetherianRing A] [FFinite p A]

theorem pi (I : Type) : PEtale p (Pi.constRingHom I A) := RelPerf.etale_pi I

theorem adicCompletion (I : Ideal A) : PEtale p (algebraMap A (AdicCompletion I A)) := RelPerf.etale_adicCompletion I

theorem ultraRing [IsLocalRing A] : PEtale p (algebraMap A (UltraRing A)) := RelPerf.etale_ultraRing

theorem mvPowerSeries (σ : Type) [Finite σ] : PEtale p (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := A)) := by
  let e := MvPowerSeries.toAdicCompletionAlgEquiv σ A
  have : MvPolynomial.coeToMvPowerSeries.ringHom = e.symm.toRingEquiv.toRingHom.comp (algebraMap (MvPolynomial σ A) _) :=
    RingHom.ext fun P => e.eq_symm_apply.2 (MvPowerSeries.toAdicCompletion_coe P)
  rw [this]
  exact comp (of_bijective e.symm.bijective) (adicCompletion p _ _)

theorem iwasawa (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p A] :
    PEtale p (MonoidAlgebra.lift A (Iwasawa A Γ) Γ (Iwasawa.of A)).toRingHom := by
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) Γ
  obtain ⟨u, Φ, hu, c⟩ := RelPerf.exists_unram A e
  refine hu.of_comp ?_
  rw [c]
  exact comp (of_bijective Φ.bijective) (mvPowerSeries p _ _)

end PEtale

namespace IsPatch
variable {Γ : Type} [CommGroup Γ] {δ : Γ →* B}

theorem comp (h : IsPatch p δ) {g : B →+* C} (hg : PEtale p g) : IsPatch p (g.toMonoidHom.comp δ) := by
  rw [IsPatch, RelPerf.lift_comp]; exact PEtale.comp hg h

theorem etale (h : IsPatch p δ) {g : B →+* C} (hg : IsPatch p (g.toMonoidHom.comp δ)) : PEtale p g := by
  rw [IsPatch, RelPerf.lift_comp] at hg; exact PEtale.of_comp hg h

theorem ext (h : IsPatch p δ) (I : Ideal R) [IsHausdorff I R] (hp : (p : R) ∈ I.radical) {x y : B →+* R}
    (e : ∀ g, x (δ g) = y (δ g)) (c : ∀ b, x b - y b ∈ I) : x = y :=
  PEtale.ext h I hp (by simpa [RelPerf.group_ext] using e) c

theorem lift (h : IsPatch p δ) (π : R →+* S) (hπ : Function.Surjective π) [IsAdicComplete (RingHom.ker π) R]
    (hp : IsNilpotent (p : S)) (χ : Γ →* R) (b : B →+* S) (e : ∀ g, b (δ g) = π (χ g)) :
    ∃! x : B →+* R, (∀ g, x (δ g) = χ g) ∧ π.comp x = b := by
  simpa [RelPerf.group_ext] using PEtale.lift h π hπ hp (MonoidAlgebra.lift ℤ R Γ χ).toRingHom b (by simpa [RelPerf.group_ext] using e)

theorem derivation (h : IsPatch p δ) {M : Type} [AddCommGroup M] [Module B M] [IsAdicComplete (Ideal.span {(p : B)}) M]
    (η : Γ → M) (hη : ∀ g g', η (g * g') = η g + η g') : ∃! D : Derivation ℤ B M, ∀ g, D (δ g) = δ g • η g := by
  let _ : Module Bᵐᵒᵖ M := Module.compHom M ((RingHom.id B).fromOpposite mul_comm)
  have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  have one : η 1 = 0 := by simpa using hη 1 1
  let χ : Γ →* TrivSqZeroExt B M :=
    { toFun g := .inl (δ g) + .inr (δ g • η g)
      map_one' := by ext <;> simp [one]
      map_mul' _ _ := by ext <;> simp [hη]; module }
  have e : (TrivSqZeroExt.fstHom B B M).toRingHom.comp (MonoidAlgebra.lift ℤ _ Γ χ).toRingHom = (MonoidAlgebra.lift ℤ B Γ δ).toRingHom := by
    simp [RelPerf.group_ext, χ]
  simpa [RelPerf.group_ext, TrivSqZeroExt.ext_iff, χ] using
    RelPerf.exists_graph h (MonoidAlgebra.lift ℤ _ Γ χ).toRingHom (RingHom.congr_fun e)

variable [Fact p.Prime] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem taylor (h : IsPatch p δ) [PComplete p R] (x : B →+* R) :
    ∃! τ : B →+* Iwasawa R Γ, (∀ g, τ (δ g) = algebraMap R _ (x (δ g)) * Iwasawa.of R g) ∧ ∀ b, Iwasawa.aug R Γ (τ b) = x b := by
  have := PComplete.out (p := p) (A := R)
  let q := Ideal.Quotient.mk (.span {(p : R)})
  let π := q.comp (Iwasawa.aug R Γ).toRingHom
  have k : RingHom.ker π = Iwasawa.pIdeal p R Γ := Ideal.ext fun y => Ideal.Quotient.eq_zero_iff_mem.trans (Iwasawa.mem_adicIdeal _ y).symm
  have : IsAdicComplete (RingHom.ker π) (Iwasawa R Γ) := by rw [k]; infer_instance
  obtain ⟨τ, ⟨h1, h2⟩, u⟩ := h.lift π (Ideal.Quotient.mk_surjective.comp fun a => ⟨_, (Iwasawa.aug R Γ).commutes a⟩)
    ⟨1, (pow_one _).trans (Ideal.Quotient.mk_singleton_self (p : R))⟩
    (((algebraMap R (Iwasawa R Γ)).comp x).toMonoidHom.comp δ * Iwasawa.of R) (q.comp x) (by simp [π])
  refine ⟨τ, ⟨h1, RingHom.congr_fun (f := (Iwasawa.aug R Γ).toRingHom.comp τ) ?_⟩,
    fun y hy => u y ⟨hy.1, RingHom.ext fun b => congrArg q (hy.2 b)⟩⟩
  exact h.ext (.span {(p : R)}) (Ideal.le_radical (Ideal.mem_span_singleton_self _)) (by simp [h1])
    fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun h2 b)

variable (Γ) in
theorem iwasawa [IsNoetherianRing A] [FFinite p A] [PComplete p A] (h : PEtale p (Int.castRingHom A)) :
    IsPatch p (Iwasawa.of A (G := Γ)) := by
  have H : IsPatch p (MonoidAlgebra.of A Γ) := by
    intro R S _ _ π hπ hI hp a b e
    obtain ⟨x, ⟨-, hx⟩, u⟩ := h R S π hπ hI hp (Int.castRingHom R) (b.comp (algebraMap A _)) (Subsingleton.elim _ _)
    refine ⟨MonoidAlgebra.liftNCRingHom x (a.toMonoidHom.comp (MonoidAlgebra.of ℤ Γ)) fun _ _ => .all _ _,
      ⟨by simp [RelPerf.group_ext], MonoidAlgebra.ringHom_ext (fun t => ?_) fun g => ?_⟩,
      fun y hy => MonoidAlgebra.ringHom_ext (fun t => ?_) fun g => ?_⟩
    · simpa [← MonoidAlgebra.one_def] using RingHom.congr_fun hx t
    · simpa using (RelPerf.group_ext.1 e g).symm
    · simpa [← MonoidAlgebra.one_def] using
        RingHom.congr_fun (u (y.comp (algebraMap A _)) ⟨Subsingleton.elim _ _, by rw [← hy.2]; rfl⟩) t
    · simpa using RelPerf.group_ext.1 hy.1 g
  convert H.comp (PEtale.iwasawa p A Γ)
  exact MonoidHom.ext fun g => by simp

end IsPatch
end ArtinAllFields
