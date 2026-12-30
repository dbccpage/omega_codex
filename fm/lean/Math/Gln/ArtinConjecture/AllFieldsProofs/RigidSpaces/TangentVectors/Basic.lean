import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenCoefficientRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RTangent2
open IsLocalRing ArtinAllFields TensorProduct

variable {p : ℕ} [Fact p.Prime] {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L]

theorem exists_eval (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [FFinite p A] :
    ∃ (n : ℕ) (s : Fin n → A), (∀ z : Ω[A⁄ℤ], z ∈ Submodule.span A (.range fun i => KaehlerDifferential.D ℤ A (s i)) ⊔
      Ideal.span {(p : A)} • (⊤ : Submodule A Ω[A⁄ℤ])) ∧
      ∀ (K : Type) [Field K] [Algebra A K], (p : K) = 0 → ∀ D : Derivation ℤ A K, (∀ i, D (s i) = 0) → D = 0 := by
  obtain ⟨n, s, hs⟩ := RelPerf.exists_gens p A
  refine ⟨n, s, fun z => ?_, fun K _ _ p0 D h => Derivation.ext fun a => ?_⟩
  · revert z
    rw [← Submodule.eq_top_iff', eq_top_iff]
    refine (KaehlerDifferential.span_range_derivation ℤ A).ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨c, d, rfl⟩ := hs a
    have (w : Ω[A⁄ℤ]) : (p : A) • w ∈ Submodule.span A (.range fun i => KaehlerDifferential.D ℤ A (s i)) ⊔
        Ideal.span {(p : A)} • (⊤ : Submodule A Ω[A⁄ℤ]) :=
      Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
    simp only [SetLike.mem_coe, map_add, map_sum, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, smul_zero,
      add_zero, ← Nat.cast_smul_eq_nsmul A]
    exact add_mem (sum_mem fun i _ => add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.smul_mem _ _ (this _))) (this _)
  · obtain ⟨c, d, rfl⟩ := hs a
    simp [Derivation.leibniz, Derivation.leibniz_pow, h, p0, Algebra.smul_def]

theorem finite_derivation (p : ℕ) [Fact p.Prime] (A K : Type) [CommRing A] [Field K] [FFinite p A] [Algebra A K] (p0 : (p : K) = 0) :
    Module.Finite K (Derivation ℤ A K) := by
  obtain ⟨n, s, -, hs⟩ := exists_eval p A
  let e : Derivation ℤ A K →ₗ[K] Fin n → K :=
    { toFun := fun D i => D (s i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective e ((injective_iff_map_eq_zero e).2 fun D h => hs K p0 D (congrFun h))

theorem exists_coords [FFinite p A] [Algebra A K] (p0 : (p : K) = 0) :
    ∃ t : Fin (Module.finrank K (Derivation ℤ A K)) → A, ∀ D : Derivation ℤ A K, (∀ i, D (t i) = 0) → D = 0 := by
  have := finite_derivation p A K p0
  let ev (a : A) : Module.Dual K (Derivation ℤ A K) :=
    { toFun := fun D => D a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have e : Submodule.span K (Set.range ev) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range ev)), Submodule.dualAnnihilator_eq_top_iff,
      Submodule.eq_bot_iff]
    exact fun D h => Derivation.ext fun a => (Submodule.mem_dualCoannihilator _).1 h (ev a) (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
  choose u hu using hf
  have d : Module.finrank K (Submodule.span K (Set.range ev)) = Module.finrank K (Derivation ℤ A K) := by
    rw [e, finrank_top, Subspace.dual_finrank_eq]
  refine ⟨fun i => u (Fin.cast d.symm i), fun D h => Derivation.ext fun a => ?_⟩
  have : Submodule.span K (Set.range f) ≤ LinearMap.ker (Module.Dual.eval K (Derivation ℤ A K) D) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hu i]
    exact h (Fin.cast d i)
  exact this (sp.ge (Submodule.subset_span ⟨a, rfl⟩))

theorem tanDim_spread [FFinite p A] (y : A →+* L) (p0 : (p : L) = 0) :
    ∃ g : A, y g ≠ 0 ∧ ∀ (K : Type) [Field K] (x : A →+* K), (p : K) = 0 → x g ≠ 0 → tanDim x ≤ tanDim y := by
  let _ := y.toAlgebra
  obtain ⟨t, ht⟩ := exists_coords (A := A) (K := L) p0
  obtain ⟨n, s, sp, -⟩ := exists_eval p A
  let N : Submodule A Ω[A⁄ℤ] :=
    Submodule.span A (.range fun i => KaehlerDifferential.D ℤ A (t i)) ⊔ Ideal.span {(p : A)} • (⊤ : Submodule A Ω[A⁄ℤ])
  have : Module.Finite A (Ω[A⁄ℤ] ⧸ N) := by
    refine Module.Finite.of_surjective (Fintype.linearCombination A fun i => N.mkQ (KaehlerDifferential.D ℤ A (s i))) ?_
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
    intro z _
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (sp z)
    rw [map_add, show N.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_sup_right hb), add_zero]
    have := Submodule.mem_map_of_mem (f := N.mkQ) ha
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  obtain ⟨g, gm, gy⟩ : ∃ g ∈ Module.annihilator A (Ω[A⁄ℤ] ⧸ N), y g ≠ 0 := by
    by_contra! c
    let Q : PrimeSpectrum A := ⟨RingHom.ker y, RingHom.ker_isPrime y⟩
    have : Q.asIdeal.IsPrime := Q.isPrime
    have nt := (Module.mem_support_iff_nontrivial_residueField_tensorProduct Q).1
      ((Module.mem_support_iff_of_finite (M := Ω[A⁄ℤ] ⧸ N)).2 c)
    obtain ⟨v, hv⟩ := exists_ne (0 : Q.asIdeal.ResidueField ⊗[A] (Ω[A⁄ℤ] ⧸ N))
    obtain ⟨ψ, hψ⟩ := not_forall.1 fun h => hv ((Module.forall_dual_apply_eq_zero_iff Q.asIdeal.ResidueField v).1 h)
    let ι : Q.asIdeal.ResidueField →ₐ[A] L := Ideal.ResidueField.liftₐ Q.asIdeal (Algebra.ofId A L) le_rfl
      fun a ha => isUnit_iff_ne_zero.2 ha
    let φ : (Ω[A⁄ℤ] ⧸ N) →ₗ[A] L :=
      ι.toLinearMap ∘ₗ ψ.restrictScalars A ∘ₗ TensorProduct.mk A Q.asIdeal.ResidueField (Ω[A⁄ℤ] ⧸ N) 1
    have z := ht ((φ ∘ₗ N.mkQ).compDer (KaehlerDifferential.D ℤ A)) fun i => by
      change φ (N.mkQ _) = 0
      exact (congrArg φ ((Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)))).trans (map_zero φ)
    have z' : φ ∘ₗ N.mkQ = 0 :=
      LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ A) fun a => DFunLike.congr_fun z a
    refine hψ ?_
    clear hψ hv
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      obtain ⟨w, rfl⟩ := N.mkQ_surjective w
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
        show ψ (1 ⊗ₜ[A] N.mkQ w) = 0 from ι.toRingHom.injective ((LinearMap.congr_fun z' w).trans (map_zero ι).symm), smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  refine ⟨g, gy, fun K _ x q0 gx => ?_⟩
  let _ := x.toAlgebra
  let e : Derivation ℤ A K →ₗ[K] Fin (Module.finrank L (Derivation ℤ A L)) → K :=
    { toFun := fun D i => D (t i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine (LinearMap.finrank_le_finrank_of_injective (f := e) ((injective_iff_map_eq_zero e).2 fun D h => Derivation.ext fun a => ?_)).trans
    (Module.finrank_fin_fun K).le
  have le : N ≤ LinearMap.ker D.liftKaehlerDifferential := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.smul_le.2 fun r hr w _ => ?_)
    · rintro _ ⟨i, rfl⟩
      exact (D.liftKaehlerDifferential_comp_D _).trans (congrFun h i)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
      simp [Algebra.smul_def, q0]
  have := le ((Submodule.Quotient.mk_eq_zero N).1
    (Module.mem_annihilator.1 gm (Submodule.Quotient.mk (KaehlerDifferential.D ℤ A a))))
  rw [LinearMap.mem_ker, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def, mul_eq_zero] at this
  exact this.resolve_left gx

theorem tanDim_mono [FFinite p A] {x : A →+* K} {y : A →+* L} (p0 : (p : K) = 0) (h : RingHom.ker x ≤ RingHom.ker y) :
    tanDim x ≤ tanDim y := by
  have q0 : (p : L) = 0 := (map_natCast y p).symm.trans (h (show (p : A) ∈ RingHom.ker x by simp [p0]))
  obtain ⟨g, gy, hg⟩ := tanDim_spread (p := p) y q0
  exact hg K x p0 fun e => gy (h e)

omit [Fact p.Prime] in
theorem tanDim_comp {f : A →+* B} (h : PEtale p f) (x : B →+* K) (p0 : (p : K) = 0) : tanDim (x.comp f) = tanDim x := by
  let _ := f.toAlgebra
  let _ := x.toAlgebra
  let _ := (x.comp f).toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq' rfl
  have b : Ideal.span {(p : B)} • (⊤ : Submodule B K) = ⊥ := eq_bot_iff.2 (Submodule.smul_le.2 fun s m k _ => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 m
    simp [Algebra.smul_def, p0])
  have bn (n : ℕ) : Ideal.span {(p : B)} ^ (n + 1) • (⊤ : Submodule B K) = ⊥ :=
    eq_bot_iff.2 ((Submodule.smul_mono_left (Ideal.pow_le_self n.succ_ne_zero)).trans b.le)
  have : IsAdicComplete (Ideal.span {(p : B)}) K := {
    haus' := fun k h => SModEq.bot.1 (bn 0 ▸ h 1)
    prec' := fun u h => ⟨u 1, fun n => (le_total n 1).elim h fun l => by rw [SModEq.bot.1 ((h l).mono (bn 0).le)]⟩ }
  let e : Derivation ℤ B K →ₗ[K] Derivation ℤ A K :=
    { toFun := fun D => D.compAlgebraMap A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofBijective e ((Function.bijective_iff_existsUnique _).2 fun D => ?_))).symm
  exact (existsUnique_congr fun _ => Derivation.ext_iff).2 (h.derivation D)

theorem tanDim_le_comp [FFinite p A] (f : A →+* B) (x : B →+* K) (p0 : (p : K) = 0)
    (gen : ∀ b : B, ∃ a c : A, IsUnit (f c) ∧ b * f c = f a) : tanDim x ≤ tanDim (x.comp f) := by
  let _ := f.toAlgebra
  let _ := x.toAlgebra
  let _ := (x.comp f).toAlgebra
  have : IsScalarTower A B K := .of_algebraMap_eq' rfl
  have := finite_derivation p A K p0
  let e : Derivation ℤ B K →ₗ[K] Derivation ℤ A K :=
    { toFun := fun D => D.compAlgebraMap A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := e) ((injective_iff_map_eq_zero e).2 fun D h => Derivation.ext fun b => ?_)
  obtain ⟨a, c, u, e'⟩ := gen b
  have z (r : A) : D (f r) = 0 := DFunLike.congr_fun h r
  have := z a
  rw [← e', D.leibniz, z, smul_zero, zero_add] at this
  exact u.smul_eq_zero.1 this

theorem primeClosureDim_le [FFinite p A] {P : Ideal A} [P.IsPrime] (hp : (p : A) ∈ P) {x : A →+* K} (h : P ≤ RingHom.ker x) :
    primeClosureDim P ≤ tanDim x := by
  let y := algebraMap A P.ResidueField
  have ky : RingHom.ker y = P := P.ker_algebraMap_residueField
  have p0 : (p : P.ResidueField) = 0 := (map_natCast y p).symm.trans (ky.ge hp)
  refine le_trans ?_ (tanDim_mono (p := p) (x := y) p0 (ky.le.trans h))
  refine tanDim_le_comp (p := p) y (RingHom.id _) p0 fun q => ?_
  obtain ⟨a, b, hb, e'⟩ := IsFractionRing.div_surjective (A := A ⧸ P) q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have nz : y b ≠ 0 := fun z => nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 (ky.le z))
  exact ⟨a, b, nz.isUnit, by rw [← e']; exact div_mul_cancel₀ _ nz⟩

omit [Fact p.Prime] in
theorem tanDim_eq_zero (x : B →+* K) (p0 : (p : K) = 0) (h : ∀ q : B, ∃ r, r ^ p = q) : tanDim x = 0 := by
  let _ := x.toAlgebra
  have : Subsingleton (Derivation ℤ B K) := subsingleton_of_forall_eq 0 fun D => Derivation.ext fun q => by
    obtain ⟨r, rfl⟩ := h q
    simp [Derivation.leibniz_pow, p0]
  exact Module.finrank_zero_of_subsingleton

theorem primeClosureDim_maximalIdeal [IsLocalRing A] [PerfectField (ResidueField A)] (hp : (p : A) ∈ maximalIdeal A) :
    primeClosureDim (maximalIdeal A) = 0 := by
  let y := algebraMap A (maximalIdeal A).ResidueField
  have ky : RingHom.ker y = maximalIdeal A := Ideal.ker_algebraMap_residueField _
  refine tanDim_eq_zero _ ((map_natCast y p).symm.trans (ky.ge hp)) fun q => ?_
  obtain ⟨a, rfl⟩ := (maximalIdeal A).bijective_algebraMap_quotient_residueField.surjective q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have : CharP (ResidueField A) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast (residue A) p).symm.trans (residue_eq_zero_iff _ |>.2 hp))
  obtain ⟨b, hb⟩ := surjective_frobenius (ResidueField A) p (residue A a)
  obtain ⟨b, rfl⟩ := residue_surjective b
  refine ⟨y b, sub_eq_zero.1 ?_⟩
  change y b ^ p - y a = 0
  rw [← map_pow, ← map_sub]
  refine RingHom.mem_ker.1 (ky.ge ((residue_eq_zero_iff _).1 ?_))
  simpa [frobenius_def, sub_eq_zero] using hb

theorem tanDim_local {R k : Type} [CommRing R] [Field k] [IsLocalRing R] [IsNoetherianRing R] [FFinite p R] (p0 : (p : R) = 0)
    (r : R →+* k) (su : Function.Surjective r) : tanDim r = tanDim (RingHom.id k) + (maximalIdeal R).spanFinrank := by
  let _ := r.toAlgebra
  let _ := (RingHom.id k).toAlgebra
  have kr : RingHom.ker r = maximalIdeal R := ker_eq_maximalIdeal r su
  have q0 : (p : k) = 0 := (map_natCast r p).symm.trans (by rw [p0, map_zero])
  have := finite_derivation p R k q0
  have : IsLocalHom r := .of_surjective r su
  let ι : ResidueField R →+* k := IsLocalRing.ResidueField.lift r
  have hι (a : R) : ι (residue R a) = r a := rfl
  let b := Module.finBasis (ResidueField R) (CotangentSpace R)
  choose g hg using fun i => Ideal.toCotangent_surjective (maximalIdeal R) (b i)
  let e : Derivation ℤ R k →ₗ[k] Fin (Module.finrank (ResidueField R) (CotangentSpace R)) → k :=
    { toFun := fun D i => D (g i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have se : Function.Surjective e := fun v => by
    let φ (u : CotangentSpace R) : k := ∑ i, ι (b.repr u i) * v i
    have φadd (u w : CotangentSpace R) : φ (u + w) = φ u + φ w := by simp [φ, add_mul, Finset.sum_add_distrib]
    have φsmul (a : R) (u : CotangentSpace R) : φ (a • u) = r a * φ u := by
      rw [← algebraMap_smul (ResidueField R) a u]
      simp only [φ, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hι a)
    let I := maximalIdeal R ^ 2
    let f : R ⧸ I →+* k := Ideal.Quotient.lift I r fun a ha => kr.ge (Ideal.pow_le_self two_ne_zero ha)
    obtain ⟨S, inj, onS⟩ := ArtinSoluble.CA.CohenRing.exists_field p f (.of_comp (g := Ideal.Quotient.mk I) su)
      (by rw [← map_natCast (Ideal.Quotient.mk I), p0, map_zero]) (Ideal.Quotient.mk_surjective.forall.2 fun a ha => by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow (kr.le ha) p))
    choose h hS hf using fun a : R => show ∃ c : R, Ideal.Quotient.mk I c ∈ S ∧ r c = r a by
      obtain ⟨s, m, hs⟩ := onS (Ideal.Quotient.mk I a)
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact ⟨c, m, hs⟩
    have uni {c : R} {a : R} (m : Ideal.Quotient.mk I c ∈ S) (hc : r c = r a) : Ideal.Quotient.mk I c = Ideal.Quotient.mk I (h a) :=
      sub_eq_zero.1 (inj _ (sub_mem m (hS a)) (show f _ = 0 by rw [map_sub, sub_eq_zero]; exact hc.trans (hf a).symm))
    let w (a : R) : CotangentSpace R := (maximalIdeal R).toCotangent ⟨a - h a, kr.le (by simp [hf])⟩
    have wadd (a c : R) : w (a + c) = w a + w c := by
      simp only [w, ← map_add]
      rw [Ideal.toCotangent_eq]
      refine Ideal.Quotient.eq.1 ?_
      simp only [Submodule.coe_add, map_add, map_sub]
      rw [← uni (a := a + c) (c := h a + h c) (by rw [map_add]; exact add_mem (hS a) (hS c)) (by simp [hf]), map_add]
      ring
    have wmul (a c : R) : w (a * c) = h a • w c + c • w a := by
      simp only [w, ← map_smul, ← map_add]
      rw [Ideal.toCotangent_eq]
      refine Ideal.Quotient.eq.1 ?_
      simp only [Submodule.coe_add, SetLike.val_smul, smul_eq_mul, map_add, map_sub, map_mul]
      rw [← uni (a := a * c) (c := h a * h c) (by rw [map_mul]; exact mul_mem (hS a) (hS c)) (by simp [hf]), map_mul]
      ring
    let d : R →+ k := AddMonoidHom.mk' (fun a => φ (w a)) fun a c => by rw [wadd, φadd]
    refine ⟨Derivation.mk' d.toIntLinearMap fun a c => ?_, funext fun i => ?_⟩
    · change φ (w (a * c)) = r a * φ (w c) + r c * φ (w a)
      rw [wmul, φadd, φsmul, φsmul, hf]
    · change φ (w (g i)) = v i
      have : w (g i) = b i := by
        rw [← hg i]
        simp only [w]
        rw [Ideal.toCotangent_eq]
        simp only [sub_sub_cancel_left, neg_mem_iff]
        refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
        rw [← uni (a := (g i : R)) (c := 0) (by simp) (by rw [map_zero]; exact (kr.ge (g i).2).symm), map_zero]
      simp [φ, this, Finsupp.single_apply, apply_ite ι]
  let j : Derivation ℤ k k →ₗ[k] Derivation ℤ R k :=
    { toFun := fun D => D.compAlgebraMap R, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have ij : Function.Injective j := (injective_iff_map_eq_zero j).2 fun D h => Derivation.ext (su.forall.2 (DFunLike.congr_fun h))
  have ex : LinearMap.range j = LinearMap.ker e := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      refine funext fun i => ?_
      change D (r (g i)) = 0
      rw [kr.ge (g i).2, map_zero]
    · intro D hD
      have z : ∀ a ∈ maximalIdeal R, D a = 0 := fun a ha => by
        choose c hc using fun i => residue_surjective (b.repr ((maximalIdeal R).toCotangent ⟨a, ha⟩) i)
        have : (maximalIdeal R).toCotangent ⟨a, ha⟩ = (maximalIdeal R).toCotangent (∑ i, c i • g i) := by
          conv_lhs => rw [← b.sum_repr ((maximalIdeal R).toCotangent ⟨a, ha⟩)]
          simp only [map_sum, map_smul, hg, ← hc]
          exact Finset.sum_congr rfl fun i _ => algebraMap_smul (ResidueField R) (c i) (b i)
        have m := (Ideal.toCotangent_eq _).1 this
        have k2 : ∀ s ∈ maximalIdeal R ^ 2, D s = 0 := fun s hs => by
          rw [pow_two] at hs
          refine Submodule.mul_induction_on hs (fun u hu w hw => ?_) fun u w hu hw => by rw [map_add, hu, hw, add_zero]
          simp [Derivation.leibniz, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.mem_ker.1 (kr.ge hu), RingHom.mem_ker.1 (kr.ge hw)]
        have e0 := k2 _ m
        rw [map_sub, sub_eq_zero] at e0
        rw [e0]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, smul_eq_mul, map_sum]
        exact Finset.sum_eq_zero fun i _ => by
          simp [Derivation.leibniz, Algebra.smul_def, RingHom.algebraMap_toAlgebra, show D (g i) = 0 from congrFun hD i, RingHom.mem_ker.1 (kr.ge (g i).2)]
      obtain ⟨d, hd⟩ : ∃ d : k →+ k, ∀ a, d (r a) = D a :=
        ⟨r.toAddMonoidHom.liftOfSurjective su ⟨D.toLinearMap.toAddMonoidHom, fun a m => z a (kr.le m)⟩,
          r.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
      refine ⟨.mk' d.toIntLinearMap (su.forall₂.2 fun a c => ?_), Derivation.ext hd⟩
      change d _ = r a * d _ + r c * d _
      rw [← map_mul r, hd, hd, hd]
      exact D.leibniz a c
  have := LinearMap.finrank_range_add_finrank_ker e
  rw [← ex, LinearMap.finrank_range_of_inj ij, LinearMap.range_eq_top.2 se, finrank_top, Module.finrank_fin_fun] at this
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, tanDim, tanDim]
  exact this.symm.trans (add_comm _ _)

theorem tanDim_prime [FFinite p A] [IsNoetherianRing A] [CharP A p] {P : Ideal A} [P.IsPrime] {x : A →+* K}
    (h : RingHom.ker x = P) : tanDim x = primeClosureDim P + (maximalIdeal (Localization.AtPrime P)).spanFinrank := by
  let y := (residue (Localization.AtPrime P)).comp (algebraMap A (Localization.AtPrime P))
  have ky : RingHom.ker y = P := P.ker_algebraMap_residueField
  have a0 : (p : A) = 0 := CharP.cast_eq_zero A p
  have q0 : (p : K) = 0 := (map_natCast x p).symm.trans (by rw [a0, map_zero])
  have r0 : (p : Localization.AtPrime P) = 0 := (map_natCast (algebraMap A _) p).symm.trans (by rw [a0, map_zero])
  have k0 : (p : P.ResidueField) = 0 := (map_natCast y p).symm.trans (by rw [a0, map_zero])
  rw [le_antisymm (tanDim_mono (p := p) (y := y) q0 (h.trans ky.symm).le) (tanDim_mono (p := p) k0 (ky.trans h.symm).le),
    tanDim_comp (PEtale.of_formallyEtale (p := p)) _ k0, tanDim_local (p := p) r0 _ residue_surjective]
  rfl

theorem height_map_le {Q P : Ideal A} [P.IsPrime] (h : Q ≤ P) : (P.map (Ideal.Quotient.mk Q)).height ≤ P.height := by
  have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
    (I := P) (by rwa [Ideal.mk_ker])
  have e : (P.map (Ideal.Quotient.mk Q)).comap (Ideal.Quotient.mk Q) = P := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.2 h]
  have := Order.height_le_height_apply_of_strictMono _
    (RingHom.strictMono_comap_of_surjective (f := Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective) ⟨_, ‹_›⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at this
  change _ ≤ ((P.map (Ideal.Quotient.mk Q)).comap (Ideal.Quotient.mk Q)).height at this
  rwa [e] at this

theorem exists_prime_height [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] :
    ∃ (Q : Ideal A) (_ : Q.IsPrime), Q ≤ P ∧ P.height ≤ (P.map (Ideal.Quotient.mk Q)).height := by
  obtain ⟨l, hl, hn⟩ := P.exists_ltSeries_length_eq_height
  let Q := l.head.asIdeal
  have le (i) : Q ≤ (l i).asIdeal := l.head_le i
  have lt {i j} (h : i < j) : ((l i).asIdeal).map (Ideal.Quotient.mk Q) < ((l j).asIdeal).map (Ideal.Quotient.mk Q) := by
    refine lt_of_le_of_ne (Ideal.map_mono (l.strictMono h).le) fun e => (l.strictMono h).ne (PrimeSpectrum.ext ?_)
    simpa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, le] using congrArg (Ideal.comap (Ideal.Quotient.mk Q)) e
  let m : LTSeries (PrimeSpectrum (A ⧸ Q)) := LTSeries.mk l.length
    (fun i => ⟨(l i).asIdeal.map (Ideal.Quotient.mk Q), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact le i)⟩)
    fun i j h => lt h
  have lP : (l (Fin.last _)).asIdeal = P := congrArg PrimeSpectrum.asIdeal hl
  refine ⟨Q, l.head.isPrime, lP ▸ le _, ?_⟩
  have := Order.length_le_height_last (p := m)
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  rw [← hn]
  exact this.trans (le_of_eq (congrArg (fun J => (Ideal.map (Ideal.Quotient.mk Q) J).height) lP))

theorem regular_iff_height [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) ↔ ((maximalIdeal (Localization.AtPrime P)).spanFinrank : ℕ∞) ≤ P.height := by
  have d := IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)
  refine ⟨fun h => ?_, fun h => .of_spanFinrank_maximalIdeal_le _ ?_⟩
  · exact (WithBot.coe_eq_coe.1 (h.spanFinrank_maximalIdeal.trans d)).le
  · rw [d]
    exact WithBot.coe_le_coe.2 h

theorem exists_kernel [IsNoetherianRing A] (P : Ideal A) [P.IsPrime] :
    ∃ h ∉ P, (∀ q : Ideal A, q.IsPrime → q ≤ P → RingHom.ker (algebraMap A (Localization.AtPrime P)) ≤ q) ∧
      ∀ q : Ideal A, q.IsPrime → h ∉ q → RingHom.ker (algebraMap A (Localization.AtPrime P)) ≤ q := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (algebraMap A (Localization.AtPrime P)))
  have ann {a : A} (ha : a ∈ RingHom.ker (algebraMap A (Localization.AtPrime P))) : ∃ c ∉ P, c * a = 0 := by
    obtain ⟨⟨c, hc⟩, e⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).1 ha
    exact ⟨c, hc, e⟩
  choose c cP hc using fun a : s => ann (hs.le (Submodule.subset_span a.2))
  refine ⟨∏ a, c a, fun m => ?_, fun q hq le a ha => ?_, fun q hq hn => hs.ge.trans (Submodule.span_le.2 fun a ha => ?_)⟩
  · obtain ⟨a, -, ha⟩ := (Ideal.IsPrime.prod_mem_iff).1 m
    exact cP a ha
  · obtain ⟨u, uP, e⟩ := ann ha
    exact (hq.mem_or_mem (e ▸ q.zero_mem : u * a ∈ q)).resolve_left fun m => uP (le m)
  · exact (hq.mem_or_mem ((hc ⟨a, ha⟩).symm ▸ q.zero_mem : c ⟨a, ha⟩ * a ∈ q)).resolve_left fun m =>
      hn (hq.prod_mem_iff.2 ⟨_, Finset.mem_univ _, m⟩)

end ArtinAllFieldsProofs.RTangent2
