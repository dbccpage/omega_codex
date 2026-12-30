import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.EfLpEfLpTbfactor
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
open scoped Pointwise

theorem finite_of_nil_ideal {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A] (P : Ideal A)
    (hP : P ≤ nilradical A) [Module.Finite R (A ⧸ P)] : Module.Finite R A := by
  classical
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have hPN : P ^ N = ⊥ := le_bot_iff.1 ((Ideal.pow_right_mono hP N).trans hN.le)
  obtain ⟨T₀, hT₀⟩ := (Module.Finite.fg_top : (⊤ : Submodule R (A ⧸ P)).FG)
  set T : Finset A := T₀.image (Function.surjInv (Ideal.Quotient.mkₐ_surjective R P)) with hT
  have hlift : ∀ d : A, ∃ t ∈ Submodule.span R (T : Set A), d - t ∈ P := by
    intro d
    have h : Ideal.Quotient.mkₐ R P d ∈ (Submodule.span R (T : Set A)).map (Ideal.Quotient.mkₐ R P).toLinearMap := by
      rw [Submodule.map_span, hT, Finset.coe_image, ← Set.image_comp]
      have : (⇑(Ideal.Quotient.mkₐ R P).toLinearMap ∘ Function.surjInv (Ideal.Quotient.mkₐ_surjective R P)) = id :=
        funext fun x => Function.surjInv_eq _ x
      rw [this, Set.image_id, hT₀]
      trivial
    obtain ⟨t, ht, hte⟩ := h
    exact ⟨t, ht, Ideal.Quotient.eq.1 hte.symm⟩
  have step : ∀ k, ((P ^ (k + 1)).restrictScalars R).FG → ((P ^ k).restrictScalars R).FG := by
    intro k hk
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian (P ^ k)
    have hfg : (Submodule.span R ((T * G : Finset A) : Set A) ⊔ (P ^ (k + 1)).restrictScalars R).FG :=
      (Submodule.fg_span (Finset.finite_toSet _)).sup hk
    convert hfg using 1
    apply le_antisymm
    · have key : ∀ x ∈ Submodule.span A (G : Set A), ∀ d : A,
          d * x ∈ Submodule.span R ((T * G : Finset A) : Set A) ⊔ (P ^ (k + 1)).restrictScalars R := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem g hg =>
          intro d
          obtain ⟨t, ht, hd⟩ := hlift d
          rw [show d * g = t * g + (d - t) * g by ring]
          refine Submodule.add_mem_sup ?_ ?_
          · rw [Finset.coe_mul, ← Submodule.span_mul_span]
            exact Submodule.mul_mem_mul ht (Submodule.subset_span hg)
          · show (d - t) * g ∈ P ^ (k + 1)
            rw [pow_succ']
            exact Ideal.mul_mem_mul hd (hG ▸ Submodule.subset_span hg)
        | zero => simp
        | add a b _ _ ha hb => intro d; rw [mul_add]; exact add_mem (ha d) (hb d)
        | smul c a _ ha => intro d; rw [smul_eq_mul, ← mul_assoc]; exact ha _
      intro x hx
      simpa using key x (by rw [hG]; exact hx) 1
    · refine sup_le (Submodule.span_le.2 ?_) (fun x hx => Ideal.pow_le_pow_right (Nat.le_succ k) hx)
      intro x hx
      rw [Finset.coe_mul] at hx
      obtain ⟨t, _, g, hg, rfl⟩ := hx
      exact Ideal.mul_mem_left _ t (hG ▸ Submodule.subset_span hg)
  have base : ((P ^ N).restrictScalars R).FG := by
    rw [hPN, Submodule.restrictScalars_bot]; exact Submodule.fg_bot
  have h0 : ∀ j, ((P ^ (N - j)).restrictScalars R).FG := by
    intro j
    induction j with
    | zero => exact base
    | succ j ih =>
      by_cases h : N - j = 0
      · rwa [show N - (j + 1) = N - j by omega]
      · exact step _ (by rwa [show N - (j + 1) + 1 = N - j by omega])
  refine ⟨?_⟩
  simpa using h0 N

variable {p : ℕ} [Fact p.Prime]

theorem exists_field_of_pt {E : PField p} {B : Dom E} (b₀ : B.Pt) :
    ∃ E' : PadicHodge.PadicCoeffField p, FiniteDimensional ℚ_[p] E' ∧ ∀ a, b₀.f a ∈ E' := by
  classical
  haveI := B.cnl.isLocalRing
  haveI := B.cnl.isNoetherianRing
  haveI := B.fin
  obtain ⟨X, hX⟩ := IsNoetherian.noetherian (IsLocalRing.maximalIdeal B.R)
  set G : Set B.R := (X : Set B.R) ∪ Set.range (Function.surjInv (IsLocalRing.residue_surjective (R := B.R))) with hG
  have hGf : G.Finite := (Finset.finite_toSet X).union (Set.finite_range _)
  set E' : PadicHodge.PadicCoeffField p := IntermediateField.adjoin ℚ_[p] (b₀.f '' G) with hE'
  haveI hfd : FiniteDimensional ℚ_[p] E' := by
    haveI := (hGf.image b₀.f).to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E', hfd, fun a => ?_⟩
  set C : Subring B.R := E'.toSubfield.toSubring.comap b₀.f with hC
  have hGC : ∀ x ∈ G, x ∈ C := fun x hx => IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  set m := IsLocalRing.maximalIdeal B.R with hm
  have h0 : ∀ d, ∃ c ∈ C, d - c ∈ m := fun d =>
    ⟨_, hGC _ (Or.inr ⟨IsLocalRing.residue B.R d, rfl⟩), Ideal.Quotient.eq.1
      (Function.surjInv_eq IsLocalRing.residue_surjective (IsLocalRing.residue B.R d)).symm⟩
  have h1 : ∀ b ∈ m, ∃ c ∈ C, b - c ∈ m ^ 2 := by
    intro b hb
    rw [← hX] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact ⟨x, hGC x (Or.inl hx), by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨c', hc', hcy⟩ := hy
      exact ⟨c + c', add_mem hc hc', by rw [add_sub_add_comm]; exact add_mem hcx hcy⟩
    | smul d x hxs hx =>
      obtain ⟨c, hc, hcx⟩ := hx
      obtain ⟨e, he, hde⟩ := h0 d
      refine ⟨e * c, mul_mem he hc, ?_⟩
      rw [smul_eq_mul, show d * x - e * c = (d - e) * x + e * (x - c) by ring]
      refine add_mem ?_ (Ideal.mul_mem_left _ _ hcx)
      rw [pow_two]
      exact Ideal.mul_mem_mul hde (hX ▸ hxs)
  have hn : ∀ n, ∀ e ∈ m ^ n, ∃ c ∈ C, e - c ∈ m ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro e _; simpa using h0 e
    | succ n ih =>
      intro e he
      rw [pow_succ] at he
      induction he using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        obtain ⟨c, hc, hca⟩ := ih a ha
        obtain ⟨c', hc', hcb⟩ := h1 b hb
        refine ⟨c * c', mul_mem hc hc', ?_⟩
        rw [show a * b - c * c' = (a - c) * b + c * (b - c') by ring]
        refine add_mem ?_ ?_
        · rw [pow_succ]; exact Ideal.mul_mem_mul hca hb
        · have hcn : c ∈ m ^ n := by
            have := sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ n) hca)
            simpa using this
          rw [show n + 1 + 1 = n + 2 by omega, pow_add]
          exact Ideal.mul_mem_mul hcn hcb
      | add x _ y _ hx hy =>
        obtain ⟨c, hc, hcx⟩ := hx
        obtain ⟨c', hc', hcy⟩ := hy
        exact ⟨c + c', add_mem hc hc', by rw [add_sub_add_comm]; exact add_mem hcx hcy⟩
  have happ : ∀ n, ∃ c ∈ C, a - c ∈ m ^ n := by
    intro n
    induction n with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, hca⟩ := ih
      obtain ⟨c', hc', hca'⟩ := hn n _ hca
      exact ⟨c + c', add_mem hc hc', by rwa [← sub_sub]⟩
  set ρ : NNReal := X.sup fun x => ‖b₀.f x‖₊ with hρ
  have hρ1 : ρ < 1 := (Finset.sup_lt_iff (by simp)).2 fun x hx => by
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    refine b₀.lt x ((IsLocalRing.mem_maximalIdeal x).1 ?_)
    exact hX.le (Submodule.subset_span hx)
  have hb1 : ∀ b ∈ m, ‖b₀.f b‖ ≤ ρ := by
    intro b hb
    rw [← hX] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact_mod_cast Finset.le_sup (f := fun x => ‖b₀.f x‖₊) hx
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | smul d x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      simpa using mul_le_mul (b₀.le d) hx (norm_nonneg _) zero_le_one
  have hbn : ∀ n, ∀ e ∈ m ^ n, ‖b₀.f e‖ ≤ (ρ : ℝ) ^ n := by
    intro n
    induction n with
    | zero => intro e _; simpa using b₀.le e
    | succ n ih =>
      intro e he
      rw [pow_succ] at he
      induction he using Submodule.mul_induction_on' with
      | mem_mul_mem x hx y hy =>
        rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih x hx) (hb1 y hy) (norm_nonneg _) (by positivity)
      | add x _ y _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  haveI : FiniteDimensional ℚ_[p] E'.toSubalgebra.toSubmodule := hfd
  have hcl : IsClosed (E' : Set (PadicAlgCl p)) := Submodule.closed_of_finiteDimensional E'.toSubalgebra.toSubmodule
  show b₀.f a ∈ (E' : Set (PadicAlgCl p))
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one hε (show (ρ : ℝ) < 1 by exact_mod_cast hρ1)
  obtain ⟨c, hc, hca⟩ := happ n
  refine ⟨b₀.f c, hc, lt_of_le_of_lt ?_ hn'⟩
  rw [dist_eq_norm, ← map_sub]
  exact hbn n _ hca

theorem exists_residue {k S : Type*} [Field k] [IsAlgClosed k] [CommRing S] [IsLocalRing S] [Algebra k S]
    [Module.Finite k S] : Nonempty (S →ₐ[k] k) := by
  have hb : Function.Bijective (Algebra.ofId k (S ⧸ IsLocalRing.maximalIdeal S)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨(AlgEquiv.ofBijective _ hb).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal S))⟩

theorem main : ArtinAllFieldsProofs.CrystallinePath.ST.finiteLocalPointFactorization (p := p) := by
  intro E B b₀ S _ _ _ _ f hf hnil
  haveI := B.cnl.isNoetherianRing
  obtain ⟨E', hfd, hE'⟩ := exists_field_of_pt b₀
  obtain ⟨r⟩ := exists_residue (k := ℂ_[p]) (S := S)
  let g : ℤ_[p] →+* IntegerSubring₂ E := (algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (IntegerSubring₂ E) fun n =>
    ⟨by rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p)]; exact E.algebraMap_mem _,
      by rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p), norm_algebraMap']; exact n.2⟩
  letI algB : Algebra ℤ_[p] B.R := ((algebraMap (IntegerSubring₂ E) B.R).comp g).toAlgebra
  let A := B.R ⧸ RingHom.ker f
  let j : A →+* S := RingHom.kerLift f
  have hinj : Function.Injective j := RingHom.kerLift_injective f
  have hjn : ∀ n : ℤ_[p], j (algebraMap ℤ_[p] A n) = algebraMap ℂ_[p] S (algebraMap ℤ_[p] ℂ_[p] n) := fun n => by
    show f (algebraMap (IntegerSubring₂ E) B.R (g n)) = _
    rw [hf]
    rfl
  let φ : B.R →+* PadicHodge.OE E' := b₀.f.codRestrict (PadicHodge.OE E') fun a => ⟨hE' a, b₀.le a⟩
  have hker : ∀ a ∈ RingHom.ker f, φ a = 0 := fun a ha => by
    have h := hnil a
    rw [RingHom.mem_ker.1 ha, zero_sub] at h
    apply Subtype.ext
    show b₀.f a = 0
    have h2 : IsNilpotent (b₀.f a) :=
      (IsNilpotent.map_iff ((algebraMap ℂ_[p] S).injective.comp (algebraMap (PadicAlgCl p) ℂ_[p]).injective)
        (f := (algebraMap ℂ_[p] S).comp (algebraMap (PadicAlgCl p) ℂ_[p]))).1 (isNilpotent_neg_iff.1 h)
    exact h2.eq_zero
  let π : A →ₐ[ℤ_[p]] PadicHodge.OE E' :=
    { Ideal.Quotient.lift (RingHom.ker f) φ hker with
      commutes' := fun n => Subtype.ext (b₀.lin (g n)) }
  have hrj : ∀ a, r (j a) = algebraMap (PadicAlgCl p) ℂ_[p] (π a) := fun a => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    show r (f b) = algebraMap (PadicAlgCl p) ℂ_[p] (b₀.f b)
    have h := ((hnil b).map r).eq_zero
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
    exact h
  have hπnil : ∀ c, π c = 0 → IsNilpotent c := fun c hc => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine (IsNilpotent.map_iff hinj).1 ?_
    show IsNilpotent (f b)
    have h0 : b₀.f b = 0 := congrArg Subtype.val hc
    have h := hnil b
    rw [h0] at h
    simpa using h
  haveI : Module.Finite ℤ_[p] (PadicHodge.OE E') := PadicHodge.W.fin_OE E'
  haveI : Module.Finite ℤ_[p] (A ⧸ RingHom.ker π) :=
    Module.Finite.of_injective (Ideal.kerLiftAlg π).toLinearMap (Ideal.kerLiftAlg_injective π)
  haveI hfin : Module.Finite ℤ_[p] A :=
    finite_of_nil_ideal (RingHom.ker π) fun c hc => hπnil c hc
  haveI : Module.IsTorsionFree ℤ_[p] A := .mk fun n hn x y hxy => by
    have hne : algebraMap ℤ_[p] ℂ_[p] n ≠ 0 := by
      intro h
      exact hn.ne_zero (Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (h.trans (map_zero _).symm)))
    simp only [Algebra.smul_def] at hxy
    have h := congrArg j hxy
    rw [map_mul, map_mul, hjn] at h
    exact hinj ((hne.isUnit.map (algebraMap ℂ_[p] S)).mul_left_cancel h)
  exact ⟨A, inferInstance, inferInstance, Ideal.Quotient.mk _, j, E', hfd, π, r,
    ⟨hfin, Module.free_of_finite_type_torsion_free'⟩, hinj, rfl, Ideal.Quotient.mk_surjective, hjn,
    fun a => rfl, hπnil, hrj⟩

end ArtinAllFieldsProofs.EfLpEfLpTbfactor
