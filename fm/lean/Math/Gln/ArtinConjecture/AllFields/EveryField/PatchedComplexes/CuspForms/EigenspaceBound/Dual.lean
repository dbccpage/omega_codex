import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
open CategoryTheory
variable {T Γ X Y W : Type} [CommRing T] [Group Γ] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

theorem factor (f : X →ₗ[ℂ] Y) (g : X →ₗ[ℂ] W) (h : ∀ x, f x = 0 → g x = 0) : ∃ l : Y →ₗ[ℂ] W, ∀ x, l (f x) = g x := by
  obtain ⟨s, hs⟩ := ((LinearMap.ker f).liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  exact ⟨(LinearMap.ker f).liftQ g h ∘ₗ s, fun x => congrArg ((LinearMap.ker f).liftQ g h) (LinearMap.congr_fun hs (Submodule.Quotient.mk x))⟩

section
variable {c : ComplexShape ℕ} (K : HomologicalComplex (ModuleCat.{0} T) c) (n : ℕ)

theorem pi_surj : Function.Surjective (K.homologyπ n).hom := (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem i_inj : Function.Injective (K.iCycles n).hom := (ModuleCat.mono_iff_injective _).1 inferInstance

theorem d_zero (x : K.X n) : (K.d n (c.next n)).hom x = 0 ↔ ∃ z, (K.iCycles n).hom z = x :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.mk _ _ (K.iCycles_d n (c.next n))).exact_of_f_is_kernel (K.cyclesIsKernel n _ rfl)) x

theorem pi_zero (z : K.cycles n) : (K.homologyπ n).hom z = 0 ↔ ∃ x, (K.d (c.prev n) n).hom x = (K.iCycles n).hom z := by
  rw [← K.toCycles_i]
  exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((ShortComplex.mk _ _ (K.toCycles_comp_homologyπ (c.prev n) n)).exact_of_g_is_cokernel (K.homologyIsCokernel _ n rfl)) z).trans
    (exists_congr fun _ => (i_inj K n).eq_iff.symm)

theorem map_pi (f : K ⟶ K) (z : K.cycles n) : ∃ w, (HomologicalComplex.homologyMap f n).hom ((K.homologyπ n).hom z) = (K.homologyπ n).hom w ∧
    (K.iCycles n).hom w = (f.f n).hom ((K.iCycles n).hom z) :=
  ⟨(HomologicalComplex.cyclesMap f n).hom z, congrArg (·.hom z) (HomologicalComplex.homologyπ_naturality f n), congrArg (·.hom z) (HomologicalComplex.cyclesMap_i f n)⟩

theorem map_scalar (f : K ⟶ K) (t : T) (h : ∀ x, (f.f n).hom x = t • x) (y) : (HomologicalComplex.homologyMap f n).hom y = t • y := by
  obtain ⟨z, rfl⟩ := pi_surj K n y
  obtain ⟨w, a, b⟩ := map_pi K n f z
  rw [h, ← map_smul] at b
  rw [a, i_inj K n b, map_smul]
end

theorem exists_dualComplex_homology_pairing (K : ChainComplex (ModuleCat.{0} ℂ) ℕ) (L : CochainComplex (ModuleCat.{0} T) ℕ) (e : ∀ n, L.X n ≃+ Module.Dual ℂ (K.X n))
    (he : ∀ i j, i + 1 = j → ∀ y, e j ((L.d i j).hom y) = e i y ∘ₗ (K.d j i).hom) (n : ℕ) : ∃ Φ : L.homology n ≃+ Module.Dual ℂ (K.homology n),
      (∀ (t : T) (c : ℂ), (∀ y, e n (t • y) = c • e n y) → ∀ y, Φ (t • y) = c • Φ y) ∧
      ∀ (t : T) (f : K ⟶ K), (∀ y, e n (t • y) = e n y ∘ₗ (f.f n).hom) → ∀ y x, Φ y ((HomologicalComplex.homologyMap f n).hom x) = Φ (t • y) x := by
  replace he (i j y x) : e j ((L.d i j).hom y) x = e i y ((K.d j i).hom x) := by
    by_cases h : i + 1 = j
    · rw [he i j h]; rfl
    · rw [L.shape i j h, K.shape j i h]; simp
  have n1 : (ComplexShape.down ℕ).prev n = (ComplexShape.up ℕ).next n := by simp
  have n2 : (ComplexShape.down ℕ).next n = (ComplexShape.up ℕ).prev n := by cases n <;> simp
  have pK := pi_zero K n
  have dK := d_zero K n
  rw [n1] at pK
  rw [n2] at dK
  have (y : L.homology n) : ∃ l : Module.Dual ℂ (K.homology n), ∀ z, (L.homologyπ n).hom z = y → ∀ c,
      l ((K.homologyπ n).hom c) = e n ((L.iCycles n).hom z) ((K.iCycles n).hom c) := by
    obtain ⟨y, rfl⟩ := pi_surj L n y
    obtain ⟨l, hl⟩ := factor (K.homologyπ n).hom (e n ((L.iCycles n).hom y) ∘ₗ (K.iCycles n).hom) fun c hc => by
      obtain ⟨x, hx⟩ := (pK c).1 hc
      rw [LinearMap.comp_apply, ← hx, ← he, (d_zero L n _).2 ⟨y, rfl⟩, map_zero]; rfl
    refine ⟨l, fun z hz c => ?_⟩
    obtain ⟨x, hx⟩ := (pi_zero L n (y - z)).1 (by rw [map_sub, hz, sub_self])
    rw [hl, LinearMap.comp_apply, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← map_sub, ← hx, he, (dK _).2 ⟨c, rfl⟩, map_zero]
  choose Φ hΦ using this
  replace hΦ := fun z => hΦ _ z rfl
  have ex {f g : Module.Dual ℂ (K.homology n)} (h : ∀ c, f ((K.homologyπ n).hom c) = g ((K.homologyπ n).hom c)) : f = g :=
    LinearMap.ext ((pi_surj K n).forall.2 h)
  have add : ∀ a b, Φ (a + b) = Φ a + Φ b := (pi_surj L n).forall₂.2 fun a b => ex fun c => by
    rw [← map_add, LinearMap.add_apply, hΦ, hΦ, hΦ, map_add, map_add]; rfl
  refine ⟨.ofBijective (AddMonoidHom.mk' Φ add) ⟨(injective_iff_map_eq_zero _).2 ((pi_surj L n).forall.2 fun z (hz : Φ _ = 0) => ?_), fun l => ?_⟩,
    fun t c h => (pi_surj L n).forall.2 fun z => ex fun x => ?_, fun t f h => (pi_surj L n).forall.2 fun z => (pi_surj K n).forall.2 fun x => ?_⟩
  · obtain ⟨l, hl⟩ := factor (K.d n ((ComplexShape.up ℕ).prev n)).hom (e n ((L.iCycles n).hom z)) fun x hx => by
      obtain ⟨c, rfl⟩ := (dK x).1 hx
      rw [← hΦ, hz]; rfl
    obtain ⟨w, rfl⟩ := (e _).surjective l
    exact (pi_zero L n z).2 ⟨w, (e n).injective (LinearMap.ext fun x => by rw [he, hl])⟩
  · obtain ⟨m, hm⟩ := factor (K.iCycles n).hom (l ∘ₗ (K.homologyπ n).hom) fun x hx => by rw [(map_eq_zero_iff _ (i_inj K n)).1 hx, map_zero]
    obtain ⟨w, rfl⟩ := (e _).surjective m
    obtain ⟨z, rfl⟩ := (d_zero L n w).1 <| (e _).map_eq_zero_iff.1 <| LinearMap.ext fun x => by
      obtain ⟨c, hc⟩ := (dK ((K.d _ n).hom x)).1 (by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]; rfl)
      rw [he, ← hc, hm, LinearMap.comp_apply, (pK c).2 ⟨x, hc.symm⟩, map_zero]; rfl
    exact ⟨(L.homologyπ n).hom z, ex fun c => (hΦ z c).trans (hm c)⟩
  · change Φ _ _ = c • Φ _ _
    rw [← (L.homologyπ n).hom.map_smul, hΦ, hΦ, (L.iCycles n).hom.map_smul, h]; rfl
  · change Φ _ _ = Φ _ _
    obtain ⟨w, a, b⟩ := map_pi K n f x
    rw [a, ← (L.homologyπ n).hom.map_smul, hΦ, hΦ, (L.iCycles n).hom.map_smul, h, b]; rfl

theorem groupHomology_dual (A : Rep.{0} ℂ Γ) (C : Rep.{0} T Γ) (P : C ≃+ Module.Dual ℂ A) (hP : ∀ γ y, P (C.ρ γ y) = P y ∘ₗ A.ρ γ⁻¹) (n : ℕ) :
    ∃ Φ : groupCohomology C n ≃+ Module.Dual ℂ (groupHomology A n), (∀ (t : T) (c : ℂ), (∀ y, P (t • y) = c • P y) → ∀ y, Φ (t • y) = c • Φ y) ∧
      ∀ (t : T) (f : A ⟶ A), (∀ y, P (t • y) = P y ∘ₗ f.hom.toLinearMap) → ∀ y x, Φ y (((groupHomology.functor ℂ Γ n).map f).hom x) = Φ (t • y) x := by
  have (n : ℕ) : ∃ e : ((Fin n → Γ) → C) ≃+ Module.Dual ℂ ((Fin n → Γ) →₀ A), ∀ y g a, e y (.single g a) = P (y g) a :=
    ⟨(AddEquiv.piCongrRight fun _ => P).trans (Finsupp.lsum ℂ).toAddEquiv, fun y g a => Finsupp.lsum_single ℂ _ _ _⟩
  choose e he using this
  have d (i y g a) : e (i + 1) (inhomogeneousCochains.d C i y) (.single g a) = e i y (groupHomology.inhomogeneousChains.d A i (.single g a)) := by
    rw [groupHomology.inhomogeneousChains.d_single, he, map_add, map_sum, he]
    change P (C.ρ (g 0) (y fun i => g i.succ) + ∑ j : Fin (i + 1), (-1 : T) ^ ((j : ℕ) + 1) • y (Fin.contractNth j (· * ·) g)) a = _
    rw [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, hP]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
    rcases (j.1 + 1).even_or_odd with h | h <;> simp only [h.neg_one_pow, neg_smul, one_smul, map_neg, he, LinearMap.neg_apply]
  obtain ⟨Φ, a, b⟩ := exists_dualComplex_homology_pairing (groupHomology.inhomogeneousChains A) (groupCohomology.inhomogeneousCochains C) e (by
    rintro i _ rfl y
    rw [groupCohomology.inhomogeneousCochains.d_def, groupHomology.inhomogeneousChains.d_def]
    exact Finsupp.lhom_ext (d i y)) n
  refine ⟨Φ, fun t c h => a t c fun y => Finsupp.lhom_ext fun g x => ?_,
    fun t f h => b t (groupHomology.chainsMap (.id Γ) f) fun y => Finsupp.lhom_ext fun g x => ?_⟩
  · exact (he n _ g x).trans ((LinearMap.congr_fun (h (y g)) x).trans (congrArg (c • ·) (he n y g x).symm))
  · exact (he n _ g x).trans ((LinearMap.congr_fun (h (y g)) x).trans
      ((congrArg (e n y) (groupHomology.chainsMap_f_single (.id Γ) f n g x)).trans (he n y _ _)).symm)

def tor (C : Rep.{0} T Γ) (s : Set T) : Submodule T C where
  carrier := {x | ∀ t ∈ s, t • x = 0}
  zero_mem' _ _ := smul_zero _
  add_mem' a b t m := by rw [smul_add, a t m, b t m, add_zero]
  smul_mem' c x a t m := by rw [smul_comm, a t m, smul_zero]

abbrev tors (C : Rep.{0} T Γ) (s : Set T) : Rep.{0} T Γ :=
  .of (C.ρ.subrepresentation (tor C s) fun g x h t m => by rw [← map_smul, h t m, map_zero])

variable [Algebra ℂ T] {G : Type} [Group G] {L : ArithmeticGroupCohomology.Level ℂ G} (a : L.Act T)

def ev (f : ArithmeticGroupCohomology.Fn a W) : MonoidAlgebra ℂ G →ₗ[ℂ] W where
  toFun x := ArithmeticGroupCohomology.transl W x f.val 1
  map_add' x y := by simp
  map_smul' c x := by simp

theorem ev_single (f : ArithmeticGroupCohomology.Fn a W) (g c) : ev a f (.single g c) = c • f.val g := (ArithmeticGroupCohomology.transl_single _ _ _ _).trans (by rw [one_mul])

theorem ev_mul (f : ArithmeticGroupCohomology.Fn a W) (x y) : ev a f (x * y) = ArithmeticGroupCohomology.transl W x (ArithmeticGroupCohomology.transl W y f.val) 1 :=
  congrFun (LinearMap.congr_fun (map_mul (ArithmeticGroupCohomology.transl W) x y) f.val) 1

theorem ev_smul (f : ArithmeticGroupCohomology.Fn a W) (t : T) (x) : ev a (t • f) x = ev a f (x * a.op t) := (ev_mul a f _ _).symm

theorem ev_inj {f g : ArithmeticGroupCohomology.Fn a W} (h : ∀ x, ev a f x = ev a g x) : f = g := ArithmeticGroupCohomology.Fn.ext fun x => by simpa only [ev_single, one_smul] using h (.single x 1)

theorem ev_zero {s : Set T} {f : ArithmeticGroupCohomology.Fn a W} (h : ∀ t ∈ s, t • f = 0) {x} (m : x ∈ L.ideal ⊔ .span (a.op '' s)) : ev a f x = 0 := by
  let J : Ideal (MonoidAlgebra ℂ G) := (Ideal.torsionOf (Module.End ℂ (G → W)) (G → W) f.val).comap (ArithmeticGroupCohomology.transl W)
  have : L.ideal ⊔ .span (a.op '' s) ≤ J := sup_le (L.mem_sub.1 f.2) (Ideal.span_le.2 (by rintro _ ⟨t, m, rfl⟩; exact congrArg ArithmeticGroupCohomology.Fn.val (h t m)))
  exact congrFun (show ArithmeticGroupCohomology.transl W x f.val = 0 from this m) 1

theorem exists_ev {s : Set T} (l : MonoidAlgebra ℂ G →ₗ[ℂ] W) (h : ∀ x ∈ L.ideal ⊔ .span (a.op '' s), l x = 0) :
    ∃ f : ArithmeticGroupCohomology.Fn a W, (∀ t ∈ s, t • f = 0) ∧ ∀ x, ev a f x = l x := by
  have k (x : MonoidAlgebra ℂ G) (g : G) : ArithmeticGroupCohomology.transl W x (fun g => l (.single g 1)) g = l (.single g 1 * x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add s t hs ht => simp [hs, ht, mul_add]
    | single h c => rw [ArithmeticGroupCohomology.transl_single, ← map_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_comm c]
  have z {x} (m : x ∈ L.ideal ⊔ .span (a.op '' s)) : ArithmeticGroupCohomology.transl W x (fun g => l (.single g 1)) = 0 := funext fun g => (k x g).trans (h _ (Ideal.mul_mem_left _ _ m))
  exact ⟨⟨_, L.mem_sub.2 fun x m => z (Ideal.mem_sup_left m)⟩, fun t m => Subtype.ext (z (Ideal.mem_sup_right (Ideal.subset_span ⟨t, m, rfl⟩))),
    fun x => (k x 1).trans (congrArg l (one_mul x))⟩

theorem divisible {s : Set T} {u : T} (h : ∀ x, x * a.op u ∈ L.ideal ⊔ .span (a.op '' s) → x ∈ L.ideal ⊔ .span (a.op '' s))
    (y : ArithmeticGroupCohomology.Fn a W) (hy : ∀ t ∈ s, t • y = 0) : ∃ f : ArithmeticGroupCohomology.Fn a W, (∀ t ∈ s, t • f = 0) ∧ u • f = y := by
  let J : Submodule ℂ (MonoidAlgebra ℂ G) := Submodule.restrictScalars ℂ (L.ideal ⊔ Ideal.span (a.op '' s))
  obtain ⟨l, hl⟩ := factor (J.mkQ ∘ₗ LinearMap.mulRight ℂ (a.op u)) (ev a y) fun x z => ev_zero a hy (h x ((Submodule.Quotient.mk_eq_zero J).1 z))
  obtain ⟨f, m, hf⟩ := exists_ev a (s := s) (l ∘ₗ J.mkQ) fun x m => (congrArg l ((Submodule.Quotient.mk_eq_zero J).2 m)).trans l.map_zero
  exact ⟨f, m, ev_inj a fun x => by rw [ev_smul, hf]; exact hl x⟩

theorem kills {s : Set T} {u : T} (h : a.op u ∈ L.ideal ⊔ .span (a.op '' s)) (y : ArithmeticGroupCohomology.Fn a W) (hy : ∀ t ∈ s, t • y = 0) : u • y = 0 :=
  ArithmeticGroupCohomology.Fn.ext fun g => by
    have := ev_zero a hy (Ideal.mul_mem_left _ (.single g 1) h)
    rwa [← ev_smul, ev_single, one_smul] at this

theorem exists_hom (ρ : Representation ℂ Γ W) (ι : Γ →* G) (τ : Representation ℂ Γ Y) {s : Set T} (q : MonoidAlgebra ℂ G →ₗ[ℂ] Y) (sur : Function.Surjective q)
    (ker : ∀ x, q x = 0 ↔ x ∈ L.ideal ⊔ .span (a.op '' s)) (eq : ∀ γ x, q (.single (ι γ) 1 * x) = τ γ (q x)) :
    ∃ E : tors (AutomorphicCohomology.coefficientModule a ρ ι) s ≃+ (Y →ₗ[ℂ] W), (∀ γ f y, E ((tors (AutomorphicCohomology.coefficientModule a ρ ι) s).ρ γ f) y = ρ γ (E f (τ γ⁻¹ y))) ∧
      ∀ (t : T) f x, E (t • f) (q x) = E f (q (x * a.op t)) := by
  choose E hE using fun f : tor (AutomorphicCohomology.coefficientModule a ρ ι) s => factor q (ev a f.1) fun x z => ev_zero a f.2 ((ker x).1 z)
  have add (f g) : E (f + g) = E f + E g := LinearMap.ext (sur.forall.2 fun x => by
    rw [LinearMap.add_apply, hE, hE, hE]; exact congrFun ((ArithmeticGroupCohomology.transl W x).map_add (ArithmeticGroupCohomology.Fn.val f.1) (ArithmeticGroupCohomology.Fn.val g.1)) 1)
  refine ⟨.ofBijective (AddMonoidHom.mk' E add) ⟨fun f g (h : E f = E g) => Subtype.ext (ev_inj a fun x => by rw [← hE, ← hE, h]), fun l => ?_⟩,
    fun γ f => sur.forall.2 fun x => ?_, fun t f x => (hE _ _).trans ((ev_smul a f.1 t x).trans (hE _ _).symm)⟩
  · obtain ⟨f, m, hf⟩ := exists_ev a (s := s) (l ∘ₗ q) fun x m => (congrArg l ((ker x).2 m)).trans l.map_zero
    exact ⟨⟨f, m⟩, LinearMap.ext (sur.forall.2 fun x => (hE _ x).trans (hf x))⟩
  · change E _ _ = ρ γ (E _ _)
    rw [← eq, hE, hE]
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [mul_zero, map_zero]
    | add s t hs ht => rw [mul_add, map_add, map_add, map_add, hs, ht]
    | single h c => rw [MonoidAlgebra.single_mul_single, ev_single, ev_single, one_mul, map_smul, map_inv]; rfl

theorem mul_op_alg (q : MonoidAlgebra ℂ G →ₗ[ℂ] Y) (z : ∀ x ∈ L.ideal, q x = 0) (c : ℂ) (x) : q (x * a.op (algebraMap ℂ T c)) = c • q x := by
  have := z _ (Ideal.mul_mem_left _ x (a.alg c))
  rwa [mul_sub, map_sub, sub_eq_zero, ← Algebra.commutes, ← Algebra.smul_def, map_smul] at this

theorem mul_op {α β : Type} (a : L.Act (MvPolynomial (α ⊕ β) ℂ)) (c : β → ℂ) (q : MonoidAlgebra ℂ G →ₗ[ℂ] Y) (o : MvPolynomial α ℂ →ₐ[ℂ] Module.End ℂ Y)
    (z : ∀ x ∈ L.ideal, q x = 0) (l : ∀ x b, q (x * a.op (.X (.inl b))) = o (.X b) (q x)) (r : ∀ x b, q (x * a.op (.X (.inr b) - .C (c b))) = 0) (t x) :
    q (x * a.op t) = o (MvPolynomial.aeval (Sum.elim .X fun b => .C (c b)) t) (q x) := by
  have k {u v} (h : u - v ∈ L.ideal) (x) : q (x * u) = q (x * v) := by rw [← sub_eq_zero, ← map_sub, ← mul_sub]; exact z _ (Ideal.mul_mem_left _ x h)
  have C (d x) : q (x * a.op (.C d)) = o (.C d) (q x) := (mul_op_alg a q z d x).trans (LinearMap.congr_fun (o.commutes d) (q x)).symm
  induction t using MvPolynomial.induction_on with
  | C d => rw [MvPolynomial.aeval_C]; exact C d x
  | add s t hs ht => rw [k (a.add s t), mul_add, map_add, hs, ht, map_add, map_add]; rfl
  | mul_X t i ht =>
    rw [k (a.mul _ _), ← mul_assoc, mul_comm t, map_mul (MvPolynomial.aeval _), map_mul o, Module.End.mul_apply, ← ht, MvPolynomial.aeval_X]
    rcases i with b | b
    · exact l _ b
    · rw [← sub_add_cancel (MvPolynomial.X (Sum.inr b)) (.C (c b)), k (a.add _ _), mul_add, map_add, r, zero_add]; exact C _ _

variable (Y W) in
theorem exists_pair [FiniteDimensional ℂ W] : ∃ D : (Y →ₗ[ℂ] W) ≃ₗ[ℂ] Module.Dual ℂ (TensorProduct ℂ (Module.Dual ℂ W) Y), ∀ f w y, D f (w ⊗ₜ y) = w (f y) :=
  ⟨(Module.evalEquiv ℂ W).congrRight ≪≫ₗ LinearMap.lflip ≪≫ₗ TensorProduct.lift.equiv (.id ℂ) _ _ _, fun _ _ _ => rfl⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.EigenspaceBound
