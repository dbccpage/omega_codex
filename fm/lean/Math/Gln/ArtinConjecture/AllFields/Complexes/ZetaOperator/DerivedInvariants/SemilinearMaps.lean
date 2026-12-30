import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicCohomologyAction
noncomputable section
namespace ArtinAllFields.Zeta.DerivedInvariants
open Ch
variable {A B C P M N : Type} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup P] [DifferentialGrading P] [Module A P] [AddCommGroup M] [DifferentialGrading M] [Module B M]
  [AddCommGroup N] [DifferentialGrading N] [Module C N] {ψ : A →+* B} {e e' n : ℤ} {f g : P → M}

theorem exists_seq {X : Type} (P : ℕ → X → Prop) (R : ℕ → X → X → Prop) {x : X} (h : P 0 x) (step : ∀ k x, P k x → ∃ y, P (k + 1) y ∧ R k x y) :
    ∃ f : ℕ → X, f 0 = x ∧ (∀ k, P k (f k)) ∧ ∀ k, R k (f k) (f (k + 1)) := by
  choose! F a b using step
  have (k : ℕ) : P k (k.rec x F) := k.rec h fun k => a k _
  exact ⟨fun k => k.rec x F, rfl, this, fun k => b k _ (this k)⟩

variable (ψ e f) in
structure Lin : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  smul : ∀ a x, f (a • x) = ψ a • f x
  deg : Deg e f

def Lin.map (h : Lin ψ e f) : P →ₛₗ[ψ] M := ⟨⟨f, h.add⟩, h.smul⟩
theorem Lin.of (f : P →ₛₗ[ψ] M) (h : Deg e f) : Lin ψ e f := ⟨f.map_add, f.map_smulₛₗ, h⟩
theorem Lin.zero (h : Lin ψ e f) : f 0 = 0 := h.map.map_zero
theorem Lin.neg (h : Lin ψ e f) (x) : f (-x) = -f x := h.map.map_neg x
theorem Lin.plus (h : Lin ψ e f) (k : Lin ψ e g) : Lin ψ e fun x => f x + g x :=
  ⟨fun _ _ => by rw [h.add, k.add]; abel, by simp [h.smul, k.smul], fun _ _ m => add_mem (h.deg m) (k.deg m)⟩
theorem Lin.zsmul (h : Lin ψ e f) (n : ℤ) : Lin ψ e fun x => n • f x := .of (n • h.map) fun _ _ m => zsmul_mem (h.deg m) n
theorem Lin.sub (h : Lin ψ e f) (k : Lin ψ e g) : Lin ψ e fun x => f x - g x := .of (h.map - k.map) fun _ _ m => sub_mem (h.deg m) (k.deg m)
theorem Lin.comp {χ : B →+* C} {g : M → N} (k : Lin χ e' g) (h : Lin ψ e f) (eq : e + e' = n := by omega) : Lin (χ.comp ψ) n fun x => g (f x) :=
  ⟨by simp [h.add, k.add], by simp [h.smul, k.smul], eq ▸ k.deg.comp h.deg⟩
theorem Lin.ring {χ : A →+* B} (h : Lin ψ e f) (eq : ∀ a, ψ a = χ a) : Lin χ e f := RingHom.ext eq ▸ h
theorem lin_zero : Lin ψ e fun _ : P => (0 : M) := .of 0 fun _ _ _ => zero_mem _
theorem Lin.sum {J : Type} (s : Finset J) {f : J → P → M} (h : ∀ j, Lin ψ e (f j)) : Lin ψ e fun x => ∑ j ∈ s, f j x :=
  ⟨by simp [(h _).add, Finset.sum_add_distrib], by simp [(h _).smul, Finset.smul_sum], fun _ _ m => sum_mem fun j _ => (h j).deg m⟩
theorem lin_d (h : IsDifferentialGraded A P) : Lin (.id A) (-1) (d : P → P) := ⟨map_add _, h.d_smul, fun _ _ => h.d_mem⟩
theorem Lin.left (h : Lin ψ e f) (hM : IsDifferentialGraded B M) (eq : e - 1 = n := by omega) : Lin ψ n fun x => d (f x) := (lin_d hM).comp h
theorem Lin.right (h : Lin ψ e f) (hP : IsDifferentialGraded A P) (eq : e - 1 = n := by omega) : Lin ψ n fun x => f (d x) := h.comp (lin_d hP)

theorem Lin.part (h : Lin ψ 0 f) (hP : IsDifferentialGraded A P) (hM : IsDifferentialGraded B M) (n) : ∀ x, f (hP.part n x) = hM.part n (f x) :=
  hP.induct (fun i x m => by rw [hP.part_apply _ m, hM.part_apply _ (h.deg m), add_zero, apply_ite f, h.zero])
    fun x y a b => by simp only [map_add, h.add, a, b]
theorem Lin.homog (h : Lin ψ 0 f) (hP : IsDifferentialGraded A P) (hM : IsDifferentialGraded B M) {y} (m : y ∈ DifferentialGrading.X n) : (∃ x, y = f x) → ∃ x ∈ DifferentialGrading.X n, y = f x :=
  fun ⟨x, e⟩ => ⟨_, hP.part_mem n x, by rw [h.part hP hM, ← e, hM.part_self m]⟩
theorem lin_smul (h : IsDifferentialGraded A P) (a : A) : Lin (.id A) 0 fun x : P => a • x :=
  ⟨smul_add a, smul_comm a, fun _ _ m => h.smul_mem a (by rwa [add_zero])⟩

theorem Lin.lift [Module.Projective A P] {χ : B →+* C} {g : M → N} (hg : Lin χ 0 g) (hP : IsDifferentialGraded A P) (hM : IsDifferentialGraded B M) (hN : IsDifferentialGraded C N) (ψ : A →+* B)
    {f : P → N} (hf : Lin (χ.comp ψ) e f) (h : ∀ x, ∃ y, f x = g y) : ∃ l, Lin ψ e l ∧ ∀ x, f x = g (l x) := by
  let _ := Module.compHom M ψ
  let _ := Module.compHom N (χ.comp ψ)
  let G : M →ₗ[A] N := ⟨⟨g, hg.add⟩, fun a => hg.smul (ψ a)⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property G.rangeRestrict
    (.codRestrict _ ⟨⟨f, hf.add⟩, hf.smul⟩ fun x => (h x).imp fun _ => Eq.symm) G.surjective_rangeRestrict
  replace hl (x) : g (l x) = f x := congrArg Subtype.val (LinearMap.congr_fun hl x)
  obtain ⟨L, hL⟩ : ∃ L : P →ₗ[A] M, ∀ n, ∀ x ∈ DifferentialGrading.X n, L x = hM.part (n + e) (l x) :=
    hP.exists_glue fun n => ⟨(hM.part (n + e)).toAddHom, fun a => (hM.part _).map_smul (ψ a)⟩ ∘ₗ l
  exact ⟨L, ⟨L.map_add, L.map_smul, fun n x m => hL n x m ▸ hM.part_mem _ _⟩, hP.induct
    (fun n x m => by rw [hL n x m, hg.part hM hN, hl, hN.part_self (hf.deg m)]) fun x y a b => by rw [map_add, hf.add, hg.add, a, b]⟩

end ArtinAllFields.Zeta.DerivedInvariants
