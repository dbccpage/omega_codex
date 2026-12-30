import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.FibreAnnihilator
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.Idempotent
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open CategoryTheory Function ArtinAllFields.OperatorCalculus TensorProduct
variable {T R k : Type} [CommRing T] [CommRing R] [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx T} {j : ℤ} {x : T →+* R} {x₀ : T →+* k} {u : T} {r : ℤ → ℕ}

theorem tens_mul (f g : End Y) : (tens x).cx.map (f * g : End Y) = (tens x).cx.map g ≫ (tens x).cx.map f := (tens x).cx.map_comp g f

def coef (c : Vec ((tens x).cx.obj Y) j) : End Y →ₛₗ[x] R where
  toFun f := c.val ((tens x).cx.map f)
  map_add' _ _ := (congrArg c.val (tens x).cx.map_add).trans ((ThetaCoefficients.matrixCoeffLinearMap c).map_add _ _)
  map_smul' a (f : Y ⟶ Y) := (congrArg c.val (show (tens x).cx.map (a • f) = x a • (tens x).cx.map f by simp only [Coeff.coeffComplex_map_smul])).trans ((ThetaCoefficients.matrixCoeffLinearMap c).map_smul _ _)

section
variable (c : Vec ((tens x).cx.obj Y) j)
theorem coef_apply (f : End Y) : coef c f = c.val ((tens x).cx.map f) := rfl
theorem coef_one : coef c 1 = 1 := (congrArg c.val ((tens x).cx.map_id Y)).trans c.one

theorem coef_null {f : End Y} (h : RankAt x f j 0) : coef c f = 0 := by
  have := LinearMap.congr_fun (RankOneValues.cohomologyMap_eq_zero_of_rankAt (tens x) h) (RankOneValues.cls _ j ⟨c.v, c.cyc⟩)
  rw [RankOneValues.cohomologyMap_class, LinearMap.zero_apply, RankOneValues.cls_zero] at this
  obtain ⟨y, e⟩ := this
  exact (congrArg c.ℓ e).symm.trans (LinearMap.congr_fun c.cocyc y)

def IsProjectorUpToUnit (z : End Y) : Prop := ∃ u : R, c.IsProj (u • (tens x).cx.map z)

theorem vec_conj {c : Vec Y j} {e} (h : c.IsProj e) (f : Y ⟶ Y) (o : u * c.val (f ≫ f) = 1) :
    ∃ c' : Vec Y j, c'.IsProj (u • f ≫ e ≫ f) ∧ ∀ g, c'.val g = u * c.val (f ≫ g ≫ f) := by
  obtain ⟨a, b, eq⟩ := h.eq
  refine ⟨⟨(f.f j).hom c.v, u • c.ℓ ∘ₗ (f.f j).hom, InductionComplexes.cyc c f, by rw [LinearMap.smul_comp, InductionComplexes.cocyc, smul_zero], o⟩,
    ⟨fun i l => (((h.above i l).postcomp f).precomp f).smul u, u • f.f _ ≫ a ≫ f.f _, u • f.f _ ≫ b ≫ f.f _, ?_⟩, fun _ => rfl⟩
  ext y
  simp [eq, ModuleAnnihilators.d_comm f, mul_smul, -HomologicalComplex.Hom.comm, -HomologicalComplex.Hom.comm_assoc]

variable {c} {z : End Y}
theorem IsProjectorUpToUnit.conj (h : IsProjectorUpToUnit c z) (f : End Y) {u} (o : u * coef c (f * f) = 1) : ∃ c' : Vec ((tens x).cx.obj Y) j, IsProjectorUpToUnit c' (f * z * f) ∧ ∀ g, coef c' g = u * coef c (f * g * f) := by
  obtain ⟨v, h⟩ := h
  simp only [IsProjectorUpToUnit, coef_apply, tens_mul] at o ⊢
  obtain ⟨c', h, e⟩ := vec_conj h _ o
  exact ⟨c', ⟨u * v, by simpa only [Linear.smul_comp, Linear.comp_smul, smul_smul] using h⟩, fun _ => e _⟩

theorem IsProjectorUpToUnit.thin (h : IsProjectorUpToUnit c z) : IsUnit (coef c z) ∧ ∀ a, coef c (z * a) = coef c z * coef c a ∧ coef c (a * z) = coef c z * coef c a := by
  obtain ⟨u, h⟩ := h
  have (a b : End Y) : u * coef c (a * z * b) = coef c a * coef c b := by
    simp only [coef_apply, tens_mul]
    rw [← ThetaCoefficients.val_inner h, Linear.smul_comp, Linear.comp_smul]
    exact ((ThetaCoefficients.matrixCoeffLinearMap c).map_smul u _).symm
  have l := this 1
  have r := (this · 1)
  have o := l 1
  simp only [coef_one, one_mul, mul_one] at l r o
  exact ⟨.of_mul_eq_one_right _ o, fun a => ⟨by linear_combination coef c z * l a - coef c (z * a) * o, by linear_combination coef c z * r a - coef c (a * z) * o⟩⟩
end

theorem null_of_eq {f : Y ⟶ Y} (h : ModuleAnnihilators.NullAt (j - 1) j f) : RankAt x f j 0 :=
  let ⟨a, b, e⟩ := h; ⟨1, by simp, a, b, 0, 0, by simp [e]⟩

theorem null_smul (f : Y ⟶ Y) (z : x u = 0) : RankAt x (u • f) j 0 :=
  ⟨1, by simp, 0, 0, 0, 0, by simpa using Submodule.smul_mem_smul (I := RingHom.ker x) z (Submodule.mem_top (R := T) (x := f.f j))⟩

theorem of_id {f : Y ⟶ Y} {n} (h : RankAt (.id T) f j n) : RankAt x f j n := h.of_ker (fun _ e => (congrArg x e).trans x.map_zero) fun _ u => u.map x

section
variable (fr : ∀ y, ∃ a c, x₀ c ≠ 0 ∧ x₀ c * y = x₀ a) {M N : ModuleCat.{0} T} [Module.Free T M] [Module.Finite T M]

include fr in
theorem hom_lift (g : (tens x₀).F.obj M ⟶ (tens x₀).F.obj N) : ∃ c f, x₀ c ≠ 0 ∧ (tens x₀).F.map f = x₀ c • g := by
  let := x₀.toAlgebra
  have sm (c : T) (f : M →ₗ[T] N) : (c • f).baseChange k = x₀ c • f.baseChange k := (LinearMap.baseChange_smul c f).trans (algebraMap_smul k c _).symm
  have (g : k ⊗[T] M →ₗ[k] k ⊗[T] N) : ∃ (c : T) (f : M →ₗ[T] N), x₀ c ≠ 0 ∧ f.baseChange k = x₀ c • g := by
    refine (ModuleAnnihilators.isBaseChange_baseChangeHom (R := T) (k := k) (F := M) (P := N)).inductionOn g (motive := fun g => ∃ (c : T) (f : M →ₗ[T] N), x₀ c ≠ 0 ∧ f.baseChange k = x₀ c • g)
      (fun f => ⟨1, f, by simp⟩) ?_ ?_
    · rintro y g ⟨c, f, n, e⟩
      obtain ⟨a, d, m, k⟩ := fr y
      exact ⟨c * d, a • f, by simp [n, m], by rw [sm, e, ← k, map_mul]; module⟩
    · rintro g g' ⟨c, f, n, e⟩ ⟨c', f', n', e'⟩
      exact ⟨c * c', c' • f + c • f', by simp [n, n'], by rw [LinearMap.baseChange_add, sm, sm, e, e', map_mul]; module⟩
  obtain ⟨c, f, n, e⟩ := this g.hom
  exact ⟨c, ModuleCat.ofHom f, n, ModuleCat.hom_ext e⟩

theorem hom_ker [Module.Free T N] (f : M ⟶ N) (z : (tens x).F.map f = 0) : f ∈ RingHom.ker x • (⊤ : Submodule T (M ⟶ N)) := by
  let a := Module.Free.chooseBasis T M
  let b := Module.Free.chooseBasis T N
  have sm (m) : Mod.Sm (RingHom.ker x) (f.hom m) := by
    rw [← b.linearCombination_repr (f.hom m), Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ trivial
    exact (CoefficientChange.form_vec (tens x) (b.coord i) (f.hom m)).symm.trans (by rw [← CoefficientChange.map_vec, z]; simp)
  have : f.hom = ∑ i, LinearMap.smulRightₗ (a.coord i) (f.hom (a i)) := a.ext fun i => by classical simp [Finsupp.single_apply]
  have : Mod.Sm (RingHom.ker x) f.hom := by rw [this]; exact Submodule.sum_mem _ fun i _ => (sm _).map _
  exact this.map (ModuleCat.homLinearEquiv (S := T)).symm.toLinearMap

theorem of_model {P : ArtinAllFields.OperatorCalculus.Cx T} (e : HomotopyEquiv P Y) {f : Y ⟶ Y} {n} (h : RankAt x (e.hom ≫ f ≫ e.inv) j n) : RankAt x f j n :=
  (RieszCalculus.near (Htpy.null x ⟨by simpa using e.homotopyInvHomId.comp (e.homotopyInvHomId.compLeft f)⟩ j)).1 ((h.postcomp e.hom).precomp e.inv)

variable (B : Sh.Betti u Y r) (hu : IsUnit u) (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i))
include B hu bd

include fr in
theorem descend {f : Y ⟶ Y} {n} (h : RankAt (.id k) ((tens x₀).cx.map f) j n) : RankAt x₀ f j n := by
  obtain ⟨P, ff, -, ⟨e⟩⟩ := B.exists_free hu bd
  obtain ⟨_, _⟩ := forall_and.1 ff
  replace h := (h.postcomp ((tens x₀).cx.map e.inv)).precomp ((tens x₀).cx.map e.hom)
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  apply of_model e
  generalize e.hom ≫ f ≫ e.inv = g at h
  obtain ⟨y, ny, a, b, s, t, m⟩ := (CoefficientChange.rankAt_iff (CoefficientChange.free (tens x₀) n)).1 h
  rw [show RingHom.ker (RingHom.id k) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot] at m
  obtain ⟨a, b, s, t, m⟩ : ∃ (a : (tens x₀).F.obj (P.X j) ⟶ _) (b : _ ⟶ (tens x₀).F.obj (P.X j))
    (s : (tens x₀).F.obj (P.X j) ⟶ (tens x₀).F.obj (.of T (Fin n → T))) (t : _ ⟶ (tens x₀).F.obj (P.X j)),
    y • (tens x₀).F.map (g.f j) - a ≫ (tens x₀).F.map (P.d (j - 1) j) - (tens x₀).F.map (P.d j (j + 1)) ≫ b - s ≫ t = 0 := ⟨a, b, s, t, m⟩
  obtain ⟨c₁, a', n₁, e₁⟩ := hom_lift fr a
  obtain ⟨c₂, b', n₂, e₂⟩ := hom_lift fr b
  obtain ⟨c₃, s', n₃, e₃⟩ := hom_lift fr s
  obtain ⟨c₄, t', n₄, e₄⟩ := hom_lift fr t
  obtain ⟨y', c, n₀, e₀⟩ := fr y
  refine ⟨y' * c₁ * c₂ * c₃ * c₄, by simp [← e₀, n₀, n₁, n₂, n₃, n₄, show y ≠ 0 from ny.ne_zero], (c * c₂ * c₃ * c₄) • a', (c * c₁ * c₃ * c₄) • b',
    (c * c₁ * c₂) • s', t', hom_ker _ ?_⟩
  simp only [Functor.map_sub, Functor.map_comp, Coeff.smul, e₁, e₂, e₃, e₄, map_mul, ← e₀, Linear.smul_comp, Linear.comp_smul]
  linear_combination (norm := module) (x₀ c * x₀ c₁ * x₀ c₂ * x₀ c₃ * x₀ c₄) • m

omit B hu bd in
theorem rank_proj {c : Vec Y j} {e : Y ⟶ Y} (h : c.IsProj (u • e)) : IsUnit u ∧ RankAt (.id T) (u • e) j 1 := by
  obtain ⟨a, b, eq⟩ := h.eq
  refine ⟨.of_mul_eq_one (c.val e) (((ThetaCoefficients.matrixCoeffLinearMap c).map_smul u e).symm.trans ((InductionComplexes.proj_pair h c.cyc c.cocyc).trans (by simp [c.one]))),
    1, by simp, a, b, ModuleCat.ofHom (.pi fun _ => c.ℓ), ModuleCat.ofHom ((LinearMap.proj (R := T) (φ := fun _ : Fin 1 => T) 0).smulRight c.v), ?_⟩
  convert Submodule.zero_mem _
  rw [eq]; ext y; simp; abel

include fr in
theorem IsProjectorUpToUnit.cuts {c : Vec ((tens x₀).cx.obj Y) j} {z} (h : IsProjectorUpToUnit c z) : ArtinAllFields.OperatorCalculus.Cuts x₀ z j := by
  obtain ⟨v, h⟩ := h
  obtain ⟨un, k⟩ := rank_proj h
  refine ⟨riesz_of_rank fun i => ⟨0, _, of_id (B.rankAt hu i)⟩, fun i l => ⟨1, ?_⟩, 1, ?_⟩ <;> rw [pow_one] <;> apply descend fr B hu bd
  exacts [(h.above i l).of_smul un, k.of_smul un]

variable (j) in
theorem exists_test : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module T X) (_ : Module.Finite T X) (Ψ : End Y →ₗ[T] X), (∀ f, Ψ f = 0 → RankAt (.id T) f j 0) ∧
    ∀ {R : Type} [CommRing R] {x : T →+* R} {f : End Y}, RankAt x f j 0 → ∃ c, IsUnit (x c) ∧ c • Ψ f ∈ RingHom.ker x • (⊤ : Submodule T X) := by
  obtain ⟨P, ff, -, ⟨e⟩⟩ := B.exists_free hu bd
  obtain ⟨_, _⟩ := ff j
  have : Module.Finite T (P.X j ⟶ P.X j) := .equiv (ModuleCat.homLinearEquiv (S := T)).symm
  let N := LinearMap.range ((Linear.rightComp T (P.X j) (P.d (j - 1) j)).coprod (Linear.leftComp T (P.X j) (P.d j (j + 1))))
  let Φ : (Y ⟶ Y) →ₗ[T] (P.X j ⟶ P.X j) := ⟨⟨fun f => (e.hom ≫ f ≫ e.inv).f j, by simp⟩, by simp⟩
  refine ⟨_ ⧸ N, inferInstance, inferInstance, inferInstance, N.mkQ ∘ₗ Φ, fun f z => ?_, fun {R _ x f} h => ?_⟩
  · obtain ⟨a, k⟩ := (Submodule.Quotient.mk_eq_zero N).1 z
    exact of_model e (null_of_eq ⟨a.1, a.2, k.symm⟩)
  · obtain ⟨c, un, a, b, s, t, m⟩ := (h.postcomp e.inv).precomp e.hom
    obtain rfl : s = 0 := by ext y i; exact i.elim0
    have z : N.mkQ (a ≫ P.d _ _ + P.d _ _ ≫ b) = 0 := (Submodule.Quotient.mk_eq_zero N).2 ⟨(a, b), rfl⟩
    have := Mod.Sm.map m N.mkQ
    rw [Limits.zero_comp, sub_zero, sub_sub, map_sub, z, sub_zero, map_smul] at this
    exact ⟨c, un, this⟩

variable (j) in
theorem ghost {f : End Y} (z : ∀ i, HomologicalComplex.homologyMap f i = 0) : ∃ n : ℕ, RankAt (.id T) (f ^ n : End Y) j 0 := by
  suffices ∃ n e : ℕ, ModuleAnnihilators.NullAt (j - 1) j (u ^ e • f ^ n : End Y) from this.imp fun n ⟨e, h⟩ => RankAt.of_smul (a := u ^ e) (null_of_eq h) (hu.pow e)
  obtain ⟨b, bd⟩ := bd
  have hi (j) (l : b < j) : ∃ n e : ℕ, ModuleAnnihilators.NullAt (j - 1) j (u ^ e • f ^ n : End Y) := ⟨0, 0, 0, 0, ModuleCat.hom_ext (LinearMap.ext fun _ => (bd j l).elim _ _)⟩
  refine Int.inductionOn' j (b + 1) (hi _ (by omega)) (fun _ _ _ => hi _ (by omega)) fun j _ ⟨n, e, h⟩ => ?_
  obtain ⟨e', o⟩ := ModuleAnnihilators.NullAt.step (j := j - 1) (g := (u ^ e • f ^ n : End Y)) B (by rwa [sub_add_cancel]) (ModuleAnnihilators.kills_iff.1 (z _))
  exact ⟨n + 1, e' + e, by rw [pow_succ', pow_add, mul_smul, ← mul_smul_comm (u ^ e)]; exact o⟩
end

theorem exists_vec {t : Y.X j} {φ : Y.X j →ₗ[T] T} (cy : Mod.Sm (RingHom.ker x) ((Y.d j (j + 1)).hom t)) (co : ∀ y, x (φ ((Y.d (j - 1) j).hom y)) = 0) {u}
    (o : u * x (φ t) = 1) : ∃ c : Vec ((tens x).cx.obj Y) j, ∀ f : End Y, coef c f = u * x (φ ((f.f j).hom t)) := by
  let := x.toAlgebra
  let ℓ : R ⊗[T] Y.X j →ₗ[R] R := (Algebra.linearMap T R ∘ₗ φ).liftBaseChange R
  have e (a y) : ℓ (a ⊗ₜ y) = a * x (φ y) := rfl
  have cy : u ⊗ₜ[T] (Y.d j (j + 1)).hom t = 0 := Submodule.smul_induction_on (p := fun y => u ⊗ₜ[T] y = 0) cy
    (fun r (z : algebraMap T R r = 0) y _ => by rw [← smul_tmul, Algebra.smul_def, z]; simp) fun _ _ a b => by simp [tmul_add, a, b]
  have co : ℓ ∘ₗ (Y.d (j - 1) j).hom.baseChange R = 0 := by ext y; simp [e, co]
  exact ⟨⟨u ⊗ₜ t, ℓ, cy, co, o⟩, fun _ => rfl⟩

theorem exists_line {z : End Y} (h : ArtinAllFields.OperatorCalculus.Cuts x z j) : ∃ (c : T) (n : ℕ) (Z : End Y) (μ : End Y →ₗ[T] T), IsUnit (x c) ∧ Z = c • z ^ n ∧
    (∀ a, RankAt x (Z * a * Z - μ a • Z : End Y) j 0) ∧ ∀ {S : Type} [CommRing S] (y : T →+* S) (u), (∀ r : T, RankAt x (r • Z : End Y) j 0 → y r = 0) →
      u * y (μ 1) = 1 → ∃ c : Vec ((tens y).cx.obj Y) j, ∀ f, coef c f = u * y (μ f) := by
  obtain ⟨⟨n₁, k₁⟩, n₂, k₂⟩ := And.intro h.one (h.above (j + 1) (by omega))
  obtain ⟨c₁, u₁, s, t₁, k₁⟩ := RankOneValues.rankAt_iff.1 k₁
  obtain ⟨c₂, u₂, a, b, s₂, t₂, k₂⟩ := RankOneValues.rankAt_idx k₂ j _ (by omega) rfl
  obtain rfl : s₂ = 0 := by ext y i; exact i.elim0
  let D (f : End Y) : Module.End T (Y.X j) := (f.f j).hom
  set 𝔫 := RankOneValues.rt x Y j ⊔ RankOneValues.lt Y j
  have nul {f : End Y} (m : D f ∈ 𝔫) : RankAt x f j 0 := RankOneValues.rankAt_iff.2 ⟨1, by simp, 0, 0, by simpa using m⟩
  have left {F G} (k : ∀ F ∈ RankOneValues.rt x Y j, G * F ∈ RankOneValues.rt x Y j) (m : F ∈ 𝔫) : G * F ∈ 𝔫 := by
    obtain ⟨a, i, b, l, rfl⟩ := Submodule.mem_sup.1 m
    rw [mul_add]; exact Submodule.add_mem_sup (k a i) (RankOneValues.mul_lt l _)
  obtain ⟨t, φ, cy, m⟩ : ∃ (t : Y.X j) (φ : Y.X j →ₗ[T] T), Mod.Sm (RingHom.ker x) ((Y.d j (j + 1)).hom t) ∧ D ((c₂ * c₁) • z ^ (n₂ + n₁)) - φ.smulRight t ∈ 𝔫 := by
    let G : Module.End T (Y.X j) := a.hom ∘ₗ (Y.d j (j + 1)).hom
    have mG : G ∈ RankOneValues.lt Y j := ⟨a.hom, rfl⟩
    refine ⟨(c₂ • D (z ^ n₂) - G) (t₁ 1), LinearMap.proj 0 ∘ₗ s, ?_, ?_⟩
    · simpa [G, D, ModuleAnnihilators.dd, ModuleAnnihilators.d_comm (z ^ n₂ : End Y)] using Mod.Sm.app k₂ ((Y.d j (j + 1)).hom (t₁ 1))
    · convert add_mem (sub_mem (𝔫.smul_mem c₂ (left (fun _ m => RankOneValues.hom_f_mul_mem_rightIdeal m (z ^ n₂ : End Y)) k₁)) (left (fun _ => RankOneValues.mul_mem_rightIdeal_of_mem_left mG) k₁))
        (𝔫.smul_mem c₁ (Submodule.mem_sup_right (RankOneValues.lt_f mG (z ^ n₁ : End Y)))) using 1
      rw [pow_add, show D ((c₂ * c₁) • (z ^ n₂ * z ^ n₁)) = (c₂ * c₁) • (D (z ^ n₂) * D (z ^ n₁)) from rfl]
      ext y
      have : t₁ (s y) = s y 0 • t₁ 1 := by rw [← map_smul]; congr 1; ext i; simp [Subsingleton.elim i 0]
      simp [this, D]; module
  refine ⟨c₂ * c₁, n₂ + n₁, _, φ ∘ₗ ⟨⟨fun f => D f t, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by simp [u₁, u₂], rfl, ?_⟩
  generalize (c₂ * c₁) • z ^ (n₂ + n₁) = Z at m
  have boundary₂ (y) : φ.smulRight ((Y.d (j - 1) j).hom y) ∈ 𝔫 := Submodule.mem_sup_left (Submodule.mem_sup_left ⟨φ.smulRight y, by ext; simp⟩)
  have sm {y : Y.X j} (m : Mod.Sm (RingHom.ker x) y) : φ.smulRight y ∈ 𝔫 := Submodule.mem_sup_left (Submodule.mem_sup_right (m.map (LinearMap.smulRightₗ φ)))
  have key (v) (cy : Mod.Sm (RingHom.ker x) ((Y.d j (j + 1)).hom v)) : φ.smulRight ((D Z - φ.smulRight t) v) ∈ 𝔫 := by
    obtain ⟨_, i, _, ⟨b, rfl⟩, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨_, ⟨a, rfl⟩, F, l, rfl⟩ := Submodule.mem_sup.1 i
    convert add_mem (add_mem (boundary₂ (a v)) (sm (Mod.Sm.map l (LinearMap.applyₗ v)))) (sm (cy.map b)) using 1
    rw [← e]; ext; simp
  refine ⟨fun f => nul ?_, fun {S _} y u an o => exists_vec (Submodule.smul_mono_left (fun r z => an r (null_smul Z z)) cy) (fun v => an _ (nul ?_)) o⟩
  · change D Z * D f * D Z - φ (D f t) • D Z ∈ 𝔫
    convert sub_mem (add_mem (left (fun _ m => RankOneValues.hom_f_mul_mem_rightIdeal m Z) (left (fun _ m => RankOneValues.hom_f_mul_mem_rightIdeal m f) m)) (key (D f t) (by rw [ModuleAnnihilators.d_comm f]; exact cy.map _)))
      (𝔫.smul_mem (φ (D f t)) m) using 1
    ext y; simp [D]; module
  · change φ ((Y.d (j - 1) j).hom v) • D Z ∈ 𝔫
    convert sub_mem (add_mem (𝔫.smul_mem (φ ((Y.d (j - 1) j).hom v)) m) (boundary₂ ((Z.f _).hom v))) (key ((Y.d (j - 1) j).hom v) (by rw [ModuleAnnihilators.dd]; exact zero_mem _)) using 1
    ext y; simp [D, ModuleAnnihilators.d_comm Z]; module

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
