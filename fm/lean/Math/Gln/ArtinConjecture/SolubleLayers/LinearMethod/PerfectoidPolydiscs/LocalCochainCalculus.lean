import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AlexanderSpanierCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {f : R →ₐ[ℂ_[p]] S}
variable {φ ψ : AlexanderSpanierDeRhamCochain p R} {k l : ℤ} {x : Pt p R} {r s B : ℝ} {ω : Form ℂ_[p] R} {F : CylinderFunction ℂ_[p] R} {g : Pt p R → ℂ_[p]}

namespace Calc
open AlexanderSpanierCochain₃ Form
variable (x)

def analyticCylSubalgebra : Subalgebra ℂ_[p] (CylinderFunction ℂ_[p] R) where
  carrier := {F | x.IsAnalyticNear F}
  add_mem' := Pt.IsAnalyticNear.add
  mul_mem' := Pt.IsAnalyticNear.mul
  algebraMap_mem' := x.isAnalytic_const

def nullGermSubmodule : Submodule ℂ_[p] (CylinderFunction ℂ_[p] R) where
  carrier := {F | ∀ᶠ u in x.near, F u = 0}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono (by simp +contextual)
  smul_mem' _ _ a := Eventually.mono a (by simp +contextual)

def leForms (B : ℝ) : AddSubgroup (Form ℂ_[p] R) where
  carrier := {ω | ∀ s > 0, B < s → ∀ᶠ u in x.near, ‖body ω u‖ ≤ s}
  zero_mem' s h _ := by simp [h.le]
  neg_mem' h := by simpa using h
  add_mem' h k s a b := ((h s a b).and (k s a b)).mono fun u h => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2)

variable {x}
theorem mem_analyticForms_iff : ω ∈ x.analyticForms ↔ ω ∈ coeffIn (analyticCylSubalgebra x).toSubmodule := .rfl
theorem null_iff : ω ∈ x.nullForms ↔ ω ∈ coeffIn (nullGermSubmodule x) := .rfl
theorem fn_mem_analyticForms_iff : fn F ∈ x.analyticForms ↔ x.IsAnalyticNear F := mem_analyticForms_iff.trans fn_over
theorem null_fn : fn F ∈ x.nullForms ↔ ∀ᶠ u in x.near, F u = 0 := null_iff.trans fn_over
theorem isSignStableMul_analyticForms : IsSignStableMul x.analyticForms x.analyticForms x.analyticForms := fun _ h => ⟨mem_analyticForms_iff.2 (over_sign (mem_analyticForms_iff.1 h)), fun _ k =>
  mem_analyticForms_iff.2 (over_mul (fun _ a _ b => (analyticCylSubalgebra x).mul_mem a b) (mem_analyticForms_iff.1 h) (mem_analyticForms_iff.1 k))⟩
theorem null_mul : IsSignStableMul x.nullForms ⊤ x.nullForms := fun _ h => ⟨null_iff.2 (over_sign (null_iff.1 h)), fun _ _ =>
  null_iff.2 (over_mul (N := nullGermSubmodule x) (N' := ⊤) (fun _ a _ _ => Eventually.mono a (by simp +contextual)) h fun _ => trivial)⟩
theorem mul_null : IsSignStableMul ⊤ x.nullForms x.nullForms := fun _ _ => ⟨trivial, fun _ h =>
  null_iff.2 (over_mul (N' := nullGermSubmodule x) (N := ⊤) (fun _ _ _ a => Eventually.mono a (by simp +contextual)) (fun _ => trivial) h)⟩
theorem d_mem_analyticForms (h : ω ∈ x.analyticForms) : d ω ∈ x.analyticForms := over_d (N := (analyticCylSubalgebra x).toSubmodule) (fun _ => Pt.IsAnalyticNear.pd) h

theorem eventually_partialDeriv_eq_zero (h : ∀ᶠ u in x.near, F u = 0) (i) : ∀ᶠ u in x.near, CylinderFunction.pd i F u = 0 := by
  classical
  have : x.near.bind 𝓝 ≤ x.near := le_iInf fun P => Tendsto.le_comap <| tendsto_iff_eventually.2 fun _ h =>
    ((x.tendsto_eval P).eventually h.eventually_nhds).mono fun u => (P.continuous_eval.norm.tendsto u).eventually
  exact (eventually_bind.1 (h.filter_mono this)).mono fun u h => (CylinderFunction.hasDerivAt_partialDeriv i F u).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
    ((Continuous.tendsto' (f := Function.update u i) (continuous_const.update i continuous_id) (u i) u (by simp)).eventually h))

theorem null_d (h : ω ∈ x.nullForms) : d ω ∈ x.nullForms := over_d (N := nullGermSubmodule x) (fun _ => eventually_partialDeriv_eq_zero) h
theorem nullForms_le_analyticForms : x.nullForms ≤ x.analyticForms := fun _ h l => x.isAnalytic_zero.congr (EventuallyEq.symm (h l))
theorem null_small : x.nullForms ≤ x.smallForms r := fun _ h => ⟨0, one_pos, Eventually.mono (body_over (null_iff.1 h)) (by simp)⟩
theorem small_d (h : ω ∈ x.analyticForms) : d ω ∈ x.analyticForms ⊓ x.smallForms r := ⟨d_mem_analyticForms h, 0, by simp⟩
theorem rename_mem_analyticForms {y : Pt p S} (h : ω ∈ (y.comap f).analyticForms) : rename f ω ∈ y.analyticForms :=
  mem_analyticForms_iff.2 (over_rename (N := (analyticCylSubalgebra (y.comap f)).toSubmodule) f (fun _ h => Pt.IsAnalyticNear.rename h) h)
theorem null_rename {y : Pt p S} (h : ω ∈ (y.comap f).nullForms) : rename f ω ∈ y.nullForms :=
  null_iff.2 (over_rename (N := nullGermSubmodule (y.comap f)) f (fun _ h => (y.tendsto_comp f).eventually h) h)
theorem eventually_mem_analyticForms (h : ω ∈ x.analyticForms) : ∀ᶠ y in 𝓝 x, ω ∈ y.analyticForms :=
  eventually_over (N := fun y => (analyticCylSubalgebra y).toSubmodule) fun c => (Pt.isOpen_setOf_isAnalytic _).mem_nhds (h c)
theorem null_open (h : ω ∈ x.nullForms) : ∀ᶠ y in 𝓝 x, ω ∈ y.nullForms :=
  eventually_over (N := nullGermSubmodule) fun c => (Pt.isOpen_near _).mem_nhds (h c)

theorem small_of_le (h : ∀ᶠ u in x.near, ‖body ω u‖ ≤ s) (l : 0 < s → s < r) : ω ∈ x.smallForms r := by
  rcases lt_or_ge 0 s with a | a
  · have := a.trans (l a)
    exact ⟨s / r, (div_lt_one this).2 (l a), by rwa [div_mul_cancel₀ _ this.ne']⟩
  · exact ⟨0, one_pos, h.mono fun _ h => h.trans (by simpa)⟩

theorem le_of_small (h0 : 0 ≤ r) : ω ∈ x.smallForms r → ∃ s, 0 ≤ s ∧ (0 < s → s < r) ∧ ∀ᶠ u in x.near, ‖body ω u‖ ≤ s := by
  rintro ⟨c, l, h⟩
  rcases lt_or_ge 0 (c * r) with a | a
  · exact ⟨_, a.le, fun _ => mul_lt_of_lt_one_left (h0.lt_of_ne' (right_ne_zero_of_mul a.ne')) l, h⟩
  · exact ⟨0, le_rfl, by simp, h.mono fun _ h => h.trans a⟩

theorem body_mul_le {η : Form ℂ_[p] R} (a : ∀ᶠ u in x.near, ‖body ω u‖ ≤ r) (b : ∀ᶠ u in x.near, ‖body η u‖ ≤ s) :
    ∀ᶠ u in x.near, ‖body (ω * η) u‖ ≤ r * s := (a.and b).mono fun _ h => by rw [map_mul]; exact norm_mul_le_of_le h.1 h.2

def Body (G : AddSubgroup (Form ℂ_[p] R)) : Prop := ∀ a ∈ G, ∀ b, body a = body b → b ∈ G
theorem body_small : Body (x.smallForms r) := fun _ h _ e => by show ∃ _, _; rw [← e]; exact h
theorem body_le : Body (leForms x B) := fun _ h _ e s => by rw [← e]; exact h s

theorem mul_both {G G' G''} (b : Body G) (b' : Body G') (b'' : Body G'') (h : φ ∈ loc x (x.analyticForms ⊓ G)) (h' : ψ ∈ loc x (x.analyticForms ⊓ G'))
    (H : ∀ a ∈ G, ∀ b ∈ G', a * b ∈ G'') : φ * ψ ∈ loc x (x.analyticForms ⊓ G'') ∧ ψ * φ ∈ loc x (x.analyticForms ⊓ G'') :=
  ⟨loc_mul (G := _ ⊓ G) (G' := _ ⊓ G') (fun a ha => ⟨⟨(isSignStableMul_analyticForms a ha.1).1, b a ha.2 _ (by simp)⟩, fun c hc => ⟨(isSignStableMul_analyticForms a ha.1).2 c hc.1, H a ha.2 c hc.2⟩⟩) h h',
    loc_mul (G := _ ⊓ G') (G' := _ ⊓ G) (fun a ha => ⟨⟨(isSignStableMul_analyticForms a ha.1).1, b' a ha.2 _ (by simp)⟩, fun c hc =>
      ⟨(isSignStableMul_analyticForms a ha.1).2 c hc.1, b'' _ (H c hc.2 a ha.2) _ (by simp [mul_comm])⟩⟩) h' h⟩

theorem loc_map {y : Pt p S} {G G'} (h : φ ∈ loc (y.comap f) G) (H : ∀ a ∈ G, rename f a ∈ G') : AlexanderSpanierDeRhamCochain.map f φ ∈ loc y G' :=
  let ⟨_, u, h⟩ := h
  ⟨_, (Pt.continuous_comap f).continuousAt.preimage_mem_nhds u, fun _ a _ b => H _ (h _ a _ (List.forall_mem_map.2 b))⟩
theorem loc_form {G : AddSubgroup _} (h : ω ∈ G) : AlexanderSpanierDeRhamCochain.form ω ∈ loc x G := loc_of (.of_forall fun _ => h)

end Calc

namespace AlexanderSpanierDeRhamCochain

theorem D_D (φ : AlexanderSpanierDeRhamCochain p R) : D (D φ) = 0 := AlexanderSpanierCochain₃.tot_tot φ
theorem D_mul (h : φ ∈ deRhamComplex.deg k) (ψ : AlexanderSpanierDeRhamCochain p R) : D (φ * ψ) = D φ * ψ + (-1 : ℂ_[p]) ^ k • (φ * D ψ) := AlexanderSpanierCochain₃.Hom.tot_mul h.2 ψ
theorem D_form (ω : Form ℂ_[p] R) : D (form ω) = form (Form.d ω) := AlexanderSpanierCochain₃.tot_cst ω
theorem D_one : D (1 : AlexanderSpanierDeRhamCochain p R) = 0 := by simpa using D_form (1 : Form ℂ_[p] R)
theorem val_D_nil (φ : AlexanderSpanierDeRhamCochain p R) (x) : (D φ).val x [] = Form.d (φ.val x []) := AlexanderSpanierCochain₃.tot_nil φ x
theorem cone_D (φ : AlexanderSpanierDeRhamCochain p R) (x) : AlexanderSpanierCochain₃.cone x (D φ) = φ - form (φ.val x []) - D (AlexanderSpanierCochain₃.cone x φ) := AlexanderSpanierCochain₃.cone_tot φ x
theorem map_ofHom (g : Pt p R → Form ℂ_[p] R) : map f (ofHom g) = ofHom fun y => Form.rename f (g (y.comap f)) := by
  ext x l; cases l; exacts [rfl, map_zero (Form.rename f)]
theorem map_form (ω : Form ℂ_[p] R) : map f (form ω) = form (Form.rename f ω) := map_ofHom _
theorem map_fn (F : CylinderFunction ℂ_[p] R) : map f (fn F) = fn (CylinderFunction.rename f F) := by simp [fn, map_form]
theorem D_map (f : R →ₐ[ℂ_[p]] S) (φ : AlexanderSpanierDeRhamCochain p R) : D (map f φ) = map f (D φ) := by
  ext x l
  induction l generalizing x φ with
  | nil => simp [val_D_nil, Form.d_rename]
  | cons y l ih =>
    have e (φ) : AlexanderSpanierCochain₃.cone x (map f φ) = map f (AlexanderSpanierCochain₃.cone (x.comap f) φ) := rfl
    simp only [AlexanderSpanierCochain₃.val_cons, cone_D, e, map_sub, AlexanderSpanierCochain₃.val_sub, ih, map_form, val_map f φ x, List.map_nil]
@[simp] theorem map_id (φ : AlexanderSpanierDeRhamCochain p R) : map (.id _ _) φ = φ := by ext; simp [List.map_id'' Pt.comap_id]
theorem map_map {T : Type} [CommRing T] [Algebra ℂ_[p] T] (g : S →ₐ[ℂ_[p]] T) (f : R →ₐ[ℂ_[p]] S) (φ : AlexanderSpanierDeRhamCochain p R) :
    map g (map f φ) = map (g.comp f) φ := by ext; simp [Form.rename_rename, Pt.comap_comap, Function.comp_def]
@[simp] theorem map_step (g : Pt p R → ℂ_[p]) : map f (step g) = step (g ∘ Pt.comap f) :=
  (map_ofHom _).trans (congrArg ofHom (funext fun _ => (Form.rename f).commutes _))
@[simp] theorem map_var (a : R) : map f (var a) = var (f a) := map_fn _
@[simp] theorem map_inv (a : R) : map f (inv r a) = inv r (f a) := map_fn _
theorem map_ind (A : Set (Pt p R)) : map f (ind A) = ind (Pt.comap f ⁻¹' A) := map_step _
@[simp] theorem map_radialCocycle (a : R) : map f (radialCocycle r a) = radialCocycle r (f a) := by rw [radialCocycle, ← D_map, map_ind]; rfl
theorem map_dlog (a : R) : map f (dlog r a) = dlog r (f a) := by simp [dlog, ← D_map]
@[simp] theorem map_top (a : R) : map f (top r a) = top r (f a) := by simp [top, map_dlog]
theorem fn_comm (F : CylinderFunction ℂ_[p] R) (φ : AlexanderSpanierDeRhamCochain p R) : Commute (fn F) φ := AlexanderSpanierCochain₃.ext fun x l =>
  (AlexanderSpanierCochain₃.val_of_mul (fun _ => Form.fn F) φ x l).trans (.trans (by rw [AlexanderSpanierCochain₃.sign_pow (Form.fn_deg F)]; simp [(Form.fn_comm F _).eq]) (AlexanderSpanierCochain₃.val_mul_cst φ (Form.fn F) x l).symm)
theorem mul_form (h : φ ∈ deRhamComplex.deg l) (hω : ω ∈ Form.deg k) : φ * form ω = (-1 : ℂ_[p]) ^ (k * l) • (form ω * φ) := AlexanderSpanierCochain₃.Hom.mul_cst h.2 hω
theorem step_const_mul (c : ℂ_[p]) (φ : AlexanderSpanierDeRhamCochain p R) : step (fun _ => c) * φ = c • φ := by rw [Algebra.smul_def, ← step.commutes]; rfl
theorem dlog_eq (r : ℝ) (a : R) : (dlog r a : AlexanderSpanierDeRhamCochain p R) = form (.fn (.inv r a) * .dX a) := by simp [dlog, inv, var, fn, D_form]
theorem D_dlog (r : ℝ) (a : R) : D (dlog r a : AlexanderSpanierDeRhamCochain p R) = 0 := by
  obtain ⟨s, h⟩ := (CylinderFunction.inv r a : CylinderFunction ℂ_[p] R).isCyl
  simp [dlog_eq, D_form, Form.d_mul, Form.dFn_eq (F := CylinderFunction.inv r a) (h.rename (t := {a}) (fun _ => a) (by simp)), mul_assoc, -map_mul]

theorem deg_mul (h : φ ∈ deRhamComplex.deg k) (h' : ψ ∈ deRhamComplex.deg l) : φ * ψ ∈ deRhamComplex.deg (k + l) := AlexanderSpanierCochain₃.deg_mul h h'
theorem deg_D (h : φ ∈ deRhamComplex.deg k) : D φ ∈ deRhamComplex.deg (k + 1) := AlexanderSpanierCochain₃.deg_tot h
theorem deg_map : φ ∈ deRhamComplex.deg k → map f φ ∈ deRhamComplex.deg k := fun ⟨⟨_, s, h⟩, d⟩ =>
  ⟨⟨_, s.image (Form.rename f), fun _ _ => ⟨_, h _ _, rfl⟩⟩, fun x l => by simpa using Form.deg_rename f (d (x.comap f) (l.map (Pt.comap f)))⟩
theorem deg_smul (h : φ ∈ deRhamComplex.deg k) (c : ℂ_[p]) : c • φ ∈ deRhamComplex.deg k := (AlexanderSpanierCochain₃.deg Form.deg k).smul_mem c h
theorem deg_form (h : ω ∈ Form.deg k) : form ω ∈ deRhamComplex.deg k := AlexanderSpanierCochain₃.deg_of Set.finite_range_const fun _ => h
theorem deg_fn (F : CylinderFunction ℂ_[p] R) : fn F ∈ deRhamComplex.deg 0 := deg_form (Form.fn_deg F)
theorem deg_step (h : (Set.range g).Finite) : step g ∈ deRhamComplex.deg 0 :=
  AlexanderSpanierCochain₃.deg_of (f := algebraMap _ _ ∘ g) (Set.range_comp .. ▸ h.image _) fun x => by simpa using Form.fn_deg (algebraMap _ (CylinderFunction ℂ_[p] R) (g x))
theorem deg_ind (A : Set (Pt p R)) : ind A ∈ deRhamComplex.deg 0 :=
  deg_step ((Set.toFinite {0, 1}).subset (Set.range_subset_iff.2 (A.indicator_eq_zero_or_self 1)))

theorem reg_mul (h : φ ∈ deRhamComplex.reg x) (h' : ψ ∈ deRhamComplex.reg x) : φ * ψ ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_mul Calc.isSignStableMul_analyticForms h h'
theorem reg_D (h : φ ∈ deRhamComplex.reg x) : D φ ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_tot (fun _ => Calc.d_mem_analyticForms) h
theorem reg_fn (h : x.IsAnalyticNear F) : fn F ∈ deRhamComplex.reg x := Calc.loc_form (Calc.fn_mem_analyticForms_iff.2 h)
theorem reg_var (a : R) : var a ∈ deRhamComplex.reg x := reg_fn (x.isAnalytic_coord a)
theorem reg_inv {a : R} (h : r < x a) : inv r a ∈ deRhamComplex.reg x := reg_fn (Pt.isAnalytic_cylinderInv h)
theorem reg_step (g : Pt p R → ℂ_[p]) : step g ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_of (f := algebraMap _ _ ∘ g) (.of_forall fun y => by
  simpa using Calc.fn_mem_analyticForms_iff.2 ((Calc.analyticCylSubalgebra x).algebraMap_mem (g y)))
theorem reg_smul (h : φ ∈ deRhamComplex.reg x) (c : ℂ_[p]) : c • φ ∈ deRhamComplex.reg x := step_const_mul c φ ▸ reg_mul (reg_step _) h
theorem reg_map {y : Pt p S} (h : φ ∈ deRhamComplex.reg (y.comap f)) : map f φ ∈ deRhamComplex.reg y := Calc.loc_map h fun _ => Calc.rename_mem_analyticForms
theorem reg_of_null (h : φ ∈ deRhamComplex.null x) : φ ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_mono Calc.nullForms_le_analyticForms h
theorem null_mul (h : φ ∈ deRhamComplex.null x) (ψ : AlexanderSpanierDeRhamCochain p R) : φ * ψ ∈ deRhamComplex.null x := AlexanderSpanierCochain₃.loc_mul Calc.null_mul h (AlexanderSpanierCochain₃.loc_top ψ)
theorem mul_null (φ : AlexanderSpanierDeRhamCochain p R) (h : ψ ∈ deRhamComplex.null x) : φ * ψ ∈ deRhamComplex.null x := AlexanderSpanierCochain₃.loc_mul Calc.mul_null (AlexanderSpanierCochain₃.loc_top φ) h
theorem null_smul (h : φ ∈ deRhamComplex.null x) (c : ℂ_[p]) : c • φ ∈ deRhamComplex.null x := step_const_mul c φ ▸ mul_null _ h
theorem null_D (h : φ ∈ deRhamComplex.null x) : D φ ∈ deRhamComplex.null x := AlexanderSpanierCochain₃.loc_tot (fun _ => Calc.null_d) h
theorem null_fn (h : ∀ᶠ u in x.near, F u = 0) : fn F ∈ deRhamComplex.null x := Calc.loc_form (Calc.null_fn.2 h)
theorem null_map {y : Pt p S} (h : φ ∈ deRhamComplex.null (y.comap f)) : map f φ ∈ deRhamComplex.null y := Calc.loc_map h fun _ => Calc.null_rename
theorem null_step (h : ∀ᶠ y in 𝓝 x, g y = 0) : step g ∈ deRhamComplex.null x := AlexanderSpanierCochain₃.loc_of (f := algebraMap _ _ ∘ g) (h.mono fun _ h => by simp [h])
theorem null_ind {A : Set (Pt p R)} (h : ∀ᶠ y in 𝓝 x, y ∉ A) : ind A ∈ deRhamComplex.null x := null_step (h.mono fun _ h => by simp [h])
theorem null_D_step {c} (h : ∀ᶠ y in 𝓝 x, g y = c) : D (step g) ∈ deRhamComplex.null x := by
  have := null_D (null_step (g := g - c • 1) (h.mono fun _ h => by simp [h]))
  rwa [map_sub step, map_smul step, map_one step, D.map_sub, D.map_smul, D_one, smul_zero, sub_zero] at this
theorem rim_mem_null_of_ne {a : R} (h : x a ≠ r) : radialCocycle r a ∈ deRhamComplex.null x := h.lt_or_gt.elim
  (fun h => null_D_step (c := 1) ((((Pt.continuous_val a).tendsto x).eventually_le_const h).mono fun _ h => by simp [h]))
  fun h => null_D (null_ind ((((Pt.continuous_val a).tendsto x).eventually_const_lt h).mono fun _ h => h.not_ge))

variable (x B) in
def bdd : AddSubgroup (AlexanderSpanierDeRhamCochain p R) := AlexanderSpanierCochain₃.loc x (x.analyticForms ⊓ Calc.leForms x B)

theorem reg_of_small (h : φ ∈ (small r).null x) : φ ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_mono inf_le_left h
theorem reg_of_bdd (h : φ ∈ bdd x B) : φ ∈ deRhamComplex.reg x := AlexanderSpanierCochain₃.loc_mono inf_le_left h
theorem small_of_null (h : φ ∈ deRhamComplex.null x) : φ ∈ (small r).null x := AlexanderSpanierCochain₃.loc_mono (le_inf Calc.nullForms_le_analyticForms Calc.null_small) h
theorem small_mono (h : φ ∈ (small r).null x) (h0 : 0 ≤ r) (l : r ≤ s) : φ ∈ (small s).null x :=
  AlexanderSpanierCochain₃.loc_mono (inf_le_inf_left _ fun _ h => let ⟨_, _, a, b⟩ := Calc.le_of_small h0 h; Calc.small_of_le b fun c => (a c).trans_le l) h
theorem bdd_mono (h : φ ∈ bdd x r) (l : r ≤ s) : φ ∈ bdd x s := AlexanderSpanierCochain₃.loc_mono (inf_le_inf_left (b := Calc.leForms x r) _ fun _ h t a b => h t a (l.trans_lt b)) h
theorem small_of_bdd (h : φ ∈ bdd x B) (h0 : 0 ≤ B) (l : B < r) : φ ∈ (small r).null x := let ⟨t, a, b⟩ := exists_between l
  AlexanderSpanierCochain₃.loc_mono (inf_le_inf_left (b := Calc.leForms x B) _ fun _ h => Calc.small_of_le (h t (h0.trans_lt a) a) fun _ => b) h
theorem bdd_of_small (h : φ ∈ (small r).null x) (h0 : 0 ≤ r) : φ ∈ bdd x r :=
  AlexanderSpanierCochain₃.loc_mono (inf_le_inf_left (b := x.smallForms r) _ fun _ ⟨_, c, h⟩ _ _ l => h.mono fun _ h => h.trans ((mul_le_of_le_one_left h0 c.le).trans l.le)) h
theorem small_D (h : φ ∈ (small r).null x) : D φ ∈ (small r).null x := AlexanderSpanierCochain₃.loc_tot (fun _ h => Calc.small_d h.1) h
theorem bdd_D (h : φ ∈ bdd x B) : D φ ∈ bdd x B := AlexanderSpanierCochain₃.loc_tot (fun _ h => ⟨Calc.d_mem_analyticForms h.1, fun _ a _ => by simp [a.le]⟩) h
theorem small_vert (h : φ ∈ deRhamComplex.reg x) : AlexanderSpanierCochain₃.vert Form.d φ ∈ (small r).null x := AlexanderSpanierCochain₃.loc_vert (fun _ => Calc.small_d) h
theorem small_D_fn (h : x.IsAnalyticNear F) : D (fn F) ∈ (small r).null x := by
  rw [fn, AlgHom.comp_apply, D_form]; exact Calc.loc_form (Calc.small_d (Calc.fn_mem_analyticForms_iff.2 h))
theorem small_map {y : Pt p S} (h : φ ∈ (small r).null (y.comap f)) : map f φ ∈ (small r).null y :=
  Calc.loc_map h fun _ ⟨a, c, l, h⟩ => ⟨Calc.rename_mem_analyticForms a, c, l, by simpa using (y.tendsto_comp f).eventually h⟩
theorem bdd_map {y : Pt p S} (h : φ ∈ bdd (y.comap f) B) : map f φ ∈ bdd y B :=
  Calc.loc_map h fun _ h => ⟨Calc.rename_mem_analyticForms h.1, fun s a b => by simpa using (y.tendsto_comp f).eventually (h.2 s a b)⟩
theorem bdd_fn (h : x.IsAnalyticNear F) (t : Tendsto (‖F ·‖) x.near (𝓝 B)) : fn F ∈ bdd x B :=
  Calc.loc_form (ω := .fn F) ⟨Calc.fn_mem_analyticForms_iff.2 h, fun _ _ l => by simpa using t.eventually_le_const l⟩
theorem bdd_var (a : R) : var a ∈ bdd x (x a) := bdd_fn (x.isAnalytic_coord a) (x.tendsto_coord a)
theorem bdd_inv {a : R} (h0 : 0 < r) (h : r < x a) : inv r a ∈ bdd x (x a)⁻¹ := bdd_fn (Pt.isAnalytic_cylinderInv h)
  (((x.tendsto_coord a).inv₀ (h0.trans h).ne').congr' (((x.tendsto_coord a).eventually_const_lt h).mono fun _ h => by simp [CylinderFunction.inv_apply, h0, h]))
theorem bdd_poly {ι : Type} (a : ι → R) (P : MvPolynomial ι ℂ_[p]) : poly a P ∈ bdd x (x (P.aeval a)) := by
  refine bdd_fn (F := P.aeval fun i => CylinderFunction.X (a i)) (MvPolynomial.eval₂_mem (s := Calc.analyticCylSubalgebra x) (fun _ _ => algebraMap_mem _ _) fun _ => x.isAnalytic_coord _) ?_
  simp only [← CylinderFunction.ev_apply, MvPolynomial.comp_aeval_apply]
  simpa [MvPolynomial.eval_rename, MvPolynomial.aeval_rename, Function.comp_def] using x.tendsto_eval (P.rename a)
theorem bdd_step (h : ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ B) : step g ∈ bdd x B :=
  AlexanderSpanierCochain₃.loc_inf (reg_step g) (AlexanderSpanierCochain₃.loc_of (f := algebraMap _ _ ∘ g) (h.mono fun _ h _ _ l => by simp [h.trans l.le]))
theorem bdd_ind (A : Set (Pt p R)) : ind A ∈ bdd x 1 := bdd_step (.of_forall fun y => (norm_indicator_le_norm_self _ y).trans (by simp))

theorem bdd_mul (h : φ ∈ bdd x r) (h' : ψ ∈ bdd x s) (r0 : 0 ≤ r) (s0 : 0 ≤ s) : φ * ψ ∈ bdd x (r * s) := by
  refine (Calc.mul_both Calc.body_le Calc.body_le Calc.body_le h h' fun a ha b hb t _ l => ?_).1
  obtain ⟨e, e0, l⟩ := ((Continuous.tendsto' (f := fun e => (r + e) * (s + e)) (by fun_prop) 0 _ (by simp)).eventually_le_const l).exists_gt
  exact (Calc.body_mul_le (ha (r + e) (by linarith) (by linarith)) (hb (s + e) (by linarith) (by linarith))).mono fun _ h => h.trans l

theorem bdd_mul_small (h : φ ∈ bdd x B) (h' : ψ ∈ (small r).null x) (b0 : 0 < B) (r0 : 0 ≤ r) :
    φ * ψ ∈ (small (B * r)).null x ∧ ψ * φ ∈ (small (B * r)).null x := by
  refine Calc.mul_both Calc.body_le Calc.body_small Calc.body_small h h' fun a ha b hb => ?_
  obtain ⟨t, -, l, hb⟩ := Calc.le_of_small r0 hb
  obtain ⟨e, e0, l⟩ := (eventually_imp_distrib_left.2 fun t0 =>
    ((continuous_mul_const t).tendsto B).eventually_lt_const (mul_lt_mul_of_pos_left (l t0) b0)).exists_gt
  exact Calc.small_of_le (Calc.body_mul_le (ha e (b0.trans e0) e0) hb) fun h => l (pos_of_mul_pos_right h (b0.trans e0).le)

theorem _root_.ArtinSoluble.L.BerkovichSpaces.Calc.ideal {G} (b : Calc.Body G) (h : φ ∈ deRhamComplex.reg x) (h' : ψ ∈ AlexanderSpanierCochain₃.loc x (x.analyticForms ⊓ G))
    (H : ∀ a B, (∀ᶠ u in x.near, ‖Form.body a u‖ ≤ B) → ∀ b ∈ G, a * b ∈ G) : φ * ψ ∈ AlexanderSpanierCochain₃.loc x (x.analyticForms ⊓ G) ∧ ψ * φ ∈ AlexanderSpanierCochain₃.loc x (x.analyticForms ⊓ G) :=
  Calc.mul_both (G := ((Calc.analyticCylSubalgebra x).comap Form.body).toSubmodule.toAddSubgroup) (fun a (h : x.IsAnalyticNear (Form.body a)) b e => (e ▸ h : x.IsAnalyticNear (Form.body b))) b b
    (AlexanderSpanierCochain₃.loc_mono (le_inf le_rfl fun _ h => Form.body_over (Calc.mem_analyticForms_iff.1 h)) h) h'
    fun a h => H a _ ((Pt.IsAnalyticNear.exists_tendsto h).choose_spec.eventually_le_const (lt_add_one _))

theorem reg_mul_small (h : φ ∈ deRhamComplex.reg x) (h' : ψ ∈ (small 0).null x) : φ * ψ ∈ (small 0).null x ∧ ψ * φ ∈ (small 0).null x :=
  Calc.ideal Calc.body_small h h' fun _ _ a _ ⟨_, _, b⟩ => Calc.small_of_le (Calc.body_mul_le a b) (by simp)

theorem reg_mul_bdd (h : φ ∈ deRhamComplex.reg x) (h' : ψ ∈ bdd x 0) : φ * ψ ∈ bdd x 0 ∧ ψ * φ ∈ bdd x 0 :=
  Calc.ideal Calc.body_le h h' fun _ B a _ b _ s _ =>
    let ⟨e, e0, l⟩ := exists_pos_mul_lt s B
    (Calc.body_mul_le a (b e e0 e0)).mono fun _ h => h.trans l.le

theorem fn_mul_small (h : x.IsAnalyticNear F) (t : Tendsto F x.near (𝓝 0)) (hφ : φ ∈ deRhamComplex.reg x) (r0 : 0 < r) : fn F * φ ∈ (small r).null x :=
  small_of_bdd (reg_mul_bdd hφ (bdd_fn h (by simpa using t.norm))).2 le_rfl r0

end AlexanderSpanierDeRhamCochain
end ArtinSoluble.L.BerkovichSpaces
