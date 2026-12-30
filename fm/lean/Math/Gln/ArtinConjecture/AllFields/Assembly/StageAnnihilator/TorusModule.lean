import Gln.ArtinConjecture.AllFields.Assembly.Induction.CoefficientModules
import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.PureTensors
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]

section
variable {J : Type} [Fintype J] (w : J ↪ Pl K)
theorem exists_factors : ∃ D : Factors (GLa K N) fun j => GL (Fin N) (Fv K (w j)), (∀ g j, D.cmp g j = localComponentGL (w j) g) ∧
    ∀ y, ∀ v ∉ Set.range w, localComponentGL v (D.loc y) = 1 := by
  have cont (v : Pl K) : Continuous (localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
    (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
      (continuous_id.matrix_elem i j))
  have (s : Finset J) : ∃ l : (∀ j, GL (Fin N) (Fv K (w j))) → GLa K N, Continuous l ∧
      (∀ y j, localComponentGL (w j) (l y) = if j ∈ s then y j else 1) ∧ ∀ y, ∀ v ∉ Set.range w, localComponentGL v (l y) = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 1, continuous_const, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨l, c, a, b⟩ := ih
      refine ⟨fun y => l y * localToAdelicGL (w i) (y i), c.mul ((cont _).comp (continuous_apply i)), fun y j => ?_, fun y v hv => ?_⟩
      · rcases eq_or_ne j i with rfl | e
        · simp [a, hi, cmp_loc]
        · simp [a, e, cmp_loc_ne (w.injective.ne e)]
      · rw [map_mul, b y v hv, cmp_loc_ne fun e => hv ⟨i, e.symm⟩, one_mul]
  obtain ⟨l, c, a, b⟩ := this .univ
  simp only [Finset.mem_univ, if_true] at a
  have ext {g g' : GLa K N} (p : ∀ j, localComponentGL (w j) g = localComponentGL (w j) g') (q : ∀ v ∉ Set.range w, localComponentGL v g = localComponentGL v g') : g = g' :=
    gl_ext fun v => (em _).elim (by rintro ⟨j, rfl⟩; exact p j) (q v)
  refine ⟨⟨.mk' (fun g j => localComponentGL (w j) g) fun _ _ => funext fun _ => map_mul _ _ _,
    .mk' l fun _ _ => ext (by simp [a]) fun v h => by simp [b _ v h], fun y => funext (a y), fun g y h => ?_,
    continuous_pi fun _ => continuous_cmp _, c⟩, fun _ _ => rfl, b⟩
  have h (j) : localComponentGL (w j) g = 1 := congrFun h j
  exact ext (by simp [h]) fun v h => by simp [b _ v h]

variable (N) in
def fac : Factors (GLa K N) fun j => GL (Fin N) (Fv K (w j)) := (exists_factors w).choose
theorem fac_cmp (g j) : (fac N w).cmp g j = localComponentGL (w j) g := (exists_factors w).choose_spec.1 g j
theorem fac_loc_ne {v} (h : v ∉ Set.range w) (y) : localComponentGL v ((fac N w).loc y) = 1 := (exists_factors w).choose_spec.2 y v h
attribute [irreducible] fac
theorem fac_loc (y j) : localComponentGL (w j) ((fac N w).loc y) = y j := by rw [← fac_cmp, Factors.cmp_loc]
theorem fac_off (g j) : localComponentGL (w j) ((fac N w).off g) = 1 := by rw [← fac_cmp, Factors.cmp_off]; rfl
theorem fac_off_ne {v} (h : v ∉ Set.range w) (g) : localComponentGL v ((fac N w).off g) = localComponentGL v g := by simp [Factors.off, fac_loc_ne w h]
end

variable (K N) in
abbrev Tor : Type := ∀ v : Pl K, Fin N → (Fv K v)ˣ
variable (N S A) in
abbrev TorusQuotient₂ : Type := ∀ a : S × Fin N, (Fv K a.1)ˣ ⧸ A a.1
variable (S A) in
def tq : Tor K N →* TorusQuotient₂ N S A := .mk' (fun t a => QuotientGroup.mk (t a.1 a.2)) fun _ _ => rfl

theorem torusQuotient_apply (t : Tor K N) (a) : tq S A t a = QuotientGroup.mk (t a.1 a.2) := rfl
theorem torusQuotient_surjective : Surjective (tq (N := N) S A) := fun x =>
  ⟨fun v i => if h : v ∈ S then (x (⟨v, h⟩, i)).out else 1, funext fun a => by rw [torusQuotient_apply, dif_pos a.1.2]; exact Quotient.out_eq _⟩
theorem tq_eq_one_iff {t : Tor K N} : tq S A t = 1 ↔ ∀ v ∈ S, ∀ i, t v i ∈ A v := by simp [funext_iff, torusQuotient_apply]
theorem torusQuotient_top (t : Tor K N) : tq S (fun _ => ⊤) t = 1 := tq_eq_one_iff.2 fun _ _ _ => trivial

variable (S) in
def torusDiagonalEmbedding : Tor K N →* GLa K N := (fac N (Embedding.subtype (· ∈ S))).loc.comp
  (.mk' (fun t _ => Loc.diag (t _)) fun _ _ => funext fun _ => map_mul Loc.diag _ _)
theorem cmpGL_dia_of_mem {v} (h : v ∈ S) (t : Tor K N) : localComponentGL v (torusDiagonalEmbedding S t) = Loc.diag (t v) := fac_loc (Embedding.subtype (· ∈ S)) _ ⟨v, h⟩
theorem cmpGL_dia_of_notMem {v} (h : v ∉ S) (t : Tor K N) : localComponentGL v (torusDiagonalEmbedding S t) = 1 := fac_loc_ne (Embedding.subtype (· ∈ S)) (by simpa) _
attribute [irreducible] torusDiagonalEmbedding

variable (S) in
abbrev IsBorelWithTorusPart : GLa K N → Tor K N → Prop := (Chr.mk S (fun _ => ⊤) fun _ _ _ => ()).IsBorelAt

theorem borel_dia (t : Tor K N) : IsBorelWithTorusPart S (torusDiagonalEmbedding S t) t :=
  ⟨fun v h => by rw [cmpGL_dia_of_notMem h]; exact one_mem _, fun v h i j l => by rw [cmpGL_dia_of_mem h]; simp [Loc.IwahoriGroup₂.diag_val, l.ne'],
    fun v h i => by rw [cmpGL_dia_of_mem h]; simp [Loc.IwahoriGroup₂.diag_val]⟩

variable {χ : Chars K N Λ}
theorem mem_ind {M : Type} [AddCommGroup M] [Module Λ M] {f : GLa K N → M} : f ∈ (χ.on S A).ind M ↔ IsLocallyConstant f ∧
    (∀ h t, IsBorelWithTorusPart S h t → tq S A t = 1 → ∀ g, psi S χ t • f (g * h) = f g) ∧
    ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ h t, IsBorelWithTorusPart S h t ∧ tq S A t = 1 ∧ g * h ∈ C := by
  have this (h t) : (χ.on S A).IsBorelAt h t ↔ IsBorelWithTorusPart S h t ∧ tq S A t = 1 :=
    ⟨fun H => ⟨⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, trivial⟩⟩, tq_eq_one_iff.2 fun v m i => (H.3 v m i).2⟩,
      fun ⟨H, e⟩ => ⟨H.1, H.2, fun v m i => ⟨(H.3 v m i).1, tq_eq_one_iff.1 e v m i⟩⟩⟩
  change _ ∧ _ ↔ _
  simp only [this, and_imp, and_assoc]; rfl

variable (χ S A) in
theorem exists_shift : ∃ τ : Representation Λ (TorusQuotient₂ N S A) ((χ.on S A).ind Λ), ∀ t f g, (τ (tq S A t)⁻¹ f).1 g = psi S χ t * f.1 (g * torusDiagonalEmbedding S t) := by
  have (t : Tor K N) : ∃ m : Module.End Λ ((χ.on S A).ind Λ), ∀ f, (m f).1 = fun g => psi S χ t * f.1 (g * torusDiagonalEmbedding S t) := by
    refine exists_cod ((χ.on S A).ind Λ).injective_subtype (psi S χ t • LinearMap.funLeft Λ Λ (· * torusDiagonalEmbedding S t) ∘ₗ ((χ.on S A).ind Λ).subtype) fun f =>
      ⟨psi S χ t • ⟨fun g => f.1 (g * torusDiagonalEmbedding S t), ?_⟩, rfl⟩
    obtain ⟨a, b, C, hC, d⟩ := mem_ind.1 f.2
    have D := borel_dia (S := S) t
    refine mem_ind.2 ⟨a.comp_continuous (continuous_mul_const _), fun h s H e g => ?_, _, hC.image (continuous_mul_const (torusDiagonalEmbedding S t)⁻¹), fun g hg => ?_⟩
    · have := isBorelAt_mul (isBorelAt_mul (isBorelAt_inv D) H) D
      rw [inv_mul_cancel_comm t] at this
      simpa only [mul_assoc, mul_inv_cancel_left] using b _ _ this e (g * torusDiagonalEmbedding S t)
    · obtain ⟨h, s, H, e, m⟩ := d _ hg
      exact ⟨_, _, isBorelAt_mul (isBorelAt_mul D H) (isBorelAt_inv D), by rwa [mul_inv_cancel_comm t], _, m, by simp only [mul_assoc]⟩
  choose m hm using this
  have mul (s t) : m (s * t) = m s * m t := LinearMap.ext fun f => Subtype.ext (by simp [hm, mul_assoc])
  have one (t) (e : tq S A t = 1) : m t = 1 := LinearMap.ext fun f => Subtype.ext ((hm t f).trans (funext ((mem_ind.1 f.2).2.1 _ _ (borel_dia t) e)))
  have congr (s t) (e : tq S A s = tq S A t) : m s = m t := by rw [← mul_inv_cancel_left t s, mul, one (t⁻¹ * s) (by simp [e]), mul_one]
  choose s hs using torusQuotient_surjective (N := N) (S := S) (A := A)
  refine ⟨⟨⟨fun x => m (s x⁻¹), one _ (by rw [hs, inv_one])⟩, fun x y => (congr _ _ (by simp only [map_mul, hs, mul_inv])).trans (mul (s x⁻¹) (s y⁻¹))⟩, fun t f g => ?_⟩
  change (m (s _) f).1 g = _
  rw [congr _ t (by rw [hs, inv_inv]), hm]

structure IsGroupRing {H E B : Type} [CommRing H] [CommGroup E] [CommRing B] (a : H → B) (t : E → B) : Prop where
  ind : ∀ P : B → Prop, (∀ x y, P x → P y → P (x + y)) → (∀ T x, P (a T * t x)) → ∀ b, P b
  lift : ∀ {C : Type} [CommRing C] (f : H →+* C) (g : E →* C), ∃ σ : B →+* C, (∀ T, σ (a T) = f T) ∧ ∀ x, σ (t x) = g x

theorem exists_groupRing {H E V Γ : Type} [CommRing H] [Algebra Λ H] [CommGroup E] [AddCommGroup V] [Module Λ V] [Group Γ]
    (ρ : Representation Λ Γ V) (a : H →ₐ[Λ] CategoryTheory.End (Rep.of ρ)) (t : Representation Λ E V)
    (c : ∀ T x v, (a T).hom (t x v) = t x ((a T).hom v)) (c' : ∀ γ x v, ρ γ (t x v) = t x (ρ γ v)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra Λ B) (_ : Module B V) (_ : IsScalarTower Λ B V) (ρ' : Representation B Γ V) (a' : H →ₐ[Λ] B)
      (t' : E →* B), IsGroupRing a' t' ∧ (∀ γ v, ρ' γ v = ρ γ v) ∧ (∀ T (v : V), a' T • v = (a T).hom v) ∧ ∀ x v, t' x • v = t x v := by
  let u : CategoryTheory.End (Rep.of ρ) →ₐ[Λ] Module.End Λ V :=
    ⟨⟨⟨⟨fun φ => φ.hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  let i := MonoidAlgebra.liftNCRingHom (u.comp a).toRingHom t fun T x => LinearMap.ext (c T x)
  let m := Module.compHom V i
  have e (x T) (v : V) : (MonoidAlgebra.single x T : MonoidAlgebra H E) • v = (a T).hom (t x v) :=
    LinearMap.congr_fun (MonoidAlgebra.liftNCRingHom_single _ _ _ x T : i _ = _) v
  have s (T x) : IsScalarTower.toAlgHom Λ H (MonoidAlgebra H E) T * MonoidAlgebra.of H E x = .single x T := by simp
  refine ⟨MonoidAlgebra H E, _, inferInstance, m, .of_algebraMap_smul fun r v => (e 1 (algebraMap Λ H r) v).trans (by rw [a.commutes, map_one]; rfl),
    ⟨⟨fun γ => ⟨(ρ γ).toAddHom, fun b v => ?_⟩, by ext; simp⟩, fun _ _ => by ext; simp⟩, IsScalarTower.toAlgHom Λ H _, MonoidAlgebra.of H E,
    ⟨fun P p q b => b.induction_linear (by simpa using q 0 1) p fun x T => s T x ▸ q T x,
      fun f g => ⟨MonoidAlgebra.liftNCRingHom f g fun _ _ => .all _ _, by simp, by simp⟩⟩, fun _ _ => rfl,
    fun T v => (e 1 T v).trans (by simp), fun x v => (e x 1 v).trans (by rw [map_one]; rfl)⟩
  change ρ γ (b • v) = b • ρ γ v
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ p q => simp only [add_smul, map_add, p, q]
  | single x T => rw [e, e, ← c']; exact (Rep.hom_comm_apply (a T) γ _).symm

variable (χ S A) in
structure SchwartzModule₂ (B V : Type) [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] where
  e : V ≃ₗ[Λ] (χ.on S A).ind Λ
  ρ : Representation B (GLq K N) V
  hk : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] B
  τ : TorusQuotient₂ N S A →* B
  ring : IsGroupRing hk τ
  e_ρ : ∀ γ v, e (ρ γ v) = (χ.on S A).rho Λ γ (e v)
  map_hecke_smul : ∀ T v, e (hk T • v) = act T (e v)
  e_τ : ∀ t v g, (e (τ (tq S A t)⁻¹ • v)).1 g = psi S χ t * (e v).1 (g * torusDiagonalEmbedding S t)

variable (χ S A) in
theorem exists_schwartzModule : ∃ (B V : Type) (_ : CommRing B) (_ : Algebra Λ B) (_ : AddCommGroup V) (_ : Module Λ V) (_ : Module B V)
    (_ : IsScalarTower Λ B V), Nonempty (SchwartzModule₂ S A χ B V) := by
  obtain ⟨τ, hτ⟩ := exists_shift S A χ
  have sur : Surjective fun t : Tor K N => (tq S A t)⁻¹ := inv_surjective.comp torusQuotient_surjective
  have c (T x v) : act T (τ x v) = τ x (act T v) := by
    induction T using MvPolynomial.induction_on generalizing v with
    | C c => rw [act_C, act_C, map_smul]
    | add p q hp hq => simp only [map_add, act_add, hp, hq]
    | mul_X p y hp =>
      rw [act_mul, act_mul, ← hp]
      obtain ⟨t, rfl⟩ := sur x
      refine congrArg _ (Subtype.ext (funext fun g => ?_))
      rw [hτ, act_X, act_X]
      split_ifs with m
      · simp
      · simp only [hecke_eq_sum, hτ, Finset.mul_sum, mul_assoc, comm_loc (cmpGL_dia_of_notMem m t)]
  obtain ⟨B, i1, i2, i3, i4, ρ, a, t, r, h1, h2, h3⟩ := exists_groupRing ((χ.on S A).rho Λ) (exists_op (χ.on S A) Λ).choose τ
    (fun T x v => by simpa only [act_eq] using c T x v) fun γ => sur.forall.2 fun t v => Subtype.ext (funext fun g =>
      (hτ t v ((rationalToAdelicGL₅ K N γ)⁻¹ * g)).trans (by rw [hτ, mul_assoc]; rfl))
  exact ⟨B, _, i1, i2, _, _, i3, i4, ⟨.refl _ _, ρ, a, t, r, h1, fun T v => (h2 T v).trans (act_eq T v).symm,
    fun s v g => (congrArg (fun f : (χ.on S A).ind Λ => f.1 g) (h3 _ v)).trans (hτ s v g)⟩⟩

namespace SchwartzModule₂
variable {B V : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] (X : SchwartzModule₂ S A χ B V)
def ι : V →ₗ[Λ] GLa K N → Λ := Submodule.subtype _ ∘ₗ X.e.toLinearMap
theorem inj : Injective X.ι := Subtype.val_injective.comp X.e.injective
theorem mem (v) : X.ι v ∈ (χ.on S A).ind Λ := (X.e v).2
theorem range {f} : (∃ v, X.ι v = f) ↔ f ∈ (χ.on S A).ind Λ := ⟨fun ⟨v, e⟩ => e ▸ X.mem v, fun h => ⟨X.e.symm ⟨f, h⟩, by simp [ι]⟩⟩
theorem ρ_apply (γ v g) : X.ι (X.ρ γ v) g = X.ι v ((rationalToAdelicGL₅ K N γ)⁻¹ * g) := congrFun (congrArg Subtype.val (X.e_ρ γ v)) g
theorem hecke_X_smul_eq_ite (x v) : X.ι (X.hk (.X x) • v) = if x.1 ∈ S then 0 else hecke x.1 x.2 (X.ι v) :=
  (congrArg Subtype.val (X.map_hecke_smul _ v)).trans (act_X _ x)
theorem τ_apply {h t} (H : IsBorelWithTorusPart S h t) (v g) : X.ι (X.τ (tq S A t)⁻¹ • v) g = psi S χ t * X.ι v (g * h) := by
  have := (mem_ind.1 (X.mem v)).2.1 _ _ (isBorelAt_mul (isBorelAt_inv H) (borel_dia t)) (by simp) (g * h)
  rw [inv_mul_cancel, map_one, one_smul, mul_assoc, mul_inv_cancel_left] at this
  rw [← this]; exact X.e_τ t v g
include X in
theorem flat [Finite Λ] : Module.Flat Λ V := have := InductionDescent₂.flat (χ := χ) (S := S) (A := A); .of_linearEquiv X.e
end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
