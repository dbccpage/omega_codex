import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothModuleBaseChange
open CategoryTheory Topology TensorProduct _root_.ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']

theorem bcRep_rho_tmul {H : Type} [Group H] (V : Rep.{0} R H) (g : H) (r : R') (v : V) :
    ((baseChangeRep R').obj V).ρ g (r ⊗ₜ[R] v) = r ⊗ₜ[R] V.ρ g v := rfl

omit [IsTopologicalGroup G] in
theorem isSmooth_baseChange {V : Rep.{0} R G} (h : IsSmoothRep V) : IsSmoothRep ((baseChangeRep R').obj V) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact .of_forall fun g => map_zero _
  | tmul r v => exact (h v).mono fun g e => congrArg (r ⊗ₜ[R] ·) e
  | add a b ha hb => exact (ha.and hb).mono fun g e => (map_add _ a b).trans (congrArg₂ (· + ·) e.1 e.2)

theorem bcRep_rho_congr {H : Type} [Group H] (V : Rep.{0} R H) {g g' : H} (e : V.ρ g = V.ρ g') :
    ((baseChangeRep R').obj V).ρ g = ((baseChangeRep R').obj V).ρ g' :=
  congrArg (LinearMap.baseChange R') e

abbrev triv (R : Type) [CommRing R] (A : Set G) : Set (G × Unit × R) := {b : G × Unit × R | b.1 ∈ A ∧ b.2.2 = 1}

variable (A : Set G)

omit [IsTopologicalGroup G] in
theorem comp_mem {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {F F' : Type} [AddCommGroup F] [Module R₁ F] [AddCommGroup F'] [Module R₂ F']
    (φ : F → F') (h0 : φ 0 = 0) (f : G → F) (hf : f ∈ indSub (triv R₁ A) (Rep.trivial R₁ Unit F)) :
    (fun g => φ (f g)) ∈ indSub (triv R₂ A) (Rep.trivial R₂ Unit F') := by
  obtain ⟨a, c, C, k, e⟩ := hf
  refine ⟨fun b hb g => ?_, c.mono fun x hx g => congrArg φ (hx g), C, k, fun g hg => ?_⟩
  · have := a (b.1, (), 1) ⟨hb.1, rfl⟩ g
    simp only [one_smul] at this
    rw [hb.2, one_smul]
    exact congrArg φ this
  · refine (congrArg φ (e g fun b hb => hg (b.1, (), 1) ⟨hb.1, rfl⟩)).trans h0

variable (ι : Type)

abbrev src (R : Type) [CommRing R] : Submodule R (G → ι →₀ R) := indSub (triv R A) (Rep.trivial R Unit (ι →₀ R))

open scoped Classical in
variable (R R') in
def ev (g : G) : R' ⊗[R] src A ι R →ₗ[R'] (ι →₀ R') :=
  (TensorProduct.finsuppScalarRight R R' R' ι).toLinearMap ∘ₗ
    ((LinearMap.proj g).comp (src A ι R).subtype).baseChange R'

omit [IsTopologicalGroup G] in
theorem ev_tmul (g : G) (r : R') (f : src A ι R) :
    ev R R' A ι g (r ⊗ₜ f) = Finsupp.mapRange (fun c : R => c • r) (zero_smul _ _) (f.1 g) := by
  ext i
  simp [ev]

omit [IsTopologicalGroup G] in
theorem ev_mem (x : R' ⊗[R] src A ι R) : (fun g => ev R R' A ι g x) ∈ src A ι R' := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [funext fun g => map_zero (ev R R' A ι g)]
    exact (src A ι R').zero_mem
  | tmul r f =>
    simp only [ev_tmul]
    exact comp_mem A (Finsupp.mapRange (fun c : R => c • r) (zero_smul _ _)) Finsupp.mapRange_zero f.1 f.2
  | add a b ha hb =>
    rw [funext fun g => map_add (ev R R' A ι g) a b]
    exact (src A ι R').add_mem ha hb

variable (R R') in
def fwd : R' ⊗[R] src A ι R →ₗ[R'] src A ι R' :=
  (LinearMap.pi fun g => ev R R' A ι g).codRestrict _ (ev_mem A ι)

omit [IsTopologicalGroup G] in
theorem fwd_apply (x : R' ⊗[R] src A ι R) (g : G) : (fwd R R' A ι x).1 g = ev R R' A ι g x := rfl

variable [Module.Free R R'] [Module.Finite R R']

omit [IsTopologicalGroup G] in
theorem fwd_bijective : Function.Bijective (fwd R R' A ι) := by
  classical
  let κ := Module.Free.ChooseBasisIndex R R'
  let b : Module.Basis κ R R' := Module.Free.chooseBasis R R'
  let co (j : κ) (f : src A ι R') : src A ι R :=
    ⟨fun g => Finsupp.mapRange (b.coord j) (map_zero _) (f.1 g),
      comp_mem A (Finsupp.mapRange (b.coord j) (map_zero _)) Finsupp.mapRange_zero f.1 f.2⟩
  let back (f : src A ι R') : R' ⊗[R] src A ι R := ∑ j, b j ⊗ₜ co j f
  refine Function.bijective_iff_has_inverse.2 ⟨back, fun x => ?_, fun f => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero =>
      have : ∀ j, co j (fwd R R' A ι 0) = 0 := fun j => Subtype.ext (funext fun g => by
        ext i; simp [co])
      simp only [back, this, TensorProduct.tmul_zero, Finset.sum_const_zero]
    | tmul r v =>
      have h : ∀ j, co j (fwd R R' A ι (r ⊗ₜ v)) = b.coord j r • v := fun j => Subtype.ext (funext fun g => by
        ext i; simp [co, fwd_apply, ev_tmul, mul_comm])
      simp only [back, h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
      exact congrArg (· ⊗ₜ v) (b.sum_repr r)
    | add x y hx hy =>
      have h : ∀ j, co j (fwd R R' A ι (x + y)) = co j (fwd R R' A ι x) + co j (fwd R R' A ι y) := fun j =>
        Subtype.ext (funext fun g => by ext i; simp [co])
      simp only [back, h, TensorProduct.tmul_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  · refine Subtype.ext (funext fun g => ?_)
    ext i
    simp only [back, map_sum, Submodule.coe_sum, Finset.sum_apply, fwd_apply, Finsupp.finsetSum_apply, ev_tmul, co, Finsupp.mapRange_apply, Module.Basis.coord_apply]
    exact b.sum_repr _

def baseChangeIndIso : (baseChangeRep R').obj ((ind (triv R A)).obj (Rep.trivial R Unit (ι →₀ R))) ≅ (ind (triv R' A)).obj (Rep.trivial R' Unit (ι →₀ R')) :=
  Rep.mkIso (.mk (LinearEquiv.ofBijective (fwd R R' A ι) (fwd_bijective A ι)) fun g => by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r f => exact Subtype.ext (funext fun x => rfl)
    | add a b ha hb => simp only [map_add]; exact congrArg₂ (· + ·) ha hb)

end ArtinAllFieldsProofs.SmoothModuleBaseChange
