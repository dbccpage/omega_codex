import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Coordinates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open TensorProduct

section annihilators
variable {k R A : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k A] [Algebra R A]

theorem derivation_mem_annihilator_differentials (E : Derivation k A A)
    (hE : ∀ r, ∃ r', E (algebraMap R A r) = algebraMap R A r') {a : A}
    (ha : a ∈ Module.annihilator A Ω[A⁄R]) : E a ∈ Module.annihilator A Ω[A⁄R] := by
  rw [Module.mem_annihilator] at ha ⊢
  set δ := KaehlerDifferential.D R A
  obtain ⟨L, hL⟩ : ∃ L : (A →₀ A) →+ Ω[A⁄R], ∀ b r, L (.single b r) = E r • δ b + r • δ (E b) :=
    ⟨Finsupp.liftAddHom fun b => AddMonoidHom.mk' (fun r => E r • δ b + r • δ (E b))
      (fun r s => by rw [map_add]; module), by simp⟩
  have hsmul (s : A) (w : A →₀ A) : L (s • w) = E s • Finsupp.linearCombination A δ w + s • L w := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' h h' => simp only [smul_add, map_add, h, h']; abel
    | single b r =>
      simp only [Finsupp.smul_single, hL, Finsupp.linearCombination_single, smul_eq_mul, Derivation.leibniz]
      module
  have hker (w) : w ∈ KaehlerDifferential.kerTotal R A ↔ Finsupp.linearCombination A δ w = 0 := by
    rw [← KaehlerDifferential.kerTotal_eq]; rfl
  have hzero (w) (hw : w ∈ KaehlerDifferential.kerTotal R A) : L w = 0 := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨r, rfl⟩
      · simp [hL]
      · simp only [map_sub, map_add, hL, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero]
        module
      · obtain ⟨r', hr⟩ := hE r
        simp [hL, hr]
    | zero => simp
    | add w w' _ _ h h' => simp [h, h']
    | smul s w hw h => simp [hsmul, h, (hker w).1 hw]
  intro m
  obtain ⟨w, rfl⟩ := KaehlerDifferential.linearCombination_surjective R A m
  have := hzero (a • w) ((hker _).2 (by rw [map_smul, ha]))
  rwa [hsmul, ha, add_zero] at this

theorem mem_annihilator_h1Cotangent {ι : Type} (G : Algebra.Generators k A ι) (q : G.Ring) :
    algebraMap G.Ring A q ∈ Module.annihilator A G.toExtension.H1Cotangent ↔
      ∀ f ∈ G.ker, (∀ E : Derivation k G.Ring G.Ring, E f ∈ G.ker) → q * f ∈ G.ker ^ 2 := by
  have hcycle (f : G.toExtension.ker) : G.toExtension.cotangentComplex (Algebra.Extension.Cotangent.mk f) = 0 ↔
      ∀ E : Derivation k G.toExtension.Ring G.toExtension.Ring, E f.1 ∈ G.toExtension.ker := by
    rw [Algebra.Extension.cotangentComplex_mk]
    refine ⟨fun h E => ?_, fun h => G.cotangentSpaceBasis.ext_elem fun i => ?_⟩
    · have := congr((Algebra.linearMap G.toExtension.Ring A ∘ₗ E.liftKaehlerDifferential).liftBaseChange A $h)
      rwa [map_zero, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
        Derivation.liftKaehlerDifferential_comp_D] at this
    · rw [map_zero]
      exact (G.cotangentSpaceBasis_repr_one_tmul f.1 i).trans
        ((G.algebraMap_apply _).symm.trans (h (MvPolynomial.pderiv i)))
  have hzero (q : G.toExtension.Ring) (f : G.toExtension.ker) :
      algebraMap _ A q • Algebra.Extension.Cotangent.mk f = 0 ↔ q * f.1 ∈ G.toExtension.ker ^ 2 := by
    rw [algebraMap_smul, ← map_smul, Algebra.Extension.Cotangent.mk_eq_zero_iff]; rfl
  rw [Module.mem_annihilator]
  refine ⟨fun h f hf hE => (hzero q ⟨f, hf⟩).1 congr($(h ⟨_, (hcycle ⟨f, hf⟩).2 hE⟩).1), ?_⟩
  rintro h ⟨m, hm⟩
  obtain ⟨f, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective m
  exact Subtype.ext ((hzero q f).2 (h f.1 f.2 ((hcycle f).1 hm)))

theorem derivation_mem_annihilator_h1Cotangent {ι : Type} (G : Algebra.Generators k A ι)
    (E : Derivation k A A) {a : A} (ha : a ∈ Module.annihilator A G.toExtension.H1Cotangent) :
    E a ∈ Module.annihilator A G.toExtension.H1Cotangent := by
  obtain ⟨E', hE'⟩ : ∃ E' : Derivation k G.Ring G.Ring, ∀ q,
      algebraMap G.Ring A (E' q) = E (algebraMap G.Ring A q) := by
    refine ⟨MvPolynomial.mkDerivation k fun i => G.σ (E (G.val i)), fun q => ?_⟩
    simp only [G.algebraMap_apply]
    induction q using MvPolynomial.induction_on <;> simp_all
  have hker (f : G.Ring) (hf : f ∈ G.ker) : E' f ∈ G.ker :=
    (hE' f).trans ((congrArg E hf).trans (map_zero E))
  have hsq (f : G.Ring) (hf : f ∈ G.ker ^ 2) : E' f ∈ G.ker ^ 2 := by
    rw [pow_two] at hf ⊢
    refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) fun x y hx hy => ?_
    · rw [Derivation.leibniz]
      exact add_mem (Ideal.mul_mem_mul hx (hker y hy)) (Ideal.mul_mem_mul hy (hker x hx))
    · rw [map_add]
      exact add_mem hx hy
  obtain ⟨q, rfl⟩ := G.algebraMap_surjective a
  rw [← hE']
  rw [mem_annihilator_h1Cotangent] at ha ⊢
  intro f hf hD
  convert sub_mem (hsq _ (ha f hf hD)) (ha _ (hker f hf) fun D => ?_) using 1
  · simp only [Derivation.leibniz, smul_eq_mul]
    ring
  · convert add_mem (hD ⁅D, E'⁆) (hker _ (hD D)) using 1
    rw [Derivation.commutator_apply, sub_add_cancel]

theorem exists_mem_annihilator [IsDomain A] {M N : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Subsingleton N] (f : M →ₗ[A] N) [IsLocalizedModule (nonZeroDivisors A) f] :
    ∃ a ∈ Module.annihilator A M, a ≠ 0 := by
  obtain ⟨a, ha, h⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := A) (M := M) fun m =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) f).1 (Subsingleton.elim _ _)
  exact ⟨a, Submodule.annihilator_top (R := A) (M := M) ▸ ha, nonZeroDivisors.ne_zero h⟩

end annihilators

theorem etale_of_derivations {d : ℕ} {A : Type} [CommRing A] [IsDomain A] [Algebra Qbar A]
    [Algebra.FiniteType Qbar A] [Algebra (MvPolynomial (Fin d) Qbar) A]
    [IsScalarTower Qbar (MvPolynomial (Fin d) Qbar) A] [FaithfulSMul (MvPolynomial (Fin d) Qbar) A]
    [Algebra.IsAlgebraic (MvPolynomial (Fin d) Qbar) A] (D : Fin d → Derivation Qbar A A)
    (hD : ∀ i (P : MvPolynomial (Fin d) Qbar), D i (algebraMap _ A P) = algebraMap _ A (MvPolynomial.pderiv i P))
    (hI : ∀ I : Ideal A, (∀ i, ∀ a ∈ I, D i a ∈ I) → (∃ a ∈ I, a ≠ 0) → I = ⊤) :
    Algebra.Etale (MvPolynomial (Fin d) Qbar) A := by
  let R := MvPolynomial (Fin d) Qbar
  have : CharZero (FractionRing A) := charZero_of_injective_algebraMap (algebraMap Qbar _).injective
  have : Algebra.FiniteType R A := .of_restrictScalars_finiteType Qbar R A
  have : Algebra.FinitePresentation Qbar A := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have : Algebra.IsAlgebraic R (FractionRing A) := .trans R A _
  have := formallyEtale_of_isAlgebraic R (FractionRing A)
  have : Algebra.FormallySmooth Qbar (FractionRing A) := .comp Qbar R _
  have hΩ : Subsingleton Ω[A⁄R] := Module.annihilator_eq_top_iff.1 (hI _
    (fun i a => derivation_mem_annihilator_differentials _ fun P => ⟨_, hD i P⟩)
    (exists_mem_annihilator (KaehlerDifferential.map R R A (FractionRing A))))
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange Qbar R A) := by
    let b := (KaehlerDifferential.mvPolynomialBasis Qbar (Fin d)).baseChange A
    have (i : Fin d) : b.coord i = (D i).liftKaehlerDifferential ∘ₗ KaehlerDifferential.mapBaseChange Qbar R A :=
      b.ext fun j => by
        rw [Module.Basis.coord_apply, b.repr_self]
        simp [b, R, hD, Finsupp.single_apply, Pi.single_apply]
    exact fun x y h => b.ext_elem fun i => by simp only [← b.coord_apply, this, LinearMap.comp_apply, h]
  have : Module.Projective A Ω[A⁄Qbar] := .of_equiv (LinearEquiv.ofBijective _ ⟨hinj, fun x =>
    (KaehlerDifferential.exact_mapBaseChange_map Qbar R A x).1 (Subsingleton.elim _ _)⟩)
  have : Subsingleton (Algebra.H1Cotangent Qbar A) := Module.annihilator_eq_top_iff.1 (hI _
    (fun i a => derivation_mem_annihilator_h1Cotangent _ _)
    (exists_mem_annihilator (Algebra.H1Cotangent.map Qbar Qbar A (FractionRing A))))
  refine ⟨⟨hΩ, subsingleton_of_forall_eq 0 fun x => ?_⟩, Algebra.FinitePresentation.of_finiteType.1 ‹_›⟩
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ Qbar R A x).1 (hinj
    (((Algebra.H1Cotangent.exact_δ_mapBaseChange Qbar R A).apply_apply_eq_zero x).trans (map_zero _).symm))
  rw [Subsingleton.elim y 0, map_zero]

namespace Coordinates
variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} (C : Coordinates F d)

theorem etale {A : Subalgebra Qbar F} (hA : A.FG) (hx : ∀ i, C.x i ∈ A) (hD : ∀ i, ∀ f ∈ A, C.D i f ∈ A) :
    (MvPolynomial.aeval (R := Qbar) fun i => (⟨C.x i, hx i⟩ : A)).toRingHom.Etale := by
  set φ := MvPolynomial.aeval (R := Qbar) fun i => (⟨C.x i, hx i⟩ : A)
  have hφ (P) : (φ P : F) = MvPolynomial.aeval C.x P := MvPolynomial.comp_aeval_apply _ A.val P
  let _ := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := A.fg_iff_finiteType.1 hA
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial (Fin d) Qbar) A).2 fun P Q (h : φ P = φ Q) =>
    C.isTranscendenceBasis.1 (by rw [← hφ, h, hφ])
  have : Algebra.IsAlgebraic (MvPolynomial (Fin d) Qbar) A := ⟨fun a =>
    .of_ringHom_of_comp_eq C.isTranscendenceBasis.1.aevalEquiv A.val (C.isAlgebraic_adjoin.1 _)
      (AlgEquiv.surjective _) Subtype.val_injective (RingHom.ext fun P => (hφ P).symm)⟩
  refine etale_of_derivations (fun i => Derivation.mk'
    { toFun := fun a => ⟨C.D i a, hD i a a.2⟩
      map_add' := fun a b => Subtype.ext (map_add (C.D i) a.1 b.1)
      map_smul' := fun c a => Subtype.ext ((C.D i).map_smul c a.1) }
    fun a b => Subtype.ext ((C.D i).leibniz a.1 b.1)) (fun i P => Subtype.ext ?_)
    fun I hI ⟨a, ha, h₀⟩ => I.eq_top_iff_one.2 (C.one_mem_of_D_mem hx hD hI ha h₀)
  change C.D i (φ P) = φ _
  rw [hφ, hφ, derivation_aeval C.D_x]

theorem smooth {A : Subalgebra Qbar F} (hA : A.FG) (hx : ∀ i, C.x i ∈ A) (hD : ∀ i, ∀ f ∈ A, C.D i f ∈ A) :
    Algebra.Smooth Qbar A := by
  let φ := MvPolynomial.aeval (R := Qbar) fun i => (⟨C.x i, hx i⟩ : A)
  let _ := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  have : Algebra.Etale (MvPolynomial (Fin d) Qbar) A := C.etale hA hx hD
  exact ⟨.comp Qbar (MvPolynomial (Fin d) Qbar) A,
    Algebra.FinitePresentation.of_finiteType.1 (A.fg_iff_finiteType.1 hA)⟩

end Coordinates

theorem exists_mul_mem_span_of_etale {d : ℕ} {A : Type} [CommRing A] [Algebra Qbar A] [IsNoetherianRing A]
    {x : Fin d → A} (h : (MvPolynomial.aeval (R := Qbar) x).toRingHom.Etale) (z : A →ₐ[Qbar] Qbar) {f : A}
    (hf : z f = 0) :
    ∃ r, z r = 1 ∧ r * f ∈ Ideal.span (Set.range fun i => x i - algebraMap Qbar A (z (x i))) := by
  let _ := (MvPolynomial.aeval (R := Qbar) x).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) Qbar) A := h
  set I := Ideal.span (Set.range fun i => x i - algebraMap Qbar A (z (x i)))
  let J := I ⊔ RingHom.ker z * RingHom.ker z
  let e := (Ideal.Quotient.mkₐ Qbar J).comp ((Algebra.ofId Qbar A).comp z)
  have he : (Ideal.Quotient.mkₐ Qbar J).comp (MvPolynomial.aeval x) = e.comp (MvPolynomial.aeval x) :=
    MvPolynomial.algHom_ext fun i => by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      exact Ideal.Quotient.eq.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  have key : Ideal.Quotient.mkₐ (MvPolynomial (Fin d) Qbar) J = ⟨e.toRingHom, fun P => congr($he P).symm⟩ := by
    refine Algebra.FormallyUnramified.ext ((RingHom.ker z).map (Ideal.Quotient.mk J)) ⟨2, ?_⟩ fun a => ?_
    · rw [← Ideal.map_pow, pow_two]
      exact Ideal.map_mk_eq_bot_of_le le_sup_right
    · exact Ideal.Quotient.eq.2 (Ideal.mem_map_of_mem (Ideal.Quotient.mk J)
        (x := a - algebraMap Qbar A (z a)) (by simp))
  obtain ⟨r, hr, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker z) (N := I)
    (IsNoetherian.noetherian (RingHom.ker z)) le_rfl fun a (ha : z a = 0) =>
      (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 (congr($key a).trans (by simp [e, ha]))
  exact ⟨r, by simpa [sub_eq_zero] using hr, hle ⟨f, hf, rfl⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer
