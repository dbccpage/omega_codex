import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.TensorKernels
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.RightTranslations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {w : RamanujanSelberg.Pl D.K}
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N)

def diagGL (w : RamanujanSelberg.Pl D.K) (d : Fin D.N → w.adicCompletion D.K) (h : ∀ a, d a ≠ 0) :
    GL (Fin D.N) (w.adicCompletion D.K) :=
  ⟨Matrix.diagonal d, Matrix.diagonal fun a => (d a)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a; exact mul_inv_cancel₀ (h a),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext a; exact inv_mul_cancel₀ (h a)⟩

theorem conj_mem_localLevel₂ (hcc : 1 ≤ cc) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
    {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc)
    {x : GL (Fin D.N) (w.adicCompletion D.K)} (hx : x ∈ Uw w) : g⁻¹ * x * g ∈ Uw w := by
  obtain ⟨hx1, hx2⟩ := (mem_localLevel₂ hcc hUw hm _).1 hx
  rw [mem_localLevel₂ hcc hUw hm, map_mul, map_mul, map_inv]
  refine ⟨mul_mem (mul_mem (inv_mem hg) hx1) hg, ?_⟩
  rw [hm _ (mul_mem (inv_mem hg) hx1) _ hg, hm _ (inv_mem hg) _ hx1, hx2, mul_one, ← hm _ (inv_mem hg) _ hg,
    inv_mul_cancel, ArtinGaloisProofs.NebentypusLocalLevels.invNebentypusAtPoint_one₂ hm]

theorem localHeckeOperator_apply_of_normalises {V : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {g : GL (Fin D.N) (w.adicCompletion D.K)}
    (hn : ∀ x ∈ V, g⁻¹ * x * g ∈ V) {T : Fix σ V →ₗ[ℂ] Fix σ V} (hT : ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ V g T) (v : Fix σ V) :
    (T v : σ.V) = σ.π g v := by
  have ho : MulAction.orbit V (g : GL (Fin D.N) (w.adicCompletion D.K) ⧸ V) = {(g : GL (Fin D.N) (w.adicCompletion D.K) ⧸ V)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨x, rfl⟩
    show ((x.1 * g : GL (Fin D.N) (w.adicCompletion D.K)) : GL (Fin D.N) (w.adicCompletion D.K) ⧸ V) = _
    rw [QuotientGroup.eq]
    have := inv_mem (hn x.1 x.2)
    simpa [mul_assoc] using this
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul V g
  refine (hT v).trans ?_
  erw [ho, finsum_mem_singleton, hx, ArtinGaloisProofs.LocalIrreducibility.piMul]
  exact congrArg (σ.π g) ((ArtinGaloisProofs.LocalIrreducibility.memFix σ V v.1).1 v.2 x.1 x.2)

theorem nebentypusEigenspace_eq (hcc : 1 ≤ cc) (hUw : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
    (hm : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (u * v) = invNebentypusAtPoint f u * invNebentypusAtPoint f v)
    (Tg : {g : GL (Fin D.N) (w.adicCompletion D.K) // ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc} → (Fix σ (Uw w) →ₗ[ℂ] Fix σ (Uw w)))
    (hTg : ∀ g, ArtinGalois.CuspidalCohomologyInputs.IsLocalHeckeOperator σ (Uw w) g.1 (Tg g)) :
    (⨅ g, LinearMap.ker (Tg g - inverseNebentypusValue f (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g.1) • 1)) = NebentypusEigenspace f cc w σ (Uw w) := by
  ext v
  have hact := fun g : {g : GL (Fin D.N) (w.adicCompletion D.K) // ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N g ∈ LevelSubgroup D n cc} =>
    localHeckeOperator_apply_of_normalises σ (fun x hx => conj_mem_localLevel₂ hcc hUw hm g.2 hx) (hTg g) v
  simp only [NebentypusEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.comp_apply, Submodule.subtype_apply, sub_eq_zero]
  constructor
  · intro h u hu h1 g hg
    have e := eq_loc h1 hg
    subst e
    rw [← hact ⟨g, hu⟩, h ⟨g, hu⟩]
    rfl
  · rintro h ⟨g, hg⟩
    refine Subtype.ext ((hact ⟨g, hg⟩).trans ?_)
    exact h _ hg (fun w' hw' => (comp_one_iff _ w').2 (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_of_ne hw' _)) g
      (congrArg Units.val (ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self (w := w) g))

theorem img_norm_lt (r : ℝ) : (fun a => (1 : ℂ) * B.iC a) '' {a : Ql B.p | ‖a‖ < r} = {b : ℂ | ‖B.iC.symm b‖ < r} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · exact fun hb => ⟨B.iC.symm b, hb, by simp⟩

theorem img_norm_eq {l : Ql B.p} (hl : l ≠ 0) :
    (fun a => B.iC l * B.iC a) '' {a : Ql B.p | ‖a‖ = 1} = {b : ℂ | ‖B.iC.symm b‖ = ‖l‖} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    show ‖B.iC.symm (B.iC l * B.iC a)‖ = ‖l‖
    rw [← map_mul, RingEquiv.symm_apply_apply, norm_mul, ha, mul_one]
  · intro hb
    refine ⟨l⁻¹ * B.iC.symm b, ?_, ?_⟩
    · show ‖l⁻¹ * B.iC.symm b‖ = 1
      rw [norm_mul, norm_inv, show ‖B.iC.symm b‖ = ‖l‖ from hb, inv_mul_cancel₀ (norm_ne_zero_iff.2 hl)]
    · show B.iC l * B.iC (l⁻¹ * B.iC.symm b) = b
      rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul, RingEquiv.apply_symm_apply]

theorem img_norm_one : (fun a => (1 : ℂ) * B.iC a) '' {a : Ql B.p | ‖a‖ = 1} = {b : ℂ | ‖B.iC.symm b‖ = 1} := by
  simpa using img_norm_eq (B := B) (l := 1) one_ne_zero

theorem gE_eq {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (P : Set ℂ) : gE T P = gp T P := rfl

theorem unitPart_eq {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) :
    unitPart T = gp T {a : Ql B.p | ‖a‖ = 1} := by
  rw [unitPart, gp, iSup_subtype]
  rfl

theorem nilPart_eq {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (T : Module.End (Ql B.p) V) :
    nilPart T = gp T {a : Ql B.p | ‖a‖ < 1} := by
  rw [nilPart, gp, iSup_subtype]
  rfl

end ArtinGaloisProofs.GenEigenspaceTensorSums
