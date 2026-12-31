import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.FaithfulFlatness
noncomputable section
namespace ArtinAllFields.Pat
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Filter

section Abstract
variable {I Λ : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] (𝒰 : Ultrafilter I) (x : (∀ i, A i) →+* Λ)

structure IsLim [IsLocalRing Λ] : Prop where
  surj : Function.Surjective x
  free : ∃ ν : I → ℕ, Tendsto ν 𝒰 atTop
  ker : ∃ (r : ℕ) (g : Fin r → ∀ i, A i), Ideal.span (Set.range (x ∘ g)) = maximalIdeal Λ ∧
    ∀ a, x a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in 𝒰, a i ∈ Ideal.span (Set.range (g · i)) ^ n

def Into (𝔞 : ∀ i, Ideal (A i)) (𝔟 : Ideal Λ) : Prop := ∀ a : ∀ i, A i, (∀ i, a i ∈ 𝔞 i) → x a ∈ 𝔟

def pat (Y : ∀ i, OperatorCalculus.Cx (A i)) : OperatorCalculus.Cx Λ := (OperatorCalculus.tens x).cx.obj (OperatorCalculus.pi Y)

variable {Y Y' : ∀ i, OperatorCalculus.Cx (A i)}

def patchedMap (f : ∀ i, Y i ⟶ Y' i) : pat x Y ⟶ pat x Y' := (OperatorCalculus.tens x).cx.map (OperatorCalculus.piMap f)

def piMat (f : ∀ i, CyclicPatchedModules.Mat (Y i) (Y' i)) : CyclicPatchedModules.Mat (OperatorCalculus.pi Y) (OperatorCalculus.pi Y') := fun n m =>
  (OperatorCalculus.piMod.map (X := fun i => (Y i).X n) (Y := fun i => (Y' i).X m) fun i => ModuleCat.ofHom (f i n m)).hom

def patchedGradedMap (f : ∀ i, CyclicPatchedModules.Mat (Y i) (Y' i)) : CyclicPatchedModules.Mat (pat x Y) (pat x Y') := fun n m =>
  ((OperatorCalculus.tens x).F.map (ModuleCat.ofHom (piMat f n m))).hom

end Abstract

abbrev StageIndex₂ : Type := ℕ × ℕ

def StageUltrafilter₃ : Ultrafilter StageIndex₂ := NatHyperfilter.bind fun j => NatHyperfilter.map (j, ·)

theorem eventually_stageUltrafilter_iff {P : StageIndex₂ → Prop} : (∀ᶠ i in StageUltrafilter₃, P i) ↔ ∀ᶠ j in NatHyperfilter, ∀ᶠ m in NatHyperfilter, P (j, m) := Iff.rfl

theorem eventually_le (n : ℕ) : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, n ≤ i.1 :=
  eventually_stageUltrafilter_iff.2 (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun _ h => .of_forall fun _ => h))

variable {p : ℕ} [Fact p.Prime] (W Γ : Type) {Δ : Type} [CommRing W] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ]
  [IsFiniteZpModule p Δ] (j : ℕ)

instance isCoef_ultra [IsCoef p W] : IsCoef p (UltraRing W) :=
  have nf : ¬ IsField W := by
    rw [isField_iff_maximalIdeal_eq, IsCoef.maximalIdeal_eq]; simpa using (Fact.out : p.Prime).ne_zero
  have : IsDiscreteValuationRing W :=
    ((IsDiscreteValuationRing.TFAE W nf).out 1 5).2 (show (maximalIdeal W).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : CharZero (UltraRing W) := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective W _)
  { maximalIdeal_eq := by rw [UltraRing.maximalIdeal_eq, IsCoef.maximalIdeal_eq, Ideal.map_span]; simp }

def OO [IsLocalRing W] : Type := UltraRing (UltraRing W)

instance [IsLocalRing W] : CommRing (OO W) := inferInstanceAs (CommRing (UltraRing _))
instance [IsLocalRing W] : Algebra (UltraRing W) (OO W) := inferInstanceAs (Algebra (UltraRing W) (UltraRing (UltraRing W)))
instance isCoefficientRing_limitRing [IsCoef p W] : IsCoef p (OO W) := isCoef_ultra (UltraRing W)

def ultraLimitHom [IsLocalRing W] : (StageIndex₂ → W) →+* OO W :=
  UltraRing.mk.comp (RingHom.pi fun j => UltraRing.mk.comp (RingHom.pi fun m => Pi.evalRingHom _ (j, m)))

def pw : OpenSubgroup Γ := ⟨(powMonoidHom (p ^ (j + 1))).range, IsFiniteZpModule.isOpen_range_pow Γ (j + 1)⟩

abbrev Qt : Type := Γ ⧸ (pw Γ j).toSubgroup

variable {Γ} in
def Qt.map (φ : Γ →ₜ* Δ) : Qt Γ j →* Qt Δ j :=
  QuotientGroup.map _ _ φ.toMonoidHom (by rintro _ ⟨g, rfl⟩; exact ⟨φ g, (map_pow φ _ _).symm⟩)

def StageRing : Type := MonoidAlgebra (W ⧸ Ideal.span {(p : W) ^ (j + 1)}) (Qt Γ j)

instance : CommRing (StageRing W Γ j) := inferInstanceAs (CommRing (MonoidAlgebra _ _))
instance : Algebra W (StageRing W Γ j) := inferInstanceAs (Algebra W (MonoidAlgebra _ _))
instance [Algebra ℤ_[p] W] : Algebra ℤ_[p] (StageRing W Γ j) := inferInstanceAs (Algebra ℤ_[p] (MonoidAlgebra _ _))
instance [Algebra ℤ_[p] W] : IsScalarTower ℤ_[p] W (StageRing W Γ j) := .of_algebraMap_eq fun _ => rfl

variable {Γ j} in
def StageRing.of : Qt Γ j →* (StageRing W Γ j)ˣ := (MonoidAlgebra.of _ _).toHomUnits

variable {Γ} in
def StageRing.push (φ : Γ →ₜ* Δ) : StageRing W Γ j →ₐ[W] StageRing W Δ j := MonoidAlgebra.mapDomainAlgHom W _ (Qt.map j φ)

def red : Iwasawa W Γ →+* StageRing W Γ j := (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk _)).comp (proj (pw Γ j)).toRingHom

theorem red_surjective : Function.Surjective (red W Γ j) := by
  refine Function.Surjective.comp (g := MonoidAlgebra.mapRingHom (Qt Γ j) (Ideal.Quotient.mk (Ideal.span {(p : W) ^ (j + 1)})))
    (fun y => ?_) (proj_surjective (pw Γ j))
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a + b, map_add ..⟩
  | single g a => obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a; exact ⟨.single g a, by simp⟩

variable [IsCoef p W]

def limitIwasawa : (StageIndex₂ → Iwasawa W Γ) →+* Iwasawa (OO W) Γ :=
  let L (A : Type) [CommRing A] [IsLocalRing A] : (ℕ → Iwasawa A Γ) →+* Iwasawa (UltraRing A) Γ :=
    UltraRing.limMeasure (fun U _ => (proj U).toRingHom) fun _ _ h => .of_forall fun _ x => transition_proj h x
  (L (UltraRing W)).comp (RingHom.pi fun j => (L W).comp (RingHom.pi fun m => Pi.evalRingHom _ (j, m)))

theorem coeff_limitIwasawa (μ : StageIndex₂ → Iwasawa W Γ) (U g) : (proj U (limitIwasawa W Γ μ)).coeff g = ultraLimitHom W fun i => (proj U (μ i)).coeff g :=
  (UltraRing.coeff_mkGroupRing _ g).trans (congrArg UltraRing.mk (funext fun _ => UltraRing.coeff_mkGroupRing _ g))

theorem ultraLimitHom_mem_maximalIdeal_pow_iff {a : StageIndex₂ → W} {n : ℕ} : ultraLimitHom W a ∈ maximalIdeal _ ^ n ↔ ∀ᶠ i in StageUltrafilter₃, (p : W) ^ n ∣ a i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← IsCoef.maximalIdeal_eq, eventually_stageUltrafilter_iff]
  exact UltraRing.mk_mem_pow.trans (eventually_congr (.of_forall fun _ => UltraRing.mk_mem_pow))

theorem exists_lim : ∃ L : (∀ i : StageIndex₂, StageRing W Γ i.1) →+* Iwasawa (OO W) Γ, ∀ μ : StageIndex₂ → _, L (fun i => red W Γ i.1 (μ i)) = limitIwasawa W Γ μ := by
  let r : (StageIndex₂ → Iwasawa W Γ) →+* ∀ i : StageIndex₂, StageRing W Γ i.1 := RingHom.pi fun i => (red W Γ i.1).comp (Pi.evalRingHom _ i)
  refine ⟨_, r.liftOfSurjective_comp_apply (Function.Surjective.piMap fun i : StageIndex₂ => red_surjective W Γ i.1)
    ⟨limitIwasawa W Γ, fun μ e => Iwasawa.ext fun U => ?_⟩⟩
  ext g
  rw [coeff_limitIwasawa]
  refine UltraRing.eq_zero (A := UltraRing W) fun n => (ultraLimitHom_mem_maximalIdeal_pow_iff W).2 ?_
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem U
  filter_upwards [eventually_le (n + k)] with i hi
  have le : pw Γ i.1 ≤ U := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := pow_dvd_pow p (show k ≤ i.1 + 1 by omega)
    rw [powMonoidHom_apply, hc, pow_mul']; exact hk _
  have z : ∀ q, (p : W) ^ (i.1 + 1) ∣ (proj (pw Γ i.1) (μ i)).coeff q := fun q => by
    have : MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk (Ideal.span {(p : W) ^ (i.1 + 1)})) (proj (pw Γ i.1) (μ i)) = 0 := congrFun e i
    simpa [Ideal.Quotient.eq_zero_iff_dvd] using congr(($this).coeff q)
  choose c hc using z
  have : proj (pw Γ i.1) (μ i) = (p : W) ^ (i.1 + 1) • MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c) := by ext q; exact hc q
  rw [← transition_proj le, this, map_smul]
  exact (pow_dvd_pow _ (by omega)).mul_right _

def lim : (∀ i : StageIndex₂, StageRing W Γ i.1) →+* Iwasawa (OO W) Γ := (exists_lim W Γ).choose

theorem lim_red (μ : StageIndex₂ → Iwasawa W Γ) : lim W Γ (fun i => red W Γ i.1 (μ i)) = limitIwasawa W Γ μ := (exists_lim W Γ).choose_spec μ

end ArtinAllFields.Pat
