import Gln.GaussianModel.AllRanks.Complexes.RegularityCriteria
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Gln.GaussianModel.Ramanujan.Descent.CoprimePolynomials
import Gln.GaussianModel.QuaternionForms.Length.GaugeConstruction

noncomputable section
namespace Grand.Transport
open CategoryTheory Limits RamanujanBound Filter Function
open QuaternionForms (Gauge)
open scoped ENNReal ModuleCat.Algebra Cardinal

variable {Λ : Type} [Ring Λ] (ℓ : Gauge Λ) (ι : Type) [Infinite ι] {M N : ModuleCat.{0} Λ}

def size (M : ModuleCat.{0} Λ) : ℝ≥0∞ := ℓ (⊤ : Submodule Λ M) ⊥

theorem size_of_mono (f : M ⟶ N) [h : Mono f] : size ℓ M = ℓ f.hom.range ⊥ := by simpa [size] using (ℓ.map_eq ((ModuleCat.mono_iff_injective f).1 h) ⊤ ⊥).symm

theorem size_of_epi (f : M ⟶ N) [h : Epi f] : size ℓ N = ℓ ⊤ f.hom.ker := (ℓ.top_ker ((ModuleCat.epi_iff_surjective f).1 h)).symm

theorem size_add {S : ShortComplex (ModuleCat.{0} Λ)} (h : S.ShortExact) : size ℓ S.X₂ = size ℓ S.X₁ + size ℓ S.X₃ := by
  have := h.mono_f; have := h.epi_g
  rw [size_of_mono ℓ S.f, size_of_epi ℓ S.g, h.exact.moduleCat_range_eq_ker, add_comm, ℓ.add_of_le le_top bot_le, size]

def modest : ObjectProperty (ModuleCat.{0} Λ) := fun M => size ℓ M ≠ ∞ ∧ #M ≤ #ι

instance : (modest ℓ ι).IsSerreClass where
  exists_zero := ⟨.of Λ PUnit, ModuleCat.isZero_of_subsingleton _, by simp [size, Subsingleton.elim (⊤ : Submodule Λ PUnit) ⊥],
    Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk ι)⟩
  prop_of_mono f m h := ⟨ne_top_of_le_ne_top h.1 ((size_of_mono ℓ f).trans_le (ℓ.mono_left le_top)),
    (Cardinal.mk_le_of_injective ((ModuleCat.mono_iff_injective f).1 m)).trans h.2⟩
  prop_of_epi f e h := ⟨ne_top_of_le_ne_top h.1 ((size_of_epi ℓ f).trans_le (ℓ.anti_right bot_le)),
    (Cardinal.mk_le_of_surjective ((ModuleCat.epi_iff_surjective f).1 e)).trans h.2⟩
  prop_X₂_of_shortExact {S} h a b := ⟨size_add ℓ h ▸ ENNReal.add_ne_top.2 ⟨a.1, b.1⟩, by
    choose u e using h.moduleCat_surjective_g
    refine (Cardinal.mk_le_of_surjective (f := fun p : S.X₁ × S.X₃ => S.f p.1 + u p.2) fun x => ?_).trans (by simpa using mul_le_mul' a.2 b.2)
    obtain ⟨y, k⟩ := S.moduleCat_exact_iff.1 h.exact (x - u (S.g x)) (by simp [e])
    exact ⟨(y, S.g x), by simp [k]⟩⟩

instance : SemiLength (modest ℓ ι).FullSubcategory where
  len M := (size ℓ M.obj).toReal
  len_nonneg _ := ENNReal.toReal_nonneg
  len_add S h := (congrArg _ (size_add ℓ (h.map_of_exact (modest ℓ ι).ι))).trans (ENNReal.toReal_add S.X₁.2.1 S.X₃.2.1)

instance : ObjectProperty.EssentiallySmall.{0} (modest ℓ ι) := ⟨.ofObj fun N : Submodule Λ (ι →₀ Λ) => .of Λ (_ ⧸ N), inferInstance, fun _ ⟨_, ⟨f⟩⟩ =>
  ⟨_, ⟨_⟩, ⟨(LinearMap.quotKerEquivOfSurjective _ (Finsupp.linearCombination_surjective Λ (invFun_surjective f.injective))).symm.toModuleIso⟩⟩⟩

theorem isoError_le {M N : (modest ℓ ι).FullSubcategory} (f : M ⟶ N) {ε : ℝ} (pos : 0 ≤ ε) (h : ℓ f.hom.hom.ker ⊥ + ℓ ⊤ f.hom.hom.range ≤ .ofReal ε) :
    isoError f ≤ ε := by
  rw [← ℓ.top_bot_subtype, ← ℓ.top_bot_quotient f.hom.hom.range] at h
  exact (ENNReal.toReal_add (kernel f).2.1 (cokernel f).2.1).ge.trans (ENNReal.toReal_le_of_le_ofReal pos (le_trans (add_le_add
    (ℓ.congr (PreservesKernel.iso (modest ℓ ι).ι f ≪≫ ModuleCat.kernelIsoKer _).toLinearEquiv).le
    (ℓ.congr (PreservesCokernel.iso (modest ℓ ι).ι f ≪≫ ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv).le) h))

variable {G B σ K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r n : ℕ} {𝔸 : Axes 𝒜 r}
  [Field K] [Algebra K Λ]

abbrev inside (P : ObjectProperty (ModuleCat.{0} Λ)) (E : GrMod 𝒜 (ModuleCat.{0} Λ)) (h : ∀ a, P (E.obj a)) : GrMod 𝒜 P.FullSubcategory where
  obj a := ⟨_, h a⟩
  act a b := .mk' (fun x => P.homMk (E.act a b x)) fun _ _ => P.hom_ext (map_add ..)
  act_of_ne m n := P.hom_ext (E.act_of_ne m n)
  act_one a := P.hom_ext (E.act_one a)
  act_mul c y m e := P.hom_ext (E.act_mul c y m e)

theorem aeval_app {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] [Linear K C] [Linear K D] (F : C ⥤ D) [F.Additive] [F.Linear K]
    {E : GrMod 𝒜 C} (τ : End E) (p : Polynomial K) (a) : F.map ((p.aeval τ).app a) = p.aeval (A := End _) (F.map (τ.app a)) :=
  have : (GrMod.eval 𝒜 C a).Linear K := ⟨fun _ _ => rfl⟩
  (Descent.map_aeval (GrMod.eval 𝒜 C a ⋙ F) τ p).symm

theorem exists_roofs {L : Fin n → 𝔸.Line} {P : G → ℝ} {g : G} {b : ℕ} {η : ℕ → ℝ} {ρ : ℕ → ℕ} {T : Fin n → Bool → Finset K}
    (N : Descent.Cube n ⥤ GrMod 𝒜 (ModuleCat.{0} Λ)) (pos : ∀ l, 0 ≤ η l) (fin : ∀ v a, size ℓ ((N.obj v).obj a) ≠ ∞)
    (good : ∀ d : ℕ, 𝔸.Good (N.obj .corner) (g + d • 𝔸.h))
    (hilbert : ∀ a, ∀ᶠ d : ℕ in atTop, 𝔸.Good (N.obj .corner) (a + d • 𝔸.h) ∧ (size ℓ ((N.obj .corner).obj (a + d • 𝔸.h))).toReal = P (a + d • 𝔸.h))
    (mono : ∀ v a, Injective ((N.obj v).act a (a + 𝔸.h) (𝔸.x 0))) (disjoint : ∀ i, Disjoint (T i true) (T i false))
    (card : ∀ (j : Fin n) (i : ℕ), j < i → (T j true).card + (T j false).card ≤ ρ i)
    (ratio : ∀ v i s, v.side i = some s → ∃ τ : End (N.obj v), (∀ a, Polynomial.aeval (A := End _) (τ.app a) (∏ t ∈ T i s, (.X - .C t) : Polynomial K) = 0) ∧
      ∀ a, τ.app a ≫ (N.obj v).act a (a + (L i).deg) (L i).x = (N.obj v).act a _ (L i).y)
    (near : ∀ (i : Fin n) u v (f : u ⟶ v), Descent.Cube.Step i u v → ∀ d ≤ b,
      ℓ ((N.map f).app (g + d • 𝔸.h)).hom.ker ⊥ + ℓ ⊤ ((N.map f).app (g + d • 𝔸.h)).hom.range ≤ .ofReal (η (ρ i))) :
    ∃ (C : LenCat K) (N : Descent.Cube n ⥤ GrMod 𝒜 C), Roofs L P g b η ρ T N := by
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ v a, modest ℓ ι ((N.obj v).obj a) := ⟨ℕ ⊕ Σ p : _ × G, (N.obj p.1).obj p.2, inferInstance, fun v a =>
    ⟨fin v a, Cardinal.mk_le_of_injective (f := fun x => .inr ⟨(v, a), x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨F⟩⟩ := exists_lenCat K (modest ℓ ι).FullSubcategory
  let E v := inside (modest ℓ ι) (N.obj v) (mem v)
  let up {u v} (f : N.obj u ⟶ N.obj v) : E u ⟶ E v := ⟨fun a => ObjectProperty.homMk (f.app a), fun a b x => ObjectProperty.hom_ext _ (f.comm a b x)⟩
  have transfer {g} (h : ∀ d : ℕ, 𝔸.Good (N.obj .corner) (g + d • 𝔸.h)) : GoodFrom 𝔸 ((E .corner).map F.toFunctor) g :=
    good_transfer (M := E .corner) (U := (modest ℓ ι).ι) h (F.toFunctor ⋙ FreydMitchellEmbedding C)
  refine ⟨C, ⟨E, fun f => up (N.map f), fun _ => congrArg up (N.map_id _), fun _ _ => congrArg up (N.map_comp ..)⟩ ⋙ GrMod.mapCoefficientsFunctor 𝒜 F.toFunctor, transfer good,
    fun a => ?_, fun v d _ f z => ?_, disjoint, card, fun v i s e => ?_, fun i u v f st d l => ?_⟩
  · refine (eventually_forall_ge_atTop.2 (hilbert a)).mono fun d h => ⟨transfer fun e => ?_, (len_obj F.toFunctor _).trans ((one_mul _).trans (h d le_rfl).2)⟩
    rw [add_assoc, ← add_smul]; exact (h _ le_self_add).1
  · have : Mono ((E v).act (g + d • 𝔸.h) (g + d • 𝔸.h + 𝔸.h) (𝔸.x 0)) := (modest ℓ ι).ι.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 (mono v _))
    exact zero_of_comp_mono (F.map ((E v).act (g + d • 𝔸.h) (g + d • 𝔸.h + 𝔸.h) (𝔸.x 0))) (z 0)
  · obtain ⟨τ, z, eq⟩ := ratio v i s e
    refine ⟨(GrMod.mapCoefficientsFunctor 𝒜 F.toFunctor).map (up τ), GrMod.hom_ext fun a => (aeval_app (𝟭 C) ..).trans ((aeval_app F.toFunctor (up τ) _ a).symm.trans ?_),
      fun a => (F.map_comp ..).symm.trans (F.congr_map (ObjectProperty.hom_ext _ (eq a)))⟩
    exact (F.congr_map (ObjectProperty.hom_ext _ (g := 0) ((aeval_app (modest ℓ ι).ι (up τ) _ a).trans (z a)))).trans (F.map_zero ..)
  · exact (isoError_map F.toFunctor _).trans_le ((one_mul _).trans_le (isoError_le ℓ ι _ (pos _) (near i u v f st d l)))

def Both (A B : Type) [CommRing A] [Ring B] : Type := TensorProduct ℤ A B

namespace Both
variable {A B W : Type} [CommRing A] [Ring B] [AddCommGroup W] [Module A W] [Module B W] [SMulCommClass A B W]

instance instRing : Ring (Both A B) := inferInstanceAs (Ring (TensorProduct ℤ A B))
instance instAlgebra : Algebra A (Both A B) := inferInstanceAs (Algebra A (TensorProduct ℤ A B))
instance (priority := 50) module : Module (Both A B) W := TensorProduct.Algebra.module

variable (A B) in
def right : B →+* Both A B := Algebra.TensorProduct.includeRight.toRingHom

theorem left_smul (a : A) (w : W) : algebraMap A (Both A B) a • w = a • w := congrArg (a • ·) (one_smul B w)
theorem right_smul (b : B) (w : W) : right A B b • w = b • w := one_smul A (b • w)

variable (A) in
def core (N : Submodule B W) : Submodule (Both A B) W where
  carrier := {w | ∀ a : A, a • w ∈ N}
  zero_mem' := by simp
  add_mem' h k a := smul_add a (A := W) .. ▸ add_mem (h a) (k a)
  smul_mem' c w h a := TensorProduct.inductionOn (motive := fun c : Both A B => a • c • w ∈ N) c
    (fun x y => show a • x • y • w ∈ N by rw [← mul_smul, smul_comm]; exact N.smul_mem y (h _))
    fun (x y : Both A B) p q => show a • (x + y) • w ∈ N by rw [add_smul, smul_add]; exact add_mem p q

theorem gauge_eq (ℓ : Gauge B) {X Y : Submodule B W} {X' Y' : Submodule (Both A B) W} (a : ∀ w, w ∈ X' ↔ w ∈ X) (b : ∀ w, w ∈ Y' ↔ w ∈ Y) :
    ℓ.comap (right A B) X' Y' = ℓ X Y :=
  (ℓ.comap_apply ⟨.id W, fun c w => (right_smul c w).symm⟩ (fun w m => Submodule.mem_sup_left ((a w).2 m)) fun w m => ⟨w, (a w).1 m, by simp⟩).trans
    (congrArg (ℓ X) (Submodule.ext b))

end Both
end Grand.Transport
