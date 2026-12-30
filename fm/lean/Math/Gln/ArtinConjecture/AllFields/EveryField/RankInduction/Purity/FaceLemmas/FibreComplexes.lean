import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.TensorComplex
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand.PowerSequence
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.FibreComplexes
open CategoryTheory MonoidalCategory Limits HomologicalComplex Sh.Kunneth₂
open ArtinAllFields.OperatorCalculus (Htpy tens)
variable {A k N : Type} [CommRing A] [Field k] (f : A →+* k) [AddCommGroup N] [Module k N] {P Q : ArtinAllFields.OperatorCalculus.Cx A} {i j : ℤ}

def up : P.X i →ₛₗ[f] ((tens f).cx.obj P).X i :=
  letI := f.toAlgebra
  ⟨(TensorProduct.mk A k (P.X i) 1).toAddHom, fun a v => (TensorProduct.tmul_smul a (1 : k) v).trans (algebraMap_smul k a _).symm⟩

theorem up_ext {φ ψ : ((tens f).cx.obj P).X i →ₗ[k] N} (h : ∀ v, φ (up f v) = ψ (up f v)) : φ = ψ :=
  letI := f.toAlgebra
  (TensorProduct.isBaseChange A (P.X i) k).algHom_ext φ ψ h

theorem map_up (φ : P ⟶ Q) (v) : (((tens f).cx.map φ).f i).hom (up f v) = up f ((φ.f i).hom v) := rfl
theorem d_up (v) : (((tens f).cx.obj P).d i j).hom (up f v) = up f ((P.d i j).hom v) := rfl

theorem up_desc {n} (β : ∀ b, ((tens f).cx.obj P).X (n - b) →ₗ[k] ((tens f).cx.obj Q).X b →ₗ[k] N) :
    ∃ F : ((tens f).cx.obj (P ⊗ Q)).X n →ₗ[k] N, ∀ b v w, F (up f (tm n v w)) = β b (up f v) (up f w) := by
  let _ := f.toAlgebra
  let _ := Module.compHom N f
  have : IsScalarTower A k N := .of_algebraMap_smul fun _ _ => rfl
  have sm (a : A) (x : N) : a • x = f a • x := rfl
  obtain ⟨F, e⟩ := tensorObj_exists_lift (P := P) (Q := Q) (n := n) fun b => .mk₂ A (fun v w => β b (up f v) (up f w)) (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ => by rw [(up f).map_smulₛₗ, map_smul]; rfl) (fun _ _ _ => by simp only [map_add]) fun _ _ _ => by rw [(up f).map_smulₛₗ, map_smul]; rfl
  exact ⟨F.liftBaseChange k, fun b v w => (F.liftBaseChange_one_tmul k _).trans (e b v w)⟩

theorem up_bil {Y : ArtinAllFields.OperatorCalculus.Cx A} {n} (β : P.X i →ₗ[A] Q.X j →ₗ[A] Y.X n) :
    ∃ γ : ((tens f).cx.obj P).X i →ₗ[k] ((tens f).cx.obj Q).X j →ₗ[k] ((tens f).cx.obj Y).X n, ∀ v w, γ (up f v) (up f w) = up f (β v w) := by
  let _ := f.toAlgebra
  let γ := TensorProduct.curry ((TensorProduct.lift β).baseChange k ∘ₗ (TensorProduct.AlgebraTensorModule.distribBaseChange A k (P.X i) (Q.X j)).symm.toLinearMap)
  exact ⟨γ, fun v w => show γ (1 ⊗ₜ v) (1 ⊗ₜ w) = 1 ⊗ₜ β v w by simp [γ]⟩

variable (P Q) in
theorem exists_tensor : ∃ e : (tens f).cx.obj P ⊗ (tens f).cx.obj Q ≅ (tens f).cx.obj (P ⊗ Q),
    ∀ φ ψ, e.hom ≫ (tens f).cx.map (φ ⊗ₘ ψ) = ((tens f).cx.map φ ⊗ₘ (tens f).cx.map ψ) ≫ e.hom := by
  have ext {n} {M : ModuleCat k} {φ ψ : ((tens f).cx.obj P ⊗ (tens f).cx.obj Q).X n ⟶ M}
      (h : ∀ b (v : P.X (n - b)) (w : Q.X b), φ.hom (tm n (up f v) (up f w)) = ψ.hom (tm n (up f v) (up f w))) : φ = ψ := ModuleCat.hom_ext <| tensorObj_ext_tmul fun b =>
    LinearMap.congr_fun₂ (f := (tm n).compr₂ φ.hom) (g := (tm n).compr₂ ψ.hom) (up_ext f fun v => up_ext f (h b v))
  have ex (n) : ∃ e : ((tens f).cx.obj P ⊗ (tens f).cx.obj Q).X n ≅ ((tens f).cx.obj (P ⊗ Q)).X n,
      ∀ a b, a = n - b → ∀ (v : P.X a) (w : Q.X b), e.hom.hom (tm n (up f v) (up f w)) = up f (tm n v w) := by
    choose γ c using fun b => up_bil f (tm (P := P) (Q := Q) (a := n - b) (b := b) n)
    obtain ⟨F, a⟩ := tensorObj_exists_lift γ
    obtain ⟨G, b⟩ := up_desc f (P := P) (Q := Q) (n := n) fun _ => tm n
    refine ⟨⟨ModuleCat.ofHom F, ModuleCat.ofHom G, ext fun _ _ _ => ?_, ModuleCat.hom_ext (up_ext f (tensorObj_map_mem_of_tmul .id (((F ∘ₗ G).eqLocus .id).comap (up f)) fun _ v w => ?_))⟩, ?_⟩
    · change G (F _) = _; rw [a, c, b]; rfl
    · change F (G (up f (tm n v w))) = _; rw [b, a, c]; rfl
    · rintro _ _ rfl v w; exact (a ..).trans (c ..)
  choose e h using ex
  refine ⟨Hom.isoOfComponents e ?_, fun φ ψ => hom_ext _ _ fun n => ext fun b v w => ?_⟩
  · rintro n _ rfl
    refine ext fun b v w => ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h _ _ _ rfl, d_up, tensorObj_d_tmul (by omega), tensorObj_d_tmul (by omega), d_up, d_up, map_add, map_add, map_zsmul, map_zsmul, h _ _ _ (by omega), h _ _ _ (by omega)]
  · simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, Hom.isoOfComponents_hom_f]
    rw [h _ _ _ rfl, map_up, tensorHom_apply_tmul, tensorHom_apply_tmul, map_up, map_up, h _ _ _ rfl]

theorem shortExact_tens (res : P ⟶ Q) (h : ∀ i, IsSplitEpi (res.f i)) : ((ShortComplex.mk _ _ (kernel.condition res)).map (tens f).cx).ShortExact := by
  have : Epi res := epi_of_epi_f _ fun _ => inferInstance
  have s : (ShortComplex.mk _ _ (kernel.condition res)).ShortExact := .mk' (ShortComplex.exact_kernel res) (inferInstanceAs (Mono (kernel.ι res))) this
  refine shortExact_of_degreewise_shortExact _ fun i => ?_
  have s := s.map_of_exact (eval _ _ i)
  obtain ⟨⟨t, e⟩⟩ := (h i).1
  exact ((ShortComplex.Splitting.ofExactOfSection _ s.exact t e s.mono_f).map (tens f).F).shortExact

theorem homology_zero {Y Z : ArtinAllFields.OperatorCalculus.Cx k} (φ : Y ⟶ Z) (a b) (h : φ.f i = a ≫ Z.d (i - 1) i + Y.d i (i + 1) ≫ b) : homologyMap φ i = 0 := by
  have : cyclesMap φ i = Y.iCycles i ≫ a ≫ Z.toCycles _ _ := by simp [← cancel_mono (Z.iCycles i), h]
  simp [← cancel_epi (Y.homologyπ i), this]

theorem homology_null {φ : P ⟶ Q} (h : ArtinAllFields.OperatorCalculus.Null f φ) (T : ArtinAllFields.OperatorCalculus.Coeff f) (i) : homologyMap (T.cx.map φ) i = 0 := by
  obtain ⟨c, u, a, b, s, t, m⟩ := h i
  obtain rfl : s = 0 := by ext x i; exact i.elim0
  have z := Submodule.smul_induction_on (p := fun g => T.F.map g = 0) m (fun r (z : f r = 0) g _ => by rw [T.smul, z, zero_smul]) (by simp +contextual)
  rw [zero_comp, sub_zero, sub_sub, T.F.map_sub, sub_eq_zero, T.smul, ← eq_inv_smul_iff₀ u.ne_zero, T.F.map_add, T.F.map_comp, T.F.map_comp, smul_add,
    ← Linear.smul_comp, ← Linear.comp_smul] at z
  exact homology_zero _ _ _ z

abbrev flat (Y : ArtinAllFields.OperatorCalculus.Cx k) : ArtinAllFields.OperatorCalculus.Cx k := { X i := Y.homology i, d _ _ := 0 }

theorem exists_flat (Y : ArtinAllFields.OperatorCalculus.Cx k) : ∃ (ι : flat Y ⟶ Y) (r : Y ⟶ flat Y), Htpy (r ≫ ι) (𝟙 _) ∧ ∀ φ i, (ι ≫ φ ≫ r).f i = homologyMap φ i := by
  have inj (M : ModuleCat.{0} k) : Injective M := Module.injective_object_of_injective_module (inj := Module.injective_of_isSemisimpleRing k M)
  choose s hs using fun i => Injective.factors (𝟙 _) (Y.iCycles i)
  choose t ht using fun i => Projective.factors (𝟙 _) (Y.homologyπ i)
  let ι : flat Y ⟶ Y := ⟨fun i => t i ≫ Y.iCycles i, by simp⟩
  let r : Y ⟶ flat Y := ⟨fun i => s i ≫ Y.homologyπ i, fun i j _ => by rw [← Y.toCycles_i, Category.assoc (Y.toCycles i j), reassoc_of% hs j]; simp⟩
  have eq (φ i) : (ι ≫ φ ≫ r).f i = homologyMap φ i := by
    simp only [ι, r, comp_f, Category.assoc, ← cyclesMap_i_assoc, reassoc_of% hs i, ← homologyπ_naturality, reassoc_of% ht i]
  have one : ι ≫ r = 𝟙 _ := hom_ext _ _ fun i => by simpa using eq (𝟙 _) i
  have null : ArtinAllFields.OperatorCalculus.Null (.id k) (𝟙 _ - r ≫ ι) := fun i => by
    have a := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (Y.toCycles_comp_homologyπ (i - 1) i)) (Y.homologyIsCokernel _ _ (by simp))).liftFromProjective_comp
      (s i - s i ≫ Y.homologyπ i ≫ t i) (by simp [ht])
    have b := (ShortComplex.exact_of_f_is_kernel (.mk _ _ (Y.iCycles_d i (i + 1))) (Y.cyclesIsKernel _ _ (by simp))).comp_descToInjective
      (𝟙 _ - s i ≫ Y.iCycles i) (by simp [reassoc_of% hs i])
    obtain ⟨a, ha⟩ : ∃ a, a ≫ Y.toCycles (i - 1) i = s i - s i ≫ Y.homologyπ i ≫ t i := ⟨_, a⟩
    obtain ⟨b, hb⟩ : ∃ b, Y.d i (i + 1) ≫ b = 𝟙 _ - s i ≫ Y.iCycles i := ⟨_, b⟩
    refine ⟨1, isUnit_one, a, b, 0, 0, ?_⟩
    rw [hb, ← Y.toCycles_i, reassoc_of% ha]; simp [ι, r]
  obtain ⟨h⟩ := ArtinAllFields.OperatorCalculus.OperatorSummand.htpy_sq null
  exact ⟨ι, r, ⟨(Homotopy.equivSubZero.symm (.trans (.ofEq (by simp [reassoc_of% one])) h)).symm⟩, eq⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.FibreComplexes
