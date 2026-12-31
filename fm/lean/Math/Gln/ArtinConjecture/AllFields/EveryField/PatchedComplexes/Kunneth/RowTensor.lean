import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowPresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open CategoryTheory MonoidalCategory Ch Function
variable {R L N : Type} [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup N] [Module R N] {Y Q : ArtinAllFields.OperatorCalculus.Cx R} {s : Set ℤ} {a i j n n' : ℤ}

variable (Y Q) in
abbrev bi := (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj Y).obj Q

variable (Y Q) in
abbrev tensorComplex₂ : ArtinAllFields.OperatorCalculus.Cx R := MonoidalCategoryStruct.tensorObj Y Q

variable (Y Q i j n) in
def tm : Y.X i →ₗ[R] Q.X j →ₗ[R] (tensorComplex₂ Y Q).X n := TensorProduct.curry (totOf (𝟭 _) (bi Y Q) i j n).hom

theorem tensorComplex_d_tmul (h : i + j = n) (r : n + 1 = n') (x y) : ((tensorComplex₂ Y Q).d n n').hom (tm Y Q i j n x y) =
    tm Y Q (i + 1) j n' ((Y.d _ _).hom x) y + i.negOnePow • tm Y Q i (j + 1) n' x ((Q.d _ _).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (totOf_d (Φ := 𝟭 _) (V := bi Y Q) h rfl rfl r)) (x ⊗ₜ[R] y)

theorem tensorComplex_map_tmul (F : Y ⟶ Y) (G : Q ⟶ Q) (x y) : ((F ⊗ₘ G).f n).hom (tm Y Q i j n x y) = tm Y Q i j n ((F.f i).hom x) ((G.f j).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (totOf_map (Φ := 𝟭 _) (V := bi Y Q) (V' := bi Y Q) (a := i) (b := j) (n := n)
    ((((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).map F).app Q ≫
      (((curriedTensor (ModuleCat.{0} R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj Y).map G))) (x ⊗ₜ[R] y)

theorem tensorComplex_ext_tmul {f g : (tensorComplex₂ Y Q).X n →ₗ[R] N} (h : ∀ i j, i + j = n → ∀ x y, f (tm Y Q i j n x y) = g (tm Y Q i j n x y)) : f = g :=
  congrArg ModuleCat.Hom.hom (tot_ext (Φ := 𝟭 _) (V := bi Y Q) (n := n) (M := .of R N) (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g)
    fun i j e => ModuleCat.hom_ext (TensorProduct.ext' (h i j e)))

theorem tensorComplex_exists_lift (n) (f : ∀ i j, Y.X i →ₗ[R] Q.X j →ₗ[R] N) : ∃ F : (tensorComplex₂ Y Q).X n →ₗ[R] N, ∀ i j, i + j = n → ∀ x y, F (tm Y Q i j n x y) = f i j x y :=
  ⟨(totDesc (𝟭 _) (V := bi Y Q) (M := .of R N) n fun i j => ModuleCat.ofHom (TensorProduct.lift (f i j))).hom, fun _ _ e x y =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (totOf_desc (Φ := 𝟭 _) (V := bi Y Q) (M := .of R N) e fun i j => ModuleCat.ofHom (TensorProduct.lift (f i j)))) (x ⊗ₜ[R] y)⟩

variable [DifferentialGrading L] [DifferentialGrading N] (h : IsDifferentialGraded R L) (k : IsDifferentialGraded R N)

include h k in
theorem d_tmul' {x : L} (m : x ∈ DifferentialGrading.X i) (y : N) : d (x ⊗ₜ[R] y) = d x ⊗ₜ y + (i.negOnePow : ℤ) • (x ⊗ₜ[R] d y) := by
  obtain l | l := lt_or_ge i 0
  · simp [show x = 0 from (h.neg i l).le m]
  lift i to ℕ using l
  rw [d_tmul h k m, Int.coe_negOnePow_natCast]

theorem tensor_ind {z : L ⊗[R] N} (m : z ∈ DifferentialGrading.X n) (P : L ⊗[R] N → Prop) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (of : ∀ i, ∀ x ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X (n - i), P (x ⊗ₜ y)) : P z := by
  refine AddSubgroup.closure_induction'' (p := fun z _ => P z) ?_ ?_ zero (fun x y _ _ => add x y) m <;> rintro _ ⟨i, x, a, y, b, rfl⟩
  · exact of i x a y b
  · rw [← TensorProduct.neg_tmul]; exact of i _ (neg_mem a) y b

@[elab_as_elim] theorem Gen.left {P : L ⊗[R] N → Prop} {z : L ⊗[R] N} (g : Gen s 0 a n z) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (of : ∀ i j, i + j = n → ∀ x, Gen s 0 a i x → ∀ y, P (x ⊗ₜ k.val j y)) : P z := by
  by_cases m : a ∈ s
  swap; rwa [g.2 m]
  refine tensor_ind g.1 P zero add fun i x hx y hy => ?_
  obtain ⟨j, y, e, rfl⟩ := ExactFreeChains.exists_val k hy
  exact of (a - i) j (by omega) x ⟨by simpa, (absurd m ·)⟩ y

@[elab_as_elim] theorem Gen.right {P : N ⊗[R] L → Prop} {z : N ⊗[R] L} (g : Gen s 0 a n z) (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (of : ∀ i j, j + i = n → ∀ x, Gen s 0 a i x → ∀ y, P (k.val j y ⊗ₜ x)) : P z := by
  by_cases m : a ∈ s
  swap; rwa [g.2 m]
  refine tensor_ind g.1 P zero add fun i y hy x hx => ?_
  obtain ⟨j, y, e, rfl⟩ := ExactFreeChains.exists_val k hy
  exact of (n - j) j (by omega) x ⟨by rwa [show a - (n - j) - 0 = a - n - 0 - i by omega], (absurd m ·)⟩ y

theorem Gen.tmul {x : L} (g : Gen s 0 a i x) (e : i + j = n) (y) : Gen s 0 a n (x ⊗ₜ[R] k.val j y) :=
  ⟨KunnethModels.tmul_mem g.1 (k.val_mem y) (by omega), fun m => by simp [g.2 m]⟩

theorem Gen.tmul' {x : L} (g : Gen s 0 a i x) (e : j + i = n) (y) : Gen s 0 a n (k.val j y ⊗ₜ[R] x) :=
  ⟨KunnethModels.tmul_mem (k.val_mem y) g.1 (by omega), fun m => by simp [g.2 m]⟩

variable {M M' : ℤ → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, DifferentialGrading (M a)] {δ : ∀ a, M a →ₗ[R] M (a + 1)}

theorem Pres.left (P : Pres s δ 0 Y) {δ' : ∀ a, M a ⊗[R] N →ₗ[R] M (a + 1) ⊗[R] N} (e : ∀ a x y, δ' a (x ⊗ₜ y) = δ a x ⊗ₜ y) :
    ∃ P' : Pres (M := fun a => M a ⊗[R] N) s δ' 0 (tensorComplex₂ Y k.cx), ∀ (f : ∀ a, M a →ₗ[R] M a) F (g : N →ₗ[R] N), P.Lies P (fun a => f a) F → IsHom 0 g →
      P'.Lies P' (fun a => TensorProduct.map (f a) g) (F ⊗ₘ k.toHom k g) := by
  have (a n : ℤ) : ∃ t : M a ⊗[R] N →ₗ[R] (tensorComplex₂ Y k.cx).X n, ∀ {i j}, i + j = n → ∀ x y, t (x ⊗ₜ k.val j y) = tm Y _ i j n (P.of a i x) y := by
    obtain ⟨t, e⟩ := exists_val_map k fun j => (tm Y k.cx (n - j) j n ∘ₗ P.of a (n - j)).flip
    exact ⟨TensorProduct.lift t.flip, fun {i j} q x y => by obtain rfl := eq_sub_of_add_eq q; exact LinearMap.congr_fun (e j y) x⟩
  choose t ht using this
  refine ⟨⟨t, fun a => (P.dg a).tensor k, fun a n z m => ?_, fun a m => TensorProduct.ext' (by simp [e, P.next a m]), ?_, ?_, fun n W _ _ f => ?_⟩,
    fun f F g l hg a n z m => ?_⟩
  · exact tensor_ind m (δ' a · ∈ DifferentialGrading.X (n + 0)) (by simp) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
      fun i x u y v => e a x y ▸ KunnethModels.tmul_mem (P.deg a u) v (by omega)
  · refine fun {a n n' z} m r => Gen.left k m (by simp) (fun x y u v => by simp only [map_add, u, v, smul_add]; abel) fun i j q x g y => ?_
    rw [ht a n q, tensorComplex_d_tmul q r, P.d_of g rfl, e, d_tmul' (P.dg a) k g.1, ← k.val_d rfl]
    simp only [map_add, Units.smul_def, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, ht _ n' (show i + 1 + j = n' by omega),
      ht _ n' (show i + (j + 1) = n' by omega), smul_add, add_assoc, smul_smul, sub_zero, Int.negOnePow_sub, Units.val_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul]
  · refine fun {n W _ _ f g} h => tensorComplex_ext_tmul fun i j q x y => LinearMap.congr_fun
      (P.ext (f := f ∘ₗ (tm Y _ i j n).flip y) (g := g ∘ₗ (tm Y _ i j n).flip y) fun a x m => ?_) x
    have := h a _ (m.tmul k q y)
    rwa [ht a n q] at this
  · choose F hF using fun i j => P.desc i fun a => (TensorProduct.curry (f a)).compl₂ (k.val j)
    obtain ⟨G, hG⟩ := tensorComplex_exists_lift n F
    exact ⟨G, fun {a z} m => Gen.left k m (by simp) (fun x y u v => by simp only [map_add, u, v]) fun i j q x g y => by rw [ht a n q, hG i j q, hF i j g]; rfl⟩
  · change Gen s 0 a n (TensorProduct.map (f a) g z) ∧ ((F ⊗ₘ k.toHom k g).f n).hom (t a n z) = t a n (TensorProduct.map (f a) g z)
    refine Gen.left k m (by simp only [map_zero]; exact ⟨.zero, trivial⟩) (fun x y u v => by simp only [map_add, u.2, v.2]; exact ⟨u.1.add v.1, trivial⟩)
      fun i j q x m y => ?_
    rw [TensorProduct.map_tmul, ← k.val_toHom k hg, ht a n q, ht a n q, tensorComplex_map_tmul, (l m).2]
    exact ⟨(l m).1.tmul k q _, rfl⟩

theorem Pres.right (P : Pres s δ 0 Y) {δ' : ∀ a, N ⊗[R] M a →ₗ[R] N ⊗[R] M (a + 1)} (e : ∀ a y x, δ' a (y ⊗ₜ x) = y ⊗ₜ δ a x) :
    ∃ P' : Pres (M := fun a => N ⊗[R] M a) s δ' 0 (tensorComplex₂ k.cx Y), ∀ (f : ∀ a, M a →ₗ[R] M a) F (g : N →ₗ[R] N), P.Lies P (fun a => f a) F → IsHom 0 g →
      P'.Lies P' (fun a => TensorProduct.map g (f a)) (k.toHom k g ⊗ₘ F) := by
  have (a n : ℤ) : ∃ t : N ⊗[R] M a →ₗ[R] (tensorComplex₂ k.cx Y).X n, ∀ {i j}, j + i = n → ∀ x y,
      t (k.val j y ⊗ₜ x) = ((j * a).negOnePow : ℤ) • tm _ Y j i n y (P.of a i x) := by
    obtain ⟨t, e⟩ := exists_val_map k fun j => ((j * a).negOnePow : ℤ) • (tm k.cx Y j (n - j) n).compl₂ (P.of a (n - j))
    exact ⟨TensorProduct.lift t, fun {i j} q x y => by obtain rfl := eq_sub_of_add_eq' q; exact LinearMap.congr_fun (e j y) x⟩
  choose t ht using this
  refine ⟨⟨t, fun a => k.tensor (P.dg a), fun a n z m => ?_, fun a m => TensorProduct.ext' (by simp [e, P.next a m]), ?_, ?_, fun n W _ _ f => ?_⟩,
    fun f F g l hg a n z m => ?_⟩
  · exact tensor_ind m (δ' a · ∈ DifferentialGrading.X (n + 0)) (by simp) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
      fun i x u y v => e a x y ▸ KunnethModels.tmul_mem u (P.deg a v) (by omega)
  · refine fun {a n n' z} m r => Gen.right k m (by simp) (fun x y u v => by simp only [map_add, u, v, smul_add]; abel) fun i j q x g y => ?_
    rw [ht a n q, map_zsmul, tensorComplex_d_tmul q r, P.d_of g rfl, e, d_tmul' k (P.dg a) (k.val_mem y), ← k.val_d rfl]
    simp only [map_add, Units.smul_def, map_zsmul, ht _ n' (show j + 1 + i = n' by omega), ht _ n' (show j + (i + 1) = n' by omega), mul_add, add_mul, mul_one,
      one_mul, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul]
    obtain u | u := Int.units_eq_one_or a.negOnePow <;> simp only [u, Units.val_one, Units.val_neg] <;> module
  · refine fun {n W _ _ f g} h => tensorComplex_ext_tmul fun j i q y x => LinearMap.congr_fun (P.ext (f := f ∘ₗ tm _ Y j i n y) (g := g ∘ₗ tm _ Y j i n y) fun a x m => ?_) x
    have := h a _ (m.tmul' k q y)
    rw [ht a n q, map_zsmul, map_zsmul] at this
    exact (smul_left_cancel_iff (j * a).negOnePow).1 this
  · choose F hF using fun j i => P.desc i fun a => ((j * a).negOnePow : ℤ) • (TensorProduct.curry (f a) ∘ₗ k.val j).flip
    obtain ⟨G, hG⟩ := tensorComplex_exists_lift n fun j i => (F j i).flip
    refine ⟨G, fun {a z} m => Gen.right k m (by simp) (fun x y u v => by simp only [map_add, u, v]) fun i j q x g y => ?_⟩
    rw [ht a n q, map_zsmul, hG j i q, LinearMap.flip_apply, hF j i g, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, Int.units_coe_mul_self, one_smul]; rfl
  · change Gen s 0 a n (TensorProduct.map g (f a) z) ∧ ((k.toHom k g ⊗ₘ F).f n).hom (t a n z) = t a n (TensorProduct.map g (f a) z)
    refine Gen.right k m (by simp only [map_zero]; exact ⟨.zero, trivial⟩) (fun x y u v => by simp only [map_add, u.2, v.2]; exact ⟨u.1.add v.1, trivial⟩)
      fun i j q x m y => ?_
    rw [TensorProduct.map_tmul, ← k.val_toHom k hg, ht a n q, ht a n q, map_zsmul, tensorComplex_map_tmul, (l m).2]
    exact ⟨(l m).1.tmul' k q _, rfl⟩

theorem Gen.one {x : L} (g : Gen {0} 0 a n x) : x = 0 ∨ a = 0 ∧ ∃ y, h.val n y = x :=
  (em' (a = 0)).imp g.2 fun e => ⟨e, ⟨x, show x ∈ DifferentialGrading.X (-n) by simpa [e] using g.1⟩, rfl⟩

def presentationOfComplex {δ : ℤ → L →ₗ[R] L} (z : ∀ a, δ a = 0) : Pres (M := fun _ => L) {0} δ 0 h.cx where
  of _ := pr h
  dg _ := h
  deg a _ _ _ := by simp [z a]
  next a _ := z a
  d_of g r := by
    obtain rfl | ⟨rfl, y, rfl⟩ := g.one h
    · simp
    · simp [z, ← h.val_d r]
  ext {n _ _ _ _ _} e := LinearMap.ext fun y => by simpa using e 0 (h.val n y) ⟨by simpa using h.val_mem y, by simp⟩
  desc n _ _ _ f := ⟨f 0 ∘ₗ h.val n, fun g => by obtain rfl | ⟨rfl, y, rfl⟩ := g.one h <;> simp⟩

theorem lies_presentationOfComplex {δ δ'} (z : ∀ a : ℤ, δ a = 0) (z' : ∀ a : ℤ, δ' a = 0) {f : L →ₗ[R] N} (hf : IsHom 0 f) :
    (presentationOfComplex h (δ := δ) z).Lies (presentationOfComplex k (δ := δ') z') (fun _ => f) (h.toHom k f) := fun a n x g =>
  ⟨g.map f hf.deg (by simp), by obtain rfl | ⟨rfl, y, rfl⟩ := g.one h <;> simp [presentationOfComplex, ← h.val_toHom k hf]⟩

theorem Gen.val {x : L} (g : Gen s 0 a n x) : ∃ i y, a + i = n ∧ h.val i y = x :=
  let ⟨i, y, e, q⟩ := ExactFreeChains.exists_val h g.1; ⟨i, y, by omega, q⟩

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] (V : CochainComplex 𝒞 ℤ) (dg : ∀ a, IsDifferentialGraded R (M a)) (hom : ∀ a, IsHom 0 (δ a))
include hom

theorem exists_presTot (e : ∀ a, (dg a).cx ≅ Φ.obj (V.X a)) (c : ∀ a, (e a).hom ≫ Φ.map (V.d a (a + 1)) = IsDifferentialGraded.toHom _ _ (δ a) ≫ (e _).hom) :
    ∃ P : Pres .univ δ 0 ((tot Φ).obj V), ∀ {a i n}, a + i = n → ∀ y, P.of a n ((dg a).val i y) = (totOf Φ V a i n).hom (((e a).hom.f i).hom y) := by
  choose t ht using fun a n => exists_val_map (dg a) fun i => (totOf Φ V a i n).hom ∘ₗ ((e a).hom.f i).hom
  simp only [LinearMap.comp_apply] at ht
  refine ⟨⟨t, dg, fun a => (hom a).deg, by simp, fun {a n n' x} g r => ?_, fun {n W _ _ f g} h => ?_, fun n W _ _ f => ?_⟩, fun _ => ht _ _ _⟩
  · obtain ⟨i, y, q, rfl⟩ := g.val (dg a)
    rw [← (dg a).val_d rfl, ← (dg a).val_toHom (dg _) (hom a), ht, ht, ht]
    have : (e a).hom.f i ≫ totOf Φ V a i n ≫ ((tot Φ).obj V).d n n' = (IsDifferentialGraded.toHom _ _ (δ a) ≫ (e _).hom).f i ≫ totOf Φ V _ i n' +
        a.negOnePow • (dg a).cx.d i (i + 1) ≫ (e a).hom.f _ ≫ totOf Φ V a _ n' := by
      rw [totOf_d q rfl rfl r, ← c]; simp
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom this) y
  · refine congrArg ModuleCat.Hom.hom (tot_ext (Φ := Φ) (V := V) (n := n) (M := .of R W) (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g) fun a i q =>
      (cancel_epi ((e a).hom.f i)).1 (ModuleCat.hom_ext (LinearMap.ext fun y => ?_)))
    have := h a ((dg a).val i y) ⟨by simpa [← q] using (dg a).val_mem y, by simp⟩
    rwa [ht] at this
  · let G (a i) : (Φ.obj (V.X a)).X i ⟶ .of R W := (e a).inv.f i ≫ ModuleCat.ofHom (f a ∘ₗ (dg a).val i)
    refine ⟨(totDesc Φ n G).hom, fun {a x} g => ?_⟩
    obtain ⟨i, y, q, rfl⟩ := g.val (dg a)
    rw [ht]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (totOf_desc q G)) _).trans (congrArg (fun u : (dg a).cx ⟶ _ => f a ((dg a).val i ((u.f i).hom y))) (e a).hom_inv_id)

include dg in
theorem exists_pres (dd : ∀ a x, δ _ (δ a x) = 0) : ∃ Z, Nonempty (Pres .univ δ 0 Z) := by
  let V : CochainComplex (ArtinAllFields.OperatorCalculus.Cx R) ℤ := .of (fun a => (dg a).cx) (fun a => IsDifferentialGraded.toHom _ _ (δ a)) fun a => by
    rw [← IsDifferentialGraded.toHom_comp _ _ _ (hom _) (hom _), show δ _ ∘ₗ δ a = 0 from LinearMap.ext (dd a), IsDifferentialGraded.toHom_zero]
  exact ⟨_, (exists_presTot (𝟭 _) V dg hom (fun _ => .refl _) fun a =>
    (Category.id_comp _).trans ((CochainComplex.of_d (fun a => (dg a).cx) (fun a => IsDifferentialGraded.toHom _ _ (δ a)) a).trans (Category.comp_id _).symm)).nonempty⟩

end ArtinAllFields.EF.Sh.PatchedKunneth.Row
