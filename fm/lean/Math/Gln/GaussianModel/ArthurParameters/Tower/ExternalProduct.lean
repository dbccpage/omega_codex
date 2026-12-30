import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Kunneth

namespace ArthurParameters.Tower

open CategoryTheory RamanujanBound Variety TensorProduct Function

noncomputable section

variable {k : Type} [Field k] {X Y X' Y' : Variety k} (𝒜 : X.Alg) (𝔅 : Y.Alg) {𝒜' : X'.Alg} {𝔅' : Y'.Alg}

variable (X) in
abbrev selfAlg : X.Alg where
  B := X.A
  deg := X.deg
  algebraMap_mem h := h

@[elab_as_elim] theorem map₂_induction {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] {S : Submodule k A} {T : Submodule k B}
    {C : A ⊗[k] B → Prop} {x} (h : x ∈ Submodule.map₂ (TensorProduct.mk k _ _) S T) (tmul : ∀ a ∈ S, ∀ b ∈ T, C (a ⊗ₜ b)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  obtain ⟨y, rfl⟩ := (range_mapIncl S T).ge h
  exact y.inductionOn (fun a b => tmul _ a.2 _ b.2) fun _ _ a b => by rw [map_add]; exact add _ _ a b

theorem box_graded : let deg (g : (X.prod Y).G) := Submodule.map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) (𝒜.deg g.1) (𝔅.deg g.2)
    SetLike.GradedMonoid deg ∧ DirectSum.IsInternal deg := by
  obtain ⟨p, hp⟩ : ∃ p : X.G → 𝒜.B →ₗ[k] 𝒜.B, ∀ {h m}, m ∈ 𝒜.deg h → ∀ g, p g m = if h = g then m else 0 := ⟨𝒜.mod.proj, 𝒜.mod.proj_eq_ite⟩
  obtain ⟨r, hr⟩ : ∃ p : Y.G → 𝔅.B →ₗ[k] 𝔅.B, ∀ {h m}, m ∈ 𝔅.deg h → ∀ g, p g m = if h = g then m else 0 := ⟨𝔅.mod.proj, 𝔅.mod.proj_eq_ite⟩
  refine ⟨{ one_mem := Submodule.apply_mem_map₂ _ (SetLike.one_mem_graded 𝒜.deg) (SetLike.one_mem_graded 𝔅.deg), mul_mem := fun g h x y hx hy => ?_ },
    isInternal_of_proj ?_ fun g => ⟨(map (p g.1) (r g.2)).toAddMonoidHom, fun h x hx => ?_⟩⟩
  · refine map₂_induction hx (fun a ha b hb => map₂_induction hy (fun c hc d hd => ?_) (by simp +contextual [mul_add, add_mem]))
      (by simp +contextual [add_mul, add_mem])
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) (SetLike.mul_mem_graded ha hc) (SetLike.mul_mem_graded hb hd)
  · refine iSup_prod.trans ?_
    simp only [← Submodule.map₂_iSup_right, ← Submodule.map₂_iSup_left]
    rw [(DirectSum.Decomposition.isInternal 𝒜.deg).submodule_iSup_eq_top, (DirectSum.Decomposition.isInternal 𝔅.deg).submodule_iSup_eq_top, map₂_mk_top_top_eq_top]
  · refine map₂_induction hx (fun a ha b hb => ?_) fun x y a b => by rw [map_add, a, b, ite_add_zero]
    have : h = g ↔ h.1 = g.1 ∧ h.2 = g.2 := Prod.ext_iff
    simp only [LinearMap.toAddMonoidHom_coe, map_tmul, hp ha, hr hb, this]
    by_cases h.1 = g.1 <;> by_cases h.2 = g.2 <;> simp [*]

def box : (X.prod Y).Alg :=
  letI f := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k X.A 𝒜.B) (IsScalarTower.toAlgHom k Y.A 𝔅.B)
  letI alg : Algebra (X.prod Y).A (𝒜.B ⊗[k] 𝔅.B) := f.toRingHom.toAlgebra' fun a x => by
    induction a using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add, add_mul, a, b, mul_add]
    | tmul a b => induction x using TensorProduct.inductionOn <;> simp_all [f, mul_add, add_mul, Algebra.commutes]
  { B := 𝒜.B ⊗[k] 𝔅.B
    algebra := alg
    tower := @IsScalarTower.of_algebraMap_eq k (X.prod Y).A _ _ _ _ _ alg _ fun c => (f.commutes c).symm
    deg g := .map₂ (TensorProduct.mk k _ _) (𝒜.deg g.1) (𝔅.deg g.2)
    graded := { (box_graded 𝒜 𝔅).1, (box_graded 𝒜 𝔅).2.chooseDecomposition with }
    algebraMap_mem {g _} h := prod_induction (C := fun a => f a ∈ Submodule.map₂ (TensorProduct.mk k _ _) (𝒜.deg g.1) (𝔅.deg g.2)) h
      (fun _ a _ b => Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) (𝒜.algebraMap_mem a) (𝔅.algebraMap_mem b)) fun _ _ a b => by rw [map_add]; exact add_mem a b }

def inl : 𝒜.B →ₐ[k] (box 𝒜 𝔅).B := Algebra.TensorProduct.includeLeft

def inr : 𝔅.B →ₐ[k] (box 𝒜 𝔅).B := Algebra.TensorProduct.includeRight

variable {𝒜 𝔅}

theorem inl_mul_inr (x y) : inl 𝒜 𝔅 x * inr 𝒜 𝔅 y = x ⊗ₜ[k] y := (Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (congrArg₂ _ (mul_one x) (one_mul y))

theorem inl_commute (x y) : Commute (inl 𝒜 𝔅 x) (inr 𝒜 𝔅 y) := Commute.tmul (R := k) (.one_right x) (.one_left y)

theorem inl_mem {g x} (h : x ∈ 𝒜.deg g) : inl 𝒜 𝔅 x ∈ (box 𝒜 𝔅).deg (g, 0) := Submodule.apply_mem_map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) h (SetLike.one_mem_graded 𝔅.deg)

theorem inr_mem {g y} (h : y ∈ 𝔅.deg g) : inr 𝒜 𝔅 y ∈ (box 𝒜 𝔅).deg (0, g) := Submodule.apply_mem_map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) (SetLike.one_mem_graded 𝒜.deg) h

theorem box_mem {g : (X.prod Y).G} {x y} (h : x ∈ 𝒜.deg g.1) (h' : y ∈ 𝔅.deg g.2) : inl 𝒜 𝔅 x * inr 𝒜 𝔅 y ∈ (box 𝒜 𝔅).deg g :=
  inl_mul_inr x y ▸ Submodule.apply_mem_map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) h h'

theorem algebraMap_fst (a) : algebraMap _ (box 𝒜 𝔅).B ((X.fst Y).ring a) = inl 𝒜 𝔅 (algebraMap _ _ a) := congrArg (algebraMap _ 𝒜.B a ⊗ₜ[k] ·) (algebraMap Y.A 𝔅.B).map_one

theorem algebraMap_snd (a) : algebraMap _ (box 𝒜 𝔅).B ((X.snd Y).ring a) = inr 𝒜 𝔅 (algebraMap _ _ a) := congrArg (· ⊗ₜ[k] algebraMap _ 𝔅.B a) (algebraMap X.A 𝒜.B).map_one

@[elab_as_elim] theorem box_induction {C : (box 𝒜 𝔅).B → Prop} {g z} (h : z ∈ (box 𝒜 𝔅).deg g)
    (mul : ∀ x ∈ 𝒜.deg g.1, ∀ y ∈ 𝔅.deg g.2, C (inl 𝒜 𝔅 x * inr 𝒜 𝔅 y)) (add : ∀ x y, C x → C y → C (x + y)) : C z :=
  map₂_induction (C := C) h (fun x a y b => inl_mul_inr x y ▸ mul x a y b) add

@[elab_as_elim] theorem box_induction' {C : (box 𝒜 𝔅).B → Prop} (mul : ∀ g j, ∀ x ∈ 𝒜.deg g, ∀ y ∈ 𝔅.deg j, C (inl 𝒜 𝔅 x * inr 𝒜 𝔅 y))
    (add : ∀ x y, C x → C y → C (x + y)) (z) : C z := (box 𝒜 𝔅).mod.induction (fun _ _ h => box_induction h (mul _ _) add) add z

theorem box_mul (x x' y y') : inl 𝒜 𝔅 x * inr 𝒜 𝔅 y * (inl 𝒜 𝔅 x' * inr 𝒜 𝔅 y') = inl 𝒜 𝔅 (x * x') * inr 𝒜 𝔅 (y * y') := by
  rw [map_mul, map_mul, (inl_commute x' y).mul_mul_mul_comm]

theorem box_central {z : (box 𝒜 𝔅).B} (h : ∀ x, Commute (inl 𝒜 𝔅 x) z) (h' : ∀ y, Commute (inr 𝒜 𝔅 y) z) : z ∈ Subring.center _ :=
  Subring.mem_center_iff.2 (box_induction' (fun _ _ x _ y _ => (h x).mul_left (h' y)) fun _ _ => Commute.add_left)

def boxMap (f : 𝒜.B →ₐ[k] 𝒜'.B) (g : 𝔅.B →ₐ[k] 𝔅'.B) : (box 𝒜 𝔅).B →+* (box 𝒜' 𝔅').B := (Algebra.TensorProduct.map f g).toRingHom

@[simp] theorem boxMap_inl (f : 𝒜.B →ₐ[k] 𝒜'.B) (g : 𝔅.B →ₐ[k] 𝔅'.B) (x) : boxMap f g (inl 𝒜 𝔅 x) = inl 𝒜' 𝔅' (f x) := congrArg (f x ⊗ₜ[k] ·) (map_one g)

@[simp] theorem boxMap_inr (f : 𝒜.B →ₐ[k] 𝒜'.B) (g : 𝔅.B →ₐ[k] 𝔅'.B) (y) : boxMap f g (inr 𝒜 𝔅 y) = inr 𝒜' 𝔅' (g y) := congrArg (· ⊗ₜ[k] g y) (map_one f)

variable (𝒜 𝔅) in
def isBox : IsBox 𝒜.mod 𝔅.mod (box 𝒜 𝔅).mod where
  equiv := LinearEquiv.refl k (𝒜.B ⊗[k] 𝔅.B)
  smul_left a x y := (inl_mul_inr (a • x) y).symm.trans (.trans (by simp only [Algebra.smul_def, algebraMap_fst, map_mul, mul_assoc])
    (congrArg (fun z : (box 𝒜 𝔅).B => (X.fst Y).ring a • z) (inl_mul_inr x y)))
  smul_right a x y := (inl_mul_inr x (a • y)).symm.trans (.trans (by simp only [Algebra.smul_def, algebraMap_snd, map_mul, (inl_commute ..).left_comm])
    (congrArg (fun z : (box 𝒜 𝔅).B => (X.snd Y).ring a • z) (inl_mul_inr x y)))
  mem a b := Submodule.apply_mem_map₂ (TensorProduct.mk k 𝒜.B 𝔅.B) a b

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {M N : GrMod 𝔅.deg (GrMod 𝒜.deg C)}

abbrev plain (M : GrMod 𝒜.deg C) : X.Sheaf C where
  obj := M.obj
  act a b := (M.act a b).comp (algebraMap X.A 𝒜.B).toAddMonoidHom
  act_of_ne hx := M.act_of_ne (𝒜.algebraMap_mem hx)
  act_one := by simp
  act_mul c y hx e := by simp [M.act_mul c _ (𝒜.algebraMap_mem hx) e]

abbrev plainMap {M N : GrMod 𝒜.deg C} (f : M ⟶ N) : plain M ⟶ plain N := ⟨f.app, fun _ _ _ => f.comm ..⟩

def Balanced (N : GrMod 𝔅.deg (GrMod 𝒜.deg C)) : Prop := ∀ (c : k) (j g), (N.act j j (algebraMap k _ c)).app g = (N.obj j).act g g (algebraMap k _ c)

namespace Balanced

variable (h : Balanced M) (h' : Balanced N) (a b : (X.prod Y).G)

include h in
theorem exists_act : ∃ f : (box 𝒜 𝔅).B →+ ((M.obj a.2).obj a.1 ⟶ (M.obj b.2).obj b.1),
    ∀ x y, f (inl 𝒜 𝔅 x * inr 𝒜 𝔅 y) = (M.act a.2 b.2 y).app a.1 ≫ (M.obj b.2).act a.1 b.1 x := by
  suffices ∃ f : 𝒜.B ⊗[k] 𝔅.B →+ _, ∀ x y, f (x ⊗ₜ y) = (M.act a.2 b.2 y).app a.1 ≫ (M.obj b.2).act a.1 b.1 x from
    this.elim fun f h => ⟨f, fun x y => (congrArg f (inl_mul_inr x y)).trans (h x y)⟩
  refine ⟨liftAddHom (R := k) (M := 𝒜.B) (N := 𝔅.B) (.mk' (fun x => .mk' (fun y => (M.act a.2 b.2 y).app a.1 ≫ (M.obj b.2).act a.1 b.1 x) (by simp))
    (by intros; ext; simp)) fun c x y => ?_, fun x y => rfl⟩
  simp only [AddMonoidHom.mk'_apply, Algebra.smul_def]
  rw [Algebra.commutes, ← (M.obj b.2).act_comp (b := a.1) (by simpa using SetLike.algebraMap_mem_graded 𝒜.deg c),
    ← M.act_comp' (b := b.2) (by simpa using SetLike.algebraMap_mem_graded 𝔅.deg c), GrMod.comp_app, h, Category.assoc]

def act := (h.exists_act a b).choose

theorem act_mul (x y) : h.act a b (inl 𝒜 𝔅 x * inr 𝒜 𝔅 y) = (M.act a.2 b.2 y).app a.1 ≫ (M.obj b.2).act a.1 b.1 x := (h.exists_act a b).choose_spec x y

abbrev nest : GrMod (box 𝒜 𝔅).deg C where
  obj a := (M.obj a.2).obj a.1
  act := h.act
  act_of_ne {g a b z} m n := box_induction m (fun x hx y hy => by
    rw [act_mul]
    obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n)
    exacts [by rw [GrMod.act_of_ne _ hx n, Limits.comp_zero], by simp [M.act_of_ne hy n]]) (by simp +contextual)
  act_one a := by simpa using h.act_mul a a 1 1
  act_mul {g a b z} c w m e := box_induction m (fun x hx y hy => box_induction' (fun _ _ x' _ y' _ => by
    rw [box_mul, act_mul, act_mul, act_mul, M.act_mul _ _ hy (congrArg Prod.snd e), GrMod.act_mul _ _ _ hx (congrArg Prod.fst e)]
    simp) (by simp +contextual [add_mul]) w) (by simp +contextual [mul_add])

theorem act_inl (g g' j x) : h.act (g, j) (g', j) (inl 𝒜 𝔅 x) = (M.obj j).act g g' x := by simpa using h.act_mul (g, j) (g', j) x 1

theorem act_inr (g j j' y) : h.act (g, j) (g, j') (inr 𝒜 𝔅 y) = (M.act j j' y).app g := by simpa using h.act_mul (g, j) (g, j') 1 y

abbrev nestMap (f : M ⟶ N) : h.nest ⟶ h'.nest where
  app a := (f.app a.2).app a.1
  comm a b := box_induction' (fun _ _ x _ y _ => by
    simp only [act_mul, Category.assoc, GrMod.Hom.comm]; rw [← GrMod.comp_app_assoc, f.comm, GrMod.comp_app_assoc]) (by simp +contextual)

include h in
theorem map (U : C ⥤ D) [U.Additive] : Balanced (M.map (GrMod.mapCoefficientsFunctor 𝒜.deg U)) := fun c j g => U.congr_map (h c j g)

def mapIso (U : C ⥤ D) [U.Additive] : h.nest.map U ≅ (h.map U).nest := GrMod.isoMk (fun _ => .refl _) fun a b z => by
  refine (Category.comp_id _).trans (.trans ?_ (Category.id_comp _).symm)
  change U.map (h.act a b z) = (h.map U).act a b z
  exact box_induction' (fun _ _ x _ y _ => by rw [act_mul, act_mul, U.map_comp]; rfl) (fun _ _ a b => by rw [map_add, map_add, U.map_add, a, b]) z

end Balanced

end

end ArthurParameters.Tower
