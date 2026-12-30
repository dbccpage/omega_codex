import Gln.GaussianModel.AllRanks.Heights.Matrix
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace Grand.Auto
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω Ω' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {β : Type*} {P : Class Ω}

instance : DistribMulAction (Auto Ω) Ω.M where
  smul a m := a.1 (fun _ => m) ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero a := congrFun (map_zero a.1) ()
  smul_add a m m' := congrFun (map_add a.1 (fun _ => m) fun _ => m') ()

theorem apply_eq (a : Auto Ω) (x : Unit → Ω.M) : a.1 x = a • x := rfl

theorem app_smul (a : Auto Ω) {ι κ : Type} (f : Mat ι κ) (x : ι → Ω.M) : f.app (a • x) = a • f.app x :=
  funext (f.app_natural (DistribSMul.toAddMonoidHom _ a) x)

def each (a : Auto Ω) (ι : Type) [Finite ι] : Ω.Map ι ι :=
  ((Lin.Map.ofMat (.pull (·, ()))).comp ((a.1.right ι).comp (.ofMat (.pull Prod.fst)))).copy (a • ·) fun _ => by
    simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Lin.Map.right_apply]; rfl

@[simp] theorem each_apply (a : Auto Ω) (x) : each a ι x = a • x := rfl

theorem each_mem {a : Auto Ω} (h : P a.1.graph) : P.HasMap (each a ι) := by
  convert (Class.HasMap.ofMat (.pull (·, ()))).comp ((Class.HasMap.right (α := ι) h).comp (.ofMat (.pull Prod.fst)))
  ext; simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Lin.Map.right_apply]; rfl

instance : MulAction (Auto Ω) (Ω.Sub ι) where
  smul a := (each a ι).image
  one_smul X := by ext; exact Lin.Map.mem_image.trans (by simp)
  mul_smul a b X := Lin.Map.image_comp (each b ι) (each a ι) X

variable (a b : Auto Ω) (X Y : Ω.Sub ι)

theorem smul_def : a • X = (each a ι).image X := rfl

theorem smul_unit (X : Ω.Sub Unit) : a • X = a.1.image X := rfl

@[simp] theorem mem_smul {a : Auto Ω} {X : Ω.Sub ι} {x} : x ∈ a • X ↔ a⁻¹ • x ∈ X := by simp [smul_def, smul_eq_iff_eq_inv_smul]

@[simp] theorem rel_smul {a : Auto Ω} {R : Ω.Sub (ι ⊕ κ)} {x y} : (a • R).Rel x y ↔ R.Rel (a⁻¹ • x) (a⁻¹ • y) := by
  simp only [Lin.Sub.Rel, mem_smul]; congr!; ext (_ | _) <;> rfl

protected theorem smul_inf : a • (X ⊓ Y) = a • X ⊓ a • Y := by ext; simp

protected theorem smul_comap (f : Mat κ ι) : a • X.comap f = (a • X).comap f := by ext; simp [app_smul]

protected theorem smul_map (f : Mat ι κ) : a • X.map f = (a • X).map f := by ext; simp [smul_def, app_smul]

def toHom : Hom Ω Ω := .mk' (a • ·) (Auto.smul_inf a) (fun f X => Auto.smul_map a X f) fun f X => Auto.smul_comap a X f

protected theorem smul_sup : a • (X ⊔ Y) = a • X ⊔ a • Y := (toHom a).map_sup X Y

@[simp] protected theorem smul_top : a • (⊤ : Ω.Sub ι) = ⊤ := (toHom a).map_top

@[simp] protected theorem smul_bot : a • (⊥ : Ω.Sub ι) = ⊥ := (toHom a).map_bot

protected theorem smul_pow (Q : Ω.Sub Unit) : a • Q.pow ι = (a • Q).pow ι := (toHom a).map_pow Q

protected theorem smul_prod (Y : Ω.Sub κ) : a • X.prod Y = (a • X).prod (a • Y) := (toHom a).map_prod X Y

theorem smul_finsetInf (s : Finset β) (X : β → Ω.Sub ι) : a • s.inf X = s.inf (a • X ·) := (toHom a).map_finsetInf s X

theorem smul_finsetSup (s : Finset β) (X : β → Ω.Sub ι) : a • s.sup X = s.sup (a • X ·) := (toHom a).map_finsetSup s X

theorem smul_relComp (S : Ω.Sub (κ ⊕ μ)) (R : Ω.Sub (ι ⊕ κ)) : a • S.relComp R = (a • S).relComp (a • R) := (toHom a).map_relComp

@[gcongr] protected theorem smul_mono {X Y : Ω.Sub ι} (h : X ≤ Y) : a • X ≤ a • Y := (toHom a).mono h

theorem smul_graph : a • b.1.graph = (a * b * a⁻¹).1.graph := rel_ext fun x y => by
  simp only [rel_smul, Lin.Map.rel_graph, apply_eq, mul_smul, eq_inv_smul_iff]

theorem smul_mem {a : Auto Ω} {X : Ω.Sub ι} (h : P a.1.graph) (x : P X) : P (a • X) := (each_mem h).image x

theorem map_smul (σ : PHom P Ω') {a : Auto Ω} {X : Ω.Sub ι} (h : P a.1.graph) (x : P X) : σ (a • X) = map σ a • σ X := by
  have e {Ω : Lin} (a : Auto Ω) : each a ι = (Lin.Map.ofMat (.pull (·, ()))).comp ((a.1.right ι).comp (.ofMat (.pull Prod.fst))) := by
    ext; simp only [Lin.Map.comp_apply, Lin.Map.ofMat_apply, Mat.pull_app, Lin.Map.right_apply]; rfl
  have r := Class.HasMap.right (α := ι) h
  rw [smul_def, σ.map_image (each_mem h) x, smul_def, e, e, σ.onMap_comp (.ofMat _) (r.comp (.ofMat _)), σ.onMap_comp r (.ofMat _),
    σ.onMap_right h, val_map σ h, σ.onMap_ofMat, σ.onMap_ofMat]

theorem hom_smul (σ : Hom Ω Ω') : σ (a • X) = hom σ a • σ X := by
  rw [show hom σ a = map (σ.toPHom ⊤) a from Units.ext (val_map (σ.toPHom ⊤) trivial).symm]
  exact map_smul (σ.toPHom ⊤) trivial trivial

section Ranked
variable [Ranked Ω]

@[simp] theorem rk_smul : rk (a • X) = rk X := Lin.Map.rk_image_eq _ _ (MulAction.injective a)

def toEmb : Emb Ω Ω := ⟨toHom a, fun X => rk_smul a X⟩

@[simp] theorem toEmb_apply : toEmb a X = a • X := rfl

@[simp] theorem excess_smul₂ : exc (a • X) (a • Y) = exc X Y := (toEmb a).excess_hom_eq X Y

instance : IsIsometricSMul (Auto Ω) (Ω.Sub ι) := ⟨fun a => (toEmb a).isometry⟩

theorem dist_inv_smul : dist (a⁻¹ • X) Y = dist (a • Y) X := by rw [← dist_smul a, smul_inv_smul, dist_comm]

theorem dist_mul_smul (Z : Ω.Sub ι) : dist ((a * b) • X) Z ≤ dist (b • X) Y + dist (a • Y) Z := by
  grw [dist_triangle _ (a • Y), mul_smul, dist_smul]

end Ranked

variable [Tensor Ω] {a X}

theorem smul_of_indep (i : Indep a.1.graph X) : a • X = X := by
  refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun v m => ?_) (by simp)
  obtain ⟨w, t, e⟩ := mem_map.1 ((tens_map i.symm .fst).le (a := _) (show (fun p => v p.1) ∈ _ by simpa))
  simp only [mem_tens, Lin.Map.mem_graph] at t
  replace e (k) : (fun _ => v k) = fun u => w (k, .inl u) := funext fun u => by simpa using (congrFun e (k, u)).symm
  refine Lin.Map.mem_preimage.2 (show (fun k => a.1 (fun _ => v k) ()) ∈ X from ?_)
  simpa only [e, t.2] using t.1 (.inr ())

theorem smul_of_off {S : Set Site} (o : On Sᶜ a.1.graph) (x : On S X) : a • X = X := smul_of_indep (On.indep_compl x o).symm

theorem smul_of_on {S : Set Site} (o : On S a.1.graph) (x : On Sᶜ X) : a • X = X := smul_of_indep (On.indep_compl o x)

end Grand.Auto
