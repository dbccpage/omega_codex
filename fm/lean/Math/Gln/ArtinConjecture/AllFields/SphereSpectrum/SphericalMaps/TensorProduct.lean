import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.OrientedSpheres
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {X Y Z : Cx p I} {X' Y' Z' : Cx p J} {u : I ⥤ J} {e e' n : ℤ}

theorem zmod_units_smul {M : Type} [AddCommGroup M] (p) [Module (ZMod p) M] (r : ℤˣ) (x : M) : r • x = ((r : ℤ) : ZMod p) • x :=
  (Int.cast_smul_eq_zsmul _ _ _).symm

namespace Cx

theorem d_tmul {i} {m : ℤ} {x : X.M i} (y : Y.M i) (h : x ∈ DifferentialGrading.X m) : d (x ⊗ₜ[ZMod p] y) = d x ⊗ₜ y + m.negOnePow • (x ⊗ₜ[ZMod p] d y) := by
  obtain l | l := lt_or_ge m 0
  · simp [show x = 0 from ((X.isDG i).neg m l).le h]
  lift m to ℕ using l
  rw [Ch.d_tmul (X.isDG i) (Y.isDG i) h, Units.smul_def, Int.coe_negOnePow_natCast]

variable (X Y) in
abbrev tensor : Cx p I where
  M i := X.M i ⊗[ZMod p] Y.M i
  isDG i := (X.isDG i).tensor (Y.isDG i)
  map φ := (TensorProduct.map ((X.map φ).toZModLinearMap p) ((Y.map φ).toZModLinearMap p)).toAddMonoidHom
  isHom {i j} φ := ⟨fun n z m => KunnethModels.X_le (X.isDG i) (Y.isDG i) 
    ((DifferentialGrading.X (n + 0)).comap (TensorProduct.map ((X.map φ).toZModLinearMap p) ((Y.map φ).toZModLinearMap p)).toAddMonoidHom)
    (fun a b e x hx y hy => KunnethModels.tmul_mem ((X.isHom φ).deg hx) ((Y.isHom φ).deg hy) (by omega)) m,
    KunnethModels.ind₂ (X.isDG i) (Y.isDG i) (fun a _ x hx y _ => by simp [d_tmul _ hx, d_tmul _ ((X.isHom φ).deg hx), d_map]) (by simp +contextual)⟩
  map_id j x := by induction x <;> simp_all [Cx.map_id]
  map_comp φ ψ x := by induction x <;> simp_all [Cx.map_comp]

variable (X Y) in
def tensorTens : X.Tens Y (X.tensor Y) :=
  ⟨fun _ => TensorProduct.mk _ _ _, fun _ => TensorProduct.isTensorProduct _ _ _, fun _ _ _ _ _ a b => KunnethModels.tmul_mem a b rfl, fun _ _ _ => d_tmul,
    fun _ _ _ => rfl⟩

@[simp] theorem tensorTens_mul (i x y) : (X.tensorTens Y).mul i x y = x ⊗ₜ y := rfl

namespace Tens

@[simps] def comap (β : X'.Tens Y' Z') (u : I ⥤ J) : (X'.comap u).Tens (Y'.comap u) (Z'.comap u) :=
  ⟨fun _ => β.mul _, fun _ => β.isTensorProduct _, fun _ => β.deg _, fun _ => β.d_mul _, fun _ => β.nat _⟩

variable (β : X.Tens Y Z) (β' : X'.Tens Y' Z')

@[elab_as_elim] theorem ind {i} {P : Z.M i → Prop} (of : ∀ m n, ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, P (β.mul i x y)) (add : ∀ x y, P x → P y → P (x + y)) (z) : P z :=
  (β.isTensorProduct i).inductionOn z
    ((X.isDG i).induct (fun m x a => (Y.isDG i).induct (fun n => of m n x a) (by simp +contextual [add])) (by simp +contextual [add])) add

theorem ext' {M : Type} [AddCommGroup M] {i} (f g : Z.M i → M) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ x y, f (β.mul i x y) = g (β.mul i x y)) : ∀ z, f z = g z := β.ind (fun _ _ _ _ _ _ => h _ _) (by simp +contextual [hf, hg])

theorem exists_map (μ : ∀ i, X.M i →ₗ[ZMod p] Y.M i →ₗ[ZMod p] Z'.M (u.obj i))
    (deg : ∀ i m n, ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, μ i x y ∈ DifferentialGrading.X (m + n + e))
    (comm : ∀ i (m : ℤ), ∀ x ∈ DifferentialGrading.X m, ∀ y, d (μ i x y) = μ i (d x) y + m.negOnePow • μ i x (d y))
    (nat : ∀ {i j} (φ : i ⟶ j) x y, μ j (X.map φ x) (Y.map φ y) = Z'.map (u.map φ) (μ i x y)) :
    ∃ h, IsMap u Z Z' e h ∧ ∀ i x y, h i (β.mul i x y) = μ i x y := by
  obtain ⟨h, k⟩ : ∃ h : ∀ i, Z.M i →ₗ[ZMod p] Z'.M (u.obj i), ∀ i x y, h i (β.mul i x y) = μ i x y := ⟨_, fun i => (β.isTensorProduct i).lift_eq (μ i)⟩
  refine ⟨fun i => h i, ⟨⟨by simp, fun i n z m => ?_, fun φ => β.ext' _ _ (by simp) (by simp) (by simp [β.nat, k, nat])⟩,
    fun i => β.ind (fun m _ x a y _ => by simp [β.d_mul i y a, k, comm i m x a]) (by simp +contextual)⟩, k⟩
  rw [← (Z.isDG i).part_self m]
  refine β.ind (fun a b x hx y hy => ?_) (by simp +contextual [add_mem]) z
  rw [(Z.isDG i).part_apply n (β.deg i hx hy)]
  split_ifs with e
  exacts [by rw [k, ← e]; exact deg i a b x hx y hy, by simp]

theorem exists_swap : ∃ γ : Y.Tens X Z, ∀ i (m n : ℤ), ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, γ.mul i y x = (m * n).negOnePow • β.mul i x y := by
  choose G hG using fun i (n : ℤ) => (X.isDG i).exists_glue fun m => ((m * n).negOnePow : ℤ) • β.mul i
  choose μ hμ using fun i => (Y.isDG i).exists_glue fun n => (G i n).flip
  have k {i m n x y} (a : x ∈ DifferentialGrading.X m) (b : y ∈ DifferentialGrading.X n) : μ i y x = (m * n).negOnePow • β.mul i x y := by
    rw [hμ i n y b, LinearMap.flip_apply, hG i n m x a]; rfl
  refine ⟨⟨μ, fun i => ?_, fun i n m y x b a => ?_, fun i n y x b => ?_, fun {i j} φ => ?_⟩, fun _ _ _ _ a _ b => k a b⟩
  · have e := (β.isTensorProduct i).lift_eq (μ i).flip
    have inv : Involutive ((β.isTensorProduct i).lift (μ i).flip) := fun z =>
      β.ind (fun m n x a y b => by simp [e, k a b, smul_smul]) (by simp +contextual) z
    exact .of_equiv (TensorProduct.comm _ _ _ ≪≫ₗ (β.isTensorProduct i).equiv ≪≫ₗ .ofInvolutive _ inv) fun y x => e x y
  · rw [k a b, add_comm]; exact zsmul_mem (β.deg i a b) _
  · revert x
    refine (X.isDG i).induct (fun m x a => ?_) fun _ _ a b => by simp only [map_add, smul_add, a, b]; abel
    rw [k a b, k a ((Y.isDG i).d_mem b), k ((X.isDG i).d_mem a) b, Units.smul_def, map_zsmul, ← Units.smul_def, β.d_mul i y a, smul_add, add_comm,
      smul_smul, smul_smul, ← Int.negOnePow_sub, ← Int.negOnePow_add]
    congr 3 <;> ring
  · refine (Y.isDG i).induct (fun n y b => (X.isDG i).induct (fun m x a => ?_) (by simp +contextual)) (by simp +contextual)
    simp [k a b, k ((X.isHom φ).deg a) ((Y.isHom φ).deg b), Units.smul_def, β.nat]

theorem exists_tensor {f g} (hf : IsMap u X X' 0 f) (hg : IsMap u Y Y' e g) :
    ∃ h, IsMap u Z Z' e h ∧ ∀ i x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y) :=
  β.exists_map (fun i => (β'.mul _).compl₁₂ (hf.lm i) (hg.lm i)) (fun i m n x a y b => by simpa [add_assoc] using β'.deg _ (hf.deg i a) (hg.deg i b))
    (fun i m x a y => by simp [β'.d_mul _ _ (hf.deg i a), hf.comm, hg.comm]) fun φ x y => by simp [β'.nat, hf.nat, hg.nat]

theorem htpy {i} {f : X.M i → X.M i} {g : Y.M i →ₗ[ZMod p] Y.M i} (hf : Htpy (ZMod p) 0 f id) (hg : Htpy (ZMod p) 0 g id) (c : ∀ y, d (g y) = g (d y))
    (h : Z.M i →ₗ[ZMod p] Z.M i) (k : ∀ x y, h (β.mul i x y) = β.mul i (f x) (g y)) {z} (cl : d z = 0) : ∃ w, z = h z + d w := by
  obtain ⟨F, dF, hF⟩ := hf
  obtain ⟨G, -, hG⟩ := hg
  obtain ⟨S, hS⟩ := (X.isDG i).exists_glue fun m => (m.negOnePow : ℤ) • (β.mul i).compl₂ G
  obtain ⟨H, hH⟩ : ∃ H : Z.M i →ₗ[ZMod p] Z.M i, ∀ x y, H (β.mul i x y) = β.mul i (F x) (g y) + S x y :=
    ⟨_, (β.isTensorProduct i).lift_eq ((β.mul i).compl₁₂ F g + S)⟩
  have : h z = d (H z) + H (d z) + z := by
    refine β.ind (fun m _ x a y _ => ?_) (fun _ _ a b => by simp only [map_add, a, b]; abel) z
    have e := congrArg (β.mul i x) (sub_eq_iff_eq_add.1 (hG y))
    simp only [k, sub_eq_iff_eq_add.1 (hF x), id, hH, β.d_mul i _ a, β.d_mul i _ (dF a), map_add, Units.smul_def, map_zsmul, hS m x a,
      hS _ _ ((X.isDG i).d_mem a), LinearMap.smul_apply, LinearMap.compl₂_apply, LinearMap.add_apply, c, e, zero_add, Int.negOnePow_succ, Int.negOnePow_sub]
    obtain s | s := Int.units_eq_one_or m.negOnePow <;> rw [s] <;> simp <;> abel
  exact ⟨-H z, by simp [this, cl]⟩

theorem qis [Fact p.Prime] {f g h} (hf : IsMap u X X' 0 f) (hg : IsMap u Y Y' e g) (hh : IsMap u Z Z' e h) {i}
    (k : ∀ x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y)) (qf : IsQuasiIsomorphism (f i)) (qg : IsQuasiIsomorphism (g i)) : IsQuasiIsomorphism (h i) := by
  obtain ⟨F, cF, lF, rF⟩ := (IsQuasiIsomorphism.isEquiv (X.isDG i) (X'.isDG _) (hf.isHom i) qf).inv
  obtain ⟨G, cG, lG, rG⟩ := (IsQuasiIsomorphism.isEquiv (Y.isDG i) (Y'.isDG _) (hg.isHom i) qg).inv
  obtain ⟨H, hH⟩ : ∃ H : _ →ₗ[ZMod p] Z.M i, ∀ x y, H (β'.mul _ x y) = β.mul i (F x) (G y) := ⟨_, (β'.isTensorProduct _).lift_eq ((β.mul i).compl₁₂ F G)⟩
  have c : ∀ z, d (H z) = H (d z) :=
    β'.ind (fun m _ x a y _ => by simp [hH, β'.d_mul _ y a, β.d_mul i _ (cF.deg a), cF.comm, cG.comm]) (by simp +contextual)
  refine ⟨fun z y a b => ?_, fun z a => ?_⟩
  · obtain ⟨w, e⟩ := β.htpy (g := G ∘ₗ hg.lm i) lF lG (cG.comp (hg.isHom i)).comm (H ∘ₗ hh.lm i) (by simp [k, hH]) a
    exact ⟨H y + w, by rw [map_add, c, b]; exact e.symm⟩
  · obtain ⟨w, e⟩ := β'.htpy (g := hg.lm i ∘ₗ G) rF rG ((hg.isHom i).comp cG).comm (hh.lm i ∘ₗ H) (by simp [k, hH]) a
    exact ⟨H z, -w, by rw [c, a, map_zero], by rw [map_neg]; exact eq_add_neg_of_add_eq e.symm⟩

def swap : Y.Tens X Z := β.exists_swap.choose

theorem swap_mul {i m n x y} (a : x ∈ DifferentialGrading.X m) (b : y ∈ DifferentialGrading.X n) : β.swap.mul i y x = (m * n).negOnePow • β.mul i x y :=
  β.exists_swap.choose_spec i m n x a y b

theorem mul_swap {i m n x y} (a : x ∈ DifferentialGrading.X m) (b : y ∈ DifferentialGrading.X n) : β.mul i x y = (m * n).negOnePow • β.swap.mul i y x := by
  simp [β.swap_mul a b, smul_smul]

variable [StableData p] [Stable p] {a : Lift X} {b : Lift Y} {a' : Lift X'} {b' : Lift Y'}

theorem tens_swap : tens β.swap b a = tens β a b := ((Stable.tens I I).comm β β.swap a b fun _ _ _ _ a _ b => β.mul_swap a b).eq.symm

theorem tens_comap : (tens β' a' b').comap u = tens (β'.comap u) (a'.comap u) (b'.comap u) :=
  StableData.Lift.comap_eq ((Stable.tens I J).map _ β' (a'.sph_comap u) (b'.sph_comap u) (.comap _ _) fun _ _ _ => rfl)

theorem exists_sph {f g} (hf : Sph u a a' 0 f) (hg : Sph u b b' e g) :
    ∃ h, Sph u (tens β a b) (tens β' a' b') e h ∧ ∀ i x y, h i (β.mul i x y) = β'.mul _ (f i x) (g i y) :=
  let ⟨h, m, k⟩ := β.exists_tensor β' hf.isMap hg.isMap; ⟨h, (Stable.tens I J).map β β' hf hg m k, k⟩

theorem exists_sph₂ {f g} (hf : Sph u a a' e f) (hg : Sph u b b' e' g) (s : e + e' = n := by omega) :
    ∃ h, Sph u (tens β a b) (tens β' a' b') n h ∧ ∀ i (m : ℤ), ∀ y ∈ DifferentialGrading.X m, ∀ x, h i (β.mul i x y) = (e * m).negOnePow • β'.mul _ (f i x) (g i y) := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty ((X'.comap u).Tens Y W) := ⟨_, ⟨tensorTens _ _⟩⟩
  obtain ⟨h, sh, eh⟩ := β.swap.exists_sph γ.swap (sph_id b) (sph_comap_iff.2 hf)
  obtain ⟨k, sk, ek⟩ := γ.exists_sph β' (a'.sph_comap u) hg
  rw [tens_swap, tens_swap] at sh
  dsimp only [Functor.id_obj] at eh
  refine ⟨_, sk.pre sh s, fun i m y hy => (X.isDG i).induct (fun l x hx => ?_) (by simp +contextual [sh.isMap.add, sk.isMap.add, hf.isMap.add])⟩
  rw [β.mul_swap hx hy, zmod_units_smul p, sh.isMap.map_smul, eh, γ.swap_mul (hf.isMap.deg i hx) hy, ← zmod_units_smul, smul_smul, zmod_units_smul p,
    sk.isMap.map_smul, ← zmod_units_smul, ← ek, add_mul, Int.negOnePow_add, ← mul_assoc, Int.units_mul_self, one_mul]

end Tens
end Cx

section
variable
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {B : J → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, Module (ZMod p) (B j)]
  {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]
  (μ : ∀ j, A j →ₗ[ZMod p] B j →ₗ[ZMod p] C j) (t : ∀ j, IsTensorProduct (μ j))

def Dg.tens (X : Dg A) (Y : Dg B) (Z : Dg C) (nat : ∀ {i j} (φ : i ⟶ j) a b, Z.map φ (μ i a b) = μ j (X.map φ a) (Y.map φ b)) :
    (X.cx p).Tens (Y.cx p) (Z.cx p) :=
  ⟨μ, t, fun j m n x y a b => by obtain rfl | rfl := Dg.mem_complex_degree_iff.1 a <;> obtain rfl | rfl := Dg.mem_complex_degree_iff.1 b <;> simp [Dg.mem_complex_degree_iff], by simp, nat⟩

variable (X : MeanDiagram p A) (Y : MeanDiagram p B) (Z : MeanDiagram p C)

def MeanDiagram.tensorTens [Fact p.Prime] : X.cx.Tens Y.cx (X.tensor Y).cx := Dg.tens _ (fun _ => TensorProduct.isTensorProduct _ _ _) _ _ _ fun _ _ _ => rfl

variable [StableData p] [Stable p]

theorem MeanDiagram.tens_lift (β : X.cx.Tens Y.cx Z.cx) (m : ∀ j, IsMean₂ (A := A j) (B := B j) (C := C j) p fun a b => β.mul j a b) : tens β X.lift Y.lift = Z.lift :=
  ((Stable.witt J J).tens β X.means Y.means Z.means fun j v w => (m j v w).symm).eq

theorem MeanDiagram.tensor_lift [Fact p.Prime] : tens (X.tensorTens Y) X.lift Y.lift = (X.tensor Y).lift := X.tens_lift Y _ _ fun _ => IsMean₂.tmul
end

end ArtinAllFields.SphereSpectrum
