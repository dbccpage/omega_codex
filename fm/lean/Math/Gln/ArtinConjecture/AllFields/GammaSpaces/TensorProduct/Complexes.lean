import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.DerivedCategory
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
open CategoryTheory TensorProduct
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.LiftTensorProduct
open Ch ArtinAllFields.SphereSpectrum SphericalLifts

section
variable {R M N M' N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  [AddCommGroup M'] [Module R M'] [DifferentialGrading M'] [AddCommGroup N'] [Module R N'] [DifferentialGrading N'] (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N)

omit [DifferentialGrading M] [DifferentialGrading N] in theorem zl (k : ℤ) (x : M) (y : N) : (k • x) ⊗ₜ[R] y = k • x ⊗ₜ[R] y := map_zsmul ((mk R M N).flip y) k x
omit [DifferentialGrading M] [DifferentialGrading N] in theorem zr (k : ℤ) (x : M) (y : N) : x ⊗ₜ[R] (k • y) = k • x ⊗ₜ[R] y := map_zsmul (mk R M N x) k y

def sgn : M →ₗ[R] M := (hM.exists_glue fun n => (-1 : ℤ) ^ n.toNat • LinearMap.id).choose
theorem sgn_eq {n : ℕ} {x : M} (h : x ∈ DifferentialGrading.X n) : sgn hM x = (-1 : ℤ) ^ n • x :=
  (hM.exists_glue fun n => (-1 : ℤ) ^ n.toNat • LinearMap.id).choose_spec _ x h

include hM
theorem d_cases {n : ℕ} {x : M} (h : x ∈ DifferentialGrading.X n) : d x = 0 ∨ ∃ k : ℕ, n = k + 1 ∧ d x ∈ DifferentialGrading.X k := by
  have := hM.d_mem h
  cases n
  · rw [hM.neg _ (by simp)] at this; exact .inl this
  · exact .inr ⟨_, rfl, by simpa using this⟩

theorem sgn_d {n : ℕ} {x : M} (h : x ∈ DifferentialGrading.X n) : sgn hM (d x) = -((-1 : ℤ) ^ n • d x) := by
  obtain e | ⟨k, rfl, e⟩ := d_cases hM h
  · simp [e]
  · simp [sgn_eq hM e, pow_succ]

include hN
theorem deg_of {e : ℤ} (F : M ⊗[R] N →ₗ[R] M') (h : ∀ m n : ℕ, ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, F (x ⊗ₜ y) ∈ DifferentialGrading.X (m + n + e)) : Deg e F :=
  fun n _ hz => KunnethModels.X_le hM hN ((DifferentialGrading.X (n + e)).comap F.toAddMonoidHom) (by rintro i j rfl; exact h i j) hz

theorem isHom_map (hM' : IsDifferentialGraded R M') (hN' : IsDifferentialGraded R N') {e} {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hf : IsHom 0 f) (hg : IsHom e g) : IsHom e (map f g) :=
  ⟨deg_of hM hN _ fun m n x a y b => KunnethModels.tmul_mem (hf.deg a) (hg.deg b) (by omega),
    KunnethModels.ind₂ hM hN (fun m n x a y b => by
      rw [map_tmul, d_tmul hM hN a, d_tmul hM' hN' (n := m) (hf.deg a), map_add, map_zsmul, map_tmul, map_tmul, hf.comm, hg.comm])
      fun _ _ a b => by simp only [map_add, a, b]⟩

theorem htpy_eq (hN' : IsDifferentialGraded R N') {f g h : N →ₗ[R] N'} (e : ∀ y, f y - g y = d (h y) + h (d y)) (z : M ⊗[R] N) :
    map .id f z - map .id g z = d (map (sgn hM) h z) + map (sgn hM) h (d z) := by
  revert z
  refine KunnethModels.ind₂ hM hN (fun m n x a y _ => ?_) fun _ _ a b => by simp only [map_add]; rw [add_sub_add_comm, a, b]; abel
  simp only [map_tmul, LinearMap.id_apply, ← tmul_sub, e, sgn_eq hM a, zl, map_zsmul, d_tmul hM hN a, d_tmul hM hN' a, map_add, sgn_d hM a, neg_tmul, tmul_add]
  rcases neg_one_pow_eq_or ℤ m with s | s <;> rw [s] <;> module

theorem exists_swap : ∃ F : M ⊗[R] N →ₗ[R] N ⊗[R] M, ∀ {m n : ℕ} {x y}, x ∈ DifferentialGrading.X m → y ∈ DifferentialGrading.X n → F (x ⊗ₜ y) = (-1 : ℤ) ^ (m * n) • y ⊗ₜ[R] x := by
  choose G hG using fun m : ℤ => hN.exists_glue fun n => (mk R N M) ∘ₗ ((-1 : ℤ) ^ (m.toNat * n.toNat) • LinearMap.id)
  obtain ⟨F, hF⟩ := hM.exists_glue fun m => (G m).flip
  exact ⟨lift F, fun a b => by rw [lift.tmul, hF _ _ a, LinearMap.flip_apply, hG _ _ _ b, ← zl]; rfl⟩
end

variable {p : ℕ} {I : Type} [SmallCategory I] {X Y Z X' Y' : Cx p I} {e : ℤ}

variable (X Y) in
abbrev auxComplex : Cx p I where
  M i := X.M i ⊗[ZMod p] Y.M i
  isDG i := (X.isDG i).tensor (Y.isDG i)
  map φ := (map ((X.map φ).toZModLinearMap p) ((Y.map φ).toZModLinearMap p)).toAddMonoidHom
  isHom φ := isHom_map (X.isDG _) (Y.isDG _) (X.isDG _) (Y.isDG _) (X.isHom φ) (Y.isHom φ)
  map_id j x := by induction x <;> simp_all [Cx.map_id]
  map_comp φ ψ x := by induction x <;> simp_all [Cx.map_comp]

abbrev IsChainMapOverId (X Y : Cx p I) (e : ℤ) (f : ∀ i, X.M i → Y.M i) : Prop := IsMap (𝟭 I) X Y e f

theorem mp_id (X : Cx p I) : IsChainMapOverId X X 0 fun _ x => x := (IsDiagramQuasiIso.id X).1

theorem ext_hom {e'} {f g : ∀ i, (auxComplex X Y).M i → Z.M i} (hf : IsChainMapOverId _ _ e f) (hg : IsChainMapOverId _ _ e' g)
    (h : ∀ i (m n : ℕ), ∀ x ∈ DifferentialGrading.X m, ∀ y ∈ DifferentialGrading.X n, f i (x ⊗ₜ y) = g i (x ⊗ₜ y)) (i) : ∀ z, f i z = g i z :=
  KunnethModels.ind₂ (X.isDG i) (Y.isDG i) (h i) fun x y a b => (hf.add i x y).trans ((congrArg₂ (· + ·) a b).trans (hg.add i x y).symm)

theorem ext_tmul {e'} {f g : ∀ i, (auxComplex X Y).M i → Z.M i} (hf : IsChainMapOverId _ _ e f) (hg : IsChainMapOverId _ _ e' g)
    (h : ∀ i x y, f i (x ⊗ₜ y) = g i (x ⊗ₜ y)) : ∀ i z, f i z = g i z := ext_hom hf hg fun i _ _ x _ y _ => h i x y

theorem isNat_of (F : ∀ i, X.M i ⊗[ZMod p] Y.M i →ₗ[ZMod p] Z.M i) (h : ∀ i, Deg e (F i))
    (nat : ∀ {i j} (φ : i ⟶ j) {m n : ℕ} {x y}, x ∈ DifferentialGrading.X m → y ∈ DifferentialGrading.X n → F j (X.map φ x ⊗ₜ Y.map φ y) = Z.map φ (F i (x ⊗ₜ y))) :
    IsNat (𝟭 I) (auxComplex X Y) Z e fun i => F i :=
  ⟨fun i => map_add (F i), h, fun {i j} φ => KunnethModels.ind₂ (Q := fun z => F j ((auxComplex X Y).map φ z) = Z.map φ (F i z)) (X.isDG i) (Y.isDG i)
    (fun _ _ _ a _ b => nat φ a b) fun _ _ a b => by simp only [map_add, a, b]⟩

theorem mp_of (F : ∀ i, X.M i ⊗[ZMod p] Y.M i →ₗ[ZMod p] Z.M i) (h : ∀ i, IsHom e (F i))
    (nat : ∀ {i j} (φ : i ⟶ j) {m n : ℕ} {x y}, x ∈ DifferentialGrading.X m → y ∈ DifferentialGrading.X n → F j (X.map φ x ⊗ₜ Y.map φ y) = Z.map φ (F i (x ⊗ₜ y))) :
    IsChainMapOverId (auxComplex X Y) Z e fun i => F i := ⟨isNat_of F (fun i => (h i).deg) nat, fun i => (h i).comm⟩

theorem quasiIso_of_bijective {f : ∀ i, X.M i → Y.M i} (h : IsChainMapOverId X Y e f) {i} (b : Function.Bijective (f i)) : IsQuasiIsomorphism (f i) := by
  refine ⟨fun x y _ k => ?_, fun y k => ?_⟩ <;> obtain ⟨y, rfl⟩ := b.2 y
  · exact ⟨y, b.1 ((h.comm i y).symm.trans k)⟩
  · exact ⟨y, 0, b.1 (((h.comm i y).symm.trans k).trans (map_zero (lm h.1 i)).symm), by simp⟩

variable {f : ∀ i, X.M i → X'.M i} {g g' : ∀ i, Y.M i → Y'.M i}

def tensorComplexMap (hf : IsNat (𝟭 I) X X' 0 f) (hg : IsNat (𝟭 I) Y Y' e g) (i) : (auxComplex X Y).M i → (auxComplex X' Y').M i := map (lm hf i) (lm hg i)

@[simp] theorem tensorComplexMap_tmul (hf : IsNat (𝟭 I) X X' 0 f) (hg : IsNat (𝟭 I) Y Y' e g) (i x y) : tensorComplexMap hf hg i (x ⊗ₜ y) = f i x ⊗ₜ g i y := rfl

theorem isNat_tensorMap (hf : IsNat (𝟭 I) X X' 0 f) (hg : IsNat (𝟭 I) Y Y' e g) : IsNat (𝟭 I) (auxComplex X Y) (auxComplex X' Y') e (tensorComplexMap hf hg) :=
  isNat_of (Z := auxComplex X' Y') (fun i => map (lm hf i) (lm hg i))
    (fun i => deg_of (X.isDG i) (Y.isDG i) _ fun m n x a y b => KunnethModels.tmul_mem (hf.deg i a) (hg.deg i b) (by omega))
    fun φ _ _ x y _ _ => congrArg₂ (· ⊗ₜ[ZMod p] ·) (hf.nat φ x) (hg.nat φ y)

theorem mp_tensorMap (hf : IsChainMapOverId X X' 0 f) (hg : IsChainMapOverId Y Y' e g) : IsChainMapOverId (auxComplex X Y) (auxComplex X' Y') e (tensorComplexMap hf.1 hg.1) :=
  ⟨isNat_tensorMap _ _, fun i => (isHom_map (X.isDG i) (Y.isDG i) (X'.isDG i) (Y'.isDG i) (SphericalLifts.isHom hf i) (SphericalLifts.isHom hg i)).comm⟩

theorem null_tensorMap_sub (X : Cx p I) (hg : IsChainMapOverId Y Y' e g) (hg' : IsChainMapOverId Y Y' e g') : (Null (𝟭 I) Y Y' e fun i x => g' i x - g i x) →
    Null (𝟭 I) (auxComplex X Y) (auxComplex X Y') e fun i z => tensorComplexMap (mp_id X).1 hg'.1 i z - tensorComplexMap (mp_id X).1 hg.1 i z := by
  rintro ⟨h, hh, k⟩
  refine ⟨_, isNat_of (Z := auxComplex X Y') (fun i => map (sgn (X.isDG i)) (lm hh i))
    (fun i => deg_of (X.isDG i) (Y.isDG i) _ fun m n x a y b => KunnethModels.tmul_mem (i := m) ?_ (hh.deg i b) (by omega))
    fun φ m _ x y a _ => congrArg₂ (· ⊗ₜ[ZMod p] ·) ?_ (hh.nat φ y),
    fun i => htpy_eq (X.isDG i) (Y.isDG i) (Y'.isDG i) (f := lm hg'.1 i) (g := lm hg.1 i) (k i)⟩
  · rw [sgn_eq _ a]; exact zsmul_mem a _
  · change sgn _ (X.map φ x) = X.map φ (sgn _ x)
    rw [sgn_eq _ a, sgn_eq _ (n := m) ((X.isHom φ).deg a), map_zsmul]

theorem fills_tensorMap (X : Cx p I) (hg : IsChainMapOverId Y Y' 0 g) (h : Fills Y Y' g g') :
    Fills (auxComplex X Y) (auxComplex X Y') (tensorComplexMap (mp_id X).1 hg.1) (tensorComplexMap (mp_id X).1 h.1) := by
  refine ⟨isNat_tensorMap _ _, fun i n z hz => ?_⟩
  let a := (map (.id (M := X.M i)) (lm h.1 i)).toAddMonoidHom
  refine KunnethModels.X_le (X.isDG i) (Y.isDG i) ((d.comp a).eqLocus (a.comp d + (n.negOnePow : ℤ) • (map .id (lm hg.1 i)).toAddMonoidHom)) ?_ hz
  rintro m n rfl x u y v
  change d (x ⊗ₜ g' i y) = a (d (x ⊗ₜ y)) + ((m + n : ℤ).negOnePow : ℤ) • x ⊗ₜ[ZMod p] g i y
  rw [d_tmul (X.isDG i) (Y.isDG i) u, d_tmul (X.isDG i) (Y'.isDG i) u, h.d_eq i n y v, map_add, map_zsmul, Int.negOnePow_add, Units.smul_def,
    Units.val_mul, Int.coe_negOnePow_natCast m, tmul_add, zr, smul_add, mul_smul, add_assoc]
  rfl

section
variable (X Y)
def tensorSwapLinear (i) : X.M i ⊗[ZMod p] Y.M i →ₗ[ZMod p] Y.M i ⊗[ZMod p] X.M i := (exists_swap (X.isDG i) (Y.isDG i)).choose
abbrev swp (i) : (auxComplex X Y).M i → (auxComplex Y X).M i := tensorSwapLinear X Y i
end

theorem tensorSwapLinear_tmul {i} {m n : ℕ} {x y} (a : x ∈ DifferentialGrading.X m) (b : y ∈ DifferentialGrading.X n) : tensorSwapLinear X Y i (x ⊗ₜ y) = (-1 : ℤ) ^ (m * n) • y ⊗ₜ[ZMod p] x :=
  (exists_swap (X.isDG i) (Y.isDG i)).choose_spec a b

theorem mp_tensorSwap : IsChainMapOverId (auxComplex X Y) (auxComplex Y X) 0 (swp X Y) := by
  refine mp_of (Z := auxComplex Y X) (tensorSwapLinear X Y) (fun i => ⟨deg_of (X.isDG i) (Y.isDG i) _ fun m n x a y b => ?_,
    KunnethModels.ind₂ (X.isDG i) (Y.isDG i) (fun m n x a y b => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩) fun φ m n x y a b => ?_
  · rw [tensorSwapLinear_tmul a b]; exact zsmul_mem (KunnethModels.tmul_mem b a (by omega)) _
  · rw [tensorSwapLinear_tmul a b, map_zsmul, d_tmul (X.isDG i) (Y.isDG i) a, d_tmul (Y.isDG i) (X.isDG i) b, map_add, map_zsmul, smul_add, add_comm]
    congr 1
    · obtain e | ⟨k, rfl, e⟩ := d_cases (X.isDG i) a
      · simp [e]
      · rw [tensorSwapLinear_tmul e b, smul_smul, ← pow_add, show (k + 1) * n + n = k * n + 2 * n by ring, pow_add]; simp
    · obtain e | ⟨k, rfl, e⟩ := d_cases (Y.isDG i) b
      · simp [e]
      · rw [tensorSwapLinear_tmul a e, smul_smul, ← pow_add, mul_add_one, add_comm]
  · rw [tensorSwapLinear_tmul a b, tensorSwapLinear_tmul (m := m) (n := n) ((X.isHom φ).deg a) ((Y.isHom φ).deg b), map_zsmul]; rfl

theorem tensor_swap_swap : ∀ i z, swp Y X i (swp X Y i z) = z := ext_hom (isMap_comp mp_tensorSwap mp_tensorSwap rfl) (mp_id (auxComplex X Y)) fun i m n x a y b => by
  rw [swp, swp, tensorSwapLinear_tmul a b, map_zsmul, tensorSwapLinear_tmul b a, smul_smul, mul_comm n, ← mul_pow]; simp

theorem quasiIso_tensorSwap (i) : IsQuasiIsomorphism (swp X Y i) := quasiIso_of_bijective mp_tensorSwap (Function.bijective_iff_has_inverse.2 ⟨swp Y X i, tensor_swap_swap i, tensor_swap_swap i⟩)

theorem tensorMap_tensorSwap (hf : IsChainMapOverId X X' 0 f) (hg : IsChainMapOverId Y Y' 0 g) : ∀ i z, tensorComplexMap hg.1 hf.1 i (swp X Y i z) = swp X' Y' i (tensorComplexMap hf.1 hg.1 i z) :=
  ext_hom (isMap_comp mp_tensorSwap (mp_tensorMap hg hf) rfl) (isMap_comp (mp_tensorMap hf hg) mp_tensorSwap rfl) fun i m n x a y b => by
    rw [swp, tensorSwapLinear_tmul a b]
    exact (map_zsmul (map (lm hg.1 i) (lm hf.1 i)) _ _).trans (tensorSwapLinear_tmul (X := X') (Y := Y') (m := m) (n := n) (hf.deg i a) (hg.deg i b)).symm

theorem quasiIso_tensorComplexMap_right [Fact p.Prime] (X : Cx p I) (hg : IsChainMapOverId Y Y' e g) (q : ∀ i, IsQuasiIsomorphism (g i)) (i) : IsQuasiIsomorphism (tensorComplexMap (mp_id X).1 hg.1 i) := by
  obtain ⟨k, hk, a, b⟩ := (IsQuasiIsomorphism.isEquiv (Y.isDG i) (Y'.isDG i) (SphericalLifts.isHom hg i) (q i)).inv
  have H {Y Y' : Cx p I} (g : Y.M i →ₗ[ZMod p] Y'.M i) (k : Y'.M i →ₗ[ZMod p] Y.M i) :
      Htpy (ZMod p) 0 (k ∘ g) id → Htpy (ZMod p) 0 (map (.id (M := X.M i)) k ∘ map .id g) id := by
    rintro ⟨h, hh, e⟩
    refine ⟨map (sgn (X.isDG i)) h, deg_of (X.isDG i) (Y.isDG i) _ fun m n x a y b =>
      KunnethModels.tmul_mem (i := m) (by rw [sgn_eq _ a]; exact zsmul_mem a _) (hh b) (by omega), fun z => ?_⟩
    rw [← htpy_eq (X.isDG i) (Y.isDG i) (Y.isDG i) (f := k ∘ₗ g) (g := .id) e]
    simp [map_map]
  exact IsEquiv.qis (f := TensorProduct.map (.id (M := X.M i)) (lm hg.1 i)) ⟨isHom_map (X.isDG i) (Y.isDG i) (X.isDG i) (Y'.isDG i) .id (SphericalLifts.isHom hg i), TensorProduct.map .id k,
    isHom_map (X.isDG i) (Y'.isDG i) (X.isDG i) (Y.isDG i) .id hk, H _ _ a, H _ _ b⟩

theorem quasiIso_tensorMap [Fact p.Prime] (hf : IsChainMapOverId X X' 0 f) (hg : IsChainMapOverId Y Y' e g) (qf : ∀ i, IsQuasiIsomorphism (f i)) (qg : ∀ i, IsQuasiIsomorphism (g i)) (i) : IsQuasiIsomorphism (tensorComplexMap hf.1 hg.1 i) := by
  have m := mp_tensorMap (mp_id Y) hf
  have a := quasiIso_comp_of_isMap (isMap_comp mp_tensorSwap m rfl) mp_tensorSwap (quasiIso_comp_of_isMap mp_tensorSwap m quasiIso_tensorSwap (quasiIso_tensorComplexMap_right Y hf qf)) quasiIso_tensorSwap
  have a' (i) : IsQuasiIsomorphism (tensorComplexMap hf.1 (mp_id Y).1 i) :=
    (congrArg IsQuasiIsomorphism (funext fun z => (congrArg _ (tensorMap_tensorSwap hf (mp_id Y) i z)).trans (tensor_swap_swap i _))).mp (a i)
  exact (congrArg IsQuasiIsomorphism (funext (ext_tmul (isMap_comp (mp_tensorMap hf (mp_id Y)) (mp_tensorMap (mp_id X') hg) rfl) (mp_tensorMap hf hg) (fun _ _ _ => rfl) i))).mp
    (quasiIso_comp_of_isMap (mp_tensorMap hf (mp_id Y)) (mp_tensorMap (mp_id X') hg) a' (quasiIso_tensorComplexMap_right X' hg qg) i)

variable (X Y Z) in
def asc (i) : (auxComplex (auxComplex X Y) Z).M i → (auxComplex X (auxComplex Y Z)).M i := TensorProduct.assoc (ZMod p) (X.M i) (Y.M i) (Z.M i)

theorem isHom_assoc {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
    [AddCommGroup P] [Module R P] [DifferentialGrading P] (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (hP : IsDifferentialGraded R P) : IsHom 0 (TensorProduct.assoc R M N P).toLinearMap := by
  refine ⟨deg_of (hM.tensor hN) hP _ fun m l w u z c => ?_, KunnethModels.ind₂ (hM.tensor hN) hP ?_ fun _ _ a b => by simp only [map_add, a, b]⟩
  · rw [add_zero]
    exact deg_of (e := l) hM hN ((TensorProduct.assoc R M N P).toLinearMap ∘ₗ (mk R (M ⊗[R] N) P).flip z)
      (fun m n x a y b => KunnethModels.tmul_mem a (KunnethModels.tmul_mem b c rfl) (by omega)) u
  · rintro _ _ w - z -
    revert w
    refine KunnethModels.ind₂ hM hN (fun m n x a y b => ?_) fun _ _ a b => by simp only [add_tmul, map_add, a, b]
    simp only [LinearEquiv.coe_coe, assoc_tmul, d_tmul (hM.tensor hN) hP (n := m + n) (KunnethModels.tmul_mem a b rfl), d_tmul hM (hN.tensor hP) a,
      d_tmul hM hN a, d_tmul hN hP b, add_tmul, tmul_add, zl, zr, map_add, map_zsmul, pow_add]
    module

theorem mp_asc : IsChainMapOverId _ _ 0 (asc X Y Z) :=
  have h (i) := isHom_assoc (X.isDG i) (Y.isDG i) (Z.isDG i)
  ⟨⟨fun i => map_add (TensorProduct.assoc (ZMod p) (X.M i) (Y.M i) (Z.M i)), fun i => (h i).deg, fun φ w =>
    (map_map_assoc ((X.map φ).toZModLinearMap p) ((Y.map φ).toZModLinearMap p) ((Z.map φ).toZModLinearMap p) w).symm⟩, fun i => (h i).comm⟩

theorem ext_tmul₃ {e'} {W : Cx p I} {f g : ∀ i, (auxComplex (auxComplex X Y) Z).M i → W.M i} (hf : IsChainMapOverId _ _ e f) (hg : IsChainMapOverId _ _ e' g)
    (h : ∀ i x y z, f i ((x ⊗ₜ y) ⊗ₜ z) = g i ((x ⊗ₜ y) ⊗ₜ z)) (i) : ∀ z, f i z = g i z :=
  LinearMap.congr_fun (ext_threefold (g := lm hf.1 i) (h := lm hg.1 i) (h i))

def ofTens (β : X.Tens Y Z) (i) : (auxComplex X Y).M i → Z.M i := lift (β.mul i)

theorem isDiagramQuasiIso_ofTens (β : X.Tens Y Z) : IsDiagramQuasiIso _ _ (ofTens β) := by
  have m : IsChainMapOverId _ _ 0 (ofTens β) := mp_of (fun i => lift (β.mul i)) (fun i => ⟨deg_of (X.isDG i) (Y.isDG i) _ fun m n x a y b => by rw [add_zero]; exact β.deg i a b,
    KunnethModels.ind₂ (X.isDG i) (Y.isDG i) (fun m n x a y b => by
      rw [lift.tmul, β.d_mul i y a, d_tmul (X.isDG i) (Y.isDG i) a, map_add, map_zsmul, Units.smul_def, Int.coe_negOnePow_natCast]; rfl)
      fun _ _ a b => by simp only [map_add, a, b]⟩) fun φ _ _ x y _ _ => (β.nat φ x y).symm
  exact ⟨m, fun i => quasiIso_of_bijective m (β.isTensorProduct i)⟩

end ArtinAllFields.GammaSpaceModel.LiftTensorProduct
