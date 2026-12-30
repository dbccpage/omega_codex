import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped TensorProduct
namespace ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
open Ch Finset
variable {R B B' M N P Q M' N' P' Q' ι J : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] [Fintype ι]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  [AddCommGroup M'] [Module B' M'] [AddCommGroup N'] [Module B' N'] [AddCommGroup P'] [Module B' P'] [AddCommGroup Q'] [Module B' Q']

section
variable (Y : (B →ₗ[R] R) → M →ₗ[R] N) (Z : (B →ₗ[R] R) → P →ₗ[R] Q)

def IsSum (x : M) (a : ι → B) (y : ι → N) : Prop := ∀ ℓ, Y ℓ x = ∑ i, ℓ (a i) • y i

def IsFin : Prop := ∀ x, ∃ (ι : Type) (_ : Fintype ι) (a : ι → B) (y : _), IsSum Y x a y

def IsBox (ℓ : B →ₗ[R] R) (F : M ⊗[R] P →ₗ[R] N ⊗[R] Q) : Prop := ∀ x y (ι : Type) [Fintype ι] (b : ι → B) v, IsSum Z y b v →
  F (x ⊗ₜ y) = ∑ j, Y (ℓ ∘ₗ .mulLeft R (b j)) x ⊗ₜ v j

def boxOp (ℓ : B →ₗ[R] R) := Classical.epsilon (IsBox Y Z ℓ)

def Lifts (φ : B →ₐ[R] B') (u : M →ₛₗ[algebraMap R B'] M') (v : N →ₛₗ[algebraMap R B'] N') (Y : (B →ₗ[R] R) → M →ₗ[R] N) (Y' : M' →ₗ[B'] N') : Prop :=
  ∀ x, ∃ (ι : Type) (_ : Fintype ι) (a : ι → B) (y : _), IsSum Y x a y ∧ Y' (u x) = ∑ i, φ (a i) • v (y i)

variable {Y Z} {x : M} {y : P} {a : ι → B} {s : ι → N} [Fintype J] {b : J → B} {t : J → Q}

theorem IsSum.swap (h : IsSum Y x a s) (k : IsSum Z y b t) (ℓ : B →ₗ[R] R) :
    ∑ i, s i ⊗ₜ[R] Z (ℓ ∘ₗ .mulLeft R (a i)) y = ∑ j, Y (ℓ ∘ₗ .mulLeft R (b j)) x ⊗ₜ t j := by
  simp only [h _, k _, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  rw [sum_comm]; simp [TensorProduct.smul_tmul, mul_comm]

theorem box_right (hY : IsFin Y) (hZ : IsFin Z) (k : IsSum Z y b t) (ℓ x) : boxOp Y Z ℓ (x ⊗ₜ y) = ∑ j, Y (ℓ ∘ₗ .mulLeft R (b j)) x ⊗ₜ t j := by
  choose _ _ a s h using hY
  choose _ _ _ _ k' using hZ
  have sw x y := (h x).swap (k' y) ℓ
  refine Classical.epsilon_spec (p := IsBox Y Z ℓ) ⟨TensorProduct.lift (.mk₂ R (fun x y => ∑ i, s x i ⊗ₜ[R] Z (ℓ ∘ₗ .mulLeft R (a x i)) y) ?_ ?_ ?_ ?_),
    fun x _ _ _ _ _ k => (h x).swap k ℓ⟩ x y _ b t k
  · simp [sw, TensorProduct.add_tmul, sum_add_distrib]
  · simp only [sw]; simp [smul_sum, TensorProduct.smul_tmul]
  · simp [TensorProduct.tmul_add, sum_add_distrib]
  · simp [smul_sum]

theorem box_left (hY : IsFin Y) (hZ : IsFin Z) (h : IsSum Y x a s) (ℓ y) : boxOp Y Z ℓ (x ⊗ₜ y) = ∑ i, s i ⊗ₜ Z (ℓ ∘ₗ .mulLeft R (a i)) y := by
  obtain ⟨_, _, _, _, k⟩ := hZ y
  rw [box_right hY hZ k, h.swap k]

theorem IsSum.box (hY : IsFin Y) (hZ : IsFin Z) (h : IsSum Y x a s) (k : IsSum Z y b t) :
    IsSum (boxOp Y Z) (x ⊗ₜ y) (fun i : ι × J => a i.1 * b i.2) fun i => s i.1 ⊗ₜ t i.2 := fun ℓ => by
  simp [box_left hY hZ h, k _, Fintype.sum_prod_type, TensorProduct.tmul_sum]

theorem box_algHom (hY : IsFin Y) (hZ : IsFin Z) (ℓ : B →ₐ[R] R) : boxOp Y Z ℓ.toLinearMap = TensorProduct.map (Y ℓ.toLinearMap) (Z ℓ.toLinearMap) :=
  TensorProduct.ext' fun x y => by
    obtain ⟨⟨_, _, _, _, h⟩, _, _, _, _, k⟩ := hY x, hZ y
    rw [box_left hY hZ h, TensorProduct.map_tmul, h, TensorProduct.sum_tmul]
    simp [k _, TensorProduct.smul_tmul, smul_sum, mul_smul]

theorem box_nat [Module R M'] [Module R N'] [Module R P'] [Module R Q'] {Y' : (B →ₗ[R] R) → M' →ₗ[R] N'} {Z' : (B →ₗ[R] R) → P' →ₗ[R] Q'} (hY : IsFin Y)
    (hZ : IsFin Z) (hY' : IsFin Y') (hZ' : IsFin Z') {f : M →ₗ[R] M'} {f' : N →ₗ[R] N'} {g : P →ₗ[R] P'} {g' : Q →ₗ[R] Q'} (hf : ∀ ℓ x, Y' ℓ (f x) = f' (Y ℓ x))
    (hg : ∀ ℓ x, Z' ℓ (g x) = g' (Z ℓ x)) (ℓ) : boxOp Y' Z' ℓ ∘ₗ TensorProduct.map f g = TensorProduct.map f' g' ∘ₗ boxOp Y Z ℓ := TensorProduct.ext' fun x y => by
  obtain ⟨_, _, a, s, h⟩ := hY x
  simp [box_left hY hZ h, box_left hY' hZ' (x := f x) (a := a) (s := f' ∘ s) fun ℓ => by simp [hf, h ℓ], hg]

theorem isHom_box [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] [DifferentialGrading Q] (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (hP : IsDifferentialGraded R P) (hQ : IsDifferentialGraded R Q) (hY : IsFin Y) (hZ : IsFin Z)
    (cY : ∀ ℓ, IsHom 0 (Y ℓ)) (cZ : ∀ ℓ, IsHom 0 (Z ℓ)) (ℓ) : IsHom 0 (boxOp Y Z ℓ) := by
  have hom {n x} (m : x ∈ DifferentialGrading.X n) : ∃ (ι : Type) (_ : Fintype ι) (a : ι → B) (y : _), IsSum Y x a y ∧ ∀ i, y i ∈ DifferentialGrading.X n := by
    obtain ⟨ι, _, a, s, h⟩ := hY x
    exact ⟨ι, ‹_›, a, hN.part n ∘ s, fun ℓ => by rw [← hN.part_self ((cY ℓ).deg m), h]; simp, fun _ => hN.part_mem _ _⟩
  refine ⟨fun n z m => KunnethModels.X_le hM hP ((DifferentialGrading.X (n + 0)).comap (boxOp Y Z ℓ).toAddMonoidHom) (fun i j e x mx y my => ?_) m,
    KunnethModels.ind₂ hM hP (fun i j x mx y _ => ?_) fun _ _ a b => by simp [a, b]⟩ <;> obtain ⟨ι, _, a, s, h, ms⟩ := hom mx
  · rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, box_left hY hZ h]
    exact sum_mem fun k _ => KunnethModels.tmul_mem (ms k) ((cZ _).deg my) (by omega)
  · simp [d_tmul hM hP mx, box_left hY hZ h, box_left hY hZ (x := d x) (a := a) (s := d ∘ s) fun ℓ => by simp [← (cY ℓ).comm, h ℓ, hN.d_smul],
      fun k => d_tmul hN hQ (ms k), sum_add_distrib, smul_sum, fun ℓ => (cZ ℓ).comm]

namespace Lifts
variable {φ : B →ₐ[R] B'} {u : M →ₛₗ[algebraMap R B'] M'} {v : N →ₛₗ[algebraMap R B'] N'} {u' : P →ₛₗ[algebraMap R B'] P'} {v' : Q →ₛₗ[algebraMap R B'] Q'}
  {Y' : M' →ₗ[B'] N'}

theorem isFin (h : Lifts φ u v Y Y') : IsFin Y := fun x => let ⟨ι, f, a, y, k⟩ := h x; ⟨ι, f, a, y, k.1⟩

theorem pre (h : Lifts φ u v Y Y') (f : P →ₗ[R] M) (f' : P' →ₗ[B'] M') (e : ∀ x, f' (u' x) = u (f x)) : Lifts φ u' v (Y · ∘ₗ f) (Y' ∘ₗ f') := fun x => by
  rw [LinearMap.comp_apply, e]; exact h (f x)

theorem post (h : Lifts φ u v Y Y') (f : N →ₗ[R] Q) (f' : N' →ₗ[B'] Q') (e : ∀ x, f' (v x) = v' (f x)) : Lifts φ u v' (f ∘ₗ Y ·) (f' ∘ₗ Y') := fun x =>
  let ⟨ι, i, a, y, k, l⟩ := h x; ⟨ι, i, a, f ∘ y, fun ℓ => by simp [k ℓ], by simp [l, e]⟩

theorem smul (h : Lifts φ u v Y Y') (r : R) : Lifts φ u v (r • Y ·) (algebraMap R B' r • Y') :=
  h.post (r • 1) (algebraMap R B' r • 1) fun x => (v.map_smulₛₗ r x).symm

theorem sum {Y : ι → _} {Y' : ι → _} (h : ∀ i, Lifts φ u v (Y i) (Y' i)) : Lifts φ u v (∑ i, Y i ·) (∑ i, Y' i) := fun x => by
  choose I _ a y k l using fun i => h i x
  exact ⟨Σ i, I i, inferInstance, fun i => a i.1 i.2, fun i => y i.1 i.2, fun ℓ => by simp [Fintype.sum_sigma, fun i => k i ℓ], by simp [Fintype.sum_sigma, l]⟩

theorem box (h : Lifts φ u v Y Y') {Z'} (h' : Lifts φ u' v' Z Z') :
    Lifts φ (TensorProduct.map u u') (TensorProduct.map v v') (boxOp Y Z) (TensorProduct.map Y' Z') := fun z => by
  induction z with
  | zero => exact ⟨Empty, inferInstance, 0, 0, by simp [IsSum]⟩
  | tmul x y =>
    obtain ⟨⟨_, _, _, _, k, l⟩, _, _, _, _, k', l'⟩ := h x, h' y
    refine ⟨_, _, _, _, k.box h.isFin h'.isFin k', ?_⟩
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, l, l', TensorProduct.sum_tmul]
    simp only [Fintype.sum_prod_type, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul, map_mul, TensorProduct.map_tmul]
  | add _ _ i j =>
    obtain ⟨⟨I, _, a, y, k, l⟩, I', _, a', y', k', l'⟩ := i, j
    exact ⟨I ⊕ I', inferInstance, Sum.elim a a', Sum.elim y y', fun ℓ => by simp [k ℓ, k' ℓ], by simp [l, l']⟩

end Lifts
end

variable [DifferentialGrading M] [DifferentialGrading M'] [DifferentialGrading P] [DifferentialGrading P'] (φ : B →ₐ[R] B') (ℓ : B →ₗ[R] R) (x₁ : B') (x : J → B') (u : M →ₛₗ[algebraMap R B'] M') (f : J → M →ₗ[R] M)
  (v : P →ₛₗ[algebraMap R B'] P')

structure Good : Prop where
  dg : IsDifferentialGraded R M
  dg' : IsDifferentialGraded B' M'
  down : ∃ dn : M' →+ M, IsHom 0 dn ∧ (∀ r m, dn (algebraMap R B' r • m) = r • dn m) ∧ (∀ j m, dn (x j • m) = f j (dn (x₁ • m))) ∧
    ∀ b m, dn (x₁ • φ b • u m) = ℓ b • m

structure IsExt : Prop where
  dg : IsDifferentialGraded R P
  dg' : IsDifferentialGraded B' P'
  hom : IsHom 0 v
  equiv : ∃ E : B' ⊗[R] P ≃ₗ[B'] P', ∀ y, E (1 ⊗ₜ y) = v y

variable {φ ℓ x₁ x u f v}

@[elab_as_elim] theorem IsExt.ind {T : P' → Prop} (e : IsExt v) {n y} (m : y ∈ DifferentialGrading.X n) (of : ∀ c : B', ∀ y ∈ DifferentialGrading.X n, T (c • v y))
    (add : ∀ a b, T a → T b → T (a + b)) : T y := by
  obtain ⟨E, k⟩ := e.equiv
  have z : T 0 := by simpa using of 0 0 (zero_mem _)
  rw [← e.dg'.part_self m, ← E.apply_symm_apply y]
  induction E.symm y with
  | zero => simpa
  | add _ _ a b => simpa using add _ _ a b
  | tmul c y =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul, k]
    induction y using e.dg.induct with
    | add _ _ a b => simpa using add _ _ a b
    | of i y m => rw [e.dg'.part_apply _ (e.hom.deg m), add_zero]; split_ifs with h; exacts [of c y (h ▸ m), by simpa]

theorem IsExt.exists_down (e : IsExt v) (dn : M' →+ M) (lin : ∀ r m, dn (algebraMap R B' r • m) = r • dn m) :
    ∃ D : M' ⊗[B'] P' →+ M ⊗[R] P, ∀ m y, D (m ⊗ₜ v y) = dn m ⊗ₜ y := by
  obtain ⟨E, k⟩ := e.equiv
  let _ : Module R M' := .compHom _ (algebraMap R B')
  have : IsScalarTower R B' M' := .of_algebraMap_smul fun _ _ => rfl
  exact ⟨(LinearMap.rTensor P (⟨dn.toAddHom, lin⟩ : M' →ₗ[R] M)).toAddMonoidHom.comp
    ((E.symm.lTensor M').trans (TensorProduct.AlgebraTensorModule.cancelBaseChange R B' B' M' P)).toAddMonoidHom, by simp [← k]⟩

theorem Good.left (h : Good φ ℓ x₁ x u f) (e : IsExt v) : Good φ ℓ x₁ x (TensorProduct.map u v) fun j => TensorProduct.map (f j) .id := by
  obtain ⟨dn, hd, lin, nat, ret⟩ := h.down
  obtain ⟨D, k⟩ : ∃ D : M' ⊗[B'] P' →+ M ⊗[R] P, ∀ m y, D (m ⊗ₜ v y) = dn m ⊗ₜ y := e.exists_down dn lin
  have mv (c : B') (m : M') (y : P') : (m ⊗ₜ (c • y) : M' ⊗[B'] P') = (c • m) ⊗ₜ y := by rw [TensorProduct.smul_tmul]
  have ind (F G : M' ⊗[B'] P' →+ M ⊗[R] P) (H : ∀ i j : ℕ, ∀ m ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, F (m ⊗ₜ v y) = G (m ⊗ₜ v y)) (z) : F z = G z := by
    refine KunnethModels.ind₂ h.dg' e.dg' (Q := fun z => F z = G z) (fun i j m a y b => ?_) (fun _ _ a b => by simp [a, b]) z
    refine e.ind b (fun c y b => ?_) fun _ _ a b => by simp [TensorProduct.tmul_add, a, b]
    rw [mv, H i j _ (h.dg'.smul_mem c a) y b]
  let sm := smulAddHom B' (M' ⊗[B'] P')
  refine ⟨.tensor h.dg e.dg, .tensor h.dg' e.dg', D, ⟨fun n z m => ?_, ind (d.comp D) (D.comp d) fun i j m a y b => ?_⟩,
    fun r => ind (D.comp (sm _)) (r • D) ?_,
    fun j => ind (D.comp (sm _)) ((TensorProduct.map (f j) (.id : P →ₗ[R] P)).toAddMonoidHom.comp (D.comp (sm _))) ?_, fun b z => ?_⟩
  · refine KunnethModels.X_le h.dg' e.dg' ((DifferentialGrading.X (n + 0)).comap D) (fun i j s m a y b => ?_) m
    refine e.ind b (fun c y b => ?_) fun _ _ a b => by rw [TensorProduct.tmul_add]; exact add_mem a b
    rw [AddSubgroup.mem_comap, mv, k]
    exact KunnethModels.tmul_mem (hd.deg (h.dg'.smul_mem c a)) b (by omega)
  · simp [k, d_tmul h.dg' e.dg' a, d_tmul h.dg e.dg (n := i) (hd.deg a), e.hom.comm, hd.comm, map_zsmul]
  · simp [sm, TensorProduct.smul_tmul', k, lin]
  · simp [sm, TensorProduct.smul_tmul', k, nat]
  · induction z with
    | zero => simp
    | tmul => simp [TensorProduct.smul_tmul', k, ret]
    | add _ _ a b => simp [a, b]

theorem Good.right (h : Good φ ℓ x₁ x u f) (e : IsExt v) : Good φ ℓ x₁ x (TensorProduct.map v u) fun j => TensorProduct.map .id (f j) := by
  obtain ⟨dn, hd, lin, nat, ret⟩ := h.down
  obtain ⟨D, k⟩ : ∃ D : P' ⊗[B'] M' →+ P ⊗[R] M, ∀ m y, D (v y ⊗ₜ m) = y ⊗ₜ dn m := (e.exists_down dn lin).elim fun D k =>
    ⟨(TensorProduct.comm R M P).toAddMonoidHom.comp (D.comp (TensorProduct.comm B' P' M').toAddMonoidHom), by simp [k]⟩
  have mv (c : B') (m : M') (y : P') : ((c • y) ⊗ₜ m : P' ⊗[B'] M') = y ⊗ₜ (c • m) := by rw [TensorProduct.smul_tmul]
  have ind (F G : P' ⊗[B'] M' →+ P ⊗[R] M) (H : ∀ i j : ℕ, ∀ m ∈ DifferentialGrading.X i, ∀ y ∈ DifferentialGrading.X j, F (v y ⊗ₜ m) = G (v y ⊗ₜ m)) (z) : F z = G z := by
    refine KunnethModels.ind₂ e.dg' h.dg' (Q := fun z => F z = G z) (fun j i y b m a => ?_) (fun _ _ a b => by simp [a, b]) z
    refine e.ind b (fun c y b => ?_) fun _ _ a b => by simp [TensorProduct.add_tmul, a, b]
    rw [mv, H i j _ (h.dg'.smul_mem c a) y b]
  let sm := smulAddHom B' (P' ⊗[B'] M')
  refine ⟨.tensor e.dg h.dg, .tensor e.dg' h.dg', D, ⟨fun n z m => ?_, ind (d.comp D) (D.comp d) fun i j m a y b => ?_⟩,
    fun r => ind (D.comp (sm _)) (r • D) ?_,
    fun j => ind (D.comp (sm _)) ((TensorProduct.map (.id : P →ₗ[R] P) (f j)).toAddMonoidHom.comp (D.comp (sm _))) ?_, fun b z => ?_⟩
  · refine KunnethModels.X_le e.dg' h.dg' ((DifferentialGrading.X (n + 0)).comap D) (fun j i s y b m a => ?_) m
    refine e.ind b (fun c y b => ?_) fun _ _ a b => by rw [TensorProduct.add_tmul]; exact add_mem a b
    rw [AddSubgroup.mem_comap, mv, k]
    exact KunnethModels.tmul_mem b (hd.deg (h.dg'.smul_mem c a)) (by omega)
  · simp [k, d_tmul e.dg' h.dg' (n := j) (e.hom.deg b), d_tmul e.dg h.dg b, e.hom.comm, hd.comm, map_zsmul]
  · simp [sm, ← TensorProduct.tmul_smul, k, lin]
  · simp [sm, ← TensorProduct.tmul_smul, k, nat]
  · induction z with
    | zero => simp
    | tmul => simp [← TensorProduct.tmul_smul, k, ret]
    | add _ _ a b => simp [a, b]

theorem Good.descend (h : Good φ ℓ x₁ x u f) (hv : IsHom 0 v) {g : J → P → P} (hg : ∀ j y, x₁ • v (g j y) = x j • v y) {Y Z Y' Z' e} (hY : Lifts φ v u Y Y')
    (hZ : Lifts φ v u Z Z') : Htpy B' e Y' Z' → ∃ H : P →ₗ[R] M, Deg (e + 1) H ∧ (∀ y, Y ℓ y - Z ℓ y = d (H y) + H (d y)) ∧ ∀ j y, H (g j y) = f j (H y) := by
  rintro ⟨H, deg, k⟩
  obtain ⟨dn, hd, lin, nat, ret⟩ := h.down
  have eq {Y Y'} (l : Lifts φ v u Y Y') (y) : Y ℓ y = dn (x₁ • Y' (v y)) := by
    obtain ⟨_, _, _, _, a, b⟩ := l y
    simp [a ℓ, b, smul_sum, ret]
  refine ⟨⟨⟨fun y => dn (x₁ • H (v y)), by simp⟩, fun r y => by simp [← lin, smul_comm x₁]⟩,
    fun n y m => by simpa using hd.deg (h.dg'.smul_mem x₁ (deg (hv.deg m))), fun y => ?_, fun j y => ?_⟩
  · rw [eq hY, eq hZ, ← map_sub, ← smul_sub, k]; simp [hd.comm, h.dg'.d_smul, hv.comm]
  · change dn _ = _
    rw [← map_smul, hg, map_smul, nat]; rfl

end ArtinAllFields.EF.Op.Bd.BoundaryCoefficients
