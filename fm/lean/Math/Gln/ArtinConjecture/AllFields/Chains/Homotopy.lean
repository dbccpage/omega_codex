import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
open Function
namespace ArtinAllFields.Ch
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] {e e' : ℤ}

theorem Htpy.refl (f : M → N) : Htpy R e f f := ⟨0, fun _ _ _ => zero_mem _, by simp⟩

theorem Htpy.symm {f g : M → N} : Htpy R e f g → Htpy R e g f := fun ⟨h, a, b⟩ =>
  ⟨-h, fun _ _ m => neg_mem (a m), fun x => by rw [← neg_sub, b]; simp [add_comm]⟩

theorem Htpy.trans {f g k : M → N} : Htpy R e f g → Htpy R e g k → Htpy R e f k := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ =>
  ⟨h + h', fun _ _ m => add_mem (a m) (a' m), fun x => by rw [← sub_add_sub_cancel _ (g x), b, b']; simp; abel⟩

theorem Deg.comp {f : M → N} {g : N → P} (hg : Deg e' g) (hf : Deg e f) : Deg (e + e') (g ∘ f) :=
  fun n _ m => add_assoc n e e' ▸ hg (hf m)

theorem IsHom.comp {f : M → N} {g : N → P} (hg : IsHom e' g) (hf : IsHom e f) : IsHom (e + e') (g ∘ f) :=
  ⟨hg.deg.comp hf.deg, by simp [hg.comm, hf.comm]⟩

theorem Htpy.left {f f' : M → N} {g : N →ₗ[R] P} (hg : IsHom e' g) : Htpy R e f f' → Htpy R (e + e') (g ∘ f) (g ∘ f') := fun ⟨h, a, b⟩ =>
  ⟨g ∘ₗ h, add_right_comm e 1 e' ▸ hg.deg.comp a, fun x => by simpa [hg.comm] using congrArg g (b x)⟩

theorem Htpy.right {f : M →ₗ[R] N} {g g' : N → P} (hf : IsHom e f) : Htpy R e' g g' → Htpy R (e + e') (g ∘ f) (g' ∘ f) := fun ⟨h, a, b⟩ =>
  ⟨h ∘ₗ f, (add_assoc e e' 1).symm ▸ a.comp hf.deg, fun x => by simpa [hf.comm] using b (f x)⟩

section
variable {f g f' g' : M → N}

protected theorem IsHom.id : IsHom 0 (id : M → M) := ⟨fun _ _ m => by simpa using m, fun _ => rfl⟩
theorem IsHom.zero : IsHom e fun _ : M => (0 : N) := ⟨fun _ _ _ => zero_mem _, by simp⟩

theorem IsHom.add (hf : IsHom e f) (hg : IsHom e g) : IsHom e fun x => f x + g x :=
  ⟨fun _ _ m => add_mem (hf.deg m) (hg.deg m), by simp [hf.comm, hg.comm]⟩

theorem IsHom.zsmul (hf : IsHom e f) (n : ℤ) : IsHom e fun x => n • f x := ⟨fun _ _ m => zsmul_mem (hf.deg m) _, by simp [hf.comm]⟩
theorem IsHom.neg (hf : IsHom e f) : IsHom e fun x => -f x := by simpa using hf.zsmul (-1)
theorem IsHom.sub (hf : IsHom e f) (hg : IsHom e g) : IsHom e fun x => f x - g x := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsHom.smul (hf : IsHom e f) (hN : IsDifferentialGraded R N) (r : R) : IsHom e fun x => r • f x :=
  ⟨fun _ _ m => hN.smul_mem r (hf.deg m), by simp [hf.comm, hN.d_smul]⟩

theorem IsHom.sum {ι : Type*} {s : Finset ι} {f : ι → M → N} (h : ∀ i ∈ s, IsHom e (f i)) : IsHom e fun x => ∑ i ∈ s, f i x :=
  ⟨fun _ _ m => sum_mem fun i k => (h i k).deg m, fun x => by rw [map_sum]; exact Finset.sum_congr rfl fun i k => (h i k).comm x⟩

theorem IsHom.cast (h : IsHom e f) (k : e = e') : IsHom e' f := k ▸ h
theorem Htpy.cast (h : Htpy R e f g) (k : e = e') : Htpy R e' f g := k ▸ h
theorem IsEquiv.cast (h : IsEquiv R e f) (k : e = e') : IsEquiv R e' f := k ▸ h
theorem Htpy.of_eq (h : ∀ x, f x = g x) : Htpy R e f g := funext h ▸ .refl f
theorem Htpy.congr (h : Htpy R e f g) (k : ∀ x, f' x - g' x = f x - g x) : Htpy R e f' g' := by simpa only [Htpy, k] using h

theorem Htpy.add : Htpy R e f g → Htpy R e f' g' → Htpy R e (fun x => f x + f' x) fun x => g x + g' x := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ =>
  ⟨h + h', fun _ _ m => add_mem (a m) (a' m), fun x => by rw [add_sub_add_comm, b, b']; simp; abel⟩

theorem Htpy.zsmul (h : Htpy R e f g) (n : ℤ) : Htpy R e (fun x => n • f x) fun x => n • g x :=
  let ⟨h, a, b⟩ := h; ⟨n • h, fun _ _ m => zsmul_mem (a m) n, fun x => by simp [← smul_sub, b]⟩

theorem Htpy.neg (h : Htpy R e f g) : Htpy R e (fun x => -f x) fun x => -g x := by simpa using h.zsmul (-1)

theorem Htpy.sub (h : Htpy R e f g) (h' : Htpy R e f' g') : Htpy R e (fun x => f x - f' x) fun x => g x - g' x := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Htpy.smul (h : Htpy R e f g) (hN : IsDifferentialGraded R N) (r : R) : Htpy R e (fun x => r • f x) fun x => r • g x :=
  let ⟨h, a, b⟩ := h; ⟨r • h, fun _ _ m => hN.smul_mem r (a m), fun x => by simp [← smul_sub, b, hN.d_smul]⟩

theorem Htpy.sum {ι : Type*} {s : Finset ι} {f g : ι → M → N} (h : ∀ i ∈ s, Htpy R e (f i) (g i)) :
    Htpy R e (fun x => ∑ i ∈ s, f i x) fun x => ∑ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => exact .refl _
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem Htpy.cycle (h : Htpy R e f g) {x : M} (c : d x = 0) : ∃ y, f x = g x + d y :=
  let ⟨h, _, b⟩ := h; ⟨h x, by simpa [c, sub_eq_iff_eq_add'] using b x⟩

theorem IsQuasiIsomorphism.htpy (h : IsQuasiIsomorphism f) (k : Htpy R e f g) : IsQuasiIsomorphism g where
  inj x y c u := let ⟨z, w⟩ := k.cycle c; h.inj x (y + z) c (by simp [w, u])
  surj y c := let ⟨x, z, c, u⟩ := h.surj y c; let ⟨t, w⟩ := k.symm.cycle c; ⟨x, z + t, c, by simp [w, u, add_assoc]⟩

end

theorem IsEquiv.qis {f : M →ₗ[R] N} (h : IsEquiv R e f) : IsQuasiIsomorphism f := by
  obtain ⟨g, hg, a, b⟩ := h.inv
  refine ⟨fun x y c u => ?_, fun y c => ?_⟩
  · obtain ⟨z, w⟩ := a.symm.cycle c
    exact ⟨g y + z, by rw [map_add, hg.comm, u]; exact w.symm⟩
  · obtain ⟨z, w⟩ := b.cycle c
    exact ⟨g y, z, by simp [hg.comm, c], w⟩

theorem IsEquiv.comp {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hg : IsEquiv R e' g) (hf : IsEquiv R e f) : IsEquiv R (e + e') (g ∘ₗ f) := by
  obtain ⟨f', hf', a, b⟩ := hf.inv
  obtain ⟨g', hg', a', b'⟩ := hg.inv
  exact ⟨hg.toIsHom.comp hf.toIsHom, f' ∘ₗ g', (hf'.comp hg').cast (by ring),
    (((a'.right hf.toIsHom).left hf').cast (by ring)).trans a, (((b.right hg').left hg.toIsHom).cast (by ring)).trans b'⟩

protected theorem IsEquiv.id : IsEquiv R 0 (id : M → M) := ⟨.id, .id, IsHom.id, .refl _, .refl _⟩

theorem IsEquiv.exists_inv {f : M →ₗ[R] N} (h : IsEquiv R e f) :
    ∃ g : N →ₗ[R] M, IsEquiv R (-e) g ∧ Htpy R 0 (g ∘ f) id ∧ Htpy R 0 (f ∘ g) id :=
  let ⟨g, k, a, b⟩ := h.inv; ⟨g, ⟨k, f, h.toIsHom.cast (by simp), b, a⟩, a, b⟩

theorem IsEquiv.htpy {f f' : M → N} (h : IsEquiv R e f) (k : Htpy R e f f') (h' : IsHom e f') : IsEquiv R e f' :=
  let ⟨g, u, a, b⟩ := h.inv; ⟨h', g, u, ((k.symm.left u).cast (by simp)).trans a, ((k.symm.right u).cast (by simp)).trans b⟩

section
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}

theorem IsQuasiIsomorphism.comp (k : IsQuasiIsomorphism g) (h : IsQuasiIsomorphism f) (hg : IsHom e' g) (hf : IsHom e f) : IsQuasiIsomorphism (g ∘ₗ f) where
  inj x y c u := let ⟨z, w⟩ := k.inj (f x) y (by simp [hf.comm, c]) u; h.inj x z c w
  surj y c := let ⟨x, z, c, u⟩ := k.surj y c; let ⟨x, t, c, w⟩ := h.surj x c; ⟨x, z + g t, c, by simp [w, u, hg.comm, add_assoc]⟩

theorem IsQuasiIsomorphism.of_comp_left (h : IsQuasiIsomorphism (g ∘ₗ f)) (k : IsQuasiIsomorphism g) (hg : IsHom e' g) (hf : IsHom e f) : IsQuasiIsomorphism f where
  inj x y c u := h.inj x (g y) c (by simp [hg.comm, u])
  surj y c := by
    obtain ⟨x, z, c', u : g (f x) = _⟩ := h.surj (g y) (by simp [hg.comm, c])
    obtain ⟨t, w⟩ := k.inj (f x - y) z (by simp [hf.comm, c, c']) (by simp [u])
    exact ⟨x, t, c', by simp [w]⟩

theorem IsQuasiIsomorphism.of_comp_right (h : IsQuasiIsomorphism (g ∘ₗ f)) (k : IsQuasiIsomorphism f) (hg : IsHom e' g) (hf : IsHom e f) : IsQuasiIsomorphism g where
  inj y p c u := by
    obtain ⟨x, z, c, w⟩ := k.surj y c
    obtain ⟨t, rfl⟩ := h.inj x (p + g z) c (by simp [w, u, hg.comm])
    exact ⟨f t - z, by simp [hf.comm, w]⟩
  surj y c := let ⟨x, z, c, u⟩ := h.surj y c; ⟨f x, z, by simp [hf.comm, c], u⟩

end

def IsDifferentialGraded.piece (h : IsDifferentialGraded R M) (n : ℤ) : Submodule R M := { DifferentialGrading.X (M := M) n with smul_mem' := fun r _ => h.smul_mem r }

theorem IsDifferentialGraded.induct (h : IsDifferentialGraded R M) {p : M → Prop} (of : ∀ n, ∀ x ∈ DifferentialGrading.X n, p x) (add : ∀ x y, p x → p y → p (x + y)) (x : M) : p x :=
  letI := h.internal.chooseDecomposition
  DirectSum.Decomposition.inductionOn (DifferentialGrading.X (M := M)) (of 0 _ (zero_mem _)) (fun m => of _ _ m.2) add x

omit [DifferentialGrading N] in
theorem IsDifferentialGraded.exists_glue (h : IsDifferentialGraded R M) (F : ℤ → M →ₗ[R] N) : ∃ G : M →ₗ[R] N, ∀ n, ∀ x ∈ DifferentialGrading.X n, G x = F n x := by
  letI := DirectSum.IsInternal.chooseDecomposition h.piece h.internal
  refine ⟨DirectSum.toModule R ℤ N (fun n => F n ∘ₗ (h.piece n).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv h.piece).toLinearMap, fun n x m => ?_⟩
  simp [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem h.piece (i := n) m, ← DirectSum.lof_eq_of R]

def IsDifferentialGraded.part (h : IsDifferentialGraded R M) (n : ℤ) : M →ₗ[R] M := (h.exists_glue fun i => if i = n then .id else 0).choose

theorem IsDifferentialGraded.part_apply (h : IsDifferentialGraded R M) (n : ℤ) {i x} (m : x ∈ DifferentialGrading.X i) : h.part n x = if i = n then x else 0 :=
  ((h.exists_glue fun i => if i = n then .id else 0).choose_spec i x m).trans (by split_ifs <;> rfl)

theorem IsDifferentialGraded.part_self (h : IsDifferentialGraded R M) {n x} (m : x ∈ DifferentialGrading.X n) : h.part n x = x := by simp [h.part_apply n m]

theorem IsDifferentialGraded.part_mem (h : IsDifferentialGraded R M) (n : ℤ) : ∀ x, h.part n x ∈ DifferentialGrading.X n :=
  h.induct (fun i x m => by rw [h.part_apply n m]; split_ifs with k; exacts [k ▸ m, zero_mem _]) fun x y a b => by simpa using add_mem a b

theorem Deg.map_part {F : Type} [FunLike F M N] [AddMonoidHomClass F M N] {f : F} (h : Deg e f) (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (n : ℤ) :
    ∀ x, f (hM.part n x) = hN.part (n + e) (f x) :=
  hM.induct (fun i x m => by simp [hM.part_apply _ m, hN.part_apply _ (h m), apply_ite f]) fun x y a b => by simp [a, b]

theorem IsDifferentialGraded.d_part (h : IsDifferentialGraded R M) (n : ℤ) (x : M) : d (h.part n x) = h.part (n - 1) (d x) :=
  Deg.map_part (e := -1) (f := d) (fun _ _ => h.d_mem) h h n x

theorem IsDifferentialGraded.exists_homog (h : IsDifferentialGraded R M) {n} {x : M} (m : x ∈ DifferentialGrading.X n) : (∃ y, d y = x) → ∃ y ∈ DifferentialGrading.X (n + 1), d y = x :=
  fun ⟨y, u⟩ => ⟨_, h.part_mem _ y, by simp [h.d_part, u, h.part_self m]⟩

theorem IsQuasiIsomorphism.exactAt_iff {f : M →ₗ[R] N} (h : IsQuasiIsomorphism f) (hf : IsHom e f) (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (n : ℤ) :
    ExactAt M n ↔ ExactAt N (n + e) := by
  refine ⟨fun k y m c => ?_, fun k x m c => (k _ (hf.deg m) (by simp [hf.comm, c])).elim fun y => h.inj x y c⟩
  obtain ⟨x, z, c, u⟩ := h.surj y c
  obtain ⟨t, w⟩ := k _ (hM.part_mem n x) (by simp [hM.d_part, c])
  exact ⟨f t - hN.part (n + e + 1) z, by simp [hf.comm, w, hf.deg.map_part hM hN, u, hN.d_part, hN.part_self m]⟩

def IsQuasiIsomorphism.cone (f : M →ₗ[R] N) : M × N →+ M × N := .mk' (fun z => (d z.1, f z.1 - d z.2)) fun _ _ => by simp; abel

theorem IsQuasiIsomorphism.iff_cone {f : M →ₗ[R] N} (hf : IsHom e f) : IsQuasiIsomorphism f ↔ ∀ z, cone f z = 0 → ∃ w, cone f w = z := by
  simp only [cone, AddMonoidHom.mk'_apply, Prod.forall, Prod.exists, Prod.mk_eq_zero, Prod.mk.injEq, sub_eq_zero]
  refine ⟨fun h x y ⟨c, u⟩ => ?_, fun h => ⟨fun x y c u => ?_, fun y c => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := h.inj x y c u.symm
    obtain ⟨t, w, c, k⟩ := h.surj (y - f z) (by simp [hf.comm, u])
    exact ⟨z + t, w, by simp [c], by rw [map_add, k]; abel⟩
  · obtain ⟨z, _, k, _⟩ := h x y ⟨c, u.symm⟩; exact ⟨z, k⟩
  · simpa only [sub_eq_iff_eq_add] using h 0 y (by simp [c])

structure IsSES (i : M →ₗ[R] N) (p : N →ₗ[R] P) : Prop where
  left : ∀ x, d (i x) = i (d x)
  right : ∀ x, d (p x) = p (d x)
  inj : Injective i
  surj : Surjective p
  exact : ∀ y, p y = 0 ↔ ∃ x, i x = y
  dd : ∀ y : N, d (d y) = 0

omit [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading P] in
private theorem three (a : M →+ M) (b : N →+ N) (c : P →+ P) (i : M →ₗ[R] N) (p : N →ₗ[R] P) (hi : ∀ x, b (i x) = i (a x))
    (hp : ∀ x, c (p x) = p (b x)) (inj : Injective i) (su : Surjective p) (ex : ∀ y, p y = 0 ↔ ∃ x, i x = y) (dd : ∀ y, b (b y) = 0) :
    let A := ∀ z, a z = 0 → ∃ w, a w = z; let B := ∀ z, b z = 0 → ∃ w, b w = z; let C := ∀ z, c z = 0 → ∃ w, c w = z
    (B → C → A) ∧ (A → C → B) ∧ (A → B → C) := by
  have key (C : ∀ z, c z = 0 → ∃ w, c w = z) (y) (h : p (b y) = 0) : ∃ w x, i x = y - b w := by
    obtain ⟨w, k⟩ := su.exists.1 (C (p y) (by rwa [hp]))
    exact ⟨w, (ex _).1 (by simp [← k, hp])⟩
  refine ⟨fun B C z h => ?_, fun A C z h => ?_, fun A B => su.forall.2 fun z h => ?_⟩
  · obtain ⟨y, k⟩ := B (i z) (by simp [hi, h])
    obtain ⟨w, x, u⟩ := key C y ((ex _).2 ⟨z, k.symm⟩)
    exact ⟨x, inj (by simp [← hi, u, dd, k])⟩
  · obtain ⟨w, x, u⟩ := key C z (by simp [h])
    obtain ⟨t, rfl⟩ := A x (inj (by simp [← hi, u, dd, h]))
    exact ⟨i t + w, by simp [hi, u]⟩
  · obtain ⟨x, u⟩ := (ex (b z)).1 (by rwa [← hp])
    obtain ⟨t, rfl⟩ := A x (inj (by simp [← hi, u, dd]))
    obtain ⟨y, k⟩ := B (z - i t) (by simp [hi, u])
    exact ⟨p y, by simp [hp, k, ex]⟩

theorem IsSES.five {M' N' P' : Type} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P']
    [DifferentialGrading M'] [DifferentialGrading N'] [DifferentialGrading P'] {i : M →ₗ[R] N} {p : N →ₗ[R] P} {i' : M' →ₗ[R] N'} {p' : N' →ₗ[R] P'} (s : IsSES i p) (s' : IsSES i' p')
    {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {k : P →ₗ[R] P'} (hf : IsHom e f) (hg : IsHom e g) (hk : IsHom e k)
    (hi : ∀ x, g (i x) = i' (f x)) (hp : ∀ x, k (p x) = p' (g x)) :
    (IsQuasiIsomorphism g → IsQuasiIsomorphism k → IsQuasiIsomorphism f) ∧ (IsQuasiIsomorphism f → IsQuasiIsomorphism k → IsQuasiIsomorphism g) ∧ (IsQuasiIsomorphism f → IsQuasiIsomorphism g → IsQuasiIsomorphism k) := by
  rw [IsQuasiIsomorphism.iff_cone hf, IsQuasiIsomorphism.iff_cone hg, IsQuasiIsomorphism.iff_cone hk]
  exact three _ _ _ (i.prodMap i') (p.prodMap p') (by simp [IsQuasiIsomorphism.cone, s.left, s'.left, hi]) (by simp [IsQuasiIsomorphism.cone, s.right, s'.right, hp])
    (s.inj.prodMap s'.inj) (s.surj.prodMap s'.surj) (by simp [s.exact, s'.exact]) (by simp [IsQuasiIsomorphism.cone, s.dd, s'.dd, hg.comm])

omit [DifferentialGrading N] in
theorem IsDifferentialGraded.exists_nullHtpy [Module.Projective R M] (h : IsDifferentialGraded R M) (δ : N →ₗ[R] N) (Y : ℤ → Submodule R N)
    (ex : ∀ n, ∀ z ∈ Y n, δ z = 0 → ∃ w ∈ Y (n + 1), δ w = z) (φ : M →ₗ[R] N) (deg : ∀ n, ∀ x ∈ DifferentialGrading.X n, φ x ∈ Y n)
    (comm : ∀ x, δ (φ x) = φ (d x)) : ∃ H : M →ₗ[R] N, (∀ n, ∀ x ∈ DifferentialGrading.X n, H x ∈ Y (n + 1)) ∧ ∀ x, φ x = δ (H x) + H (d x) := by
  have neg {n} {x : M} (m : x ∈ DifferentialGrading.X n) (l : n < 0) : x = 0 := by simpa [h.neg n l] using m
  let Q (n : ℕ) (k : M →ₗ[R] N) := (∀ x, k x ∈ Y n) ∧ ∀ x ∈ DifferentialGrading.X n, φ (d x) = δ (k (d x))
  have step (n k) (q : Q n k) : ∃ k', Q (n + 1) k' ∧ ∀ x ∈ DifferentialGrading.X n, φ x = δ (k' x) + k (d x) := by
    obtain ⟨l, u⟩ := Module.projective_lifting_property (δ.submoduleMap (Y (n + 1)))
      (((φ - k ∘ₗ { d (M := M) with map_smul' := h.d_smul }) ∘ₗ h.part n).codRestrict _ fun x =>
        ex n _ (sub_mem (deg _ _ (h.part_mem _ x)) (q.1 _)) (by simp [comm, q.2 _ (h.part_mem _ x)])) (δ.submoduleMap_surjective _)
    have w (x) (m : x ∈ DifferentialGrading.X n) : φ x = δ (l x) + k (d x) := by
      have : δ (l x) = φ (h.part n x) - k (d (h.part n x)) := congrArg Subtype.val (LinearMap.congr_fun u x)
      simp [this, h.part_self m]
    exact ⟨Submodule.subtype _ ∘ₗ l, ⟨fun x => (l x).2, fun x m => by simpa [h.dd] using w (d x) (by simpa using h.d_mem m)⟩, w⟩
  choose! F a b using step
  let k (n : ℕ) : M →ₗ[R] N := n.rec 0 F
  have q (n) : Q n (k n) := n.rec ⟨fun _ => zero_mem _, fun x m => by simp [neg (h.d_mem m)]⟩ fun n => a n _
  obtain ⟨H, u⟩ := h.exists_glue fun n => k (n + 1).toNat
  refine ⟨H, fun n x m => ?_, h.induct (fun n x m => ?_) fun x y a b => by simp only [map_add, a, b]; abel⟩ <;>
    (rcases lt_or_ge n 0 with l | l; simp [neg m l]; lift n to ℕ using l; rw [u _ _ m])
  · exact (q (n + 1)).1 x
  · rw [u _ _ (h.d_mem m), sub_add_cancel]; exact b n _ (q n) x m

theorem IsQuasiIsomorphism.exists_lift [Module.Projective R P] {f : M →ₗ[R] N} (h : IsQuasiIsomorphism f) (hf : IsHom e f) (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) (hP : IsDifferentialGraded R P)
    {φ : P →ₗ[R] N} (hφ : IsHom (e' + e) φ) : ∃ g : P →ₗ[R] M, IsHom e' g ∧ Htpy R (e' + e) (f ∘ g) φ := by
  let δ : M × N →ₗ[R] M × N := ⟨⟨fun z => -cone f z, by simp [add_comm]⟩, by simp [cone, hM.d_smul, hN.d_smul, smul_sub]⟩
  obtain ⟨H, a, b⟩ := hP.exists_nullHtpy δ (fun n => (hM.piece (n - 1 + e')).prod (hN.piece (n + (e' + e)))) (fun n z m c => by
    obtain ⟨w, rfl⟩ := (iff_cone hf).1 h z (neg_eq_zero.1 c)
    refine ⟨-(_, _), neg_mem ⟨hM.part_mem _ w.1, hN.part_mem _ w.2⟩, (map_neg δ _).trans ((neg_neg _).trans ?_)⟩
    refine Prod.ext (.trans ?_ (hM.part_self m.1)) (.trans ?_ (hN.part_self m.2)) <;>
      (simp only [cone, AddMonoidHom.mk'_apply, IsDifferentialGraded.d_part, hf.deg.map_part hM hN, map_sub]; ring_nf))
    (.prod 0 φ) (fun n x m => ⟨zero_mem _, hφ.deg m⟩) (by simp [δ, cone, hφ.comm])
  have b1 (x) : 0 = -d (H x).1 + (H (d x)).1 := congrArg Prod.fst (b x)
  have b2 (x) : φ x = -(f (H x).1 - d (H x).2) + (H (d x)).2 := congrArg Prod.snd (b x)
  refine ⟨-(.fst R M N ∘ₗ H), ⟨fun n x m => neg_mem ?_, fun x => by simpa using neg_add_eq_zero.1 (b1 x).symm⟩,
    .symm ⟨.snd R M N ∘ₗ H, fun n x m => ?_, fun x => by simp [b2]; abel⟩⟩
  · have := (a n x m).1; rwa [add_sub_cancel_right] at this
  · have := (a n x m).2; rwa [add_right_comm, add_assoc] at this

theorem IsQuasiIsomorphism.isEquiv [Module.Projective R M] [Module.Projective R N] (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {f : M →ₗ[R] N} (hf : IsHom e f)
    (h : IsQuasiIsomorphism f) : IsEquiv R e f := by
  obtain ⟨g, hg, a⟩ := h.exists_lift hf hM hN hN (φ := .id) (e' := -e) (IsHom.id.cast (by simp))
  have k : IsQuasiIsomorphism g := .of_comp_left ((IsEquiv.qis (R := R) (f := .id) IsEquiv.id).htpy a.symm) h hf hg
  obtain ⟨f', hf', b⟩ := k.exists_lift hg hN hM hM (φ := .id) (e' := e) (IsHom.id.cast (by simp))
  have c : Htpy R e f f' := ((b.left hf).cast (by simp)).symm.trans ((a.right hf').cast (by simp))
  exact ⟨hf, g, hg, ((c.left hg).trans b).cast (by simp), a.cast (by simp)⟩

end ArtinAllFields.Ch
