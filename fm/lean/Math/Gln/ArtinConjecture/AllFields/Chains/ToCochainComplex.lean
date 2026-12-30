import Gln.ArtinConjecture.AllFields.Chains.Basic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
noncomputable section
open scoped Classical
namespace ArtinAllFields.Ch.IsDifferentialGraded
open CategoryTheory
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  [AddCommGroup P] [Module R P] [DifferentialGrading P] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N) (l : IsDifferentialGraded R P) {f g : M →ₗ[R] N} {e i j : ℤ}

def term (i : ℤ) : Submodule R M := { DifferentialGrading.X (M := M) (-i) with smul_mem' := fun r _ => h.smul_mem r }

def dLin : M →ₗ[R] M := { DifferentialGrading.d (M := M) with map_smul' := h.d_smul }

def block (f : M →ₗ[R] N) (i j : ℤ) : h.term i →ₗ[R] k.term j := if m : ∀ x ∈ h.term i, f x ∈ k.term j then f.restrict m else 0

theorem block_apply (hf : Deg e f) (hj : j + e = i) (x) : (h.block k f i j x).1 = f x.1 := by
  have : ∀ x ∈ h.term i, f x ∈ k.term j := fun x m => show f x ∈ DifferentialGrading.X (-j) by rw [show -j = -i + e by omega]; exact hf m
  rw [block, dif_pos this]; rfl

theorem deg_dLin : Deg (-1) h.dLin := fun _ _ => h.d_mem

def cx : CyclicPatchedModules.Cx R where
  X i := .of R (h.term i)
  d i j := if i + 1 = j then ModuleCat.ofHom (h.block h h.dLin i j) else 0
  shape _ _ n := if_neg n
  d_comp_d' i j n (a : i + 1 = j) (b : j + 1 = n) := by
    rw [if_pos a, if_pos b]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ((h.block_apply h h.deg_dLin (by omega) _).trans ?_))
    exact (congrArg d (h.block_apply h (j := j) h.deg_dLin (by omega) x)).trans (h.dd _)

def val (i : ℤ) : h.cx.X i →ₗ[R] M := (h.term i).subtype

theorem val_injective : Function.Injective (h.val i) := Subtype.val_injective

theorem val_mem (x) : h.val i x ∈ DifferentialGrading.X (-i) := x.2

def entry (f : M →ₗ[R] N) : CyclicPatchedModules.Mat h.cx k.cx := h.block k f

theorem val_entry (hf : Deg e f) (hj : j + e = i) (x) : k.val j (h.entry k f i j x) = f (h.val i x) := h.block_apply k hf hj x

theorem val_d (hj : i + 1 = j) (x) : h.val j ((h.cx.d i j).hom x) = d (h.val i x) := by
  rw [show h.cx.d i j = ModuleCat.ofHom (h.entry h h.dLin i j) from if_pos hj]
  exact h.val_entry h h.deg_dLin (by omega) x

def toHom (f : M →ₗ[R] N) : h.cx ⟶ k.cx := if hf : IsHom 0 f then
  { f i := ModuleCat.ofHom (h.entry k f i i)
    comm' i j r := ModuleCat.hom_ext (LinearMap.ext fun x => k.val_injective (by
      change k.val j ((k.cx.d i j).hom (h.entry k f i i x)) = k.val j (h.entry k f j j ((h.cx.d i j).hom x))
      rw [k.val_d r, h.val_entry k hf.deg (add_zero _), h.val_entry k hf.deg (add_zero _), h.val_d r, hf.comm])) } else 0

theorem val_toHom (hf : IsHom 0 f) (x) : k.val i (((h.toHom k f).f i).hom x) = f (h.val i x) := by
  rw [toHom, dif_pos hf]; exact h.val_entry k hf.deg (add_zero _) x

theorem toHom_eq (hf : IsHom 0 f) {a : h.cx ⟶ k.cx} (e : ∀ i x, k.val i ((a.f i).hom x) = f (h.val i x)) : h.toHom k f = a := by
  ext i x; exact k.val_injective ((h.val_toHom k hf x).trans (e i x).symm)

theorem toHom_id : h.toHom h .id = 𝟙 _ := h.toHom_eq h ⟨fun _ _ m => by simpa using m, fun _ => rfl⟩ fun _ _ => rfl

theorem toHom_zero : h.toHom k 0 = 0 := h.toHom_eq k ⟨fun _ _ _ => zero_mem _, fun _ => map_zero d⟩ fun _ _ => rfl

theorem toHom_comp {g : N →ₗ[R] P} (hf : IsHom 0 f) (hg : IsHom 0 g) : h.toHom l (g ∘ₗ f) = h.toHom k f ≫ k.toHom l g :=
  h.toHom_eq l ⟨fun _ _ m => by simpa using hg.deg (hf.deg m), fun _ => by simp [hg.comm, hf.comm]⟩
    fun _ x => (k.val_toHom l hg _).trans (congrArg g (h.val_toHom k hf x))

theorem toHom_add (hf : IsHom 0 f) (hg : IsHom 0 g) : h.toHom k (f + g) = h.toHom k f + h.toHom k g :=
  h.toHom_eq k ⟨fun _ _ m => add_mem (hf.deg m) (hg.deg m), fun _ => by simp [hg.comm, hf.comm]⟩
    fun _ x => congrArg₂ (· + ·) (h.val_toHom k hf x) (h.val_toHom k hg x)

theorem toHom_smul (hf : IsHom 0 f) (r : R) : h.toHom k (r • f) = r • h.toHom k f :=
  h.toHom_eq k ⟨fun _ _ m => k.smul_mem r (hf.deg m), fun _ => by simp [k.d_smul, hf.comm]⟩
    fun _ x => congrArg (r • ·) (h.val_toHom k hf x)

theorem homotopy {a b : h.cx ⟶ k.cx} {f g : M → N} (H : Htpy R 0 f g) (ha : ∀ i x, k.val i ((a.f i).hom x) = f (h.val i x))
    (hb : ∀ i x, k.val i ((b.f i).hom x) = g (h.val i x)) : Nonempty (Homotopy a b) := by
  obtain ⟨H, dg, e⟩ := H
  let G (i j) : h.cx.X i ⟶ k.cx.X j := ModuleCat.ofHom (h.entry k H i j)
  refine ⟨fun i j => if j + 1 = i then G i j else 0, fun _ _ n => if_neg n, fun i => ?_⟩
  rw [dNext_eq _ (i' := i + 1) (by simp), prevD_eq _ (j' := i - 1) (by simp), if_pos rfl, if_pos (by omega)]
  ext x
  apply k.val_injective
  change k.val i ((a.f i).hom x) = k.val i (h.entry k H _ _ ((h.cx.d i (i + 1)).hom x) + (k.cx.d (i - 1) i).hom (h.entry k H _ _ x) + (b.f i).hom x)
  rw [map_add, map_add, ha, hb, h.val_entry k dg (by omega), h.val_d rfl, k.val_d (by omega), h.val_entry k dg (by omega),
    ← sub_eq_iff_eq_add, e, add_comm]

end ArtinAllFields.Ch.IsDifferentialGraded
