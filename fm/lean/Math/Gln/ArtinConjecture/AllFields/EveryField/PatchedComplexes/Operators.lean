import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory Ch _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)}

namespace ExactFreeChains
section
variable {M M' : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup M'] [Module R M'] [DifferentialGrading M'] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R M')

theorem exists_val {n} {x : M} (m : x ∈ DifferentialGrading.X n) : ∃ i y, n = -i ∧ h.val i y = x := ⟨-n, ⟨x, show x ∈ DifferentialGrading.X (- -n) by simpa⟩, by simp, rfl⟩

theorem val_ind {P : M → Prop} (of : ∀ i x, P (h.val i x)) (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x :=
  h.induct (fun _ _ m => let ⟨i, y, _, e⟩ := exists_val h m; e ▸ of i y) add

theorem val_ext {f g : M →ₗ[R] M'} (e : ∀ i x, f (h.val i x) = g (h.val i x)) : f = g := LinearMap.ext (val_ind h e (by simp +contextual))

theorem exists_glue (e : ℤ) {σ : ℤ → ℤ} (F : ∀ i, h.cx.X i ⟶ k.cx.X (σ i)) (hσ : ∀ i, -σ i = -i + e) :
    ∃ G : M →ₗ[R] M', Deg e G ∧ ∀ i x, G (h.val i x) = k.val _ ((F i).hom x) := by
  let L (i) : M →ₗ[R] M' := k.val _ ∘ₗ (F i).hom ∘ₗ (show M →ₗ[R] h.cx.X i from (h.part (-i)).codRestrict (h.term i) (h.part_mem _))
  obtain ⟨G, hG⟩ := h.exists_glue fun n => L (-n)
  have (i : ℤ) (x) : G (h.val i x) = k.val _ ((F i).hom x) := by
    rw [hG _ _ (h.val_mem x), neg_neg]
    exact congrArg (fun y => k.val _ ((F i).hom y)) (Subtype.ext (h.part_self x.2))
  refine ⟨G, fun n x m => ?_, this⟩
  obtain ⟨i, y, rfl, rfl⟩ := exists_val h m
  rw [this, ← hσ]; exact k.val_mem _

theorem isIso_toHom {f : M →ₗ[R] M'} (hf : IsHom 0 f) (b : Function.Bijective f) : IsIso (h.toHom k f) := by
  suffices ∀ i, IsIso ((h.toHom k f).f i) from HomologicalComplex.Hom.isIso_of_components _
  refine fun i => (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y e => h.val_injective (b.1 ?_), fun y => ?_⟩
  · rw [← h.val_toHom k hf, ← h.val_toHom k hf]; exact congrArg _ e
  obtain ⟨x, e⟩ := b.2 (k.val i y)
  refine ⟨⟨_, h.part_mem (-i) x⟩, k.val_injective ((h.val_toHom k hf _).trans ((hf.deg.map_part h k _ x).trans ?_))⟩
  rw [e, add_zero, k.part_self (k.val_mem y)]

theorem exists_homotopy {a : h.cx ⟶ h.cx} {H : M →ₗ[R] M} (dg : Deg 1 H) (ha : ∀ i x, h.val i ((a.f i).hom x) = d (H (h.val i x)) + H (d (h.val i x))) :
    ∃ t : Homotopy a 0, ∀ i j, j + 1 = i → ∀ x, h.val j ((t.hom i j).hom x) = H (h.val i x) := by
  let G (i j) : h.cx.X i ⟶ h.cx.X j := if j + 1 = i then ModuleCat.ofHom (h.entry h H i j) else 0
  have e (i j) (r : j + 1 = i) (x) : h.val j ((G i j).hom x) = H (h.val i x) := by
    rw [show G i j = _ from if_pos r]; exact h.val_entry h dg r x
  refine ⟨⟨G, fun _ _ n => if_neg n, fun i => ?_⟩, e⟩
  rw [dNext_eq _ (i' := i + 1) (by simp), prevD_eq _ (j' := i - 1) (by simp)]
  ext x
  apply h.val_injective
  simpa [ha, e, h.val_d] using add_comm _ _
end

abbrev sy (C : X.Coef N R S) := C.sys (cong p K N)
theorem dg (C : X.Coef N R S) : IsDifferentialGraded R (sy C).Ch := X.valid_sys.isDifferentialGraded₂

variable (N R X S) in
abbrev Fam : Type 1 := ∀ C : X.Coef N R S, Module.End R (sy C).Ch

theorem exists_chainMap₂ (Z : Oper N R X S) (C) : ∃ G : Module.End R (sy C).Ch, Deg 0 G ∧ ∀ i x, G ((dg C).val i x) = (dg C).val i (((Z.1 C).f i).hom x) :=
  exists_glue (dg C) (dg C) 0 (Z.1 C).f (by simp)

def fam (Z : Oper N R X S) : Fam N R X S := fun C => (exists_chainMap₂ Z C).choose

theorem fam_val (Z : Oper N R X S) (C i x) : fam Z C ((dg C).val i x) = (dg C).val i (((Z.1 C).f i).hom x) := (exists_chainMap₂ Z C).choose_spec.2 i x

theorem val_locMap {C C' : X.Coef N R S} {φ} (k : (sy C).IsMap (sy C') id id (locOp S φ)) (i x) :
    (dg C').val i (((locMap k).f i).hom x) = (sy C).map (sy C') id (locOp S φ) ((dg C).val i x) := IsDifferentialGraded.val_toHom _ _ (k.isHom X.valid_sys X.valid_sys) x
end ExactFreeChains
open ExactFreeChains

namespace Oper
def ch : Oper N R X S →ₐ[R] Fam N R X S where
  toFun := ExactFreeChains.fam
  map_one' := funext fun C => val_ext (dg C) (fam_val _ C)
  map_zero' := funext fun C => val_ext (dg C) (fam_val _ C)
  map_mul' Z Z' := funext fun C => val_ext (dg C) fun i x => by rw [Pi.mul_apply, Module.End.mul_apply, fam_val, fam_val, fam_val]; rfl
  map_add' Z Z' := funext fun C => val_ext (dg C) fun i x => by rw [Pi.add_apply, LinearMap.add_apply, fam_val, fam_val, fam_val]; rfl
  commutes' _ := funext fun C => val_ext (dg C) (fam_val _ C)

variable (Z : Oper N R X S)

theorem chainMap_val (C i x) : Z.ch C ((dg C).val i x) = (dg C).val i (((Z.1 C).f i).hom x) := fam_val Z C i x

theorem isHom_zero_operator_ch (C) : IsHom 0 (Z.ch C) := ⟨(exists_chainMap₂ Z C).choose_spec.1, val_ind (dg C) (fun i x => by
  rw [chainMap_val, ← (dg C).val_d rfl, ← (dg C).val_d rfl, chainMap_val]
  exact congr((dg C).val _ ($((Z.1 C).comm i (i + 1)).hom x))) (by simp +contextual)⟩

theorem toHom_chainMap (C) : IsDifferentialGraded.toHom _ _ (Z.ch C) = Z.1 C := IsDifferentialGraded.toHom_eq _ _ (Z.isHom_zero_operator_ch C) fun i x => (Z.chainMap_val C i x).symm

theorem injective_operator_ch : Function.Injective (ch : Oper N R X S → _) := fun Z Z' e => Subtype.ext (funext fun C => by rw [← toHom_chainMap, e, toHom_chainMap])

theorem isNat_operator_ch : IsNat Z.ch := fun C C' φ k _ => val_ext (dg C) fun i x => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainMap_val, ← val_locMap k, ← val_locMap k, chainMap_val]
  exact congr((dg C').val i (($(Z.2 C C' _ ⟨φ, k, rfl⟩).f i).hom x))

theorem chainMap_of {T : Fam N R X S} (hom : ∀ C, IsHom 0 (T C)) (nat : IsNat T) : (Oper.of X S T).ch = T := by
  have : ∀ C, (Oper.of X S T).1 C = IsDifferentialGraded.toHom _ _ (T C) := by
    refine Classical.epsilon_spec (p := fun Z : Oper N R X S => ∀ C, Z.1 C = IsDifferentialGraded.toHom _ _ (T C)) ⟨⟨fun C => IsDifferentialGraded.toHom _ _ (T C), ?_⟩, fun _ => rfl⟩
    rintro C C' _ ⟨φ, k, rfl⟩
    have h := k.isHom X.valid_sys X.valid_sys
    exact (IsDifferentialGraded.toHom_comp _ _ _ h (hom C')).symm.trans ((congrArg _ (nat C C' φ k k)).trans (IsDifferentialGraded.toHom_comp _ _ _ (hom C) h))
  exact funext fun C => val_ext (dg C) fun i x => by rw [chainMap_val, this, IsDifferentialGraded.val_toHom _ _ (hom C)]

theorem null_iff : Z.Null ↔ ∃ H : Fam N R X S, IsNat H ∧ ∀ C, Deg 1 (H C) ∧ ∀ x, Z.ch C x = d (H C x) + H C (d x) := by
  refine ⟨fun ⟨t, nat⟩ => ?_, fun ⟨H, nat, h⟩ => ?_⟩
  · choose H deg e using fun C => exists_glue (dg C) (dg C) 1 (fun i => (t C).hom i (i - 1)) (by omega)
    refine ⟨H, fun C C' φ k _ => val_ext (dg C) fun i x => ?_, fun C => ⟨deg C, val_ind (dg C) (fun i x => ?_) fun x y a b => by simp only [map_add, a, b]; abel⟩⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, e, ← val_locMap k, ← val_locMap k, e]
      exact congr((dg C').val _ ($(nat C C' φ k i (i - 1)).hom x))
    · rw [chainMap_val, e, ← (dg C).val_d (sub_add_cancel i 1), ← (dg C).val_d rfl, e, add_sub_cancel_right, (t C).comm,
        dNext_eq _ (i' := i + 1) (by simp), prevD_eq _ (j' := i - 1) (by simp)]
      simpa using add_comm _ _
  · choose t e using fun C => exists_homotopy (dg C) (a := Z.1 C) (h C).1 fun i x => (Z.chainMap_val C i x).symm.trans ((h C).2 _)
    refine ⟨t, fun C C' φ k i j => ?_⟩
    by_cases r : j + 1 = i
    · ext x
      apply (dg C').val_injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [e _ _ _ r, val_locMap k, val_locMap k, e _ _ _ r]
      exact LinearMap.congr_fun (nat C C' φ k k) _
    · simp [(t _).zero i j r]

theorem null_sub {Z Z' : Oper N R X S} : (Z - Z').Null ↔ NatHtpy Z.ch Z'.ch := by rw [null_iff, map_sub]; rfl

theorem null_zero : (0 : Oper N R X S).Null := (null_iff _).2 ⟨0, by simp [IsNat], fun _ => ⟨fun _ _ _ => zero_mem _, by simp⟩⟩

variable {Z} {Z' : Oper N R X S}

theorem Null.add (h : Z.Null) (h' : Z'.Null) : (Z + Z').Null := by
  rw [null_iff] at *
  obtain ⟨⟨H, n, h⟩, H', n', h'⟩ := And.intro h h'
  exact ⟨H + H', fun C C' φ k _ => by simp only [Pi.add_apply, LinearMap.add_comp, LinearMap.comp_add, n C C' φ k k, n' C C' φ k k],
    fun C => ⟨fun _ _ m => add_mem ((h C).1 m) ((h' C).1 m), fun x => by simp [(h C).2, (h' C).2]; abel⟩⟩

theorem Null.sandwich (h : Z.Null) (a b : Oper N R X S) : (a * Z * b).Null := by
  rw [null_iff] at *
  obtain ⟨H, n, h⟩ := h
  have mul {T T' : Fam N R X S} (n : IsNat T) (n' : IsNat T') : IsNat (T * T') := fun C C' φ k _ => by
    simp only [Pi.mul_apply, Module.End.mul_eq_comp]
    rw [LinearMap.comp_assoc, n' C C' φ k k, ← LinearMap.comp_assoc, n C C' φ k k, LinearMap.comp_assoc]
  exact ⟨a.ch * H * b.ch, mul (mul a.isNat_operator_ch n) b.isNat_operator_ch, fun C => ⟨fun _ _ m => by simpa using (a.isHom_zero_operator_ch C).deg ((h C).1 ((b.isHom_zero_operator_ch C).deg m)),
    fun x => by simp [(h C).2, (a.isHom_zero_operator_ch C).comm, (b.isHom_zero_operator_ch C).comm]⟩⟩

variable (N R X S) in
def nulls : TwoSidedIdeal (Oper N R X S) := .mk' {Z | Z.Null} null_zero Null.add (fun h => by simpa using Null.sandwich h (-1) 1)
  (fun {a _} h => by simpa using Null.sandwich h a 1) fun {_ b} h => by simpa using Null.sandwich h 1 b
end Oper

namespace ExactFreeChains
variable {W W' : Type} [AddCommGroup W] [AddCommGroup W'] {v : Pl K}

theorem map_heckeP {F : Type} [FunLike F W W'] [AddMonoidHomClass F W W'] (w : F) (i) (f : GA K N → W) : w ∘ heckeP v i f = heckeP v i (w ∘ f) := by
  ext a; simp only [Function.comp_apply, heckeP, Pi.smul_apply, HeckeOperators.heckeT_out, map_zsmul, map_sum]

theorem locOp_sum [Module R W] [Module R W'] {π : Submodule R (GA K N → W)} {φ : _ → W'} (lin : LinOn (coef S (cong p K N) π) (locOp S φ))
    {f} (m : f ∈ coef S (cong p K N) π) {ι : Type} (s : Finset ι) (r : R) (y : ι → GA K N) (hy : ∀ i, part S (y i) = 1) (a) :
    locOp S φ (fun a => r • ∑ i ∈ s, f (a * y i)) a = r • ∑ i ∈ s, locOp S φ f (a * y i) := by
  let u (i) : coef S (cong p K N) π := ⟨_, Tr.carry_mem (isLv_congruence_group (p := p)) m (a * y i) 1⟩
  have e (i x) : (u i).1 (part S x) = f (a * y i * part S x) := by simp [u, Tr.carry, Tr.part_mem_off, part_part]
  have c (i x) : a * part S x * y i = a * y i * part S x := by rw [Tr.eq_iff S]; simp [part_part, hy]
  have l (u) : lin.lm u = locOp S φ u.1 := rfl
  trans lin.lm (r • ∑ i ∈ s, u i) 1
  · rw [l]; simp [locOp, e, c]
  · rw [map_smul, map_sum]; simp [l, locOp, e]

variable (lev : IsLev p S) (hv : v ∉ S)
include lev hv

theorem hecke_of (C : X.Coef N R S) (i) {s f} (m : f ∈ (sy C).sub s) : Cx.hecke v i (sy C) ((sy C).of s f) = (sy C).of s (heckeP v i f) := by
  rw [Cx.hecke, (X.isMap_hecke lev hv C.supp i).map_of m, List.map_id]

theorem isNat_hecke (i) : IsNat fun C : X.Coef N R S => Cx.hecke v i (sy C) := fun C C' φ k _ => Sys.hom_ext fun s ne f m => by
  have m' := k.sub s ne f m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k.map_of m, hecke_of lev hv C i m, hecke_of lev hv C' i m', k.map_of (HeckeOperators.heckeP_mem lev hv m),
    (HeckeOperators.sph_of lev hv m.2.1).heckeP (R := R), (HeckeOperators.sph_of lev hv m'.2.1).heckeP (R := R), funext (HeckeOperators.hp_apply f)]
  refine congrArg _ (funext fun a => ?_)
  rw [HeckeOperators.hp_apply, locOp_sum (k.lin s ne) m]
  simp [HeckeOperators.part_singleAt₂, hv]
end ExactFreeChains

theorem Oper.ch_hecke_eq_hecke_sy (lev : IsLev p S) {v} (hv : v ∉ S) (i) : (Oper.hecke X S v i : Oper N R X S).ch = fun C => Cx.hecke v i (sy C) := by
  rw [Oper.hecke, if_neg hv]
  exact chainMap_of (fun C => (X.isMap_hecke lev hv C.supp i).isHom X.valid_sys X.valid_sys) (isNat_hecke lev hv i)

theorem ExactFreeChains.hecke_comm (lev : IsLev p S) (v w i j) : Commute (Oper.hecke X S v i : Oper N R X S) (Oper.hecke X S w j) := by
  by_cases hv : v ∈ S; · simp [Oper.hecke, hv]
  by_cases hw : w ∈ S; · simp [Oper.hecke, hw]
  refine Oper.injective_operator_ch (funext fun C => Sys.hom_ext fun s _ f m => ?_)
  simp only [map_mul, Oper.ch_hecke_eq_hecke_sy lev hv, Oper.ch_hecke_eq_hecke_sy lev hw, Pi.mul_apply, Module.End.mul_apply]
  rw [hecke_of lev hv C i m, hecke_of lev hw C j m, hecke_of lev hv C i (HeckeOperators.heckeP_mem lev hw m), hecke_of lev hw C j (HeckeOperators.heckeP_mem lev hv m),
    (heckeP_comm lev hv hw i j m).1]
end ArtinAllFields.EF.Sh
