import Gln.ArtinConjecture.AllFields.SphereSpectrum.StableLifts
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

theorem quasiIso_id {M : Type} [AddCommGroup M] [DifferentialGrading M] : IsQuasiIsomorphism fun x : M => x := ⟨fun _ y _ h => ⟨y, h⟩, fun y h => ⟨y, 0, h, by simp⟩⟩

theorem Cx.d_map (X : Cx p J) {i j} (φ : i ⟶ j) (x) : d (X.map φ x) = X.map φ (d x) := (X.isHom φ).comm x

section
variable {u : I ⥤ J} {v : J ⥤ K} {X : Cx p I} {Y : Cx p J} {Z : Cx p K} {e e' n : ℤ} {f f' : ∀ i, X.M i → Y.M (u.obj i)}
  {g : ∀ j, Y.M j → Z.M (v.obj j)}

def IsNat.lm (h : IsNat u X Y e f) (i) : X.M i →ₗ[ZMod p] Y.M (u.obj i) := (AddMonoidHom.mk' (f i) (h.add i)).toZModLinearMap p

@[simp] theorem IsNat.lm_apply (h : IsNat u X Y e f) (i x) : h.lm i x = f i x := rfl
theorem IsNat.map_zero (h : IsNat u X Y e f) (i) : f i 0 = 0 := (h.lm i).map_zero
theorem IsNat.map_neg (h : IsNat u X Y e f) (i x) : f i (-x) = -f i x := (h.lm i).map_neg x
theorem IsNat.map_sub (h : IsNat u X Y e f) (i x y) : f i (x - y) = f i x - f i y := (h.lm i).map_sub x y
theorem IsNat.map_smul (h : IsNat u X Y e f) (i) (r : ZMod p) (x) : f i (r • x) = r • f i x := (h.lm i).map_smul r x

theorem IsNat.zero : IsNat u X Y e fun _ _ => 0 := ⟨by simp, fun _ _ _ _ => zero_mem _, by simp⟩

theorem IsNat.plus (h : IsNat u X Y e f) (k : IsNat u X Y e f') : IsNat u X Y e fun i x => f i x + f' i x :=
  ⟨fun i x y => by rw [h.add, k.add]; abel, fun i _ _ m => add_mem (h.deg i m) (k.deg i m), by simp [h.nat, k.nat]⟩

theorem IsNat.smul (h : IsNat u X Y e f) (r : ZMod p) : IsNat u X Y e fun i x => r • f i x :=
  ⟨by simp [h.add], fun i _ _ m => (Y.isDG _).smul_mem r (h.deg i m), by simp [h.nat, ZMod.map_smul]⟩

theorem IsNat.neg (h : IsNat u X Y e f) : IsNat u X Y e fun i x => -f i x := by simpa using h.smul (-1)

theorem IsNat.sub (h : IsNat u X Y e f) (k : IsNat u X Y e f') : IsNat u X Y e fun i x => f i x - f' i x := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

theorem IsNat.comp (h : IsNat u X Y e f) (k : IsNat v Y Z e' g) (s : e + e' = n := by omega) : IsNat (u ⋙ v) X Z n fun i x => g _ (f i x) :=
  ⟨fun i x y => (congrArg _ (h.add i x y)).trans (k.add _ _ _), fun i => s ▸ (k.deg _).comp (h.deg i),
    fun φ x => (congrArg _ (h.nat φ x)).trans (k.nat _ _)⟩

theorem IsMap.isHom (h : IsMap u X Y e f) (i) : IsHom e (h.lm i) := ⟨h.deg i, h.comm i⟩

theorem IsMap.congr (h : IsMap u X Y e f) (k : ∀ i x, f i x = f' i x) : IsMap u X Y e f' := funext₂ k ▸ h

theorem IsMap.zero : IsMap u X Y e fun _ _ => 0 := ⟨.zero, by simp⟩

theorem IsMap.plus (h : IsMap u X Y e f) (k : IsMap u X Y e f') : IsMap u X Y e fun i x => f i x + f' i x :=
  ⟨h.1.plus k.1, by simp [h.comm, k.comm]⟩

theorem IsMap.sub (h : IsMap u X Y e f) (k : IsMap u X Y e f') : IsMap u X Y e fun i x => f i x - f' i x :=
  ⟨h.1.sub k.1, by simp [h.comm, k.comm]⟩

theorem IsMap.smul (h : IsMap u X Y e f) (r : ZMod p) : IsMap u X Y e fun i x => r • f i x :=
  ⟨h.1.smul r, fun i x => by rw [(Y.isDG _).d_smul, h.comm]⟩

theorem IsMap.comp (h : IsMap u X Y e f) (k : IsMap v Y Z e' g) (s : e + e' = n := by omega) : IsMap (u ⋙ v) X Z n fun i x => g _ (f i x) :=
  ⟨h.1.comp k.1 s, fun i x => (k.comm _ _).trans (congrArg _ (h.comm i x))⟩

theorem IsMap.comap (Y : Cx p J) (u : I ⥤ J) : IsMap u (Y.comap u) Y 0 fun _ x => x :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ m => by rwa [add_zero], fun _ _ => rfl⟩, fun _ _ => rfl⟩

protected theorem IsMap.id (X : Cx p I) : IsMap (𝟭 I) X X 0 fun _ x => x := .comap X (𝟭 I)

theorem isNat_comap : IsNat (𝟭 I) X (Y.comap u) e f ↔ IsNat u X Y e f := ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem isMap_comap : IsMap (𝟭 I) X (Y.comap u) e f ↔ IsMap u X Y e f :=
  ⟨fun h => ⟨isNat_comap.1 h.1, h.2⟩, fun h => ⟨isNat_comap.2 h.1, h.2⟩⟩

theorem null_comap : Null (𝟭 I) X (Y.comap u) e f ↔ Null u X Y e f := exists_congr fun _ => and_congr isNat_comap .rfl

theorem IsMap.quasiIso_comp_of_isMap₂ (h : IsMap u X Y e f) (k : IsMap v Y Z e' g) {i} (a : IsQuasiIsomorphism (f i)) (b : IsQuasiIsomorphism (g (u.obj i))) : IsQuasiIsomorphism fun x => g _ (f i x) :=
  IsQuasiIsomorphism.comp (f := h.lm i) (g := k.lm _) b a (k.isHom _) (h.isHom i)

theorem IsMap.quasiIso_of_comp_of_quasiIso (h : IsMap u X Y e f) (k : IsMap v Y Z e' g) {i} (a : IsQuasiIsomorphism fun x => g _ (f i x)) (b : IsQuasiIsomorphism (g (u.obj i))) : IsQuasiIsomorphism (f i) :=
  IsQuasiIsomorphism.of_comp_left (f := h.lm i) (g := k.lm _) a b (k.isHom _) (h.isHom i)

theorem IsMap.quasiIso_right_of_comp (h : IsMap u X Y e f) (k : IsMap v Y Z e' g) {i} (a : IsQuasiIsomorphism fun x => g _ (f i x)) (b : IsQuasiIsomorphism (f i)) : IsQuasiIsomorphism (g (u.obj i)) :=
  IsQuasiIsomorphism.of_comp_right (f := h.lm i) (g := k.lm _) a b (k.isHom _) (h.isHom i)

theorem IsMap.quasiIso_of_bijective₂ (h : IsMap u X Y e f) {i} (b : Bijective (f i)) : IsQuasiIsomorphism (f i) :=
  ⟨fun _ => b.2.forall.2 fun z _ k => ⟨z, b.1 ((h.comm i z).symm.trans k)⟩,
    b.2.forall.2 fun x k => ⟨x, 0, b.1 (by rw [← h.comm, k, h.map_zero]), by simp⟩⟩

theorem Null.congr (h : Null u X Y e f) (k : ∀ i x, f i x = f' i x) : Null u X Y e f' := funext₂ k ▸ h

theorem Null.zero : Null u X Y e fun _ _ => 0 := ⟨_, .zero, by simp⟩

theorem Null.plus : Null u X Y e f → Null u X Y e f' → Null u X Y e fun i x => f i x + f' i x
  | ⟨_, a, b⟩, ⟨_, a', b'⟩ => ⟨_, a.plus a', fun i x => by simp only [b, b', map_add]; abel⟩

theorem Null.smul (h : Null u X Y e f) (r : ZMod p) : Null u X Y e fun i x => r • f i x :=
  let ⟨_, a, b⟩ := h; ⟨_, a.smul r, fun i x => by simp only [b, smul_add, (Y.isDG _).d_smul]⟩

theorem Null.neg (h : Null u X Y e f) : Null u X Y e fun i x => -f i x := by simpa using h.smul (-1)

theorem Null.sub (h : Null u X Y e f) (k : Null u X Y e f') : Null u X Y e fun i x => f i x - f' i x := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

theorem Null.comp (h : Null u X Y e f) (k : IsMap v Y Z e' g) (s : e + e' = n := by omega) : Null (u ⋙ v) X Z n fun i x => g _ (f i x) :=
  let ⟨H, a, b⟩ := h
  ⟨_, a.comp k.1, fun i x => show g _ (f i x) = d (g _ (H i x)) + g _ (H i (d x)) by rw [b, k.add, k.comm]⟩

theorem IsMap.comp_null (h : IsMap u X Y e f) (k : Null v Y Z e' g) (s : e + e' = n := by omega) : Null (u ⋙ v) X Z n fun i x => g _ (f i x) :=
  let ⟨H, a, b⟩ := k
  ⟨_, h.1.comp a, fun i x => show g _ (f i x) = d (H _ (f i x)) + H _ (f i (d x)) by rw [b, h.comm]⟩
end

structure Cx.Res (X : Cx p J) where
  P : Cx p J
  ε : ∀ j, P.M j → X.M j
  free : P.Free
  isMap : IsMap (𝟭 J) P X 0 ε
  qis : ∀ j, IsQuasiIsomorphism (ε j)

theorem internal_of_part {ι M : Type} [DecidableEq ι] [AddCommGroup M] {X : ι → AddSubgroup M} (part : ∀ n, ∃ f : M →+ M, ∀ i, ∀ x ∈ X i, f x = if i = n then x else 0)
    (top : ∀ S : AddSubgroup M, (∀ n, X n ≤ S) → ∀ x, x ∈ S) : DirectSum.IsInternal X := by
  refine ⟨fun x y e => DFinsupp.ext fun n => Subtype.ext ?_,
    top (DirectSum.coeAddMonoidHom X).range fun n x m => ⟨_, DirectSum.coeAddMonoidHom_of X n ⟨x, m⟩⟩⟩
  obtain ⟨f, hf⟩ := part n
  have k (z : DirectSum ι fun n => X n) : f (DirectSum.coeAddMonoidHom X z) = z n := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add x y a b => simp [a, b]
    | of k z => rw [DirectSum.coeAddMonoidHom_of, hf k _ z.2, DirectSum.coe_of_apply]; split_ifs <;> rfl
  exact (k x).symm.trans (e ▸ k y)

structure Dg (A : J → Type) [∀ j, AddCommGroup (A j)] where
  map : ∀ {i j}, (i ⟶ j) → A i →+ A j
  map_id : ∀ j x, map (𝟙 j) x = x
  map_comp : ∀ {i j k} (φ : i ⟶ j) (ψ : j ⟶ k) x, map (φ ≫ ψ) x = map ψ (map φ x)

namespace Dg
variable {A : J → Type} [∀ j, AddCommGroup (A j)] {B : I → Type} [∀ j, AddCommGroup (B j)]

variable (J) in
@[simps] def const (M : Type) [AddCommGroup M] : Dg fun _ : J => M := ⟨fun _ => .id M, fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simps] def comap (X : Dg A) (u : I ⥤ J) : Dg fun i => A (u.obj i) := ⟨fun φ => X.map (u.map φ), by simp [X.map_id], by simp [X.map_comp]⟩

@[simps] def ofRep {R G M : Type} [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] (ρ : Representation R G M) : Dg fun _ : SingleObj G => M :=
  ⟨fun g => (ρ g).toAddMonoidHom, fun _ => LinearMap.congr_fun ρ.map_one, fun g h => LinearMap.congr_fun (ρ.map_mul h g)⟩

abbrev triv (M : Type) [AddCommGroup M] : DifferentialGrading M := ⟨0, fun n => ⨅ _ : n ≠ 0, ⊥⟩

theorem mem_triv {M : Type} [AddCommGroup M] {n} {x : M} : x ∈ (triv M).X n ↔ n = 0 ∨ x = 0 :=
  AddSubgroup.mem_iInf.trans or_iff_not_imp_left.symm

theorem isDifferentialGraded_triv (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : @IsDifferentialGraded R M _ _ _ (triv M) :=
  letI := triv M
  ⟨fun r _ => (smul_zero r).symm, fun r _ _ m => mem_triv.2 ((mem_triv.1 m).imp_right (by simp +contextual)), fun _ => rfl, fun _ => zero_mem _,
    internal_of_part (fun n => ⟨if 0 = n then .id M else 0, fun i x m => by obtain rfl | rfl := mem_triv.1 m <;> split_ifs <;> rfl⟩)
      fun S h x => h 0 (mem_triv.2 (.inl rfl)), fun n l => iInf_pos l.ne⟩

variable [∀ j, Module (ZMod p) (A j)] [∀ j, Module (ZMod p) (B j)]

variable (p) in
def cx (X : Dg A) : Cx p J :=
  letI := fun j => triv (A j)
  { M := A, isDG _ := isDifferentialGraded_triv _ _, map := X.map, map_id := X.map_id, map_comp := X.map_comp
    isHom φ := ⟨fun _ _ m => mem_triv.2 ((mem_triv.1 m).imp (by simp) (by simp +contextual)), fun _ => (map_zero (X.map φ)).symm⟩ }

theorem mem_complex_degree_iff {X : Dg A} {j n} {x : (X.cx p).M j} : x ∈ DifferentialGrading.X n ↔ n = 0 ∨ x = 0 := mem_triv

@[simp] theorem groupDiagram_complex_d_eq_zero {X : Dg A} {j} (x : (X.cx p).M j) : d x = 0 := rfl

theorem isMap_to {X : Cx p I} {Y : Dg A} {u : I ⥤ J} {e : ℤ} (f : ∀ i, X.M i → A (u.obj i)) (add : ∀ i x y, f i (x + y) = f i x + f i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)) (deg : ∀ i n, ∀ x ∈ DifferentialGrading.X n, n + e = 0 ∨ f i x = 0)
    (closed : ∀ i x, f i (d x) = 0) : IsMap u X (Y.cx p) e f :=
  ⟨⟨add, fun i n x m => mem_complex_degree_iff.2 (deg i n x m), nat⟩, fun i x => (closed i x).symm⟩

theorem isMap_from {X : Dg B} {Y : Cx p J} {u : I ⥤ J} {e : ℤ} (f : ∀ i, B i → Y.M (u.obj i)) (add : ∀ i x y, f i (x + y) = f i x + f i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)) (deg : ∀ i x, f i x ∈ DifferentialGrading.X e)
    (closed : ∀ i x, d (f i x) = 0) : IsMap u (X.cx p) Y e f := by
  have z (i) : f i 0 = 0 := (AddMonoidHom.mk' _ (add i)).map_zero
  refine ⟨⟨add, fun i n x m => ?_, nat⟩, fun i x => (closed i x).trans (z i).symm⟩
  obtain rfl | rfl := mem_complex_degree_iff.1 m
  exacts [(zero_add e).symm ▸ deg i x, show f i 0 ∈ _ from (z i).symm ▸ zero_mem _]

theorem isMap {X : Dg B} {Y : Dg A} {u : I ⥤ J} (f : ∀ i, B i → A (u.obj i)) (add : ∀ i x y, f i (x + y) = f i x + f i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)) : IsMap u (X.cx p) (Y.cx p) 0 f :=
  isMap_from (Y := Y.cx p) f add nat (fun _ _ => mem_complex_degree_iff.2 (.inl rfl)) fun _ _ => rfl

end Dg
end ArtinAllFields.SphereSpectrum
