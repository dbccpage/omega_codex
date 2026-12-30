import Gln.GaussianModel.Cohomology.Window.Degrees
import Gln.GaussianModel.Cohomology.Classes.GradedModules
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.AcyclicResolution
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Vanishing

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function CategoryTheory
variable {k : Type} [Field k] {X Z : Variety k} {Λ l m n m' n' : Type} [Ring Λ] [Algebra k Λ] [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

def rows {A : Type} [CommRing A] (M : Type) [AddCommGroup M] [Module A M] (a : Matrix m n A) : (m → M) →ₗ[A] n → M := .pi fun j => ∑ i, a i j • .proj i

omit [Fintype n] in
theorem rows_apply {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (a : Matrix m n A) (v j) : rows M a v j = ∑ i, a i j • v i := by simp [rows]

omit [Fintype n] in
theorem rows_rows {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (b : Matrix l m A) (a : Matrix m n A) (v) : rows M a (rows M b v) = rows M (b * a) v := by
  ext; simpa [rows_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm] using Finset.sum_comm

structure LineBundleSumMap (X : Variety k) (m n : Type) where
  ds : m → X.G
  dt : n → X.G
  mat : Matrix m n X.A
  mem (i j) : mat i j ∈ X.deg (dt j - ds i)

namespace LineBundleSumMap
variable (κ : LineBundleSumMap X m n)

abbrev map (q : Map Z X) : LineBundleSumMap Z m n := ⟨fun i => q.deg (κ.ds i), fun j => q.deg (κ.dt j), κ.mat.map q.ring, fun i j => map_sub q.deg _ _ ▸ q.map_mem (κ.mem i j)⟩

abbrev tensor (κ' : LineBundleSumMap X m' n') : LineBundleSumMap X (m × m') (n × n') :=
  ⟨fun i => κ.ds i.1 + κ'.ds i.2, fun j => κ.dt j.1 + κ'.dt j.2, .of fun i j => κ.mat i.1 j.1 * κ'.mat i.2 j.2, fun _ _ => X.mul_mem (κ.mem ..) (κ'.mem ..)⟩

abbrev hom (M : X.Mod) : (.pi fun i => M.twist (κ.ds i)) ⟶ Mod.pi fun j => M.twist (κ.dt j) :=
  ⟨rows M κ.mat, fun h => Mod.mem_pi.2 fun j => by rw [rows_apply]; exact sum_mem fun i _ => M.smul_mem' (κ.mem i j) (Mod.mem_pi.1 h i)⟩

abbrev image (M : X.Mod) : X.Mod := .image (κ.hom M)

abbrev repHom (M : X.Rep Λ) : (.pi fun i => M.twist (κ.ds i)) ⟶ Rep.pi fun j => M.twist (κ.dt j) := ⟨κ.hom M.toMod, fun r v => funext fun j => by
  change rows M _ (fun i => M.act r (v i)) j = M.act r (rows M _ v j); simp [rows_apply]⟩

abbrev onRep (M : X.Rep Λ) : X.Rep Λ := .image (κ.repHom M)

def Split : Prop := ∀ P : Ideal X.A, P.IsPrime → ¬X.irr ≤ P → ∃ z ∉ P, ∃ s : Matrix n m X.A, κ.mat * s * κ.mat = z • κ.mat

variable {κ}

theorem Split.map (h : κ.Split) (q : Map Z X) : (κ.map q).Split := fun P p n => by
  obtain ⟨z, n, s, e⟩ := h (P.comap q.ring) inferInstance fun l => n (q.irr_le.trans (p.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 l)))
  exact ⟨q.ring z, n, s.map q.ring, by rw [← Matrix.map_mul, ← Matrix.map_mul, e]; ext; simp⟩

open Kronecker in
theorem Split.tensor {κ' : LineBundleSumMap X m' n'} (h : κ.Split) (h' : κ'.Split) : (κ.tensor κ').Split := fun P p n => by
  obtain ⟨z, a, s, e⟩ := h P p n
  obtain ⟨z', a', s', e'⟩ := h' P p n
  refine ⟨_, p.mul_notMem a a', s ⊗ₖ s', ?_⟩
  change κ.mat ⊗ₖ κ'.mat * _ * κ.mat ⊗ₖ κ'.mat = _ • κ.mat ⊗ₖ κ'.mat
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, e, e', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

end LineBundleSumMap

def homotopic {A : Type} [CommRing A] [DecidableEq m] (b : Matrix l m A) (a : Matrix m n A) : Ideal A where
  carrier := {z | ∃ (s : Matrix n m A) (t : Matrix m l A), a * s + t * b = z • 1}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun ⟨s, t, e⟩ ⟨s', t', e'⟩ => ⟨s + s', t + t', by rw [add_smul, ← e, ← e', Matrix.mul_add, Matrix.add_mul]; abel⟩
  smul_mem' c _ := fun ⟨s, t, e⟩ => ⟨c • s, c • t, by simp [mul_smul, ← e]⟩

theorem exists_homotopy [DecidableEq m] {b : Matrix l m X.A} {a : Matrix m n X.A} {p q} (hb : ∀ i j, b i j ∈ X.deg q) (ha : ∀ i j, a i j ∈ X.deg p) {z}
    (h : z ∈ homotopic b a) (g) : ∃ (s : Matrix n m X.A) (t : Matrix m l X.A), a * s + t * b = (X.O.proj g z : X.A) • 1 ∧
      (∀ i j, s i j ∈ X.deg (g - p)) ∧ ∀ i j, t i j ∈ X.deg (g - q) := by
  obtain ⟨s, t, e⟩ := h
  refine ⟨s.map (X.O.proj _), t.map (X.O.proj _), ?_, fun _ _ => X.O.proj_mem .., fun _ _ => X.O.proj_mem ..⟩
  ext i j
  have l (i j) (x : X.A) : X.O.proj g (a i j * x) = a i j * X.O.proj (g - p) x := X.O.proj_smul (ha i j) g x
  have r (i j) (x : X.A) : X.O.proj g (x * b i j) = X.O.proj (g - q) x * b i j := X.O.proj_smul_right (hb i j) g x
  simpa [Matrix.mul_apply, l, r, Matrix.one_apply, apply_ite (X.O.proj g)] using congr(X.O.proj g ($e i j))

structure Cplx (X : Variety k) where
  rank : ℕ → ℕ
  deg : ℕ → X.G
  mat (j) : Matrix (Fin (rank (j + 1))) (Fin (rank j)) X.A
  mem (j p q) : mat j p q ∈ X.deg (deg j - deg (j + 1))
  sq (j) : mat (j + 1) * mat j = 0
  null (j) : X.irr ≤ (homotopic (mat (j + 1)) (mat j)).radical

def CohomologyVanishesFrom (X : Variety k) (r : ℕ) : Prop := ∀ (M : Type) [AddCommGroup M] [Module X.A M], ∀ i ≥ r, ∀ c : X.H i M, c = 0

namespace Cplx
variable (C : Cplx X)

abbrev d (j : ℕ) (g : X.G) : LineBundleSumMap X (Fin (C.rank (j + 1))) (Fin (C.rank j)) :=
  ⟨fun _ => g + C.deg (j + 1), fun _ => g + C.deg j, C.mat j, fun p q => by simpa using C.mem j p q⟩

theorem split (j g) : (C.d j g).Split := fun P p n => by
  obtain ⟨z, ⟨s, t, e⟩, n⟩ := SetLike.not_le_iff_exists.1 fun l => n ((C.null j).trans (p.radical_le_iff.2 l))
  exact ⟨z, n, s, by simpa [Matrix.add_mul, Matrix.mul_assoc t, C.sq] using congr($e * C.mat j)⟩

theorem short (q : Map Z X) (M : Z.Mod) (j g) : Z.ShortExact (Mod.incl _ (((C.d (j + 1) g).map q).hom M).hom.ker).hom
    (Mod.lift (((C.d (j + 1) g).map q).hom M) (((C.d j g).map q).hom M).hom.ker fun v =>
      (rows_rows ..).trans (by ext; simp [← Matrix.map_mul, C.sq, rows_apply]; rfl)).hom := by
  refine .of_on (.of_injective Subtype.val_injective) (.of_exact fun v => Subtype.ext_iff.trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨w, e⟩ => e ▸ w.2⟩) (surjOn_iff.2 fun x _ v => ?_)
  obtain ⟨z, ⟨s, t, e⟩, n⟩ := SetLike.not_le_iff_exists.1 fun l => q.irr_not_le x ((C.null j).trans ((Ideal.IsPrime.radical_le_iff inferInstance).2 l))
  refine ⟨q.ring z, n, rows M (t.map q.ring) v.1, Subtype.ext (funext fun i => ?_)⟩
  have o : rows M (s.map q.ring) (rows M ((C.mat j).map q.ring) v.1) i = 0 := by rw [show rows M _ v.1 = 0 from v.2, map_zero]; rfl
  change rows M ((C.mat _).map q.ring) _ i = q.ring z • v.1 i
  rw [rows_rows, ← Matrix.map_mul, rows_apply] at o ⊢
  simpa [eq_sub_of_add_eq' e, sub_smul, Matrix.one_apply, apply_ite q.ring] using o

theorem good {r : ℕ} (h : CohomologyVanishesFrom Z r) (q : Map Z X) (M : Z.Mod) (g y) (H : ∀ j ≤ r + 2, M.Good (y + q.deg (g + C.deg j))) : (((C.d 0 g).map q).image M).Good y ∧
    ∀ v : _ → M, (∀ i, v i ∈ M.deg (y + q.deg (g + C.deg 1))) → rows M ((C.mat 0).map q.ring) v = 0 →
      ∃ w : _ → M, (∀ i, w i ∈ M.deg (y + q.deg (g + C.deg 2))) ∧ rows M ((C.mat 1).map q.ring) w = v := by
  have F (j) (l : j ≤ r + 2) : (Mod.pi fun _ : Fin (C.rank j) => M.twist (q.deg (g + C.deg j))).Good y := Mod.good_pi.2 fun _ => Mod.good_twist.2 (H j l)
  have K (t) : ∀ j i, r ≤ i + t → j + t ≤ r + 1 → ((Mod.ker (((C.d j g).map q).hom M)).H (i + 1)).deg y = ⊥ := by
    induction t with
    | zero => exact fun j i l _ => eq_bot_iff.2 fun c _ => h _ _ (by omega) c
    | succ t ih => exact fun j i a b => (C.short q M j g).bot₃ ((F _ (by omega)).higher i) (ih _ _ (by omega) (by omega))
  refine ⟨?_, fun v hv z => ?_⟩
  · let f := ((C.d 0 g).map q).hom M
    have G := F 1 (by omega)
    refine Mod.good₃ (f := Mod.incl _ f.hom.ker) (g := Mod.lift f f.hom.range fun v => ⟨v, rfl⟩) Subtype.val_injective
      (fun v => Subtype.ext_iff.trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨w, e⟩ => e ▸ w.2⟩) f.hom.surjective_rangeRestrict
      (.of (fun m hm t => Subtype.ext (G.eq_zero hm fun a ha => (t a ha).imp fun _ => congrArg Subtype.val))
        (fun c hc => (G.exists_ker (F 0 (by omega)) f hc).imp fun _ => And.right) fun i => K r 0 i (by omega) (by omega)) G
  · obtain ⟨c, hc, e⟩ := (C.short q M 0 g).exists₃ (d := y) ((Mod.ker (((C.d 0 g).map q).hom M)).toH.map_mem (m := ⟨v, z⟩) (Mod.mem_pi.2 hv))
      ((Submodule.eq_bot_iff _).1 (K r 1 0 (by omega) (by omega)) _ ((C.short q M 0 g).δ_mem ((Mod.toH _).map_mem (Mod.mem_pi.2 hv))))
    obtain ⟨w, hw, rfl⟩ := (F 2 (by omega)).exists hc
    exact ⟨w, Mod.mem_pi.1 hw, (F 1 (by omega)).bijOn.injOn ((((C.d 1 g).map q).hom M).map_mem hw) (Mod.mem_pi.2 hv)
      (congrArg (Z.mapH 0 (Submodule.subtype _)) e)⟩

end Cplx
end GaussianCohomology.Window
