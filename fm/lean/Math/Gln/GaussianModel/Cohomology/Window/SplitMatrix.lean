import Gln.GaussianModel.Cohomology.Window.Ordinary
import Gln.GaussianModel.Cohomology.Classes.LineBundles.VectorBundleAction
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace GaussianCohomology.Window.LineBundleSumMap
open RamanujanBound RamanujanBound.Variety Function CategoryTheory TensorProduct
variable {k : Type} [Field k] {X Z : Variety k} {Λ m n m' n' : Type} [Ring Λ] [Algebra k Λ] [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] {κ : LineBundleSumMap X m n}

omit [Fintype n] in
theorem rows_smul {M : Type} [AddCommGroup M] [Module X.A M] (z : X.A) (a : Matrix m n X.A) (v) : rows M (z • a) v = z • rows M a v := by
  ext; simp [rows_apply, Finset.smul_sum, mul_smul]

theorem Split.retract (h : κ.Split) {P : Ideal X.A} [p : P.IsPrime] (r : ¬X.irr ≤ P) : ∃ z ∉ P, ∃ s : (n → X.A) →ₗ[X.A] κ.image X.O, ∀ v : κ.image X.O, s v.1 = z • v := by
  obtain ⟨z, r, s, e⟩ := h P p r
  refine ⟨z, r, (κ.hom X.O).hom.rangeRestrict ∘ₗ rows X.A s, ?_⟩
  rintro ⟨_, v, rfl⟩
  exact Subtype.ext (show rows X.A κ.mat (rows X.A s (rows X.A κ.mat v)) = z • rows X.A κ.mat v by rw [rows_rows κ.mat, rows_rows, e, rows_smul])

theorem Split.bundle (h : κ.Split) : X.Bundle (κ.image X.O) := ⟨inferInstance, fun x _ =>
  let ⟨_, r, s, e⟩ := h.retract x.relevant
  FlatOn.of_retract (S := {x}) (N := n → X.A) flatOn_of_flat (Submodule.subtype _) s (by simpa) e x rfl⟩

theorem Split.like (h : κ.Split) (q : Map Z X) (M : Z.Rep Λ) : (M.tensor (q.pull (κ.image X.O))).Like ((κ.map q).onRep M) := by
  classical
  let V := κ.image X.O
  let c (j) : q.pull V ⟶ Z.O.twist (q.deg (κ.dt j)) := q.pullDesc V _ ⟨⟨fun v => q.ring (v.1 j), fun _ _ => map_add q.ring _ _⟩, fun _ _ => map_mul q.ring _ _⟩
    fun g v hv => Z.O.mem_of_eq (q.map_mem (Mod.mem_pi.1 hv j)) (map_add ..)
  obtain ⟨φ, val⟩ : ∃ φ : M.tensor (q.pull V) ⟶ .pi fun j => M.twist (q.deg (κ.dt j)), ∀ m v j, φ (m ⊗ₜ q.toPull V v) j = q.ring (v.1 j) • m := by
    refine ⟨Rep.piLift fun j => ⟨Mod.tensorDesc _ _ _ ((LinearMap.lsmul Z.A M).comp (c j).hom).flip fun a b m hm v hv => M.smul_mem' ((c j).map_mem hv) hm,
      fun r x => x.inductionOn (fun m v => (map_smul (M.act r) (c j v : Z.A) m).symm) fun _ _ a b => by simp only [map_add, a, b]⟩, fun m v j => ?_⟩
    exact congrArg (fun a : Z.A => a • m) (show c j (q.toPull V v) = q.ring (v.1 j) by simp [c])
  have ind (A : Submodule Z.A (M.tensor (q.pull V))) (H : ∀ m v, m ⊗ₜ q.toPull V v ∈ A) (x) : x ∈ A :=
    x.inductionOn (fun m v => (q.pull V).induction (fun _ _ hv => q.pull_induction hv (by intros; rw [tmul_smul]; exact A.smul_mem _ (H ..))
      (by simp +contextual [tmul_add, add_mem])) (by simp +contextual [tmul_add, add_mem]) v) fun _ _ => add_mem
  have mem := ind (((κ.map q).repHom M).hom.range.comap φ.hom) <| by
    rintro m ⟨_, v, rfl⟩
    refine ⟨fun i => q.ring (v i) • m, funext fun j => .trans ?_ (val ..).symm⟩
    change rows M _ _ j = q.ring (rows X.A _ _ j) • m
    simp [rows_apply, Finset.sum_smul, mul_smul]
  refine Rep.like_of_isoOn (Rep.lift φ mem) (.mk (injOn_iff.2 fun x _ w o => ?_) (.of_surjective ?_))
  · obtain ⟨z, r, s, e⟩ := h.retract (q.irr_not_le x)
    let ψ : (n → M) →ₗ[Z.A] M.tensor (q.pull V) := ∑ j, (TensorProduct.mk Z.A M _).flip (q.toPull V (s (Pi.single j 1))) ∘ₗ .proj j
    refine ⟨q.ring z, r, (ind (LinearMap.eqLocus (q.ring z • .id) (ψ ∘ₗ φ.hom)) (fun m v => ?_) w).trans ((congrArg ψ congr(($o).1)).trans ψ.map_zero)⟩
    change q.ring z • m ⊗ₜ q.toPull V v = ψ (φ _)
    rw [← tmul_smul, ← map_smulₛₗ (q.toPull V), ← e, funext (val m v), pi_eq_sum_univ' (R := X.A) v.1, map_sum, map_sum, tmul_sum]
    simp only [map_smulₛₗ, tmul_smul, RingHom.id_apply, ← pi_eq_sum_univ' (R := X.A) v.1]
    simp [ψ]
  · rintro ⟨_, w, rfl⟩
    refine ⟨∑ i, w i ⊗ₜ q.toPull V ⟨_, Pi.single i 1, rfl⟩, Subtype.ext ((map_sum φ.hom ..).trans (funext fun j => (Finset.sum_apply ..).trans ?_))⟩
    refine .trans (Finset.sum_congr rfl fun i _ => (val ..).trans ?_) (rows_apply ..).symm
    change q.ring (rows X.A κ.mat (Pi.single i 1) j) • _ = _
    simp [rows_apply, Pi.single_apply]

theorem exists_tensor (κ : LineBundleSumMap X m n) (κ' : LineBundleSumMap X m' n') (M : X.Rep Λ) : ∃ f : κ.onRep (κ'.onRep M) ⟶ (κ.tensor κ').onRep M, Bijective f.hom := by
  let f : κ.onRep (κ'.onRep M) ⟶ .pi fun j => M.twist ((κ.tensor κ').dt j) :=
    ⟨⟨⟨⟨fun v j => (v.1 j.1).1 j.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun h => Mod.mem_pi.2 fun j => M.mem_of_eq (Mod.mem_pi.1 (Mod.mem_pi.1 h j.1) j.2) (add_assoc ..)⟩, fun _ _ => rfl⟩
  have e (w : m → m' → M) : f ⟨_, fun i => ⟨_, w i, rfl⟩, rfl⟩ = rows M (κ.tensor κ').mat (uncurry w) := funext fun j => by
    change (rows (rows M κ'.mat).range κ.mat _ j.1).1 j.2 = _
    simp [rows_apply, Fintype.sum_prod_type, Finset.smul_sum, mul_smul]
  refine ⟨Rep.lift f ?_, fun v w q => Subtype.ext (funext fun j => Subtype.ext (funext fun j' => congr(($q).1 (j, j')))), ?_⟩ <;> rintro ⟨_, v, rfl⟩
  · choose w q using fun i => (v i).2
    obtain rfl : (fun i => ⟨_, w i, rfl⟩) = v := funext fun i => Subtype.ext (q i)
    exact ⟨_, (e w).symm⟩
  · exact ⟨_, Subtype.ext (e (curry v))⟩

end GaussianCohomology.Window.LineBundleSumMap
