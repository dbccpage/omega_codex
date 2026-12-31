import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main

open Finset Filter Function Gaussian Discrete Discrete.PartitionProfile
open scoped NNReal

noncomputable section
namespace Products

def joinCoeffs : (Site →₀ ℝ) × (Site →₀ ℝ) →ₗ[ℝ] (Site →₀ ℝ) :=
  (rotateCoeffs (Pi.single 0 1)).coprod (rotateCoeffs (Pi.single 1 1))

theorem siteVariance_joinCoeffs (ξ η) :
    siteVariance (joinCoeffs (ξ, η)) = siteVariance ξ + siteVariance η := by
  rw [show joinCoeffs (ξ, η) = ξ.embDomain (siteCopy 0) + η.embDomain (siteCopy 1) by
    simp [joinCoeffs, rotateCoeffs_eq], siteVariance,
    Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy, Finsupp.sum_embDomain,
    Finsupp.sum_embDomain]
  rfl

theorem ofCoeffs_joinCoeffs (ξ η t) : ofCoeffs (joinCoeffs (ξ, η)) t =
    ⨅ a, ((![ofCoeffs ξ, ofCoeffs η] a) t).comap (restrictCopy a) := by
  ext ω ω'
  rw [ofCoeffs_iff, forall_site, Setoid.iInf_iff]
  refine forall_congr' (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine .trans (forall_congr' fun n => imp_congr_left ?_) ofCoeffs_iff.symm <;>
    simp [joinCoeffs, rotateCoeffs_apply]

def join (x y : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((![x, y] a) t).comap (restrictCopy a)
  exists_coeffs := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨g', η, rfl⟩ := y.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_iInf_comap ![g, g']
    refine ⟨k, joinCoeffs (ξ, η), funext fun t => ?_⟩
    show _ = k • ofCoeffs (joinCoeffs (ξ, η)) t
    rw [ofCoeffs_joinCoeffs, moved]
    exact iInf_congr (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem join_iff {x y t ω ω'} : join x y t ω ω' ↔
    x t (restrictCopy 0 ω) (restrictCopy 0 ω') ∧ y t (restrictCopy 1 ω) (restrictCopy 1 ω') :=
  Setoid.iInf_iff.trans Fin.forall_fin_two

theorem join_ofCoeffs (ξ η) : join (ofCoeffs ξ) (ofCoeffs η) = ofCoeffs (joinCoeffs (ξ, η)) :=
  PartitionProfile.ext (funext fun t => (ofCoeffs_joinCoeffs ξ η t).symm)

theorem exists_smul_join (g g' : LocalPerm) :
    ∃ k : LocalPerm, ∀ x y, join (g • x) (g' • y) = k • join x y := by
  obtain ⟨k, moved⟩ := exists_smul_iInf_comap ![g, g']
  refine ⟨k, fun x y => PartitionProfile.ext (funext fun t => .symm ((moved _).trans ?_))⟩
  exact iInf_congr (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

theorem smul_join (c : ℝ≥0) (x y) : c • join x y = join (c • x) (c • y) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  obtain ⟨k, hk⟩ := exists_smul_join g g'
  simp only [← localPerm_nnreal_smul_comm, hk, ← ofCoeffs_smul, join_ofCoeffs]
  rw [← Prod.smul_mk, LinearMap.map_smul_of_tower]

@[simp] theorem join_zero_zero : join 0 0 = 0 := by simpa using (smul_join 0 0 0).symm

theorem rotate_eq_join (c x) : rotate c x = join (c 0 • x) (c 1 • x) :=
  PartitionProfile.ext (funext fun _ => iInf_congr (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

theorem copy_zero_smul (x : PartitionProfile) : Symmetry.copy 0 • x = join x 0 :=
  (rotate_eq_join ..).trans (by simp)

theorem copy_one_smul (x : PartitionProfile) : Symmetry.copy 1 • x = join 0 x :=
  (rotate_eq_join ..).trans (by simp)

variable {α : Type}

def Alike (x y : α → PartitionProfile) : Prop := ∃ g : LocalPerm, ∀ i, g • x i = y i

variable {x y z w : α → PartitionProfile}

theorem Alike.of_eq (h : ∀ i, x i = y i) : Alike x y := ⟨1, h⟩

theorem Alike.refl (x : α → PartitionProfile) : Alike x x := .of_eq fun _ => rfl

theorem Alike.symm : Alike x y → Alike y x | ⟨g, h⟩ => ⟨g⁻¹, by simp [← h]⟩

theorem Alike.trans : Alike x y → Alike y z → Alike x z
  | ⟨g, h⟩, ⟨k, h'⟩ => ⟨k * g, by simp [mul_smul, h, h']⟩

theorem Alike.smul (c : ℝ≥0) : Alike x y → Alike (c • x ·) (c • y ·)
  | ⟨g, h⟩ => ⟨g, by simp [localPerm_nnreal_smul_comm, h]⟩

protected theorem Alike.join :
    Alike x y → Alike z w → Alike (fun i => join (x i) (z i)) fun i => join (y i) (w i)
  | ⟨g, h⟩, ⟨g', h'⟩ => (exists_smul_join g g').imp fun _ hk i => by rw [← hk, h, h']

variable [Finite α] (x y z w)

theorem alike_join_zero : Alike x fun i => join (x i) 0 :=
  (eventually_all.2 fun i => eventually_smul_eq_copy 0 (x i)).exists.imp fun _ h i =>
    (h i).trans (copy_zero_smul _)

theorem alike_zero_join : Alike x fun i => join 0 (x i) :=
  (eventually_all.2 fun i => eventually_smul_eq_copy 1 (x i)).exists.imp fun _ h i =>
    (h i).trans (copy_one_smul _)

theorem alike_medial : Alike (fun i => join (join (x i) (y i)) (join (z i) (w i)))
    fun i => join (join (x i) (z i)) (join (y i) (w i)) := by
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  have copies (a b ω) :
      restrictCopy b (restrictCopy a (relabel e ω)) = restrictCopy a (restrictCopy b ω) :=
    funext fun n => symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  have onto : Surjective (relabelSite e) := surjective_id.prodMap e.surjective
  refine (eventually_all.2 fun i => eventually_smul_eq_of_relabel e fun t ω ω' => ?_).exists
  simp [join_iff, copies, onto.range_eq, and_and_and_comm]

theorem alike_comm : Alike (fun i => join (x i) (y i)) fun i => join (y i) (x i) :=
  ((alike_zero_join x).join (alike_join_zero y)).trans <| (alike_medial 0 x y 0).trans
    ((alike_zero_join y).join (alike_join_zero x)).symm

theorem alike_assoc :
    Alike (fun i => join (join (x i) (y i)) (z i)) fun i => join (x i) (join (y i) (z i)) :=
  ((Alike.refl _).join (alike_zero_join z)).trans <| (alike_medial x y 0 z).trans
    ((alike_join_zero x).symm.join (.refl _))

end Products
