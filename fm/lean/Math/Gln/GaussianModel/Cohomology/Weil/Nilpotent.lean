import Gln.GaussianModel.Cohomology.Weil.FrobeniusDegree
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Product
import Gln.GaussianModel.Cohomology.Motive.ScalarExtension
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Frames

namespace GaussianCohomology.Weil

open RamanujanBound Variety CategoryTheory GaussianFoundations.Laurent ClassSpace

variable {k : Type} [Field k] (R : Type) [OpField R] [Algebra k R] {X : Variety k} [X.Projective] [X.IsSmooth] {q d : ℕ}

theorem isNilpotent_ord_sub {V : X.Mod} {r : ℕ} (h : X.BundleOfRank V r) : IsNilpotent (ord R V - r) := by
  refine nilpotent_iff_mem_prime.2 fun P prime => by_contra fun out => ?_
  have := h.finite
  have add := isAdditive_ord (X := X) R
  suffices ∀ (Z : TopologicalSpace.Closeds X.Point) (N : X.Mod), N.IsCoherentSupportedIn Z → ord R N ∈ P from P.one_notMem (this ⊤ X.O (.of_finite le_top))
  intro Z
  induction Z using WellFoundedLT.induction with | _ Z ih =>
  intro N o
  obtain e | ⟨x, hx⟩ := (Z : Set X.Point).eq_empty_or_nonempty
  · exact add.null (e ▸ o).null ▸ P.zero_mem
  obtain ⟨s, ns, ⟨F⟩⟩ := h.flat.exists_frame (x := x) trivial
  replace ih := ih (Z ⊓ ⟨s.chartᶜ, s.isOpen_chart.isClosed_compl⟩) (inf_lt_left.2 fun l => l hx ns)
  have free (g : Fin (x.freeRank V) → X.G) : ord R (X.free g) - r ∈ P := by
    rw [add.of_bijective (W := .pi fun i => X.O.twist (g i)) (.of_finite le_top) ⟨Finsupp.lcoeFun, fun h i _ => Mod.mem_free.1 h i⟩
      Finsupp.equivFunOnFinite.bijective, add.pi fun _ => .of_finite le_top, show (r : ClassSpace X R) = ∑ _ : Fin (x.freeRank V), 1 by simp [h.rank],
      ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => sub_mem_comm_iff.1 (prime.mem_of_pow_mem (X.dim + 1) ?_)
    have (n : ℕ) : (1 - ord R (X.O.twist (g i))) ^ n = ((1 - twist (g i)) ^ n : ClassSpace X R →L[ℝ] _) 1 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', ih, sub_mul, one_mul, ← twist_ord, ord_O, ← twist_eq_mul]; rfl
    rw [this, one_sub_twist_pow _ (Nat.lt_succ_self _)]
    exact P.zero_mem
  let u := Mod.tensorMap (𝟙 N) F.toFree
  have i : X.IsoOn s.chart u.hom := F.isoOn.lTensor N
  have a := o.tensor_right (W := V) .of_finite
  have b := o.tensor_right (W := X.free fun i => s.deg - F.deg i) .of_finite
  have m := sub_mem (ih (Mod.ker u) ⟨(a.sub _).1, Set.subset_inter (a.sub _).2 (injOn_iff_disjoint.1 i.inj).subset_compl_left⟩)
    (ih (Mod.coker u) ⟨(b.quot _).1, Set.subset_inter (b.quot _).2 (surjOn_iff_disjoint.1 i.surj).subset_compl_left⟩)
  rw [add.ker_sub_coker (a.mono le_top) (b.mono le_top), ← ord_mul_bundle o.1 h.toBundle, ← ord_mul_bundle o.1 bundle_of_flat] at m
  refine (prime.mem_or_mem ?_).resolve_right out
  convert add_mem m (P.mul_mem_left (ord R N) (free fun i => s.deg - F.deg i)) using 1
  ring

theorem isNilpotent_push [PerfectField k] {Φ : Map X X} (h : Φ.IsFrobenius q) (p : X.PureDim d) : IsNilpotent (push Φ (1 : ClassSpace X R) - (q ^ d : ℕ)) := by
  have := h.linear
  rw [← ord_O, push_ord_of_le Φ h.affine.out .of_finite]
  exact isNilpotent_ord_sub R (h.bundleOfRank p)

theorem isNilpotent_push_frob {F : Type} [Field F] [Fintype F] [Algebra F k] {X₀ : Variety F} [X₀.Projective] [X₀.IsSmooth] (p : X₀.PureDim d) :
    IsNilpotent (push (X₀.frob k) (1 : ClassSpace _ R) - (Fintype.card F ^ d : ℕ)) := by
  let _ := Algebra.compHom R (algebraMap F k)
  have c : (X₀.extendMap k).Changes (OpHom.id R).toRingHom := (ground_extend k X₀).changes _ fun _ => rfl
  let T : ClassSpace X₀ R →+* ClassSpace (X₀.extend k) R := .mk' ⟨⟨change (X₀.extendMap k) (OpHom.id R).toRingHom, change_one c⟩, change_mul c⟩ (map_add (change _ _))
  have := (isNilpotent_push R X₀.isFrobenius_qPowerFrobenius p).map T
  rwa [map_sub, map_natCast, show T _ = _ from change_push c c X₀.qPowerFrobenius (X₀.frob k) (Map.extendMap_toExtend _).symm 1, change_one c] at this

end GaussianCohomology.Weil
