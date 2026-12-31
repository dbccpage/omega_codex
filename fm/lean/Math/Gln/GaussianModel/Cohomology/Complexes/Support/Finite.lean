import Gln.GaussianModel.Cohomology.Complexes.Support.Nilpotence
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Main

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety Cx
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {A B C E F : Cx X R} {x : X.Point}

private theorem free_kills {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Finite R V] [Module.Projective R V] {a : X.G}
    (h : x ∉ X.supp ((Γ X R).obj E)) (u : (of X R).obj (X.freeOn R V a) ⟶ E) : ∃ s : X.Form, s.val ∉ x.ideal ∧ Kills s u := by
  obtain ⟨n, v, e⟩ := Module.Finite.exists_fin (R := R) (M := V)
  let p : V →ₗ[R] (Γ X R).obj E := ⟨⟨fun v => sec u ((1 : X.A) ⊗ₜ v), fun _ _ => by rw [TensorProduct.tmul_add, map_add]⟩, fun r v => (sec u).comm r ((1 : X.A) ⊗ₜ v)⟩
  obtain ⟨s, m, z⟩ := (Mod.pi fun _ : Fin n => ((Γ X R).obj E).toMod).notMem_supp.1 (by rw [supp_pi]; simp [h] : x ∉ _) (p ∘ v)
  have : CategoryTheory.Projective ((X.freeOn R V a).twist (-s.deg)) := .of_iso ((X.O.times R V).twistTwist a _ _ rfl).symm inferInstance
  have z : s.val • p = 0 := LinearMap.ext_on_range e fun i => congrFun z i
  refine ⟨s, m, kills_of_sec fun l => l.inductionOn (fun (c : X.A) v => ?_) fun _ _ p q => by rw [map_add, smul_add, p, q, add_zero]⟩
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, smul_comm]; exact smul_eq_zero_of_right _ congr($z v)

private theorem cell_kills {b : ℕ} (c : A.Cellular b) (h : ∀ j, x ∉ X.supp ((H X R j).obj E)) (a : X.G) (u : (twist X R a).obj A ⟶ E) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ Kills s u := by
  induction c generalizing a with
  | zero z => exact ⟨1, x.ideal.one_notMem, .of_zero _ ((Functor.map_isZero _ z).eq_of_src ..)⟩
  | @ext A B C T _ _ p q =>
    obtain ⟨f, g, T⟩ := T.map (twist X R a)
    obtain ⟨s, m, z⟩ := p a (f ≫ u)
    obtain ⟨w, e⟩ := (T.map (twist X R (-s.deg))).desc (mulFormInto s _ ≫ u) (by rw [← kills_iff_mulFormInto.1 z, reassoc_of% mulFormInto_comp f, mulFormInto, Category.assoc])
    obtain ⟨t, n, z⟩ := q _ ((twistAdd X R a _ _ rfl).inv.app C ≫ w)
    exact ⟨s * t, x.isPrime.mul_notMem m n, kills_mul.2 (e ▸ ((kills_iso_comp _).1 z).left _)⟩
  | @free V _ _ _ _ _ _ t j _ =>
    let L := X.freeOn R V (-(t • X.pol))
    have e : (of X R).obj (X.freeOn R V (-(t • X.pol) + a)) ≅ ((twist X R a).obj (((of X R).obj L)⟦-j⟧))⟦j⟧ :=
      (of X R).mapIso ((X.O.times R V).twistTwist _ a _ rfl).symm ≪≫ ((twistOf X R a).app L).symm ≪≫ (twist X R a).mapIso (shiftNegShift _ j).symm ≪≫
        ((twist X R a).commShiftIso j).app _
    simpa only [← mem_ann, ann_iso_comp, ann_shift] using free_kills (h j) (e.hom ≫ u⟦j⟧')

theorem supp_eq (h : isFin _ E) : E.supp = ⋃ j, X.supp ((H X R j).obj E) := by
  refine subset_antisymm (fun x m => by_contra fun n => ?_) (Set.iUnion_subset fun j => supp_subset_zeros (ann_le_annihilator E j))
  obtain ⟨N, d⟩ := exists_degrees h
  obtain ⟨_, _, _, r⟩ := exists_resolution X 0 N (-N - 1)
  obtain ⟨A, G, ⟨f, g, T⟩, c, -, l⟩ := r R E (fun _ _ j _ => (d j (by grind)).2 _) (cohomologyLength_ne_top h)
  obtain ⟨s, n, z⟩ := cell_kills c (by simpa using n) 0 ((twistZero X R).hom.app A ≫ f)
  obtain ⟨w, e⟩ := T.desc _ (kills_iff_times.1 ((kills_iso_comp _).1 z))
  refine n (m (mem_ann.2 (kills_iff_times.2 ?_)))
  rw [← e, Derived.perp (-N - 1) (fun j _ => l.exactAt (by grind))
    (fun j _ => exactAt_of_cohomologyLength_eq_zero (a := 0) X.polarises_pol (.of_forall fun _ => (cohomologyLength_twist ..).trans ((d j (by grind)).2 _))) w, comp_zero, comp_zero]

theorem supp_ext (t : IsExt A B C) : B.supp ⊆ C.supp ∪ A.supp := (zeros_anti (ann_ext t)).trans zeros_mul.le

@[simp] theorem supp_shift (E : Cx X R) (n : ℤ) : Derived.supp (E⟦n⟧) = E.supp := congrArg X.zeros (ann_id_shift E n)

theorem supp_iso (e : E ≅ F) : E.supp = F.supp := congrArg X.zeros (ann_congr e)

theorem supp_of_isZero (z : IsZero E) : E.supp = ∅ := by simp [Derived.supp, z.eq_zero_of_src (𝟙 E)]

theorem isZero_of_supp (h : E.supp = ∅) : IsZero E := Derived.isZero_iff_exactAt.2 fun j => exactAt_iff.2 <| negligible_of_torsion <|
  (Mod.null_iff _).2 (Set.subset_eq_empty (supp_subset_zeros (ann_le_annihilator E j)) h)

theorem supp_subset_push (f : Map Y X) [f.Linear] [Immersion f] {P : Cx Y R} (h : isFin _ P) : P.supp ⊆ f.pt ⁻¹' ((push R f).obj P).supp := by
  rw [supp_eq h, Derived.supp, ← f.zeros_map]
  exact Set.iUnion_subset fun j => supp_H_subset fun i _ _ => (le_annAt_push f).1 (ann_le_annAt _ i)

end GaussianCohomology.Cut
