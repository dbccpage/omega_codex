import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.LinearFormConstant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.FreeProPInjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.SurfaceHomUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup Multiplicative
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem surfaceRelation_eq_prod_commGroup {Q : Type} [CommGroup Q] {g m : ℕ} (a b : Fin g → Q) (ξ : Fin m → Q) : rel a b ξ = ∏ j, ξ j := by
  rw [rel, fr_rel_comm, one_mul, List.prod_ofFn]

theorem map_surfaceRelation_hom {G Q : Type} [Group G] [Group Q] (T : G →* Q) {g m : ℕ} (a b : Fin g → G) (ξ : Fin m → G) :
    T (rel a b ξ) = rel (fun j => T (a j)) (fun j => T (b j)) fun j => T (ξ j) := by
  simp only [rel, map_mul, PuncturedLineInertia.ProPGroups.map_prod_ofFn, map_inv]

theorem locallyConstant_hom_ext_on_surface_generators {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {g m : ℕ} {α β : Fin g → D}
    {z : Fin m → D} (hM : MarkSys p α β z) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t t' : D →* P)
    (h : IsLocallyConstant t) (h' : IsLocallyConstant t') (h1 : ∀ j, t (α j) = t' (α j))
    (h2 : ∀ j, t (β j) = t' (β j)) (h3 : ∀ j, t (z j) = t' (z j)) : t = t' :=
  (hM.2.2.2 P hP (fun j => t' (α j)) (fun j => t' (β j)) (fun j => t' (z j))
    (by rw [← map_surfaceRelation_hom, hM.2.2.1, map_one])).unique ⟨h, h1, h2, h3⟩ ⟨h', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem exists_character_coeffs_on_cusps {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {g m : ℕ} {α β : Fin g → D}
    {z : Fin m → D} (hM : MarkSys p α β z) (d : D) : ∃ c : Fin m → ZMod p, ∀ χ : D →* Multiplicative (ZMod p),
      IsLocallyConstant χ → (∀ j, χ (α j) = 1) → (∀ j, χ (β j) = 1) →
        toAdd (χ d) = ∑ j, c j * toAdd (χ (z j)) := by
  classical
  have hp : IsPGroup p (Multiplicative (Fin m → ZMod p)) := fun u => ⟨1, by
    rw [pow_one]
    apply toAdd.injective
    ext j
    simp⟩
  let j0 : Fin m := ⟨0, hM.1⟩
  obtain ⟨u, ⟨u1, u2, u3, u4⟩, -⟩ := hM.2.2.2 _ hp (fun _ => 1) (fun _ => 1)
    (fun j => ofAdd (Pi.single j 1 - if j = j0 then 1 else 0)) (by
      rw [surfaceRelation_eq_prod_commGroup, ← ofAdd_sum]
      apply toAdd.injective
      ext l
      simp [Finset.sum_apply, Pi.single_apply])
  refine ⟨toAdd (u d), fun χ h h1 h2 => ?_⟩
  have hs : ∑ j, toAdd (χ (z j)) = 0 := by
    have := map_surfaceRelation_hom χ α β z
    rw [hM.2.2.1, map_one, surfaceRelation_eq_prod_commGroup] at this
    rw [← toAdd_prod, ← this, toAdd_one]
  let w : Multiplicative (Fin m → ZMod p) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun a => ofAdd (∑ j, toAdd a j * toAdd (χ (z j)))) fun a b => by
      simp [add_mul, Finset.sum_add_distrib, ofAdd_add]
  have e := locallyConstant_hom_ext_on_surface_generators hM (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p) χ (w.comp u) h (u1.comp w) (fun j => by simp [h1, u2])
    (fun j => by simp [h2, u3]) fun j => by
      rw [MonoidHom.comp_apply, u4]
      apply toAdd.injective
      show _ = ∑ l : Fin m, (Pi.single j 1 - if j = j0 then 1 else 0 : Fin m → ZMod p) l * toAdd (χ (z l))
      by_cases hj : j = j0 <;> simp [hj, sub_mul, Finset.sum_sub_distrib, hs, Pi.single_apply]
  exact congrArg toAdd (DFunLike.congr_fun e d)

theorem heisenberg_prod_ofFn_middle_zero (m : ℕ) : ∀ a c : Fin m → ZMod p,
    (List.ofFn fun j => (⟨a j, 0, c j⟩ : fr_H p)).prod = ⟨∑ j, a j, 0, ∑ j, c j⟩ := by
  induction m with
  | zero => intro a c; simp; rfl
  | succ m ih =>
    intro a c
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ, Fin.sum_univ_succ]
    ext <;> simp

section
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F]
  {y : ∀ v : Fin (S.r + 1), S.Fa v → D v} {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v}
  {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem exists_vertexHom_with_values_trivial_on_ker (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (a b : ∀ w, Fin (S.gv w) → P) (ξ : GraphFlag k n → P) (s : Fin k → P)
    (h1 : ∀ w, rel (a w) (b w) (fun j => ξ (S.ev w j).1) = 1)
    (h2 : ∀ e, s e * ξ (Sum.inl (e, false)) * (s e)⁻¹ * ξ (Sum.inl (e, true)) = 1) (v : Fin (S.r + 1)) :
    ∃ φ : D v →* P, IsLocallyConstant φ ∧ (∀ j, φ (α v j) = a v j) ∧ (∀ j, φ (β v j) = b v j) ∧
      (∀ j, φ (y v (S.ev v j)) = ξ (S.ev v j).1) ∧ ∀ d, i v d = 1 → φ d = 1 := by
  choose φ hφ using fun w => ((hV w).2.2.2.2 P hP (a w) (b w) _ (h1 w)).exists
  have hy : ∀ w (f : S.Fa w), φ w (y w f) = ξ f.1 := fun w f => by
    obtain ⟨j, rfl⟩ := (S.ev w).surjective f
    exact (hφ w).2.2.2 j
  obtain ⟨q, ⟨-, -, q1, -⟩, -⟩ := hU.2.2 P hP φ s (fun w => (hφ w).1) fun e => by
    rw [hy, hy]
    exact h2 e
  refine ⟨φ v, (hφ v).1, (hφ v).2.1, (hφ v).2.2.1, (hφ v).2.2.2, fun d hd => ?_⟩
  have := q1 v d
  rw [hd, map_one] at this
  exact conj_eq_one_iff.1 this.symm
end

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
