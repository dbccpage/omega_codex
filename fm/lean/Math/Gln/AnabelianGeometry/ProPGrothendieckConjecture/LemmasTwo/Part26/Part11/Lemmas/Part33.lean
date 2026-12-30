import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part34

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem extensionWeights_holds : ExtensionWeights := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 xt _ pa ι N k hN hk lm O f cf
  classical
  let F : P → ℂ_[p] := fun y => if m : y ∈ O then (f ⟨y, m⟩).toAdd else 0
  have eF : ∀ (y : P) (m : y ∈ O), F y = (f ⟨y, m⟩).toAdd := fun y m => dif_pos m
  have nF : ∀ y ∉ O, F y = 0 := fun y n => dif_neg n
  have c1 : ContinuousOn F (O : Set P) := continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp cf).congr fun y => (eF y.1 y.2).symm)
  have c2 : ContinuousOn F (O : Set P)ᶜ := continuousOn_const.congr nF
  have cF : Continuous F := continuousOn_univ.1 (Set.union_compl_self (O : Set P) ▸ c1.union_of_isClosed c2 O.isClosed O.isOpen.isClosed_compl)
  have hF : IsZeroExtendedHom O.toSubgroup F := ⟨cF, nF, fun y u y' u' => by
    rw [eF y u, eF y' u', eF _ (O.mul_mem u u'), ← toAdd_mul, ← map_mul]; rfl⟩
  have w := layer_maps_weight_zero_or_one_of_motivic p2 xt pa lm ι N k hN hk O F hF fun y o => by
    obtain rfl : y = 1 := by simpa using o
    exact (eF 1 O.one_mem).trans (congrArg Multiplicative.toAdd (map_one f))
  rw [show (fun u => (f u).toAdd) = LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : O → P) F from funext fun u => (eF u.1 u.2).symm]
  refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : _ ≤ Submodule.comap _ _) w)
  rintro ψ ⟨-, m, hm, ho, ev⟩
  exact Submodule.subset_span ⟨ho.1.comp continuous_subtype_val, fun u v => ho.2.2 _ u.2 _ v.2, m, hm, ev.mono fun e he _ u v o => (congrArg ψ o).trans (he u)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
