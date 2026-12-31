import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V]

theorem isPGroup_multiplicative_zmod_prime₂ : IsPGroup p (Multiplicative (ZMod p)) := by
  apply IsPGroup.of_card (n := 1)
  rw [pow_one]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

theorem a3_free_of_sys {R : ℕ} (v : Fin R → (⊤ : Subgroup V)) (hv : FreeSys p ⊤ R v) :
    a3_Free p (fun i => (v i : V)) := by
  intro P _ _ hP α
  obtain ⟨t, ⟨ht0, ht1⟩, htu⟩ := hv P hP α
  refine ⟨t.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom,
    ⟨ht0.comp_continuous (by
      show Continuous fun y : V => (⟨y, Subgroup.mem_top _⟩ : (⊤ : Subgroup V))
      exact Continuous.subtype_mk continuous_id _), fun i => ht1 i⟩, ?_⟩
  rintro t1 ⟨h10, h11⟩
  have := htu (t1.comp (Subgroup.subtype ⊤)) ⟨h10.comp_continuous continuous_subtype_val, h11⟩
  rw [← this]
  rfl

theorem a3_sys_of_free {R : ℕ} (x : Fin R → V) (hx : a3_Free p x) :
    FreeSys p ⊤ R (fun i => (⟨x i, Subgroup.mem_top _⟩ : (⊤ : Subgroup V))) := by
  intro P _ _ hP α
  obtain ⟨t, ⟨ht0, ht1⟩, htu⟩ := hx P hP α
  refine ⟨t.comp (Subgroup.subtype ⊤), ⟨ht0.comp_continuous continuous_subtype_val, ht1⟩, ?_⟩
  rintro t1 ⟨h10, h11⟩
  have := htu (t1.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom)
    ⟨h10.comp_continuous (by
      show Continuous fun y : V => (⟨y, Subgroup.mem_top _⟩ : (⊤ : Subgroup V))
      exact Continuous.subtype_mk continuous_id _), h11⟩
  rw [← this]
  rfl

theorem a3_free_reindex {ι κ : Type} (e : κ ≃ ι) (x : ι → V) (hx : a3_Free p x) :
    a3_Free p (fun k => x (e k)) := by
  intro P _ _ hP α
  obtain ⟨t, ⟨ht0, ht1⟩, htu⟩ := hx P hP (fun i => α (e.symm i))
  refine ⟨t, ⟨ht0, fun k => by rw [ht1, Equiv.symm_apply_apply]⟩, ?_⟩
  rintro t1 ⟨h10, h11⟩
  exact htu t1 ⟨h10, fun i => by
    have := h11 (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this⟩

variable {ι : Type} (x : ι → V) (hx : a3_Free p x)
include hx

theorem a3_uniq {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t t' : V →* P)
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (h : ∀ i, t (x i) = t' (x i)) :
    t = t' := by
  obtain ⟨t0, -, htu⟩ := hx P hP (fun i => t (x i))
  rw [htu t ⟨ht, fun _ => rfl⟩, htu t' ⟨ht', fun i => (h i).symm⟩]

theorem a3_hom (ξ : ι → ZMod p) : ∃ l ∈ locallyConstantHomsZMod p V, ∀ i, l (x i) = ξ i := by
  obtain ⟨t, ⟨ht0, ht1⟩, -⟩ := hx (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod_prime₂ p)
    (fun i => Multiplicative.ofAdd (ξ i))
  refine ⟨fun v => Multiplicative.toAdd (t v), ⟨ht0.comp _, fun a b => ?_⟩, fun i => ?_⟩
  · show Multiplicative.toAdd (t (a * b)) = _
    rw [map_mul, toAdd_mul]
  · show Multiplicative.toAdd (t (x i)) = _
    rw [ht1, toAdd_ofAdd]

theorem a3_hom_uniq (l l' : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) (hl' : l' ∈ locallyConstantHomsZMod p V)
    (h : ∀ i, l (x i) = l' (x i)) : l = l' := by
  have mk : ∀ l : V → ZMod p, l ∈ locallyConstantHomsZMod p V → ∃ t : V →* Multiplicative (ZMod p),
      IsLocallyConstant t ∧ ∀ v, t v = Multiplicative.ofAdd (l v) := by
    intro l hl
    exact ⟨MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v)) (fun a b => by
      rw [hl.2, ofAdd_add]), hl.1.comp Multiplicative.ofAdd, fun v => rfl⟩
  obtain ⟨t, ht0, ht1⟩ := mk l hl
  obtain ⟨t', ht0', ht1'⟩ := mk l' hl'
  have := a3_uniq p x hx (isPGroup_multiplicative_zmod_prime₂ p) t t' ht0 ht0' (fun i => by rw [ht1, ht1', h])
  funext v
  have h2 := ht1 v
  rw [this, ht1'] at h2
  exact (Multiplicative.ofAdd.injective h2).symm

theorem a3_gen {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t : V →* P)
    (ht : IsLocallyConstant t) (v : V) : t v ∈ Subgroup.closure (Set.range fun i => t (x i)) := by
  set A := Subgroup.closure (Set.range fun i => t (x i)) with hA
  obtain ⟨t0, ⟨h0, h1⟩, -⟩ := hx A (hP.to_subgroup A)
    (fun i => ⟨t (x i), Subgroup.subset_closure ⟨i, rfl⟩⟩)
  have := a3_uniq p x hx hP t (A.subtype.comp t0) ht (h0.comp A.subtype) (fun i => by
    show t (x i) = ((t0 (x i) : A) : P)
    rw [h1])
  rw [this]
  exact (t0 v).2

theorem a3_heis (l l' : V → ZMod p) (hl : l ∈ locallyConstantHomsZMod p V) (hl' : l' ∈ locallyConstantHomsZMod p V) :
    ∃ T : V → ZMod p, IsLocallyConstant T ∧ (∀ a b, T (a * b) = T a + T b + l a * l' b) ∧
      ∀ i, T (x i) = 0 := by
  have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_finite p
  obtain ⟨t, ⟨ht0, ht1⟩, -⟩ := hx (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_Heis p) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_pgroup p)
    (fun i => ⟨l (x i), l' (x i), 0⟩)
  have ha : (fun v => (t v).a) = l := by
    apply a3_hom_uniq p x hx _ _ ⟨ht0.comp _, fun a b => ?_⟩ hl (fun i => by
      show (t (x i)).a = _
      rw [ht1])
    show (t (a * b)).a = (t a).a + (t b).a
    rw [map_mul, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_mul]
  have hb : (fun v => (t v).b) = l' := by
    apply a3_hom_uniq p x hx _ _ ⟨ht0.comp _, fun a b => ?_⟩ hl' (fun i => by
      show (t (x i)).b = _
      rw [ht1])
    show (t (a * b)).b = (t a).b + (t b).b
    rw [map_mul, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_mul]
  refine ⟨fun v => (t v).c, ht0.comp _, fun a b => ?_, fun i => by
    show (t (x i)).c = 0
    rw [ht1]⟩
  show (t (a * b)).c = _
  rw [map_mul, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_heis_mul, ← ha, ← hb]
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
