import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.LinearCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def basis_Free (X : Type) [Group X] [TopologicalSpace X] (R : ℕ) (a : Fin R → X) : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin R → P,
    ∃! t : X →* P, IsLocallyConstant t ∧ ∀ i, t (a i) = α i

theorem basis_free_map {X Y : Type} [Group X] [TopologicalSpace X] [Group Y] [TopologicalSpace Y]
    (e : X ≃* Y) (he : Continuous e) (he' : Continuous e.symm) {R : ℕ} (a : Fin R → X)
    (h : basis_Free p X R a) : basis_Free p Y R (fun j => e (a j)) := by
  intro P _ _ hP α
  obtain ⟨t, ⟨ht, hta⟩, hu⟩ := h P hP α
  refine ⟨t.comp e.symm.toMonoidHom, ⟨ht.comp_continuous he', fun i => ?_⟩, ?_⟩
  · show t (e.symm (e (a i))) = α i
    rw [MulEquiv.symm_apply_apply, hta]
  · rintro t' ⟨h1, h2⟩
    have := hu (t'.comp e.toMonoidHom) ⟨h1.comp_continuous he, h2⟩
    ext y
    rw [← this]
    show t' y = t' (e (e.symm y))
    rw [MulEquiv.apply_symm_apply]

theorem multiplicative_zmod_isPGroup₂ : IsPGroup p (Multiplicative (ZMod p)) := by
  apply IsPGroup.of_card (n := 1)
  rw [pow_one]
  exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)

section
variable {X : Type} [Group X] [TopologicalSpace X]

def basis_toHom (l : X → ZMod p) (h : ∀ x y, l (x * y) = l x + l y) :
    X →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) (fun x y => by rw [h]; rfl)

theorem basis_toHom_apply (l : X → ZMod p) (h : ∀ x y, l (x * y) = l x + l y) (x : X) :
    basis_toHom p l h x = Multiplicative.ofAdd (l x) := rfl

theorem basis_toHom_lc (l : X → ZMod p) (hl : l ∈ locallyConstantHomsZMod p X) :
    IsLocallyConstant (basis_toHom p l hl.2) := hl.1.comp Multiplicative.ofAdd

theorem basis_ofHom_mem (t : X →* Multiplicative (ZMod p)) (ht : IsLocallyConstant t) :
    (fun x => Multiplicative.toAdd (t x)) ∈ locallyConstantHomsZMod p X :=
  ⟨ht.comp Multiplicative.toAdd, fun x y => by
    show Multiplicative.toAdd (t (x * y)) = _
    rw [map_mul]; rfl⟩

theorem basis_free_zero {R : ℕ} {a : Fin R → X} (h : basis_Free p X R a) (l : X → ZMod p)
    (hl : l ∈ locallyConstantHomsZMod p X) (h0 : ∀ j, l (a j) = 0) : l = 0 := by
  obtain ⟨t0, -, hu⟩ := h _ (multiplicative_zmod_isPGroup₂ p) (fun _ => 1)
  have h1 := hu (basis_toHom p l hl.2) ⟨basis_toHom_lc p l hl, fun i => by
    rw [basis_toHom_apply, h0]; rfl⟩
  have h2 := hu 1 ⟨IsLocallyConstant.const 1, fun i => rfl⟩
  funext x
  have := congrArg (fun f : X →* Multiplicative (ZMod p) => Multiplicative.toAdd (f x))
    (h1.trans h2.symm)
  exact this

theorem basis_free_interp {R : ℕ} {a : Fin R → X} (h : basis_Free p X R a) (α : Fin R → ZMod p) :
    ∃ l ∈ locallyConstantHomsZMod p X, ∀ j, l (a j) = α j := by
  obtain ⟨t, ⟨ht, hta⟩, -⟩ := h _ (multiplicative_zmod_isPGroup₂ p) (fun j => Multiplicative.ofAdd (α j))
  exact ⟨_, basis_ofHom_mem p t ht, fun j => by rw [hta]; rfl⟩

theorem basis_free_fin {R : ℕ} {a : Fin R → X} (h : basis_Free p X R a) :
    FiniteDimensional (ZMod p) (locallyConstantHomsZMod p X) :=
  (basis_fin_le p _ a (basis_free_zero p h)).1

theorem basis_free_finrank {R : ℕ} {a : Fin R → X} (h : basis_Free p X R a) :
    Module.finrank (ZMod p) (locallyConstantHomsZMod p X) = R := by
  rw [basis_fin_eq p _ a (basis_free_zero p h) (basis_free_interp p h), Fintype.card_fin]

variable [IsTopologicalGroup X] [CompactSpace X]

theorem basis_eq_of_sep (hP : ProP p X) {ι : Type} (v' : ι → X)
    (hs : ∀ l ∈ locallyConstantHomsZMod p X, (∀ j, l (v' j) = 0) → l = 0) {P : Type} [Group P] (t t' : X →* P)
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (h : ∀ j, t (v' j) = t' (v' j)) :
    t = t' := by
  by_contra hne
  let E : Subgroup X := MonoidHom.eqLocus t t'
  have hEo : IsOpen (E : Set X) := (ht.prodMk ht') {q | q.1 = q.2}
  have hE : ¬ (⊤ : Subgroup X) ≤ E := fun hle => hne (MonoidHom.ext fun x => hle (Subgroup.mem_top x))
  obtain ⟨U', hEU, ⟨-, ch, hlc, hsurj, hker⟩, -⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.exists_indexPKernel_ge_of_proper_open hP ⊤ E hEo le_top hE
  have hl : (fun x : X => Multiplicative.toAdd (ch ⟨x, Subgroup.mem_top x⟩)) ∈ locallyConstantHomsZMod p X :=
    ⟨(hlc.comp_continuous (continuous_id.subtype_mk _)).comp Multiplicative.toAdd, fun x y => by
      have : (⟨x * y, Subgroup.mem_top _⟩ : (⊤ : Subgroup X)) =
        ⟨x, Subgroup.mem_top _⟩ * ⟨y, Subgroup.mem_top _⟩ := rfl
      show Multiplicative.toAdd (ch ⟨x * y, Subgroup.mem_top _⟩) = _
      rw [this, map_mul]; rfl⟩
  have h0 := hs _ hl (fun j => by
    have : ch ⟨v' j, Subgroup.mem_top _⟩ = 1 := (hker ⟨v' j, Subgroup.mem_top _⟩).1 (hEU (h j))
    show Multiplicative.toAdd (ch ⟨v' j, Subgroup.mem_top _⟩) = 0
    rw [this]; rfl)
  obtain ⟨z, hz⟩ := hsurj (Multiplicative.ofAdd 1)
  have h1 : Multiplicative.toAdd (ch ⟨z.1, Subgroup.mem_top _⟩) = 0 := congrFun h0 z.1
  have h2 : (⟨z.1, Subgroup.mem_top _⟩ : (⊤ : Subgroup X)) = z := rfl
  rw [h2, hz] at h1
  exact one_ne_zero h1

theorem basis_free_of_sep (hP : ProP p X) {R : ℕ} {v : Fin R → X} (hv : basis_Free p X R v)
    (v' : Fin R → X) (hs : ∀ l ∈ locallyConstantHomsZMod p X, (∀ j, l (v' j) = 0) → l = 0) :
    basis_Free p X R v' := by
  intro P _ _ hPP α
  choose T hT using fun c : Fin R → P => (hv P hPP c).exists
  let Φ : (Fin R → P) → (Fin R → P) := fun c j => T c (v' j)
  have hinj : Function.Injective Φ := by
    intro c c' h
    have := basis_eq_of_sep p hP v' hs (T c) (T c') (hT c).1 (hT c').1 (fun j => congrFun h j)
    funext i
    rw [← (hT c).2 i, this, (hT c').2 i]
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.1 hinj α
  refine ⟨T c, ⟨(hT c).1, fun j => congrFun hc j⟩, ?_⟩
  rintro t' ⟨h1, h2⟩
  exact basis_eq_of_sep p hP v' hs t' (T c) h1 (hT c).1
    (fun j => by rw [h2]; exact (congrFun hc j).symm)
end

theorem basis_main : AdaptedBasisExists p := by
  intro V _ _ _ _ _ _ hP R v hv
  have hv' : basis_Free p V R (fun j => (v j : V)) :=
    basis_free_map p Subgroup.topEquiv continuous_subtype_val (continuous_id.subtype_mk _) v hv
  constructor
  · intro v' hs
    have h1 := basis_free_of_sep p hP hv' (fun j => (v' j : V)) hs
    exact basis_free_map p Subgroup.topEquiv.symm (continuous_id.subtype_mk _)
      continuous_subtype_val _ h1
  · intro m y hy
    have hfd := basis_free_fin p hv'
    have hR := basis_free_finrank p hv'
    let ev := basis_ev p (locallyConstantHomsZMod p V) y
    have hsurj : Function.Surjective ev := by
      intro ξ
      obtain ⟨l, hl, h⟩ := hy ξ
      exact ⟨⟨l, hl⟩, funext h⟩
    have e1 := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, hR] at e1
    obtain ⟨u, hu⟩ := basis_sep p (X := V) _ (LinearMap.ker ev)
      ((locallyConstantHomsZMod p V).subtype.comp (LinearMap.ker ev).subtype)
      (Subtype.val_injective.comp Subtype.val_injective) rfl
    refine ⟨_, u, by omega, ?_⟩
    intro l hl h1 h2
    have hm : (⟨l, hl⟩ : locallyConstantHomsZMod p V) ∈ LinearMap.ker ev := funext h2
    have := hu ⟨⟨l, hl⟩, hm⟩ h1
    exact congrArg (fun z : LinearMap.ker ev => ((z : locallyConstantHomsZMod p V) : V → ZMod p)) this

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis
