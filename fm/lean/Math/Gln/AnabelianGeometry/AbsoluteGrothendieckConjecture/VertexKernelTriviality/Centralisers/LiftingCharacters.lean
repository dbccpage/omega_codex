import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.IsotropicCharacters

namespace AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g : ℕ} {α β : Fin g → V}

theorem exists_locallyConstant_hom_of_rel_eq_one (h : ProfiniteSurfaceGroupLocal.PreAll α β (nil V)) {P : Type} [Group P] [Finite P] (a b : Fin g → P)
    (hr : rel a b (nil P) = 1) : ∃ s : V →* P, IsLocallyConstant s ∧ (∀ i : Fin g, s (α i) = a i) ∧
      ∀ i : Fin g, s (β i) = b i := by
  obtain ⟨s, h1, h2, h3, -⟩ := (h.2 P a b (nil P) hr).exists
  exact ⟨s, h1, h2, h3⟩

theorem locallyConstant_hom_ext_generators (h : ProfiniteSurfaceGroupLocal.PreAll α β (nil V)) {P : Type} [CommGroup P] [Finite P] (s t : V →* P)
    (hs : IsLocallyConstant s) (ht : IsLocallyConstant t) (h1 : ∀ i : Fin g, s (α i) = t (α i))
    (h2 : ∀ i : Fin g, s (β i) = t (β i)) : s = t :=
  (h.2 P (fun i => t (α i)) (fun i => t (β i)) (nil P) (ce0_relativeCochain _ _)).unique ⟨hs, h1, h2, fun c => c.elim0⟩
    ⟨ht, fun _ => rfl, fun _ => rfl, fun c => c.elim0⟩

theorem exists_locallyConstant_lift_of_surjective (h : ProfiniteSurfaceGroupLocal.PreAll α β (nil V)) {P R : Type} [CommGroup P] [CommGroup R] [Finite P] [Finite R]
    (π : P →* R) (hπ : Function.Surjective π) (t : V →* R) (ht : IsLocallyConstant t) :
    ∃ s : V →* P, IsLocallyConstant s ∧ ∀ v : V, π (s v) = t v := by
  choose r hr using hπ
  obtain ⟨s, h1, h2, h3⟩ := exists_locallyConstant_hom_of_rel_eq_one h (fun i => r (t (α i))) (fun i => r (t (β i))) (ce0_relativeCochain _ _)
  exact ⟨s, h1, DFunLike.congr_fun (locallyConstant_hom_ext_generators h (π.comp s) t (h1.comp π) ht
    (fun i => by rw [MonoidHom.comp_apply, h2, hr]) fun i => by rw [MonoidHom.comp_apply, h3, hr])⟩

theorem exists_heisenberg_homs_not_commute {l : ℕ} [Fact l.Prime] (hg : 2 ≤ g) (h : ProfiniteSurfaceGroupLocal.PreAll α β (nil V)) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → V →* heisenbergGroupZMod l), (∀ i : ι, IsLocallyConstant (s i)) ∧
      ∀ (χ : V →* Multiplicative (ZMod l) × Multiplicative (ZMod l)) (c d : V), IsLocallyConstant χ →
        χ c = (Multiplicative.ofAdd 1, 1) → χ d = (1, Multiplicative.ofAdd 1) →
        ∃ i : ι, s i c * s i d ≠ s i d * s i c := by
  choose s hs using fun t : {t : (Fin g → heisenbergGroupZMod l) × (Fin g → heisenbergGroupZMod l) // rel t.1 t.2 (nil _) = 1} =>
    exists_locallyConstant_hom_of_rel_eq_one h t.1.1 t.1.2 t.2
  refine ⟨_, inferInstance, s, fun i => (hs i).1, fun χ c d hχ hc hd => ?_⟩
  choose x hx using fun u : (Fin g → ZMod l) × (Fin g → ZMod l) =>
    exists_locallyConstant_hom_of_rel_eq_one h (fun i => Multiplicative.ofAdd (u.1 i)) (fun i => Multiplicative.ofAdd (u.2 i)) (ce0_relativeCochain _ _)
  have hadd : ∀ u v : (Fin g → ZMod l) × (Fin g → ZMod l), x (u + v) = x u * x v := fun u v =>
    locallyConstant_hom_ext_generators h _ _ (hx _).1 ((hx u).1.mul (hx v).1)
      (fun i => by rw [MonoidHom.mul_apply, (hx _).2.1, (hx _).2.1, (hx _).2.1]; rfl)
      (fun i => by rw [MonoidHom.mul_apply, (hx _).2.2, (hx _).2.2, (hx _).2.2]; rfl)
  let ev : V → ((Fin g → ZMod l) × (Fin g → ZMod l)) →+ ZMod l := fun y =>
    AddMonoidHom.mk' (fun u => Multiplicative.toAdd (x u y)) fun u v => by rw [hadd]; rfl
  have hall : ∀ t : V →* Multiplicative (ZMod l), IsLocallyConstant t → ∃ u, x u = t := fun t ht =>
    ⟨(fun i => Multiplicative.toAdd (t (α i)), fun i => Multiplicative.toAdd (t (β i))),
      locallyConstant_hom_ext_generators h _ _ (hx _).1 ht (hx _).2.1 (hx _).2.2⟩
  obtain ⟨u0, hu0⟩ := hall ((MonoidHom.fst _ _).comp χ) (hχ.comp Prod.fst)
  obtain ⟨v0, hv0⟩ := hall ((MonoidHom.snd _ _).comp χ) (hχ.comp Prod.snd)
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := exists_isotropic_dual_pair_zmod hg (ev c) (ev d) u0 v0
    (by show Multiplicative.toAdd (x u0 c) = 1; rw [hu0, MonoidHom.comp_apply, hc]; rfl)
    (by show Multiplicative.toAdd (x u0 d) = 0; rw [hu0, MonoidHom.comp_apply, hd]; rfl)
    (by show Multiplicative.toAdd (x v0 c) = 0; rw [hv0, MonoidHom.comp_apply, hc]; rfl)
    (by show Multiplicative.toAdd (x v0 d) = 1; rw [hv0, MonoidHom.comp_apply, hd]; rfl)
  let i0 : {t : (Fin g → heisenbergGroupZMod l) × (Fin g → heisenbergGroupZMod l) // rel t.1 t.2 (nil _) = 1} := ⟨(_, _), heisenberg_surface_relation_eq_one u v h5⟩
  have he : heisenbergAbelianization.comp (s i0) = (x u).prod (x v) := locallyConstant_hom_ext_generators h _ _ ((hs i0).1.comp heisenbergAbelianization)
    ((hx u).1.prodMk (hx v).1)
    (fun i => by rw [MonoidHom.comp_apply, (hs _).2.1, MonoidHom.prod_apply, (hx _).2.1, (hx _).2.1]; rfl)
    (fun i => by rw [MonoidHom.comp_apply, (hs _).2.2, MonoidHom.prod_apply, (hx _).2.2, (hx _).2.2]; rfl)
  exact ⟨i0, heisenberg_mul_ne_mul_of_proj_eq_basis _ _ ((DFunLike.congr_fun he c).trans (Prod.ext h1 h3))
    ((DFunLike.congr_fun he d).trans (Prod.ext h2 h4))⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.OperatorCentralisers
