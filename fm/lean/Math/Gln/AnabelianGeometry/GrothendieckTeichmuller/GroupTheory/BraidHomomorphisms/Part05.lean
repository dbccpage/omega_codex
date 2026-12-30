import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction

theorem exists_factor_on_subgroup_of_ker_le {A B H : Type} [Group A] [Group B] [Group H] (S : Subgroup A) (π : A →* B)
    (ψ : A →* H) (hk : ∀ g ∈ S, π g = 1 → ψ g = 1) :
    ∃ th : B → H, ∀ g ∈ S, th (π g) = ψ g := by
  classical
  refine ⟨fun h => if hh : ∃ g ∈ S, π g = h then ψ hh.choose else 1, fun g hg => ?_⟩
  have hh : ∃ g' ∈ S, π g' = π g := ⟨g, hg, rfl⟩
  obtain ⟨h1, h2⟩ := hh.choose_spec
  have h3 := hk _ (S.mul_mem (S.inv_mem h1) hg) (by rw [map_mul, map_inv, h2, inv_mul_cancel])
  rw [map_mul, map_inv, inv_mul_eq_one] at h3
  simp only [dif_pos hh]
  exact h3

theorem exists_base_paths_eq_one {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (E : X) :
    ∃ c : X → G X, (∀ a, c a ∈ P E a) ∧ c E = 1 := by
  classical
  refine ⟨fun a => if a = E then 1 else cls (PathConnectedSpace.somePath E a), fun a => ?_, ?_⟩
  · by_cases h : a = E
    · subst h
      simp only [if_true]
      exact P.one a
    · simp only [if_neg h]
      exact cls_mem _
  · simp

theorem exists_continuousMonoidHom_bijOn_factor {X A H : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] [T2Space H] (E : X)
    (S : Subgroup A) (hS : IsClosed (S : Set A)) (π : A →ₜ* G X) (ψ : A →ₜ* H) (N : Set H)
    (hm : ∀ g ∈ S, π g ∈ P E E) (ho : ∀ h ∈ P E E, ∃ g ∈ S, π g = h)
    (hk : ∀ g ∈ S, π g = 1 ↔ ψ g = 1)
    (hn : ∀ g ∈ S, ψ g ∈ N) (hs : ∀ h ∈ N, ∃ g ∈ S, ψ g = h) :
    ∃ ρ : G X →ₜ* H, (∀ a b, Set.BijOn ρ (P a b) N) ∧ ∀ g ∈ S, ρ (π g) = ψ g := by
  obtain ⟨th, hth⟩ := exists_factor_on_subgroup_of_ker_le S π.toMonoidHom ψ.toMonoidHom fun g hg => (hk g hg).1
  replace hth : ∀ g ∈ S, th (π g) = ψ g := hth
  obtain ⟨c, hc, hE⟩ := exists_base_paths_eq_one E
  have hP : ∀ {a b : X} {p : G X}, p ∈ P a b → (c b)⁻¹ * p * c a ∈ P E E :=
    fun h => P.mul (P.mul (P.inv (hc _)) h) (hc _)
  have hmul : ∀ u ∈ P E E, ∀ v ∈ P E E, th (u * v) = th u * th v := by
    intro u hu v hv
    obtain ⟨g, hg, rfl⟩ := ho u hu
    obtain ⟨g', hg', rfl⟩ := ho v hv
    rw [← map_mul, hth _ (S.mul_mem hg hg'), hth _ hg, hth _ hg', map_mul]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G X →ₜ* H, ∀ x y (p : Path x y),
      ρ (cls p) = th ((c y)⁻¹ * cls p * c x) := by
    refine ⟨Hat.lift (PathGroupoidUniversalGroup.lift (fun x y p => th ((c y)⁻¹ * cls p * c x)) ?_ ?_), ?_⟩
    · intro x y z p q
      rw [← hmul _ (hP (cls_mem q)) _ (hP (cls_mem p)), cls_trans]
      congr 1
      group
    · intro x y p q h
      rw [cls_hom h]
    · intro x y p
      exact (Hat.lift_of _ _).trans (PathGroupoidUniversalGroup.lift_apply_ucls _ _ _ p)
  have hΓ : IsClosed ((fun g => (π g, ψ g)) '' (S : Set A)) :=
    (hS.isCompact.image (π.continuous.prodMk ψ.continuous)).isClosed
  have key : ∀ a b, ∀ p ∈ P a b, ∃ g ∈ S, π g = (c b)⁻¹ * p * c a ∧ ψ g = ρ p := by
    intro a b p hp
    have hcont : Continuous fun p : G X => ((c b)⁻¹ * p * c a, ρ p) :=
      ((continuous_const.mul continuous_id).mul continuous_const).prodMk ρ.continuous
    have := P.ind (x := a) (y := b) (hΓ.preimage hcont) (fun q => by
      obtain ⟨g, hg, e⟩ := ho _ (hP (cls_mem q))
      refine ⟨g, hg, Prod.ext e ?_⟩
      show ψ g = ρ (cls q)
      rw [hρ, ← e, hth g hg]) hp
    obtain ⟨g, hg, e⟩ := this
    exact ⟨g, hg, congrArg Prod.fst e, congrArg Prod.snd e⟩
  have key2 : ∀ a b, ∀ p ∈ P a b, ∀ g ∈ S, π g = (c b)⁻¹ * p * c a → ρ p = ψ g := by
    intro a b p hp g hg e
    obtain ⟨g', hg', e1, e2⟩ := key a b p hp
    rw [← e2, ← hth g hg, ← hth g' hg', e, e1]
  refine ⟨ρ, fun a b => ⟨fun p hp => ?_, fun p hp q hq e => ?_, fun h hh => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨g, hg, -, e⟩ := key a b p hp
    rw [← e]
    exact hn g hg
  · obtain ⟨g, hg, e1, e2⟩ := key a b p hp
    obtain ⟨g', hg', e3, e4⟩ := key a b q hq
    have h := (hk _ (S.mul_mem (S.inv_mem hg) hg')).2
      (by rw [map_mul, map_inv, e2, e4, e, inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one, e1, e3] at h
    exact mul_left_cancel (mul_right_cancel h)
  · obtain ⟨g, hg, rfl⟩ := hs h hh
    have hp : c b * π g * (c a)⁻¹ ∈ P a b := P.mul (P.mul (hc b) (hm g hg)) (P.inv (hc a))
    exact ⟨_, hp, key2 a b _ hp g hg (by group)⟩
  · exact key2 E E _ (hm g hg) g hg (by rw [hE]; group)

theorem rhoOf_holds : RhoOf := by
  intro hk br ha
  have h : ∀ n, ∃ ρ : G (M (Fin (n + 1))) →ₜ* ProfiniteBraidModFullTwist n, (∀ a b, Set.BijOn ρ (P a b) (AuxiliaryBraidTypeOfRank n)) ∧
      ∀ g ∈ ProfiniteFundamentalGroup (e0 (n + 1)), ρ (profinitePathMap mk g) = qq n (br n g) := by
    intro n
    obtain ⟨k1, k2, k3, -⟩ := hk n
    have := ha.conn (n + 1)
    have : PathConnectedSpace (M (Fin (n + 1))) :=
      Function.Surjective.pathConnectedSpace (f := mk) Quotient.mk_surjective mk.continuous
    refine exists_continuousMonoidHom_bijOn_factor (mk (e0 (n + 1))) (ProfiniteFundamentalGroup (e0 (n + 1))) (Subgroup.isClosed_topologicalClosure _)
      (profinitePathMap mk) ((qq n).comp (br n)) (AuxiliaryBraidTypeOfRank n) ?_ ?_ ?_ ?_ ?_
    · exact fun g hg => P.map mk (mem_Pi.1 hg)
    · exact fun h hh => ha.onto (n + 1) h (mem_Pi.2 hh)
    · exact fun g hg => (ha.ker n g hg).trans (k2 _).symm
    · exact fun g hg => (k3 _).2 ((ha.bij n).mapsTo hg)
    · intro h hh
      obtain ⟨x, rfl⟩ := k1 h
      obtain ⟨g, hg, rfl⟩ := (ha.bij n).surjOn ((k3 x).1 hh)
      exact ⟨g, hg, rfl⟩
  choose ρ h1 h2 using h
  exact ⟨ρ, h1, h2⟩

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
