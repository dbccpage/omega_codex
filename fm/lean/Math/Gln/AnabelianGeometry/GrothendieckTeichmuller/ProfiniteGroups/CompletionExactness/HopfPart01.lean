import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]

private def A (P : Type) [Group P] [TopologicalSpace P] (k : ℕ) :
    Set (P →* Equiv.Perm (Fin k)) := {φ | IsOpen (φ.ker : Set P)}

private theorem A_fin {S : Set P} (hS : S.Finite) (h : cl S = ⊤) (k : ℕ) : (A P k).Finite := by
  have := hS.to_subtype
  refine Set.Finite.of_finite_image (f := fun φ (s : S) => φ s.1) (Set.toFinite _) ?_
  intro φ hφ ψ hψ e
  have ho : IsOpen ((φ.eqLocus ψ : Subgroup P) : Set P) := by
    refine Subgroup.isOpen_mono (H₁ := φ.ker ⊓ ψ.ker) ?_ (IsOpen.inter hφ hψ)
    intro x hx
    exact (MonoidHom.mem_ker.1 hx.1).trans (MonoidHom.mem_ker.1 hx.2).symm
  have hle : cl S ≤ φ.eqLocus ψ :=
    Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 fun s hs => congrFun e ⟨s, hs⟩)
      (Subgroup.isClosed_of_isOpen _ ho)
  exact MonoidHom.ext fun x => hle (h ▸ Subgroup.mem_top x)

omit [IsProfiniteGroup P] in
private theorem A_comp (f : P →ₜ* P) {k : ℕ} {φ : P →* Equiv.Perm (Fin k)} (h : φ ∈ A P k) :
    φ.comp f.toMonoidHom ∈ A P k :=
  IsOpen.preimage f.continuous h

private theorem A_cof (N : OpenNormalSubgroup P) :
    ∃ k, ∃ φ ∈ A P k, φ.ker = N.toSubgroup := by
  have : Finite (P ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (P ⧸ N.toSubgroup)
  have hk : ((e.permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (P ⧸ N.toSubgroup) (P ⧸ N.toSubgroup))).comp
      (QuotientGroup.mk' N.toSubgroup)).ker = N.toSubgroup := by
    rw [MonoidHom.ker_comp_of_injective, QuotientGroup.ker_mk']
    exact e.permCongrHom.injective.comp MulAction.toPerm_injective
  refine ⟨k, _, ?_, hk⟩
  show IsOpen _
  rw [hk]
  exact N.isOpen

private def V (P : Type) [Group P] [TopologicalSpace P] (n : ℕ) : Subgroup P :=
  ⨅ k ∈ Set.Iic n, ⨅ φ ∈ A P k, φ.ker

omit [IsProfiniteGroup P] in
private theorem mem_V {n : ℕ} {p : P} : p ∈ V P n ↔ ∀ k ≤ n, ∀ φ ∈ A P k, φ p = 1 := by
  simp [V, Subgroup.mem_iInf]

end

theorem p1_hopf : HopfianCofinalOpenSubgroups := by
  intro P _ _ _ S hS h
  have hf := A_fin hS h
  have ho : ∀ n, IsOpen (V P n : Set P) := fun n => by
    simp only [V, Subgroup.coe_iInf]
    exact (Set.finite_Iic n).isOpen_biInter fun k _ => (hf k).isOpen_biInter fun φ hφ => hφ
  have hn : ∀ n, (V P n).Normal := fun n => ⟨fun p hp g => by
    rw [mem_V] at hp ⊢
    intro k hk φ hφ
    simp [hp k hk φ hφ]⟩
  refine ⟨⟨fun n => ⟨⟨V P n, ho n⟩, hn n⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro a b hab p hp
    exact mem_V.2 fun k hk => mem_V.1 hp k (hk.trans hab)
  · intro N
    obtain ⟨k, φ, hφ, e⟩ := A_cof N
    refine ⟨k, fun p hp => ?_⟩
    have : p ∈ φ.ker := mem_V.1 hp k le_rfl φ hφ
    rw [e] at this
    exact this
  · intro f n p hp
    exact mem_V.2 fun k hk φ hφ => mem_V.1 hp k hk _ (A_comp f hφ)
  · intro f hs
    rw [injective_iff_map_eq_one]
    intro p hp
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := P) (U := {p}ᶜ) isOpen_compl_singleton (fun e => hne e.symm)
    obtain ⟨k, φ, hφ, e⟩ := A_cof N
    have := (hf k).to_subtype
    let F : A P k → A P k := fun ψ => ⟨_, A_comp f ψ.2⟩
    have hF : Function.Injective F := fun a b hab => Subtype.ext (MonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := hs x
      exact DFunLike.congr_fun (congrArg Subtype.val hab) y)
    obtain ⟨ψ, hψ⟩ := Finite.surjective_of_injective hF ⟨φ, hφ⟩
    have h1 : ψ.1 (f p) = φ p := DFunLike.congr_fun (congrArg Subtype.val hψ) p
    have : p ∈ φ.ker := by rw [MonoidHom.mem_ker, ← h1, hp, map_one]
    rw [e] at this
    exact hN this rfl

end P1
end PadicSections.GrothendieckTeichmullerTheory
