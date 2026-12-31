import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Exponents

namespace AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] {g : ℕ}

def pb (φ : A ≃* B) (a : Fin g → (⊤ : Subgroup B)) (i : Fin g) : (⊤ : Subgroup A) :=
  ⟨φ.symm (a i), Subgroup.mem_top _⟩

theorem sh_surf (φ : A ≃* B) (h : Continuous φ) (h' : Continuous φ.symm) {a b : Fin g → (⊤ : Subgroup B)}
    (k : SurfSys p ⊤ g a b) : SurfSys p ⊤ g (pb φ a) (pb φ b) := by
  let ψ : (⊤ : Subgroup A) ≃* (⊤ : Subgroup B) := (Subgroup.topEquiv.trans φ).trans Subgroup.topEquiv.symm
  have c1 : Continuous ψ := (h.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous ψ.symm := (h'.comp continuous_subtype_val).subtype_mk _
  have e : ∀ (a : Fin g → (⊤ : Subgroup B)) (i : Fin g), ψ (pb φ a i) = a i := fun a i =>
    Subtype.ext (φ.apply_symm_apply _)
  obtain ⟨k1, k3, k4⟩ := k
  refine ⟨k1, ψ.injective ?_, fun P _ _ hP α β hr => ?_⟩
  · rw [map_one, ← k3, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, map_mul, map_inv, e]
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := k4 P hP α β hr
    refine ⟨t.comp ψ.toMonoidHom, ⟨t1.comp_continuous c1, fun i => (congrArg t (e a i)).trans (t2 i),
      fun i => (congrArg t (e b i)).trans (t3 i)⟩, fun s hs => ?_⟩
    rw [← ht (s.comp ψ.symm.toMonoidHom) ⟨hs.1.comp_continuous c2, hs.2.1, hs.2.2⟩]
    ext z
    simp

theorem sh_h2 (φ : A ≃* B) (h' : Continuous φ.symm) {a b : Fin g → (⊤ : Subgroup B)} {θ : A ≃* A} {θ' : B ≃* B}
    (e : ∀ z : B, φ.symm (θ' z) = θ (φ.symm z)) {u : ℤ_[p]} (k : ActsOnSecondHomologyBy p a b θ' u) :
    ActsOnSecondHomologyBy p (pb φ a) (pb φ b) θ u := fun l l' hl hl' => by
  have h := k _ _ (ActionOnDouble.phi_homComp p φ.symm.toMonoidHom h' hl) (ActionOnDouble.phi_homComp p φ.symm.toMonoidHom h' hl')
  simp only [om, MulEquiv.coe_toMonoidHom, e] at h
  exact h

theorem sh_prop (φ : A ≃* B) (h' : Continuous φ.symm) (k : ProP p B) : ProP p A := fun N hN hn => by
  obtain ⟨n, e⟩ := k (N.comap φ.symm.toMonoidHom) (hN.preimage h') (hn.comap _)
  exact ⟨n, (Subgroup.index_comap_of_surjective N (f := φ.symm.toMonoidHom) φ.symm.surjective).symm.trans e⟩
end

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def kerRestrictEquiv (π : E →* Γ) (Γ0 : Subgroup (padicAbsGaloisGroup p)) : (res π Γ0).ker ≃* π.ker where
  toFun v := ⟨v.1.1, MonoidHom.mem_ker.2 (Subtype.ext (show ((π v.1.1 : Γ) : padicAbsGaloisGroup p) = 1 from
    congrArg Subtype.val (MonoidHom.mem_ker.1 v.2)))⟩
  invFun y := ⟨⟨y.1, by
    change ((π y : Γ) : padicAbsGaloisGroup p) ∈ Γ0
    rw [show π y = 1 from y.2]
    exact Γ0.one_mem⟩, MonoidHom.mem_ker.2 (Subtype.ext (show ((π y.1 : Γ) : padicAbsGaloisGroup p) = 1 from
      congrArg Subtype.val (MonoidHom.mem_ker.1 y.2)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem sh_res {π : E →* Γ} {g : ℕ} {a b : Fin g → (⊤ : Subgroup π.ker)} (H : IsInertiaCyclotomicSurfaceExtension p π a b) (hN : HasNode π)
    (Γ0 : Subgroup (padicAbsGaloisGroup p)) (ho : IsOpen (Γ0 : Set (padicAbsGaloisGroup p))) (hle : Γ0 ≤ Γ)
    (h2 : ∀ e ∈ Over π Γ0, ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)) :
    IsCyclotomicSurfaceExtension p (res π Γ0) (pb (kerRestrictEquiv π Γ0) a) (pb (kerRestrictEquiv π Γ0) b) ∧ HasNode (res π Γ0) := by
  classical
  obtain ⟨-, hπ, hs, hP, hM, -, hW⟩ := H
  have c1 : Continuous (kerRestrictEquiv π Γ0) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have c2 : Continuous (kerRestrictEquiv π Γ0).symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have : CompactSpace (res π Γ0).ker := ⟨by
    rw [← (kerRestrictEquiv π Γ0).symm.surjective.range_eq]
    exact isCompact_range c2⟩
  refine ⟨⟨ho, (continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _, fun σ => ?_,
    sh_prop _ c2 hP, sh_surf _ c1 c2 hM, fun e => ?_,
    we_of_kernel_equiv p (Over π Γ0).subtype (kerRestrictEquiv π Γ0) continuous_subtype_val (fun _ => rfl) c1 c2 (fun _ => rfl) hW⟩, ?_⟩
  · obtain ⟨e, he⟩ := hs ⟨σ, hle σ.2⟩
    have k : ((π e : Γ) : padicAbsGaloisGroup p) = σ := congrArg Subtype.val he
    exact ⟨⟨e, show ((π e : Γ) : padicAbsGaloisGroup p) ∈ Γ0 from k ▸ σ.2⟩, Subtype.ext k⟩
  · exact sh_h2 _ c2 (fun z => Subtype.ext (Subtype.ext rfl)) (h2 e.1 e.2)
  · obtain ⟨c, hc, S, hS⟩ := hN
    refine ⟨(kerRestrictEquiv π Γ0).symm c, ⟨fun e => hc.1 ((kerRestrictEquiv π Γ0).symm.injective (e.trans (map_one _).symm)),
      fun c' hc' => ?_⟩, S.image (kerRestrictEquiv π Γ0).symm, fun γ c' hc' => ?_⟩
    · obtain ⟨d, rfl⟩ := (kerRestrictEquiv π Γ0).symm.surjective c'
      exact (procyclic_mulEquiv_le_iff _ c2 _ _).2 (hc.2 d ((procyclic_mulEquiv_le_iff _ c2 _ _).1 hc'))
    · obtain ⟨z, hz, k⟩ := hS γ.1 (kerRestrictEquiv π Γ0 c') (congrArg Subtype.val hc')
      have k' := conjProcyclic_map_mulEquiv (kerRestrictEquiv π Γ0).symm c2 k
      rw [MulEquiv.symm_apply_apply] at k'
      exact ⟨_, Finset.mem_image_of_mem _ hz, k'⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection
