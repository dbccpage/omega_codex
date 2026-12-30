import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)}

theorem surfaceGroup_hopfian (hP : ProP p D) (hS : SurfSys p ⊤ G A B) (φ : D →* D) (hφ : Continuous φ)
    (hs : Function.Surjective φ) : Function.Injective φ := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  obtain ⟨N, hNo, hNn, hwN⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hw1
  have : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have : DiscreteTopology (D ⧸ N) := QuotientGroup.discreteTopology hNo
  obtain ⟨m, hm⟩ := hP N hNo hNn
  have hQ : IsPGroup p (D ⧸ N) := IsPGroup.of_card (n := m) hm
  let X := {t : D →* D ⧸ N // IsLocallyConstant t}
  have hev : Function.Injective fun t : X => ((fun j => t.1 (A j)), (fun j => t.1 (B j))) := by
    intro t t' h
    have ha : ∀ j, t.1 (A j) = t'.1 (A j) := fun j => congrFun (congrArg Prod.fst h) j
    have hb : ∀ j, t.1 (B j) = t'.1 (B j) := fun j => congrFun (congrArg Prod.snd h) j
    have hrel : (List.ofFn fun j => t.1 (A j) * t.1 (B j) * (t.1 (A j))⁻¹ * (t.1 (B j))⁻¹).prod = 1 := by
      have := congrArg (t.1.comp (⊤ : Subgroup D).subtype) hS.2.1
      rw [map_list_prod, map_one, List.map_ofFn] at this
      rw [← this]
      congr 2
      funext j
      simp
    obtain ⟨t0, -, hu⟩ := hS.2.2 (D ⧸ N) hQ _ _ hrel
    have e1 := hu (t.1.comp (⊤ : Subgroup D).subtype)
      ⟨t.2.comp_continuous continuous_subtype_val, fun _ => rfl, fun _ => rfl⟩
    have e2 := hu (t'.1.comp (⊤ : Subgroup D).subtype)
      ⟨t'.2.comp_continuous continuous_subtype_val, fun j => (ha j).symm, fun j => (hb j).symm⟩
    apply Subtype.ext
    ext z
    exact DFunLike.congr_fun (e1.trans e2.symm) ⟨z, trivial⟩
  have : Finite X := Finite.of_injective _ hev
  let pre : X → X := fun t => ⟨t.1.comp φ, t.2.comp_continuous hφ⟩
  have hpi : Function.Injective pre := by
    intro t t' h
    apply Subtype.ext
    ext z
    obtain ⟨y, rfl⟩ := hs z
    exact DFunLike.congr_fun (congrArg Subtype.val h) y
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.1 hpi ⟨QuotientGroup.mk' N,
    (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩
  have := DFunLike.congr_fun (congrArg Subtype.val ht) w
  apply hwN
  rw [← QuotientGroup.eq_one_iff]
  change t.1 (φ w) = _ at this
  rw [hw, map_one] at this
  exact this.symm

def modPHomCommonKernel (D : Type) [Group D] [TopologicalSpace D] : Subgroup D where
  carrier := {z | ∀ m : locallyConstantHomsZMod p D, (m : D → ZMod p) z = 0}
  mul_mem' := fun {a b} ha hb m => by rw [KX.contHomZMod_map_mul, ha m, hb m, add_zero]
  one_mem' := fun m => KX.contHomZMod_map_one p m
  inv_mem' := fun {a} ha m => by rw [KX.contHomZMod_map_inv, ha m, neg_zero]

theorem Fr_normal : (modPHomCommonKernel p D).Normal :=
  ⟨fun a ha s m => by rw [KX.contHomZMod_map_mul, KX.contHomZMod_map_mul, KX.contHomZMod_map_inv, ha m]; ring⟩

theorem Fr_open (hS : SurfSys p ⊤ G A B) : IsOpen (modPHomCommonKernel p D : Set D) := by
  have := finiteDimensional_surfaceHoms p D G A B hS
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (locallyConstantHomsZMod p D) := Module.finite_of_finite (ZMod p)
  have : (modPHomCommonKernel p D : Set D) = ⋂ m : locallyConstantHomsZMod p D, (m : D → ZMod p) ⁻¹' {0} := by
    ext z
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isOpen_iInter_of_finite fun m => m.2.1 _

theorem surjective_of_inv_mul_mem_modPHomCommonKernel (hP : ProP p D) (φ : D →* D) (hφ : Continuous φ) (h : ∀ z, z⁻¹ * φ z ∈ modPHomCommonKernel p D) :
    Function.Surjective φ := by
  intro y
  by_contra hy
  obtain ⟨m, hm, ⟨z, hz⟩, h0⟩ := SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hP φ.range
    (by rw [MonoidHom.coe_range]; exact (isCompact_range hφ).isClosed) (y := y) hy
  have h1 := h z ⟨m, hm⟩
  rw [KX.contHomZMod_map_mul, KX.contHomZMod_map_inv] at h1
  have h2 := h0 (φ z) ⟨z, rfl⟩
  exact hz (by
    change - m z + m (φ z) = 0 at h1
    linear_combination h2 - h1)
end

theorem actionExtendsToDouble_holds : ActionExtendsToDoubleNearOne p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD _ W hWn hWo
  choose e he hex hρ using hM.2.2
  have := Fr_normal p (D := D)
  let W' : Subgroup D := W ⊓ modPHomCommonKernel p D
  have hW'n : W'.Normal := Subgroup.normal_inf_normal _ _
  have hW'o : IsOpen (W' : Set D) := hWo.inter (Fr_open p hD.2.1)
  let N : Subgroup F := W'.comap i ⊓ W'.comap i'
  have hNn : N.Normal := by
    have : (W'.comap i).Normal := Subgroup.Normal.comap hW'n i
    have : (W'.comap i').Normal := Subgroup.Normal.comap hW'n i'
    exact Subgroup.normal_inf_normal _ _
  have hNo : IsOpen (N : Set F) := (hW'o.preimage hD.2.2.1).inter (hW'o.preimage hD.2.2.2.1)
  obtain ⟨H, hHo, hHH0, hH⟩ := vanishingOfLocalVanishing_holds₂ p H0 F ρ g n α β x hM e he hex N hNn hNo
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨hTN, hTc⟩ := hH σ hσ
  have hc : Continuous (ρ σ) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ, hφ, hφi, ⟨s, -, hφi'⟩, -, hφW⟩ := ActionOnDouble.phi_ext p hD e he hex W' hW'n hW'o
    (ρ σ).toMonoidHom hc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) hTN hTc
  have hs := surjective_of_inv_mul_mem_modPHomCommonKernel p hD.1 φ hφ fun z => (hφW z).2
  exact ⟨MulEquiv.ofBijective φ ⟨surfaceGroup_hopfian p hD.1 hD.2.1 φ hφ hs, hs⟩, hφ, hφi, ⟨s, hφi'⟩,
    fun z => (hφW z).1⟩
end
end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
