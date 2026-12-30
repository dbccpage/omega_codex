import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Linearity

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coe_prod_commutators_eq_one {F : Type} [Group F] {g : ℕ} (a b : Fin g → (⊤ : Subgroup F))
    (h : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    (List.ofFn fun i => (a i : F) * (b i : F) * (a i : F)⁻¹ * (b i : F)⁻¹).prod = 1 := by
  have := congrArg (⊤ : Subgroup F).subtype h
  rw [map_list_prod, List.map_ofFn, map_one] at this
  have e : (fun i => (a i : F) * (b i : F) * (a i : F)⁻¹ * (b i : F)⁻¹) =
      ((⊤ : Subgroup F).subtype ∘ fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) := by
    funext i; simp
  rw [e]; exact this

theorem connectingMapJumps_of_stabilizerHomsGlue (hE : TreeExactModPPow p) (hN : CoboundaryOfRelatorCentralPartZero p) (hC : ProcyclicCharacterExtension p) (hG : StabilizerHomsGlue) :
    AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMapJumps p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT R r ωs xs hReps hc1 m hm
  obtain ⟨hro, hr1, hxs⟩ := hReps
  by_cases hk : k = 0
  · subst hk
    refine ⟨fun s => s.elim0, fun _ _ => by simp, fun θ _ => ⟨fun _ _ => 0, fun ω =>
      ⟨IsLocallyConstant.const _, by simp⟩, fun s => s.elim0⟩⟩
  let v0 : V := o (baseEdge c ⟨0, Nat.pos_of_ne_zero hk⟩)
  obtain ⟨hkerN, hsurjN⟩ := hE F k c V o t hT m
  choose L hL using hsurjN
  obtain ⟨-, -, heo, het, -, -, -⟩ := hT
  choose T χ U hUo hTU hχ hT' using fun i => hC F g a b hP hS (c i) (hc1 i) m
  have hTl : ∀ i, IsLocallyConstant (T i) := fun i => isLocallyConstant_of_mul_left_invariant (hUo i) (hTU i)
  let U0 : Subgroup F := ⨅ i, U i
  have hU0o : IsOpen (U0 : Set F) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hUo
  have hTU0 : ∀ i x, ∀ u ∈ U0, T i (u * x) = T i x :=
    fun i x u hu => hTU i x u (Subgroup.mem_iInf.mp hu i)
  let ψs : Fin k → F → LocallyConstant V (ZMod (p ^ m)) :=
    fun s => normalisedLift L v0 (edgeCocycle c T χ hT' hTl (Pi.single s 1))
  have hψsU : ∀ s g, ∀ u ∈ U0, ψs s (g * u) = ψs s g := by
    intro s g u hu
    show normalisedLift L v0 _ (g * u) = normalisedLift L v0 _ g
    unfold normalisedLift
    rw [edgeCocycle_mul_of_mem c T χ hT' hTl _ hTU0 g u hu]
  have hψs1 : ∀ s, ψs s 1 = 0 := fun s => normalisedLift_one L v0 hL hkerN _ (edgeCocycle_one c T χ hT' hTl _)
  have hψsc : ∀ s, DefectConstant₂ (ψs s) := fun s =>
    psi_cst L v0 hL hkerN heo het _ (phi_crossed c T χ hT' hTl _)
  have hψse : ∀ s i, ψs s (c i) (t (baseEdge c i)) - ψs s (c i) (o (baseEdge c i)) =
      (Pi.single s (1 : ZMod (p ^ m)) : Fin k → ZMod (p ^ m)) i := by
    intro s i
    rw [psi_jump L v0 hL, edgeCocycle_generator_base c T χ hT' hTl _ hχ]
  let u : Fin k → ZMod (p ^ m) := fun s => relatorCentralPart (cocycleDefect v0 (ψs s)) (fun i => (a i : F)) (fun i => (b i : F))
  have hrel := coe_prod_commutators_eq_one a b hS.2.1
  refine ⟨u, fun h hh => ?_, fun θ hθ => ?_⟩
  · obtain ⟨Ψ, hΨ, ⟨U', hU'o, hΨU⟩, hΨh⟩ := hG F V R r hro hr1 (p ^ m) h hh
    let θ : Fin k → ZMod (p ^ m) := fun s => h (ωs (s, true)) ((xs (s, true))⁻¹ * c s * xs (s, true)) -
      h (ωs (s, false)) ((xs (s, false))⁻¹ * c s * xs (s, false))
    have hθ := fun i => jump_cyc c o t het heo T χ hT' hTl hχ r ωs xs hxs h (fun ω => (hh ω).1)
      (fun ω => (hh ω).2) i
    obtain ⟨κ, -, hb⟩ := connectingMap_part1 c o t heo het L hL hkerN v0 T χ hT' hTl r ωs xs hxs h Ψ hΨ hU'o hΨU
      hΨh θ hθ
    have hψθ : normalisedLift L v0 (edgeCocycle c T χ hT' hTl θ) = fun g => ∑ s, θ s • ψs s g :=
      funext fun g => normalisedLift_edgeCocycle_eq_sum c L v0 hL hkerN T χ hT' hTl θ g
    rw [hψθ] at hb
    have hκ1 : κ 1 = 0 := by
      have := hb 1 1
      rw [b_sum0] at this
      simp only [cocycleDefect, hψs1, LocallyConstant.zero_apply, mul_one] at this
      simp at this
      linear_combination -this
    have h0 := nu_cob _ κ hb hκ1 (fun i => (a i : F)) (fun i => (b i : F)) hrel
    have hb' : (fun x y => cocycleDefect v0 (fun g => ∑ s, θ s • ψs s g) x y) =
        fun x y => (AddMonoidHom.mk' (fun w : Fin k → ZMod (p ^ m) => ∑ s, θ s * w s)
          (fun w w' => by simp [mul_add, Finset.sum_add_distrib])) (fun s => cocycleDefect v0 (ψs s) x y) := by
      funext x y; rw [b_sum0]; rfl
    have h0' : relatorCentralPart (fun x y => cocycleDefect v0 (fun g => ∑ s, θ s • ψs s g) x y)
        (fun i => (a i : F)) (fun i => (b i : F)) = 0 := h0
    rw [hb', nu_vec] at h0'
    simp only [AddMonoidHom.mk'_apply] at h0'
    rw [← h0']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
  · have hdvd : p ∣ p ^ m := dvd_pow_self p (by omega)
    let f : ZMod (p ^ m) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
    let ψ : F → LocallyConstant V (ZMod p) := fun g => ∑ s, θ s • (ψs s g).map f
    have hψ1 : ψ 1 = 0 := by
      ext v
      simp [ψ, locallyConstant_sum_smul_apply₂, LocallyConstant.map_apply, hψs1]
    have hψc : DefectConstant₂ ψ := defectConstant_sum θ f ψs hψsc
    have hψU : ∀ g, ∀ u ∈ U0, ψ (g * u) = ψ g := by
      intro g u hu
      show ∑ s, θ s • (ψs s (g * u)).map f = ∑ s, θ s • (ψs s g).map f
      simp only [hψsU _ g u hu]
    have hcoc := liftDefect_isCocycle v0 ψ hψ1 hψc hU0o hψU
    have hb' : (fun x y => cocycleDefect v0 ψ x y) =
        fun x y => (AddMonoidHom.mk' (fun w : Fin k → ZMod (p ^ m) => ∑ s, θ s * f (w s))
          (fun w w' => by simp [mul_add, Finset.sum_add_distrib])) (fun s => cocycleDefect v0 (ψs s) x y) := by
      funext x y; rw [cocycleDefect_sum]; rfl
    have hnu : relatorCentralPart (cocycleDefect v0 ψ) (fun i => (a i : F)) (fun i => (b i : F)) = 0 := by
      have e : cocycleDefect v0 ψ = fun x y => cocycleDefect v0 ψ x y := rfl
      rw [e, hb', nu_vec]
      simp only [AddMonoidHom.mk'_apply]
      rw [← hθ]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_comm]
      congr 1
      show ZMod.cast (u s) = _
      exact ZMod.cast_eq_val (u s)
    obtain ⟨κ, hκ, hκb⟩ := hN F g a b hP hS p 1 (pow_one p).symm (cocycleDefect v0 ψ) hcoc hnu
    obtain ⟨h, hh, hjump⟩ := exists_vertex_homs_jump_eq_of_defect_coboundary c o t heo het v0 ψ hψc hU0o hψU κ hκ hκb r ωs xs hxs
    refine ⟨h, hh, fun i => ?_⟩
    rw [hjump i]
    simp only [ψ, locallyConstant_sum_smul_apply₂, LocallyConstant.map_apply, Function.comp_apply]
    rw [← Finset.sum_sub_distrib]
    have : ∀ s, θ s * f (ψs s (c i) (t (baseEdge c i))) - θ s * f (ψs s (c i) (o (baseEdge c i))) =
        θ s * f ((Pi.single s (1 : ZMod (p ^ m)) : Fin k → ZMod (p ^ m)) i) := by
      intro s; rw [← hψse s i, map_sub]; ring
    simp only [this]
    rw [Finset.sum_eq_single i (fun s _ hs => by simp [Ne.symm hs])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
