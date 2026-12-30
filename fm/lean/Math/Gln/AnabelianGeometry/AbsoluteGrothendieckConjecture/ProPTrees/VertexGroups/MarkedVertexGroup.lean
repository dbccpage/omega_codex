import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.RelationModP
namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem free_subgroup_marked_of_edge_relation (hA3 : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.MarkedRelatorNormalForm p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (G : Subgroup F)
    (hGc : IsClosed (G : Set F)) {R : ℕ} (v : Fin R → (⊤ : Subgroup G)) (hv : FreeSys p ⊤ R v)
    (h2 : 2 ≤ R) {m : ℕ} (cf : Fin (m + 1) → F) (hcf : ∀ e, cf e ∈ G) (ε : Fin (m + 1) → ℤ_[p]ˣ)
    (hREL : ∀ l, IsHom p G l → ∑ e, (ε e : ℤ_[p]) * l (cf e) = 0)
    (hAL : ∀ ξ : Fin (m + 1) → ZMod p, ∑ e, PadicInt.toZMod (ε e : ℤ_[p]) * ξ e = 0 →
      ∃ h, isLocallyConstantHomZMod p G h ∧ ∀ e, h (cf e) = ξ e)
    (hBE : ∀ h, isLocallyConstantHomZMod p G h → (∀ e, h (cf e) = 0) →
      (∀ h', isLocallyConstantHomZMod p G h' → (∀ e, h' (cf e) = 0) →
        ∃ T : F → ZMod p, IsLocallyConstant (fun x : G => T x) ∧
          (∀ x ∈ G, ∀ y ∈ G, T (x * y) = T x + T y + h x * h' y) ∧ ∀ e, T (cf e) = 0) →
      ∀ x ∈ G, h x = 0) :
    ∃ (g' : ℕ) (α β : Fin g' → G) (y : Fin (m + 1) → G), MarkSys p α β y ∧
      (∀ e, ∃ s ∈ G, Cyc (y e : F) = Cyc (s * cf e * s⁻¹)) ∧
      Module.finrank (ZMod p) (locallyConstantHomsZMod p G) = 2 * g' + m := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.mp hGc.isCompact
  have hPG : ProP p G := AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.proP_ind p G.subtype Topology.IsInducing.subtypeVal hP
  choose E hEc hE1 hEcyc using fun e => exists_padicPower_in_closed_subgroup p hP hGc (hcf e)
  have hE1' : ∀ e, E e (Multiplicative.ofAdd 1) = ⟨cf e, hcf e⟩ := fun e => Subtype.ext (hE1 e)
  have hεb0 : ∀ e, PadicInt.toZMod (ε e : ℤ_[p]) ≠ 0 := fun e => toZMod_units_ne_zero p (ε e)
  let y : Fin (m + 1) → G := fun e => E e (Multiplicative.ofAdd (ε e : ℤ_[p]))
  have hyfp : ∀ (l : G → ZMod p), (∀ a b, l (a * b) = l a + l b) → ∀ e,
      l (y e) = PadicInt.toZMod (ε e : ℤ_[p]) * l ⟨cf e, hcf e⟩ :=
    fun l hl e => modP_character_edge_padic_pow p cf hcf ε E hEc hE1' l hl e
  have hsum : ∀ l, IsHom p (⊤ : Subgroup G) l → ∑ e, l (y e) = 0 := sum_hom_edge_padic_pow_eq_zero p cf hcf ε E hEc hE1' hREL
  have hgen : ∀ ξ : Fin m → ZMod p, ∃ l ∈ locallyConstantHomsZMod p G, ∀ e : Fin m, l (y e.castSucc) = ξ e := by
    intro ξ
    let ζ : Fin (m + 1) → ZMod p := Fin.snoc (α := fun _ => ZMod p) ξ (-∑ i, ξ i)
    have hζ : ∑ e, ζ e = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp [ζ]
    obtain ⟨h, hh, hhv⟩ := hAL (fun e => (PadicInt.toZMod (ε e : ℤ_[p]))⁻¹ * ζ e) (by
      rw [← hζ]
      exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, mul_inv_cancel₀ (hεb0 e), one_mul])
    refine ⟨_, restrict_mem_modPHom p G h hh, fun e => (hyfp (fun z : G => h z) (restrict_mem_modPHom p G h hh).2 e.castSucc).trans ?_⟩
    show PadicInt.toZMod (ε e.castSucc : ℤ_[p]) * h (cf e.castSucc) = ξ e
    rw [hhv, ← mul_assoc, mul_inv_cancel₀ (hεb0 _), one_mul]
    simp [ζ]
  obtain ⟨hh, u, hR, hsep⟩ := (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p G hPG R v hv).2 m (fun e => y e.castSucc) hgen
  have hnd : ∀ l ∈ locallyConstantHomsZMod p G, (∀ e, l (y e) = 0) →
      (∀ l' ∈ locallyConstantHomsZMod p G, (∀ e, l' (y e) = 0) → HasHeisenbergMapKilling p y l l') → l = 0 := by
    intro l hl hly hH
    have hlc : ∀ e, l ⟨cf e, hcf e⟩ = 0 := fun e => by
      have := hyfp l hl.2 e
      rw [hly e] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hεb0 e)
    have key := hBE (extendByZeroFromSubgroup G l) (ext_homP p G l hl) (fun e => by
        show extendByZeroFromSubgroup G l ((⟨cf e, hcf e⟩ : G) : F) = 0
        rw [extendByZeroFromSubgroup_coe]; exact hlc e) (by
      intro h' hh' hh'0
      have hl'm := restrict_mem_modPHom p G h' hh'
      have hl'y : ∀ e, (fun z : G => h' z) (y e) = 0 := fun e =>
        (hyfp (fun z : G => h' z) hl'm.2 e).trans (by
          show PadicInt.toZMod (ε e : ℤ_[p]) * h' (cf e) = 0
          rw [hh'0, mul_zero])
      obtain ⟨T, hTlc, hTm, hTy⟩ := hH _ hl'm hl'y
      have hTe : (fun x : G => extendByZeroFromSubgroup G T x) = T := funext fun x => extendByZeroFromSubgroup_coe G T x
      refine ⟨extendByZeroFromSubgroup G T, by rw [hTe]; exact hTlc, fun x hx x' hx' => ?_, fun e => ?_⟩
      · show extendByZeroFromSubgroup G T ((⟨x, hx⟩ * ⟨x', hx'⟩ : G) : F) = extendByZeroFromSubgroup G T (⟨x, hx⟩ : G) +
          extendByZeroFromSubgroup G T (⟨x', hx'⟩ : G) + extendByZeroFromSubgroup G l (⟨x, hx⟩ : G) * h' x'
        rw [extendByZeroFromSubgroup_coe, extendByZeroFromSubgroup_coe, extendByZeroFromSubgroup_coe, extendByZeroFromSubgroup_coe, hTm]
      · show extendByZeroFromSubgroup G T ((⟨cf e, hcf e⟩ : G) : F) = 0
        rw [extendByZeroFromSubgroup_coe, ← hE1' e]
        have hadd : ∀ a b : ℤ_[p], T (E e (Multiplicative.ofAdd (a + b))) =
            T (E e (Multiplicative.ofAdd a)) + T (E e (Multiplicative.ofAdd b)) := by
          intro a b
          rw [ofAdd_add, map_mul, hTm, hom_fp p (E e) l hl.2 a, hE1' e, hlc e, mul_zero, zero_mul,
            add_zero]
        have h1 := along_fp p (E e) T hadd (ε e : ℤ_[p])
        rw [show E e (Multiplicative.ofAdd (ε e : ℤ_[p])) = y e from rfl, hTy e] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left (hεb0 e))
    funext z
    have := key z z.2
    rwa [extendByZeroFromSubgroup_coe] at this
  obtain ⟨g', α', β', s, -, hCuspClassesInvariant⟩ :=
    hA3 (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_main p) G hPG R hh m v u y hv hR h2 hsep hsum hnd
  refine ⟨g', α', β', fun e => s e * y e * (s e)⁻¹, hCuspClassesInvariant, fun e => ⟨s e, (s e).2, ?_⟩, ?_⟩
  · show Cyc ((s e : F) * (y e : F) * (s e : F)⁻¹) = _
    exact AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.cyc_conj_eq_cyc_conj _ (hEcyc e (ε e))
  · obtain ⟨a, ha⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α' β' _ hCuspClassesInvariant
    exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_finrank p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_free_of_sys p a ha)
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
