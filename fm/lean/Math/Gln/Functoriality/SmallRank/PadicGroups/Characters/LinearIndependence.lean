import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
open scoped Topology ENNReal ComplexConjugate Classical InnerProductSpace Pointwise
open MeasureTheory Filter
open AutomorphicComparison (Rp)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.SmoothConvolutionOperator
open LocalHarmonicAnalysis.GelfandKazhdan (dual_ext orb_lc)
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
  {ρ : Rp G} {f f' : G → ℂ} {K : Subgroup G}
theorem dens_abs {R ι : Type} [Ring R] [Fintype ι] (M : ι → Type) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    [∀ k, IsSimpleModule R (M k)] (hn : ∀ k k', k ≠ k' → ∀ S : M k →ₗ[R] M k', S = 0) (k₀ : ι) (S : ∀ k, Finset (M k)) :
    ∃ r : R, ∀ k, ∀ y ∈ S k, r • y = if k = k₀ then y else 0 := by
  have z : ∀ (T : Module.End R (∀ k, M k)) k k' y, k ≠ k' → T (Pi.single k y) k' = 0 := fun T k k' y ne =>
    LinearMap.congr_fun (hn k k' ne (LinearMap.proj k' ∘ₗ T ∘ₗ LinearMap.single R _ k)) y
  let p : Module.End (Module.End R (∀ k, M k)) (∀ k, M k) :=
    { toFun := fun x => Pi.single k₀ (x k₀)
      map_add' := fun _ _ => Pi.single_add _ _ _
      map_smul' := fun T x => by
        change Pi.single k₀ (T x k₀) = T (Pi.single k₀ (x k₀))
        ext k
        by_cases h : k = k₀
        · subst h
          conv_lhs => rw [Pi.single_eq_same, ← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
          exact Finset.sum_eq_single k (fun b _ hb => z T _ _ _ hb) (by simp)
        · rw [Pi.single_eq_of_ne h, z T _ _ _ (Ne.symm h)] }
  obtain ⟨r, hr⟩ := jacobson_density p (Finset.univ.biUnion fun k => (S k).image (Pi.single k))
  refine ⟨r, fun k y hy => ?_⟩
  have := congrFun (hr (Pi.single k y)
    (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩)) k
  rw [Pi.smul_apply, Pi.single_eq_same] at this
  rw [← this]
  change (Pi.single k₀ ((Pi.single k y : ∀ k, M k) k₀) : ∀ k, M k) k = _
  split_ifs with h
  · subst h; simp
  · rw [Pi.single_eq_of_ne h]
theorem eq_span' {V : Type} [AddCommGroup V] [Module ℂ V] (f g : V →ₗ[ℂ] V) (S : Finset V) (h : ∀ x ∈ S, f x = g x) {x}
    (hx : x ∈ Submodule.span ℂ (S : Set V)) : f x = g x := LinearMap.eqOn_span (fun x hx => h x hx) hx
theorem dens_fam {ι : Type} [Fintype ι] (ρ : ι → Rp G) (hi : ∀ k, SymplecticTransfer.Irred (ρ k).π)
    (hn : ∀ k k', AutomorphicRepresentationsGL.IsIsomorphicRep (ρ k) (ρ k') → k = k') (k₀ : ι) (W : ∀ k, Submodule ℂ (ρ k).Y)
    [∀ k, FiniteDimensional ℂ (W k)] : ∃ r : MonoidAlgebra ℂ G, ∀ k, ∀ y ∈ W k,
      (ρ k).π.asAlgebraHom r y = if k = k₀ then y else 0 := by
  let : ∀ k, Module (MonoidAlgebra ℂ G) (ρ k).Y := fun k => Module.compHom _ (ρ k).π.asAlgebraHom.toRingHom
  have sm : ∀ k (r : MonoidAlgebra ℂ G) (y : (ρ k).Y), r • y = (ρ k).π.asAlgebraHom r y := fun _ _ _ => rfl
  have sc : ∀ k (c : ℂ) (y : (ρ k).Y), (algebraMap ℂ (MonoidAlgebra ℂ G) c) • y = c • y := fun k c y => by
    rw [sm, AlgHom.commutes]; rfl
  have sg : ∀ k g (y : (ρ k).Y), (MonoidAlgebra.of ℂ G g) • y = (ρ k).π g y := fun k c y => by
    rw [sm, Representation.asAlgebraHom_of]
  clear_value this
  have : ∀ k, IsSimpleModule (MonoidAlgebra ℂ G) (ρ k).Y := fun k => by
    have := (hi k).1
    refine { eq_bot_or_eq_top := fun U => ?_ }
    let U' : Submodule ℂ (ρ k).Y :=
      { U.toAddSubmonoid with smul_mem' := fun c x h => by rw [← sc]; exact U.smul_mem _ h }
    rcases (hi k).2 U' fun g x h => by rw [← sg]; exact U.smul_mem _ h with e | e
    · exact .inl (eq_bot_iff.2 fun x h => (e.le h : x ∈ (⊥ : Submodule ℂ _)))
    · exact .inr (eq_top_iff.2 fun x _ => (e.ge trivial : x ∈ U'))
  choose S hS using fun k => (Submodule.fg_iff_finiteDimensional (W k)).2 inferInstance
  obtain ⟨r, hr⟩ := dens_abs (R := MonoidAlgebra ℂ G) (fun k => (ρ k).Y) (fun k k' ne S => by
    let S' : (ρ k).Y →ₗ[ℂ] (ρ k').Y :=
      { toFun := S, map_add' := S.map_add, map_smul' := fun c x => by rw [← sc, S.map_smul, sc]; rfl }
    by_contra h
    refine ne (hn k k' (LocalHarmonicAnalysis.iso_of_irreducible_of_ne_zero₂ (hi k) (hi k') (φ := S') (fun e => h (LinearMap.ext fun x => (LinearMap.congr_fun e x : S' x = _)))
      fun g x => ?_))
    rw [← sg, ← sg]; exact S.map_smul _ _) k₀ S
  refine ⟨r, fun k y hy => ?_⟩
  rw [← hS] at hy
  have := hr k
  simp only [sm] at this
  split_ifs at this ⊢
  · exact eq_span' _ LinearMap.id _ this hy
  · exact eq_span' _ 0 _ this hy
theorem ex_left (hf : IsLocallyConstantCompactSupport₂ f) (r : MonoidAlgebra ℂ G) :
    ∃ h, IsLocallyConstantCompactSupport₂ h ∧ ∀ ρ : Rp G, SymplecticTransfer.Smooth ρ.π → opR μ ρ h = ρ.π.asAlgebraHom r * opR μ ρ f := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact ⟨_, IsLocallyConstantCompactSupport.left hf g, fun ρ hs => by rw [op_left hs hf, Representation.asAlgebraHom_of]⟩
  | add a b ha hb =>
    obtain ⟨a', a1, a2⟩ := ha
    obtain ⟨b', b1, b2⟩ := hb
    exact ⟨_, IsLocallyConstantCompactSupport.lin a1 b1 1, fun ρ hs => by rw [op_lin hs a1 b1, a2 ρ hs, b2 ρ hs, one_smul, map_add, add_mul]⟩
  | smul c a ha =>
    obtain ⟨a', a1, a2⟩ := ha
    exact ⟨_, IsLocallyConstantCompactSupport.lin a1 isLocallyConstantCompactSupport_zero c, fun ρ hs => by
      rw [op_lin hs a1 isLocallyConstantCompactSupport_zero, a2 ρ hs, op_zero hs, add_zero, map_smul, smul_mul_assoc]⟩
end SimpleTraceFormula.SmoothConvolutionOperator
namespace SimpleTraceFormula
open SmoothConvolutionOperator
theorem ind : SmoothRepFamilyProperty := fun G _ _ _ _ μ _ lg ι _ ρ c hρ hn h => funext fun k₀ => by
  have := (hρ k₀).1.2.1
  obtain ⟨y, hy⟩ := exists_ne (0 : (ρ k₀).Y)
  obtain ⟨K, ho, hc, hK⟩ := lg.fix (hρ k₀).1.1 y
  have := fun k => SymplecticTransfer.LB.fd_adm (hρ k).2 ho
  obtain ⟨r, hr⟩ := dens_fam ρ (fun k => (hρ k).1.2) hn k₀ fun k => SymplecticTransfer.LB.fx (ρ k).π K
  have d := doubleCoset_locConstCompact ho hc
  obtain ⟨f, hf, e⟩ := ex_left (μ := μ) d r
  have e' : ∀ k, trR μ (ρ k) f = if k = k₀ then trR μ (ρ k) (doubleCosetIndicator₄ K 1) else 0 := fun k => by
    have : opR μ (ρ k) f = if k = k₀ then opR μ (ρ k) (doubleCosetIndicator₄ K 1) else 0 := LinearMap.ext fun y => by
      rw [e _ (hρ k).1.1, Module.End.mul_apply, hr k _ (op_mem (hρ k).1.1 d subgroupIndicator_biInvariant y)]
      split_ifs <;> rfl
    rw [trR, this]
    split_ifs
    · rfl
    · exact finiteRankTrace_zero
  have := h f hf
  simp only [e', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, trR_dcf_eq_measureReal_mul_finrank (hρ _).2 ho hc] at this
  refine (mul_eq_zero.1 this).resolve_right (mul_ne_zero (vol_ne ho hc) (Nat.cast_ne_zero.2 fun z => hy ?_))
  rwa [Submodule.finrank_eq_zero.1 z] at hK
end SimpleTraceFormula
