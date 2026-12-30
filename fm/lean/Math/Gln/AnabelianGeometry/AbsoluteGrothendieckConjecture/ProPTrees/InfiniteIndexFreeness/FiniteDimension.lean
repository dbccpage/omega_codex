import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.ExtensionByZero
namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem homModP_zero {F : Type} [Group F] [TopologicalSpace F] (K : Subgroup F) :
    isLocallyConstantHomZMod p K (0 : F → ZMod p) :=
  ⟨IsLocallyConstant.const 0, fun _ _ _ _ => by simp⟩

theorem fr_fd_main : AbsoluteGrothendieck.ProPTreeDecomposition.FD_Cut p := by
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t hP hS hT v
  classical
  let Ω := orbitRel.Quotient F V
  let q : V → Ω := fun w => Quotient.mk (orbitRel F V) w
  let r : Ω → V := fun ω => if ω = q v then v else ω.out
  have hr0 : r (q v) = v := if_pos rfl
  have hqr : ∀ ω, q (r ω) = ω := by
    intro ω
    by_cases hω : ω = q v
    · rw [hω, hr0]
    · show q (if ω = q v then v else ω.out) = ω
      rw [if_neg hω]
      exact Quotient.out_eq ω
  have hqs : ∀ (x : F) w, q (x • w) = q w := fun x w => Quotient.sound ⟨x, rfl⟩
  have hcov : ∀ w, ∃ ω, ∃ x : F, x • r ω = w := by
    intro w
    obtain ⟨y, hy⟩ := Quotient.exact (hqr (q w))
    have hy' : y • w = r (q w) := hy
    exact ⟨q w, y⁻¹, by rw [← hy', inv_smul_smul]⟩
  have hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω' := by
    intro ω ω' x hx
    calc ω = q (r ω) := (hqr ω).symm
      _ = q (x • r ω) := (hqs x _).symm
      _ = q (r ω') := by rw [hx]
      _ = ω' := hqr ω'
  have := finiteDimensional_surfaceHoms p F g a b hS
  have hker : LinearMap.ker (fr_Phi p c o t (stabilizer F v) v) ≤
      LinearMap.range (fr_res p (stabilizer F v)) := by
    intro h hh0
    have h0 : fr_Phi p c o t (stabilizer F v) v h = 0 := hh0
    let h' : Ω → F → ZMod p := fun ω => if ω = q v then fr_ext p (stabilizer F v) h else 0
    have hz : ∀ ω (x : F) (i : Fin k) (s : Bool), x • r ω = baseEdgeEndpoint c o t (i, s) →
        ∀ y ∈ Cyc (c i), h' ω (x⁻¹ * y * x) = 0 := by
      intro ω x i s hx y hy
      by_cases hω : ω = q v
      · subst hω
        rw [hr0] at hx
        show (if q v = q v then fr_ext p (stabilizer F v) h else 0) (x⁻¹ * y * x) = 0
        rw [if_pos rfl]
        exact fr_van p c o t hT v h h0 i s x hx y hy
      · show (if ω = q v then fr_ext p (stabilizer F v) h else 0) (x⁻¹ * y * x) = 0
        rw [if_neg hω]
        rfl
    have hh : ∀ ω, isLocallyConstantHomZMod p ((stabilizer F (r ω)).comap (MonoidHom.id F)) (h' ω) := by
      intro ω
      rw [Subgroup.comap_id]
      by_cases hω : ω = q v
      · subst hω
        rw [hr0]
        show isLocallyConstantHomZMod p _ (if q v = q v then fr_ext p (stabilizer F v) h else 0)
        rw [if_pos rfl]
        exact fr_ext_hom p _ h
      · show isLocallyConstantHomZMod p _ (if ω = q v then fr_ext p (stabilizer F v) h else 0)
        rw [if_neg hω]
        exact homModP_zero p _
    have hcomp : ∀ i ω ω' (x x' : F), (MonoidHom.id F) x • r ω = t (baseEdge c i) →
        (MonoidHom.id F) x' • r ω' = o (baseEdge c i) →
        ∀ y ∈ (Cyc (c i)).comap (MonoidHom.id F),
          h' ω (x⁻¹ * y * x) = h' ω' (x'⁻¹ * y * x') := by
      intro i ω ω' x x' hx hx' y hy
      rw [hz ω x i true hx y hy, hz ω' x' i false hx' y hy]
    obtain ⟨χ, hχlc, hχadd, hχ⟩ := vertexPreimageHomsExtend_holds p F F (MonoidHom.id F) continuous_id
      (fun x => ⟨x, rfl⟩) k c V o t hT Ω r hcov hdist h' hh hcomp
    refine ⟨⟨χ, hχlc, hχadd⟩, ?_⟩
    apply Subtype.ext
    funext s
    have hs : (s : F) ∈ (stabilizer F (r (q v))).comap (MonoidHom.id F) := by
      rw [Subgroup.comap_id, hr0]
      exact s.2
    have e := hχ (q v) s hs
    show χ s = (h : stabilizer F v → ZMod p) s
    rw [e]
    show (if q v = q v then fr_ext p (stabilizer F v) h else 0) s = _
    rw [if_pos rfl]
    exact fr_ext_mem p _ h s.2
  have : FiniteDimensional (ZMod p) (LinearMap.ker (fr_Phi p c o t (stabilizer F v) v)) :=
    Submodule.finiteDimensional_of_le hker
  show Module.Finite (ZMod p) _
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (fr_Phi p c o t (stabilizer F v) v)
    (IsNoetherian.noetherian _) ?_
  rw [top_inf_eq]
  exact Module.Finite.iff_fg.mp inferInstance
end
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeFundamentalGroup
