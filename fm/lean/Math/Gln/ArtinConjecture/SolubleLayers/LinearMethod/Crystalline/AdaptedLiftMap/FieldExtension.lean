import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
open Filter Topology
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {L : Lift p A ν}

theorem prod_recip {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] [HasQuad K] (le : K ≤ K') (k : Bool → ℕ)
    (w : weil K) (w' : weil K') (e : w.1 = w'.1) : ∏ σ : Emb p K', σ (recip w') ^ k (side σ) = ∏ σ : Emb p K, σ (recip w) ^ k (side σ) := by
  classical
  have sd (τ : Emb p K') : side (τ.comp (IntermediateField.inclusion le)) = side τ := decide_eq_decide.2
    ⟨fun h x e => h ⟨x, HasQuad.mem _ (congrArg Subtype.val e)⟩ (Subtype.ext (congrArg Subtype.val e :)),
      fun h x e => h (IntermediateField.inclusion le x) (by rw [← map_pow, e])⟩
  have : recip w = normAlong (IntermediateField.inclusion le) (recip w') :=
    (congrArg recip (Subtype.ext (by simpa using e))).trans (recip_conj (s := 1) (fun _ => rfl) w')
  rw [this, ← Finset.prod_fiberwise _ fun τ : Emb p K' => τ.comp (IntermediateField.inclusion le)]
  refine Finset.prod_congr rfl fun σ _ => Eq.trans ?_ (congrArg (· ^ _) (LocalCharacterWeights.emb_norm (IntermediateField.inclusion le) σ (recip w').1).symm)
  simp only [← Finset.prod_pow]
  exact Finset.prod_congr (by congr) fun τ m => by rw [← sd, show τ.comp _ = σ by simpa using m]

theorem up (h : L.Adapted S) (k : S.Below S') : L.Adapted S' := by
  let f : S'.H S'.v → S.H S.v := Subgroup.inclusion (IntermediateField.fixingSubgroup_le k.le)
  let F (w : weil (S'.K S'.v)) : weil (S.K S.v) := ⟨w.1, IntermediateField.fixingSubgroup_le k.le w.2⟩
  have ψ (j g) := k.ψ j (f g) g rfl
  have pr (j) (w : weil (S'.K S'.v)) : ∏ σ : Emb p (S'.K S'.v), σ (recip w) ^ S'.gap (S'.v, j) σ =
      ∏ σ : Emb p (S.K S.v), σ (recip (F w)) ^ S.gap (S.v, j) σ := by
    simp only [Site.gap, k.top, k.wt]
    exact prod_recip k.le (fun s => (S.top - S.wt (S.v, j) s).toNat) (F w) w rfl
  refine ⟨⟨fun a b => h.rep.mul (f a) (f b), h.rep.cont.comp (f := f) (continuous_subtype_val.subtype_mk _), fun g i j => ?_⟩,
    h.algebraic.imp fun B b => ⟨b.1, fun a ⟨g, e⟩ => b.2 ⟨f g, e⟩⟩, h.l_ne, fun j w => ?_, fun w i j => ?_, h.red_eq,
    fun i j o => (h.off i j (k.up ▸ o)).imp_right fun e g => ?_⟩
  · rw [Site.ψ₀, ψ]; exact h.rep.red_eq (f g) i j
  · rw [pr]; exact h.l_eq j (F w)
  · refine Eq.trans (congrArg (· • L.X i j) ?_) (h.period (F w) i j)
    rw [CrystallineBlocks.δ_apply (S'.v, j), CrystallineBlocks.δ_apply (S.v, j), pr, onUnits_recip, onUnits_recip, ψ]; rfl
  · rw [ψ]; exact e (f g)

end ArtinSoluble.L.Crys.CrystallineNaturality
