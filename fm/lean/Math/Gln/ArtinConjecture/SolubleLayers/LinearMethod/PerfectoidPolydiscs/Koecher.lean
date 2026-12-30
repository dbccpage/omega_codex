import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.MaximumPrincipleBound
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.DirectImageSection
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {I : Type} (e : I → Set (Pt p (Hol (LegDisc Λ (LegIndex F N)))) → AlexanderSpanierDeRhamCochain p (Hol (MatrixLegDisc Λ N)))

structure FarguesFontaineRing.IsModerate : Prop where
  closed : ∀ i, ∀ V ⊆ Apart Λ _, IsCompact V → (small 0).Closed (𝔅.X .univ V) (dimSubLegCount F N) (e i V)
  compat : ∀ i, ∀ V ⊆ Apart Λ _, IsCompact V → ∀ V' ⊆ V, IsCompact V' → (small 0).Exact (𝔅.X .univ V') (dimSubLegCount F N) (e i V - e i V')
  growth : ∀ u, ∃ C > 0, ∀ V ⊆ Apart Λ _, IsCompact V → ∀ r > 0,
    (∀ i, (small r).Exact (𝔅.X .univ (Pt.comap (monomialPullback Λ u 1) '' V)) (dimSubLegCount F N) (e i (Pt.comap (monomialPullback Λ u 1) '' V))) →
    ∀ i, (small (C * r)).Exact (𝔅.X .univ V) (dimSubLegCount F N) (e i V)

theorem KoecherPrinciple₂.lowerSemicontinuous_decay {J : Type} [Fintype J] {c : ℝ} (c0 : 0 ≤ c) (n) : LowerSemicontinuous (decay Λ J c n) := fun x => by
  by_cases z : decay Λ J c n x = 0
  · exact fun t l => .of_forall fun y => (l.trans_eq z).trans_le (by unfold decay; positivity)
  refine ContinuousAt.lowerSemicontinuousAt (Tendsto.const_mul c (tendsto_finset_prod _ fun j m => ?_))
  obtain rfl | n0 := eq_or_ne n 0; · simp
  have ne : Real.log (x (Hol.coord _ j 1)) ≠ 0 := fun e => z (mul_eq_zero_of_right _ (Finset.prod_eq_zero m (by simp [e, n0])))
  have t := (((Pt.continuous_val (Hol.coord _ j 1)).tendsto x).log (Real.log_ne_zero.1 ne).1).abs
  exact (t.min (t.inv₀ (abs_ne_zero.2 ne))).pow n

variable {𝔅 e}
theorem FarguesFontaineRing.IsModerate.koecher [Finite I] (h : 𝔅.IsModerate e) : ∃ c > 0, ∃ n, ∀ V ⊆ Apart Λ _, IsCompact V → ∀ W,
    (small 0).Closed (Apart Λ _) (Fintype.card (LegIndex F N)) W → deRhamComplex.NullOn (Apart Λ _ \ V) W →
    (weighted (decay Λ _ c n)).Exact (Apart Λ _) (Fintype.card (LegIndex F N)) W →
    ∀ i, (small 1).Exact (𝔅.X .univ (Apart Λ _)) (dimY F N) (AlexanderSpanierDeRhamCochain.map (prP Λ N) W * e i V) := by
  have ab (V) : above (prP Λ N) (𝔅.X .univ .univ) V = 𝔅.X .univ V := by rw [𝔅.above_X, Set.univ_inter]
  have s (i) : KoecherPrinciple₂.Sec (prP Λ N) (𝔅.X .univ .univ) (Apart Λ _) (dimSubLegCount F N) (e i) := by
    constructor <;> simp only [ab]
    exacts [fun V s m d => ⟨𝔅.isSpace isClosed_univ (fun _ m => (s m).1) d.1, 𝔅.deep s d.1 d.2 (.inl rfl)⟩, h.closed i, h.compat i]
  have M : KoecherPrinciple₂.Mod fun x r => 0 < r ∧ ∀ i, KoecherPrinciple₂.HasSectionNormLt (prP Λ N) (𝔅.X .univ .univ) (dimSubLegCount F N) (e i) x r := by
    refine ⟨(·.1), fun h l => ⟨h.1.trans_le l, fun i => DepthOfSections.exact_mono h.1.le l (h.2 i)⟩, fun hC sub => ?_, fun u => ?_,
      fun d sub a r r0 pos bd x m => ⟨div_pos r0 (pos x m), fun i => (s i).max d.1 sub d.2.1 d.2.2 r0 pos (fun x m => (bd x m).2 i) m⟩⟩
    · choose r r0 H using fun i => (s i).exists_lt hC sub
      obtain ⟨B, B1, le⟩ := (Finite.bddAbove_range r).exists_ge 1
      exact ⟨B, fun x m => ⟨one_pos.trans_le B1, fun i => DepthOfSections.exact_mono (r0 i).le (le _ ⟨i, rfl⟩) (H i x m)⟩⟩
    obtain ⟨C, C0, H⟩ := h.growth u
    simp only [KoecherPrinciple₂.HasSectionNormLt, ab]
    exact ⟨C, fun x m => ⟨mapsTo_apart _ _ m, fun r k => ⟨mul_pos C0 k.1,
      H {x} (Set.singleton_subset_iff.2 m) isCompact_singleton r k.1 (by rw [Set.image_singleton]; exact k.2)⟩⟩⟩
  obtain ⟨c, c0, n, bd⟩ := M.bound
  refine ⟨c, c0, n, fun V sub hV W cl z ex i => ?_⟩
  have sp := (isSpace_spec _).openIn (openIn_apart (Λ := Λ) (LegIndex F N))
  have := (s i).product (w := decay Λ _ c n) hV sub (fun _ => by unfold decay; positivity) (KoecherPrinciple₂.lowerSemicontinuous_decay c0.le n) (fun x m => ⟨inv_pos.1 (bd x m).1, (bd x m).2 i⟩)
    (Int.natCast_nonneg _) sp (by rw [ab]; exact 𝔅.isSpace isClosed_univ (fun _ m => m.1) sp) cl z ex
  rwa [ab, add_sub_cancel] at this
end ArtinSoluble.L.BerkovichSpaces
