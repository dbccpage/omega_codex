import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairOverconvergence
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetValue
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairValueSum
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem pair_value' (hS : S.IsUniv) (h : ℕ) : ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 → ∃ u : ℤ → ℂ_[p]ˣ, ∀ W m D, ∀ g ∈ Vec.cpt K N, IsBox F h W →
    (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
    algebraMap _ ℂ_[p] ∘ Ω = W.indicator (fun k => monom m D (k.1 * g * k.2)) → ∀ α β,
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (PairMeasure F S s (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω) α β) y.2 = u (deg m D) *
      tn F s (fun k => tn F (!s) (fun k' => algebraMap _ ℂ_[p] (Ω (k, k'))) y.1 β) y.1 α := by
  obtain ⟨𝔉, h𝔉⟩ := tile (N := N) F h
  obtain ⟨j, tl, ⟨r, so, lv⟩, sh_o, sh_v, h', box⟩ := (h𝔉.and ((loc F s hS 𝔉).and ((shift_over F (S := S) s 𝔉).and
    ((shift_value F s hS 𝔉).and (AsmValue.coset_box (N := N) F 𝔉))))).exists
  have co : CosOver F S s 𝔉 j r := sh_o r so
  filter_upwards [lv, sh_v r so, S.of_near (E.eventually_conv (AsmValue.isPoint K) r),
    S.of_far (Vec.eventually_far.2 fun i => ⟨0, fun x _ hx => hx.isAlg⟩)] with y hlv hsv conv alg η
  obtain ⟨u, hu⟩ := hlv η
  refine ⟨u, fun W m D g hg hW big Ω hΩ α β => ?_⟩
  obtain ⟨t, cpt, disj, eW⟩ := tl W hW g hg
  let C (i : t) := coset F 𝔉 j g i.1.1 i.1.2
  let P (i : t) := (C i).indicator Ω
  have hC (i : t) : IsBox F h' (C i) := box g hg _ (cpt _ i.2).1 _ (cpt _ i.2).2
  have hP (i : t) : algebraMap _ ℂ_[p] ∘ P i = (C i).indicator fun k => monom m D (k.1 * g * k.2) := by
    funext k
    by_cases c : k ∈ C i
    · have w : k ∈ W := eW ▸ Set.mem_iUnion₂.2 ⟨i.1, i.2, c⟩
      simpa [P, c, w] using congrFun hΩ k
    · simp [P, c]
  have hΩ_eq : Ω = ∑ i, P i := by
    have z : Ω = W.indicator Ω := funext fun k => by
      by_cases w : k ∈ W
      · rw [Set.indicator_of_mem w]
      · rw [Set.indicator_of_notMem w]
        have c : algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k) = 0 := (congrFun hΩ k).trans (Set.indicator_of_notMem w _)
        exact Subtype.ext (norm_eq_zero.1 ((norm_algebraMap' ℂ_[p] (Ω k).1).symm.trans ((congrArg norm c).trans norm_zero)))
    conv_lhs => rw [z, eW, Finset.indicator_biUnion t _ disj]
    funext k; simp only [Finset.sum_apply, P, C]
    exact (Finset.sum_coe_sort t fun ab => (coset F 𝔉 j g ab.1 ab.2).indicator Ω k).symm
  obtain ⟨-, e⟩ := HolderOverconvergence.mu₂_sum (S := S) (s := s)
    (fun i => HolderOverconvergence.hol_map (HolderOverconvergence.hol_base (F := F) (h := h') (⟨C i, m, D, g, hg, hC i, hP i⟩ : algebraMap _ ℂ_[p] ∘ P i ∈ base N F h'))
      (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)))) 1 Finset.univ α β
  have e' : algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ Ω = ∑ i, (1 : t → E.𝔸 (NormalClosureIntegers K)) i • (algebraMap _ (E.𝔸 (NormalClosureIntegers K)) ∘ P i) := by
    funext k; simp [hΩ_eq, Finset.sum_apply]
  rw [e', e]
  simp only [Pi.one_apply, one_mul]
  refine (Bdry.Conv.val_sum conv _ fun i _ => co g hg _ (cpt _ i.2).1 _ (cpt _ i.2).2 m D (P i) (hP i) α β).trans
    ((Finset.sum_congr rfl fun i _ => hsv u hu g hg _ (cpt _ i.2).1 _ (cpt _ i.2).2 m D big (P i) (hP i) α β).trans ?_)
  rw [← Finset.mul_sum]
  congr 1
  refine (AsmValue.doubleVector_finset_sum F s Finset.univ hC alg big g (fun i => algebraMap _ ℂ_[p] ∘ P i) hP α β).symm.trans ?_
  simp only [hΩ_eq, Finset.sum_apply, map_sum, Function.comp_apply]

end ArtinAllFieldsProofs.AnalyticPairing
