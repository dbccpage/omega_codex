import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.SortedRadii
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.EmbeddingClass
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.Scaling
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.RadialClass
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} {σ : LegIndex F N → Emb p K}

theorem smooth_mul {χ : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsLocallyConstant χ) (k : IsLocallyConstant ϑ) : IsLocallyConstant ⇑(χ * ϑ) := h.mul k

theorem torusFn_isCc (hε : ∀ k, IsLocallyConstant (ε k)) : IsCc (torusFn ε) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_,
    .intro (isCompact_pi_infinite fun _ => PerfectoidCovers.isCompact_units (S := {1}) isCompact_singleton (by simp)) fun t h => ?_⟩
  · filter_upwards [eventually_all.2 fun k => ((SheetPushforward.smooth_unitFn (hε k)).comp_continuous (continuous_apply k)).eventually_eq a] with t h
    exact Finset.prod_congr rfl fun k _ => h k
  · obtain ⟨k, h⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg h)

theorem IsEmbeddingClass.push [NeZero N] (hε : ∀ k, IsLocallyConstant (ε k)) (hϑ : IsLocallyConstant ϑ) {B} (h : IsEmbeddingClass Λ (fun k => ε k * ϑ) σ B) (u o) :
    ∀ᶠ t in 𝓝[>] 0, ∃ U V, IsEigenclassSheet U V ε ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) ∧ 𝔅.IsPush U (Tri F N) ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) (𝔅.std V (torusFn ε))
      (vol true (blockProd u)⁻¹ • AlexanderSpanierDeRhamCochain.map (twoSidedMulPullback F (diag (blockProd u)⁻¹) 1) B.out) := by
  have hχ := fun k => smooth_mul (hε k) hϑ
  have cc := torusFn_isCc hε
  obtain ⟨g, s, H, cls⟩ := h.exists_block 𝔅 hχ o
  obtain ⟨b, cls, sheet, pos⟩ := (cls.and ((on_sheet 𝔅 hχ H).and self_mem_nhdsWithin)).exists
  filter_upwards [SheetPushforward.isLegSheet Λ hε hϑ σ 1 o, SheetPushforward.isLegSheet Λ hε hϑ σ u o, Ioo_mem_nhdsGT one_pos,
    eventually_all.2 fun j => (SheetPushforward.tendsto_radius (o j)).eventually_lt_const pos] with t hU hU' ht lt
  have e1 (j : LegIndex F N) : SheetPushforward.legOver Λ 1 j = legAt Λ j := by rw [SheetPushforward.legOver, inv_one, actP_one]; rfl
  have eu (I) : SheetPushforward.box Λ σ u I = Pt.comap (monomialPullback Λ u⁻¹ 1) ⁻¹' SheetPushforward.box Λ σ 1 I := by
    simp only [SheetPushforward.box, e1]
    exact Set.ext fun y => ⟨fun m => ⟨mapsTo_comap_actP _ _ m.1, m.2⟩, fun m => ⟨SheetPushforward.comap_inv Λ u y ▸ mapsTo_comap_actP u 1 m.1, m.2⟩⟩
  rw [eu, eu] at hU'
  rw [AlexanderSpanierDeRhamCochain.beta, inv_one, actP_one, AlexanderSpanierDeRhamCochain.map_id] at hU
  rw [show (blockProd u)⁻¹ = blockProd u⁻¹ from funext fun k => by simp [blockProd]]
  have r0 (j) := pow_pos ht.1 (o j + 1)
  have le : circles Λ σ (fun j => t ^ (o j + 1)) ⊆ SheetPushforward.box Λ σ 1 fun j => .Ioo (t ^ (o j + 1) / 2) (2 * t ^ (o j + 1)) := fun y m =>
    ⟨m.1, fun j => by rw [e1]; exact SheetPushforward.thin_mono (Set.singleton_subset_iff.2 (Set.mem_Ioo.2 ⟨half_lt_self (r0 j), lt_two_mul_self (r0 j)⟩)) (m.2 j)⟩
  have is := cls _ fun j => ⟨r0 j, (lt j).le⟩
  refine ⟨_, _, hU', push_move cc hU hU' ⟨_, is.1, (B.is_out.eq_iff is).2 rfl, fun x hx => ?_, fun c => ?_⟩⟩
  · exact Wall.germ_eq_zero.1 (not_not.1 fun n => hx.2 ((supp_legs 𝔅 H hx.1.1.1 n).mem_image le hx.1.1.1 hx.1.2))
  · exact sheet _ (fun j => ⟨r0 j, lt j⟩) (fun i j l => pow_lt_pow_right_of_lt_one₀ ht.1 ht.2 (by omega)) _ _ hU le _
      (𝔅.isStdFn hU.apart hU.compact cc) (𝔅.std_closed hU.apart hU.compact cc) c (𝔅.closedIn_X (fun _ m => (hU.apart (hU.le m)).1) (hϑ.isClosed_fiber c))
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
