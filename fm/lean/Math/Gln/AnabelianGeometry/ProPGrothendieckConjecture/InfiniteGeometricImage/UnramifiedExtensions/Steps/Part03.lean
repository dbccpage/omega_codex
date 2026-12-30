import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.InnerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Frames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier Filter
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable {𝒜 : Fr} (k0 : K0 𝒜) (vf : VF' 𝒜) (tv : TV' 𝒜)
include k0 vf tv
theorem mu_a : SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => (∀ v (M : MarkedSurfaceGroups.MarkedGroupWithDouble p), M.g = G.gv v → M.n + 1 = G.nv v → AE' 𝒜 M.Q fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (u e) τ) → HasInfiniteOuterImage κ Γ → ∃ e, ¬ IsOfFinOrder (u e)) →
    AE' 𝒜 F fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → HasInfiniteOuterImage κ Γ → ∃ e, ¬ IsOfFinOrder (u e) := by
  intro p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR ih E _ _ _ _ _ j κ Γ ar u cu kp u1 inf
  by_contra! fo
  suffices ∀ v, ∀ᶠ e in nhds 1, e ∈ Γ → κ e ∈ innerOnSubgroup (G.D v) from tv p F k n g G x p2 pr hG hR E j κ Γ ar (((kp.and ((((IsLocallyConstant.iff_continuous _).2 (U.v1_cm.comp (Units.continuous_val.comp cu))).isOpen_fiber 1).mem_nhds (by simp))).and
    (eventually_all.2 this)).mono fun e h => ⟨U.padicInt_unit_eq_one_of_isOfFinOrder_of_toZMod p2 (fo e) h.1.2 ▸ h.1.1, fun m v => h.2 v m⟩) inf
  intro v
  obtain ⟨M, ι, N, j', κ', -, -, b3, b4, b5, cN, ar', s1, s2, ev, -⟩ := vf p F k n g G x p2 pr hG hR E j κ Γ ar u cu kp u1 v
  have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
  have fi : ¬ HasInfiniteOuterImage κ' (Γ.subgroupOf N) := fun i => (ih v M b4 b5 N j' κ' _ ar' (u.comp N.subtype) (cu.comp continuous_subtype_val) s2 i).elim fun e o => o (fo _)
  obtain ⟨cj, ij, hκ, -, cΓ, X, _, _, _, _, _, π, cπ, kπ⟩ := k0 p F E j κ Γ p2 ar
  have cκ : Continuous fun z : E × F => κ z.1 z.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)
  have jX : j.range ≤ (innerOnSubgroup (G.D v)).comap κ := by rintro _ ⟨q, rfl⟩; exact ⟨q, fun d _ => ij (by simp [hκ])⟩
  have : CompactSpace (Γ.subgroupOf N) := isCompact_iff_compactSpace.1 (cΓ.preimage continuous_subtype_val).isCompact
  let H := (((innerOnSubgroup (G.D v)).comap κ).subgroupOf N).subgroupOf (Γ.subgroupOf N)
  have : H.FiniteIndex := ⟨fun z => fi ((Subgroup.relIndex_comap ..).symm.trans (Subgroup.relIndex_eq_zero_of_le_left (K := ((innerOnSubgroup (G.D v)).comap κ).subgroupOf N) (fun e ⟨q, h⟩ => ⟨ι q, fun d m => by
    obtain ⟨y, rfl⟩ := b3.ge m
    exact (s1 e y).trans (by simp [← h])⟩) z))⟩
  have c : Continuous fun e : Γ.subgroupOf N => e.1.1 := continuous_subtype_val.comp continuous_subtype_val
  filter_upwards [ev, (((H.isOpen_of_isClosed_of_finiteIndex ((isClosed_comap_of_continuous_action cκ _).preimage c)).isClosed_compl.isCompact.image (cπ.comp c)).isClosed.isOpen_compl.preimage cπ).mem_nhds (x := 1)
    fun ⟨e, a, b⟩ => a (jX (kπ.le ⟨b.trans (map_one π), e.2⟩))] with e ⟨q, a⟩ b m
  have w := kπ.ge ⟨q, rfl⟩
  exact (mul_mem_cancel_left (jX ⟨q, rfl⟩)).1 (by_contra fun o => b ⟨⟨⟨_, a⟩, Γ.mul_mem w.2 m⟩, o, (map_mul ..).trans (mul_eq_right.2 w.1)⟩)
theorem frameClass_implication (sn : SN' 𝒜) : MM' 𝒜 := by
  intro p _ M
  induction e : 3 * M.g + M.n using Nat.strong_induction_on generalizing M with
  | _ c ih =>
  intro E _ _ _ _ _ j κ Γ ar u cu b inf
  obtain ⟨G, gd, rg, -, a⟩ | h := sn p M E j κ Γ ar u cu b inf
  swap
  · exact h.1
  refine mu_a k0 vf tv p M.Q _ _ _ G _ M.Y.odd M.pro gd rg (fun v M' e1 e2 => ih _ ?_ M' rfl) E j κ Γ ar u cu a (fun e ⟨q, h⟩ => (b e).elim fun _ t => (MarkedSurfaceGroups.canonical_iff_exists_doubleEquations.1 (MarkedSurfaceGroups.double_automorphism_conj q)).2.elim fun _ w => MarkedSurfaceGroups.actsOnSecondHomologyBy_scalar_unique w.1 (h ▸ t)) inf
  have c1 : ∑ w, G.gv w + 1 = M.g + G.r := gd.2.2.2.1
  have c2 : ∑ w, G.nv w = 2 + (M.n + 1) := by
    simpa [AbsoluteGrothendieck.MarkedGraphOfGroups.GraphFlag] using Fintype.card_congr ((Equiv.sigmaCongrRight G.ev).trans (Equiv.sigmaFiberEquiv G.vx))
  have c3 := Finset.card_nsmul_le_sum (Finset.univ.erase v) (fun w => 3 * G.gv w + G.nv w) 3 fun w _ => by have := (gd.1.1 w).2.1.2.1; omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v)] at c1 c2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at c3
  omega
theorem mu_of (sn : SN' 𝒜) : MM' 𝒜 ∧ MU' 𝒜 := ⟨frameClass_implication k0 vf tv sn, fun p _ F _ _ _ _ _ _ k n g G x p2 pr hG hR => mu_a k0 vf tv p F k n g G x p2 pr hG hR fun _ M _ _ => frameClass_implication k0 vf tv sn p M⟩
end ProPGrothendieck.SO.W
