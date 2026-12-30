import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Layers.ExponentCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.KernelsAgree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Torsion.OpenSubgroupShape
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.TriangleThreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TranslationInvariantMass

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p}
theorem o2_emb (hA : IsFiniteIndexLocalAction j κ r) : IsClosedEmbedding j := hA.2.2.1.isClosedEmbedding hA.2.2.2.1
omit [Pf P] [Pf E] in
theorem image_action_eq_conj_of_localAction (hA : IsFiniteIndexLocalAction j κ r) (e q) : j (κ e q) = e * j q * e⁻¹ := hA.2.2.2.2.2.2.2.1 e q
theorem continuous_orbit_of_isFiniteIndexLocalAction (hA : IsFiniteIndexLocalAction j κ r) (q : P) : Continuous fun e => κ e q := by
  rw [(o2_emb hA).isInducing.continuous_iff, show (j ∘ fun e => κ e q) = fun e => e * j q * e⁻¹ from funext fun e => image_action_eq_conj_of_localAction hA e q]
  fun_prop
theorem continuous_apply_of_isFiniteIndexLocalAction (hA : IsFiniteIndexLocalAction j κ r) (e : E) : Continuous (κ e) := by
  have := hA.2.2.1
  rw [(o2_emb hA).isInducing.continuous_iff, show (j ∘ κ e) = fun q => e * j q * e⁻¹ from funext fun q => image_action_eq_conj_of_localAction hA e q]
  fun_prop
def o2K (κ : E →* MulAut P) (V : Subgroup P) (hV : ∀ e q, q ∈ V → κ e q ∈ V) : E →* MulAut V where
  toFun e :=
    { toFun := fun v => ⟨κ e v, hV e v v.2⟩
      invFun := fun v => ⟨κ e⁻¹ v, hV e⁻¹ v v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp
theorem o2_ax (hA : IsFiniteIndexLocalAction j κ r) (V : Subgroup P) [V.Normal] (o : IsOpen (V : Set P)) (hV : ∀ e q, q ∈ V → κ e q ∈ V)
    (pro : ∀ U : OpenSubgroup V, ∃ e, U.toSubgroup.index = p ^ e) (ix : ∃ m, V.index = p ^ m) : IsFiniteIndexLocalAction (j.comp V.subtype) (o2K κ V hV) r := by
  obtain ⟨a1, -, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hA
  refine ⟨a1, fun N oN _ => pro ⟨N, oN⟩, a3.comp continuous_subtype_val, a4.comp Subtype.val_injective, a5, a6, ?_, fun e q => a8 e q, ?_, fun e he => ?_⟩
  · exact MonoidHom.ext fun v => DFunLike.congr_fun a7 v.1
  · obtain ⟨W, oW, hW⟩ := (a3.isClosedEmbedding a4).isInducing.isOpen_iff.1 o
    have w1 : (1 : E) ∈ W := by
      have : (1 : P) ∈ j ⁻¹' W := hW ▸ V.one_mem
      simpa using this
    filter_upwards [a9, oW.mem_nhds w1] with e h1 h2 h3
    obtain ⟨q, rfl⟩ := h1 h3
    exact ⟨⟨q, by have : q ∈ j ⁻¹' W := h2; rwa [hW] at this⟩, rfl⟩
  · obtain ⟨k, q, hq⟩ := a10 e he
    obtain ⟨m, hm⟩ := ix
    exact ⟨k + m, ⟨q ^ p ^ m, hm ▸ V.pow_index_mem q⟩, by
      show j (q ^ p ^ m) = _
      rw [map_pow, hq, ← pow_mul, ← pow_add]⟩
theorem o2_b1 (hA : IsFiniteIndexLocalAction j κ r) {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (nv : OrbifoldSurfaceGroup.NotVirtuallyCommutative P) (hM : SurfaceGroupCondition κ r S) (V : Subgroup P) (o : IsOpen (V : Set P)) :
    ∀ᶠ e in 𝓝 (1 : E), ∀ i, ∃ x ∈ V, κ e (S.c i (ofAdd 1)) = x * S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * x⁻¹ := by
  obtain ⟨-, -, h3, h4, -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma2_holds p g (n + 1) P P S _ _ (OrbifoldSurfaceGroup.isCuspPowerQuotient_id_zero S) nv n.succ_pos
  refine eventually_all.2 fun i => ?_
  have n1 : S.c i (ofAdd 1) ≠ 1 := fun h => one_ne_zero (α := ℤ_[p]) (h3 i _ rfl h)
  have oz : IsOpen ((V : Set P) * Set.range (S.c i)) := o.mul_right
  have ku : IsCompact {τ : ℤ_[p] | IsUnit τ} := by
    have : {τ : ℤ_[p] | IsUnit τ} = (fun τ : ℤ_[p] => ‖τ‖) ⁻¹' {1} := Set.ext fun τ => PadicInt.isUnit_iff
    rw [this]; exact (isClosed_singleton.preimage continuous_norm).isCompact
  have cF : Continuous fun z : P × ℤ_[p] => z.1 * S.c i (ofAdd z.2) * z.1⁻¹ :=
    (continuous_fst.mul ((S.c i).continuous_toFun.comp (continuous_ofAdd.comp continuous_snd))).mul continuous_fst.inv
  have cC := ((oz.isClosed_compl.isCompact.prod ku).image cF).isClosed
  have nC : κ 1 (S.c i (ofAdd 1)) ∈ ((fun z : P × ℤ_[p] => z.1 * S.c i (ofAdd z.2) * z.1⁻¹) '' (((V : Set P) * Set.range (S.c i))ᶜ ×ˢ {τ : ℤ_[p] | IsUnit τ}))ᶜ := by
    rintro ⟨⟨x, τ⟩, ⟨hx, -⟩, h⟩
    obtain ⟨-, t, ht⟩ := h4 i i x (ofAdd τ) (ofAdd 1) (by simpa using h) n1
    exact hx ⟨1, V.one_mem, _, ⟨t, rfl⟩, (one_mul _).trans (Eq.symm ht)⟩
  filter_upwards [(continuous_orbit_of_isFiniteIndexLocalAction hA (S.c i (ofAdd 1))).continuousAt.eventually_mem (cC.isOpen_compl.mem_nhds nC), hM.2] with e h1 h2
  obtain ⟨x, hx⟩ := isConj_iff.1 (h2 i)
  by_cases hz : x ∈ (V : Set P) * Set.range (S.c i)
  · obtain ⟨v, hv, _, ⟨t, rfl⟩, rfl⟩ := hz
    refine ⟨v, hv, hx.symm.trans ?_⟩
    have : S.c i t * S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * (S.c i t)⁻¹ = S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) := by
      rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    have e2 : v * S.c i t * S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * (v * S.c i t)⁻¹ =
        v * (S.c i t * S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * (S.c i t)⁻¹) * v⁻¹ := by group
    exact e2.trans (by rw [this])
  · exact (h1 ⟨(x, _), ⟨hz, Units.isUnit _⟩, hx⟩).elim
end ProPGrothendieck.MotivicMarkedExtensions.W
