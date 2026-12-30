import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open Subgroup (centralizer)
theorem o1_of (_ : ShrinkingClaim) (d1 : D1) (oc : TorsionCentralizers) : O1 := by
  intro p _ P E _ _ _ _ _ _ j κ r ax g n S Y E' _ _ _ j' κ' r' f ax' ob h1 h2 h3
  obtain ⟨-, mn, cf, rf, φ, a, pr, hφ, a0⟩ := id ob
  obtain ⟨-, pp, cj, ij, -, ro, rj, kj, -, -⟩ := id ax
  obtain ⟨-, -, cj', ij', cr', -, rj', kj', ne', -⟩ := id ax'
  have rf' : ∀ e, r' (f e) = r e := fun e => DFunLike.congr_fun rf e
  have rj1 : ∀ q, r (j q) = 1 := fun q => DFunLike.congr_fun rj q
  have hy : 2 < 2 * g + (n + 1) := by have := mn.1; omega
  generalize hVd : j'.range.comap (f.comp j) = V
  have mV : ∀ q, q ∈ V ↔ ∃ y, j' y = f (j q) := fun q => hVd ▸ Iff.rfl
  have oV : IsOpen (V : Set P) := V.isOpen_of_mem_nhds (g := 1) ((((cf.comp cj).tendsto' 1 1 (by simp)).eventually ne').mono fun q hq => (mV q).2 (hq (by rw [comp_apply, rf', rj1])))
  have fk : ∀ e q, f (j (κ e q)) = f e * f (j q) * (f e)⁻¹ := fun e q => by rw [kj, map_mul, map_mul, map_inv]
  have hV : ∀ e q, κ e q ∈ V ↔ q ∈ V := fun e q => by
    rw [mV, mV]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨κ' (f e)⁻¹ y, by rw [kj', hy, fk]; group⟩
    · rintro ⟨y, hy⟩
      exact ⟨κ' (f e) y, by rw [kj', hy, fk]⟩
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p g (n + 1) P S V hy n.succ_pos oV
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact (cs.2 0 1).exists.choose.elim0)
  obtain ⟨⟨h, T, hk, hT⟩, sh3⟩ := H _ i q e cs
  choose u v hT using hT
  choose w s hw su qw using fun b => subgroup_cusp_eq_conj_cusp S T hy (hT b)
  have kφ : ∀ x, f (j x) = 1 ↔ x ∈ closure (Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd (a c))) : Set P) := fun x => by
    rw [← pr.2, ← hφ]
    exact ⟨fun o => Subtype.ext o, fun o => congrArg Subtype.val o⟩
  have ca : ∀ c, f (j (S.c c (ofAdd (a c)))) = 1 := fun c => (kφ _).2 (subset_closure (Subgroup.subset_normalClosure ⟨c, rfl⟩))
  have cc : ∀ c x, f (j (x * S.c c (ofAdd (a c)) * x⁻¹)) = 1 := fun c x => by rw [map_mul, map_mul, map_mul, map_mul, ca, mul_one, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have dv : ∀ b, (p : ℤ_[p]) ^ e b ∣ a (i b) := fun b => (cs.1 b _).1 ((mV _).2 ⟨1, by rw [map_one, cc]⟩)
  choose a' ha' using dv
  have st : ∀ b, s b * (u b * a' b) = a (i b) := fun b => by rw [← mul_assoc, su, ← ha']
  have t0 : ∀ b, (u b : ℤ_[p]) * a' b ≠ 0 := fun b o => a0 (i b) (by rw [← st, o, mul_zero])
  have s0 : ∀ b, s b ≠ 0 := fun b o => a0 (i b) (by rw [← st, o, zero_mul])
  let ρ : V →* Y.Q := (MonoidHom.ofInjective ij').symm.toMonoidHom.comp (((f.comp j).comp V.subtype).codRestrict j'.range fun v => (mV v).1 v.2)
  have hρ : ∀ v : V, j' (ρ v) = f (j v) := fun v => MonoidHom.apply_ofInjective_symm ij' _
  have cV := V.isClosed_of_isOpen oV
  have : CompactSpace V := isCompact_iff_compactSpace.1 cV.isCompact
  have : Pf V := {}
  have cρ : Continuous ρ := (cj'.isClosedEmbedding ij').isInducing.continuous_iff.2 ((cf.comp (cj.comp continuous_subtype_val)).congr fun v => (hρ v).symm)
  have sρ : Surjective ρ := fun y => by
    obtain ⟨x, hx⟩ := pr.1 ⟨j' y, DFunLike.congr_fun rj' y⟩
    have e : f (j x) = j' y := (hφ x).symm.trans (congrArg Subtype.val hx)
    exact ⟨⟨x, (mV x).2 ⟨y, e.symm⟩⟩, ij' ((hρ _).trans e)⟩
  have eq := o1_eq kj kj' ij' hρ hV
  have mnT := eventually_subgroup_cusp_conj_in_subgroup S T hy ax mn.2 oV hV hw
  have kl : ∀ F : V → ℂ_[p], IsZeroExtendedHom ⊤ F → (∀ x ∈ ⋃₀ CuspGroups₄ T, F x = 0) → ∀ v, ρ v = 1 → F v = 0 := fun F hF kF v o =>
    o1_kl T S hw st qw (sh3 a fun b => ⟨a' b, ha' b⟩) hF kF v ((kφ _).1 (by rw [← hρ, o, map_one]))
  have tz : ∀ b, ∃ t₀ : ℤ_[p], t₀ ≠ 0 ∧ ρ (T.c b (ofAdd t₀)) = 1 := fun b => ⟨_, t0 b, ij' (by rw [hρ, hw, st, map_one, cc])⟩
  have fo := image_mem_nhds_one cf rf' ro cr' fun e' he => by
    obtain ⟨x, hx⟩ := pr.1 ⟨e', he⟩
    exact ⟨j x, (hφ x).symm.trans (congrArg Subtype.val hx)⟩
  refine o1_up oV hV (d1 p V E _ _ r (o1_ax ax oV hV fun N oN _ => T.pro ⟨N, oN⟩) h k T ⟨?_, mnT⟩ (hasWeightsZeroOneKilling_cuspGroups cρ sρ eq cf rf' tz kl h2) fun ψ b wm => ?_)
  · have := V.quotient_finite_of_isOpen oV
    have := Nat.mul_pos (Nat.pos_of_ne_zero V.index_ne_zero_of_finite) (show 0 < 2 * g + (n + 1) - 2 by omega)
    omega
  · obtain ⟨ψ', hψ', e'⟩ := exists_additive_hom_descent_of_surjective cρ sρ wm.1 (kl ψ wm.1 (o1_w0 ax mnT wm))
    have w' := weight_descends_along_quotient sρ eq rf' fo hψ' e' wm
    have tt : ∀ b, ∃ t, (Tq κ' r' t ∧ FirstSubgroupCondition r' (centralizer {t})) ∧ ∀ᶠ x in 𝓝 1, x ∈ AssociatedSubgroup j (T.c b (ofAdd 1) : P) → f x ∈ centralizer {t} := fun b => by
      obtain ⟨s', os⟩ := exists_cusp_power_orderOf_eq_prime S (f.comp j) (cf.comp cj) (a0 (i b)) (ca (i b)) (h1 (i b)) (w b)
      replace os : orderOf (f (j (w b * S.c (i b) s' * (w b)⁻¹))) = p := os
      have n1 : f (j (w b * S.c (i b) s' * (w b)⁻¹)) ≠ 1 := fun o => by
        rw [o, orderOf_one] at os
        exact (Fact.out : p.Prime).one_lt.ne os
      obtain ⟨x1, x2, x3, -⟩ := oc p P E j κ r ax g n S Y E' j' κ' r' f ax' ob (i b) (w b) (ofAdd (s b)) s' _ (fun o => s0 b (ofAdd_eq_one.1 o)) rfl n1
      refine ⟨_, ⟨⟨⟨by rw [rf', rj1], os⟩, x2⟩, x1⟩, ?_⟩
      rw [hw, mul_one]
      exact x3
    obtain ⟨t₀, A₀, B₀⟩ := tt 0
    obtain ⟨t₁, A₁, B₁⟩ := tt b
    exact section_difference_relation_of_quotient cV cf cρ cj hρ rf' e' B₀ B₁ (h3 ψ' t₀ t₁ w' A₀ A₁)
end ProPGrothendieck.MotivicMarkedExtensions.W
