import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem generates_of_freeSys {F : Type} [Group F] [TopologicalSpace F] {m : ℕ} {e : Fin m → (⊤ : Subgroup F)}
    (h : FreeSys p ⊤ m e) : isAbelianPPowerBasis p ⊤ e := fun k α =>
  h (Multiplicative (ZMod (p ^ k))) (isPGroup_multiplicative_zmod_pow₃ p k) (fun i => Multiplicative.ofAdd (α i))

theorem fr_zero {x : ℤ_[p]} (h : ∀ e : ℕ, PadicInt.toZModPow e x = 0) : x = 0 :=
  PadicInt.ext_of_toZModPow.mp fun e => by rw [h, map_zero]

theorem isLocallyConstantCharacter_toZModPow {F : Type} [Group F] [TopologicalSpace F] {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (e : ℕ) :
    IsLocallyConstantCharacter (p ^ e) ⊤ (fun z => PadicInt.toZModPow e (l z)) :=
  ⟨(isLocallyConstant_toZModPow₄ p e).comp_continuous hl.1.domRestrict, fun u _ v _ => by
    show PadicInt.toZModPow e (l (u * v)) = PadicInt.toZModPow e (l u) + PadicInt.toZModPow e (l v)
    rw [hl.2 u trivial v trivial, map_add]⟩

theorem padic_cusp_character_values : CuspValuesPadicIntStatement p := by
  intro F _ _ _ _ _ _ m n e x _ hF hV a
  have hG := generates_of_freeSys p hF
  constructor
  · rintro ⟨l, hl, hx⟩
    apply fr_zero p
    intro k
    have := (hV k (fun c => PadicInt.toZModPow k (a c))).1 ⟨_, isLocallyConstantCharacter_toZModPow p hl k, fun c => by rw [hx]⟩
    rw [map_sum]; exact this
  · intro ha
    classical
    obtain ⟨L, hL, hLe, -⟩ := exists_dual_homs p hG
    let Φ : (Fin m → ℤ_[p]) → Fin n → ℤ_[p] := fun v c => ∑ i, v i * L i (x c)
    have hΦ : Continuous Φ := continuous_pi fun c =>
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    let A : ℕ → Set (Fin m → ℤ_[p]) := fun k => ⋂ c : Fin n, {v | PadicInt.toZModPow k (Φ v c - a c) = 0}
    have hcl : ∀ k, IsClosed (A k) := fun k => isClosed_iInter fun c =>
      ((isLocallyConstant_toZModPow₄ p k).comp_continuous (((continuous_apply c).comp hΦ).sub continuous_const)).isClosed_fiber 0
    have hdec : ∀ k, A (k + 1) ⊆ A k := fun k v hv => by
      simp only [A, Set.mem_iInter, Set.mem_ofPred_eq] at hv ⊢
      intro c
      have h := hv c
      rw [toZModPow_eq_zero_iff_norm_le] at h ⊢
      refine h.trans (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by push_cast; omega))
    have hne : ∀ k, (A k).Nonempty := fun k => by
      obtain ⟨lk, hlk, hxk⟩ := (hV k (fun c => PadicInt.toZModPow k (a c))).2 (by rw [← map_sum, ha, map_zero])
      have h0 : lk 1 = 0 := by
        have h := hlk.2 1 trivial 1 trivial
        rw [mul_one] at h
        linear_combination -h
      let tk : (⊤ : Subgroup F) →* Multiplicative (ZMod (p ^ k)) :=
        { toFun := fun u => Multiplicative.ofAdd (lk u)
          map_one' := by simp [h0]
          map_mul' := fun u v => by rw [Subgroup.coe_mul, hlk.2 u trivial v trivial, ofAdd_add] }
      have htk : IsLocallyConstant tk :=
        (hlk.1.comp Multiplicative.ofAdd : IsLocallyConstant (Multiplicative.ofAdd ∘ fun u : (⊤ : Subgroup F) => lk u))
      have hv := isHom_comb p L hL (fun i => ((lk (e i)).val : ℤ_[p]))
      have heq := zmodHom_ext_of_isAbelianPPowerBasis p hG (red_lc p hv k) htk (fun j => by
        rw [homReductionModPow_apply]
        show Multiplicative.ofAdd (PadicInt.toZModPow k (∑ i, ((lk (e i)).val : ℤ_[p]) * L i (e j))) =
          Multiplicative.ofAdd (lk (e j))
        simp only [hLe, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [map_natCast, ZMod.natCast_zmod_val])
      refine ⟨fun i => ((lk (e i)).val : ℤ_[p]), ?_⟩
      simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
      intro c
      have h1 := DFunLike.congr_fun heq ⟨x c, trivial⟩
      rw [homReductionModPow_apply] at h1
      have h2 : PadicInt.toZModPow k (Φ (fun i => ((lk (e i)).val : ℤ_[p])) c) = lk (x c) :=
        Multiplicative.ofAdd.injective h1
      rw [map_sub, h2, hxk, sub_self]
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hdec hne
      (hcl 0).isCompact hcl
    refine ⟨fun z => ∑ i, v i * L i z, isHom_comb p L hL v, fun c => ?_⟩
    have h : ∀ k, PadicInt.toZModPow k (Φ v c - a c) = 0 := fun k => by
      have := Set.mem_iInter.1 hv k
      simp only [A, Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this c
    exact sub_eq_zero.1 (fr_zero p h)

end
end AbsoluteGrothendieck.CurveSurfaceGroup
