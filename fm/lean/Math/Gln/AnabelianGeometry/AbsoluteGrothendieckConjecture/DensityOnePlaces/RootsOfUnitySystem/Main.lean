import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.RootsOfUnitySystem.InertiaAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Main

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.RootsOfUnitySystem
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.Un AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {ε : ℕ+ → Kb k}
  {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [CharZero K] [Algebra k K] {y : Fin (m + 2) → K} {Ω : Type}
  [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {ι : Kb k →+* Ω} {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N}

theorem exists_rootOfUnity_at_level (hm1 : 1 ≤ m) (hε : Eps ε) (hm : Mark pr x) (hy : Function.Injective y)
    (hL : L0d pr x K y ι N π) (M : ℕ+) (hk : KilledByCharacters pr N M) : ∃ ξ : Kb k, IsPrimitiveRoot ξ (M : ℕ) ∧
      (Frm pr ε x K ι N π M → ξ = ε M) ∧
      (∀ (c : Fin (m + 2)) (γ : Ω ≃ₐ[RatFunc K] Ω) (f : E), γ ∈ Geo K Ω → f ∈ pr.ker →
        π γ = ((f * x c.castSucc * f⁻¹ : E) : E ⧸ N) → ∀ s : Ω,
          s ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) → γ s = ι ξ * s) ∧
      ∀ (O : ValuationSubring Ω) (γ : Ω ≃ₐ[RatFunc K] Ω) (f : E), AtI K O → Ine K O γ → f ∈ pr.ker →
        π γ = ((f * x (Fin.last (m + 2)) * f⁻¹ : E) : E ⧸ N) → ∀ s : Ω,
          s ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ → γ s = ι ξ * s := by
  have hζ : IsPrimitiveRoot (ι (ε M)) (M : ℕ) := (hε.1 M).map_of_injective ι.injective
  obtain ⟨O, f0, x', ν, r, h, hD, hu, hh⟩ := exists_uniform_unit_cusp_exponent (Ω := Ω) kummer_character_holds₂ genF_holds genI_holds hε hm hy hL hk
  obtain ⟨g, hg⟩ := hu.exists_right_inv
  have pw : ∀ a b : ℕ, (a : ZMod M) = b → ι (ε M) ^ a = ι (ε M) ^ b := fun a b e => by
    have hf : IsOfFinOrder (ι (ε M)) := isOfFinOrder_iff_pow_eq_one.2 ⟨M, M.pos, hζ.pow_eq_one⟩
    rw [hf.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 e
  have key : ∀ (c : Fin (m + 2)) (la : E → ZMod M), IsCharacterModOn pr.ker M la →
      (∀ d : Fin (m + 2), la (x d.castSucc) = if d = c then 1 else 0) → ∀ γ ∈ Geo K Ω, ∀ e : E,
      π γ = (e : E ⧸ N) → γ (r c) = ι (ε M) ^ (g * la e).val * r c := by
    intro c la hla hv γ hγ e he
    have hP : ∏ d : Fin (m + 2), r d ^ (lc_chi π la (ν d)).val = r c ^ h.val := by
      rw [Finset.prod_eq_single c (fun d _ hd => by
        rw [lineCharacter_generator_eq hm hL hk hD hla d, hh d la hla, hv d, if_neg hd, mul_zero, ZMod.val_zero, pow_zero]) (by simp),
        lineCharacter_generator_eq hm hL hk hD hla c, hh c la hla, hv c, if_pos rfl, mul_one]
    obtain ⟨j, hj⟩ := exists_root_eq_pow_mul hζ hγ (isAlgebraic_algebraMap (y c)) (hD c).2.2.2.2.2.2
    have h2 := lineCharacter_kummer_prod_roots kummer_character_holds₂ hy hL hk hζ hD hla γ hγ
    rw [hP, map_pow, hj, mul_pow, ← pow_mul, lc_chi_eq hL.1 hL.2.2.1 hla (hk la hla) hγ he] at h2
    have h3 := mul_right_cancel₀
      (pow_ne_zero _ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y c)) (hD c).2.2.2.2.2.2)) h2
    have hf : IsOfFinOrder (ι (ε M)) := isOfFinOrder_iff_pow_eq_one.2 ⟨M, M.pos, hζ.pow_eq_one⟩
    rw [hf.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h3
    rw [hj, pw j (g * la e).val (by rw [ZMod.natCast_zmod_val, ← h3]; linear_combination (-(j : ZMod M)) * hg)]
  refine ⟨ε M ^ g.val, (hε.1 M).pow_of_coprime _ ((ZMod.isUnit_iff_coprime _ _).1 (by
    rw [ZMod.natCast_zmod_val]; exact IsUnit.of_mul_eq_one_right h hg)), fun hF => ?_,
    fun c γ f hγ hf he s hs => ?_, fun O' γ f hO hγ hf he s hs => ?_⟩
  · have h1 : h = 1 := AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint.unit_eq_one_of_lt_triple_val_sum M h hu fun a b c hs => three_cusp_inequality kummer_character_holds₂ hm1 hε hm hy hL hk hF hD hh a b c hs
    apply ι.injective
    rw [map_pow, pw g.val 1 (by rw [ZMod.natCast_zmod_val, Nat.cast_one, ← hg, h1, one_mul]), pow_one]
  · obtain ⟨la, hla, hv⟩ := exists_character_dual_cusp hm c M
    have h1 := key c la hla hv γ hγ _ he
    rw [characterModOn_conj_eq hla hf (hm.mem _), hv c, if_pos rfl, mul_one] at h1
    rw [map_pow]
    exact apply_eq_mul_of_pow_eq_pow hγ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y c)) (hD c).2.2.2.2.2.2) h1 (hs.trans (hD c).2.2.2.2.2.2.symm)
  · obtain ⟨la, hla, hv⟩ := exists_character_dual_cusp hm 0 M
    have h1 := key 0 la hla hv γ hγ.1 _ he
    have h2 := ((hm.ab M).1 fun c => la (x c)).1 ⟨la, hla, fun _ => rfl⟩
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl fun d _ => hv d] at h2
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    refine inertiaAtInfinity_apply_root_X_inv hO hζ hγ (isAlgebraic_algebraMap (y 0)) (hD 0).2.2.2.2.2.2 ?_ s hs
    rw [h1, characterModOn_conj_eq hla hf (hm.mem _), map_pow, ← mul_assoc, ← pow_add, pw _ 0 (by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_zero]
      linear_combination g * h2), pow_zero, one_mul]

theorem uniform_rootsOfUnitySystem : Uni_Cut := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x K _ _ y Ω _ _ _ _ _ ι π hm1 hε hm hy hL
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (RatFunc K)
  choose ξ h1 h2 h3 h4 using fun M : ℕ+ => exists_rootOfUnity_at_level hm1 hε hm hy hL M fun l hl u hu => by
    rw [Subgroup.mem_bot.1 hu]; exact characterModOn_one hl
  let b : E ⧸ (⊥ : Subgroup E) ≃* E := QuotientGroup.quotientBot
  have hb : ∀ e : E, b (e : E ⧸ (⊥ : Subgroup E)) = e := fun _ => rfl
  have hb' : ∀ q : E ⧸ (⊥ : Subgroup E), q = (b q : E) := fun q => b.injective (hb _).symm
  have hbc : Continuous b := (QuotientGroup.isQuotientMap_mk (⊥ : Subgroup E)).continuous_iff.2 continuous_id
  have fin : ∀ c : Fin (m + 2), ∃ (O : ValuationSubring Ω) (γ : Ω ≃ₐ[RatFunc K] Ω), ∃ f ∈ pr.ker,
      IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧ Ine K O γ ∧ π γ = ((f * x c.castSucc * f⁻¹ : E) : E ⧸ (⊥ : Subgroup E)) := by
    intro c
    obtain ⟨O, f, hA, hO⟩ := hL.2.2.2.2.1 c
    obtain ⟨γ, g1, g2⟩ := (hO.2 (x c.castSucc)).2 (Subgroup.mem_sup_left (self_mem_closedCyclic _))
    exact ⟨O, γ, f, hO.1, hA, g1, g2⟩
  refine ⟨ξ, ⟨h1, fun M M' => ι.injective ?_⟩, ⟨Ω, _, _, _, inferInstance, inferInstance, ι, b.toMonoidHom.comp π,
    hL.1, hbc.comp hL.2.1, fun γ z => hL.2.2.1 γ _ (hb' _) z, fun γ ⟨O, a, o1, o2, o3⟩ => ?_, fun c => ?_, ?_⟩,
    fun M => h2 M⟩
  · obtain ⟨O, γ, f, hf, -, g1, g2⟩ := fin 0
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y 0)) (M * M').pos
    have e1 := h3 (M * M') 0 γ f g1.1 hf g2 s hs
    have hs' : (s ^ (M' : ℕ)) ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y 0) := by
      rw [← pow_mul, mul_comm, ← PNat.mul_coe]; exact hs
    have e2 := h3 M 0 γ f g1.1 hf g2 _ hs'
    rw [map_pow, e1, mul_pow] at e2
    rw [map_pow]
    exact mul_right_cancel₀ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y 0)) hs') e2
  · rw [MonoidHom.comp_apply, hL.2.2.2.1 O a o1 o2 γ o3, map_one]
  · obtain ⟨O, γ, f, hf, hA, g1, g2⟩ := fin c
    exact ⟨γ, f, hf, ⟨O, hA, g1, fun M => h3 M c γ f g1.1 hf g2⟩, congrArg b g2⟩
  · obtain ⟨O, f, hA, hO⟩ := hL.2.2.2.2.2
    obtain ⟨γ, g1, g2⟩ := (hO.2 _).2 (Subgroup.mem_sup_left (self_mem_closedCyclic _))
    exact ⟨γ, f, hO.1, ⟨O, hA.1, hA.2, g1, fun M => h4 M O γ f hA g1 hO.1 g2⟩, congrArg b g2⟩

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.RootsOfUnitySystem
