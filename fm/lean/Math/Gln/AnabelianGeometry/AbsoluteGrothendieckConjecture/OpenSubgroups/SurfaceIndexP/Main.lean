import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceIndexP.LiftUniqueness

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_surfaceSystem_form_eq_p_mul {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (U U' : Subgroup F) (h : ℕ) (hh : 1 ≤ h) (a b : Fin (h + 1) → U)
    (ch : U →* Multiplicative (ZMod p)) (hle : U' ≤ U) (hch : IsLocallyConstant ch)
    (hU' : ∀ x : U, (x : F) ∈ U' ↔ ch x = 1) (hS : SurfSys p U (h + 1) a b)
    (ha0 : ch (a 0) = Multiplicative.ofAdd 1) (ha : ∀ i : Fin h, ch (a i.succ) = 1)
    (hb : ∀ i, ch (b i) = 1) :
    ∃ (g' : ℕ) (a' b' : Fin g' → U'), SurfSys p U' g' a' b' ∧
      ∀ l l', IsHom p U l → IsHom p U l' → om p a' b' l l' = (p : ℤ_[p]) * om p a b l l' := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hA : ∀ k, ch (ssA p a k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPFirstFamily_zero, char_pow_eq_ofAdd_natCast ch (a 0) ha0, ZMod.natCast_self, ofAdd_zero]
    · rw [indexPFirstFamily_succ, char_conjByPow, ha]
  have hB : ∀ k, ch (indexPSecondFamily p a b k) = 1 := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [indexPSecondFamily_zero, hb]
    · rw [indexPSecondFamily_succ, char_conjByPow, hb]
  have hinc : Continuous (Subgroup.inclusion hle) := continuous_induced_rng.2 continuous_subtype_val
  refine ⟨p * h + 1, fun k => ⟨ssA p a k, (hU' _).2 (hA k)⟩, fun k => ⟨indexPSecondFamily p a b k, (hU' _).2 (hB k)⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · have := Nat.mul_le_mul hp.out.two_le hh
    omega
  · apply Subgroup.inclusion_injective hle
    rw [map_list_prod, map_one, List.map_ofFn]
    rw [← prod_commutator_indexPFamilies_eq_one (p := p) a b hS.2.1]
    rfl
  · intro P _ _ hP α' β' hrel'
    have := finite_zmodWreathProduct (p := p) P
    let A : Fin h → ZMod p → P := fun i j => α' (blockPlaceIndex j i).succ
    let B : Fin h → ZMod p → P := fun i j => β' (blockPlaceIndex j i).succ
    let Om : ZMod p → P := (List.ofFn fun i : Fin h => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod
    let Ω : ℕ → P := fun n => Om n
    have hΩ : ∀ j : Fin p, Ω j = (List.ofFn fun i : Fin h =>
        α' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩) * β' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩) *
        (α' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩))⁻¹ * (β' (Fin.succ ⟨j * h + i, mul_add_fin_lt_mul j j.2 i⟩))⁻¹).prod := by
      intro j
      simp only [Ω, Om, Pi.list_prod_apply, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, A, B, blockPlaceIndex_natCast j j.2 i]
    have hrelP : α' 0 * β' 0 * (α' 0)⁻¹ * (β' 0)⁻¹ * ((List.range p).map Ω).prod = 1 := by
      have h0 := hrel'
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_mul, List.prod_flatten, List.map_ofFn] at h0
      rw [← ofFn_range, show (fun j : Fin p => Ω j) = _ from funext hΩ]
      exact h0
    let α : Fin (h + 1) → zmodWreathProduct₂ p P :=
      Fin.cons (α := fun _ => zmodWreathProduct₂ p P) ⟨wreathCoordA (α' 0), Multiplicative.ofAdd 1⟩
        (fun i => SemidirectProduct.inl (A i))
    let β : Fin (h + 1) → zmodWreathProduct₂ p P :=
      Fin.cons (α := fun _ => zmodWreathProduct₂ p P) ⟨wreathCoordB (β' 0) Ω, 1⟩ (fun i => SemidirectProduct.inl (B i))
    have hrelW : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
      rw [List.ofFn_succ, List.prod_cons]
      have e : (List.ofFn fun i : Fin h => α i.succ * β i.succ * (α i.succ)⁻¹ * (β i.succ)⁻¹).prod =
          SemidirectProduct.inl (fun j => Ω j.val) := by
        have hO : (fun j : ZMod p => Ω j.val) = Om := funext fun j => by
          simp only [Ω, ZMod.natCast_zmod_val]
        rw [hO, map_list_prod, List.map_ofFn]
        refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply, map_mul, map_inv, α, β, Fin.cons_succ]
      rw [e]
      exact zmodWreathProduct_commutator_mul_inl_eq_one (α' 0) (β' 0) Ω hrelP
    obtain ⟨T, ⟨hTl, hTa, hTb⟩, -⟩ := hS.2.2 (zmodWreathProduct₂ p P) (isPGroup_zmodWreathProduct P hP) α β hrelW
    have hC : ∀ i, ch (a i) * ch (b i) * (ch (a i))⁻¹ * (ch (b i))⁻¹ = 1 := fun i => by
      rw [mul_right_comm (ch (a i)), mul_inv_cancel, one_mul, mul_inv_cancel]
    obtain ⟨t0, -, hu⟩ := hS.2.2 (Multiplicative (ZMod p)) zmod_pgroup (fun i => ch (a i))
      (fun i => ch (b i)) (by simp only [hC]; simp)
    have hTr : ∀ y, (T y).right = ch y := by
      have e1 := hu (SemidirectProduct.rightHom.comp T) ⟨(by exact hTl.comp (⇑(SemidirectProduct.rightHom : zmodWreathProduct₂ p P →* Multiplicative (ZMod p)))), fun i => ?_, fun i => ?_⟩
      rotate_left
      · rw [MonoidHom.comp_apply, hTa i]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [α, ha0]
        · simp [α, ha i]
      · rw [MonoidHom.comp_apply, hTb i]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [β, hb]
        · simp [β, hb]
      have e2 := hu ch ⟨hch, fun _ => rfl, fun _ => rfl⟩
      intro y
      exact DFunLike.congr_fun (e1.trans e2.symm) y
    have hpow : ∀ n : ℕ, n < p → ((T (a 0)) ^ n).left 0 = 1 := by
      intro n hn
      rw [hTa 0]
      simp only [α, Fin.cons_zero]
      rw [zmodWreathProduct_pow_left]
      exact prod_wreathCoordA_range_eq_one _ n hn
    have hpowr : ∀ n : ℕ, ((T (a 0)) ^ n).right = Multiplicative.ofAdd (n : ZMod p) := by
      intro n
      exact zmodWreathProduct_pow_right _ (by rw [hTa 0]; rfl) n
    have hcn : ∀ (n : ℕ), n < p → ∀ (x : U) (X : ZMod p → P), T x = SemidirectProduct.inl X →
        (T (conjByPow (a 0) n x)).left 0 = X n := by
      intro n hn x X hX
      rw [conjByPow, map_mul, map_mul, map_inv, map_pow, hX, zmodWreathProduct_conj_inl_left, hpow n hn, hpowr,
        toAdd_ofAdd, zero_add]
      simp
    let t := restrictFirstCoord ch hle hU' T hTr
    have htl : IsLocallyConstant t := (hTl.comp_continuous hinc).comp (fun z : zmodWreathProduct₂ p P => z.left 0)
    have htA : ∀ k, t ⟨ssA p a k, (hU' _).2 (hA k)⟩ = α' k := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · show (T (ssA p a 0)).left 0 = α' 0
        rw [indexPFirstFamily_zero, map_pow, hTa 0]
        simp only [α, Fin.cons_zero]
        rw [zmodWreathProduct_pow_left]
        exact prod_wreathCoordA_range_prime _
      · show (T (ssA p a k.succ)).left 0 = α' k.succ
        rw [indexPFirstFamily_succ, hcn _ (blockOfIndex_lt k) _ (A (placeInBlock k)) (by rw [hTa]; rfl)]
        simp only [A, blockPlaceIndex_blockOfIndex_placeInBlock]
    have htB : ∀ k, t ⟨indexPSecondFamily p a b k, (hU' _).2 (hB k)⟩ = β' k := by
      intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · show (T (indexPSecondFamily p a b 0)).left 0 = β' 0
        rw [indexPSecondFamily_zero, hTb 0]
        simp [β, wreathCoordB]
      · show (T (indexPSecondFamily p a b k.succ)).left 0 = β' k.succ
        rw [indexPSecondFamily_succ, hcn _ (blockOfIndex_lt k) _ (B (placeInBlock k)) (by rw [hTb]; rfl)]
        simp only [B, blockPlaceIndex_blockOfIndex_placeInBlock]
    exact ⟨t, ⟨htl, htA, htB⟩, fun t2 ⟨ht2l, ht2a, ht2b⟩ =>
      eq_of_generators_mem_homEqualizerSubgroup a b ch hle hch hU' hS ha0 ha hb hP t2 t ht2l htl
        (fun k => ⟨(hU' _).2 (hA k), (ht2a k).trans (htA k).symm⟩)
        (fun k => ⟨(hU' _).2 (hB k), (ht2b k).trans (htB k).symm⟩)⟩
  · intro l l' hl hl'
    unfold om
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hs : ∑ k : Fin (p * h), (l (ssA p a k.succ : F) * l' (indexPSecondFamily p a b k.succ : F) -
        l (indexPSecondFamily p a b k.succ : F) * l' (ssA p a k.succ : F)) =
        (p : ℤ_[p]) * ∑ i : Fin h, (l (a i.succ : F) * l' (b i.succ : F) -
          l (b i.succ : F) * l' (a i.succ : F)) := by
      refine Eq.trans ?_ (sum_I (p := p) (fun i : Fin h => l (a i.succ : F) * l' (b i.succ : F) -
        l (b i.succ : F) * l' (a i.succ : F)))
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [indexPFirstFamily_succ, indexPSecondFamily_succ, isHom_conjByPow l hl, isHom_conjByPow l' hl', isHom_conjByPow l hl, isHom_conjByPow l' hl']
    have h0 : l (ssA p a 0 : F) = p * l (a 0 : F) := by rw [indexPFirstFamily_zero, isHom_map_pow_coe l hl]
    have h0' : l' (ssA p a 0 : F) = p * l' (a 0 : F) := by rw [indexPFirstFamily_zero, isHom_map_pow_coe l' hl']
    erw [hs, h0, h0']
    change (p : ℤ_[p]) * l (a 0 : F) * l' (b 0 : F) - l (b 0 : F) * ((p : ℤ_[p]) * l' (a 0 : F)) + _ = _
    ring

theorem normalizedSurfaceStep_holds : NormalizedSurfaceStep p := by
  intro F _ _ _ _ _ _ U U' g a b ch _ hle hch _ hU' hS hN
  obtain ⟨hN0, hN1, hN2⟩ := hN
  have hg := hS.1
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  exact exists_surfaceSystem_form_eq_p_mul U U' h (by omega) a b ch hle hch hU' hS (hN0 0 (by simp))
    (fun i => hN1 i.succ (by simp)) hN2

theorem surfaceStep_of_normalForm_of_normalized (hML : SurfaceSystemNormalForm p) (hN : NormalizedSurfaceStep p) : SurfStep_Cut p := by
  intro F _ _ _ _ _ _ U U' g a b hU hI hS
  obtain ⟨hle, ch, hchl, hsurj, hker⟩ := hI
  obtain ⟨a', b', hS', hNc, hom⟩ := hML F U g a b ch hchl hsurj hS
  obtain ⟨g', a'', b'', hS'', hom'⟩ := hN F U U' g a' b' ch hU hle hchl hsurj hker hS' hNc
  exact ⟨g', a'', b'', hS'', fun l l' hl hl' => by rw [hom' l l' hl hl', hom l l' hl hl']⟩

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceIndexP
