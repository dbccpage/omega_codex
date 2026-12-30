import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.C

open AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def leftTranslationAut (p : ℕ) (P : Type) [Group P] : P →* MulAut (P → Multiplicative (ZMod p)) where
  toFun h :=
    { toFun := fun a q => a (h⁻¹ * q)
      invFun := fun a q => a (h * q)
      left_inv := fun a => by funext q; simp
      right_inv := fun a => by funext q; simp
      map_mul' := fun a b => rfl }
  map_one' := by ext a q; simp
  map_mul' h k := by ext a q; simp [mul_assoc]

@[simp] theorem leftTranslationAut_apply (P : Type) [Group P] (h : P) (a : P → Multiplicative (ZMod p))
    (q : P) : leftTranslationAut p P h a q = a (h⁻¹ * q) := rfl

abbrev zmodWreathProduct (p : ℕ) (P : Type) [Group P] :=
  SemidirectProduct (P → Multiplicative (ZMod p)) P (leftTranslationAut p P)

theorem zmodWreathProduct_finite (P : Type) [Group P] [Finite P] : Finite (zmodWreathProduct p P) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem zmodWreathProduct_pGroup (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) :
    IsPGroup p (zmodWreathProduct p P) := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := P)).1 hP
  apply IsPGroup.of_card (n := Nat.card P + n)
  rw [SemidirectProduct.card, Nat.card_fun, hn, pow_add]
  congr 1
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p), Nat.card_zmod, ← hn]

def zmodIndicatorOne (P : Type) [Group P] [DecidableEq P] : P → Multiplicative (ZMod p) :=
  fun q => Multiplicative.ofAdd (if q = 1 then 1 else 0)

theorem finite_isPGroup_quotient_open_normal {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {x y : N} (hF : isFreeProPOnPair p N x y) (U : Subgroup N) (hU : IsOpen (U : Set N)) [U.Normal] :
    Finite (N ⧸ U) ∧ IsPGroup p (N ⧸ U) ∧ IsLocallyConstant (QuotientGroup.mk' U) := by
  obtain ⟨n, hn⟩ := hF.1 U hU inferInstance
  have hfi : U.FiniteIndex := ⟨by rw [hn]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨Subgroup.finite_quotient_of_finiteIndex, IsPGroup.of_card (n := n) hn, ?_⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    have : (QuotientGroup.mk' U) ⁻¹' {(g : N ⧸ U)} = (fun h => g⁻¹ * h) ⁻¹' (U : Set N) := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
        SetLike.mem_coe]
      rw [eq_comm, QuotientGroup.eq]
    rw [this]
    exact hU.preimage (continuous_const.mul continuous_id)

theorem centr_mod {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    {x y : N} (hF : isFreeProPOnPair p N x y) (U : Subgroup N) (hU : IsOpen (U : Set N)) [U.Normal]
    {g : N} (hg : g * y = y * g) :
    (g : N ⧸ U) ∈ Subgroup.zpowers (y : N ⧸ U) := by
  classical
  obtain ⟨hfin, hpP, hlc⟩ := finite_isPGroup_quotient_open_normal hF U hU
  set P := N ⧸ U
  have := hfin
  have : Fintype P := Fintype.ofFinite P
  have := zmodWreathProduct_finite (p := p) P
  obtain ⟨f, ⟨hflc, hfx, hfy⟩, -⟩ := hF.2 (zmodWreathProduct p P) (zmodWreathProduct_pGroup P hpP)
    (SemidirectProduct.inr (x : P)) ⟨zmodIndicatorOne P, (y : P)⟩
  obtain ⟨q0, -, hq0⟩ := hF.2 P hpP (x : P) (y : P)
  have hright : (SemidirectProduct.rightHom).comp f = QuotientGroup.mk' U := by
    rw [hq0 ((SemidirectProduct.rightHom).comp f) ⟨by exact hflc.comp (fun w => SemidirectProduct.rightHom w), by simp [hfx], by simp [hfy]⟩]
    exact (hq0 (QuotientGroup.mk' U) ⟨hlc, rfl, rfl⟩).symm
  have hr : ∀ u : N, (f u).right = (u : P) := fun u => by
    have := congrArg (fun φ => φ u) hright
    exact this
  set ybar : P := (y : P)
  set gbar : P := (g : P)
  set D : P → ZMod p := fun q => Multiplicative.toAdd ((f g).left q)
  have hpt : ∀ q : P, D q + (if gbar⁻¹ * q = 1 then (1 : ZMod p) else 0) =
      (if q = 1 then (1 : ZMod p) else 0) + D (ybar⁻¹ * q) := by
    intro q
    have h1 := congrArg (fun w => Multiplicative.toAdd ((SemidirectProduct.left w) q))
      (congrArg f hg)
    simp only [map_mul, SemidirectProduct.mul_left, hr, hfy, Pi.mul_apply, leftTranslationAut_apply,
      toAdd_mul] at h1
    simpa [D, zmodIndicatorOne, ybar, gbar] using h1
  set Z := Subgroup.zpowers ybar
  have : Fintype Z := Fintype.ofFinite Z
  have hsum := Finset.sum_congr rfl (fun (q : Z) (_ : q ∈ Finset.univ) => hpt (q : P))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hshift : (∑ q : Z, D (ybar⁻¹ * (q : P))) = ∑ q : Z, D (q : P) := by
    have hy : ybar ∈ Z := Subgroup.mem_zpowers ybar
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨ybar, hy⟩⁻¹ : Z)) _ _ (fun q => by simp)
  rw [hshift, add_comm (∑ q : Z, (if (q : P) = 1 then (1 : ZMod p) else 0)), add_left_cancel_iff]
    at hsum
  have hone : (∑ q : Z, (if (q : P) = 1 then (1 : ZMod p) else 0)) = 1 := by
    rw [Fintype.sum_eq_single (1 : Z)]
    · simp
    · intro q hq
      rw [if_neg]
      intro h
      exact hq (Subtype.ext h)
  by_contra hgZ
  have hzero : (∑ q : Z, (if gbar⁻¹ * (q : P) = 1 then (1 : ZMod p) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    rw [if_neg]
    intro h
    apply hgZ
    have : (q : P) = gbar := (inv_mul_eq_one.mp h).symm
    rw [← this]; exact q.2
  rw [hzero, hone] at hsum
  exact zero_ne_one hsum

theorem centr_snd {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N] {x y : N} (hF : isFreeProPOnPair p N x y)
    (e : Multiplicative ℤ_[p] →* N) (he : Continuous e) (he1 : e (Multiplicative.ofAdd 1) = y)
    {g : N} (hg : g * y = y * g) : ∃ a : ℤ_[p], g = e (Multiplicative.ofAdd a) := by
  by_contra hno
  push Not at hno
  set K := Set.range (fun a : ℤ_[p] => e (Multiplicative.ofAdd a))
  have hKc : IsClosed K := (isCompact_range (he.comp continuous_ofAdd)).isClosed
  have hW : IsOpen ((fun h => g * h) ⁻¹' Kᶜ) :=
    hKc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have h1 : (1 : N) ∈ (fun h => g * h) ⁻¹' Kᶜ := by
    simp only [Set.mem_preimage, mul_one, Set.mem_compl_iff, K, Set.mem_range, not_exists]
    exact fun a h => hno a h.symm
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  have hn := H.isNormal'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (centr_mod hF (H.toOpenSubgroup : Subgroup N) H.toOpenSubgroup.isOpen' hg)
  have hu : (y ^ k)⁻¹ * g ∈ (H.toOpenSubgroup : Subgroup N) :=
    QuotientGroup.eq.1 (by rw [QuotientGroup.mk_zpow]; exact hk)
  have hu' : g⁻¹ * y ^ k ∈ (H.toOpenSubgroup : Subgroup N) := by
    have := Subgroup.inv_mem _ hu
    rwa [mul_inv_rev, inv_inv] at this
  have hK : g * (g⁻¹ * y ^ k) ∈ K := by
    refine ⟨(k : ℤ_[p]), ?_⟩
    simp only [mul_inv_cancel_left]
    rw [← he1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  exact hH hu' hK

theorem free_swap {N : Type} [Group N] [TopologicalSpace N] {x y : N}
    (hF : isFreeProPOnPair p N x y) : isFreeProPOnPair p N y x := by
  refine ⟨hF.1, fun P _ _ hP a b => ?_⟩
  obtain ⟨f, ⟨h1, h2, h3⟩, hu⟩ := hF.2 P hP b a
  exact ⟨f, ⟨h1, h3, h2⟩, fun f' ⟨g1, g2, g3⟩ => hu f' ⟨g1, g3, g2⟩⟩

theorem free_z {N : Type} [Group N] [TopologicalSpace N] {x y : N}
    (hF : isFreeProPOnPair p N x y) : isFreeProPOnPair p N x (x * y)⁻¹ := by
  refine ⟨hF.1, fun P _ _ hP a b => ?_⟩
  obtain ⟨f, ⟨h1, h2, h3⟩, hu⟩ := hF.2 P hP a (a⁻¹ * b⁻¹)
  refine ⟨f, ⟨h1, h2, by simp [h2, h3]⟩, fun f' ⟨g1, g2, g3⟩ => hu f' ⟨g1, g2, ?_⟩⟩
  rw [map_inv, map_mul, g2, inv_eq_iff_eq_inv] at g3
  rw [← g3, inv_mul_cancel_left]

theorem centralizer_cusp_le_padic_powers {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [CompactSpace N] [T2Space N] [TotallyDisconnectedSpace N] {x y : N} (hF : isFreeProPOnPair p N x y)
    (i : Fin 3) (e : Multiplicative ℤ_[p] →* N) (he : Continuous e)
    (he1 : e (Multiplicative.ofAdd 1) = threeCusps x y i) {g : N}
    (hg : g * threeCusps x y i = threeCusps x y i * g) : ∃ a : ℤ_[p], g = e (Multiplicative.ofAdd a) := by
  fin_cases i
  · exact centr_snd (free_swap hF) e he he1 hg
  · exact centr_snd hF e he he1 hg
  · exact centr_snd (free_z hF) e he he1 hg

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.C
