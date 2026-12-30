import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.GaloisNormalisedCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars

section
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem norm_one {x : Kˣ} (h : ‖(x : K) - 1‖ < 1) : ‖(x : K)‖ = 1 := Pow.norm_of_sub_one (C := PadicAlgCl p) h

theorem cyclotomic_artin_eq_norm {x : Kˣ} (h : ‖(x : K)‖ = 1) : padicCyclotomicCharacter₆ (art K x).1 = Algebra.norm ℚ_[p] (x : K) := by
  rw [padicCyclotomicCharacter₆, cyclotomicCharacter_artinMap, ← BlockBundleRank.ord, BlockBundleRank.ord_eq_zero.2 h]; simp

theorem exists_bound (l : Kˣ →ₜ* Multiplicative ℚ_[p]) : ∃ B, ∀ x, ‖(l x).toAdd‖ ≤ B := by
  have := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨B, h⟩ := (Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere (0 : K) 1)
    fun x h => ⟨.mk0 x (Metric.ne_of_mem_sphere h one_ne_zero), rfl⟩).exists_bound_of_continuousOn (continuous_toAdd.comp (map_continuous l)).continuousOn
  have V : BlockBundleRank.Val K := Classical.ofNonempty
  refine ⟨max B ‖(l V.ϖ).toAdd‖, fun x => ?_⟩
  have := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h _ (mem_sphere_zero_iff_norm.2 (V.unit x)))
    (IsUltrametricDist.norm_zsmul_le (l V.ϖ).toAdd (V.v x)))
  simpa using this
end

variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀} {u : S.ι}

theorem card_cmType (u t) : (cmType (S.K u) t).card = S.a u := by
  classical
  obtain ⟨w, hw⟩ := deg_surjective (p := p) 1
  have le (t) : (cmType (S.K u) t).card ≤ (cmType (S.K u) !t).card := Finset.card_le_card_of_injOn (gal w).toAlgHom.comp (fun σ h => by
    obtain ⟨v, hv⟩ := exists_weil_emb σ
    have := side_eq (σ := (gal w).toAlgHom.comp σ) (w := w * v) fun x => by rw [map_mul]; exact congrArg (gal w) (hv x)
    simpa [cmType, this, side_eq hv, hw] using h) fun σ _ τ _ h => AlgHom.ext fun x => (gal w).injective congr($h x)
  have e := (cmType (S.K u) t).card_add_card_compl
  rw [show (cmType (S.K u) t)ᶜ = cmType (S.K u) !t by ext; simp [cmType, Bool.eq_not], AlgHom.card, S.degree] at e
  have a := le t; have b := le !t
  rw [Bool.not_not] at b; omega

theorem isLocal (u : S.ι) : IsLocal S.E (onUnits (S.π u)) := ⟨S.sign u, fun x h => by
  have d := hasDeg_artinMap (u := x) (n := 0) (by rw [norm_one h]; simp)
  rw [S.D_eq, onUnits_apply, S.ℓ_eq u _ d, cyclotomic_artin_eq_norm (norm_one h)]
  exact ⟨Subgroup.subset_closure ⟨u, _, d, rfl⟩, rfl⟩⟩

variable (S) in
theorem full : Full fun u => onUnits (S.π u) := fun l => by
  obtain ⟨n, h⟩ := (eventually_all (l := atTop) (p := fun u (n : ℕ) => ∀ x, ‖(p : ℚ_[p]) ^ n * (l u x).toAdd‖ ≤ 1) |>.2 fun u => by
    obtain ⟨B, h⟩ := exists_bound (l u)
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const B).eventually_le_const (u := 1) (by simp)] with n k x
    grw [norm_mul, h, k]).exists
  have this u : ∃ f : S.H u →ₜ* Multiplicative ℤ_[p], ∀ x, ((onUnits f x).toAdd : ℤ_[p]) = (p : ℚ_[p]) ^ n * (l u x).toAdd := by
    obtain ⟨a, c, e⟩ : ∃ a : _ → ℤ_[p], Continuous a ∧ ∀ x, a x = (p : ℚ_[p]) ^ n * (l u x).toAdd :=
      ⟨fun x => ⟨_, h u x⟩, (continuous_const.mul (continuous_toAdd.comp (map_continuous (l u)))).subtype_mk _, fun _ => rfl⟩
    have add x y : a (x * y) = a x + a y := PadicInt.ext (by simp [e, mul_add])
    have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
    obtain ⟨f, k⟩ := onUnits_surjective (K := S.K u) ⟨.mk' (fun x => Multiplicative.ofAdd (a x)) add, c⟩
    exact ⟨f, k ▸ e⟩
  choose f hf using this
  obtain ⟨L, e⟩ := S.wide f
  refine ⟨⟨.mk' (fun g => .ofAdd (((p : ℚ_[p]) ^ n)⁻¹ * ((L g).toAdd : ℤ_[p]))) (by simp [mul_add]),
    continuous_ofAdd.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_toAdd.comp (map_continuous L))))⟩, fun u x => ?_⟩
  show ((p : ℚ_[p]) ^ n)⁻¹ * ((L (S.π u (art _ x))).toAdd : ℤ_[p]) = (l u x).toAdd
  rw [e, ← onUnits_apply, hf, inv_mul_cancel_left₀ (NeZero.ne _)]

variable (p C A) in
theorem lin_r : IsLin p (IsJet.r (C := C) (A := A) : A →+* C) := ((IsJet.r (C := C)).restrictScalars (PadicAlgCl p)).commutes

variable (S) in
include S in
theorem hom_r : IsHom p (IsJet.r (C := C) (A := A) : A →+* C) := (lin_r p C A).isHom (S.continuous_linear (IsJet.r (C := C)).toLinearMap)

def Like (η : (S.K u)ˣ →ₜ* Aˣ) (ξ : S.X) : Prop := ∀ x : (S.K u)ˣ, ‖(x : S.K u)‖ = 1 → (η x : A) = algebraMap C A (ξ (onUnits (S.π u) x))

theorem Like.twist {η : (S.K u)ˣ →ₜ* Aˣ} {ξ} (h : Like η ξ) (χ : S.X) : Like (Blk.twist η (onUnits (S.π u)) χ) (ξ * χ) := fun x k => by
  rw [twist_apply, h x k, ← map_mul]; rfl

theorem Like.wt {η : (S.K u)ˣ →ₜ* Aˣ} {ξ} (h : Like η ξ) (σ) : L.wt η σ = algebraMap C A (S.w u σ ξ) :=
  have l : IsLin p (algebraMap C A) := fun _ => (IsScalarTower.algebraMap_apply ..).symm
  .trans (wt_congr ((LocalCharacterWeights.eventually_norm p _).mono fun x k => Units.ext (by exact h x k)) σ)
    (((l.isHom (continuous_algebraMap C A)).spec (ξ.comp (onUnits (S.π u)))).wt_eq l σ)

theorem like_ψ (b : S.β) : ∃ ξ, Like (onUnits (S.ψ b)) ξ ∧ ∀ σ, S.w b.1 σ ξ = S.wt b (side σ) := (S.toral b).imp fun ξ h => by
  have e x k : (ξ (S.π b.1 (art _ x)) : C) = _ := (h _).symm.trans ((congrArg (IsJet.r (C := C)) (S.crys b x k)).trans (AlgHom.commutes _ _))
  exact ⟨fun x k => (S.crys b x k).trans (congrArg _ (e x k).symm), Site.w_of_units _ e⟩

theorem gap_eq (b : S.β) (σ) : (S.gap b σ : ℤ) = S.top - S.wt b (side σ) := Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 (S.wt_le b _)).2)

theorem δ_apply (b : S.β) (x) : (S.δ b x : A) = (onUnits (S.ψ b) x : Aˣ) * algebraMap _ A (∏ σ : Emb p (S.K b.1), σ x ^ S.gap b σ) := by
  simpa [Site.gal] using S.shift b 1 x

theorem like_δ (b : S.β) : Like (S.δ b) (S.eps ^ S.top) := fun x k => by
  rw [δ_apply, S.crys b x k, IsScalarTower.algebraMap_apply (PadicAlgCl p) C A, ← map_mul, ← map_mul, Chars.pow_apply, Units.val_pow_eq_pow_val,
    onUnits_apply, S.eps_eq, cyclotomic_artin_eq_norm k, Algebra.norm_eq_prod_embeddings, ← map_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 2; refine Finset.prod_congr rfl fun σ _ => ?_
  rw [← zpow_natCast, ← zpow_add₀ (by simp), gap_eq, add_sub_cancel, zpow_natCast]

theorem wt_gal (b : S.β) (χ σ) : wt (S.gal b χ) σ = algebraMap C A (S.w b.1 σ χ + S.wt b (side σ)) := by
  obtain ⟨ξ, h, e⟩ := like_ψ b
  rw [Site.gal, (h.twist χ).wt, Site.w_mul, e, add_comm]

def wp (b : S.β) (k : Emb p (S.K b.1) → ℕ) (χ : S.X) : C := ∏ σ, ∏ i ∈ .range (k σ), (S.w b.1 σ χ + S.wt b (side σ) + i)

theorem hol_wp (b : S.β) (k) : Hol (wp b k) := .prod _ fun σ _ => .prod _ fun _ _ => ((S.hol_w _ σ).add (.const _)).add (.const _)

theorem wtPoly_gal (b : S.β) (χ k) : wtPoly (S.gal b χ) k = algebraMap C A (wp b k χ) := by simp [wtPoly, wp, wt_gal]

theorem wp_ne (h : S.Flat b χ) : wp b (S.gap b) χ ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => Finset.prod_ne_zero_iff.2 fun i m => by
  simpa [add_assoc] using h σ (S.wt b (side σ) + i) (by have := gap_eq b σ; simp at m ⊢; omega)

theorem isUnit_wtPoly (h : S.Flat b χ) : IsUnit (wtPoly (S.gal b χ) (S.gap b)) := wtPoly_gal b χ _ ▸ (wp_ne h).isUnit.map _

theorem shift_bijective (h : S.Flat b χ) : Function.Bijective ((F.F b.1).shift (S.shift b χ)) := (F.F b.1).shift_bijective S.odd _ (isUnit_wtPoly h)

theorem r_gal (x) : IsJet.r (C := C) (S.gal b χ x : A) = χ (S.π b.1 (art _ x)) * S.ψ₀ b (art _ x) := by
  rw [Site.gal, twist_apply, map_mul, AlgHom.commutes, mul_comm]; rfl

theorem collide {k η m} (e : Shift k η (S.gal b χ)) (t : ℕ) (h : ¬ Avoids η (mono m * absK ^ t)) :
    (∀ σ, S.w b.1 σ χ = (m σ - k σ - S.wt b (side σ) : ℤ)) ∧ IsJet.r (C := C) (S.gal b χ (BlockBundleRank.P _) : A) = p ^ ∑ σ, (m σ - t - k σ) := by
  have := isLocalRing C A
  have := S.charZero
  have l a : IsJet.r (C := C) (algebraMap (PadicAlgCl p) A a) = _ := lin_r p C A a
  simp only [avoids_iff, isUnit_iff C, not_exists, not_not, map_sub, sub_eq_zero, l] at h
  have s : Spec (IsJet.r (C := C) (A := A) : A →+* C) η (BlockBundleRank.X C m * BlockBundleRank.Abs _ C ^ t) := ⟨hom_r S, fun x => by simp [h, BlockBundleRank.X_val, BlockBundleRank.Abs_val]⟩
  refine ⟨fun σ => ?_, ?_⟩
  · have := s.wt_eq l σ
    rw [wt_mul, wt_pow, BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, e.wt_eq, wt_gal] at this
    simp at this; push_cast; linear_combination -this
  · have p0 := NeZero.ne (p : C)
    have := s.eq (BlockBundleRank.P _)
    rw [e, BlockBundleRank.mul_val, BlockBundleRank.X_P, Chars.pow_apply, Units.val_pow_eq_pow_val, BlockBundleRank.Abs_val, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_P] at this
    simp only [BlockBundleRank.P_val, map_natCast, Finset.prod_pow_eq_pow_sum, map_pow, map_mul, map_zpow₀, RingHom.coe_coe] at this
    rw [Finset.sum_sub_distrib, zpow_sub₀ p0, ← Nat.cast_sum, zpow_natCast, eq_div_iff (pow_ne_zero _ p0), this, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p0]
    simp [sub_eq_add_neg, Finset.sum_add_distrib]

theorem off_of {η : (S.K u)ˣ →ₜ* Aˣ} (h : ∀ (m : _ → ℤ) (t : ℕ), t ≤ 1 → (∀ σ, t = 0 ↔ m σ ≤ 0) → Avoids η (mono m * absK ^ t)) : Off η :=
  ⟨fun m k => by simpa using h m 0 zero_le_one (by simpa), fun m k => by simpa using h m 1 le_rfl (by simpa)⟩

theorem off_gen (h : S.GeneralAt b.1 χ) : Off (twist (S.δ b) (onUnits (S.π b.1)) χ) := off_of fun m t t1 sg => by
  by_contra n
  obtain ⟨w, e⟩ := collide (S.shift b χ) t n
  obtain ⟨ξ, hξ⟩ := S.toral b
  replace e := congrArg norm e.symm
  rw [r_gal, Site.ψ₀, hξ, norm_mul, norm_eq_one, norm_eq_one, mul_one, norm_zpow, Pow.norm_p p C,
    zpow_eq_one_iff_right₀ (Pow.inv_p_pos p).le (Pow.inv_p_lt p).ne] at e
  have ne : (Finset.univ : Finset (Emb p (S.K b.1))).Nonempty := ⟨(S.K b.1).val, by simp⟩
  have k σ : (t = 0 → m σ - t - S.gap b σ < 0) ∧ (t ≠ 0 → 0 < m σ - t - S.gap b σ) := by
    have := mt (h σ _) (not_not.2 (w σ)); rw [abs_le] at this
    have := gap_eq b σ; have := abs_le.1 (S.wt_le b (side σ)); have := sg σ; omega
  by_cases z : t = 0
  exacts [(Finset.sum_neg (fun σ _ => (k σ).1 z) ne).ne e, (Finset.sum_pos (fun σ _ => (k σ).2 z) ne).ne' e]

theorem generic {i j} (ne : i ≠ j) (n : ℤ) : S.ψ₀ (u, i) (art _ (BlockBundleRank.P _)) ≠ p ^ n * S.ψ₀ (u, j) (art _ (BlockBundleRank.P _)) := fun e =>
  S.generic u i j ne (BlockBundleRank.P _) rfl 1 n one_ne_zero <| mul_right_cancel₀ ((isUnit_iff C).1 (onUnits (S.ψ (u, j)) (BlockBundleRank.P _)).isUnit) <| by
    rw [pow_one, ← map_mul, ← Units.val_mul, div_mul_cancel]; exact e

theorem off_special {i j k η} (h : S.Special i χ) (ne : j ≠ i) (e : Shift k η (S.gal (S.v, j) χ)) : Off η := off_of fun m t _ _ => by
  by_contra n
  have a := h.eq (art _ (BlockBundleRank.P _))
  rw [S.eps_eq, padicCyclotomicCharacter₆, cyclotomicCharacter_artinMap, ← BlockBundleRank.ord, BlockBundleRank.ord_P, BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] (S.K S.v)), Algebra.norm_algebraMap,
    zpow_neg, zpow_natCast, mul_inv_cancel₀ (NeZero.ne _), map_one, map_one] at a
  refine generic (u := S.v) ne _ (.trans ?_ (congrArg (· * _) (collide e t n).2))
  rw [r_gal, mul_right_comm, a, one_mul]

theorem δ_ne {i j} (ne : i ≠ j) : IsUnit ((S.δ (u, i) (BlockBundleRank.P _) : A) - S.δ (u, j) (BlockBundleRank.P _)) := (isUnit_iff C).2 fun e => by
  have := S.charZero
  rw [δ_apply (u, i), δ_apply (u, j)] at e
  simp only [BlockBundleRank.P_val, map_natCast, Finset.prod_pow_eq_pow_sum, map_pow, map_mul, map_sub, sub_eq_zero] at e
  refine generic (u := u) ne ((∑ σ, S.gap (u, j) σ : ℕ) - (∑ σ, S.gap (u, i) σ : ℕ)) ?_
  rw [zpow_sub₀ (NeZero.ne _), zpow_natCast, zpow_natCast, mul_comm, ← mul_div_assoc, eq_div_iff (NeZero.ne _)]; exact e

theorem Like.halves {η : (S.K u)ˣ →ₜ* Aˣ} {ξ} (h : Like η ξ) : ∀ᶠ χ in S.E.near C, Near (F.B u).c (Blk.twist η (onUnits (S.π u)) χ) ∧
    ∀ t, Submodule.span A ((F.B u).h (Blk.twist η (onUnits (S.π u)) χ) '' cmType (S.K u) t) = pos _ (StrictBoundaryNorm.ctr (χ.comp (onUnits (S.π u)))) t := by
  have := isLocalRing C A
  obtain ⟨U, tip⟩ := StrictBoundaryNorm.near_and_centre_eq_of_strict (S.K u) S.odd
  obtain ⟨c, sp⟩ := (F.B u).span_h U
  obtain ⟨c, tip⟩ := tip c
  have L := isLocal u
  filter_upwards [(S.E.tendsto_mul ξ).eventually (L.strict C c),
    StrictBoundaryNorm.eventually_lt C S.E (L.mem StrictBoundaryNorm.gen_lt) L.gen_ne (norm_sub_one_lt (p := p) ξ (onUnits (S.π u) (StrictBoundaryNorm.gen _))) 1] with χ st lt
  have e (x) (k : ‖(x.1 : S.K u) - 1‖ < 1) : (Blk.twist η (onUnits (S.π u)) χ x : A) - 1 = algebraMap C A ((ξ * χ).comp (onUnits (S.π u)) x - 1) := by
    rw [h.twist χ x (norm_one k), map_sub, map_one]; rfl
  have t : tOf (Blk.twist η (onUnits (S.π u)) χ) = algebraMap C A (tOf ((ξ * χ).comp (onUnits (S.π u)))) := e _ StrictBoundaryNorm.gen_lt
  obtain ⟨a, k⟩ := tip (δ := Blk.twist η (onUnits (S.π u)) χ) (by
    refine ⟨⟨?_, ?_, fun x => ?_⟩, ?_, fun d a b => ?_⟩ <;> simp only [t, norm_algebraMap']
    exacts [st.1.1.map _, st.1.2, by rw [← Algebra.smul_def, norm_smul], by rw [← map_natCast (algebraMap C A), norm_algebraMap']; exact st.2,
      by rw [e d a, norm_algebraMap']; exact st.3 d a b])
  have n {x y : C} (o : ‖x‖ = 1) (l : ‖x - 1‖ < ‖y - 1‖ ^ 1) : ‖x * y - 1‖ = ‖y - 1‖ := by
    rw [pow_one] at l
    rw [show x * y - 1 = x - 1 + x * (y - 1) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm] <;> simp [o, l.le, l.ne]
  have q : StrictBoundaryNorm.ctr (Blk.twist η (onUnits (S.π u)) χ) = StrictBoundaryNorm.ctr (χ.comp (onUnits (S.π u))) := by
    rw [StrictBoundaryNorm.ctr, t, norm_algebraMap']; exact congrArg _ (n (norm_eq_one _ _) lt)
  exact (k.trans q) ▸ sp a

theorem shift_half (b : S.β) : ∀ᶠ χ in S.E.near C, ∀ s, ∀ x ∈ Submodule.span A ((F.B b.1).h _ '' cmType (S.K b.1) s),
    (F.F b.1).shift (S.shift b χ) x ∈ Submodule.span A ((F.B b.1).h _ '' cmType (S.K b.1) s) := by
  obtain ⟨ξ, h, -⟩ := like_ψ b
  filter_upwards [h.halves F, (like_δ b).halves F] with χ a k s x m
  exact (a.2 s).ge (IsPeriod.mul_pos _ ((k.2 s).le m))

theorem mem_span_h (s b) : ∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ w ∈ F.blocks.half s b χ, ∀ x : S.Block b χ,
    (F.F b.1).shift (S.shift b χ) x = S.cls b χ w → x ∈ Submodule.span A ((F.B b.1).h _ '' cmType (S.K b.1) s) := by
  have c {δ : _ →ₜ* Aˣ} (n : Near (F.B b.1).c δ) :
      IsCompl (Submodule.span A ((F.B b.1).h δ '' cmType (S.K b.1) s)) (.span A ((F.B b.1).h δ '' cmType (S.K b.1) !s)) := by
    obtain ⟨e, k⟩ := (F.B b.1).basis n
    exact k ▸ e.linearIndependent.isCompl_span_image e.span_eq (compl_eq_iff_isCompl.1 (by ext; simp [cmType, Bool.eq_not]))
  obtain ⟨ξ, h, -⟩ := like_ψ b
  filter_upwards [h.halves F, (like_δ b).halves F, shift_half F b] with χ a k sh g
  rw [half_eq F g.1]
  rintro _ ⟨w, m, rfl⟩ x e
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ((c k.1).sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [cls_rep g.1, LinearMap.map_add] at e
  have := Submodule.disjoint_def.1 (c (δ := S.gal b χ) a.1).1 _ ((Submodule.add_mem_iff_right _ (sh _ y hy)).1 (e ▸ m)) (sh _ z hz)
  rwa [(LinearMap.map_eq_zero_iff _ (shift_bijective F (g.2 _).flat).1).1 this, add_zero]

end ArtinSoluble.L.Crys.CrystallineBlocks
