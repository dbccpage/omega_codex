import Gln.AbelianVarieties.EllipticCurves.CuspidalCubic
import Gln.AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import Gln.AbelianVarieties.EllipticCurves.ReductionHomomorphism

namespace Map
open WeierstrassCurve Polynomial IsLocalRing Filter Function
open scoped Classical

section Generic
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Infinite B]
  {red : A →+ B} (hs : Surjective red) {p : A → Prop} (h : ∀ᶠ Q in comap red cofinite, p Q)
include hs h

lemma exists_generic_add (P : A) : ∃ Q, p Q ∧ p (P + Q) := by
  have := NeBot.comap_of_surj (f := cofinite) inferInstance hs
  have t : Tendsto (P + ·) (comap red cofinite) (comap red cofinite) := tendsto_comap_iff.2 <| by
    simpa [comp_def] using (add_right_injective (red P)).tendsto_cofinite.comp tendsto_comap
  exact (h.and (t.eventually h)).exists

lemma mem_of_generic {φ : A →+ C} {H : AddSubgroup C} (hp : ∀ Q, p Q → φ Q ∈ H) (P : A) :
    φ P ∈ H := by
  obtain ⟨Q, h₁, h₂⟩ := exists_generic_add hs h P
  simpa using H.sub_mem (hp _ h₂) (hp _ h₁)

lemma exists_generic_mem (H : AddSubgroup A) [H.FiniteIndex] : ∃ Q ∈ H, p Q := by
  have : (H.map red).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero AddSubgroup.FiniteIndex.index_ne_zero (H.index_map_dvd hs)⟩
  have hi : (H.map red : Set B).Infinite := fun hf => not_finite_iff_infinite.2 ‹_›
    ((AddSubgroup.finite_iff_finite_and_finiteIndex _).2 ⟨hf, this⟩)
  obtain ⟨_, ⟨Q, hQ, rfl⟩, h'⟩ := hi.exists_notMem_finite (eventually_comap.1 h)
  exact ⟨Q, hQ, not_not.1 h' Q rfl⟩

end Generic

lemma valuation_yCoord_sq_eq_xCoord_cube {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {W : WeierstrassCurve F} [W.IsIntegral v.integer] {P : W.toAffine.Point} (h0 : P ≠ 0)
    (h : 1 < v (xc P)) : v (xc P) < v (yc P) ∧ v (yc P) ^ 2 = v (xc P) ^ 3 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := a_mem W v
  have x0 : xc P ≠ 0 := v.pos_iff.1 (one_pos.trans h)
  have hi : (xc P)⁻¹ ∈ v.integer := (map_inv₀ v _).trans_le (inv_le_one_of_one_le₀ h.le)
  have ha := add_mem h₁ (mul_mem h₃ hi)
  have hb := add_mem (add_mem h₂ (mul_mem h₄ hi)) (mul_mem h₆ (pow_mem hi 2))
  have e : v (yc P / xc P) * v (yc P / xc P + (W.a₁ + W.a₃ * (xc P)⁻¹)) = v (xc P) := by
    rw [← v.map_mul, ← v.map_add_eq_of_lt_left (lt_of_le_of_lt hb h)]
    congr 1
    field_simp
    linear_combination equation h0
  have lt : 1 < v (yc P / xc P) :=
    not_le.1 fun h' => h.not_ge (e ▸ mul_le_one' h' (v.map_add_le h' ha))
  rw [v.map_add_eq_of_lt_left (lt_of_le_of_lt ha lt), map_div₀, ← sq, div_pow,
    div_eq_iff (by simpa), ← pow_succ'] at e
  exact ⟨by rwa [map_div₀, one_lt_div₀ (one_pos.trans h)] at lt, e⟩

section Core
variable {O L k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianLocalRing O] [Field L] [Algebra O L] [IsFractionRing O L] [Field k]
  {ρ : O →+* AlgebraicClosure k} (hρ : Surjective ρ) [IsLocalHom ρ]
  {U U' : WeierstrassCurve O} {W W' : WeierstrassCurve k} [(U'.baseChange L).IsElliptic]
  (hW' : U'.map ρ = W'.baseChange _) {A : Type*} [AddCommGroup A]
  {red : A →+ Pt W (AlgebraicClosure k)} (hs : Surjective red)
  (φ : A →+ (U'.baseChange L).toAffine.Point)
include hρ hW' hs

lemma exists_isIsogeny_red {p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) k}
    (h : ∀ᶠ P in comap red cofinite,
      let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
      φ P ∈ good L U' ∧ φ P ≠ 0 ∧ ev q₁ ≠ 0 ∧ ev q₂ ≠ 0 ∧ ∃ x y : O,
        xc (φ P) = algebraMap O L x ∧ yc (φ P) = algebraMap O L y ∧
          ρ x = ev p₁ / ev q₁ ∧ ρ y = ev p₂ / ev q₂) : ∃ ψ, IsIsogeny W W' ψ := by
  obtain ⟨red', -, h₀, h₁⟩ := exists_red U' (integers_val L) ρ hρ hW'
  let χ := red'.comp (φ.codRestrict _ (mem_of_generic hs h fun _ h => h.1))
  have key : ∀ᶠ P in comap red cofinite,
      let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
      ev q₁ ≠ 0 ∧ ev q₂ ≠ 0 ∧ χ P ≠ 0 ∧ xc (χ P) = ev p₁ / ev q₁ ∧ yc (χ P) = ev p₂ / ev q₂ := by
    filter_upwards [h] with P ⟨_, a₀, a₁, a₂, x, y, hx, hy, ex, ey⟩
    have : χ P ≠ 0 := fun e => (not_mem_E₁ _).2 ⟨a₀, mem_val.2 ⟨x, hx⟩⟩ ((h₀ _).1 e)
    exact ⟨a₁, a₂, this, ex ▸ ey ▸ h₁ _ x y this hx hy⟩
  have hk : red.ker ≤ χ.ker := fun P hP => by
    obtain ⟨Q, ⟨-, -, a₀, a₁, a₂⟩, -, -, b₀, b₁, b₂⟩ := exists_generic_add hs key P
    rw [map_add red, show red P = 0 from hP, zero_add] at b₁ b₂
    simpa using pt_ext b₀ a₀ (b₁.trans a₁.symm) (b₂.trans a₂.symm)
  refine ⟨red.liftOfSurjective hs ⟨χ, hk⟩, p₁, q₁, p₂, q₂, ?_⟩
  filter_upwards [eventually_comap.1 key] with Q hQ
  obtain ⟨P, rfl⟩ := hs Q
  simpa only [AddMonoidHom.liftOfRightInverse_comp_apply] using hQ P rfl

variable {K : Type*} [Field K] [Algebra K L]

omit hρ hW' hs in
variable (ρ red) in
def UnitMul (h : A → L) (c : K) : Prop := ∃ p q : MvPolynomial (Fin 2) k,
  ∀ᶠ P in comap red cofinite, let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
    ev q ≠ 0 ∧ ∃ u : O, h P = algebraMap K L c * algebraMap O L u ∧ ρ u ≠ 0 ∧ ρ u = ev p / ev q

omit hW' hs [HenselianLocalRing O] in
lemma val_lt_one_iff {u : O} : val O L (algebraMap O L u) < 1 ↔ ρ u = 0 := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact ((isUnit_map_iff ρ u).symm.trans isUnit_iff_ne_zero).not_left

omit hW' hs [HenselianLocalRing O] in
lemma UnitMul.val_eq {h : A → L} {c : K} (H : UnitMul ρ red h c) :
    ∀ᶠ P in comap red cofinite, val O L (h P) = val O L (algebraMap K L c) := by
  obtain ⟨p, q, H⟩ := H
  filter_upwards [H] with P ⟨_, u, e, hu, _⟩
  rw [e, map_mul, (mem_val.2 ⟨u, rfl⟩).eq_of_not_lt (mt (val_lt_one_iff hρ).1 hu), mul_one]

variable (hK : ∀ c : K, val O L (algebraMap K L c) ≤ 1 →
  ∃ z a, algebraMap K L c = algebraMap O L z ∧ ρ z = algebraMap k _ a)
include hK

omit hρ hW' hs [HenselianLocalRing O] [IsLocalHom ρ] in
lemma UnitMul.exists_red {h : A → L} {c : K} (H : UnitMul ρ red h c) (t : K)
    (hc : val O L (algebraMap K L (t * c)) ≤ 1) : ∃ p q : MvPolynomial (Fin 2) k,
      ∀ᶠ P in comap red cofinite, let ev := MvPolynomial.aeval (R := k) ![xc (red P), yc (red P)]
        ev q ≠ 0 ∧ ∃ x : O, algebraMap K L t * h P = algebraMap O L x ∧ ρ x = ev p / ev q := by
  obtain ⟨p, q, H⟩ := H
  obtain ⟨z, a, hz, ha⟩ := hK _ hc
  refine ⟨.C a * p, q, ?_⟩
  filter_upwards [H] with P ⟨hq, u, e, _, hu⟩
  exact ⟨hq, z * u, by rw [e, ← mul_assoc, ← map_mul, hz, map_mul], by simp [ha, hu, mul_div_assoc]⟩

theorem exists_isIsogeny_red_or [(good L U').FiniteIndex] (h₀ : ∀ᶠ P in comap red cofinite, φ P ≠ 0)
    {c₁ c₂ c₃ c₄ : K} (h₁ : UnitMul ρ red (fun P => xc (φ P)) c₁)
    (h₂ : UnitMul ρ red (fun P => yc (φ P)) c₂) (h₃ : UnitMul ρ red (fun P => veluGx (φ P)) c₃)
    (h₄ : UnitMul ρ red (fun P => veluGy (φ P)) c₄) : (∃ ψ, IsIsogeny W W' ψ) ∨
      (∀ P, φ P ∈ E₁ _ (val O L)) ∧ ∃ ψ, IsIsogeny W ⟨0, 0, 0, 0, 0⟩ ψ := by
  have v₁ := h₁.val_eq hρ
  have v₂ := h₂.val_eq hρ
  have : ((good L U').comap φ).FiniteIndex := ⟨by
    rw [AddSubgroup.index_comap]
    exact AddSubgroup.FiniteIndex.index_ne_zero⟩
  obtain hc | hc := le_or_gt (val O L (algebraMap K L c₁)) 1
  · obtain ⟨Q, hQ, ⟨⟨⟨a₀, a₁⟩, a₂⟩, a₃⟩, a₄⟩ := exists_generic_mem hs
      ((((h₀.and v₁).and v₂).and (h₃.val_eq hρ)).and (h₄.val_eq hρ)) ((good L U').comap φ)
    have hx : xc (φ Q) ∈ (val O L).integer := a₁.trans_le hc
    obtain ⟨p₁, q₁, e₁⟩ := h₁.exists_red hK 1 (by rwa [one_mul])
    obtain ⟨p₂, q₂, e₂⟩ := h₂.exists_red hK 1 (by rw [one_mul, ← a₂]; exact yCoord_mem_integer _ hx)
    refine .inl (exists_isIsogeny_red hρ hW' hs φ (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂) ?_)
    filter_upwards [h₀, e₁, e₂, h₃.val_eq hρ, h₄.val_eq hρ]
      with P b₀ ⟨b₁, x, hx', ex⟩ ⟨b₂, y, hy', ey⟩ b₃ b₄
    refine ⟨fun _ => ?_, b₀, b₁, b₂, x, y, by simpa using hx', by simpa using hy', ex, ey⟩
    rw [b₃, b₄, ← a₃, ← a₄]
    exact hQ ((not_mem_E₁ _).2 ⟨a₀, hx⟩)
  refine .inr ⟨mem_of_generic hs v₁ fun P h => .inr (h ▸ hc), ?_⟩
  obtain ⟨Q, ⟨⟨a₀, a₁⟩, a₂⟩, -⟩ := exists_generic_add hs ((h₀.and v₁).and v₂) 0
  obtain ⟨lt, e⟩ := valuation_yCoord_sq_eq_xCoord_cube (val O L) a₀ (a₁ ▸ hc)
  rw [a₁, a₂] at lt e
  have n₁ := (zero_lt_one.trans hc).ne'
  have n₂ := (zero_lt_one.trans (hc.trans lt)).ne'
  have w₁ : val O L (algebraMap K L ((c₁ / c₂) ^ 2 * c₁)) = 1 := by
    simp [field, e]
  have w₂ : val O L (algebraMap K L ((c₁ / c₂) ^ 3 * c₂)) = 1 := by
    simp [field, e]
  have w : val O L (algebraMap K L (c₁ / c₂)) < 1 := by
    rwa [map_div₀, map_div₀, div_lt_one₀ (zero_lt_iff.2 n₂)]
  obtain ⟨t, ht⟩ := mem_val.1 w.le
  have t0 : algebraMap O L t ≠ 0 := by
    rw [← ht, map_div₀]
    exact div_ne_zero ((val O L).ne_zero_iff.1 n₁) ((val O L).ne_zero_iff.1 n₂)
  have ρt := (val_lt_one_iff hρ).1 (ht ▸ w)
  let U'' : WeierstrassCurve O :=
    ⟨t * U'.a₁, t ^ 2 * U'.a₂, t ^ 3 * U'.a₃, t ^ 4 * U'.a₄, t ^ 6 * U'.a₆⟩
  have hγ : _ • U''.baseChange L = U'.baseChange L :=
    rescale_smul ((map_ne_zero_iff _ (IsFractionRing.injective O L)).1 t0) ..
  have : (U''.baseChange L).IsElliptic := by
    rw [eq_inv_smul_iff.2 hγ]
    infer_instance
  have he := exists_pointEquiv (U''.baseChange L) ⟨.mk0 _ t0, 0, 0, 0⟩
  rw [hγ] at he
  obtain ⟨ε, hε⟩ := he
  obtain ⟨p₁, q₁, e₁⟩ := h₁.exists_red hK _ w₁.le
  obtain ⟨p₂, q₂, e₂⟩ := h₂.exists_red hK _ w₂.le
  refine exists_isIsogeny_red hρ (U' := U'') (by ext <;> simp [U'', ρt]) hs
    (ε.toAddMonoidHom.comp φ) (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂) ?_
  filter_upwards [h₀, e₁, e₂, v₁, v₂] with P b₀ ⟨b₁, x, hx, ex⟩ ⟨b₂, y, hy, ey⟩ b₃ b₄
  have hx0 : ρ x ≠ 0 := fun h => ((val_lt_one_iff hρ).2 h).ne (by
    rw [← hx, map_mul, b₃, ← map_mul, ← map_mul, w₁])
  have hy0 : ρ y ≠ 0 := fun h => ((val_lt_one_iff hρ).2 h).ne (by
    rw [← hy, map_mul, b₄, ← map_mul, ← map_mul, w₂])
  rw [map_pow, ht] at hx hy
  replace hx : xc (ε (φ P)) = _ := (hε _ b₀).1.trans (by simpa using hx)
  replace hy : yc (ε (φ P)) = _ := (hε _ b₀).2.trans (by simpa using hy)
  refine ⟨fun _ ⟨gx, gy⟩ => ?_, ε.map_ne_zero_iff.2 b₀, b₁, b₂, x, y, hx, hy, ex, ey⟩
  have gx : ρ (3 * x ^ 2 + 2 * U''.a₂ * x + U''.a₄ - U''.a₁ * y) = 0 :=
    (val_lt_one_iff (L := L) hρ).1 (by simpa [veluGx, hx, hy, map_ofNat] using gx)
  have gy : ρ (-2 * y - U''.a₁ * x - U''.a₃) = 0 :=
    (val_lt_one_iff (L := L) hρ).1 (by simpa [veluGy, hx, hy, map_ofNat] using gy)
  simp [U'', ρt, hx0, hy0, map_ofNat] at gx gy
  exact one_ne_zero (by linear_combination gx - gy)

end Core

lemma exists_incl {L Ω : Type*} [Field L] [Field Ω] [Algebra L Ω] {W : WeierstrassCurve L}
    {W' : WeierstrassCurve Ω} (h : W.baseChange Ω = W') :
    ∃ ι : W.toAffine.Point →+ W'.toAffine.Point, Injective ι ∧
      (∀ P, xc (ι P) = algebraMap L Ω (xc P)) ∧ (∀ P, yc (ι P) = algebraMap L Ω (yc P)) ∧
      ∀ P, xc P ∈ (algebraMap L Ω).range → yc P ∈ (algebraMap L Ω).range → P ∈ ι.range := by
  subst h
  exact ⟨incl Ω W, ptMap_injective _, xCoord_incl, yCoord_incl,
    fun _ => mem_range_ptMap (Algebra.ofId L Ω)⟩

lemma map_eval₂_pair {R O k κ : Type*} [CommRing R] [CommRing O] [CommRing k] [CommRing κ]
    [Algebra k κ] {f : R →+* O} {g : O →+* κ} {r : R →+* k}
    (h : ∀ a, g (f a) = algebraMap k κ (r a)) (x y : O) (p : MvPolynomial (Fin 2) R) :
    g (p.eval₂ f ![x, y]) = MvPolynomial.aeval ![g x, g y] (p.map r) := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  · exact RingHom.ext h
  · ext i
    fin_cases i <;> rfl

lemma Tate.ne_zero {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
    {V : WeierstrassCurve R} {T c} (h : Tate π V T c) : c ≠ 0 := by
  induction h with
  | mult V n h₃ h₄ h₆ _ _ h =>
    have : n ≠ 0 := by
      rintro rfl
      exact h (by simpa using dvd_Δ h₃ h₄ h₆)
    split_ifs <;> omega
  | change _ _ _ _ _ h => exact h
  | rescale _ _ _ _ _ _ _ _ h => exact h
  | _ => first | omega | split_ifs <;> omega

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V V' : WeierstrassCurve R}

lemma index_good_ne_zero [PerfectField (ResidueField R)] (hπ : Irreducible π) (hΔ : V.Δ ≠ 0)
    (h : ¬Depth π V 12) {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] [Field L] [Algebra O L]
    [IsFractionRing O L] [Algebra K L] {f : R →+* O} (hf' : Irreducible (f π))
    (hf : ∀ r, algebraMap O L (f r) = algebraMap K L (algebraMap R K r)) :
    (V.map f).Δ ≠ 0 ∧ (good L (V.map f)).index ≠ 0 := by
  have hΔ' : (V.map f).Δ ≠ 0 := fun e => hΔ <| IsFractionRing.injective R K <|
    (algebraMap K L).injective <| by rw [← hf, ← map_Δ, e]; simp
  obtain ⟨T, c, hT⟩ := tate_exists hf' hΔ'
  exact ⟨hΔ', index_eq_of_tate (K := L) (.inr ‹_›) hf' hT hΔ' (not_depth_map f hπ hf' hΔ h) ▸
    hT.ne_zero⟩

theorem lpoly_eq_aux [Finite (ResidueField R)] (hπ : Irreducible π) (hΔ : V.Δ ≠ 0)
    (hΔ' : V'.Δ ≠ 0) (h : ¬Depth π V 12) (h' : ¬Depth π V' 12) {φ}
    (hφ : IsIsogeny (V.baseChange K) (V'.baseChange K) φ) {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] [Field L]
    [Algebra O L] [IsFractionRing O L] [Algebra K L] [Algebra L (AlgebraicClosure K)]
    [IsScalarTower K L (AlgebraicClosure K)] (f : R →+* O) (hf' : Irreducible (f π))
    (hf : ∀ r, algebraMap O L (f r) = algebraMap K L (algebraMap R K r))
    {ρ : O →+* AlgebraicClosure (ResidueField R)} (hρ : Surjective ρ) [IsLocalHom ρ]
    (hr : ∀ r, ρ (f r) = algebraMap _ _ (residue R r)) :
    lpoly (V.map (residue R)) = lpoly (V'.map (residue R)) := by
  let g := (algebraMap L (AlgebraicClosure K)).comp (algebraMap O L)
  have hg (r : R) : g (f r) = algebraMap K _ (algebraMap R K r) := by
    simp [g, hf, ← IsScalarTower.algebraMap_apply]
  have all (V : WeierstrassCurve R) (hΔ : V.Δ ≠ 0) (h : ¬Depth π V 12) :
      ((V.map f).baseChange L).IsElliptic ∧ (good L (V.map f)).FiniteIndex ∧
      (V.map f).map ρ = (V.map (residue R)).baseChange _ ∧ ((V.map f).baseChange L).baseChange
        (AlgebraicClosure K) = (V.baseChange K).baseChange _ :=
    have ⟨h₁, h₂⟩ := index_good_ne_zero hπ hΔ h hf' hf
    ⟨isElliptic_of_ne h₁, ⟨h₂⟩, by ext <;> exact hr _, by ext <;> exact hg _⟩
  obtain ⟨_, _, hW, hE⟩ := all V hΔ h
  obtain ⟨_, _, hW', hE'⟩ := all V' hΔ' h'
  obtain ⟨ι, ι₀, ι₁, ι₂, ι₃⟩ := exists_incl hE
  obtain ⟨ι', ι₀', ι₁', ι₂', ι₃'⟩ := exists_incl hE'
  obtain ⟨red, hs, r₀, r₁⟩ := exists_red (V.map f) (integers_val L) ρ hρ hW
  have T := (ι₀.comp (good L (V.map f)).subtype_injective).tendsto_cofinite.mono_left
    (comap_cofinite_le red)
  have unit {h : good L (V.map f) → L} {G} (hG : G ∈ ratFun (V.baseChange K))
      (H : ∀ P, algebraMap L _ (h P) = G (ι P)) : ∃ c : K, UnitMul ρ red h c := by
    obtain ⟨p, q, hG⟩ := hG
    obtain ⟨c, p', hp, hp'⟩ := exists_gauss V p
    obtain ⟨d, q', hq, hq'⟩ := exists_gauss V q
    refine ⟨c / d, p'.map (residue R), q'.map (residue R), ?_⟩
    filter_upwards [T.eventually hG, tendsto_comap.eventually ((hp'.and hq').and (eventually_cofinite_ne 0))]
      with P ⟨hq0, e⟩ ⟨⟨a₁, a₂⟩, a₀⟩
    obtain ⟨P0, hx⟩ := (not_mem_E₁ _).1 (mt (r₀ P).2 a₀)
    obtain ⟨y, hy⟩ := mem_val.1 (yCoord_mem_integer _ hx)
    obtain ⟨x, hx⟩ := mem_val.1 hx
    obtain ⟨ex, ey⟩ := r₁ P x y a₀ hx hy
    have P0 := (map_ne_zero_iff ι ι₀).2 P0
    simp only [comp_apply, AddSubgroup.coe_subtype, ← H, hp _ P0, hq _ P0] at e hq0
    rw [ι₁, ι₂, hx, hy] at e hq0
    rw [ex, ey, ← map_eval₂_pair hr] at a₁ a₂
    erw [← map_eval₂_pair hg] at hq0
    erw [← map_eval₂_pair hg, ← map_eval₂_pair hg] at e
    obtain ⟨u, hu⟩ := (isUnit_map_iff ρ _).1 a₂.isUnit
    simp only [ex, ey, ← map_eval₂_pair hr, ← hu] at *
    refine ⟨a₂, p'.eval₂ f ![x, y] * u⁻¹, (algebraMap L (AlgebraicClosure K)).injective ?_,
      by simp [a₁, a₂], by simp [div_eq_mul_inv]⟩
    simp [e, g, ← IsScalarTower.algebraMap_apply, div_eq_mul_inv]
    ring
  have mem {G} (hG : G ∈ ratFun (V.baseChange K)) :
      ∀ᶠ P in comap red cofinite, G (ι P.1) ∈ (algebraMap L _).range := by
    obtain ⟨p, q, hG⟩ := hG
    filter_upwards [T.eventually hG] with P h
    have e := map_eval₂_pair (f := algebraMap K L) (r := RingHom.id K)
      (fun a => (IsScalarTower.algebraMap_apply K L (AlgebraicClosure K) a).symm) (xc P.1) (yc P.1)
    simp only [MvPolynomial.map_id, ← ι₁, ← ι₂] at e
    exact ⟨_ / _, (map_div₀ ..).trans ((congrArg₂ _ (e p) (e q)).trans h.2.symm)⟩
  obtain ⟨hx, hy, h₀⟩ := hφ.mem_ratFun
  choose χ₀ hχ using mem_of_generic hs ((mem hx).and (mem hy))
    (φ := φ.comp (ι.comp (AddSubgroup.subtype _))) fun P h => ι₃' _ h.1 h.2
  let χ := AddMonoidHom.mk' χ₀ fun P Q => ι₀' (by simp only [hχ, map_add])
  replace hχ (P) : φ (ι P.1) = ι' (χ P) := (hχ P).symm
  have ha (r) : algebraMap K _ (algebraMap R K r) ∈ ratFun (V.baseChange K) := algebraMap_mem _ _
  obtain ⟨c₁, h₁⟩ := unit (h := fun P => xc (χ P)) hx fun P => by simp [hχ, ι₁']
  obtain ⟨c₂, h₂⟩ := unit (h := fun P => yc (χ P)) hy fun P => by simp [hχ, ι₂']
  obtain ⟨c₃, h₃⟩ := unit (h := fun P => veluGx (χ P))
    (sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) (ha V'.a₂)) hx)) (ha V'.a₄)) (mul_mem (ha V'.a₁) hy))
    fun P => by simp [veluGx, hχ, ι₁', ι₂', ← hg, g, map_ofNat]
  obtain ⟨c₄, h₄⟩ := unit (h := fun P => veluGy (χ P))
    (sub_mem (sub_mem (mul_mem (neg_mem (ofNat_mem _ 2)) hy) (mul_mem (ha V'.a₁) hx)) (ha V'.a₃))
    fun P => by simp [veluGy, hχ, ι₁', ι₂', ← hg, g, map_ofNat]
  have hK (c : K) (hc : val O L (algebraMap K L c) ≤ 1) :
      ∃ z a, algebraMap K L c = algebraMap O L z ∧ ρ z = algebraMap (ResidueField R) _ a := by
    obtain ⟨r, rfl⟩ | ⟨r, e⟩ := ValuationRing.isInteger_or_isInteger R c
    · exact ⟨_, _, (hf r).symm, hr r⟩
    obtain ⟨z, hz⟩ := mem_val.1 hc
    obtain rfl | c0 := eq_or_ne c 0
    · exact ⟨0, 0, by simp⟩
    have : f r * z = 1 := IsFractionRing.injective O L (by simp [hf, e, ← hz, c0])
    refine ⟨z, (residue R r)⁻¹, hz, ?_⟩
    rw [map_inv₀, ← hr]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, this, map_one])
  obtain h | ⟨h₀, h⟩ := exists_isIsogeny_red_or hρ hW' hs χ hK
    ((T.eventually h₀).mono fun P h e => h ((hχ P).trans (by rw [e, map_zero]))) h₁ h₂ h₃ h₄
  · exact lpoly_eq_of_isIsogeny h
  rw [lpoly_eq_of_isIsogeny h, lpoly_cusp]
  obtain ⟨red', hs', r₀', -⟩ := exists_red (V'.map f) (integers_val L) ρ hρ hW'
  have := hφ.finite_ker
  refine (lpoly_eq_one _ (mul_ne_zero (AddSubgroup.FiniteIndex.index_ne_zero
    (H := good L (V.map f))) (Nat.card_pos (α := φ.ker)).ne') (expChar_ne_zero K (ringExpChar K))
    fun Q => ?_).symm
  obtain ⟨Q, rfl⟩ := hs' Q
  obtain ⟨P, hP⟩ := hφ.surjective (ι' Q)
  obtain ⟨r, hx, hy⟩ := exists_pow_smul_mem (L := L) _ (Nat.card φ.ker • P) fun σ => by
    rw [map_nsmul, ← sub_eq_zero, ← nsmul_sub]
    refine congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, ?_⟩ : φ.ker)))
    rw [AddMonoidHom.mem_ker, map_sub, hφ.map_ptMap, hP, sub_eq_zero]
    by_cases Q0 : ι' Q = 0
    · rw [Q0, map_zero]
    exact pt_ext ((map_ne_zero_iff _ (ptMap_injective _)).2 Q0) Q0
      (by simp [ι₁']) (by simp [ι₂'])
  obtain ⟨S, hS⟩ := ι₃ _ hx hy
  have e : χ ⟨_, (good L (V.map f)).nsmul_index_mem S⟩ =
      ((good L (V.map f)).index * Nat.card φ.ker * ringExpChar K ^ r) • Q.1 := ι₀' (by
    simp only [← hχ, map_nsmul, hS, hP, smul_smul, mul_assoc, mul_comm (Nat.card φ.ker)])
  exact ⟨r, by rw [← map_nsmul, (r₀' _).2 (e.subst (h₀ _))]⟩

theorem lpoly_eq [Finite (ResidueField R)] (hπ : Irreducible π) {V' : WeierstrassCurve R}
    (hΔ : V.Δ ≠ 0) (hΔ' : V'.Δ ≠ 0) (h : ¬Depth π V 12) (h' : ¬Depth π V' 12)
    (hφ : ∃ φ, IsIsogeny (V.baseChange K) (V'.baseChange K) φ) :
    lpoly (V.map (residue R)) = lpoly (V'.map (residue R)) := by
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨L, O, f, _, hf, hf', _, _⟩ := exists_strictHenselian K hπ
  have := isLocalHom_of hπ hf'.not_isUnit
  let := (ResidueField.map f).toAlgebra
  have : Algebra.IsAlgebraic (ResidueField R) (ResidueField O) := ⟨fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    let := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
    have := IsScalarTower.of_algebraMap_eq' (R := R) (S := K) (A := L) rfl
    have := (faithfulSMul_iff_algebraMap_injective R L).2
      ((algebraMap K L).injective.comp (IsFractionRing.injective R K))
    obtain ⟨p, p0, hp⟩ := (IsFractionRing.isAlgebraic_iff R K L).2
      (Algebra.IsAlgebraic.isAlgebraic (x : L))
    let : NormalizedGCDMonoid R := Nonempty.some inferInstance
    refine ⟨p.primPart.map (residue R), fun e => hπ.not_isUnit (p.isPrimitive_primPart π
      ((C_dvd_iff_dvd_coeff _ _).2 fun i => (dvd_iff_residue hπ).2 ?_)), ?_⟩
    · simpa using congrArg (coeff · i) e
    have e : p.primPart.eval₂ f x = 0 := Subtype.ext <| (hom_eval₂ _ f O.subtype x).trans <| by
      refine .trans ?_ (aeval_primPart_eq_zero p0 hp)
      exact congrArg (eval₂ · _ _) (RingHom.ext hf)
    rw [aeval_def, eval₂_map]
    exact (hom_eval₂ _ f (residue O) x).symm.trans (e ▸ map_zero _)⟩
  have : IsAlgClosure (ResidueField R) (ResidueField O) := ⟨‹_›, ‹_›⟩
  let e := IsAlgClosure.equiv (ResidueField R) (ResidueField O)
    (AlgebraicClosure (ResidueField R))
  exact lpoly_eq_aux hπ hΔ hΔ' h h' hφ f hf' hf (ρ := (e : _ →+* _).comp (residue O))
    (e.surjective.comp residue_surjective) fun r => e.commutes (residue R r)

end Map
