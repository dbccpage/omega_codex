import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Zeros
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Matrices
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Graded

set_option autoImplicit false

open scoped MatrixGroups ModularForm Topology
open UpperHalfPlane hiding I
open Filter Derivative
open ModularForm (E₄ E₆ discriminant)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry

variable {l q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {χ ψ : SL(2, ℚ)} {M N : SL(2, ℂ_[q])} {k : ℤ}
  {f : ℍ → ℂ}

theorem actsAs_iff : ActsAs j χ M k f ↔
    ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → taylorSum j (f ∣[k] toReal χ) w = slash k M (taylorSum j f) w := .rfl

theorem actsAs_mul (hN : IsIwahori N) (h : ActsAs j χ M k f) (h' : ActsAs j ψ N k (f ∣[k] toReal χ)) :
    ActsAs j (χ * ψ) (M * N) k f := by
  rw [actsAs_iff] at *
  intro w hw
  rw [← slash_slash, h' w hw, slash_mul (factor_ne_zero hN hw), slash_congr hN h k hw]

theorem actsAs_mul_inv (hN : IsIwahori N) (h : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ →
    slash k M (taylorSum j f) w = slash k N (taylorSum j (f ∣[k] toReal χ)) w) :
    ActsAs j χ (M * N⁻¹) k f := actsAs_iff.mpr fun w hw => by
  have h0 := factor_ne_zero (iwahori_inv hN) hw
  rw [slash_mul h0, slash_congr (iwahori_inv hN) h k hw, ← slash_mul h0, mul_inv_cancel, slash_one]

theorem norm_eq_one_of_mul {x y : ℂ} (hx : x ∈ integersAt j) (hy : y ∈ integersAt j)
    (h : ‖j (y * x)‖ = 1) : ‖j x‖ = 1 :=
  le_antisymm hx (h.ge.trans (by rw [map_mul]; exact norm_mul_le_bound hy le_rfl))

variable (l j) in
structure Setting : Prop where
  facts : FormFacts (integersAt j)
  place : IsSupersingularPlace j
  coprime : ¬q ∣ l

namespace Setting

variable (S : Setting l j)
include S

theorem three_le : 3 ≤ q := Symmetry.three_le S.place

theorem six : (6 : ℂ)⁻¹ ∈ integersAt j := (isCoefficientRing S.place).six

theorem ne_zero : l ≠ 0 := fun h => S.coprime (h ▸ dvd_zero q)

theorem taylor (hf : IsFormOver (integersAt j) k f) : HasIntegralTaylor j f :=
  hasIntegralTaylor S.facts S.place hf

theorem hecke (hχ : IsIntegralAway l χ) (hf : IsFormOver (integersAt j) k f) :
    IsFormOver (integersAt j) k (f ∣[k] toReal χ) :=
  S.facts.hecke l χ k f S.ne_zero (inv_natCast_mem_integersAt j S.coprime) hχ hf

theorem twelve : IsFormOver (integersAt j) 12 discriminant := isFormOver_discriminant S.facts S.six

theorem norm_ofNat (n m : ℕ) [n.AtLeastTwo] (h : n ∣ 6 ^ m) : ‖(ofNat(n) : ℂ_[q])‖ = 1 := by
  rw [← map_ofNat j]
  refine Forms.norm_map_natCast j (n := n) fun hq => ?_
  have := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow Fact.out (hq.trans h))
  have := S.place.seven_le
  omega

theorem entries_of_fixed (hM : IsIwahori M)
    (h4 : ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → taylorSum j E₄ w = slash 4 M (taylorSum j E₄) w)
    (h6 : taylorSum j E₆ 0 = slash 6 M (taylorSum j E₆) 0) :
    M 1 1 ^ 4 = 1 ∧ M 0 0 = (M 1 1)⁻¹ ∧ M 0 1 = 0 ∧
      M 1 0 = ((M 1 1)⁻¹ - M 1 1) * taylorSum j (D E₄) 0 / (4 * taylorSum j E₄ 0) := by
  have hd := diagonal_ne_zero hM
  have hf := factor_ne_zero hM norm_zero_le_radius
  have hm : mobius M 0 = 0 := by
    refine (S.taylor S.facts.six).eq_zero S.three_le E₆_at_I ?_
      (norm_mobius_le hM norm_zero_le_radius) ?_
    · simp [normalizedDerivOfComplex_E₆, E₆_at_I, S.place.four, map_ofNat,
        S.norm_ofNat 2 1 (by norm_num)]
    · rw [taylorSum_at_zero, E₆_at_I, map_zero] at h6
      exact (mul_eq_zero.mp h6.symm).resolve_left (zpow_ne_zero _ hf)
  have hb : M 0 1 = 0 := by simpa [mobius, hf] using hm
  have he : taylorSum j E₄ 0 ≠ 0 := by
    rw [taylorSum_at_zero, ← norm_ne_zero_iff, S.place.four]; exact one_ne_zero
  have hd4 : M 1 1 ^ 4 = 1 := by
    simpa [slash_at_zero, hb, he, zpow_ofNat] using h4 0 norm_zero_le_radius
  refine ⟨hd4, eq_inv_of_mul_eq_one_left (by simpa [hb] using det_entries M), hb, ?_⟩
  have hE := S.taylor S.facts.four
  have H := (hE.hasDerivAt S.three_le norm_zero_le_radius).unique <|
    (hasDerivAt_slash hf (hE.hasDerivAt S.three_le (norm_mobius_le hM norm_zero_le_radius))
      4).congr_of_eventuallyEq ((eventually_mem_disc norm_zero_le_radius).mono h4)
  simp only [hm, factor, mul_zero, zero_add, zpow_neg, zpow_ofNat, hd4, Int.cast_ofNat] at H
  field_simp at H ⊢
  linear_combination H

variable [Fact l.Prime] {u v : SL(2, ℚ_[l])}

theorem isSymmetry_mul (hu : IsSymmetry j u M) (hv : IsSymmetry j v N) :
    IsSymmetry j (u * v) (M * N) := by
  refine ⟨iwahori_mul hu.1 hv.1, fun s hs hf U hU => ?_⟩
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (tendsto_mul hU)
  obtain ⟨χ, hχ, hχV, h⟩ := hu.2 s hs hf V hV
  obtain ⟨ψ, hψ, hψW, h'⟩ := hv.2 _ (hs.image fun f => (f.1, f.2 ∣[f.1] toReal χ))
    (Set.forall_mem_image.mpr fun f h => S.hecke hχ (hf f h)) W hW
  simp only [Set.forall_mem_image] at h'
  refine ⟨χ * ψ, away_mul hχ hψ, ?_, fun f hf => actsAs_mul hv.1 (h f hf) (h' hf)⟩
  simpa only [map_mul, Set.mem_preimage] using hVW (Set.mk_mem_prod hχV hψW)

theorem isSymmetry_inv (hu : IsSymmetry j u M) : IsSymmetry j u⁻¹ M⁻¹ := by
  refine ⟨iwahori_inv hu.1, fun s hs hf U hU => ?_⟩
  have hV : (· * u⁻¹) ⁻¹' (maximalCompact l : Set SL(2, ℚ_[l])) ∈ 𝓝 u :=
    (isOpen_maximalCompact.preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨ψ, hψ, hψV, -⟩ := hu.2 ∅ Set.finite_empty (by simp) _ hV
  have hf' f h := S.hecke (away_inv hψ) (hf f h)
  obtain ⟨χ, hχ, ⟨hχV, hχU⟩, h⟩ := hu.2 _ (hs.biUnion fun f h => (hf' f h).finite.image (Prod.mk f.1))
    (fun g hg => by
      obtain ⟨f, h, _, ⟨γ, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hg
      exact (hf' f h).slash γ) _ (inter_mem hV (tendsto_inv u hU))
  obtain ⟨γ, hγ⟩ := exists_toRat_of_mem (away_mul hψ (away_inv hχ)) <| by
    simpa [mul_assoc] using (maximalCompact l).mul_mem hψV ((maximalCompact l).inv_mem hχV)
  refine ⟨χ⁻¹, away_inv hχ, by rw [map_inv]; exact hχU, fun f hf => ?_⟩
  have H := actsAs_iff.mp (h _ (Set.mem_biUnion hf ⟨_, ⟨γ, rfl⟩, rfl⟩))
  simp only [← slash_toRat, hγ, slash_slash, inv_mul_cancel_left, inv_mul_cancel,
    slash_toReal_one] at H
  rw [← one_mul M⁻¹]
  exact actsAs_mul_inv hu.1 (by rwa [slash_one])

def group : Subgroup (SL(2, ℚ_[l]) × SL(2, ℂ_[q])) where
  carrier := {x | IsSymmetry j x.1 x.2}
  one_mem' := ⟨iwahori_one, fun _ _ _ U hU => ⟨1, away_one,
    by rw [map_one]; exact mem_of_mem_nhds hU,
    fun f _ => actsAs_iff.mpr fun w _ => by rw [slash_toReal_one, Prod.snd_one, slash_one]⟩⟩
  mul_mem' := S.isSymmetry_mul
  inv_mem' := S.isSymmetry_inv

theorem mem_group {x : SL(2, ℚ_[l]) × SL(2, ℂ_[q])} : x ∈ S.group ↔ IsSymmetry j x.1 x.2 := .rfl

theorem faithful (hΔ : StabilizerStep) (hu : IsSymmetry j u 1) : u = 1 ∨ u = -1 := by
  refine eq_one_or_neg_one fun ψ hψ => ?_
  have hc : IsClosed ((toPadic l ψ * · * (toPadic l ψ)⁻¹) ⁻¹' (maximalCompact l : Set SL(2, ℚ_[l]))) :=
    (Subgroup.isClosed_of_isOpen _ isOpen_maximalCompact).preimage (by fun_prop)
  by_contra hn
  have hf := S.hecke hψ S.twelve
  obtain ⟨χ, hχ, hU, h⟩ := hu.2 {(12, discriminant ∣[(12 : ℤ)] toReal ψ)} (Set.finite_singleton _)
    (by rintro _ rfl; exact hf) _ (hc.compl_mem_nhds hn)
  have he := (S.taylor (S.hecke hχ hf)).eq_of_taylorSum_eq (S.taylor hf) S.three_le
    (by simpa only [actsAs_iff, slash_one] using h _ rfl)
  obtain ⟨γ, hγ⟩ := exists_toRat <| hΔ (ψ * χ * ψ⁻¹) <| by
    rw [← slash_slash, ← slash_slash, he, slash_slash, mul_inv_cancel, slash_toReal_one]
  have := toRat_mem (l := l) γ
  rw [hγ, map_mul, map_mul, map_inv] at this
  exact hU this

omit S in
theorem fixes_levelOne (hu : IsSymmetry j u M) (hK : u ∈ maximalCompact l)
    (hf : IsFormOver (integersAt j) k f) (hγ : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    ∀ w, ‖w‖ ≤ (q : ℝ)⁻¹ → taylorSum j f w = slash k M (taylorSum j f) w := by
  obtain ⟨χ, hχ, hU, h⟩ := hu.2 {(k, f)} (Set.finite_singleton _) (by rintro _ rfl; exact hf) _
    (isOpen_maximalCompact.mem_nhds hK)
  obtain ⟨γ, rfl⟩ := exists_toRat_of_mem hχ hU
  simpa only [actsAs_iff, slash_toRat, hγ] using h _ rfl

theorem finite_substitutions : {M | ∃ u ∈ maximalCompact l, IsSymmetry j u M}.Finite := by
  have H {u M} (hu : IsSymmetry j u M) (hK : u ∈ maximalCompact l) := S.entries_of_fixed hu.1
    (fixes_levelOne hu hK S.facts.four E₄_slash)
    (fixes_levelOne hu hK S.facts.six E₆_slash 0 norm_zero_le_radius)
  refine .of_injOn (f := fun M : SL(2, ℂ_[q]) => M 1 1) ?_ ?_ (finite_pow_eq four_pos (1 : ℂ_[q]))
  · rintro M ⟨u, hK, hu⟩
    simpa using (H hu hK).1
  · rintro M ⟨u, hK, hu⟩ N ⟨v, hK', hv⟩ (he : M 1 1 = N 1 1)
    simp only [Matrix.SpecialLinearGroup.ext_iff, Fin.forall_fin_two, H hu hK, H hv hK', he, and_self]

theorem finite_fibre (hΔ : StabilizerStep) (hu : IsSymmetry j u M) :
    {v : SL(2, ℚ_[l]) | IsSymmetry j v M}.Finite := by
  refine (((Set.finite_singleton (-1)).insert 1).image (u * ·)).subset fun v (hv : IsSymmetry j v M) => ?_
  have := S.isSymmetry_mul (S.isSymmetry_inv hu) hv
  rw [inv_mul_cancel] at this
  exact ⟨u⁻¹ * v, S.faithful hΔ this, mul_inv_cancel_left u v⟩

theorem discrete (hΔ : StabilizerStep) : {x ∈ S.group | x.1 ∈ maximalCompact l}.Finite := by
  refine (S.finite_substitutions.biUnion (t := fun M => (·, M) '' {v | IsSymmetry j v M})
    fun M ⟨u, _, hu⟩ => (S.finite_fibre hΔ hu).image _).subset ?_
  rintro ⟨u, M⟩ ⟨hu : IsSymmetry j u M, hK⟩
  exact Set.mem_biUnion (x := M) ⟨u, hK, hu⟩ ⟨u, hu, rfl⟩

end Setting

end MainClauses.AnabelianReciprocity.ProP.Seeds.Symmetry
