import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Group
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Ramanujan

set_option autoImplicit false

open scoped MatrixGroups ModularForm Topology
open UpperHalfPlane hiding I
open Filter Derivative PowerSeries
open ModularForm (E₄ E₆ discriminant)

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

namespace Symmetry

variable {l q : ℕ} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {χ ψ : SL(2, ℚ)} {M N : SL(2, ℂ_[q])} {k : ℤ}
  {f A : ℍ → ℂ} {w : ℂ_[q]}

def expansion (j : ℂ →+* ℂ_[q]) (χ : SL(2, ℚ)) (M : SL(2, ℂ_[q])) (k : ℤ) (f : ℍ → ℂ) : ℂ_[q] → ℂ_[q] :=
  slash k M (taylorSum j (f ∣[k] toReal χ))

structure IsNormalized (j : ℂ →+* ℂ_[q]) (χ : SL(2, ℚ)) (M : SL(2, ℂ_[q])) : Prop where
  iwahori : IsIwahori M
  twelve : expansion j χ M 12 discriminant 0 = 1
  two : ∃ P, IsDiscSolution P (expansion j χ M 4 E₄) (expansion j χ M 6 E₆) ∧ P 0 = 0

theorem exists_iwahori {b c d : ℂ_[q]} (hb : ‖b‖ ≤ (q : ℝ)⁻¹) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ = 1) :
    ∃ M : SL(2, ℂ_[q]), IsIwahori M ∧ M 0 1 = b ∧ M 1 0 = c ∧ M 1 1 = d := by
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (hd ▸ one_ne_zero)
  have hb1 := hb.trans radius_lt_one.le
  refine ⟨⟨!![(1 + b * c) / d, b; c, d], by simp [hd0]⟩, ⟨?_, hb⟩, rfl, rfl, rfl⟩
  simpa [Fin.forall_fin_two, hb1, hc, hd] using
    norm_add_le_bound norm_one.le (norm_mul_le_bound hb1 hc)

theorem exists_isSymmetry [Fact l.Prime] {K : Set SL(2, ℚ_[l])} (hK : IsCompact K) (hM : IsIwahori M)
    (h : ∀ s : Set (ℤ × (ℍ → ℂ)), s.Finite → (∀ f ∈ s, IsFormOver (integersAt j) f.1 f.2) →
      ∃ χ, IsIntegralAway l χ ∧ toPadic l χ ∈ K ∧ ∀ f ∈ s, ActsAs j χ M f.1 f.2) :
    ∃ u ∈ K, IsSymmetry j u M := by
  simp only [IsSymmetry, hM, true_and]
  by_contra! hn
  choose! s hs hf U hU hn using hn
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover U hU
  obtain ⟨χ, hχ, hχK, H⟩ := h _ (t.finite_toSet.biUnion fun u hu => hs u (ht u hu)) fun f h => by
    obtain ⟨u, hu, h⟩ := Set.mem_iUnion₂.mp h
    exact hf u (ht u hu) f h
  obtain ⟨u, hu, hχU⟩ := Set.mem_iUnion₂.mp (hcover hχK)
  obtain ⟨f, hfs, hf⟩ := hn u (ht u hu) χ hχ hχU
  exact hf (H f (Set.mem_biUnion hu hfs))

namespace Setting

variable (S : Setting l j)
include S

theorem isFormHom_taylorSum (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    IsFormHom (integersAt j) j fun _ f => taylorSum j f w :=
  ⟨fun _ => taylorSum_const j _ _, fun hf hg => (S.taylor hf).taylorSum_add (S.taylor hg) S.three_le hw,
    fun hf hg => (S.taylor hf).taylorSum_mul (S.taylor hg) S.three_le hw⟩

theorem isFormHom_expansion (hχ : IsIntegralAway l χ) (hM : IsIwahori M) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    IsFormHom (integersAt j) j fun k f => expansion j χ M k f w :=
  ((S.isFormHom_taylorSum (norm_mobius_le hM hw)).scale (factor_ne_zero hM hw)).hecke (S.hecke hχ)

theorem exists_seriesHom (hχ : IsIntegralAway l χ) (hM : IsIwahori M) :
    ∃ φ, IsFormHom (integersAt j) (C.comp j) φ ∧
      ∀ k f, IsFormOver (integersAt j) k f → HasDiscSeries (φ k f) (expansion j χ M k f) := by
  have h k f (hf : IsFormOver (integersAt j) k f) : ∃ p, HasDiscSeries p (expansion j χ M k f) :=
    ((S.taylor (S.hecke hχ hf)).hasDiscSeries S.three_le).exists_slash hM k
  choose! φ hφ using h
  have H w := S.isFormHom_expansion (w := w) hχ hM
  exact ⟨φ, ⟨fun hc => ((hφ _ _ (.const hc)).congr fun w hw => (H w hw).const hc).unique
      (hasDiscSeries_const _),
    fun hf hg => ((hφ _ _ (hf.add hg)).congr fun w hw => (H w hw).add hf hg).unique
      ((hφ _ _ hf).add (hφ _ _ hg)),
    fun hf hg => ((hφ _ _ (hf.mul hg)).congr fun w hw => (H w hw).mul hf hg).unique
      ((hφ _ _ hf).mul (hφ _ _ hg))⟩, hφ⟩

theorem norm_discriminant (hχ : IsIntegralAway l χ) :
    ‖j ((discriminant ∣[(12 : ℤ)] toReal χ) UpperHalfPlane.I)‖ = 1 := by
  obtain ⟨n, h, hh, he⟩ :=
    S.facts.discriminant_dvd l χ S.ne_zero (inv_natCast_mem_integersAt j S.coprime) hχ
  refine norm_eq_one_of_mul (y := h UpperHalfPlane.I) ((S.taylor (S.hecke hχ S.twelve)).mem 0)
    ((S.taylor hh).mem 0) ?_
  rw [mul_comm, ← Pi.mul_apply, he]
  simp [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, E₆_at_I, S.place.four, map_ofNat,
    S.norm_ofNat 1728 6 (by norm_num)]

theorem exists_isNormalized (hχ : IsIntegralAway l χ) (hw : ‖w‖ ≤ (q : ℝ)⁻¹) :
    ∃ M, IsNormalized j χ M ∧ M 0 1 / M 1 1 = w := by
  obtain ⟨P, h⟩ := exists_isRamanujan χ
  have hQ := S.taylor (S.hecke hχ S.facts.four)
  have hR := S.taylor (S.hecke hχ S.facts.six)
  have hP := h.hasIntegralTaylor S.six hQ hR <| by
    have := ((isFormHom_eval j UpperHalfPlane.I).hecke (S.hecke hχ)).cube_eq S.facts S.six
    rw [map_sub, map_pow, map_pow, this, add_sub_cancel_left, norm_mul, S.norm_discriminant hχ,
      S.norm_ofNat 1728 6 (by norm_num), one_mul]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (taylorSum j (discriminant ∣[(12 : ℤ)] toReal χ) w) (n := 12) (by norm_num)
  have hd1 : ‖d‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg d) (n := 12) (by norm_num), ← norm_pow, hd]
    exact (S.taylor (S.hecke hχ S.twelve)).norm_eq_one S.three_le (S.norm_discriminant hχ) hw
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (hd1 ▸ one_ne_zero)
  obtain ⟨M, hM, hb, hc, hd'⟩ := exists_iwahori (c := taylorSum j P w / (12 * d))
    (norm_mul_le_bound hd1.le hw)
    (by simpa [hd1, S.norm_ofNat 12 2 (by norm_num)] using hP.norm_le_one S.three_le hw) hd1
  have hm : M 0 1 / M 1 1 = w := by rw [hb, hd', mul_div_cancel_left₀ _ hd0]
  refine ⟨M, ⟨hM, ?_, _, (h.isDiscSolution S.three_le hP hQ hR).comp hM, ?_⟩, hm⟩
  · rw [expansion, slash_at_zero, hm, ← hd, hd', zpow_neg, zpow_ofNat,
      inv_mul_cancel₀ (pow_ne_zero _ hd0)]
  · rw [quasiSlash, slash_at_zero, hm, factor, mul_zero, zero_add, hc, hd', zpow_neg, zpow_ofNat]
    ring

theorem exists_zero (hA : IsFormOver (integersAt j) k A) (hf : IsFormOver (integersAt j) k f)
    (h0 : A UpperHalfPlane.I = 0) (h1 : ‖j (D A UpperHalfPlane.I)‖ = 1)
    (h : IsFormOver (integersAt j) k ((q : ℂ)⁻¹ • (f - A))) :
    ∃ w, ‖w‖ ≤ (q : ℝ)⁻¹ ∧ taylorSum j f w = 0 := by
  have H n : ‖j (D^[n] (f - A) UpperHalfPlane.I)‖ ≤ (q : ℝ)⁻¹ := by
    have : ‖j _‖ ≤ 1 := (S.taylor h).mem n
    rwa [iterate_deriv_smul (hf.sub hA).mdifferentiable, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
      map_natCast, norm_mul, norm_inv, norm_prime, inv_mul_le_one₀ radius_pos] at this
  refine (S.taylor hf).exists_zero S.three_le (by simpa [h0] using H 0)
    ((norm_eq_of_norm_sub_lt ?_).trans h1)
  simpa [h1, normalizedDerivOfComplex_sub _ _ hf.mdifferentiable hA.mdifferentiable] using
    (H 1).trans_lt radius_lt_one

theorem finite_values (hH : HasseStep) : ∃ Z : Set (ℂ_[q] × ℂ_[q]), Z.Finite ∧
    ∀ χ, IsIntegralAway l χ →
      ∃ M, IsNormalized j χ M ∧ (expansion j χ M 4 E₄ 0, expansion j χ M 6 E₆ 0) ∈ Z := by
  obtain ⟨k, A, hA, hγ, h0, h1, hq⟩ := hH q j S.place
  obtain ⟨Z, hZ, H⟩ := finite_zeros S.facts S.six j hA hγ <| by
    rintro rfl
    simp [show D 0 = 0 from normalizedDerivOfComplex_const 0] at h1
  refine ⟨Z, hZ, fun χ hχ => ?_⟩
  obtain ⟨w, hw, hz⟩ := S.exists_zero hA (S.hecke hχ hA) h0 h1 (hq l χ S.coprime hχ)
  obtain ⟨M, hM, rfl⟩ := S.exists_isNormalized hχ hw
  exact ⟨M, hM, H _ (S.isFormHom_expansion hχ hM.iwahori norm_zero_le_radius) hM.twelve
    (by rw [expansion, slash_at_zero, hz, mul_zero])⟩

variable [Fact l.Prime]

theorem exists_symmetry_of_values (hχ : IsIntegralAway l χ) (hψ : IsIntegralAway l ψ)
    (hM : IsNormalized j χ M) (hN : IsNormalized j ψ N)
    (h4 : expansion j χ M 4 E₄ 0 = expansion j ψ N 4 E₄ 0)
    (h6 : expansion j χ M 6 E₆ 0 = expansion j ψ N 6 E₆ 0) :
    ∃ v ∈ maximalCompact l, IsSymmetry j ((toPadic l χ)⁻¹ * v * toPadic l ψ) (M * N⁻¹) := by
  obtain ⟨P, hP, h2⟩ := hM.two
  obtain ⟨P', hP', h2'⟩ := hN.two
  have he w := hP.unique (w := w) hP' (h2.trans h2'.symm) h4 h6
  obtain ⟨φ, hφ, H⟩ := S.exists_seriesHom hχ hM.iwahori
  obtain ⟨φ', hφ', H'⟩ := S.exists_seriesHom hψ hN.iwahori
  suffices ∃ u ∈ (fun v => (toPadic l χ)⁻¹ * v * toPadic l ψ) '' maximalCompact l,
      IsSymmetry j u (M * N⁻¹) by simpa only [Set.exists_mem_image, SetLike.mem_coe] using this
  refine exists_isSymmetry
    (isCompact_maximalCompact.image ((continuous_const_mul _).mul_const _))
    (iwahori_mul hM.iwahori (iwahori_inv hN.iwahori)) fun s hs hf => ?_
  have := hs.to_subtype
  have hg (f : s) := S.hecke (away_inv hχ) (hf f f.2)
  obtain ⟨γ, hγ⟩ := hφ.exists_slash_eq hφ' S.facts
    (((H _ _ S.facts.four).congr fun w hw => (he w hw).1).unique (H' _ _ S.facts.four))
    (((H _ _ S.facts.six).congr fun w hw => (he w hw).2).unique (H' _ _ S.facts.six)) hg
  refine ⟨χ⁻¹ * toRat γ * ψ, away_mul (away_mul (away_inv hχ) (away_toRat γ)) hψ,
    ⟨_, toRat_mem γ, by simp only [map_mul, map_inv]⟩, fun f hf => actsAs_mul_inv hN.iwahori fun w hw => ?_⟩
  have h := H _ _ (hg ⟨f, hf⟩)
  rw [hγ] at h
  simpa only [expansion, ← slash_toRat, slash_slash, inv_mul_cancel, slash_toReal_one] using
    h.apply_eq (H' _ _ ((hg ⟨f, hf⟩).slash γ)) hw

theorem cocompact (hH : HasseStep) :
    ∃ B : ℝ, ∀ χ, IsIntegralAway l χ → ∃ x ∈ S.group, ∀ a b, ‖(toPadic l χ * x.1) a b‖ ≤ B := by
  obtain ⟨Z, hZ, h⟩ := S.finite_values hH
  choose! M hM hmem using h
  let value χ := (expansion j χ (M χ) 4 E₄ 0, expansion j χ (M χ) 6 E₆ 0)
  let rep := Function.invFunOn value {χ | IsIntegralAway l χ}
  obtain ⟨B, hB⟩ := (hZ.image2 (fun z (a : Fin 2 × Fin 2) => ‖toPadic l (rep z) a.1 a.2‖)
    Set.finite_univ).bddAbove
  refine ⟨B, fun χ hχ => ?_⟩
  obtain ⟨hψ, he⟩ : IsIntegralAway l (rep (value χ)) ∧ value (rep (value χ)) = value χ :=
    Function.invFunOn_pos (f := value) (s := {χ | IsIntegralAway l χ}) ⟨χ, hχ, rfl⟩
  obtain ⟨v, hv, hx⟩ := S.exists_symmetry_of_values hχ hψ (hM _ hχ) (hM _ hψ)
    (Prod.mk.inj he).1.symm (Prod.mk.inj he).2.symm
  simp only [Prod.exists, mem_group]
  refine ⟨_, _, hx, fun a b => ?_⟩
  have H c : ‖v a c * toPadic l (rep (value χ)) c b‖ ≤ B :=
    norm_mul_le_bound (hv a c) (hB ⟨_, hmem χ hχ, (c, b), trivial, rfl⟩)
  rw [mul_assoc, mul_inv_cancel_left, mul_entry]
  exact norm_add_le_bound (H 0) (H 1)

end Setting

end Symmetry

theorem symmetryStep : FormsStep → StabilizerStep → HasseStep → SymmetryStep := by
  intro hF hΔ hH l q _ _ j hlq hj
  have S : Symmetry.Setting l j := ⟨hF _ (Symmetry.isCoefficientRing hj), hj,
    fun h => hlq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h).symm⟩
  exact ⟨S.group, ⟨fun _ hx => hx.1, fun x (hx : IsSymmetry j x.1 x.2) h => S.faithful hΔ (h ▸ hx),
    S.discrete hΔ, S.cocompact hH⟩, fun _ hx => hx⟩

end MainClauses.AnabelianReciprocity.ProP.Seeds
