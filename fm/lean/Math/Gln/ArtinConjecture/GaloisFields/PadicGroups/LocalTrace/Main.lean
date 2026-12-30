import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LocalTrace
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.UnitPartResidue
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.AllCases
set_option autoImplicit false
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.loctrin
open ArtinGalois.Fam
open DworkFamily.St (Ql Zb)
open LocalCorrespondence (lf)
variable {B : Base} {D : Datum B}

theorem valuation_toKw_of_mem_asIdeal {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (hw : PlaceLiesAbove w v) {y : 𝓞 D.F} (hy : y ∈ v.asIdeal) :
    Valued.v (baseToCompletion (D := D) w (y : D.F)) < 1 := by
  rw [ArtinGaloisProofs.AuxiliaryPlaceOperator.toCompletion_eq, HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_lt_one_iff_mem]
  obtain ⟨P, -, hPK, hPF⟩ := hw
  have h : algebraMap (𝓞 D.K) Zb (ArtinGaloisProofs.AuxiliaryPlaceOperator.integerInclusion y) = algebraMap (𝓞 D.F) Zb y := RingOfIntegers.ext rfl
  rw [← hPF] at hy
  rw [← hPK]
  simp only [Ideal.under, Ideal.mem_comap, h] at hy ⊢
  exact hy

theorem exists_level (w : RamanujanSelberg.Pl D.K) (hov : ∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ g, g ∈ Ucg (D := D) w ↔ g ∈ (PrincipalCongruenceSubgroup₈ M : Subgroup (GL (Fin D.N) (lf w).K)) := by
  obtain ⟨v, hwv, hle⟩ := hov
  have key : ∀ y ∈ D.nn, Valued.v (baseToCompletion (D := D) w (y : D.F)) ≠ 0 →
      ∃ k : ℕ, Valued.v (baseToCompletion (D := D) w (y : D.F)) = ee k := fun y _ hy0 => by
    have h1 := ArtinGaloisProofs.AuxiliaryPlaceOperator.valuation_toKw_le (D := D) w y
    obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v (baseToCompletion (D := D) w (y : D.F)) = ee a :=
      ⟨-WithZero.log _, by rw [ee, neg_neg, WithZero.exp_log hy0]⟩
    rw [ha, ← valuationPower_zero, valuationPower_le_iff] at h1
    exact ⟨a.toNat, by rw [ha, Int.toNat_of_nonneg h1]⟩
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  have hv0 : Valued.v (baseToCompletion (D := D) w (y : D.F)) ≠ 0 := by
    rw [Valuation.ne_zero_iff, baseToCompletion, map_ne_zero, map_ne_zero]
    exact fun h => hy0 (RingOfIntegers.ext h)
  have hex : ∃ k : ℕ, ∃ y ∈ D.nn, Valued.v (baseToCompletion (D := D) w (y : D.F)) = ee k :=
    ⟨_, y, hy, (key y hy hv0).choose_spec⟩
  obtain ⟨y1, hy1, e1⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 fun h => ?_, fun g => ?_⟩
  · have := valuation_toKw_of_mem_asIdeal hwv (hle hy1)
    rw [e1, h, Nat.cast_zero, valuationPower_zero] at this
    exact lt_irrefl _ this
  · have hone : ∀ i j, (g.val - 1) i j = g.val i j - (if i = j then 1 else 0) := fun i j => by
      rw [Matrix.sub_apply, Matrix.one_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine mem_principalCongruenceSubgroup_iff₂.2 ⟨fun i j => by rw [valuationPower_zero]; exact h1 i j, fun i j => by rw [valuationPower_zero]; exact h2 i j,
        fun i j => ?_⟩
      obtain ⟨x, hx, hxv⟩ := h3 i j
      rw [hone]
      refine hxv.trans ?_
      by_cases h0 : Valued.v (baseToCompletion (D := D) w (x : D.F)) = 0
      · rw [h0]; exact zero_le
      · obtain ⟨k, hk⟩ := key x hx h0
        rw [hk, valuationPower_le_iff]
        exact_mod_cast Nat.find_min' hex ⟨x, hx, hk⟩
    · intro h
      obtain ⟨h1, h2, h3⟩ := mem_principalCongruenceSubgroup_iff₂.1 h
      refine ⟨fun i j => valuationPower_zero ▸ h1 i j, fun i j => valuationPower_zero ▸ h2 i j,
        fun i j => ⟨y1, hy1, ?_⟩⟩
      rw [e1, ← hone]
      exact h3 i j

end ArtinGaloisProofs.loctrin

namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.loctrin

set_option maxHeartbeats 800000 in
theorem locTrInN_holds : LocTrInN := by
  unfold LocTrInN LocTrIn
  intro hF B D c hOK w hwS hwp hov ar ε r hL θ Φ m hθ hΦ hm
  obtain ⟨M, hM, hU⟩ := exists_level w hov
  let x : LocalCorrespondence.LF := lf w
  let ϖ : x.Kˣ := ar x Φ
  have hu : RamanujanSelberg.Unif x.v ϖ := unif_a hL.1 hΦ
  have hps : ∀ (σ : LocalCorrespondence.Irr x D.N), σ.Generic → ∀ V (U : Fin D.N → LocalCorrespondence.WD x 1), LocalCorrespondence.WD.Iso (r _ D.N σ) V →
      LocalCorrespondence.WD.IsSum U 0 V → ∀ C : Fin D.N → (x.Kˣ →* ℂˣ), (∀ k, ArtinGalois.PrincipalSeriesJacquet.ChU ar (U k) (C k)) →
      ArtinGalois.PrincipalSeriesJacquet.Comp C 1 fun _ => σ := fun σ hσ V U hi hsum C hC => by
    obtain ⟨hN, hS⟩ := N_zero hi hsum
    exact hF ar ε r hL x D.N σ hσ hN C ⟨U, hS, hC⟩
  by_cases hgood : ∃ C0 : Fin D.N → (x.Kˣ →* ℂˣ), Triv C0 M ∧
      ∀ j u, LocalCorrespondence.LF.deg u = 0 → (C0 j (ar x u) : ℂ) = θ j u
  · obtain ⟨C0, hC0, hC0θ⟩ := hgood
    haveI := finite_Td (n := D.N) hu M hM
    haveI := finite_Ud (n := D.N) hu M hm
    haveI := Fintype.ofFinite (TorusClasses x D.N M hM)
    haveI := Fintype.ofFinite (UnipotentClasses x D.N M m)
    have hmem : ∀ g, B.iC.symm (cx ϖ C0 M m g) ∈ Oof B c.Ep := fun g => by
      by_cases he : ∃ d, InDoubleCosetSupport ϖ M m g d
      · obtain ⟨d, hd⟩ := he
        rw [coeff_eq_prod_inv_of_inDoubleCosetSupport hu hC0 hM hd, map_prod]
        refine Subring.prod_mem _ fun i _ => ?_
        obtain ⟨u, hu'⟩ := (hL.1 x).1 (d i)⁻¹
        have hdeg : LocalCorrespondence.LF.deg u = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 u).2 (by
          rw [hu', Units.val_inv_eq_inv_val, map_inv₀, hd.1 i, inv_one])
        rw [← map_inv, ← hu', hC0θ i u hdeg]
        exact hθ i u hdeg
      · rw [cx, dif_neg he, map_zero]; exact Subring.zero_mem _
    let h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O := fun g => ⟨B.iC.symm (cx ϖ C0 M m g), hmem g⟩
    have hne : ∀ g, h0 g ≠ 0 ↔ cx ϖ C0 M m g ≠ 0 := fun g => by
      rw [Ne, Ne, Subtype.ext_iff]
      show ¬ B.iC.symm (cx ϖ C0 M m g) = 0 ↔ _
      rw [map_eq_zero]
    let κ : ℂ := (Nat.card (TorusClasses x D.N M hM) : ℂ) * qp x (gap m / 2) / (Nat.card (FixedVectorBasisIndex x D.N M) : ℂ)
    refine ⟨h0, B.iC.symm κ, ⟨fun g u u' hu1 hu2 => Subtype.ext ?_, CosetRepresentativeSet hM ϖ m, fun g hg => ?_⟩, ?_, ?_⟩
    · show B.iC.symm (cx ϖ C0 M m (u * g * u')) = B.iC.symm (cx ϖ C0 M m g)
      rw [cx_biinvariant hu hC0 hM hm ((hU u).1 hu1) ((hU u').1 hu2)]
    · obtain ⟨y, ⟨hy, hy'⟩, -⟩ := existsUnique_mem_Rset_of_cx_ne_zero (hM := hM) hu ((hne g).1 hg)
      exact ⟨y, hy, 1, (hU 1).2 (one_mem _), y⁻¹ * g, (hU _).2 hy', by rw [one_mul, mul_inv_cancel_left]⟩
    · rw [Ne, map_eq_zero]
      haveI := finite_Om (x := x) (n := D.N) M hu
      haveI : Nonempty (FixedVectorBasisIndex x D.N M) := ⟨Quotient.mk (omS x D.N M) ⟨1, one_mem _⟩⟩
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Complex.exp_ne_zero _))
        (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    intro σ hσ V U hi hsum hUθ T hT
    obtain ⟨C, hC⟩ := exists_chars hL U
    have hA := hT (CosetRepresentativeSet hM ϖ m) (fun g hg => (hne g).2 (cx_ne_zero_of_mem_Rset hu hC0 hg)) (fun g hg => by
      obtain ⟨y, ⟨hy, hy'⟩, huniq⟩ := existsUnique_mem_Rset_of_cx_ne_zero (hM := hM) hu ((hne g).1 hg)
      exact ⟨y, ⟨hy, (hU _).2 hy'⟩, fun z hz => huniq z ⟨hz.1, (hU _).1 hz.2⟩⟩)
    have htr := local_trace hu hM hU hm hC0 (hps σ hσ V U hi hsum C hC) T (fun v => by
      rw [hA v]
      refine Finset.sum_congr rfl fun g _ => ?_
      show B.iC (B.iC.symm (cx ϖ C0 M m g)) • _ = _
      rw [RingEquiv.apply_symm_apply])
    rw [htr, map_mul, map_mul, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr ?_ fun s _ => ?_
    · refine Finset.filter_congr fun s _ => ⟨fun h j u hdeg => ?_, fun h i z hz => ?_⟩
      · rw [← hUθ (s j) u hdeg, hC (s j) u, h j _ ((ArtinGaloisProofs.f43.deg_zero hL.1 u).1 hdeg), hC0θ j u hdeg]
      · obtain ⟨u, rfl⟩ := (hL.1 x).1 z
        have hdeg := (ArtinGaloisProofs.f43.deg_zero hL.1 u).2 hz
        refine Units.ext ?_
        rw [← hC (s i) u, hUθ _ u hdeg, h i u hdeg, hC0θ i u hdeg]
    · rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, hC (s j) Φ]
  · refine ⟨0, 1, ⟨fun g u u' _ _ => rfl, ∅, fun g hg => absurd rfl hg⟩, one_ne_zero, ?_⟩
    intro σ hσ V U hi hsum hUθ T hT
    obtain ⟨C, hC⟩ := exists_chars hL U
    have hnt : ¬ Triv C M := fun h => hgood ⟨C, h, fun j u hdeg => by rw [← hC j u, hUθ j u hdeg]⟩
    have hA : ∀ v, (T v : σ.V) = 0 := fun v => by
      rw [hT ∅ (by simp) (fun g hg => absurd rfl hg) v, Finset.sum_empty]
    have hT0 : T = 0 := LinearMap.ext fun v => Subtype.ext (hA v)
    obtain ⟨hd, -⟩ := fix_equiv hu hU (hps σ hσ V U hi hsum C hC) ∅ (fun _ => 0) T (fun v => by simpa using hA v)
    have hb := Wf_bot (x := x) hu hM hnt
    haveI : Subsingleton (PrincipalSeriesFixedVectors C M) := by rw [hb]; infer_instance
    rw [hT0, map_zero, map_zero, hd, Module.finrank_zero_of_subsingleton]
    first
      | (rw [Nat.cast_zero, mul_zero, zero_mul]; done)
      | (rw [Nat.cast_zero, zero_mul, mul_zero]; done)
      | simp only [Nat.cast_zero, mul_zero, zero_mul]

end ArtinGalois.Fam
