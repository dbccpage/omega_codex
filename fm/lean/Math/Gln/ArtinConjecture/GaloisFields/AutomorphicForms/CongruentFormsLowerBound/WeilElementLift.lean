import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LinkedForms.SecondPlace
set_option autoImplicit false
open scoped Classical NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData Polynomial

namespace ArtinGaloisProofs.B3low

theorem esymm_map_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (i : ℕ) :
    (s.map f).esymm i = f (s.esymm i) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  simp [Function.comp, map_multiset_prod]

theorem roots_map_prod {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : Multiset ℂ) :
    (((a.map fun z => X - C z).prod).map ι.symm.toRingHom).roots = a.map ι.symm := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have : ((fun q : ℂ[X] => q.map ι.symm.toRingHom) ∘ fun z : ℂ => X - C z) = fun z => X - C (ι.symm z) := by
    funext z; simp
  rw [this, show (fun z : ℂ => X - C (ι.symm z)) = (fun w : Ql p => X - C w) ∘ ι.symm from rfl, ← Multiset.map_map,
    Polynomial.roots_multiset_prod_X_sub_C]

theorem norm_eq_one_of {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) : ‖a + b‖ = 1 := by
  apply le_antisymm
  · exact le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha.le hb.le)
  · have h := IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at h
    rcases le_max_iff.1 h with h | h
    · rw [← ha]; exact h
    · exact absurd (ha ▸ h) (not_le.2 hb)

theorem exists_deg {p : ℕ} [Fact p.Prime] (hLS : RegularReciprocity.St.LocalComponentsWellDefined) {k : Fld} [NumberField k] {v : RamanujanSelberg.Pl k}
    {P : Ideal Zb} (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 k)) (hp : (p : Zb) ∈ P) {m : ℕ}
    (hq : qN k P = p ^ m) {j' : Qb →+* Ql p} (hj : Ind j' P) : ∃ γ ∈ localGaloisSubgroup j' k P, PadicHodge.Deg γ 0 m := by
  obtain ⟨-, ⟨i₀, hi₀⟩, -, -, hL⟩ := hLS.2 k v
  have hpv : (p : 𝓞 k) ∈ v.asIdeal := by
    rw [hv, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  obtain ⟨j₀, P₀, hS₀, hv₀, -⟩ := hL p i₀ hi₀ hpv
  have : P₀.IsPrime := (PadicHodge.Ind.max hS₀.1).isPrime
  have := hP.isPrime
  obtain ⟨g, hg, hgP⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F k P₀ P (hv₀.symm.trans hv)
  let i : Qb →+* (LocalCorrespondence.lf v).Kb := i₀.comp (g⁻¹ : AbsGaloisRat).toAlgHom.toRingHom
  have hi : RegularReciprocity.St.Over v i := fun a => by
    show i₀ (g⁻¹ (a : Qb)) = _
    rw [ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 (inv_mem hg) _ a.2]
    exact hi₀ a
  have hsame : RegularReciprocity.St.InduceSamePrime i j' P := ⟨hj, fun z => by
    rw [hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact hS₀.2 (g⁻¹ • z)⟩
  obtain ⟨j₁, P₁, hS₁, -, hw⟩ := hL p i hi hpv
  obtain rfl : P₁ = P := Ideal.ext fun z => (hS₁.2 z).trans (hsame.2 z).symm
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans p).conj P₁ j₁ j' hS₁.1 hj
  obtain ⟨Φ, hΦ⟩ := hLS.1.2.1.1 (LocalCorrespondence.lf v) |>.2.2
  obtain ⟨δ, ⟨hmem, -, hdeg⟩, -⟩ := hw Φ
  refine ⟨γ * δ * γ⁻¹, ?_, EichlerShimuraIwahori.LocalPropertyConjugation.deg_conj.2 (hdeg m 0 m hq (by rw [hΦ]; ring))⟩
  simp only [localGaloisSubgroup, Subgroup.mem_comap] at hmem ⊢
  rw [ArtinGaloisProofs.IrreducibilityTransfer₂.conj_res hγ]
  exact hmem

theorem cong_coeff {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {t a : Multiset ℂ} (ht : Multiset.card t = Multiset.card a)
    (h : ∀ i, ‖ι.symm (t.esymm i - a.esymm i)‖ < 1) (k : ℕ) :
    ‖((((t.map fun z => X - C z).prod).map ι.symm.toRingHom) -
      (((a.map fun z => X - C z).prod).map ι.symm.toRingHom)).coeff k‖ < 1 := by
  rw [coeff_sub, coeff_map, coeff_map]
  by_cases hk : k ≤ Multiset.card t
  · rw [Multiset.prod_X_sub_C_coeff t hk, Multiset.prod_X_sub_C_coeff a (ht ▸ hk), ht, ← map_sub, ← mul_sub,
      map_mul, norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact h _
  · push Not at hk
    have h1 : ((t.map fun z => X - C z).prod).coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt; rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hk
    have h2 : ((a.map fun z => X - C z).prod).coeff k = 0 := by
      apply coeff_eq_zero_of_natDegree_lt; rw [natDegree_multiset_prod_X_sub_C_eq_card]; rw [← ht]; exact hk
    rw [h1, h2]; simp

theorem heckePoly_zero {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    RegularReciprocity.St.heckePoly 0 v a = (a.map fun z => X - C z).prod := by
  unfold RegularReciprocity.St.heckePoly; simp

theorem norm_esymm_roots_le_one_and_eq_one_iff_break (hbu : BreakUnit) {p b κ i f n : ℕ} [Fact p.Prime] (hn : n = 2 * b + 1) (H : Subgroup (Γ p))
    (U : LocalGaloisMatrixFunction p n) (r : Γ p → Matrix (Fin n) (Fin n) (PadicAlgClosure p)) (γ : Γ p) (hκ : 0 < κ) (hc : IsCrystallineRep H U)
    (hht : ∀ τ, HasHodgeTateWeightMultiset H U τ (stepWeights b κ)) (hwd : PadicHodge.IsWeilDeligneRepOf H U r 0) (hγ : γ ∈ H) (hf : 0 < f) (hd : PadicHodge.Deg γ 0 f)
    (hi0 : 0 < i) (hi : i < 2 * b + 1) :
    ‖(p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)) * (((r γ).charpoly.roots).map (·⁻¹)).esymm i‖ ≤ 1 ∧
      (‖(p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)) * (((r γ).charpoly.roots).map (·⁻¹)).esymm i‖ = 1 ↔
        Break H U κ i) := by
  subst hn
  exact hbu p b κ i f H U r γ hκ hc hht hwd hγ hf hd hi0 hi

theorem esymm_inv_map {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (t : Multiset ℂ) (i : ℕ) :
    ((t.map ι.symm).map (·⁻¹)).esymm i = ι.symm ((t.map (·⁻¹)).esymm i) := by
  rw [Multiset.map_map, show ((·⁻¹) ∘ ι.symm : ℂ → Ql p) = ι.symm.toRingHom ∘ (·⁻¹) from
    funext fun z => by simp [map_inv₀], ← Multiset.map_map, esymm_map_hom]; rfl

theorem break_transfer_of_congruence (hbu : BreakUnit) {p b κ : ℕ} [Fact p.Prime] (hb : p = 2 * b + 1) (hb1 : 1 ≤ b) (hκ : 0 < κ)
    {n n₀ : ℕ} (hn : n = 2 * b + 1) (hn₀ : n₀ = 2 * b + 1) (ι : Ql p ≃+* ℂ) (H : Subgroup (Γ p))
    (U : LocalGaloisMatrixFunction p n) (U₀ : LocalGaloisMatrixFunction p n₀) (γ : Γ p) (hγ : γ ∈ H) (hd : PadicHodge.Deg γ 0 2) (hc : IsCrystallineRep H U) (hc₀ : IsCrystallineRep H U₀)
    (hht : ∀ τ, HasHodgeTateWeightMultiset H U τ (stepWeights b κ)) (hht₀ : ∀ τ, HasHodgeTateWeightMultiset H U₀ τ (stepWeights b κ))
    (rw : Γ p → Matrix (Fin n) (Fin n) (PadicAlgClosure p)) (rw₀ : Γ p → Matrix (Fin n₀) (Fin n₀) (PadicAlgClosure p))
    (hwd : PadicHodge.IsWeilDeligneRepOf H U rw 0) (hwd₀ : PadicHodge.IsWeilDeligneRepOf H U₀ rw₀ 0) (t a₀ : Multiset ℂ)
    (hcp : (rw γ).charpoly = ((t.map fun z => X - C z).prod).map ι.symm.toRingHom)
    (hcp₀ : (rw₀ γ).charpoly = ((a₀.map fun z => X - C z).prod).map ι.symm.toRingHom)
    (hbrk₀ : ∀ i, Break H U₀ κ i ↔ i = 1)
    (hcong : ∀ i ≤ p, ‖(p : Ql p) ^ (2 * (κ * i * (p - i) / 2)) *
      ι.symm ((t.map (·⁻¹)).esymm i - (a₀.map (·⁻¹)).esymm i)‖ < 1) :
    ∀ i, Break H U κ i ↔ i = 1 := by
  intro i
  by_cases hi : 0 < i ∧ i < 2 * b + 1
  · obtain ⟨-, hcu⟩ := norm_esymm_roots_le_one_and_eq_one_iff_break hbu hn H U rw γ hκ hc hht hwd hγ two_pos hd hi.1 hi.2
    obtain ⟨-, hcu₀⟩ := norm_esymm_roots_le_one_and_eq_one_iff_break hbu hn₀ H U₀ rw₀ γ hκ hc₀ hht₀ hwd₀ hγ two_pos hd hi.1 hi.2
    rw [hcp, roots_map_prod, esymm_inv_map] at hcu
    rw [hcp₀, roots_map_prod, esymm_inv_map] at hcu₀
    rw [← hbrk₀ i, ← hcu, ← hcu₀]
    have hx := hcong i (by omega)
    have hpi : p - i = 2 * b + 1 - i := by omega
    rw [hpi, map_sub, mul_sub] at hx
    constructor
    · intro h
      have e : (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((a₀.map (·⁻¹)).esymm i) =
          (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((t.map (·⁻¹)).esymm i) +
          -((p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((t.map (·⁻¹)).esymm i) -
            (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((a₀.map (·⁻¹)).esymm i)) := by ring
      rw [e]; exact norm_eq_one_of h (by rw [norm_neg]; exact hx)
    · intro h
      have e : (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((t.map (·⁻¹)).esymm i) =
          (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((a₀.map (·⁻¹)).esymm i) +
          ((p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((t.map (·⁻¹)).esymm i) -
            (p : PadicAlgClosure p) ^ (2 * (κ * i * (2 * b + 1 - i) / 2)) * ι.symm ((a₀.map (·⁻¹)).esymm i)) := by ring
      rw [e]; exact norm_eq_one_of h hx
  · constructor
    · intro h; exact absurd ⟨h.1, hn ▸ h.2.1⟩ hi
    · intro h; subst h; exact absurd ⟨one_pos, by omega⟩ hi

end ArtinGaloisProofs.B3low
