import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.InfinityProduct
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGaloisProofs.RankOneValueAtP
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ

theorem norm_beta {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (N : ℕ) (β : K)
    (hw : w.valuation K β = w.valuation K ((p : K) ^ N))
    (hv : ∀ v : RamanujanSelberg.Pl K, v ≠ w → ((p : ℕ) : 𝓞 K) ∈ v.asIdeal → v.valuation K β = 1) (τ : K →+* DworkFamily.St.Ql p) :
    ‖τ β‖ = if ArtinGalois.Fam.Ind τ w then ((p : ℝ)⁻¹) ^ N else 1 := by
  split_ifs with h
  · rw [tau_eq h (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hw, map_pow, norm_pow,
      norm_tau_p]
  · obtain ⟨v, hv'⟩ := ind_exists τ
    have hne : v ≠ w := by rintro rfl; exact h hv'
    exact tau_eq_one hv' (hv v hne (p_mem hv'))

theorem prod_zpow_sum {ι : Type} (s : Finset ι) (b : ℝ) (hb : b ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, b ^ f i = b ^ ∑ i ∈ s, f i := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hb]

theorem fac (b : ℝ) (N : ℕ) (P : Prop) [Decidable P] (k : ℤ) :
    (if P then (b⁻¹) ^ N else 1) ^ k = ((b ^ (if P then k else 0)) ^ N)⁻¹ := by
  split_ifs
  · rw [inv_pow, inv_zpow, ← zpow_natCast, ← zpow_natCast (b ^ k), ← zpow_mul, ← zpow_mul, mul_comm]
  · simp

def embE {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} (ι : DworkFamily.St.Ql p ≃+* ℂ) : (K →+* ℂ) ≃ (K →+* DworkFamily.St.Ql p) where
  toFun e := (ι.symm : ℂ →+* DworkFamily.St.Ql p).comp e
  invFun τ := (ι : DworkFamily.St.Ql p →+* ℂ).comp τ
  left_inv e := by ext; simp
  right_inv τ := by ext; simp

end ArtinGaloisProofs.RankOneValueAtP

open ArtinGaloisProofs.RankOneValueAtP ArtinGalois.Fam.F8B_hk2 ArtinGalois.AutZ in
theorem ArtinGalois.Fam.HeckeValueAtP.heckeValueAtPReduction_holds : ArtinGalois.Fam.HeckeValueAtP.HeckeValueAtPReduction := by
  intro hT hCP
  unfold ArtinGalois.Fam.HeckeValueAtP.HeckeCharacterValueAtP
  intro _ p _ ι K _ _ χ hχ s hpar a ε r hL w V hpw hV x z hx hz
  obtain ⟨σ, hloc, hiso⟩ := hV
  obtain ⟨c, hk, hc⟩ := ArtinGaloisProofs.F8B_hk2.cen_exists hχ
  have hcs := ArtinGaloisProofs.F8B_hk2.rig1 hT hχ hloc.1 hk hc
  obtain ⟨hcc, -⟩ := ArtinGaloisProofs.F8B_hk2.loc_cc hcs hloc
  obtain ⟨g, hg⟩ := (hL.1 (LocalCorrespondence.lf w)).1 x
  have hz1 : z = (c (ofFin (finId w x)) : ℂ) := by
    have e1 : V.ρ g 0 0 = (V.ρ g).det := (Matrix.det_fin_one _).symm
    have e2 := hL.2.2.cc _ 1 σ _ hcc g
    rw [← hz g hg, e1, ArtinGaloisProofs.F8B_hk2.det_iso hiso g, e2, hg, ArtinGaloisProofs.F8B_hk2.localCharacter_val₃]
    have e3 : uF w x = ofFin (finId w x) := ArtinGaloisProofs.LocalIdeleConjugation.locId_eq w x
    rw [e3]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨N, β, hN, hcN, hval⟩ := exists_beta c hk p hp0 (finId w x)
  have hprinc : c (ofFin (ArtinGaloisProofs.LocalIdeleConjugation.prF β)) =
      (c (ofInf (Units.map (algebraMap K (InfiniteAdeles₂ K)).toMonoidHom β)))⁻¹ := by
    have h1 := hk.2 β
    rw [ArtinGaloisProofs.LocalIdeleConjugation.rat_split, map_mul] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hzN : z ^ N = (∏ e : K →+* ℂ, (e (β : K)) ^ (s e))⁻¹ := by
    rw [hz1, ← Circle.coe_pow, hcN, hprinc, Circle.coe_inv, inf_prod hCP hk hcs s hpar β]
  have hw' : w.valuation K (β : K) = w.valuation K ((p : K) ^ N) := by
    rw [hval w hpw, ArtinGaloisProofs.LocalIdeleConjugation.ev_finId_self, hx, map_pow]
    congr 1
    rw [← map_natCast (algebraMap K (w.adicCompletion K)) p]
    exact w.valuedAdicCompletion_eq_valuation' _
  have hv' : ∀ v : RamanujanSelberg.Pl K, v ≠ w → ((p : ℕ) : 𝓞 K) ∈ v.asIdeal → v.valuation K (β : K) = 1 := by
    intro v hne hv
    rw [hval v hv, ev_finId_ne hne, map_one, one_pow]
  have hnorm := norm_beta w N (β : K) hw' hv'
  set t : (K →+* DworkFamily.St.Ql p) → ℤ := fun τ => if ArtinGalois.Fam.Ind τ w then s ((ι : DworkFamily.St.Ql p →+* ℂ).comp τ) else 0
  have hS : ∑ᶠ τ : {τ : K →+* DworkFamily.St.Ql p // ArtinGalois.Fam.Ind τ w}, s ((ι : DworkFamily.St.Ql p →+* ℂ).comp τ) = ∑ τ, t τ := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype (Finset.univ.filter fun τ => ArtinGalois.Fam.Ind τ w) (by simp)
      (fun τ => s ((ι : DworkFamily.St.Ql p →+* ℂ).comp τ)), Finset.sum_filter]
  have hzP : (ι.symm z) ^ N = (∏ τ : K →+* DworkFamily.St.Ql p, (τ (β : K)) ^ (s ((ι : DworkFamily.St.Ql p →+* ℂ).comp τ)))⁻¹ := by
    rw [← map_pow, hzN, map_inv₀, map_prod]
    congr 1
    refine Fintype.prod_equiv (embE ι) _ _ fun e => ?_
    rw [map_zpow₀]
    have : (ι : DworkFamily.St.Ql p →+* ℂ).comp (embE ι e) = e := (embE ι).left_inv e
    rw [this]
    rfl
  have hpos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hnP : ‖ι.symm z‖ ^ N = ((p : ℝ) ^ (∑ τ, t τ)) ^ N := by
    rw [← norm_pow, hzP, norm_inv, norm_prod]
    simp only [norm_zpow, hnorm]
    simp only [fac, Finset.prod_inv_distrib, Finset.prod_pow, inv_inv]
    rw [prod_zpow_sum _ _ hpos.ne']
  rw [hS]
  exact (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg hpos.le _) hN.ne').1 hnP
