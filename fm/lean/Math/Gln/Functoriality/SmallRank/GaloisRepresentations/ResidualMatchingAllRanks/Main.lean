import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.SymmetricForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.RationalStructure
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q DworkFamily.Q.R

theorem unip_tr_det {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (h : (A - 1) ^ 2 = 0) :
    A.trace = (n : K) ∧ A.det = 1 := by
  have hM : IsNilpotent (A - 1) := ⟨2, h⟩
  have ht : (A - 1).trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hM).eq_zero
  have hM' : IsNilpotent (1 - A) := ⟨2, by rw [← neg_sub, neg_sq]; exact h⟩
  have hc : (1 - A).charpoly = X ^ n := by
    have := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM').eq_zero
    simpa [sub_eq_zero] using this
  constructor
  · rw [Matrix.trace_sub, sub_eq_zero] at ht
    simpa using ht
  · have := Matrix.eval_charpoly (1 - A) 1
    rw [hc] at this
    simpa using this.symm

theorem picardLefschetz_unipotent_transfer {N n l : ℕ} [Fact l.Prime] {rhob : DworkFamily.GK → GL (Fin n) (kl l)} (h : DworkPicardLefschetz.PicardLefschetzUnipotent₂ N n l rhob) :
    DworkFamily.DeterminantClassAllRanks.LocalMonodromyUnipotentDetTrace N n l rhob :=
  fun t0 p g a b c => unip_tr_det _ (h t0 p g a b c).2

theorem dvd_pow_sub_one_of_lt_of_totient_dvd {n p f : ℕ} (hp : p.Prime) (hn : 0 < n) (hnp : n < p) (ht : n.totient ∣ f) : n ∣ p ^ f - 1 := by
  have cop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hn hnp)
  obtain ⟨k, rfl⟩ := ht
  have h1 : p ^ (n.totient * k) ≡ 1 [MOD n] := by
    rw [pow_mul]; simpa using (Nat.ModEq.pow_totient cop).pow k
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h1.symm

end DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent

namespace DworkFamily.ResidualMatchingAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent

theorem dwork_curve_step_of_disc (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (fsq : DworkFamily.ResidualMatchingAllRanks.DworkFamilySquareClass) (geo : DworkFamily.DeterminantClassAllRanks.GeometricDetClassTrivialAnyRank) (disc : DworkFamily.ResidualMatchingAllRanks.FermatFibreSquareDiscriminant) :
    DworkFamily.FontaineMazurAllRanks.DworkCurveStep := by
  intro N n u p f a l _ _ jp jl Jp Jl Fp Fl L c ρb Y ch h auxiliary_condition plp _
  have hp : p.Prime := Fact.out
  have par := h.par
  have hn3 := par.n3
  have hn : 0 < n := by omega
  have f0 := ch.f0
  have hdv : n ∣ p ^ f - 1 :=
    dvd_pow_sub_one_of_lt_of_totient_dvd hp hn h.np (Dvd.dvd.trans ⟨2 * n * a, by ring⟩ ch.div2)
  obtain ⟨ρ₀, χ, a1, a2, a3, a4⟩ := h.rho.fix
  have hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g) := fun g hg => by
    have e : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
      rw [a3 g hg, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨b, hb, hb'⟩ := a4 g hg
    exact ⟨(χ g)⁻¹, by rw [e]; exact a2 g hg, b, hb, by rw [e]; exact hb'⟩
  have rok : ResidualRepHypothesesFq N n p (p ^ f) L ρb :=
    { hom := h.rho.hom, sm := h.rho.sm, fix := ⟨ρ₀, χ, a1, a2, a3⟩, irr := h.rho.irr, pol := h.rho.pol }
  have hJ := DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass.rational_polarisation_form_of_cm om N n p f L ρb hn f0 hdv h.fd.1 rok hps
  have hnN : ¬ n ∣ N := fun d => by
    have := Nat.Coprime.eq_one_of_dvd ch.cop d
    omega
  have fam : FamSq Fp (p ^ f) L :=
    fsq N n u p f l jp jl Jp Jl Fp Fl L par h.pN hnN f0 h.pf h.np auxiliary_condition h.fd.1.fd h.k0 h.fd.1 h.om
  have geo' : Even n → ∀ Xp : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val))) → ∀ g, Geo g → ∀ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)) →
      ∃ a : kl p, a ^ (p ^ f) = a ∧ a ^ n = ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)).det := by
    intro _ Xp H g hg μ hμ
    have e : ∀ (g : DworkFamily.GK) (c : (kl p)ˣ), (c • (Xp⁻¹ * Fp.rhob g * Xp⁻¹⁻¹)).val =
        (c : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val) := fun g c => by
      rw [inv_inv]; rfl
    obtain ⟨b, hb, hb'⟩ := geo N n u p f jp Jp Fp Xp⁻¹ par h.pN ch.cop h.np f0 h.pf (fun _ => picardLefschetz_unipotent_transfer plp)
      (fun g hg => by
        obtain ⟨μ, hμ⟩ := H g hg
        exact ⟨μ, fun i j => by rw [e]; exact hμ i j⟩) g hg μ (fun i j => by rw [e]; exact hμ i j)
    exact ⟨b, hb, by rw [hb', e]⟩
  exact DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass.res2cX hi1 cheb N n u p f f l jp jl Jp Jl Fp Fl L c ρb Y hJ par h.l1 h.p2 (dvd_refl f) f0 auxiliary_condition fam
    hdv hps h.fd h.k0 h.om h.const_mem_plusField h.c0 rok h.np (fun _ => h.rho)
    (fun hev => disc N n u p f a jp Jp Fp L c ch hev h.fd h.k0 h.om h.const_mem_plusField h.c0) geo' h.atl h.fY h.gY h.lY

end DworkFamily.ResidualMatchingAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveStepOddRank
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent

theorem dwork_curve_step_odd_of_detClass (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (fsq : DworkFamily.ResidualMatchingAllRanks.DworkFamilySquareClass) : DworkFamily.FontaineMazurAllRanks.DworkCurveStepOdd := by
  intro N n u p f a l _ _ jp jl Jp Jl Fp Fl L c ρb Y od ch h auxiliary_condition _ _
  have ne : ¬ Even n := Nat.not_even_iff_odd.2 od
  have hp : p.Prime := Fact.out
  have par := h.par
  have hn3 := par.n3
  have hn : 0 < n := by omega
  have f0 := ch.f0
  have hdv : n ∣ p ^ f - 1 :=
    dvd_pow_sub_one_of_lt_of_totient_dvd hp hn h.np (Dvd.dvd.trans ⟨2 * n * a, by ring⟩ ch.div2)
  obtain ⟨ρ₀, χ, a1, a2, a3, a4⟩ := h.rho.fix
  have hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g) := fun g hg => by
    have e : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
      rw [a3 g hg, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨b, hb, hb'⟩ := a4 g hg
    exact ⟨(χ g)⁻¹, by rw [e]; exact a2 g hg, b, hb, by rw [e]; exact hb'⟩
  have rok : ResidualRepHypothesesFq N n p (p ^ f) L ρb :=
    { hom := h.rho.hom, sm := h.rho.sm, fix := ⟨ρ₀, χ, a1, a2, a3⟩, irr := h.rho.irr, pol := h.rho.pol }
  have hJ := DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass.rational_polarisation_form_of_cm om N n p f L ρb hn f0 hdv h.fd.1 rok hps
  have hnN : ¬ n ∣ N := fun d => by
    have := Nat.Coprime.eq_one_of_dvd ch.cop d
    omega
  have fam : FamSq Fp (p ^ f) L :=
    fsq N n u p f l jp jl Jp Jl Fp Fl L par h.pN hnN f0 h.pf h.np auxiliary_condition h.fd.1.fd h.k0 h.fd.1 h.om
  exact DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass.res2cX hi1 cheb N n u p f f l jp jl Jp Jl Fp Fl L c ρb Y hJ par h.l1 h.p2 (dvd_refl f) f0 auxiliary_condition fam
    hdv hps h.fd h.k0 h.om h.const_mem_plusField h.c0 rok h.np (fun e => absurd e ne) (fun e => absurd e ne)
    (fun e => absurd e ne) h.atl h.fY h.gY h.lY

end DworkFamily.ResidualMatchingAllRanks.DworkCurveStepOddRank

namespace DworkFamily.ResidualMatchingAllRanks

theorem dwork_curve_step_odd_of_geometric_class (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (fsq : DworkFamily.ResidualMatchingAllRanks.DworkFamilySquareClass) (_geo : DworkFamily.DeterminantClassAllRanks.GeometricDetClassTrivialAnyRank) : DworkFamily.FontaineMazurAllRanks.DworkCurveStepOdd :=
  DworkFamily.ResidualMatchingAllRanks.DworkCurveStepOddRank.dwork_curve_step_odd_of_detClass hi1 cheb fsq

end DworkFamily.ResidualMatchingAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr DworkFamily.F.RationalPolarisationFq DworkFamily.Q DworkFamily.Q.R DworkFamily.ResidualMatchingAllRanks.DworkCurveStepUnipotent

theorem dwork_curve_step_odd_of_chebotarev (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : DworkFamily.FontaineMazurAllRanks.DworkCurveStepOdd := by
  intro N n u p f a l _ _ jp jl Jp Jl Fp Fl L c ρb Y od ch h auxiliary_condition _ _
  have ne : ¬ Even n := Nat.not_even_iff_odd.2 od
  have hp : p.Prime := Fact.out
  have par := h.par
  have hn3 := par.n3
  have hn : 0 < n := by omega
  have f0 := ch.f0
  have hdv : n ∣ p ^ f - 1 :=
    dvd_pow_sub_one_of_lt_of_totient_dvd hp hn h.np (Dvd.dvd.trans ⟨2 * n * a, by ring⟩ ch.div2)
  obtain ⟨ρ₀, χ, a1, a2, a3, a4⟩ := h.rho.fix
  have hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g) := fun g hg => by
    have e : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
      rw [a3 g hg, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨b, hb, hb'⟩ := a4 g hg
    exact ⟨(χ g)⁻¹, by rw [e]; exact a2 g hg, b, hb, by rw [e]; exact hb'⟩
  have rok : ResidualRepHypothesesFq N n p (p ^ f) L ρb :=
    { hom := h.rho.hom, sm := h.rho.sm, fix := ⟨ρ₀, χ, a1, a2, a3⟩, irr := h.rho.irr, pol := h.rho.pol }
  have hJ := DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass.rational_polarisation_form_of_cm om N n p f L ρb hn f0 hdv h.fd.1 rok hps
  have fam : FamSq Fp (p ^ f) L :=
    DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank.famSq_of_dworkParameterChoices cheb Fp Fl L ch h.pf h.np auxiliary_condition h.fd.1.fd h.k0 h.fd.1 h.om
  exact DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass.res2cX hi1 cheb N n u p f f l jp jl Jp Jl Fp Fl L c ρb Y hJ par h.l1 h.p2 (dvd_refl f) f0 auxiliary_condition fam
    hdv hps h.fd h.k0 h.om h.const_mem_plusField h.c0 rok h.np (fun e => absurd e ne) (fun e => absurd e ne)
    (fun e => absurd e ne) h.atl h.fY h.gY h.lY

theorem dwork_curve_step_of_chebotarev_disc (hi1 : DworkFamily.F.HilbertIrreducibilityGaloisForm₂) (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (geo : DworkFamily.DeterminantClassAllRanks.GeometricDetClassTrivialAnyRank) (disc : DworkFamily.ResidualMatchingAllRanks.FermatFibreSquareDiscriminant) : DworkFamily.FontaineMazurAllRanks.DworkCurveStep := by
  intro N n u p f a l _ _ jp jl Jp Jl Fp Fl L c ρb Y ch h auxiliary_condition plp _
  have hp : p.Prime := Fact.out
  have par := h.par
  have hn3 := par.n3
  have hn : 0 < n := by omega
  have f0 := ch.f0
  have hdv : n ∣ p ^ f - 1 :=
    dvd_pow_sub_one_of_lt_of_totient_dvd hp hn h.np (Dvd.dvd.trans ⟨2 * n * a, by ring⟩ ch.div2)
  obtain ⟨ρ₀, χ, a1, a2, a3, a4⟩ := h.rho.fix
  have hps : ∀ g ∈ Gal L, PSq (p ^ f) (ρb g) := fun g hg => by
    have e : (((χ g)⁻¹ : (kl p)ˣ) : kl p) • (ρb g).val = (ρ₀ g).val := by
      rw [a3 g hg, smul_smul, Units.inv_mul, one_smul]
    obtain ⟨b, hb, hb'⟩ := a4 g hg
    exact ⟨(χ g)⁻¹, by rw [e]; exact a2 g hg, b, hb, by rw [e]; exact hb'⟩
  have rok : ResidualRepHypothesesFq N n p (p ^ f) L ρb :=
    { hom := h.rho.hom, sm := h.rho.sm, fix := ⟨ρ₀, χ, a1, a2, a3⟩, irr := h.rho.irr, pol := h.rho.pol }
  have hJ := DworkFamily.ResidualMatchingAllRanks.FiniteFieldDeterminantClass.rational_polarisation_form_of_cm om N n p f L ρb hn f0 hdv h.fd.1 rok hps
  have fam : FamSq Fp (p ^ f) L :=
    DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank.famSq_of_dworkParameterChoices cheb Fp Fl L ch h.pf h.np auxiliary_condition h.fd.1.fd h.k0 h.fd.1 h.om
  have geo' : Even n → ∀ Xp : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val))) → ∀ g, Geo g → ∀ μ : (kl p)ˣ,
      C.Fix (p ^ f) ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)) →
      ∃ a : kl p, a ^ (p ^ f) = a ∧ a ^ n = ((μ : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val)).det := by
    intro _ Xp H g hg μ hμ
    have e : ∀ (g : DworkFamily.GK) (c : (kl p)ˣ), (c • (Xp⁻¹ * Fp.rhob g * Xp⁻¹⁻¹)).val =
        (c : kl p) • (Xp⁻¹.val * (Fp.rhob g).val * Xp.val) := fun g c => by
      rw [inv_inv]; rfl
    obtain ⟨b, hb, hb'⟩ := geo N n u p f jp Jp Fp Xp⁻¹ par h.pN ch.cop h.np f0 h.pf (fun _ => picardLefschetz_unipotent_transfer plp)
      (fun g hg => by
        obtain ⟨μ, hμ⟩ := H g hg
        exact ⟨μ, fun i j => by rw [e]; exact hμ i j⟩) g hg μ (fun i j => by rw [e]; exact hμ i j)
    exact ⟨b, hb, by rw [hb', e]⟩
  exact DworkFamily.ResidualMatchingAllRanks.DworkCurveStepClass.res2cX hi1 cheb N n u p f f l jp jl Jp Jl Fp Fl L c ρb Y hJ par h.l1 h.p2 (dvd_refl f) f0 auxiliary_condition fam
    hdv hps h.fd h.k0 h.om h.const_mem_plusField h.c0 rok h.np (fun _ => h.rho)
    (fun hev => disc N n u p f a jp Jp Fp L c ch hev h.fd h.k0 h.om h.const_mem_plusField h.c0) geo' h.atl h.fY h.gY h.lY

end DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily

end
end
