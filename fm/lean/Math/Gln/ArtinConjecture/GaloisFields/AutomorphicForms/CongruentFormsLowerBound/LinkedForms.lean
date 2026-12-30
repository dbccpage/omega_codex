import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.Reciprocity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ResidueField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.WeilElementLift
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData Polynomial

namespace ArtinGaloisProofs.B3low

theorem prime_in_of_mem {P : Ideal Zb} (hP : P.IsPrime) {m : ℕ} (hm : m ≠ 0) (h : (m : Zb) ∈ P) :
    ∃ l ∈ m.primeFactors, (l : Zb) ∈ P := by
  have e : (m : Zb) = ∏ l ∈ m.primeFactors, (l : Zb) ^ (m.factorization l) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Nat.prod_factorization_eq_prod_primeFactors]; push_cast; rfl
  rw [e] at h
  obtain ⟨l, hl, hl'⟩ := (hP.prod_mem_iff).1 h
  exact ⟨l, hl, hP.mem_of_pow_mem _ hl'⟩

theorem linked_of (hRL : RecLoc) (hES : EllipticIsSupercuspidal) (hBA : UnramifiedSatakeCompatibility) (hSH : StepHodgeTateWeights) (hrec : RegularReciprocity.St.ReciprocityCompatibleEverywhere)
    (hcheb : CharactersWithLocalConditions.Chebotarev) (hbu : BreakUnit) {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) {κ : ℕ}
    (hκ : 0 < κ) [IsCMField d2.k] {Sf : Finset (RamanujanSelberg.Pl d2.k)} {f₀ : RamanujanSelberg.Form d2.k} {r₀ : Rep p f₀.n}
    (hB : Base d3 κ Sf f₀ r₀) {w₀ w₁ w₁' : RamanujanSelberg.Pl d2.k} (hw₀ : w₀.asIdeal = d3.v0.under (𝓞 d2.k))
    (hw₁ : w₁.asIdeal = d3.v1.under (𝓞 d2.k)) (hconj : UnitaryTraceFormula.IsConjugatePlace w₁ w₁') (φ : RamanujanSelberg.G d2.k p → ℂ)
    (hφ : RamanujanSelberg.IsCuspForm φ) (e : ℕ) (t : RamanujanSelberg.Pl d2.k → Multiset ℂ)
    (polarization_condition : ArtinGalois.Aut.Polarised (⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ : RamanujanSelberg.Form d2.k))
    (hstep : ArtinGalois.Aut.Step (κ : ℤ) (⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ : RamanujanSelberg.Form d2.k))
    (hel1 : ArtinGalois.FieldTowers.Elliptic e w₁ (⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ : RamanujanSelberg.Form d2.k))
    (hel1' : ArtinGalois.FieldTowers.Elliptic e w₁' (⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ : RamanujanSelberg.Form d2.k))
    (hsf : ∀ w ∈ Sf, ArtinGalois.Aut.IsSupercuspidalAt w φ)
    (hoff : ∀ w ∉ Sf, w ≠ w₁ → w ≠ w₁' → RamanujanSelberg.Sat w φ (t w) ∧ ∀ a₀, SatOf w f₀.φ a₀ →
        ((p : 𝓞 d2.k) ∉ w.asIdeal → ArtinGalois.FieldTowers.IsSplitPlace d2.k w → ∀ i, ‖d3.ι.symm ((t w).esymm i - a₀.esymm i)‖ < 1) ∧
        (w = w₀ → ∀ i ≤ p, ‖(p : Ql p) ^ (2 * (κ * i * (p - i) / 2)) *
          d3.ι.symm (((t w).map (·⁻¹)).esymm i - (a₀.map (·⁻¹)).esymm i)‖ < 1)) :
    ∃ r : Rep p p, Linked d2.k d2.k' d3.ι d3.b κ d3.residualCharpoly d3.v0 d3.v1
      (⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ : RamanujanSelberg.Form d2.k) r := by
  set f : RamanujanSelberg.Form d2.k := ⟨p, (Fact.out : p.Prime).pos, φ, hφ⟩ with hf
  have hp : p.Prime := Fact.out
  obtain ⟨hGaloisRepExistsAlmostEverywhere, hLG, hLGP, hLS⟩ := rec_parts hrec
  have hsph : ArtinGalois.Aut.Sph φ := polarization_condition.1
  have hra : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1) := regAlgTw_of (b := d3.b) d3.hb polarization_condition.2.1
  obtain ⟨ρ, hrep, hss, -, hatt⟩ := hGaloisRepExistsAlmostEverywhere p d2.k d3.ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph
  have hbel : ArtinGalois.Aut.Belongs d3.ι f ρ := belongs_of d3.ι hLG hLGP f hsph hra ρ hrep hss hatt
  have hpw₀ : (p : 𝓞 d2.k) ∈ w₀.asIdeal := by
    rw [hw₀, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact d3.o0.2
  have hpw₁ : (p : 𝓞 d2.k) ∈ w₁.asIdeal := by
    rw [hw₁, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact d3.o1.2
  have hpw₁' : (p : 𝓞 d2.k) ∈ w₁'.asIdeal := (natCast_mem_conj hconj p).1 hpw₁
  have hw₀S : w₀ ∉ Sf := fun h => hB.off w₀ h hpw₀
  have hw₀1 : w₀ ≠ w₁ := fun h => d3.ne (hw₀.symm.trans (h ▸ hw₁))
  have hw₀1' : w₀ ≠ w₁' := ne_conj d3 hw₀ hw₁ hconj
  have hsat0 := (hoff w₀ hw₀S hw₀1 hw₀1').1
  have hsc : ∀ v, v ∈ Sf ∨ v = w₁ ∨ v = w₁' → ArtinGalois.Aut.IsSupercuspidalAt v φ := by
    rintro v (hv | rfl | rfl)
    · exact hsf v hv
    · exact hES d2.k f e v hsph hel1
    · exact hES d2.k f e v hsph hel1'
  refine ⟨ρ, ⟨polarization_condition, d3.hb, hstep, hbel, ?red, ?nomon, ?unr0, ?break_iff_eq_one, ?sc1, ?sc2⟩⟩
  case nomon =>
    intro v
    apply (hRL d2.k p φ v hp.pos hφ hsph).1
    by_cases h : v ∈ Sf ∨ v = w₁ ∨ v = w₁'
    · exact Or.inr (hsc v h)
    · push Not at h
      exact Or.inl (unr_of_sat hsph hφ (hoff v h.1 h.2.1 h.2.2).1)
  case unr0 =>
    intro v hv
    obtain rfl : v = w₀ := place_ext₃ (hv.trans hw₀.symm)
    exact unr_of_sat hsph hφ hsat0
  case sc1 =>
    intro v hv
    obtain rfl : v = w₁ := place_ext₃ (hv.trans hw₁.symm)
    exact hsc v (Or.inr (Or.inl rfl))
  case sc2 =>
    obtain ⟨w, hw⟩ := hB.ne
    obtain ⟨Q, hQ, hQw⟩ := exists_max_over w
    refine ⟨Q, hQ, fun hpQ => hB.off w hw ?_, fun g hg x hx => ?_, fun v hv => ?_⟩
    · rw [← hQw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpQ
    · have h1 := hB.split w hw Q hQ hQw.symm ⟨hg.1, mem_gal_realSubfield_of_mem_gal d2 hg.2⟩
      exact ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 h1 x hx
    · obtain rfl : v = w := place_ext₃ (hv.trans hQw)
      exact hsf v hw
  case red =>
    let B : Finset ℕ := {2, d2.q1, p} ∪ Sf.biUnion (fun w => (Ideal.absNorm w.asIdeal).primeFactors)
    have hBp : ∀ l ∈ B, l.Prime := by
      intro l hl
      rcases Finset.mem_union.1 hl with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact Nat.prime_two
        · exact d2.prime.1
        · exact hp
      · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 h
        exact Nat.prime_of_mem_primeFactors hw
    have hr0 : IsRep d2.k r₀ := hB.bel.2.1
    have h2B : 2 ∈ B := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    have hqB : d2.q1 ∈ B := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hpB : p ∈ B := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
    refine red_of_cong (d2 := d2) (r := ρ) (r₀ := r₀) (Qc := d3.residualCharpoly) hcheb hrep hr0 hB.red B hBp h2B hqB ?_
    intro P φ' w hPm hPB hfrob hw hsplit i
    have hmemB : ∀ l ∈ B, (l : Zb) ∉ P := fun l hl => hPB l hl (hBp l hl)
    have hpP : (p : Zb) ∉ P := hmemB p hpB
    have hpw : (p : 𝓞 d2.k) ∉ w.asIdeal := by
      rw [hw, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hpP
    have hwS : w ∉ Sf := by
      intro hwS
      have hm : ((Ideal.absNorm w.asIdeal : ℕ) : Zb) ∈ P := by
        have h1 : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 d2.k) ∈ P.under (𝓞 d2.k) := by
          rw [← hw]; exact Ideal.absNorm_mem _
        rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h1; exact h1
      have hne : Ideal.absNorm w.asIdeal ≠ 0 := fun h0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
      obtain ⟨l, hl, hlP⟩ := prime_in_of_mem hPm.isPrime hne hm
      exact hmemB l (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, hwS, hl⟩)) hlP
    have hw1 : w ≠ w₁ := fun h => hpw (h ▸ hpw₁)
    have hw1' : w ≠ w₁' := fun h => hpw (h ▸ hpw₁')
    obtain ⟨hsatw, hcw⟩ := hoff w hwS hw1 hw1'
    obtain ⟨-, ψ, hψ, hψ0, a₀, ha₀⟩ := hB.unr w hwS
    have hsat₀ : SatOf w f₀.φ a₀ := ⟨ψ, hψ, hψ0, ha₀⟩
    have hcg := (hcw a₀ hsat₀).1 hpw hsplit
    obtain ⟨-, hm⟩ := (hBA p d2.k d3.ι f ρ P w (t w) hbel hPm hw (satOf_of_sat hsph hφ hsatw)).1 hpP
    obtain ⟨-, hm₀⟩ := (hBA p d2.k d3.ι f₀ r₀ P w a₀ hB.bel hPm hw hsat₀).1 hpP
    have e1 := hm φ' hfrob
    have e2 := hm₀ φ' hfrob
    rw [sub_self, heckePoly_zero] at e1 e2
    rw [e1, e2]
    apply cong_coeff d3.ι _ hcg i
    rw [hsatw.1, ha₀.1, hB.rank]
  case break_iff_eq_one =>
    intro j' hj'
    obtain ⟨γ, hγ, hdeg⟩ := exists_deg hLS (v := w₀) d3.o0.1 hw₀ d3.o0.2 d3.deg0 hj'
    obtain ⟨-, ψ, hψ, hψ0, a₀, ha₀⟩ := hB.unr w₀ hw₀S
    have hsat₀ : SatOf w₀ f₀.φ a₀ := ⟨ψ, hψ, hψ0, ha₀⟩
    obtain ⟨hc, rw, hwd, hcp⟩ :=
      (hBA p d2.k d3.ι f ρ d3.v0 w₀ (t w₀) hbel d3.o0.1 hw₀ (satOf_of_sat hsph hφ hsat0)).2 j' d3.o0.2 hj'
    obtain ⟨hc₀, rw₀, hwd₀, hcp₀⟩ := (hBA p d2.k d3.ι f₀ r₀ d3.v0 w₀ a₀ hB.bel d3.o0.1 hw₀ hsat₀).2 j' d3.o0.2 hj'
    have hst := hSH p d3.b κ d2.k d3.ι f ρ d3.hb polarization_condition hstep hbel
    have hst₀ := hSH p d3.b κ d2.k d3.ι f₀ r₀ (hB.rank.trans d3.hb) hB.pol hB.step hB.bel
    have hcong := ((hoff w₀ hw₀S hw₀1 hw₀1').2 a₀ hsat₀).2 rfl
    have hb1 : 1 ≤ d3.b := by have := d3.ge7; have := d3.hb; omega
    exact break_transfer_of_congruence hbu d3.hb hb1 hκ d3.hb (hB.rank.trans d3.hb) d3.ι _ _ _ γ hγ hdeg hc hc₀
      ((hst d3.v0 d3.o0 j' hj').2) ((hst₀ d3.v0 d3.o0 j' hj').2) rw rw₀ hwd hwd₀ (t w₀) a₀
      (hcp γ hγ 2 hdeg d3.deg0.symm) (hcp₀ γ hγ 2 hdeg d3.deg0.symm) (hB.baseBreakIffEqOne j' hj') hcong

end ArtinGaloisProofs.B3low
