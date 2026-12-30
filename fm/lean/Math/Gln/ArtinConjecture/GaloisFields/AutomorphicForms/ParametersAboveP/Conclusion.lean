import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.DescentStatement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescentLocalUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam.DescentLocalUnramified

theorem exists_place_notMem_of_prime (K : Fld) [NumberField K] (p : ℕ) (hp : p.Prime) :
    ∃ w : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ w.asIdeal := by
  obtain ⟨q, hq, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ p := by
    by_cases h2 : p = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, fun h => h2 h.symm⟩
  have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hqi.irreducible
  obtain ⟨Q, hQm, hQ⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(q : ℤ)}) (by
      intro x hx
      rw [RingHom.mem_ker, eq_intCast, Int.cast_eq_zero] at hx
      simp [hx])
  have hqQ : ((q : ℤ) : 𝓞 K) ∈ Q := by
    have : (q : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := hQ ▸ Ideal.subset_span rfl
    simpa using this
  have hne : Q ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mem_bot] at hqQ
    have : ((q : ℤ) : 𝓞 K) ≠ 0 := by exact_mod_cast hq.ne_zero
    exact this hqQ
  refine ⟨⟨Q, hQm.isPrime, hne⟩, ?_⟩
  intro hpQ
  have h1 : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
    rw [← hQ, Ideal.mem_comap]
    simpa using hpQ
  rw [Ideal.mem_span_singleton] at h1
  have h2 : q ∣ p := Int.natCast_dvd_natCast.mp h1
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h2)

theorem satAt_of_unr {K : Fld} [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ}
    (h : ArtinGalois.Aut.Unr w φ) : ArtinGalois.Aut.Sph φ ∧ ∃ a, SatAt w φ a := by
  obtain ⟨hs, ψ, hψ, hne, a, ha⟩ := h
  exact ⟨hs, a, ψ, hψ, hne, ha⟩

theorem natCast_mem_asIdeal_iff_of_over {A B : Fld} {w : RamanujanSelberg.Pl B} {v : RamanujanSelberg.Pl A} (h : PlaceLiesAbove w v) (p : ℕ) :
    (p : 𝓞 B) ∈ w.asIdeal ↔ (p : 𝓞 A) ∈ v.asIdeal := by
  obtain ⟨P, -, hw, hv⟩ := h
  rw [← hw, ← hv]
  simp only [Ideal.under, Ideal.mem_comap, map_natCast]

theorem p_mem_of_P {B : Base} (D : Datum B) (A : F0 D) {K1 : Fld} [NumberField K1] (v : RamanujanSelberg.Pl D.F) (hv : v ∈ D.P)
    {w : RamanujanSelberg.Pl K1} (hw : PlaceLiesAbove w v) : (B.p : 𝓞 K1) ∈ w.asIdeal := by
  rw [Datum.P, if_pos A.usesPlaceSet] at hv
  obtain ⟨wk, hwk, -, hvv⟩ := hv
  have h1 : (B.p : 𝓞 D.kF) ∈ wk.asIdeal := (natCast_mem_asIdeal_iff_of_over hvv B.p).2 D.hvv
  have h2 : (B.p : 𝓞 D.F) ∈ v.asIdeal := (natCast_mem_asIdeal_iff_of_over hwk B.p).1 h1
  exact (natCast_mem_asIdeal_iff_of_over hw B.p).2 h2

theorem join (hW : WeilDeligneUnramifiedSum) (hH : HkL) (hD : DescP2) (hC : CharP2) (q1 : ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP)
    (q2 : ArtinGalois.Fam.CuspidalInduction.PHk) (q3 : ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights) (q4 : ArtinGalois.Fam.CuspidalInduction.InducedFormUnramifiedAwayFromP) :
    ArtinGalois.Fam.DescentsToralLevelZero.DescentLocalPropertiesOfWeights := by
  unfold ArtinGalois.Fam.DescentsToralLevelZero.DescentLocalPropertiesOfWeights ArtinGalois.Fam.DescentsToralLevelZero.DescentLocalProperties
  intro hWt _ hIns hApi hF10 hdesc B D A η hAri hOK hS0p K1 _ h φ1 hDE
  obtain ⟨_, χ, hχ, hBel⟩ := hH q1 q2 hIns hF10 hWt B D A η hAri hOK hS0p
  have hLLC : LocalCorrespondence.LLC := hIns.llc
  have hpos : 0 < D.N := B.fp.out.pos
  have hCu : IsAlmostSphericalCuspForm φ1 := by
    refine ⟨hDE.1, ?_⟩
    obtain ⟨w0, hw0⟩ := exists_place_notMem_of_prime K1 B.p B.fp.out
    exact (satAt_of_unr (hDE.2.1 w0 hw0)).1
  have hSMO := hIns.smo K1 D.N φ1 hpos hCu
  have hTW := hIns.tw K1 D.N φ1 hCu
  have hDP := hD q1 q2 q3 q4 hIns hApi hF10 hdesc hWt B D A η hAri hOK hS0p ‹_› χ hχ hBel K1 h φ1 hDE
  have hCP := hC hIns hF10 hWt B D A η hAri hOK hS0p ‹_› χ hχ hBel
  have unr_p : ∀ w : RamanujanSelberg.Pl K1, (B.p : 𝓞 K1) ∈ w.asIdeal → (¬ (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w ∨ η = 1) →
      UnrAt w φ1 := by
    intro w hp hcase
    obtain ⟨a, ε, r, hL⟩ := hLLC.2.2.1
    obtain ⟨V, hV⟩ := (hSMO.1 a ε r hL w).1
    obtain ⟨φ', hφ'c, hDu⟩ := hTW.2.2.1
    have hV'ex : ∃ V', ((D.noR K1 h.1.1).AbP w → V' = V) ∧
        (¬ (D.noR K1 h.1.1).AbP w → LocalCorrespondence.WD.IsDual V V') := by
      by_cases hab : (D.noR K1 h.1.1).AbP w
      · exact ⟨V, fun _ => rfl, fun h' => absurd hab h'⟩
      · obtain ⟨V', _, hdual⟩ := (hTW.2.2.2.2.1 φ' hφ'c hDu).2 a ε r hL w V hV
        exact ⟨V', fun h' => absurd h' hab, fun _ => hdual⟩
    obtain ⟨V', hV'1, hV'2⟩ := hV'ex
    obtain ⟨U, w', e, P', hsum, hj, hsmall⟩ := (hDP a ε r hL w hp V hV).2 V' hV'1 hV'2
    have hUu : ∀ j, (U j).Unr := by
      intro j
      obtain ⟨hdeg, hfc, hpw, hpar, hres, _, hc0⟩ := hj j
      have hc := hCP a ε r hL (w' j) (P' j) hpw hpar K1 h w (e j) (U j) hdeg hfc hres
      rcases hcase with hn | h1
      · exact hc.1 (fun hs => hn ((hsmall j).1 hs).2) hc0
      · exact hc.2.1 h1
    have hV'u : V'.Unr := ((hW hLLC _ _ V').1).2 ⟨U, hsum, hUu⟩
    have hVu : V.Unr := by
      by_cases hab : (D.noR K1 h.1.1).AbP w
      · rw [← hV'1 hab]; exact hV'u
      · exact (hW hLLC _ _ V).2.1 V' (hV'2 hab) hV'u
    obtain ⟨a0, ha0⟩ := (hW hLLC _ _ V).2.2 hVu
    exact ⟨a0, ((hSMO.1 a ε r hL w).2.2 V a0 hV).2 ⟨hVu, ha0⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    by_cases hp : (B.p : 𝓞 K1) ∈ w.asIdeal
    · intro a ε r hL V hV
      exact (hDP a ε r hL w hp V hV).1
    · intro a ε r hL V hV
      obtain ⟨_, a0, ha0⟩ := satAt_of_unr (hDE.2.1 w hp)
      have hVu : V.Unr := (((hSMO.1 a ε r hL w).2.2 V a0 hV).1 ha0).1
      obtain ⟨U, hU, _⟩ := ((hW hLLC _ _ V).1).1 hVu
      exact ⟨U, hU⟩
  · intro w hn
    by_cases hp : (B.p : 𝓞 K1) ∈ w.asIdeal
    · exact unr_p w hp (Or.inl hn)
    · exact (satAt_of_unr (hDE.2.1 w hp)).2
  · intro h1 w
    by_cases hp : (B.p : 𝓞 K1) ∈ w.asIdeal
    · exact unr_p w hp (Or.inr h1)
    · exact (satAt_of_unr (hDE.2.1 w hp)).2
  · intro j χa hj hμ v w hOv
    have hp : (B.p : 𝓞 K1) ∈ w.asIdeal := p_mem_of_P D A v.1 v.2 hOv
    intro a ε r hL V V' hV hAb hnAb
    obtain ⟨U, w', e, P', hsum, hjj, hsmall⟩ := (hDP a ε r hL w hp V hV).2 V' hAb hnAb
    have hIn : (D.noR K1 h.1.1).LiesAbovePlaceSet₂ D.P w := ⟨v.1, v.2, hOv⟩
    have hsl : Small A (w' (lastIndex₂ D)) := (hsmall _).2 ⟨rfl, hIn⟩
    obtain ⟨hdeg, hfc, hpw, hpar, hres, hov, _⟩ := hjj (lastIndex₂ D)
    have hc := hCP a ε r hL (w' (lastIndex₂ D)) (P' _) hpw hpar K1 h w (e _) (U _) hdeg hfc hres
    obtain ⟨hneb, hval⟩ := hc.2.2 hsl j χa hj hμ v hOv (hov v.1 hOv)
    refine ⟨U, hsum, ?_, hneb, hval⟩
    intro i hi
    obtain ⟨hdeg', hfc', hpw', hpar', hres', _, hc0'⟩ := hjj i
    exact (hCP a ε r hL (w' i) (P' i) hpw' hpar' K1 h w (e i) (U i) hdeg' hfc' hres').1
      (fun hs => hi ((hsmall i).1 hs).1) hc0'
end ArtinGaloisProofs.DescentLocalUnramified
