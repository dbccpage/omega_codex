import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.T
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers.ImaginaryQuadraticFields
variable {k K : Fld} [NumberField k] [NumberField K]
theorem prim_gal {N : ℕ} (p : Q.Prim k K N) : GalOver k K := let ⟨h, _, _, _, ξ, hξ, _⟩ := p; gal_ker h ξ hξ
theorem ex_P (w : AutomorphicTensorProduct.Pl K) : ∃ (P : Ideal Zb) (hP : P.IsMaximal), P.under (𝓞 K) = w.asIdeal :=
  ⟨(ptV K w).P, (ptV K w).max, (ptV K w).ov⟩
theorem fd_split (g : GalOver k K) {w : AutomorphicTensorProduct.Pl K} (sp : SplitIn g.1 (und g.1 w)) : fd g.1 w = 1 := by
  obtain ⟨P, hP, hw⟩ := ex_P w
  exact CMBaseChange.inertiaDeg_eq_one_of_decomposition_le g.1 P hP w hw ((CMBaseChange.splitIn_iff_decomposition_inf_le g g.1 P hP _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under hw)).1 sp)
theorem dec_le (g : GalOver k K) {D : ℕ} (hD : ∀ ψ : Gal k, (ψ : G) ^ D ∈ Gal K) {x : AutomorphicTensorProduct.Pl K} (hx : UnrIn g.1 (und g.1 x))
    (cop : (fQ x).Coprime D) {Q : Ideal Zb} (hQ : Q.IsMaximal) (eQ : Q.under (𝓞 K) = x.asIdeal) : Dec Q ⊓ Gal k ≤ Gal K := by
  haveI := hQ
  have uk : Q.under (𝓞 k) = (und g.1 x).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ
  have hIQ := (CMBaseChange.unramifiedIn_iff_inertia_inf_le g g.1 Q hQ _ uk).1 hx
  obtain ⟨φ₁, hφ₁⟩ := exists_frob k Q
  obtain ⟨φ₂, hφ₂⟩ := exists_frob K Q
  obtain ⟨ψ, eψ⟩ : ∃ ψ : Gal k, (ψ : G) = φ₁ := ⟨⟨φ₁, hφ₁.1⟩, rfl⟩
  subst eψ
  have qF := residueCard_eq_pow_inertiaDeg g.1 Q _ x uk eQ
  have hdeg : IsDeg k Q φ₂ ((fd g.1 x : ℤ) * 1) := isDeg_sub g.1 qF (frob_iff.1 hφ₂)
  have m1 := ((isDeg_iff hφ₁).1 hdeg)
  have hF : (ψ : G) ^ fd g.1 x ∈ Gal K := by
    have m2 := hIQ m1
    have e : (ψ : G) ^ fd g.1 x = φ₂ * (((ψ : G) ^ ((fd g.1 x : ℤ) * 1))⁻¹ * φ₂)⁻¹ := by
      rw [mul_one, zpow_natCast]; group
    rw [e]
    exact mul_mem hφ₂.1 (inv_mem m2)
  have e : fQ x = fd (rationals_le k) (und g.1 x) * fd g.1 x := BaseChangeAndInduction.fd_trans (rationals_le k) g.1 x
  rw [e] at cop
  exact cof_good g.1 ψ hφ₁ hIQ hF (hD ψ) (Nat.Coprime.coprime_mul_left cop) g
theorem split_ae {N : ℕ} (h : k ≤ K) (p : Q.Prim k K N) : ∀ᶠ w in cofinite, (fQ w).Coprime N → SplitIn h (und h w) := by
  have g := prim_gal p
  obtain ⟨-, -, A, _, ξ, hξ, hN⟩ := p
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (CMBaseChange.eventually_unramifiedIn h)] with x hx cop
  obtain ⟨Q, hQ, eQ⟩ := ex_P x
  refine (CMBaseChange.splitIn_iff_decomposition_inf_le g h Q hQ _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ)).2 (dec_le g (fun ψ => ?_) hx cop hQ eQ)
  have := (hξ (ψ ^ N)).1 (by rw [map_pow, (hN ψ).1])
  simpa using this
theorem auxiliarySolubleField_of (hG : SolubleTowers.GaloisCharactersWithGivenValues) (hT : SolubleTowers.TwF) : Q.AuxiliarySolubleField := by
  intro k K _ _ h N p w hU hS
  have gK := prim_gal p
  obtain ⟨-, N0, A, _, ξ, hξ, hN⟩ := p
  obtain ⟨P, hP, hw⟩ := ex_P w
  haveI := hP
  have hv : P.under (𝓞 k) = (und h w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  have hr : P.under (𝓞 Q0) = (und (rationals_le K) w).asIdeal := AutomorphicTensorProduct.under_eq_placeUnder_of_under hw
  obtain ⟨φ₀, hφ₀⟩ := exists_frob k P
  obtain ⟨φ, eφ⟩ : ∃ φ : Gal k, (φ : G) = φ₀ := ⟨⟨φ₀, hφ₀.1⟩, rfl⟩
  subst eφ
  have hI₀ : Ine P ⊓ Gal k ≤ Gal K := (CMBaseChange.unramifiedIn_iff_inertia_inf_le gK h P hP _ hv).1 hU
  obtain ⟨d, oe⟩ : ∃ d, orderOf (ξ φ) = d := ⟨_, rfl⟩
  have hd : d.Prime := by
    refine oe ▸ (hN φ).2.resolve_left fun e => hS ?_
    refine (CMBaseChange.splitIn_iff_decomposition_inf_le gK h P hP _ hv).2 fun g ⟨gD, gk⟩ => ?_
    obtain ⟨j, hj⟩ := dec_pow h φ hφ₀ hI₀ ⟨g, gk⟩ gD
    exact (hξ ⟨g, gk⟩).1 (by rw [hj _ ξ fun t ht => (hξ t).2 ht, e, one_pow])
  have dN : d ∣ N := oe ▸ orderOf_dvd_of_pow_eq_one (hN φ).1
  obtain ⟨f, f0, ef⟩ := exists_residueCard_eq_pow₃ (rationals_le k) P
  obtain ⟨a, f', hnd, hf⟩ := Nat.exists_eq_pow_mul_and_not_dvd f0.ne' d hd.ne_one
  obtain ⟨X, nX, χ, c, z, hS', trX, oz, hX, hc, hχ⟩ := chi_ex hG hT hd a (und (rationals_le K) w)
  obtain ⟨K', eK⟩ : ∃ K' : Fld, K' = K ⊔ X := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : Fld, M = k ⊔ X := ⟨_, rfl⟩
  have fK : FiniteDimensional ℚ K' := eK ▸ inferInstance
  have fM : FiniteDimensional ℚ M := eM ▸ inferInstance
  have nK := nf K'
  have nM := nf M
  have a' : K ≤ K' := eK ▸ le_sup_left
  have b' : M ≤ K' := by rw [eK, eM]; exact sup_le_sup_right h _
  have hkK : k ≤ K' := h.trans a'
  have GK : Gal K' = Gal K ⊓ Gal X := by rw [eK, Gal_sup]
  have GM : Gal M = Gal k ⊓ Gal X := by rw [eM, Gal_sup]
  obtain ⟨ch, hcv⟩ : ∃ ch : Gal k →* ℂˣ, ∀ g : Gal k, ch g = χ ⟨g, gal_q0 _⟩ :=
    ⟨χ.comp (Subgroup.inclusion (Gal_anti (rationals_le k))), fun g => rfl⟩
  have hch : ∀ g : Gal k, ch g = 1 ↔ (g : G) ∈ Gal X := fun g => by rw [hcv]; exact (hX _).symm
  have gK' : GalOver k K' := gal_ker hkK (ξ.prod ch) fun g => by
    rw [MonoidHom.prod_apply, Prod.mk_eq_one, hξ, hch, GK]; rfl
  have GMk : Gal M ≤ Gal k := GM ▸ inf_le_left
  have gM : GalOver M K' := ⟨b', fun g hg t ht => gK'.2 g (GMk hg) t ht⟩
  have hIX : ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w → Ine P ≤ Gal X := fun P hP e i hi => by
    have m : i ∈ LocalInertiaGroup Q0 P := ⟨hi, gal_q0 i⟩
    refine (hX ⟨i, gal_q0 i⟩).2 ?_
    rw [hχ P hP e ⟨i, gal_q0 i⟩ (localInertiaGroup_le_weilGroup m), (isDeg_zero.2 m).deg_eq, neg_zero, zpow_zero]
  have rP : (PolarisedDeformation.pt Q0 P hP).v = und (rationals_le K) w := IsDedekindDomain.HeightOneSpectrum.ext hr
  have hI : Ine P ⊓ Gal k ≤ Gal K' := by
    rw [GK]
    exact le_inf hI₀ (inf_le_left.trans (hIX P hP rP))
  have oa : orderOf (ch φ) = d := by
    have h1 : IsDeg Q0 P φ ((f : ℤ) * 1) := isDeg_sub (rationals_le k) ef (frob_iff.1 hφ₀)
    have h2 := hχ P hP rP ⟨φ, gal_q0 _⟩ (mem_weilGroup_iff_exists_isDeg.2 ⟨_, h1⟩)
    rw [h1.deg_eq, hf] at h2
    exact ord_d hd hnd oz ((hcv φ).trans h2)
  have Lc := loc_good hkK GK ξ ch hξ hch φ hφ₀ hI oe oa
  have d1 : Dec P ⊓ Gal K ≤ Gal K' := fun g ⟨gD, gk⟩ => by
    have gk' := Gal_anti h gk
    rw [GK]
    exact ⟨gk, (hch ⟨g, gk'⟩).1 ((Lc ⟨g, gk'⟩ gD).1 ((hξ ⟨g, gk'⟩).2 gk))⟩
  have d2 : Dec P ⊓ Gal M ≤ Gal K' := fun g ⟨gD, gm⟩ => by
    rw [GM] at gm
    rw [GK]
    exact ⟨(hξ ⟨g, gm.1⟩).1 ((Lc ⟨g, gm.1⟩ gD).2 ((hch ⟨g, gm.1⟩).2 gm.2)), gm.2⟩
  refine ⟨X, M, K', nM, nK, a', b', eM, eK, hS', hIX, ⟨placeUnderMaximalIdeal₃ K' P, ?_, ?_, ?_⟩, ?_⟩
  · exact CMBaseChange.und_eq_of_under_eq a' P w (placeUnderMaximalIdeal₃ K' P) hw rfl
  · exact CMBaseChange.inertiaDeg_eq_one_of_decomposition_le a' P hP _ rfl d1
  · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gM b' P hP _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under rfl)).2 d2
  · have ev : ∀ᶠ x in cofinite, UnrIn hkK (und hkK x) := BaseChangeAndInduction.eventually_placeUnder (CMBaseChange.eventually_unramifiedIn hkK)
    filter_upwards [ev] with x hx nd
    obtain ⟨Q, hQ, eQ⟩ := ex_P x
    haveI := hQ
    have hD : ∀ ψ : Gal k, (ψ : G) ^ (N * d ^ c) ∈ Gal K' := fun ψ => by
      rw [GK]
      refine ⟨?_, ?_⟩
      · have := (hξ (ψ ^ (N * d ^ c))).1 (by rw [map_pow, pow_mul, (hN ψ).1, one_pow])
        simpa using this
      · have := (hch (ψ ^ (N * d ^ c))).1 (by rw [map_pow, mul_comm, pow_mul, hcv, hc, one_pow])
        simpa using this
    have hDec := dec_le gK' hD hx (nd.mul_right ((nd.coprime_dvd_right dN).pow_right c)) hQ eQ
    refine ⟨?_, ?_, ?_⟩
    · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gK h Q hQ _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under (AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ))).2 (hDec.trans (Gal_anti a'))
    · exact CMBaseChange.inertiaDeg_eq_one_of_decomposition_le a' Q hQ x eQ ((inf_le_inf_left _ (Gal_anti h)).trans hDec)
    · exact (CMBaseChange.splitIn_iff_decomposition_inf_le gM b' Q hQ _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under eQ)).2 ((inf_le_inf_left _ GMk).trans hDec)
theorem auxiliarySolubleField_holds : Q.AuxiliarySolubleField := auxiliarySolubleField_of SolubleTowers.Sh.xG SolubleTowers.twF
end AdmissibleClasses.T
