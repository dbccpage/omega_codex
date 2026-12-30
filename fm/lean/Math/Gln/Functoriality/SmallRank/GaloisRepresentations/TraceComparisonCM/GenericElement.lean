import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.GenericElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence LocalGlobalTorsion.GenericElementSelection

noncomputable section
namespace DerivedPatching.W.ChebotarevSecondField
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem cheb_w {F : Fld} [NumberField F] {N M : Fld} (fdN : FiniteDimensional ℚ N) (hNF : Gal N ≤ Gal F) (hNM : Gal N ≤ Gal M)
    (hn : ∀ x, ∀ h ∈ Gal N, x * h * x⁻¹ ∈ Gal N) {g : G} (hg : AllConjugatesMem (Gal F) g) (hgM : AllConjugatesMem (Gal M) g) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) :
    ∃ q : ℕ, q.Prime ∧ q ∉ B ∧ ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Dec P ≤ Gal F ∧ Dec P ≤ Gal M ∧ GaloisComparison.qq F P = q ∧
      ∃ x φ, IsFrob F P φ ∧ (x * g * x⁻¹)⁻¹ * φ⁻¹ ∈ Gal N := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have : NumberField (⊥ : Fld) := nf ⊥
  obtain ⟨P₁, hP₁, hPB, hIne, φ₁, hφ₁, hφg⟩ := hc ⊥ N fdN ⟨bot_le, fun x _ h hh => hn x h hh⟩ g⁻¹ (bot_mem _) B hB
  have := hP₁
  obtain ⟨q, hq, hqP⟩ := exists_prime_under P₁
  have hφc : ∀ K : Fld, Gal N ≤ Gal K → AllConjugatesMem (Gal K) g → AllConjugatesMem (Gal K) φ₁ := fun K hK hgK x => by
    have := mul_mem (inv_mem (hgK x)) (hK (hn x _ (inv_mem hφg)))
    rwa [show (x * g * x⁻¹)⁻¹ * (x * (φ₁⁻¹ * g⁻¹)⁻¹ * x⁻¹) = x * φ₁ * x⁻¹ by group] at this
  refine ⟨q, hq, fun h => hPB q h hqP, fun P hP hqP' => ?_⟩
  obtain ⟨x, rfl⟩ := same_bot hq hP₁ hP hqP hqP'
  obtain ⟨h1, h2⟩ := DworkFamily.M.MonodromyResidueSums.frob_down F _ hP _ (hφc F hNF hg x) (WeilDeligneTheory.IsFrob.conj hφ₁ (bot_mem x))
  have hdec : ∀ K : Fld, Gal N ≤ Gal K → AllConjugatesMem (Gal K) g → Dec (x • P₁) ≤ Gal K := fun K hK hgK d hd => by
    obtain ⟨j, i, hi, n, hnn, e⟩ := CharactersWithLocalConditions.cyc N bot_le hφ₁ (bot_mem _) (mem_Dec_smul.1 hd)
    have ed : d = (x * φ₁ ^ j * x⁻¹) * (x * (i * n) * x⁻¹) := by
      have : d = x * (x⁻¹ * d * x) * x⁻¹ := by group
      rw [this, e]; group
    rw [ed]
    exact mul_mem ((hφc K hK hgK).pow j x) (hK (hn x _ (mul_mem (hIne hi) hnn)))
  refine ⟨hdec F hNF hg, hdec M hNM hgM, ?_, x, _, h2, ?_⟩
  · obtain ⟨f, -, ef⟩ := AutomorphyLiftingStatement.card_pow (k := F) inferInstance hP hq hqP'
    exact ((Nat.Prime.pow_eq_iff h1).1 ef.symm).1.symm
  · have := hn (x * g⁻¹) _ hφg
    rwa [show x * g⁻¹ * (φ₁⁻¹ * g⁻¹) * (x * g⁻¹)⁻¹ = (x * g * x⁻¹)⁻¹ * (x * φ₁ * x⁻¹)⁻¹ by group] at this

theorem conjPlace_ne_of_decomposition_le₃ {w : Pl F} {P : Ideal Zb} {s : G} (o : TameTaylorWilesSystems.Ov w P) (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F)
    (hD : Dec P ≤ Gal F) : cP (E := F) w ≠ w := fun e => by
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  rw [e] at o'
  obtain ⟨h, hh, eh⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o o'
  have hd : h⁻¹ * s ∈ Dec P := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, eh, inv_smul_smul])
  exact hs' (by simpa using mul_mem hh (hD hd))

theorem near_w (S : Finset (Pl F)) {N M : Fld} (fdN : FiniteDimensional ℚ N) (hNM : Gal N ≤ Gal M) (hMF : Gal M ≤ Gal F)
    (hn : ∀ x, ∀ h ∈ Gal N, x * h * x⁻¹ ∈ Gal N) {h s : G} (hM : h ∈ Gal M) (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) :
    ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP (E := F) w ≠ w ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob F P φ ∧ Dec P ≤ Gal M ∧
      h⁻¹ * φ⁻¹ ∈ Gal N := by
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have : NumberField (⊥ : Fld) := nf ⊥
  choose pf pf1 pf2 using exists_prime_mem_asIdeal₃ (F := F)
  obtain ⟨P, hP, hPB, hIne, φ, hφ, hφg⟩ := hc ⊥ N fdN ⟨bot_le, fun x _ h hh => hn x h hh⟩ h⁻¹ (bot_mem _) (S.image pf)
    fun p hp => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hp
      exact pf1 v
  have := hP
  obtain ⟨q, hq, hqP⟩ := exists_prime_under P
  have hφM : φ ∈ Gal M := by
    have := mul_mem (inv_mem hM) (hNM (inv_mem hφg))
    rwa [show h⁻¹ * (φ⁻¹ * h⁻¹)⁻¹ = φ by group] at this
  have hD : Dec P ≤ Gal M := fun d hd => by
    obtain ⟨j, i, hi, n, hnn, rfl⟩ := CharactersWithLocalConditions.cyc N bot_le hφ (bot_mem _) hd
    exact mul_mem (mul_mem (pow_mem hφM j) (hNM (hIne hi))) (hNM hnn)
  have o := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (K := F) hP
  refine ⟨_, P, φ, fun hw => ?_, conjPlace_ne_of_decomposition_le₃ o hs hs' (hD.trans hMF), o, (DworkFamily.M.MonodromyResidueSums.frob_down F _ hP _ (hMF hφM) hφ).2, hD, ?_⟩
  · have e : pf (PolarisedDeformation.pt F P hP).v = q := by
      by_contra ne
      exact false_of_distinct_primes_mem (PolarisedDeformation.pt F P hP).v.isPrime.ne_top (pf1 _) hq ne (pf2 _) (o.2 ▸ (nat_mem_under F P q).2 hqP)
    exact hPB q (Finset.mem_image.2 ⟨_, hw, e⟩) hqP
  · have := hn h⁻¹ _ hφg
    rwa [show h⁻¹ * (φ⁻¹ * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * φ⁻¹ by group] at this

theorem frob_w {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} {N₁ N₂ : Fld} (hP : WeightZeroPiece ι ρb c w₀ X N₁ N₂) (hb : Base c X θ R) {Θ : G → c.T.Rˣ}
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {w : Pl F} {P : Ideal Zb} {φ : G} (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ)
    (hT : w ∉ D.B ∪ X ∪ R) (hne : cP (E := F) w ≠ w) (hl1 : Dec P ≤ Gal N₁) (hl2 : Dec (s • P) ≤ Gal N₁) :
    c.eta θ w (D.ϖ w) = Θ φ⁻¹ ∧ c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) = Θ (s * φ⁻¹ * s⁻¹) ∧
      Rsd c.T (c.ev (D.t w)) (ρb φ⁻¹).val.trace ∧
      Rsd c.T (c.ev (D.t (cP (E := F) w))) (ρb (s * φ⁻¹ * s⁻¹)).val.trace := by
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  have hcj := RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_iff hcm hs hs'
  simp only [Finset.mem_union, not_or] at hT
  obtain ⟨⟨b1, b2⟩, b3⟩ := hT
  have cB : cP (E := F) w ∉ D.B := fun e => b1 (by simpa [conjPlace_conjPlace₇] using hP.ok.cj.1 _ e)
  have cX : cP (E := F) w ∉ X := fun e => b2 (by simpa [conjPlace_conjPlace₇] using hP.xc _ e)
  have cR : cP (E := F) w ∉ R := fun e => b3 (by simpa [conjPlace_conjPlace₇] using (hb.cj _ e).1)
  have sub := hP.ok.sub.2.2
  have o' : TameTaylorWilesSystems.Ov (cP (E := F) w) (s • P) := by
    have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hs'
    rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this
  have f' : IsFrob F (s • P) (s * φ * s⁻¹) := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd hcj o.1 hφ
  have ei : (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ := by group
  refine ⟨?_, ?_, hP.residueDatum w b1 hne P φ o hφ (Or.inl hl1), ?_⟩
  · rw [← twistedRayClassChar_loc]
    exact eta_frob _ fd t1 o hφ (twistedRayClassChar_unramified (hP.unr w b2 fun e => b1 (sub e)) (hb.unr w b3)) _ (hP.ok.unif w)
  · rw [← twistedRayClassChar_loc, ← ei]
    exact eta_frob _ fd t1 o' f' (twistedRayClassChar_unramified (hP.unr _ cX fun e => cB (sub e)) (hb.unr _ cR)) _ (hP.ok.unif _)
  · rw [← ei]
    exact hP.residueDatum _ cB (by rw [conjPlace_conjPlace₇]; exact hne.symm) _ _ o' f' (Or.inl hl2)

theorem exists_sel_normalCore_inf_Gal {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} {N₁ N₂ : Fld} (hP : WeightZeroPiece ι ρb c w₀ X N₁ N₂) (hb : Base c X θ R) (htw : TwistWithUnramifiedPrime N₁ ρb X θ R) {Θ : G → c.T.Rˣ}
    (a1 : IsHom (Gal F) Θ)
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) :
    ∃ τ, GenericElementHypotheses (Gal F) (ResidualCyclotomicKernel E hP.res.ovr.1 ⊓ Gal N₁).normalCore (fB c.T Θ) s τ := by
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨r, q₀, hr, hrl, hr53, hq, hqR, hI, hU, u, hu, h53⟩ := htw
  have hrw₀ : (r : 𝓞 F) ∈ q₀.asIdeal := by
    have := Ideal.absNorm_mem q₀.asIdeal
    rwa [show Ideal.absNorm q₀.asIdeal = r from hq] at this
  obtain ⟨P₀, hP₀, e₀⟩ := WeilDeligneTheory.exists_over F q₀
  have o₀ : TameTaylorWilesSystems.Ov q₀ P₀ := ⟨hP₀, e₀⟩
  have hrP₀ : (r : Zb) ∈ P₀ := (nat_mem_under F P₀ r).1 (e₀ ▸ hrw₀)
  have hD : Dec P₀ ≤ Gal F := dec_le hP₀ hr hrP₀ (hI P₀ hP₀ hrP₀).1 ((TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ o₀).trans hq)
  have hu0 : u ≠ 0 := fun e => by rw [e, map_zero] at hu; exact zero_ne_one hu
  obtain ⟨τ, hτl, hτu, hτI, -⟩ := (TameTaylorWilesSystems.T.rc F q₀ P₀ o₀).2.1 (Units.mk0 u hu0)
  have hτI' : τ ∈ Ine P₀ := hτI hu
  have hψ : ∀ w : Pl F, (r : 𝓞 F) ∈ w.asIdeal → c.ψ.Unr w := fun w hw => hP.unr w (hU w hw).1 fun hl =>
    false_of_distinct_primes_mem w.isPrime.ne_top hr (Fact.out : l.Prime) hrl hw hl
  have hconj : ∀ b, b * τ * b⁻¹ ∈ Ine (b • P₀) := fun b => mem_Ine_smul.2 (by
    simpa [mul_assoc] using hτI')
  refine ⟨τ, ⟨fun a ha b hb => ?_, inferInstance, fun g hg => (Subgroup.normalCore_le _ hg).1.1,
    fun a ha => RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_mem hcm hs hs' ha, hcm.two s hs s hs hs' hs', hs', ?_, fun y hy => ?_, fun k hk hk' e => ?_⟩⟩
  · simp [fB, a1 a ha b hb]
  · change ∀ b : G, b * τ * b⁻¹ ∈ _
    intro b
    have hm := WeilDeligneTheory.max_smul b hP₀
    have hrP := nat_smul_mem hrP₀ b
    have hl : (l : Zb) ∉ b • P₀ := fun h => false_of_distinct_primes_mem hm.ne_top hr (Fact.out : l.Prime) hrl hrP h
    have hg := (hI _ hm hrP).1 (hconj b)
    refine Subgroup.mem_inf.2 ⟨⟨hg, (hI _ hm hrP).2.2 _ (hconj b), ?_⟩, (hI _ hm hrP).2.1 (hconj b)⟩
    have : PolarisedDeformation.integralCyclotomicChar E (b * τ * b⁻¹) = 1 := Subtype.ext (PolarisedDeformation.quotientKrullDim.cyclotomic_eq_one_on_inertia (K := F) hm hl ⟨hconj b, hg⟩)
    rw [this, map_one]
  · have hm := WeilDeligneTheory.max_smul y hP₀
    have hrP := nat_smul_mem hrP₀ y
    have o := TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ (K := F) hm
    have hrw : (r : 𝓞 F) ∈ (PolarisedDeformation.pt F (y • P₀) hm).v.asIdeal := by
      rw [← o.2]; exact (nat_mem_under F _ r).2 hrP
    have hw : (PolarisedDeformation.pt F (y • P₀) hm).v ≠ q₀ := fun e => by
      have o2 : TameTaylorWilesSystems.Ov q₀ (y • P₀) := e ▸ o
      obtain ⟨g, hg, eg⟩ := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver o₀ o2
      have hd : g⁻¹ * y ∈ Dec P₀ := MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, eg, inv_smul_smul])
      exact hy (by simpa using mul_mem hg (hD hd))
    have e1 := eq_one_of_mem_inertia_of_unramified (twistedRayClassChar c θ) t1 o (twistedRayClassChar_unramified (hψ _ hrw) ((hU _ hrw).2 hw))
      (g := y * τ * y⁻¹) ⟨hconj y, (hI _ hm hrP).1 (hconj y)⟩
    simp [fB, e1]
  · have hv : Θ τ = (twistedRayClassChar c θ).loc q₀ u := by
      have := t1 q₀ P₀ τ o₀ hτl (by rw [hτu]; exact hu0)
      rwa [hτu] at this
    have hv2 : Θ τ = Units.map (algebraMap (OE E') c.T.R).toMonoidHom (θ.loc q₀ u) := by
      rw [hv, twistedRayClassChar_loc, Pc.eta, hψ q₀ hrw₀ u hu, one_mul]
    have hv3 : ((fB c.T Θ τ : (kl l)ˣ) : kl l) = rs E' (θ.loc q₀ u : OE E') := by
      simp [fB, hv2, LocalLiftingRing.A.residueMap_algebraMap₃]
    obtain ⟨n, hn, hθ⟩ := hb.ord
    have z1 : θ.loc q₀ u ^ k = 1 := by
      refine Units.ext (root_one hn ?_ ?_)
      · have : θ.loc q₀ u ^ n = 1 := by
          unfold RC.loc
          rw [dif_neg hu0]
          exact hθ _
        rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, this, one_pow, Units.val_one]
      · have := congrArg (Units.val) e
        rw [Units.val_pow_eq_pow_val, hv3, ← map_pow, Units.val_one] at this
        simpa using this
    have := Nat.le_of_dvd hk (h53 k z1)
    omega

end DerivedPatching.W.ChebotarevSecondField
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion LocalGlobalTorsion.AdmissibleCharacterExistence LocalGlobalTorsion.GenericElementSelection

noncomputable section
namespace DerivedPatching.W.ChebotarevSecondField
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

theorem gen_w {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)} {θ : RC F (OE E')}
    {R : Finset (Pl F)} {N₁ N₂ : Fld} (hP : WeightZeroPiece ι ρb c w₀ X N₁ N₂) (hb : Base c X θ R) {Θ : G → c.T.Rˣ}
    (t1 : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc F P → TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = (twistedRayClassChar c θ).loc w (TameTaylorWilesSystems.rc w P g)) {s : G}
    (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {σ g x φ : G} {N N₄ N₃ : Fld} {w : Pl F} {P : Ideal Zb} {q : ℕ}
    (hσ : ∀ x : G, x * σ * x⁻¹ ∈ Gal F) (he : eF E σ ^ 12 ≠ 1)
    (hgen : ∀ (x s : G) (α β α' β' : kl l), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
      (ρb (x * σ * x⁻¹)).val.charpoly = (Polynomial.X - C α) * (Polynomial.X - C β) →
      (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (Polynomial.X - C α') * (Polynomial.X - C β') → α ≠ eF E σ * β ∧
        α * α' ≠ eF E σ ^ 2 * (β * β') ∧ α * α' ≠ eF E σ ^ 4 * (β * β'))
    (hgK : ∀ y, y * (σ⁻¹ * g) * y⁻¹ ∈ ResidualCyclotomicKernel E hP.res.ovr.1)
    (hgv : val (fB c.T Θ) s g x ∉ Bd ρb (eF E σ)⁻¹ s σ x) (hu : (x * g * x⁻¹)⁻¹ * φ⁻¹ ∈ Gal N)
    (hn : ∀ x, ∀ h ∈ Gal N, x * h * x⁻¹ ∈ Gal N) (hN1 : Gal N ≤ Gal N₄) (hN3 : Gal N ≤ Gal N₃)
    (hNc : Gal N ≤ Gal (AutomorphyLiftingStatement.cyc l)) (l1 : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₄ → Θ (g * u) = Θ g)
    (l3 : ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb u = 1) (o : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) (hT : w ∉ D.B ∪ X ∪ R)
    (hne : cP (E := F) w ≠ w) (hq : GaloisComparison.qq F P = q) (hqw : qw w = q) (hl : (l : Zb) ∉ P)
    (hl1 : Dec P ≤ Gal N₁) (hl2 : Dec (s • P) ≤ Gal N₁) :
    ∃ α : Fin 4 → kl l, IsGenericQuadruple (q : kl l) α ∧
      ∀ i, Rsd c.T ((c.P4 θ w).coeff i) ((∏ j, (Polynomial.X - C (α j))).coeff i) := by
  have hcm := hP.res.bs.2.2
  have hsH : ∀ a ∈ Gal F, s * a * s⁻¹ ∈ Gal F := fun a ha => RankTwoModularityLifting.FiniteOrderCharacterChoice.conj_mem hcm hs hs' ha
  have hom := hP.res.ovr.1
  obtain ⟨E1, E2, R1, R2⟩ := frob_w hP hb t1 hs hs' o hφ hT hne hl1 hl2
  have hm := hgK x
  have hm' : s * (x * (σ⁻¹ * g) * x⁻¹) * s⁻¹ ∈ ResidualCyclotomicKernel E hP.res.ovr.1 := gp3 s x (σ⁻¹ * g) ▸ hgK (s * x)
  have hG := gp4 x σ g
  have hY := hσ x
  have hG₀ : x * g * x⁻¹ ∈ Gal F := hG ▸ mul_mem hY hm.1
  have hφi : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hsY := hsH _ hY
  have hsG := hsH _ hG₀
  have hsφ := hsH _ hφi
  have hu' : (s * (x * g * x⁻¹) * s⁻¹)⁻¹ * (s * φ⁻¹ * s⁻¹) ∈ Gal N := gp5 s _ _ ▸ hn s _ hu
  have T1 : Θ φ⁻¹ = Θ (x * g * x⁻¹) := lc_eq l1 hG₀ hφi (hN1 hu)
  have T2 : Θ (s * φ⁻¹ * s⁻¹) = Θ (s * (x * g * x⁻¹) * s⁻¹) := lc_eq l1 hsG hsφ (hN1 hu')
  have l3' : ∀ g ∈ Gal F, ∀ u ∈ Gal F, u ∈ Gal N₃ → ρb (g * u) = ρb g := fun g hg u hu hN => by
    rw [hom g hg u hu, l3 u hu hN, mul_one]
  have P1 : ρb φ⁻¹ = ρb (x * σ * x⁻¹) := (lc_eq l3' hG₀ hφi (hN3 hu)).trans (by
    rw [hG, hom _ hY _ hm.1, hm.2.1, mul_one])
  have P2 : ρb (s * φ⁻¹ * s⁻¹) = ρb (s * (x * σ * x⁻¹) * s⁻¹) := (lc_eq l3' hsG hsφ (hN3 hu')).trans (by
    rw [hG, gp7, hom _ hsY _ hm'.1, hm'.2.1, mul_one])
  have q1 : eF E φ⁻¹ = eF E σ := by
    rw [gp8 (x * g * x⁻¹) φ⁻¹, eF_map_mul, eF_eq_one_of_mem_gal_cyc (hNc hu), mul_one, hG, eF_map_mul, eF_conj_eq]
    exact (congrArg _ hm.2.2).trans (mul_one _)
  have q2 : eF E (s * φ⁻¹ * s⁻¹) = eF E σ := (eF_conj_eq _ _).trans q1
  have hqe : (q : kl l) * eF E σ = 1 := by
    rw [← hq, ← eF_eq_qq_of_isFrob o.1 hl hφ, ← q1, ← eF_map_mul, mul_inv_cancel, auxCharacter_one]
  have d1 : eF E σ * (ρb φ⁻¹).val.det = 1 := q1 ▸ hP.res.det φ⁻¹ hφi
  have d2 : eF E σ * (ρb (s * φ⁻¹ * s⁻¹)).val.det = 1 := q2 ▸ hP.res.det _ hsφ
  have einv : (q : kl l) = (eF E σ)⁻¹ := eq_inv_of_mul_eq_one_left hqe
  have hu0 : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) ≠ 0 := (Units.map (LocalLiftingRing.A.rr c.T).toMonoidHom (c.eta θ w (D.ϖ w))).ne_zero
  have huv : LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) *
      LocalLiftingRing.A.rr c.T ((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ev : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) * LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) =
      ((val (fB c.T Θ) s g x : (kl l)ˣ) : kl l) := by
    simp only [val, fB, Units.val_mul, Units.coe_map, E1, E2, T1, T2]
    rfl
  have hbad : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) : c.T.Rˣ) * LocalLiftingRing.A.rr c.T (c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) : c.T.Rˣ) ∉
      bad (ρb φ⁻¹).val.charpoly (ρb (s * φ⁻¹ * s⁻¹)).val.charpoly (q : kl l) := by
    have h := hgv
    unfold Bd at h
    rw [Finset.mem_preimage] at h
    rw [ev, P1, P2, einv]
    exact h
  obtain ⟨a, b, a', b', t₁, t₂, hab, hab', gn⟩ := gen_place (e := eF E σ) (q := (q : kl l)) he hqe
    (by linear_combination (q : kl l) * d1 - (ρb φ⁻¹).val.det * hqe)
    (by linear_combination (q : kl l) * d2 - (ρb (s * φ⁻¹ * s⁻¹)).val.det * hqe)
    (fun a b a' b' c1 c2 => hgen x s a b a' b' hs hs' (by rw [← P1]; exact c1) (by rw [← P2]; exact c2))
    (fun a b a' b' c1 c2 => (hgen (s * x) s a' b' a b hs hs' (by rw [gp1 s x σ, ← P2]; exact c2)
      (by rw [gp1 s x σ, gp6, charpoly_conj_eq₂ hom (hcm.two s hs s hs hs' hs') hY, ← P1]; exact c1)).1)
    hu0 huv hbad
  exact ⟨_, gn, fun i => p4_res c θ w (t₁ ▸ R1) (t₂ ▸ R2) rfl rfl (congrArg _ hqw) hab hab' i⟩

end DerivedPatching.W.ChebotarevSecondField

open DerivedPatching.W.ChebotarevSecondField in
theorem DerivedPatching.W.generic_element_exists_weight_zero : DerivedPatching.W.GenExW := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R N₁ N₂ hP hb htw Bs
  have hcm := hP.res.bs.2.2
  have fd : FiniteDimensional ℚ F := hcm.fd
  obtain ⟨s, hs, hs'⟩ : ∃ s, s ∈ Gal (PolarisedDeformation.kp F) ∧ s ∉ Gal F := by
    obtain ⟨c₀, hc₀⟩ := PolarisedDeformation.mh1.exists_conj
    exact ⟨c₀, PolarisedDeformation.kb.conj_mem hc₀, hcm.cx c₀ hc₀⟩
  obtain ⟨Θ, a1, ⟨N₄, f1, l1⟩, t1⟩ := LocalGlobalTorsion.T.cft_holds F c.T.R (twistedRayClassChar c θ) hP.fin
  have hom := hP.res.ovr.1
  obtain ⟨N₃, f3, l3⟩ := hP.res.ovr.2.1
  obtain ⟨σ, hσ, he, hgen⟩ := hP.two.gen
  have hσF : ∀ x : G, x * σ * x⁻¹ ∈ Gal F := fun x => Gal_anti hP.two.n1.2.1 (hσ x)
  obtain ⟨τ, hsel⟩ := exists_sel_normalCore_inf_Gal hP hb htw a1 t1 hs hs'
  obtain ⟨A, hA⟩ := ex_cover (isOpen_Gal F)
  obtain ⟨g, hgK, hgv⟩ := hsel.choose (σ := σ) hσF (Bd ρb (eF E σ)⁻¹ s σ) (bd_card ρb _ s σ)
    (fun a ha x => bd_left hom hσF hsel.sH _ ha x) A hA
  have hgc : AllConjugatesMem (Gal F) g := by
    have := AllConjugatesMem.mul (H := Gal F) hσF (hsel.cn hgK)
    rwa [mul_inv_cancel_left] at this
  have hgM : AllConjugatesMem (Gal N₁) g := by
    have := AllConjugatesMem.mul (H := Gal N₁) hσ fun y => (Subgroup.mem_inf.1 (hgK y)).2
    rwa [mul_inv_cancel_left] at this
  have := f1
  have := f3
  have := hP.two.n1.1
  have := fd_cyc (n := l) (Fact.out : l.Prime).pos
  obtain ⟨N, fdN, hle, hnorm⟩ := exists_normal (F ⊔ N₄ ⊔ N₃ ⊔ AutomorphyLiftingStatement.cyc l ⊔ N₁)
  have hNF : Gal N ≤ Gal F :=
    Gal_anti (le_trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))) hle)
  have hN4 : Gal N ≤ Gal N₄ := Gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))) hle)
  have hN3 : Gal N ≤ Gal N₃ := Gal_anti (le_trans (le_sup_right.trans (le_sup_left.trans le_sup_left)) hle)
  have hNc : Gal N ≤ Gal (AutomorphyLiftingStatement.cyc l) := Gal_anti (le_trans (le_sup_right.trans le_sup_left) hle)
  have hNM : Gal N ≤ Gal N₁ := Gal_anti (le_trans le_sup_right hle)
  choose pf pf1 pf2 using exists_prime_mem_asIdeal₃ (F := F)
  obtain ⟨q, hq, hqB, hall⟩ := cheb_w fdN hNF hNM hnorm hgc hgM (Bs.filter Nat.Prime ∪ {l} ∪ (D.B ∪ X ∪ R).image pf) (fun p hp => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image] at hp
    rcases hp with (h | rfl) | ⟨v, -, rfl⟩
    · exact h.2
    · exact Fact.out
    · exact pf1 v)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, not_or, not_and] at hqB
  obtain ⟨⟨hq1, hql⟩, hq3⟩ := hqB
  refine ⟨q, hq, fun h => hq1 h hq, fun P hP hqP => (hall P hP hqP).1, fun w hw => ?_⟩
  obtain ⟨P, hPm, eP⟩ := WeilDeligneTheory.exists_over F w
  have o : TameTaylorWilesSystems.Ov w P := ⟨hPm, eP⟩
  have hqP : (q : Zb) ∈ P := (nat_mem_under F P q).1 (eP ▸ hw)
  obtain ⟨hD, hDM, hqq, x, φ, hφ, hu⟩ := hall P hPm hqP
  have hDs := (hall _ (WeilDeligneTheory.max_smul s hPm) (nat_smul_mem hqP s)).2.1
  have hT : w ∉ D.B ∪ X ∪ R := fun h => by
    have e : pf w = q := by
      by_contra ne
      exact false_of_distinct_primes_mem w.isPrime.ne_top (pf1 w) hq ne (pf2 w) hw
    simp only [Finset.mem_union] at h
    exact hq3 ⟨w, h, e⟩
  have hl : (l : Zb) ∉ P := fun h => false_of_distinct_primes_mem hPm.ne_top hq (Fact.out : l.Prime) hql hqP h
  have hne := conjPlace_ne_of_decomposition_le₃ o hs hs' hD
  refine ⟨hT, gen_w hP hb t1 hs hs' hσF he hgen (fun y => (Subgroup.mem_inf.1 (hgK y)).1) (hgv x) hu hnorm hN4 hN3 hNc l1
    (fun u hu hN => l3 u hu hN) o hφ hT hne hqq ((TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ o).symm.trans hqq) hl
    hDM hDs⟩
end
end
