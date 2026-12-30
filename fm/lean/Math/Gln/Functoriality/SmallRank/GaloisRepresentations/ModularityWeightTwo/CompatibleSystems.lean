import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.StableLattice
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open TotallyRealModularity.Se
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.StableLatticeIwasawa
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

abbrev fE (σ : k ≃+* F) : Pl F ≃ Pl k := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm)

def vp (σ : k ≃+* F) (P : Ideal Zb) (hP : P.IsMaximal) : Pl F := (fE σ).symm (pl k P hP)

theorem under_eq_fE_vp_asIdeal {P : Ideal Zb} (hP : P.IsMaximal) : P.under (𝓞 k) = (fE σ (vp σ P hP)).asIdeal := by
  rw [vp, Equiv.apply_symm_apply]; rfl

theorem lies' (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} {v : Pl F} (hu : P.under (𝓞 k) = (fE σ v).asIdeal) :
    (PulledBackClosureIdeal τ P).LiesOver v.asIdeal := by
  refine ⟨Ideal.ext fun x => ?_⟩
  have e1 : HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (algebraMap (𝓞 F) (𝓞 (AlgebraicClosure F)) x) =
      algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv σ.symm x) :=
    RingOfIntegers.ext (h_of M (x : F))
  show x ∈ v.asIdeal ↔ HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (algebraMap _ _ x) ∈ P
  rw [e1, ← Ideal.mem_comap, ← Ideal.under_def, hu]
  show _ ↔ (RingOfIntegers.mapRingEquiv σ.symm).symm (RingOfIntegers.mapRingEquiv σ.symm x) ∈ v.asIdeal
  rw [RingEquiv.symm_apply_apply]

theorem q_eq {P : Ideal Zb} {v : Pl F} (hu : P.under (𝓞 k) = (fE σ v).asIdeal) :
    EllipticTateModule.normOfPlaceUnder k P = Ideal.absNorm v.asIdeal :=
  (HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ (v' := fE σ v) P hu).trans (ArtinSatoTate.Tr.norm_tr σ.symm rfl)

theorem natCast_mem_place_asIdeal_iff {P : Ideal Zb} (hP : P.IsMaximal) (p : ℕ) : (p : 𝓞 F) ∈ (vp σ P hP).asIdeal ↔ (p : Zb) ∈ P := by
  have h : (p : 𝓞 k) ∈ P.under (𝓞 k) ↔ (p : Zb) ∈ P := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
  rw [← h, under_eq_fE_vp_asIdeal (σ := σ) hP]
  show _ ↔ (RingOfIntegers.mapRingEquiv σ.symm).symm (p : 𝓞 k) ∈ (vp σ P hP).asIdeal
  rw [map_natCast]

theorem smul_top {g : G} {P : Ideal Zb} (hP : P.IsMaximal) (h : ∀ x ∈ P, g • x ∈ P) : g ∈ Dec P := by
  have hm : (g • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  refine hm.eq_of_le hP.ne_top fun y hy => ?_
  have := h _ (Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hy)
  rwa [smul_inv_smul] at this

theorem mem_decomposition_of_mem_inertia₆ {g : G} {P : Ideal Zb} (hP : P.IsMaximal) (h : g ∈ Ine P) : g ∈ Dec P :=
  smul_top hP fun x hx => by
    have : g • x - x ∈ P := h x
    simpa using P.add_mem this hx

theorem dec_of {φ : G} {P : Ideal Zb} (hP : P.IsMaximal) (h : IsFrob k P φ) : φ ∈ Dec P := by
  refine smul_top hP fun x hx => ?_
  have h1 := h.2 x
  by_cases q0 : Nat.card (𝓞 k ⧸ Ideal.under (𝓞 k) P) = 0
  · have h2 := h.2 0
    rw [q0, pow_zero, smul_zero, zero_sub] at h2
    exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using P.neg_mem h2)) hP.ne_top
  · simpa using P.add_mem h1 (P.pow_mem_of_mem hx _ (Nat.pos_of_ne_zero q0))

theorem frob_at (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} (hP : P.IsMaximal) {v : Pl F}
    (hu : P.under (𝓞 k) = (fE σ v).asIdeal) {φ : G} (h : IsFrob k P φ) :
    ∃ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, Φ.P = PulledBackClosureIdeal τ P ∧ (Φ.σ : Γ F) = e φ := by
  have hq := q_eq hu
  have hs : e φ ∈ MulAction.stabilizer (Γ F) (PulledBackClosureIdeal τ P) := (dec_iff M (e φ) P).2 (by
    rw [T_e M h.1]; exact dec_of hP h)
  refine ⟨⟨PulledBackClosureIdeal τ P, Ideal.comap_isPrime _ _, lies' M hu, ⟨e φ, hs⟩, fun x => ?_⟩, rfl, rfl⟩
  rw [Ideal.mem_comap, map_sub, map_pow, integerMap_smul_eq_galoisTransport_smul M, T_e M h.1, ← hq]
  exact h.2 _

theorem frob_any (M : NumberFieldGaloisModel F k σ τ e) {v : Pl F} {Q : Ideal (𝓞 (AlgebraicClosure F))} (hQ : Q.IsPrime)
    (hl : Q.LiesOver v.asIdeal) : ∃ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, Φ.P = Q := by
  have hp : (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Q).IsPrime := Ideal.comap_isPrime _ _
  have hu : (HilbertGaloisRepresentation.ContragredientRepresentation.PrimeImageInClosure τ.symm Q).under (𝓞 k) = (fE σ v).asIdeal :=
    HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) rfl Q hl
  have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
  obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k) _ hm
  obtain ⟨Φ, h1, -⟩ := frob_at M hm hu hφ
  refine ⟨Φ, h1.trans (Ideal.ext fun x => ?_)⟩
  show (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).symm (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm x) ∈ Q ↔ _
  rw [RingEquiv.symm_apply_apply]

variable {l : ℕ} [Fact l.Prime]

theorem det_padicIntGL2Inclusion (Y : GL (Fin 2) ℤ_[l]) : (PadicIntGL2Inclusion l Y).val.det = (Y.val.det : ℚ_[l]) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, ZQ_val_apply, ZQ_val_apply, ZQ_val_apply, ZQ_val_apply]
  simp

theorem trace_padicIntGL2Inclusion (Y : GL (Fin 2) ℤ_[l]) : (PadicIntGL2Inclusion l Y).val.trace = (Y.val.trace : ℚ_[l]) := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, ZQ_val_apply, ZQ_val_apply]
  simp

theorem det_inv_mul_mul_GL2 {K : Type} [Field K] (A B : GL (Fin 2) K) : (A⁻¹ * B * A).val.det = B.val.det := by
  rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj' A B.val

theorem trace_inv_mul_mul_GL2 {K : Type} [Field K] (A B : GL (Fin 2) K) : (A⁻¹ * B * A).val.trace = B.val.trace := by
  rw [Units.val_mul, Units.val_mul]; exact Matrix.trace_units_conj' A B.val

def aP {M : Type} [Field M] [NumberField M] {M' : Fld} (σ : k ≃+* F) (m : M ≃+* M') (a : Pl F → 𝓞 M) (P : Ideal Zb) : M' :=
  if h : P.IsMaximal then m (a (vp σ P h)) else 0

theorem aP_eq_of_isMaximal {M : Type} [Field M] [NumberField M] {M' : Fld} (m : M ≃+* M') (a : Pl F → 𝓞 M) {P : Ideal Zb}
    (h : P.IsMaximal) : aP σ m a P = m (a (vp σ P h)) := dif_pos h

structure CompatibleSystemMember {M : Type} [Field M] [NumberField M] (a : Pl F → 𝓞 M) (S : Finset (Pl F)) (lam : M →+* ℚ_[l])
    (ρ : Γ F →* GL (Fin 2) ℚ_[l]) : Prop where
  cont : Continuous ρ
  det : ∀ σ : Γ F, (ρ σ).val.det = ((cyclotomicCharacter (AlgebraicClosure F) l σ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
  frob : ∀ v ∉ S, (l : 𝓞 F) ∉ v.asIdeal → ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (ρ Φ.σ).val.trace = lam (a v) ∧
    ∀ σ : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ∈ Φ.P) → ρ σ = 1
  ord : Ordinary l ρ (fun z => ¬ ‖z - 1‖ < 1)

theorem latticeSystemMember_of_conj {M : Type} [Field M] [NumberField M] {M' : Fld} (Md : NumberFieldGaloisModel F k σ τ e) (m : M ≃+* M') {a : Pl F → 𝓞 M}
    {S : Finset (Pl F)} {B : Finset ℕ} (hB : ∀ P hP, Off B P → vp σ P hP ∉ S) {lam : M' →+* ℚ_[l]}
    {ρ : Γ F →* GL (Fin 2) ℚ_[l]} (h : CompatibleSystemMember a S (lam.comp (m : M →+* M')) ρ) {R : Γ F →* GL (Fin 2) ℤ_[l]}
    {A : GL (Fin 2) ℚ_[l]} (hR : ∀ g, PadicIntGL2Inclusion l (R g) = A⁻¹ * ρ g * A) (hc : Continuous fun g => (R g).val) :
    LatticeSystemMember k M' (aP σ m a) B lam (fun g => R (e g)) := by
  have rel : ∀ g, A * PadicIntGL2Inclusion l (R g) * A⁻¹ = ρ g := fun g => by rw [hR]; group
  refine ⟨hom_of Md R, hc.comp_continuousOn (e_cont Md), fun g hg => ?_, fun P hP off hl => ?_, fun P hP hl => ?_⟩
  · refine padicInt_coe_injective₂ ?_
    show ((R (e g)).val.det : ℚ_[l]) = _
    rw [← det_padicIntGL2Inclusion, hR, det_inv_mul_mul_GL2, h.det, cyc_e Md l hg]
    rfl
  · have hu := under_eq_fE_vp_asIdeal (σ := σ) hP
    have hl' : (l : 𝓞 F) ∉ (vp σ P hP).asIdeal := fun c => hl ((natCast_mem_place_asIdeal_iff hP l).1 c)
    have key : ∀ φ, IsFrob k P φ → (((R (e φ)).val.trace : ℤ_[l]) : ℚ_[l]) = lam (aP σ m a P) := fun φ hφ => by
      obtain ⟨Φ, -, h2⟩ := frob_at Md hP hu hφ
      have := (h.frob _ (hB P hP off) hl' Φ).1
      rw [h2] at this
      rw [← trace_padicIntGL2Inclusion, hR, trace_inv_mul_mul_GL2, this, aP_eq_of_isMaximal m a hP]
      rfl
    refine ⟨fun g hg => ?_, key⟩
    obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k) P hP
    obtain ⟨Φ, h1, -⟩ := frob_at Md hP hu hφ
    have e1 := (h.frob _ (hB P hP off) hl' Φ).2 (e g) fun x => by
      rw [h1]
      exact smul_sub_mem_of_galoisTransport_mem_inertia Md _ P (by rw [T_e Md hg.2]; exact hg.1) x
    refine injective_ZQ ?_
    show PadicIntGL2Inclusion l (R (e g)) = PadicIntGL2Inclusion l 1
    rw [hR, e1, map_one]
    group
  · obtain ⟨X, h1, h2, -⟩ := ord_tr Md h.ord hP hl
    obtain ⟨Y, hY⟩ := ord_lat A X
    have c : ∀ g ∈ loc k P, (X * (A * PadicIntGL2Inclusion l (R (e g)) * A⁻¹) * X⁻¹).val 1 0 = 0 := fun g hg => by
      rw [rel]; exact h1 g hg
    refine ⟨Y, fun g hg => (hY _ (c g hg)).1, fun g hg => padicInt_coe_injective₂ ?_⟩
    have := (hY _ (c g ⟨mem_decomposition_of_mem_inertia₆ hP hg.1, hg.2⟩)).2
    rw [rel, h2 g hg] at this
    exact this.trans PadicInt.coe_one.symm
end TotallyRealModularity.StableLatticeIwasawa
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open TotallyRealModularity.Se
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.StableLatticeIwasawa
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F}

theorem nat_prime_mem {R : Type} [CommRing R] {I : Ideal R} (hI : I.IsPrime) (n : ℕ) (h0 : n ≠ 0) (h : (n : R) ∈ I) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : R) ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have n1 : n ≠ 1 := fun e => hI.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [e] using h))
    have hp := Nat.minFac_prime n1
    obtain ⟨c, hc⟩ := Nat.minFac_dvd n
    have c0 : c ≠ 0 := fun e => h0 (by rw [hc, e, mul_zero])
    rw [hc, Nat.cast_mul] at h
    rcases hI.mem_or_mem h with h | h
    · exact ⟨_, hp, Nat.minFac_dvd n, h⟩
    · have hlt : c < n := by
        have := hp.two_le
        rw [hc]
        nlinarith [Nat.pos_of_ne_zero c0]
      obtain ⟨p, a, b, d⟩ := ih c hlt c0 h
      exact ⟨p, a, b.trans ⟨_, by rw [hc, mul_comm]⟩, d⟩

theorem off_S (S : Finset (Pl F)) : ∃ B : Finset ℕ, ∀ P hP, Off B P → vp σ P hP ∉ S := by
  refine ⟨S.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun P hP off hv => ?_⟩
  set v := vp σ P hP with hvv
  have n0 : Ideal.absNorm v.asIdeal ≠ 0 := fun c => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 c)
  obtain ⟨p, a, b, d⟩ := nat_prime_mem v.isPrime _ n0 (Ideal.absNorm_mem v.asIdeal)
  exact off p (Finset.mem_biUnion.2 ⟨v, hv, Nat.mem_primeFactors.2 ⟨a, b, n0⟩⟩) a ((natCast_mem_place_asIdeal_iff hP p).1 d)

theorem isIntegral_aP {M : Type} [Field M] [NumberField M] {M' : Fld} (m : M ≃+* M') (a : Pl F → 𝓞 M) (P : Ideal Zb) :
    IsIntegral ℤ (aP σ m a P) := by
  by_cases h : P.IsMaximal
  · rw [aP_eq_of_isMaximal m a h]
    exact map_isIntegral_int m (RingOfIntegers.isIntegral_coe _)
  · rw [aP, dif_neg h]
    exact isIntegral_zero

theorem pure_of {M : Type} [Field M] [NumberField M] {M' : Fld} (m : M ≃+* M') {a : Pl F → 𝓞 M} {S : Finset (Pl F)}
    {B : Finset ℕ} (hB : ∀ P hP, Off B P → vp σ P hP ∉ S)
    (h : ∀ v ∉ S, ∀ (s : M →+* ℂ) (α : ℂ), α ^ 2 - s (a v) * α + q v = 0 → ‖α‖ = √(q v)) :
    ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (s : M' →+* ℂ) (α : ℂ), α ^ 2 - s (aP σ m a P) * α + EllipticTateModule.normOfPlaceUnder k P = 0 →
      ‖α‖ = √(EllipticTateModule.normOfPlaceUnder k P) := fun P hP off s α hα => by
  rw [q_eq (under_eq_fE_vp_asIdeal (σ := σ) hP)] at hα ⊢
  rw [aP_eq_of_isMaximal m a hP] at hα
  exact h _ (hB P hP off) (s.comp (m : M →+* M')) α hα

theorem fin_over (p : ℕ) (hp : p ≠ 0) : {v : Pl F | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
    simpa using hp
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem one_over' {K : Type} [Field K] [NumberField K] [Algebra F K]
    (v : Pl F) (hp : (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime) (w w' : Pl K)
    (h : ∀ x ∈ v.asIdeal, algebraMap (𝓞 F) (𝓞 K) x ∈ w.asIdeal)
    (h' : ∀ x ∈ v.asIdeal, algebraMap (𝓞 F) (𝓞 K) x ∈ w'.asIdeal) : w = w' := by
  have n0 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) ≠ ⊥ := fun e => v.ne_bot
    ((Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective F K)).1 e)
  have mx := hp.isMaximal n0
  have a : ∀ u : Pl K, (∀ x ∈ v.asIdeal, algebraMap (𝓞 F) (𝓞 K) x ∈ u.asIdeal) →
      v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) = u.asIdeal := fun u hu =>
    mx.eq_of_le u.isPrime.ne_top (Ideal.map_le_iff_le_comap.2 hu)
  exact IsDedekindDomain.HeightOneSpectrum.ext ((a w h).symm.trans (a w' h'))

theorem relIndex_gal_eq_two {K : Fld} (hQ : EllipticTateModule.IsQuadraticExtensionFld k K) : (Gal K).relIndex (Gal k) = 2 := by
  obtain ⟨s, hs, hn⟩ := hQ.ne
  have hle : Gal K ≤ Gal k := Gal_anti hQ.le
  refine Subgroup.index_eq_two_iff.2 ⟨⟨s, hs⟩, fun b => ?_⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul]
  by_cases hb : (b : G) ∈ Gal K
  · exact Or.inr ⟨hb, fun c => hn (by simpa using mul_mem (inv_mem hb) c)⟩
  · exact Or.inl ⟨hQ.two _ b.2 _ hs hb hn, hb⟩

theorem not_cm {M : Type} [Field M] [NumberField M] {M' : Fld} (m : M ≃+* M') {a : Pl F → 𝓞 M}
    (h : ¬ ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), Module.finrank F K = 2 ∧
      {v | (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime ∧ a v ≠ 0}.Finite) :
    ¬ ∃ K, EllipticTateModule.IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → aP σ m a P = 0 := by
  rintro ⟨K, hQ, B', hB⟩
  have fdK := hQ.fd
  have nfK : NumberField K := { to_finiteDimensional := fdK }
  let alg : Algebra F K := ((AutomorphicRepresentationsGL.incl hQ.le).comp (σ.symm : F →+* k)).toAlgebra
  refine h ⟨K, inferInstance, nfK, alg, ?_, ?_⟩
  · let _ := (AutomorphicRepresentationsGL.incl hQ.le).toAlgebra
    have hf : Module.finrank k K = 2 := (WeilDeligneTheory.F.index_Gal hQ.le).symm.trans (relIndex_gal_eq_two hQ)
    rw [← hf]
    exact Algebra.finrank_eq_of_equiv_equiv σ.symm (RingEquiv.refl ↥K) (by ext; rfl)
  · have fT : (⋃ p ∈ (B' : Set ℕ), {v : Pl F | p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal}).Finite :=
      B'.finite_toSet.biUnion fun p _ => by
        by_cases hp : p = 0
        · refine Set.finite_empty.subset fun v hv => ?_
          exact absurd hv.1 (by simp [hp, Nat.not_prime_zero])
        · exact (fin_over p hp).subset fun v hv => hv.2
    refine fT.subset fun v hv => ?_
    obtain ⟨hin, ha⟩ := hv
    by_contra hT
    let y := WeilDeligneTheory.ptV k (fE σ v)
    have hm : y.P.IsMaximal := y.max
    have hu : y.P.under (𝓞 k) = (fE σ v).asIdeal := y.ov
    have hv' : vp σ y.P hm = v := by
      rw [vp, show pl k y.P hm = fE σ v from HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu, Equiv.symm_apply_apply]
    have off : Off B' y.P := fun p hp pr c => hT (Set.mem_biUnion hp ⟨pr, by
      have := (natCast_mem_place_asIdeal_iff (σ := σ) hm p).2 c
      rwa [hv'] at this⟩)
    have hloc : loc k y.P ≤ Gal K := by
      by_contra c
      have h0 := hB _ hm off c
      rw [aP_eq_of_isMaximal m a hm, hv'] at h0
      exact ha (RingOfIntegers.ext ((map_eq_zero m).1 h0))
    obtain ⟨s, hs, hsK⟩ := hQ.ne
    have hm2 : (s • y.P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
    have e1 : ∀ x : 𝓞 F, (algebraMap (𝓞 K) Zb (algebraMap (𝓞 F) (𝓞 K) x)) =
        algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv σ.symm x) := fun x => RingOfIntegers.ext rfl
    have e2 : ∀ x ∈ v.asIdeal, algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv σ.symm x) ∈ y.P := fun x hx => by
      have : RingOfIntegers.mapRingEquiv σ.symm x ∈ y.P.under (𝓞 k) := by
        rw [hu]
        show (RingOfIntegers.mapRingEquiv σ.symm).symm (RingOfIntegers.mapRingEquiv σ.symm x) ∈ v.asIdeal
        rwa [RingEquiv.symm_apply_apply]
      exact this
    have ww := one_over' v hin (pl K y.P hm) (pl K (s • y.P) hm2) (fun x hx => by
      show algebraMap (𝓞 K) Zb _ ∈ y.P
      rw [e1]; exact e2 x hx) (fun x hx => by
      show algebraMap (𝓞 K) Zb _ ∈ s • y.P
      rw [e1]
      have c := Ideal.smul_mem_pointwise_smul s _ y.P (e2 x hx)
      have f : s • algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv σ.symm x) =
          algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingEquiv σ.symm x) :=
        RingOfIntegers.ext (mem_Gal.1 hs _ (RingOfIntegers.mapRingEquiv σ.symm x : 𝓞 k).1.2)
      rwa [f] at c)
    have eu : y.P.under (𝓞 K) = (s • y.P).under (𝓞 K) := congrArg (·.asIdeal) ww
    have : y.P.IsPrime := hm.isPrime
    have : (s • y.P).IsPrime := hm2.isPrime
    obtain ⟨t, ht, et⟩ := trans_primes K y.P (s • y.P) eu
    have hd1 : t⁻¹ * s ∈ Dec y.P := by
      rw [Dec, MulAction.mem_stabilizer_iff, mul_smul, et, inv_smul_smul]
    have hd : t⁻¹ * s ∈ loc k y.P := Subgroup.mem_inf.2 ⟨hd1, mul_mem (inv_mem (Gal_anti hQ.le ht)) hs⟩
    have := mul_mem ht (hloc hd)
    rw [mul_inv_cancel_left] at this
    exact hsK this
variable {l : ℕ} [Fact l.Prime]

abbrev GL2ReductionModL (l : ℕ) [Fact l.Prime] : GL (Fin 2) ℤ_[l] →* GL (Fin 2) (ZMod l) :=
  Matrix.GeneralLinearGroup.map PadicInt.toZMod

abbrev GL2ToPadicAlgClosure (l : ℕ) [Fact l.Prime] : GL (Fin 2) ℚ_[l] →* GL (Fin 2) (PadicAlgCl l) :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ_[l] (PadicAlgCl l))

theorem zmod_eq (x y : ℤ_[l]) : PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

theorem open_ker {H : Type} [Group H] [TopologicalSpace H] (R : H →* GL (Fin 2) ℤ_[l])
    (hc : Continuous fun g => (R g).val) : IsOpen (((GL2ReductionModL l).comp R).ker : Set H) := by
  have e : (((GL2ReductionModL l).comp R).ker : Set H) =
      ⋂ i, ⋂ j, {g | ‖(R g).val i j - (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j‖ < 1} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h i j
      rw [← zmod_eq]
      have h' : (GL2ReductionModL l (R g)).val i j = (1 : GL (Fin 2) (ZMod l)).val i j := by
        have : GL2ReductionModL l (R g) = 1 := h
        rw [this]
      refine h'.trans ?_
      rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · intro h
      refine Units.ext (Matrix.ext fun i j => ?_)
      refine ((zmod_eq _ _).2 (h i j)).trans ?_
      rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact isOpen_lt ((continuous_norm).comp ((hc.matrix_elem i j).sub continuous_const)) continuous_const

theorem tr_lt (t : ℤ_[l]) :
    ‖algebraMap ℚ_[l] (PadicAlgCl l) t - (((PadicInt.toZMod t).val : ℕ) : PadicAlgCl l)‖ < 1 := by
  have h : ‖t - (((PadicInt.toZMod t).val : ℕ) : ℤ_[l])‖ < 1 := by
    rw [← zmod_eq, map_natCast, ZMod.natCast_zmod_val]
  have e : algebraMap ℚ_[l] (PadicAlgCl l) t - (((PadicInt.toZMod t).val : ℕ) : PadicAlgCl l) =
      algebraMap ℚ_[l] (PadicAlgCl l) ((t - (((PadicInt.toZMod t).val : ℕ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [PadicInt.coe_sub, map_sub, PadicInt.coe_natCast, map_natCast]
  rw [e, norm_algebraMap']
  exact h

theorem GL2ToPadicAlgClosure_apply (Y : GL (Fin 2) ℚ_[l]) (i j : Fin 2) :
    (GL2ToPadicAlgClosure l Y).val i j = algebraMap ℚ_[l] (PadicAlgCl l) (Y.val i j) := rfl

theorem trace_GL2ToPadicAlgClosure (Y : GL (Fin 2) ℚ_[l]) : (GL2ToPadicAlgClosure l Y).val.trace = algebraMap ℚ_[l] (PadicAlgCl l) Y.val.trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, GL2ToPadicAlgClosure_apply, GL2ToPadicAlgClosure_apply, map_add]

theorem det_GL2ToPadicAlgClosure (Y : GL (Fin 2) ℚ_[l]) : (GL2ToPadicAlgClosure l Y).val.det = algebraMap ℚ_[l] (PadicAlgCl l) Y.val.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, GL2ToPadicAlgClosure_apply, GL2ToPadicAlgClosure_apply, GL2ToPadicAlgClosure_apply, GL2ToPadicAlgClosure_apply, map_sub, map_mul, map_mul]

theorem continuous_GL2ToPadicAlgClosure : Continuous (GL2ToPadicAlgClosure l) := by
  refine Continuous.units_map _ ?_
  exact continuous_id.matrix_map (continuous_algebraMap ℚ_[l] (PadicAlgCl l))

theorem ord_map {F : Type} [Field F] [NumberField F] {ρ : Γ F →* GL (Fin 2) ℚ_[l]}
    (h : Ordinary l ρ (fun z => ¬ ‖z - 1‖ < 1)) : Ordinary l ((GL2ToPadicAlgClosure l).comp ρ) (fun z => ¬ ‖z - 1‖ < 1) := by
  intro P hP hl
  obtain ⟨X, h1, h2, s, hs, h3⟩ := h P hP hl
  have e : ∀ g, GL2ToPadicAlgClosure l X * (GL2ToPadicAlgClosure l).comp ρ g * (GL2ToPadicAlgClosure l X)⁻¹ = GL2ToPadicAlgClosure l (X * ρ g * X⁻¹) := fun g => by
    simp [map_mul, map_inv]
  refine ⟨GL2ToPadicAlgClosure l X, fun g hg => ?_, fun g hg => ?_, s, hs, ?_⟩
  · rw [e, GL2ToPadicAlgClosure_apply, h1 g hg, map_zero]
  · rw [e, GL2ToPadicAlgClosure_apply, h2 g hg, map_one]
  · rw [e, GL2ToPadicAlgClosure_apply, ← map_pow]
    show ¬ ‖algebraMap ℚ_[l] (PadicAlgCl l) _ - 1‖ < 1
    rw [← map_one (algebraMap ℚ_[l] (PadicAlgCl l)), ← map_sub, norm_algebraMap']
    exact h3

theorem fld_of (M : Type) [Field M] [NumberField M] : ∃ M' : Fld, FiniteDimensional ℚ M' ∧ Nonempty (M ≃+* M') := by
  let f : M →ₐ[ℚ] Qb := IsAlgClosed.lift
  have m := AlgEquiv.ofInjectiveField f
  exact ⟨f.fieldRange, m.toLinearEquiv.finiteDimensional, ⟨m.toRingEquiv⟩⟩
end TotallyRealModularity.StableLatticeIwasawa
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace TotallyRealModularity

theorem ordinaryCompatibleSystemImplication_holds : OrdinaryCompatibleSystemImplication := by
  rintro ⟨C, fm⟩ md BS F _ _ _ M _ _ N _ _ a S b h1 h2 h3 sg
  obtain ⟨k, σ, τ, e, Md⟩ := md F
  have nk : NumberField k := NumberField.of_ringEquiv F k σ.symm
  obtain ⟨M', fM, ⟨m⟩⟩ := StableLatticeIwasawa.fld_of M
  obtain ⟨N', fN, ⟨n⟩⟩ := StableLatticeIwasawa.fld_of N
  have nN : NumberField N' := { to_finiteDimensional := fN }
  have trk : TR k := ⟨nk.to_finiteDimensional, NumberField.IsTotallyReal.ofRingEquiv σ.symm⟩
  obtain ⟨B, hB⟩ := StableLatticeIwasawa.off_S (σ := σ) S
  have sys : ∀ (l : ℕ) [Fact l.Prime] (lam : M' →+* ℚ_[l]), b < l → EllipticTateModule.SplC l N' →
      ∃ ρ, StableLatticeIwasawa.CompatibleSystemMember a S (lam.comp (m : M →+* M')) ρ := fun l _ lam hl sp => by
    obtain ⟨ρ, c, d, f, o⟩ := h3 l (lam.comp (m : M →+* M')) hl (StableLatticeIwasawa.splits_of n sp)
    exact ⟨ρ, c, d, f, o⟩
  obtain ⟨l, fl, lam, hb, sN, sk, full⟩ := BS k M' N' (StableLatticeIwasawa.aP σ m a) B (max b C) trk fM fN (StableLatticeIwasawa.isIntegral_aP m a)
    (StableLatticeIwasawa.pure_of m hB h1) (StableLatticeIwasawa.not_cm m h2) fun l _ lam hl sp => by
      obtain ⟨ρ, sy⟩ := sys l lam (lt_of_le_of_lt (le_max_left _ _) hl) sp
      obtain ⟨R, A, hR, hc⟩ := StableLatticeIwasawa.lat_ex ρ sy.cont
      exact ⟨_, StableLatticeIwasawa.latticeSystemMember_of_conj Md m hB sy hR hc⟩
  obtain ⟨ρ, sy⟩ := sys l lam (lt_of_le_of_lt (le_max_left _ _) hb) sN
  obtain ⟨R, A, hR, hc⟩ := StableLatticeIwasawa.lat_ex ρ sy.cont
  have fu := full _ (StableLatticeIwasawa.latticeSystemMember_of_conj Md m hB sy hR hc)
  have trc : ∀ g, (ρ g).val.trace = ((R g).val.trace : ℚ_[l]) := fun g => by
    rw [← StableLatticeIwasawa.trace_padicIntGL2Inclusion, hR, StableLatticeIwasawa.trace_inv_mul_mul_GL2]
  obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨θ, hθ⟩ := AutomorphicRepresentationsGL.aut_ext (ι₀.toRingHom.comp ((algebraMap ℚ_[l] (PadicAlgCl l)).comp
    (lam.comp (m : M →+* M')))) sg
  have cof : ∀ᶠ v : Pl F in Filter.cofinite, v ∉ S ∧ (l : 𝓞 F) ∉ v.asIdeal := by
    refine Filter.eventually_cofinite.2 ((S.finite_toSet.union (StableLatticeIwasawa.fin_over l fl.out.ne_zero)).subset fun v hv => ?_)
    by_contra hc'
    exact hv ⟨fun c => hc' (Or.inl c), fun c => hc' (Or.inr c)⟩
  have unr : ∀ᶠ v : Pl F in Filter.cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure F)), P.IsPrime →
      P.LiesOver v.asIdeal → ∀ g : Γ F, (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ∈ P) → (StableLatticeIwasawa.GL2ToPadicAlgClosure l).comp ρ g = 1 := by
    filter_upwards [cof] with v hv Q hQ hl g hg
    obtain ⟨Φ, rfl⟩ := StableLatticeIwasawa.frob_any Md hQ hl
    rw [MonoidHom.comp_apply, (sy.frob v hv.1 hv.2 Φ).2 g hg, map_one]
  have tr : ∀ g : Γ F, ‖((StableLatticeIwasawa.GL2ToPadicAlgClosure l).comp ρ g).val.trace - ((((StableLatticeIwasawa.GL2ReductionModL l).comp R g).val.trace.val : ℕ) : PadicAlgCl l)‖ < 1 :=
    fun g => by
      have t : ((StableLatticeIwasawa.GL2ReductionModL l).comp R g).val.trace = PadicInt.toZMod (R g).val.trace := by
        rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; rfl
      rw [MonoidHom.comp_apply, StableLatticeIwasawa.trace_GL2ToPadicAlgClosure, trc, t]
      exact StableLatticeIwasawa.tr_lt _
  obtain ⟨φ, hφ, hev⟩ := fm F l ((StableLatticeIwasawa.GL2ToPadicAlgClosure l).comp ρ) ((StableLatticeIwasawa.GL2ReductionModL l).comp R) (ι₀.trans θ)
    (lt_of_le_of_lt (le_max_right _ _) hb) (StableLatticeIwasawa.splits_of σ.symm sk) (StableLatticeIwasawa.continuous_GL2ToPadicAlgClosure.comp sy.cont) unr
    (fun g => by rw [MonoidHom.comp_apply, StableLatticeIwasawa.det_GL2ToPadicAlgClosure, sy.det])
    ⟨StableLatticeIwasawa.open_ker R hc, fun s hs => by
      obtain ⟨g, -, h⟩ := fu s hs
      exact ⟨e g, h⟩⟩ tr (StableLatticeIwasawa.ord_map sy.ord)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hev, cof] with v hv hc'
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  have e1 := hv Φ
  rw [MonoidHom.comp_apply, StableLatticeIwasawa.trace_GL2ToPadicAlgClosure, (sy.frob v hc'.1 hc'.2 Φ).1] at e1
  have e2 := hθ (a v : M)
  exact e2 ▸ e1
end TotallyRealModularity
end
end
