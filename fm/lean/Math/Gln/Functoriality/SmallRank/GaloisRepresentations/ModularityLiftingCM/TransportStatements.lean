import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.ModelFieldAutomorphy

def ImG : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (r : Rep 2 (ZMod l)) (R : Rep 2 (Ol l)), TotallyRealModularity.IsBigResidualCyclotomicDet k r →
  TotallyRealModularity.DualRed (Gal k) R r → ImA k (red R)

def GenericPrimeOverModel : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (k : Fld) [NumberField k] [IsCMField k]
  (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e → ∀ (p : ℕ) [Fact p.Prime]
  (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (R : Rep 2 (Ol p)), 5 ≤ p → TotallyRealModularity.Splits K p → TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)) →
  TotallyRealModularity.DualRed (Gal k) R (fun g => r (e g)) → ModularityOverCMFields.Generic r → ∃ q, ModularityOverCMFields.L.IsDecomposedGenericPrime k (red R) q

def RamanujanBoundOverModel : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (k : Fld) [NumberField k] [IsCMField k]
  (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e → ∀ (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (R : Rep 2 (Ol p)) (Y : GL (Fin 2) (Ql p)) (ι : Ql p ≃+* ℂ),
  IsRep (Gal k) R → (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R) →
  (∃ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ∃ t : ℝ, ι (ρ Φ.σ).val.trace = t ∧ t ^ 2 ≤ 4 * TotallyRealModularity.q v) →
  ∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ φ, IsFrob k P φ →
    ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq k P : ℝ)

def FormOverModelExists : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (k : Fld) [NumberField k] [IsCMField k]
  (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e → ∀ (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (R : Rep 2 (Ol p))
  (Y : GL (Fin 2) (Ql p)) (ι : Ql p ≃+* ℂ) (f' : RamanujanSelberg.Form K), 5 ≤ p → TotallyRealModularity.Splits K p →
  IsRep (Gal k) R → (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) →
  TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)) → TotallyRealModularity.DualRed (Gal k) R (fun g => r (e g)) →
  (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
    ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
  (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  IsWeightZeroGL2 f' → (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal → ∃ c, HasEig f' v c) →
  (∀ᶠ v in cofinite, ∃ c : ℂ, HasEig f' v c ∧ ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    ‖ι.symm c - ((r Φ.σ).val.trace.val : PadicAlgCl p)‖ < 1) →
  ∃ π' : Cusp k (Fin 2), ModularityOverCMFields.L.KnownFormCongruenceHypotheses ι R π'

def UpG : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (k : Fld) [NumberField k] [IsCMField k]
  (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e → ∀ (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (R : Rep 2 (Ol p)) (Y : GL (Fin 2) (Ql p)) (ι : Ql p ≃+* ℂ)
  (π : Cusp k (Fin 2)) (B : Finset ℕ), (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) → W0 π →
  (∀ P hP, Off B P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧ ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v,
    HasEig f v (ι (ρ Φ.σ).val.trace)
end ModularityOverCMFields.ModelFieldAutomorphy
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
noncomputable section
namespace ModularityOverCMFields.ModelFieldAutomorphy

theorem pureG : RamanujanBoundOverModel := by
  intro K _ _ _ k _ _ σ τ e M p _ ρ R Y ι _ hY _ pu B
  set E := ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) with hE
  have ev : ∀ᶠ u : TotallyRealModularity.Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
    LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
      have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
      rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
  have ev' := E.symm.injective.tendsto_cofinite.eventually ev
  obtain ⟨v, hR, hv⟩ := (pu.and_eventually ev').exists
  obtain ⟨u, rfl⟩ := E.surjective v
  rw [Equiv.symm_apply_apply] at hv
  have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
  refine ⟨(WeilDeligneTheory.ptV k u).P, (WeilDeligneTheory.ptV k u).max, fun p hp pr m => hv p hp pr (by
    rw [← ov, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m), fun φ hφ => ?_⟩
  obtain ⟨Φ, hΦ⟩ := TotallyRealModularity.OpenLevelForms.frob_ex M (WeilDeligneTheory.ptV k u).max hφ ov
  obtain ⟨t, ht, hb⟩ := hR Φ
  refine ⟨t, ?_, ?_⟩
  · rw [← ht, hΦ, hY _ (inv_mem hφ.1), Matrix.trace_units_conj, Matrix.trace_transpose, TotallyRealModularity.Se.e_inv M hφ.1, map_inv,
      inv_inv]
  · have hq : (TotallyRealModularity.q (E u) : ℝ) = (GaloisComparison.qq k (WeilDeligneTheory.ptV k u).P : ℝ) := by
      rw [HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ ov]; exact congrArg Nat.cast (ArtinSatoTate.Tr.absNorm_comap _ _)
    rw [← hq]; exact hb
end ModularityOverCMFields.ModelFieldAutomorphy
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open TotallyRealModularity (pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.DualFrobeniusEigenvalues

theorem tr_det {L : Type} [Field L] {N : Matrix (Fin 2) (Fin 2) L} {a b : L}
    (h : N.charpoly = (X - C a) * (X - C b)) : N.trace = a + b ∧ N.det = a * b := by
  rw [Matrix.charpoly_fin_two] at h
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  simp at h0 h1
  exact ⟨by linear_combination h0 - h1, h0⟩

theorem inv_pair {L : Type} [Field L] {T S : Matrix (Fin 2) (Fin 2) L} (hTS : T * S = 1) {u w α β : L}
    (h1 : T.charpoly = (X - C u) * (X - C w)) (h2 : (Sᵀ).charpoly = (X - C α) * (X - C β)) :
    (α = u⁻¹ ∧ β = w⁻¹) ∨ (α = w⁻¹ ∧ β = u⁻¹) := by
  obtain ⟨t1, d1⟩ := tr_det h1
  obtain ⟨t2, d2⟩ := tr_det h2
  rw [Matrix.trace_transpose] at t2
  rw [Matrix.det_transpose] at d2
  have hd : T.det * S.det = 1 := by rw [← Matrix.det_mul, hTS, Matrix.det_one]
  have hS : S = T.det⁻¹ • T.adjugate := by
    have hT : T.det ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have : T.adjugate * T = T.det • 1 := Matrix.adjugate_mul T
    calc S = (T.det⁻¹ • (T.adjugate * T)) * S := by rw [this, smul_smul, inv_mul_cancel₀ hT, one_smul, one_mul]
      _ = T.det⁻¹ • T.adjugate := by rw [Matrix.smul_mul, Matrix.mul_assoc, hTS, Matrix.mul_one]
  have hu : u ≠ 0 := fun h => by rw [d1, h] at hd; simp at hd
  have hw : w ≠ 0 := fun h => by rw [d1, h] at hd; simp at hd
  have ts : S.trace = (u + w) * (u * w)⁻¹ := by
    rw [hS, Matrix.trace_smul, Matrix.adjugate_fin_two, ← d1, ← t1, Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp; ring
  have ds : α * β = (u * w)⁻¹ := d2.symm.trans (eq_inv_of_mul_eq_one_right (a := u * w) (by rw [← d1]; exact hd))
  have sum : α + β = u⁻¹ + w⁻¹ := by
    rw [← t2, ts]; field_simp; ring
  have z : (α - u⁻¹) * (α - w⁻¹) = 0 := by
    have : u⁻¹ * w⁻¹ = α * β := by rw [ds, mul_inv]
    linear_combination α * sum + this
  rcases mul_eq_zero.1 z with h | h
  · have ha := sub_eq_zero.1 h
    exact Or.inl ⟨ha, by rw [ha] at sum; exact add_left_cancel sum⟩
  · have ha := sub_eq_zero.1 h
    exact Or.inr ⟨ha, by rw [ha] at sum; linear_combination sum⟩

theorem fac {A : Type} [Field A] [IsAlgClosed A] (N : Matrix (Fin 2) (Fin 2) A) :
    ∃ a b : A, N.charpoly = (X - C a) * (X - C b) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root N.charpoly (by rw [Matrix.charpoly_degree_eq_dim]; simp)
  refine ⟨a, N.trace - a, ?_⟩
  have h : N.det = a * (N.trace - a) := by
    rw [IsRoot, Matrix.charpoly_fin_two] at ha
    simp at ha
    linear_combination ha
  rw [Matrix.charpoly_fin_two, h]
  simp only [C_mul, C_sub]
  ring

theorem eig {p : ℕ} [Fact p.Prime] (j : AlgebraicClosure (ZMod p) →+* kl p) (i : ZMod p →+* kl p)
    (m : GL (Fin 2) (ZMod p)) (Y : GL (Fin 2) (kl p)) (W : Matrix (Fin 2) (Fin 2) (kl p))
    (hW : W = Y.val * ((m⁻¹.val)ᵀ).map i * Y⁻¹.val) {α β : kl p} (h : W.charpoly = (X - C α) * (X - C β)) :
    ∃ a b : AlgebraicClosure (ZMod p), m.val.charpoly.map (algebraMap _ _) = (X - C a) * (X - C b) ∧
      j a = α⁻¹ ∧ j b = β⁻¹ ∧ a ≠ 0 ∧ b ≠ 0 := by
  have ji : j.comp (algebraMap (ZMod p) _) = i := RingHom.ext_zmod _ _
  have mc : (m.val.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).charpoly = m.val.charpoly.map (algebraMap _ _) :=
    Matrix.charpoly_map _ _
  obtain ⟨a, b, hab⟩ := fac (m.val.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
  rw [mc] at hab
  have h1 : (m.val.map i).charpoly = (X - C (j a)) * (X - C (j b)) := by
    rw [Matrix.charpoly_map, ← ji, ← Polynomial.map_map, hab]; simp
  have h2 : ((m⁻¹.val.map i)ᵀ).charpoly = (X - C α) * (X - C β) := by
    rw [← h, hW, Matrix.transpose_map, Matrix.coe_units_inv Y, Matrix.charpoly_units_conj]
  have h3 : m.val.map i * m⁻¹.val.map i = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have hd : (m.val.map i).det * (m⁻¹.val.map i).det = 1 := by rw [← Matrix.det_mul, h3, Matrix.det_one]
  rw [(tr_det h1).2] at hd
  have a0 : a ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
  have b0 : b ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
  have ia : ∀ x y : kl p, x = y⁻¹ → y = x⁻¹ := fun x y e => by rw [e, inv_inv]
  rcases inv_pair h3 h1 h2 with ⟨x, y⟩ | ⟨x, y⟩
  · exact ⟨a, b, hab, ia _ _ x, ia _ _ y, a0, b0⟩
  · exact ⟨b, a, by rw [hab, mul_comm], ia _ _ x, ia _ _ y, b0, a0⟩

section
open TotallyRealModularity.Se
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → TotallyRealModularity.Γ F}

theorem frob_q (M : TotallyRealModularity.NumberFieldGaloisModel F k σ τ e) {q : ℕ} [Fact q.Prime] (sq : TotallyRealModularity.Splits F q) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (qQ : (q : Zb) ∈ Q) {φ : G} (f : IsFrob ⊥ Q φ) : φ ∈ Gal k ∧ ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      (q : 𝓞 F) ∈ v.asIdeal ∧ ∃ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, (Φ.σ : TotallyRealModularity.Γ F) = e φ ∧ Φ.P = PulledBackClosureIdeal τ Q := by
  have := hQ.isPrime
  have hb := DworkFamily.M.MonodromyResidueSums.card_bot Q q Fact.out qQ
  have st : φ ∈ Dec Q := ArtinSatoTate.UnramifiedEulerFactors.stab_of hQ.isPrime (by rw [hb]; exact (Fact.out : q.Prime).ne_zero) f.2
  have hk : φ ∈ Gal k := splitsCompletely_of_splits M sq Q hQ qQ st
  obtain ⟨-, hφ⟩ := DworkFamily.M.MonodromyResidueSums.frob_down k Q hQ φ hk f
  have hu : Q.under (𝓞 k) = (pl k Q hQ).asIdeal := rfl
  have hN : Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) = Ideal.absNorm (ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ) (pl k Q hQ)).asIdeal :=
    (HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ Q hu).trans (ArtinSatoTate.Tr.absNorm_comap (RingOfIntegers.mapRingEquiv σ) _).symm
  have lies := pulledBackClosureIdeal_liesOver M hu
  refine ⟨hk, _, ?_, ⟨PulledBackClosureIdeal τ Q, Ideal.comap_isPrime _ _, lies, ⟨e φ, (dec_iff M _ Q).2 (by rw [T_e M hk]; exact st)⟩,
    fun x => ?_⟩, rfl, rfl⟩
  · have hm : (q : 𝓞 (AlgebraicClosure F)) ∈ PulledBackClosureIdeal τ Q := by rw [Ideal.mem_comap, map_natCast]; exact qQ
    have := lies.over
    rw [this, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hm
  · rw [← hN, Ideal.mem_comap, map_sub, map_pow]
    show HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm (e φ • x) - _ ∈ Q
    rw [integerMap_smul_eq_galoisTransport_smul M, T_e M hk]
    exact hφ.2 _
end
end ModularityOverCMFields.DualFrobeniusEigenvalues
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.DualFrobeniusEigenvalues

theorem conds {p : ℕ} [Fact p.Prime] {A : Type} [Field A] (j : A →+* kl p) {c : A} {d : kl p} (hc : j c = d)
    {a b a' b' : A} {α β α' β' : kl p} (ha : j a = α⁻¹) (hb : j b = β⁻¹) (ha' : j a' = α'⁻¹) (hb' : j b' = β'⁻¹)
    (a0 : a ≠ 0) (b0 : b ≠ 0) (a0' : a' ≠ 0) (b0' : b' ≠ 0) (h : b * b' ≠ c * (a * a')) :
    α * α' ≠ d * (β * β') := by
  have nz : ∀ {x : A} {y : kl p}, x ≠ 0 → j x = y⁻¹ → y ≠ 0 := fun hx e h0 => hx (by
    apply j.injective; rw [e, h0]; simp)
  have n1 := nz a0 ha
  have n2 := nz b0 hb
  have n3 := nz a0' ha'
  have n4 := nz b0' hb'
  intro e
  apply h
  apply j.injective
  rw [map_mul, map_mul, map_mul, hc, ha, hb, ha', hb']
  field_simp
  linear_combination e
end ModularityOverCMFields.DualFrobeniusEigenvalues
namespace ModularityOverCMFields.ModelFieldAutomorphy
open ModularityOverCMFields.DualFrobeniusEigenvalues TotallyRealModularity.Se

theorem genericPrimeOverModel_holds : GenericPrimeOverModel := by
  intro K _ _ _ k _ _ σ τ e M p _ r R _ _ _ ⟨i, Y, hY⟩ ⟨q, qp, sq, q0, q12, H⟩
  have := Fact.mk qp
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  let _ := i.toAlgebra
  let j : AlgebraicClosure (ZMod p) →+* kl p :=
    (IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] kl p).toRingHom
  refine ⟨q, qp, fun h => q0 (by rw [h]; simp), splitsCompletely_of_splits M sq, ?_, ?_⟩
  · intro h
    apply q12
    apply i.injective
    rw [map_pow, map_natCast, h, map_one]
  · intro Q Q' φ φ' hQ hQ' qQ qQ' f f'
    obtain ⟨hk, v, qv, Φ, h1, h2⟩ := frob_q M sq hQ qQ f
    obtain ⟨hk', v', qv', Φ', h1', h2'⟩ := frob_q M sq hQ' qQ' f'
    obtain ⟨un, ev⟩ := H v v' qv qv' Φ Φ'
    rw [h1, h1'] at ev
    refine ⟨fun g hg => ?_, fun α β α' β' c c' => ?_⟩
    · have h3 : r (e g) = 1 := un _ fun x => by
        rw [h2]; exact smul_sub_mem_of_galoisTransport_mem_inertia M _ Q (by rw [T_e M hg.2]; exact hg.1) x
      apply Units.ext
      refine (hY g hg.2).trans ?_
      show Y.val * (((r (e g))⁻¹.val)ᵀ).map i * Y⁻¹.val = _
      rw [h3]
      simp
    · obtain ⟨a, b, ab, ha, hb, a0, b0⟩ := eig j i (r (e φ)) Y _ (hY φ hk) c
      obtain ⟨a', b', ab', ha', hb', a0', b0'⟩ := eig j i (r (e φ')) Y _ (hY φ' hk') c'
      obtain ⟨g1, g2, g3⟩ := ev b a b' a' (by rw [ab, mul_comm]) (by rw [ab', mul_comm])
      refine ⟨?_, conds j (by simp) ha hb ha' hb' a0 b0 a0' b0' g2, conds j (by simp) ha hb ha' hb' a0 b0 a0' b0' g3⟩
      have := conds j (c := (q : AlgebraicClosure (ZMod p))) (d := (q : kl p)) (by simp) ha hb (a' := 1) (b' := 1)
        (α' := 1) (β' := 1) (by simp) (by simp) a0 b0 one_ne_zero one_ne_zero (by simpa using g1)
      simpa using this
end ModularityOverCMFields.ModelFieldAutomorphy
end
end
