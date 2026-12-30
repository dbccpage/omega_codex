import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormFromModel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevelRankTwo
import Gln.Functoriality.SmallRank.Statements.CMFields.WithoutRamanujanBound
import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryGenericModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Transport
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.TransportStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormOverModel
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CompositeIrreducibility
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
namespace LevelPreservingTransfer
open TotallyRealModularity.Se ModularityOverCMFields.ModelFieldAutomorphy

def TransferWithFiniteLevel : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (k : Fld) [NumberField k] [IsCMField k]
  (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e → ∀ (p : ℕ) [Fact p.Prime]
  (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (R : Rep 2 (Ol p)) (Y : GL (Fin 2) (Ql p)) (ι : Ql p ≃+* ℂ)
  (π : Cusp k (Fin 2)) (B : Finset ℕ), (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) → W0 π →
  (∀ P hP, Off B P → PolarisedDeformation.Sph π P ∧ PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)) →
  ∃ f : RamanujanSelberg.Form K, IsWeightZeroGL2 f ∧
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), IsOpen {k | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = f.φ g}) ∧
    ∀ᶠ v in cofinite, ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v, HasEig f v (ι (ρ Φ.σ).val.trace)

theorem upGL (tr : RamanujanSelberg.Tr) (up : UpL) : TransferWithFiniteLevel := by
  intro K _ _ _ k _ _ σ τ e M p _ ρ R Y ι π B hY hW hB
  obtain ⟨pl, hpl, hT⟩ := tr K k σ.symm
  obtain ⟨π', hn, hinf, hv⟩ := hT ⟨⟨2, π⟩, two_pos, hW.1⟩
  have hn' : π'.1.1 = 2 := hn
  obtain ⟨f, hfn, hsat, hfi, hlv⟩ := up K π' hn'
  refine ⟨f, ⟨hfn.trans hn', fun τ' => ?_⟩, hlv, ?_⟩
  · have h1 := hinf (τ'.comp (σ : k →+* K))
    have h2 : (τ'.comp (σ : k →+* K)).comp (σ.symm : K →+* k) = τ' := by ext; simp
    rw [h2] at h1
    have := hfi τ'
    have h3 : RamanujanSelberg.inf (⟨⟨2, π⟩, two_pos, hW.1⟩ : AutomorphicRepresentationsGL.UC k) (τ'.comp (σ : k →+* K)) = {1 / 2, -1 / 2} :=
      inf_eq_half_of_complexParameter π hW.2.1 _
    have e1 : π'.1.2.inf τ' = {1 / 2, -1 / 2} := h1.trans h3
    rw [e1] at this; exact this
  · let f0 : 𝓞 K ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv σ.symm
    have ev : ∀ᶠ u : TotallyRealModularity.Pl k in cofinite, ∀ p ∈ B, p.Prime → (p : 𝓞 k) ∉ u.asIdeal :=
      LocalLanglandsCorrespondence.pg.ev_of_off fun P hP o p hp pr m => o p hp pr (by
        have m' : (p : 𝓞 k) ∈ P.under (𝓞 k) := m
        rwa [Ideal.under_def, Ideal.mem_comap, map_natCast] at m')
    filter_upwards [(ArtinSatoTate.Tr.plE f0).injective.tendsto_cofinite.eventually ev] with v hv0 Φ
    set u : TotallyRealModularity.Pl k := ArtinSatoTate.Tr.plE f0 v with hu0
    have off : ∀ P : Ideal Zb, P.under (𝓞 k) = u.asIdeal → Off B P := fun P hu p hp pr m => hv0 p hp pr (by
      rw [← hu, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact m)
    have sph : (π.loc u).Sph := by
      have ov : (WeilDeligneTheory.ptV k u).P.under (𝓞 k) = u.asIdeal := (WeilDeligneTheory.ptV k u).ov
      obtain ⟨⟨hP, hs⟩, -⟩ := hB (WeilDeligneTheory.ptV k u).P (WeilDeligneTheory.ptV k u).max (off _ ov)
      rwa [HilbertGaloisRepresentation.ContragredientRepresentation.pt_v (L := k) _ hP ov] at hs
    have hplu : pl u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
      rw [hpl]
      show f0.symm (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) ∈ v.asIdeal ↔ x ∈ v.asIdeal
      have : f0.symm (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x := by ext; simp [f0]
      rw [this]
    obtain ⟨hs1, hs2, -⟩ := hv u
    have hS := hsat (pl u) (hs1.2 sph)
    have e2 : RamanujanSelberg.satR π'.1.2 (pl u) = RamanujanSelberg.satR π u := hs2 sph
    rw [e2, hplu] at hS
    have hc : Multiset.card (RamanujanSelberg.satR π u) = 2 := hS.1.trans (hfn.trans hn')
    obtain ⟨α, β, hab⟩ := Multiset.card_eq_two.1 hc
    have hp1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π hW.2.2 u sph
    have := Φ.prime
    have hu := HilbertGaloisRepresentation.ContragredientRepresentation.under_Pm_eq σ.symm τ.symm (h_of M) (v' := u) rfl Φ.P Φ.lies
    have hm := HilbertGaloisRepresentation.ContragredientRepresentation.isMaximal_of_under_eq _ hu
    have hpv := HilbertGaloisRepresentation.ContragredientRepresentation.pt_v _ hm hu
    have hqq := HilbertGaloisRepresentation.ContragredientRepresentation.residueCard_eq_absNorm₁₁ _ hu
    obtain ⟨-, -, fr⟩ := hB _ hm (off _ hu)
    have h0 := tr_hp (fr _ (HilbertGaloisRepresentation.ContragredientRepresentation.T_frob σ.symm τ.symm (h_of M) rfl Φ))
    rw [hpv, hqq] at h0
    have h6 := h0.trans (congrArg ι (tr_gen M hY Φ.σ))
    change _ * (RamanujanSelberg.satR π u).sum = _ at h6
    have hq : Ideal.absNorm u.asIdeal = TotallyRealModularity.q v := ArtinSatoTate.Tr.absNorm_comap f0 v.asIdeal
    rw [hab] at hp1 hS h6
    refine ⟨α, β, hS, by simpa using hp1, ?_⟩
    rw [← h6, ← hq]; simp
end LevelPreservingTransfer
end ModularityOverCMFields.U
end
end
section
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ModularityOverCMFields.U
namespace LevelPreservingTransfer
variable {K : Type} [Field K] [NumberField K]

theorem eig_of {p : ℕ} [Fact p.Prime] {r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)} {v : HeightOneSpectrum (𝓞 K)}
    (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) {α β : AlgebraicClosure (ZMod p)}
    (c : (r Φ.σ).val.charpoly.map (algebraMap _ _) = (X - C α) * (X - C β)) : OrdinaryModularityCMField.FrobEig r v α β := by
  rw [Matrix.charpoly_fin_two] at c
  have c0 := congrArg (Polynomial.eval 0) c
  have c1 := congrArg (Polynomial.eval 1) c
  simp at c0 c1
  exact ⟨Φ, by linear_combination c1 - c0, c0.symm⟩

theorem max_of {v : HeightOneSpectrum (𝓞 K)} (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) : Φ.P.IsMaximal := by
  have := Φ.prime
  have := Φ.lies
  have : v.asIdeal.IsMaximal := v.isMaximal
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 K) Φ.P ?_
  show (Φ.P.under (𝓞 K)).IsMaximal
  rw [← Ideal.LiesOver.over (P := Φ.P) (p := v.asIdeal)]
  infer_instance

theorem mem_of {v : HeightOneSpectrum (𝓞 K)} (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) {q : ℕ} (h : (q : 𝓞 K) ∈ v.asIdeal) :
    (q : 𝓞 (AlgebraicClosure K)) ∈ Φ.P := by
  have := Φ.lies
  rw [Ideal.LiesOver.over (P := Φ.P) (p := v.asIdeal), Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  exact h

theorem gen_of {p : ℕ} [Fact p.Prime] {r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)} (h : OrdinaryModularityCMField.DecGeneric r) : ModularityOverCMFields.Generic' r := by
  obtain ⟨q, qp, qne, sq, q12, ur, H⟩ := h
  refine ⟨q, qp, sq, ?_, q12, fun v v' hv hv' Φ Φ' => ⟨fun σ hσ => ur Φ.P (max_of Φ) (mem_of Φ hv) σ hσ,
    fun α β α' β' c c' => ?_⟩⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out qp]
    exact fun e => qne e.symm
  · obtain ⟨h1, h2, h3, h4⟩ := H v v' hv hv' α β α' β' (eig_of Φ c) (eig_of Φ' c')
    exact ⟨h1, h2, by rwa [← mul_assoc], by rwa [← mul_assoc]⟩
end LevelPreservingTransfer
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
namespace GenericPrimeChange
open TotallyRealModularity.Se ModularityOverCMFields.L ModularityOverCMFields.ModelFieldAutomorphy ModularityOverCMFields.DualFrobeniusEigenvalues

variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k] {σ : k ≃+* K} {τ : Qb ≃+* AlgebraicClosure K} {e : G → TotallyRealModularity.Γ K}

theorem reg_of {p : ℕ} [Fact p.Prime] (m : GL (Fin 2) (ZMod p)) {a b : AlgebraicClosure (ZMod p)}
    (h : m.val.charpoly.map (algebraMap _ _) = (X - C a) * (X - C b)) (hab : a ≠ b) : Reg m := by
  intro h0
  set f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  have h1 : (m.val.map f).charpoly = (X - C a) * (X - C b) := by
    rw [Matrix.charpoly_map]; exact h
  obtain ⟨t, d⟩ := tr_det h1
  have t' : f m.val.trace = a + b := by
    rw [← t, Matrix.trace_fin_two, Matrix.trace_fin_two]; simp
  have d' : f m.val.det = a * b := by
    rw [← d, Matrix.det_fin_two, Matrix.det_fin_two]; simp
  have h2 := congrArg f h0
  rw [map_sub, map_pow, map_mul, t', d', map_zero] at h2
  have h3 : (a - b) ^ 2 = 0 := by
    have : f 4 = 4 := map_ofNat f 4
    rw [this] at h2
    linear_combination h2
  exact hab (sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 h3))

theorem decomposedGeneric_dual_of_generic (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {p : ℕ} [Fact p.Prime] (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) (R : Rep 2 (Ol p))
    (dual : TotallyRealModularity.DualRed (Gal k) R (fun g => r (e g))) {q : ℕ} (qp : q.Prime) (sq : TotallyRealModularity.Splits K q) (q0 : (q : ZMod p) ≠ 0)
    (q12 : (q : ZMod p) ^ 12 ≠ 1)
    (H : ∀ (v v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (q : 𝓞 K) ∈ v.asIdeal →
    (q : 𝓞 K) ∈ v'.asIdeal → ∀ (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) (Φ' : ArtinSatoTate.FrobAt (AlgebraicClosure K) v'),
    (∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ Φ.P) → r σ = 1) ∧
    ∀ α β α' β' : AlgebraicClosure (ZMod p),
      (r Φ.σ).val.charpoly.map (algebraMap _ _) = (X - C α) * (X - C β) →
      (r Φ'.σ).val.charpoly.map (algebraMap _ _) = (X - C α') * (X - C β') →
      α ≠ q * β ∧ α * α' ≠ (q : AlgebraicClosure (ZMod p)) ^ 2 * (β * β') ∧
        α * α' ≠ (q : AlgebraicClosure (ZMod p)) ^ 4 * (β * β')) : ModularityOverCMFields.L.IsDecomposedGenericPrime k (red R) q := by
  obtain ⟨i, Y, hY⟩ := dual
  have := Fact.mk qp
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  let _ := i.toAlgebra
  let j : AlgebraicClosure (ZMod p) →+* kl p :=
    (IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] kl p).toRingHom
  refine ⟨qp, fun h => q0 (by rw [h]; simp), splitsCompletely_of_splits M sq, ?_, ?_⟩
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

theorem frobenius_regular_of_distinct_eigenvalues (M : TotallyRealModularity.NumberFieldGaloisModel K k σ τ e) {p : ℕ} [Fact p.Prime] (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) {q : ℕ} (qp : q.Prime)
    (sq : TotallyRealModularity.Splits K q)
    (H : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (q : 𝓞 K) ∈ v.asIdeal →
      ∀ (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure K) v) (α β : AlgebraicClosure (ZMod p)),
      (r Φ.σ).val.charpoly.map (algebraMap _ _) = (X - C α) * (X - C β) → α ≠ β) (Q : Ideal Zb) (φ : G)
    (hQ : Q.IsMaximal) (qQ : (q : Zb) ∈ Q) (f : IsFrob ⊥ Q φ) : Reg (r (e φ)) := by
  have := Fact.mk qp
  obtain ⟨-, v, qv, Φ, h1, -⟩ := frob_q M sq hQ qQ f
  obtain ⟨a, b, hab⟩ := fac ((r (e φ)).val.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
  rw [Matrix.charpoly_map] at hab
  exact reg_of _ hab (H v qv Φ a b (by rw [h1]; exact hab))
end GenericPrimeChange
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
namespace GenericPrimeChange
open TotallyRealModularity.Se ModularityOverCMFields.L ModularityOverCMFields.ModelFieldAutomorphy

def IsDualLatticeModel (K : Type) [Field K] [NumberField K] [IsCMField K] (p : ℕ) [Fact p.Prime] (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p))
    (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)) : Prop :=
  ∃ (k : Fld) (_ : NumberField k) (_ : IsCMField k) (σ : k ≃+* K) (τ : Qb ≃+* AlgebraicClosure K) (e : G → TotallyRealModularity.Γ K)
    (R : Rep 2 (Ol p)) (Y : GL (Fin 2) (Ql p)), TotallyRealModularity.NumberFieldGaloisModel K k σ τ e ∧ EllipticTateModule.SplC p k ∧ IsRep (Gal k) R ∧
    (∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val) ∧
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R) ∧
    (∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R) ∧ TotallyRealModularity.IsBigResidualCyclotomicDet k (fun g => r (e g)) ∧
    TotallyRealModularity.DualRed (Gal k) R (fun g => r (e g))

theorem setup (ob : TotallyRealModularity.OrdBox) (mx : TotallyRealModularity.NumberFieldModelExists) (lat : TotallyRealModularity.Lat) : ∃ C1 : ℕ, ∀ (K : Type) [Field K] [NumberField K]
    [IsCMField K] (p : ℕ) [Fact p.Prime] (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p)),
    C1 < p → 5 ≤ p → TotallyRealModularity.Splits K p → Continuous ρ →
    (∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) in cofinite, ∀ P : Ideal (𝓞 (AlgebraicClosure K)), P.IsPrime →
      P.LiesOver v.asIdeal → ∀ σ : TotallyRealModularity.Γ K, (∀ x : 𝓞 (AlgebraicClosure K), σ • x - x ∈ P) → ρ σ = 1) →
    (∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p])) →
    TotallyRealModularity.Ordinary p ρ (fun z => ¬ ‖z - 1‖ < 1) → TotallyRealModularity.Large r →
    (∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) → IsDualLatticeModel K p ρ r := by
  obtain ⟨C1, h1⟩ := ob
  refine ⟨C1, fun K _ _ _ p _ ρ r c1 p5 sp cont unr dt ord lg tr' => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx K
  have : NumberField k := NumberField.of_ringEquiv K k σ.symm
  have : IsCMField k := GT.Tr.cm_of σ
  have fd : FiniteDimensional ℚ k := inferInstance
  have spC := TotallyRealModularity.Se.splitsCompletely_of_splits M sp
  have hdet : ∀ g ∈ Gal k, (ρ (e g)).val.det = eps p g := fun g hg => by
    rw [dt, eps]
    exact congrArg (fun x : ℤ_[p]ˣ => algebraMap ℚ_[p] (PadicAlgCl p) ((x : ℤ_[p]) : ℚ_[p])) (cyc_e M p hg)
  have q1 : IsHom (Gal k) (fun g => ρ (e g)) := hom_of M ρ
  have q2 : ContinuousOn (fun g => (ρ (e g)).val) (Gal k) :=
    (Units.continuous_val.comp cont).comp_continuousOn (e_cont M)
  have q3 := fz_of M r lg.1
  have q4 := full_of M lg.2
  have q5 : ∀ g ∈ Gal k, ‖(ρ (e g)).val.trace - ((r (e g)).val.trace.val : Ql p)‖ < 1 := fun g _ => tr' (e g)
  obtain ⟨res, R, Y, rep, dual, hY, -⟩ := lat p k (fun g => ρ (e g)) (fun g => r (e g)) p5 fd q1 q2 q3 q4 hdet q5
  have hY' : ∀ g ∈ Gal k, (gen R g).val = Y.val * ((ρ (e g))⁻¹.val)ᵀ * Y⁻¹.val := hY
  have dd : ∀ g ∈ Gal k, eps p g * (gen R g).val.det = 1 := fun g hg =>
    det_dual (ρ := fun g => ρ (e g)) (hdet g hg) (hY' g hg)
  have t1 := fin_of M unr hY'
  have t2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R := fun P hP hp =>
    h1 p k P R c1 fd hP hp (spC P hP hp) (rep_loc rep) (fun g hg => dd g hg.2) (tri_dual M ord hP hp hY')
  exact ⟨k, inferInstance, inferInstance, σ, τ, e, R, Y, M, spC, rep, hY', t1, dd, t2, res, dual⟩
end GenericPrimeChange
open GenericPrimeChange ModularityOverCMFields.ModelFieldAutomorphy

theorem fontaine_mazur_cm_reduction : FontaineMazurImplicationIrred := by
  rintro b ⟨C1, pm⟩ ds ⟨C2, cg⟩ ⟨C3, ml⟩ kp hI
  refine ⟨max (max (max C1 C2) C3) 5, fun l _ k _ _ ι R r q hC sp hq rq => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  obtain ⟨X₀, f₀, h₀, -⟩ := closure_ex (⊥ : Fld)
  obtain ⟨K₁, _, _, π₁, q₁, g₁, u₁, -, gq, s₁, m₁⟩ := pm l k X₀ ι R r q c1 sp hq rq f₀ h₀
  obtain ⟨X, fX, gX, hX⟩ := closure_ex K₁
  obtain ⟨K₂, _, _, π₂, q₂, g₂, u₂, d₂, -, -, m₂⟩ := pm l k X ι R r q c1 sp hq rq fX gX
  have two : Two l k K₁ K₂ := ⟨g₁, g₂, ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩, disj_mono hX d₂,
    ⟨u₁, u₂⟩⟩
  obtain ⟨ρ, hρ⟩ := ds l k K₁ K₂ ι R π₁ π₂ two hq.rep hq.unr hq.det
    (irr_two kp hI (by omega) two hq.rep hq.det rq.res rq.dual) m₁ m₂
  have hF := cg l k K₁ K₂ ι R r q₁ ρ c2 sp (hypotheses_false_of_genericPrime hq gq) rq.res rq.dual two s₁ hρ
  exact ml l k ι R q₁ ρ c3 sp (hypotheses_change_genericPrime hq gq) hF

theorem trU (ob : TotallyRealModularity.OrdBox) (mx : TotallyRealModularity.NumberFieldModelExists) (lat : TotallyRealModularity.Lat) (tr : RamanujanSelberg.Tr) (up : RamanujanSelberg.Up) : TrU := by
  obtain ⟨C1, su⟩ := setup ob mx lat
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨C0, hM⟩
    refine ⟨max (max C0 C1) 5, fun K _ _ _ p _ ρ r ι hC sp cont unr dt ord pu lg gn tr' => ?_⟩
    obtain ⟨k, _, _, σ, τ, e, R, Y, M, spC, rep, hY, t1, dd, t2, res, dual⟩ :=
      su K p ρ r (by omega) (by omega) sp cont unr dt ord lg tr'
    obtain ⟨q, qp, sq, q0, q12, H⟩ := gn
    have gq := decomposedGeneric_dual_of_generic M r R dual qp sq q0 q12 fun v v' a b Φ Φ' =>
      ⟨(H v v' a b Φ Φ').1, fun α β α' β' c c' => ((H v v' a b Φ Φ').2 α β α' β' c c').2⟩
    have rg := frobenius_regular_of_distinct_eigenvalues (e := e) M r qp sq fun v a Φ α β c => ((H v v a a Φ Φ).2 α β α β c c).1
    have hQ : HypQ True k ι R q := ⟨rep, t1, dd, t2, imG p k _ R res dual, gq,
      fun _ => pureG K k σ τ e M p ρ R Y ι rep hY t1 pu⟩
    obtain ⟨π, hW, B, hB⟩ := hM p k ι R _ q (by omega) spC hQ ⟨res, dual, rg⟩
    exact upG tr up K k σ τ e M p ρ R Y ι π B hY hW hB
  · rintro ⟨C0, hM⟩
    refine ⟨max (max C0 C1) 5, fun K _ _ _ p _ ρ r ι hC sp cont unr dt ord lg gn tr' => ?_⟩
    obtain ⟨k, _, _, σ, τ, e, R, Y, M, spC, rep, hY, t1, dd, t2, res, dual⟩ :=
      su K p ρ r (by omega) (by omega) sp cont unr dt ord lg tr'
    obtain ⟨q, qp, sq, q0, q12, H⟩ := gn
    have gq := decomposedGeneric_dual_of_generic M r R dual qp sq q0 q12 fun v v' a b Φ Φ' =>
      ⟨(H v v' a b Φ Φ').1, fun α β α' β' c c' => ((H v v' a b Φ Φ').2 α β α' β' c c').2⟩
    have rg := frobenius_regular_of_distinct_eigenvalues (e := e) M r qp sq fun v a Φ α β c => ((H v v a a Φ Φ).2 α β α β c c).1
    have hQ : HypQ False k ι R q := ⟨rep, t1, dd, t2, imG p k _ R res dual, gq, False.elim⟩
    obtain ⟨π, hW, B, hB⟩ := hM p k ι R _ q (by omega) spC hQ ⟨res, dual, rg⟩
    exact upG tr up K k σ τ e M p ρ R Y ι π B hY hW hB
  · rintro ⟨C0, hM⟩
    refine ⟨max (max C0 C1) 5, fun K _ _ _ p _ ρ r ι f' hC sp cont unr dt ord lg gn tr' f0 eigp eigc => ?_⟩
    have p5 : 5 ≤ p := by omega
    obtain ⟨k, _, _, σ, τ, e, R, Y, M, spC, rep, hY, t1, dd, t2, res, dual⟩ :=
      su K p ρ r (by omega) p5 sp cont unr dt ord lg tr'
    obtain ⟨q, gq⟩ := genericPrimeOverModel_holds K k σ τ e M p r R p5 sp res dual gn
    have hQ : HypQ False k ι R q := ⟨rep, t1, dd, t2, imG p k _ R res dual, gq, False.elim⟩
    obtain ⟨π', hF⟩ := formOverModelExists_holds K k σ τ e M p ρ r R Y ι f' p5 sp rep hY res dual dt tr' f0 eigp eigc
    obtain ⟨π, hW, B, hB⟩ := hM p k ι R q π' (by omega) spC hQ hF
    exact upG tr up K k σ τ e M p ρ R Y ι π B hY hW hB
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
open GenericPrimeChange LevelPreservingTransfer TotallyRealModularity.Se ModularityOverCMFields.L ModularityOverCMFields.ModelFieldAutomorphy

theorem fontaineMazur_automorphy_cmField (ob : TotallyRealModularity.OrdBox) (mx : TotallyRealModularity.NumberFieldModelExists) (lat : TotallyRealModularity.Lat) (tr : RamanujanSelberg.Tr) : FontaineMazurCrystalline₂ False → OrdinaryModularityCMField.Main := by
  rintro ⟨C0, hM⟩
  obtain ⟨C1, su⟩ := setup ob mx lat
  refine ⟨max (max C0 C1) 5, fun K _ _ _ p _ ρ r ι hC sp cont unr dt ord lg dg tr' => ?_⟩
  obtain ⟨k, _, _, σ, τ, e, R, Y, M, spC, rep, hY, t1, dd, t2, res, dual⟩ :=
    su K p ρ r (by omega) (by omega) sp cont unr dt ord lg tr'
  obtain ⟨q, qp, sq, q0, q12, H⟩ := gen_of dg
  have gq := decomposedGeneric_dual_of_generic M r R dual qp sq q0 q12 fun v v' a b Φ Φ' =>
    ⟨(H v v' a b Φ Φ').1, fun α β α' β' c c' => ((H v v' a b Φ Φ').2 α β α' β' c c').2⟩
  have rg := frobenius_regular_of_distinct_eigenvalues (e := e) M r qp sq fun v a Φ α β c => ((H v v a a Φ Φ).2 α β α β c c).1
  have hQ : HypQ False k ι R q := ⟨rep, t1, dd, t2, imG p k _ R res dual, gq, False.elim⟩
  obtain ⟨π, hW, B, hB⟩ := hM p k ι R _ q (by omega) spC hQ ⟨res, dual, rg⟩
  obtain ⟨f, ⟨hn, hi⟩, hl, he⟩ := upGL tr upL K k σ τ e M p ρ R Y ι π B hY hW hB
  refine ⟨f, hn, hi, hl, he.mono fun v hv Φ => ?_⟩
  obtain ⟨α, β, hs, hp, hc⟩ := hv Φ
  exact ⟨α, β, hs, hp, hc.symm⟩
end ModularityOverCMFields.U
end
end
