import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualSystem
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.ExtensionClassTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.DiagonalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Modularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.BigImageDichotomy
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.CompatibleSystemQuadratic
variable {l : ℕ} [Fact l.Prime] {k K M : Fld} {P : Ideal Zb} {φ ψ : G} {a : Ideal Zb → M} {B B' B₁ : Finset ℕ}
  {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem bot_in (s : G) : s ∈ Gal (⊥ : Fld) := mem_Gal.2 fun x hx => by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  simp

theorem tr_sq {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem tr_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : GL (Fin 2) R) (h : A.val.trace = 0) :
    (Matrix.GeneralLinearGroup.map f A).val.trace = 0 := by
  have := congrArg f h
  rw [Matrix.trace_fin_two, map_add, map_zero] at this
  rw [Matrix.trace_fin_two]
  exact this

theorem tr_in (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hm : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) (hP : P.IsMaximal) (nl : (l : Zb) ∉ P)
    (un : Unram k P ρ) (hψ : IsFrob k P ψ) (hK : IsFrob K P (ψ * ψ)) (hφ : IsFrob K P φ) (t0 : (ρ ψ⁻¹).val.trace = 0) :
    (ρ φ⁻¹).val.trace = -2 * (normOfPlaceUnder k P : ℤ_[l]) := by
  have := q.fd
  have hom := TotallyRealModularity.ResidualCompatibleSystem.hom_of hm.rep
  have le := Gal_anti q.le
  have i := WeilDeligneTheory.frob_dec hK (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
  rw [WeilDeligneTheory.deg_frob hφ, zpow_one] at i
  have i' : ((ψ * ψ)⁻¹ * φ)⁻¹ ∈ Ine P ⊓ Gal k := inv_mem (show _ ∈ Ine P ⊓ Gal k from ⟨i.1, le i.2⟩)
  have g1 := inv_mem hψ.1
  have e : φ⁻¹ = ((ψ * ψ)⁻¹ * φ)⁻¹ * (ψ⁻¹ * ψ⁻¹) := by group
  have d0 : (ρ ψ⁻¹).val.det = normOfPlaceUnder k P := by
    have h1 := hm.det ψ hψ.1
    rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob fk hP nl hψ, pow_one] at h1
    have h2 : (ρ ψ⁻¹).val.det * (ρ ψ).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← hom _ g1 _ hψ.1, inv_mul_cancel, TotallyRealModularity.ResidualImagePowerSums.rho_one hom]
      simp
    calc (ρ ψ⁻¹).val.det = (ρ ψ⁻¹).val.det * ((ρ ψ).val.det * (normOfPlaceUnder k P : ℤ_[l])) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  rw [e, hom _ i'.2 _ (mul_mem g1 g1), un _ i', one_mul, hom _ g1 _ g1, Units.val_mul, tr_sq, t0, d0]
  ring

theorem mem_res (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K) (hB : B ⊆ B₁) (hB' : B' ⊆ B₁)
    (hz : ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0)
    (hu : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Ine P ⊓ Gal k ≤ Gal K) (hm : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) :
    CrystallineSystemMemberOddWeight 1 K M (DerivedPatching.K.aK k K M a) B₁ lam ρ := by
  have le := Gal_anti q.le
  refine ⟨hm.rep.mono le, fun g hg => hm.det g (le hg), fun P hP ho nl => ?_, fun P hP hl => ?_⟩
  · have o1 : Off B P := fun p hp => ho p (hB hp)
    obtain ⟨un, hf⟩ := hm.frob P hP o1 nl
    refine ⟨fun g hg => un g ⟨hg.1, le hg.2⟩, fun φ hφ => ?_⟩
    unfold DerivedPatching.K.aK
    split_ifs with h
    · exact hf φ (frob_down fk q hP h hφ)
    · have := fk
      obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob k P
      have a0 := hz P hP (fun p hp => ho p (hB' hp)) h
      have t0 : (ρ ψ⁻¹).val.trace = 0 := by
        have := hf ψ hψ
        rw [a0, map_zero] at this
        exact PadicInt.coe_eq_zero.1 this
      have := (q_in fk q hP (hu P hP ho) hψ (frob_out fk q hP (hu P hP ho) h hψ)).2
      rw [tr_in fk q hm hP nl un hψ this hφ t0]
      simp [map_ofNat]
      exact Or.inl (map_ofNat PadicInt.Coe.ringHom 2)
  · have le' : loc K P ≤ loc k P := inf_le_inf_left _ le
    exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) q.fd le' ⟨1, by simp⟩ (hm.cr P hP hl).1,
      PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) q.fd le' ⟨1, by simp⟩ (hm.cr P hP hl).2⟩

theorem tr_out (fk : FiniteDimensional ℚ k) (q : IsQuadraticExtensionFld k K)
    (hz : ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) (hm : CrystallineSystemMemberOddWeight 1 k M a B lam ρ) {g : G}
    (hg : g ∈ Gal k) (hn : g ∉ Gal K) : (red (repOverIntegralClosure ρ) g).val.trace = 0 := by
  have hom := TotallyRealModularity.ResidualCompatibleSystem.hom_of hm.rep
  obtain ⟨N₀, f₀, h₀⟩ := TotallyRealModularity.ResidualCompatibleSystem.exists_finite_md_eq_one₂ hom (TotallyRealModularity.ResidualCompatibleSystem.cont_of hm.rep)
  obtain ⟨N, fN, gN, hKN, hN₀⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure K N₀ q.fd f₀
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨P, hP, hPB, -, φ, hφ, hφg⟩ := hc k N fN ⟨q.le.trans hKN, fun x _ h hh => gN.2 x (bot_in _) h hh⟩ g⁻¹ (inv_mem hg)
    ((B ∪ B' ∪ {l}).filter Nat.Prime) fun p hp => (Finset.mem_filter.1 hp).2
  have off : ∀ p ∈ B ∪ B' ∪ {l}, p.Prime → (p : Zb) ∉ P := fun p hp pp => hPB p (Finset.mem_filter.2 ⟨hp, pp⟩)
  have nl : (l : Zb) ∉ P := off l (by simp) (Fact.out)
  have nφ : φ ∉ Gal K := fun m => hn (by
    have := inv_mem (mul_mem m (Gal_anti hKN hφg))
    simpa using this)
  have a0 := hz P hP (fun p hp => off p (by simp [hp])) fun h => nφ (h (WeilDeligneTheory.weilGroup_le_loc (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)))
  have t0 : (ρ φ⁻¹).val.trace = 0 := by
    have := (hm.frob P hP (fun p hp => off p (by simp [hp])) nl).2 φ hφ
    rw [a0, map_zero] at this
    exact PadicInt.coe_eq_zero.1 this
  have nk : (φ⁻¹ * g⁻¹)⁻¹ ∈ Gal k ⊓ Gal N₀ :=
    inv_mem (show _ ∈ Gal k ⊓ Gal N₀ from ⟨Gal_anti (q.le.trans hKN) hφg, Gal_anti hN₀ hφg⟩)
  have e : md ρ g = md ρ φ⁻¹ := by
    have : g = (φ⁻¹ * g⁻¹)⁻¹ * φ⁻¹ := by group
    rw [this, TotallyRealModularity.ResidualCompatibleSystem.isHom_md hom _ nk.1 _ (inv_mem hφ.1), h₀ _ nk, one_mul]
  rw [TotallyRealModularity.ResidualCompatibleSystem.red_zR_eq_map_jz, e]
  exact tr_map _ _ (tr_map _ _ t0)

theorem stab (q : IsQuadraticExtensionFld k K) {r : Rep 2 (kl l)} (hr : IsHom (Gal k) r) (h0 : ∀ g ∈ Gal k, g ∉ Gal K → (r g).val.trace = 0) :
    ∃ X : GL (Fin 2) (kl l), ∀ g ∈ Gal K, (X * r g * X⁻¹).val 1 0 = 0 := by
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have le := Gal_anti q.le
  by_cases hI : Irr (Gal K) r
  · obtain ⟨s, hs, hn⟩ := q.ne
    have bu := AutomorphyLiftingStatement.burnside (by norm_num) (hr.mono le) hI
    have z : (r s).val = 0 := PolarisedDeformation.df3.eq_zero_of_forall_trace_mul_eq_zero fun Y => by
      have hY : Y ∈ Submodule.span (kl l) ((fun g => (r g).val) '' (Gal K : Set G)) := bu ▸ Submodule.mem_top
      induction hY using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc, rfl⟩ := hx
        rw [← Units.val_mul, ← hr s hs c (le hc)]
        exact h0 _ (mul_mem hs (le hc)) fun m => hn (by simpa using mul_mem m (inv_mem hc))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
    exact absurd z (r s).ne_zero
  · obtain ⟨Z, a, b, d, h⟩ := TotallyRealModularity.H.w.exists_triangular_of_not_irreducible hI
    refine ⟨Z⁻¹, fun g hg => ?_⟩
    have e : (Z⁻¹ * r g * Z⁻¹⁻¹).val = !![a g, b g; 0, d g] := by
      rw [inv_inv, Units.val_mul, Units.val_mul, mul_assoc, h g hg, ← mul_assoc, ← Units.val_mul, inv_mul_cancel]
      simp
    rw [e]
    simp

end DerivedPatching.CompatibleSystemQuadratic
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule (SplC ez um normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix Pointwise
noncomputable section
open DerivedPatching.DiagonalCharacterPair in
theorem DerivedPatching.K.diagonal_characters_general : DerivedPatching.K.MuG := by
  intro k M _ a B c _ _ hinf
  have hfd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨C, hC⟩ := trace_eq_one_add_det_on_inertia
  obtain ⟨N₀, N0, hMB⟩ := EllipticTateModule.ResidualFullImage.bound k hfd B c
  obtain ⟨Φ, hΦ⟩ := ModularityOverCMFields.ModLCharacterType.exists_forall_of_finite_of_antitone (fun b Φ => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ),
      b < l ∧ SplC l k ∧ SystemInertialType k M a B Φ N₀ l j χ)
    (fun Φ b b' hb ⟨l, i, j, χ, h1, h2⟩ => ⟨l, i, j, χ, by omega, h2⟩) fun b => by
      obtain ⟨l, hl, lam, hlb, hsp, hcl, ρ, hm, X, hX⟩ := hinf (b + 2 + C)
      have st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0 := hX
      obtain ⟨χ, d⟩ := exists_reducibleMemberCharacters (by omega) hfd hsp hm st (hC l k M a B lam ρ X (by omega) hfd hsp hm st)
      obtain ⟨j, hj⟩ := j_ex lam
      obtain ⟨Φ, h⟩ := exists_systemInertialType d hfd hsp hMB hcl j hj
      exact ⟨Φ, l, hl, j, χ, by omega, hsp, h⟩
  obtain ⟨B₁, hB, μ₀, ⟨U₀, hU₀o, hU₀⟩, hp, hunr⟩ := ModularityOverCMFields.M.muChar' k Φ (2 * N₀) B (by omega) (fun u => unitS hΦ u)
  obtain ⟨μ, hμ⟩ := exists_algebraic_character_of_inertial_type N0 hU₀o hU₀ hp hunr fun b => by
    obtain ⟨l, i, j, χ, h1, h2, h3⟩ := hΦ b
    exact ⟨l, i, j, χ, h1, h2, h3.mono hB⟩
  exact ⟨B₁, Φ, μ, hμ⟩

open DerivedPatching.CompatibleSystemQuadratic in
theorem DerivedPatching.K.borel_residually_reducible_over_quadratic : DerivedPatching.K.ResiduallyReducibleOverQuadratic := by
  intro k K M a B B' fk q hz
  obtain ⟨S, hS⟩ := DworkFamily.CharacterTwistImage.ram_B q.fd
  have s1 : B ⊆ B ∪ B' ∪ S := Finset.subset_union_left.trans Finset.subset_union_left
  have s2 : B' ⊆ B ∪ B' ∪ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hu : ∀ P : Ideal Zb, P.IsMaximal → Off (B ∪ B' ∪ S) P → Ine P ⊓ Gal k ≤ Gal K := fun P hP ho =>
    inf_le_left.trans (hS P hP fun p hp => ho p (Finset.mem_union_right _ hp))
  refine ⟨B ∪ B' ∪ S, s1, s2, hu, fun l _ lam ρ _ hm => ⟨ρ, mem_res fk q s1 s2 hz hu hm, ?_⟩⟩
  exact stab q hm.rep.1.red fun g hg hn => tr_out fk q hz hm hg hn
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem DerivedPatching.CompatibleSystemTheoremCM
noncomputable section
namespace DerivedPatching.QuadraticRestrictionSystem
open DerivedPatching.CompatibleSystemDichotomy (ex_off q_eq)
open ModularityOverCMFields.RankTwoSumDichotomy (r_two inf_zero sat_zero inf_count)

variable {k : Fld} [NumberField k] {t : Ideal Zb → ℂ}

theorem pt_eq {P : Ideal Zb} (hP : P.IsMaximal) {v : HeightOneSpectrum (𝓞 k)} (hv : v.asIdeal = P.under (𝓞 k)) :
    v = (PolarisedDeformation.pt k P hP).v :=
  HeightOneSpectrum.ext (hv.trans (PolarisedDeformation.pt k P hP).ov)

theorem cusp_of (f : RamanujanSelberg.Form k) (hn : f.n = 2) (hi : ∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2, -1 / 2}) (B : Finset ℕ)
    (hs : ∀ P hP, Off B P → ∃ α β : ℂ, RamanujanSelberg.Sat (PolarisedDeformation.pt k P hP).v f.φ {α, β} ∧ α * β = 1 ∧
      (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t P) : CompatibleSystemModularity.CuspFor k t := by
  obtain ⟨n, p, φ, c⟩ := f
  obtain rfl : n = 2 := hn
  refine ⟨φ, c, hi, B, fun P v hP off hv => ?_⟩
  obtain rfl := pt_eq hP hv
  obtain ⟨α, β, h1, h2, h3⟩ := hs P hP off
  exact ⟨α, β, h1, h2, (congrArg (fun z : ℝ => ((√z : ℝ) : ℂ) * (α + β)) (q_eq (k := k) P hP)).trans h3⟩

theorem chars_of (f g : RamanujanSelberg.Form k) (hf : f.n = 1) (hg : g.n = 1)
    (hi : ∀ τ : k →+* ℂ, ∃ x y : ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {x} ∧ RamanujanSelberg.HasInfinitesimalCharacter τ g.φ {y} ∧ ({x, y} : Multiset ℂ) = {1 / 2, -1 / 2})
    (B : Finset ℕ) (hs : ∀ P hP, Off B P → ∃ α β : ℂ, RamanujanSelberg.Sat (PolarisedDeformation.pt k P hP).v f.φ {α} ∧ RamanujanSelberg.Sat (PolarisedDeformation.pt k P hP).v g.φ {β} ∧
      α * β = 1 ∧ (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t P) : CompatibleSystemModularity.CharsFor k t := by
  obtain ⟨n, p, φ, c⟩ := f
  obtain ⟨m, p', φ', c'⟩ := g
  obtain rfl : n = 1 := hf
  obtain rfl : m = 1 := hg
  refine ⟨φ, φ', c, c', hi, B, fun P v hP off hv => ?_⟩
  obtain rfl := pt_eq hP hv
  obtain ⟨α, β, h1, h2, h3, h4⟩ := hs P hP off
  exact ⟨α, β, h1, h2, h3, (congrArg (fun z : ℝ => ((√z : ℝ) : ℂ) * (α + β)) (q_eq (k := k) P hP)).trans h4⟩

theorem sum_of (h : DerivedPatching.K.IsoFor k t) : ∃ (S : RamanujanSelberg.RealIsobaricSum k) (B : Finset ℕ), S.rank = 2 ∧ S.Unitary ∧
    (∀ τ : k →+* ℂ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧ ∀ P hP, Off B P → ∃ α β : ℂ, S.HasIsobaricSatakeParameters (PolarisedDeformation.pt k P hP).v {α, β} ∧
      α * β = 1 ∧ (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t P := by
  obtain ⟨A, hU, -, hi, B, hB⟩ := h
  obtain ⟨pl, hpl, S, su, ss, si⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans (RingEquiv.refl k) A hU
  have hp : ∀ v, pl v = v := fun v => HeightOneSpectrum.ext (Ideal.ext fun x => hpl v x)
  have sat' : ∀ u, AutomorphicTensorProduct.SphI A u → S.HasIsobaricSatakeParameters u (AutomorphicTensorProduct.satI A u) := fun u hu => by
    have := ss u hu
    rwa [hp] at this
  have sat : ∀ P hP, Off B P → ∃ α β : ℂ, S.HasIsobaricSatakeParameters (PolarisedDeformation.pt k P hP).v {α, β} ∧ α * β = 1 ∧
      (√(normOfPlaceUnder k P) : ℝ) * (α + β) = t P := fun P hP off => by
    obtain ⟨s, α, β, e, ab, tr⟩ := hB P hP off
    have := sat' _ s
    rw [e] at this
    exact ⟨α, β, this, ab, tr⟩
  obtain ⟨P, hP, off⟩ := ex_off B
  obtain ⟨α, β, hs, -⟩ := sat P hP off
  refine ⟨S, B, by simpa using EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat hs, su, fun τ => ?_, sat⟩
  have := si τ
  rw [hi] at this
  exact this

end DerivedPatching.QuadraticRestrictionSystem
end
end
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.BigImagePersistence TotallyRealModularity.G TotallyRealModularity.ResidualCompatibleSystem DerivedPatching.CompatibleSystemTheoremCM
noncomputable section
namespace DerivedPatching.QuadraticRestrictionSystem

theorem quadratic_of_relfinrank_eq_two {F K : Fld} [NumberField F] (le : F ≤ K) (h : F.relfinrank K = 2) : IsQuadraticExtensionFld F K := by
  have fd : FiniteDimensional ℚ K := by
    refine Module.finite_of_finrank_pos ?_
    rw [← IntermediateField.finrank_bot_mul_relfinrank le, h]
    exact Nat.mul_pos Module.finrank_pos two_pos
  have e : ((Gal K).subgroupOf (Gal F)).index = 2 := ((relfinrank_eq le).1.symm.trans h)
  refine ⟨le, fd, fun g hg x hx gK xK => ?_, ?_⟩
  · have := (Subgroup.mul_mem_iff_of_index_two e (a := ⟨g, hg⟩) (b := ⟨x, hx⟩)).2
      (by simp [Subgroup.mem_subgroupOf, gK, xK])
    exact Subgroup.mem_subgroupOf.1 this
  · by_contra c
    push_neg at c
    have : (Gal K).relIndex (Gal F) = 1 := Subgroup.relIndex_eq_one.2 c
    exact absurd (this.symm.trans e) (by norm_num)

theorem isIntegral_restricted_trace {k K M : Fld} {a : Ideal Zb → M} (h : ∀ P, IsIntegral ℤ (a P)) (P : Ideal Zb) :
    IsIntegral ℤ (DerivedPatching.K.aK k K M a P) := by
  unfold DerivedPatching.K.aK
  split_ifs
  · exact h P
  · have e : -2 * (normOfPlaceUnder k P : M) = algebraMap ℤ M (-2 * (normOfPlaceUnder k P : ℤ)) := by simp
    rw [e]
    exact isIntegral_algebraMap

end DerivedPatching.QuadraticRestrictionSystem
namespace DerivedPatching.K
open DerivedPatching.QuadraticRestrictionSystem ModularityOverCMFields.RankTwoSumDichotomy

theorem compatible_system_isobaric : DerivedPatching.K.IsobaricSumCuspidalOrCharacters := by
  intro k _ t h
  obtain ⟨S, B, hr, hu, hi, hs⟩ := sum_of h
  rcases r_two S hr with h1 | h1
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    refine Or.inl (cusp_of (f 0) (by simpa [RamanujanSelberg.RealIsobaricSum.rank] using hr) (fun τ => ?_) B fun P hP off => ?_)
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_one] at he
      rw [he]
      exact hb 0
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs P hP off
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_one] at he
      exact ⟨α, β, by rw [he]; exact hb 0, hab, ha⟩
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    have hn : (f 0).n + (f 1).n = 2 := by simpa [RamanujanSelberg.RealIsobaricSum.rank, Fin.sum_univ_two] using hr
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    have h0 : (f 0).n = 1 := by omega
    have h2 : (f 1).n = 1 := by omega
    refine Or.inr (chars_of (f 0) (f 1) h0 h2 (fun τ => ?_) B fun P hP off => ?_)
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 0)).trans h0)
      obtain ⟨t, ht0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 1)).trans h2)
      refine ⟨s, t, hs0 ▸ hb 0, ht0 ▸ hb 1, ?_⟩
      rw [he, hs0, ht0]
      rfl
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs P hP off
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((hb 0).1.trans h0)
      obtain ⟨t', ht0⟩ := Multiset.card_eq_one.1 ((hb 1).1.trans h2)
      rw [hs0, ht0] at he
      have e1 := congrArg Multiset.sum he
      have e2 := congrArg Multiset.prod he
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Multiset.sum_add, Multiset.prod_add] at e1 e2
      exact ⟨s, t', hs0 ▸ hb 0, ht0 ▸ hb 1, by rw [← e2, hab], by rw [← e1, ha]⟩

theorem allOfM : DerivedPatching.K.AllOf := by
  intro hS Mu Bo Ind Iso F M N _ _ _ _ a B b hint hpure hsys σ
  by_cases H : ∃ K : Fld, F ≤ K ∧ F.relfinrank K = 2 ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → DworkFamily.St.Off B' P →
      ¬ DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal F ≤ DworkFamily.St.Gal K → a P = 0
  swap
  · exact hS F M N a B b hint hpure H hsys σ
  obtain ⟨K, le, two, B', van⟩ := H
  have q : IsQuadraticExtensionFld F K := quadratic_of_relfinrank_eq_two le two
  have fdK := q.fd
  have nK : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := fdK }
  have fdF : FiniteDimensional ℚ F := inferInstance
  have fdM : FiniteDimensional ℚ M := inferInstance
  have fdN : FiniteDimensional ℚ N := inferInstance
  have sys : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ r, SystemMemberProperties F M a B lam r :=
    fun l _ lam hl sp => hsys l lam hl sp
  have dat : Dat F M N a B b := ⟨⟨inferInstance, inferInstance⟩, fdM, fdN, hint, hpure, fun l _ lam hl sp => by
    obtain ⟨r, h⟩ := sys l lam hl sp
    exact ⟨r, mb1 h fdF⟩⟩
  obtain ⟨B₁, -, -, -, borel₂⟩ := Bo F K M a B B' fdF q van
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)).1 (N ⊔ (K ⊔ M)) B₁ (fd_sup fdN (fd_sup fdK fdM))
  obtain ⟨B₂, Φ, μ, al⟩ := Mu K M (aK F K M a) B₁ c fdM (isIntegral_restricted_trace hint) fun b' => by
    obtain ⟨l, hl, hlb, hsp, hcl⟩ := hc (b + b' + 2)
    have fl : Fact l.Prime := ⟨hl⟩
    have s1 : SplC l N := fun P x y => (hsp P x y).trans (Gal_anti le_sup_left)
    have s2 : SplC l K := fun P x y => (hsp P x y).trans (Gal_anti (le_sup_left.trans le_sup_right))
    have s3 : SplC l M := fun P x y => (hsp P x y).trans (Gal_anti (le_sup_right.trans le_sup_right))
    obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam fdM s3
    obtain ⟨r, sy⟩ := sys l lam (by omega) s1
    exact ⟨l, fl, lam, by omega, s2, hcl, borel₂ l lam r (by omega) (mb1 sy fdF)⟩
  exact Iso F _ (Ind F K M N a B B' B₂ b Φ μ dat q van al σ)
end DerivedPatching.K
end
end
section

namespace DerivedPatching
theorem sysAllOf (h : ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit) : CompatibleSystemModularity.SysAll := K.allOfM (sysOf' h) K.diagonal_characters_general K.borel_residually_reducible_over_quadratic (K.induced_from_quadratic K.character_relation_quadratic) K.compatible_system_isobaric
end DerivedPatching
end
