import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.WeilBound
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
theorem exists_isobaric_transport_satake {K k : Type} [Field K] [NumberField K] [Field k] [NumberField k] (σ : K ≃+* k) :
    ∃ pl : RamanujanSelberg.Pl k ≃ RamanujanSelberg.Pl K, (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* k) x ∈ v.asIdeal) ∧
      ∀ S : RamanujanSelberg.RealIsobaricSum k, S.Unitary → ∃ S' : RamanujanSelberg.RealIsobaricSum K, S'.rank = S.rank ∧ S'.Unitary ∧ ∀ v a, S.HasIsobaricSatakeParameters v a → S'.HasIsobaricSatakeParameters (pl v) a := by
  obtain ⟨pl, hpl, htr⟩ := RamanujanSelberg.tr K k σ
  have key : ∀ f : RamanujanSelberg.Form k, ∃ f' : RamanujanSelberg.Form K, f'.n = f.n ∧ ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat (pl v) f'.φ a := fun f => by
    obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down k f
    let p : AutomorphicRepresentationsGL.UC k := ⟨⟨f.n, π⟩, f.pos, hu⟩
    obtain ⟨p', hn, -, hv⟩ := htr p
    obtain ⟨f', hfn, hf, -⟩ := RamanujanSelberg.up K p'
    refine ⟨f', hfn.trans hn, fun v a ha => ?_⟩
    have h1 := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k f.n f.φ π v hl).1 a ha
    have h2 := hf (pl v) ((hv v).1.2 h1.1)
    have h3 := (hv v).2.1 h1.1
    convert h2 using 1
    exact (h3.trans h1.2).symm
  refine ⟨pl, hpl, fun S hS => ?_⟩
  choose F hn hF using key
  refine ⟨⟨S.r, fun i => F (S.f i), fun _ => 0⟩, ?_, fun _ => rfl, fun v a ⟨b, hb, e⟩ => ⟨b, fun i => hF _ v _ (hb i), ?_⟩⟩
  · simp [RamanujanSelberg.RealIsobaricSum.rank, hn]
  · rw [e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hS i]
end AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial CategoryTheory
open EllipticTateModule (normOfPlaceUnder)
open scoped Classical MonObj Pointwise
noncomputable section
namespace AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
def s0 : ℚ ≃+* (⊥ : Fld) := (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
abbrev m0 : 𝓞 ℚ →+* 𝓞 (⊥ : Fld) := RingOfIntegers.mapRingHom (s0 : ℚ →+* (⊥ : Fld))
theorem m0_surj : Function.Surjective m0 :=
  (RingOfIntegers.mapRingEquiv s0).surjective
theorem m0_alg (x : 𝓞 ℚ) : algebraMap (𝓞 (⊥ : Fld)) Zb (m0 x) = algebraMap (𝓞 ℚ) Zb x := by
  apply RingOfIntegers.ext
  exact DFunLike.congr_fun (RingHom.ext_rat (((⊥ : Fld).val : (⊥ : Fld) →+* Qb).comp (s0 : ℚ →+* (⊥ : Fld))) (algebraMap ℚ Qb)) (x : ℚ)
theorem under_m0 (P : Ideal Zb) : P.under (𝓞 ℚ) = (P.under (𝓞 (⊥ : Fld))).comap m0 := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap, m0_alg]
theorem nrm (P : Ideal Zb) : normOfPlaceUnder ⊥ P = Ideal.absNorm (P.under (𝓞 ℚ)) := by
  rw [under_m0, Ideal.absNorm_apply, Submodule.cardQuot_apply, normOfPlaceUnder]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s0)
    (Ideal.map_comap_of_surjective m0 m0_surj _).symm).toEquiv.symm
theorem top_gal (g : G) : g ∈ Gal ⊥ := by
  show g ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes q
theorem frob_conj {P : Ideal Zb} {g φ : G} (h : IsFrob ⊥ P φ) (hu : (g • P).under (𝓞 (⊥ : Fld)) = P.under (𝓞 (⊥ : Fld))) :
    IsFrob ⊥ (g • P) (g * φ * g⁻¹) := by
  refine ⟨top_gal _, fun x => ?_⟩
  rw [hu]
  have h1 := (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P)).2 (h.2 (g⁻¹ • x))
  simpa [smul_sub, smul_pow', mul_smul] using h1
theorem two_prime {P : Ideal Zb} (hP : P.IsPrime) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
  by_cases h : ((2 : ℕ) : Zb) ∈ P
  · refine ⟨3, Nat.prime_three, fun h' => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have := P.sub_mem h' h
    rwa [show ((3 : ℕ) : Zb) - ((2 : ℕ) : Zb) = 1 by norm_num] at this
  · exact ⟨2, Nat.prime_two, h⟩
theorem hom_conj {H : Type} [Group H] (r : G → H) (m : ∀ a b, r (a * b) = r a * r b) (g φ : G) :
    r (g * φ * g⁻¹) = r g * r φ * (r g)⁻¹ := by
  have one : r 1 = 1 := by
    have := m 1 1
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have inv : r g⁻¹ = (r g)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← m, inv_mul_cancel, one])
  rw [m, m, inv]
theorem charpoly_conj_generalLinear {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (a b : GL n R) :
    (a * b * a⁻¹).val.charpoly = b.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj a b.val
theorem rho_conj {S : Sys} (h : S.Ok) (l : ℕ) [Fact l.Prime] (g φ : G) :
    (S.ρ l (g * φ * g⁻¹)).val.charpoly = (S.ρ l φ).val.charpoly := by
  rw [hom_conj (S.ρ l) (fun a b => h.hom l a (Subgroup.mem_top a) b (Subgroup.mem_top b))]
  exact charpoly_conj_generalLinear _ _
theorem q_eq {S : Sys} (h : S.Ok) {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) (o : Off S.B P) (o' : Off S.B P')
    (hu : P.under (𝓞 (⊥ : Fld)) = P'.under (𝓞 (⊥ : Fld))) : S.Q P = S.Q P' := by
  obtain ⟨g, -, rfl⟩ := trans_primes ⊥ P P' hu
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  obtain ⟨l, hl, hlP⟩ := two_prime hP.isPrime
  haveI : Fact l.Prime := ⟨hl⟩
  have hlP' : (l : Zb) ∉ g • P := fun hm => hlP (by
    have := (Ideal.smul_mem_pointwise_smul_iff (a := g) (S := P) (x := (l : Zb))).1 (by
      rwa [show g • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb g) l])
    exact this)
  have c1 := (h.frob l P hP o hlP).2 φ hφ
  have c2 := (h.frob l _ hP' o' hlP').2 _ (frob_conj hφ hu.symm)
  rw [rho_conj h, c1] at c2
  exact Polynomial.map_injective _ Int.cast_injective c2
theorem hasCharpoly_of_equiv {A : Over (AlgebraicGeometry.Spec (.of ℚ))} [GrpObj A] {M : Type} [AddCommGroup M] (e : Additive (Pts A) ≃+ M)
    {φ : Module.End ℤ M} {σ : Γ} (h : ∀ x, e (.ofMul (act σ x)) = φ (e (.ofMul x))) {f : ℤ[X]} {n : ℕ} (H : HasTorsionCharpoly φ f n) :
    HasCharpoly A n σ f := by
  obtain ⟨E, T, inj, sur, tor, ha, hc⟩ := H
  have key : ∀ x : Pts A, x ^ n = 1 ↔ n • e (.ofMul x) = 0 := fun x => by
    rw [← map_nsmul, ← ofMul_pow, EmbeddingLike.map_eq_zero_iff]
    exact ⟨fun h => by rw [h]; rfl, fun h => h⟩
  refine ⟨fun a => (e.symm (E a)).toMul, T, fun a b hab => inj (e.symm.injective (Additive.toMul.injective hab)), ?_,
    fun a b => by simp [map_add], fun a => ?_, hc⟩
  · ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, key]
    constructor
    · rintro ⟨a, rfl⟩
      simpa using tor a
    · intro hx
      obtain ⟨a, ha⟩ := sur _ hx
      exact ⟨a, by simp [ha]⟩
  · apply Additive.ofMul.injective
    apply e.injective
    rw [h]
    simp [ha]
end AbelianSurfaceModularity.IsobaricTransportTorsionCharpoly
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial CategoryTheory Filter
open EllipticTateModule (normOfPlaceUnder IsComplexConjugation₄)
open scoped Classical MonObj Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace IsobaricTransportTorsionCharpoly
theorem under_iff {pl : RamanujanSelberg.Pl (⊥ : Fld) ≃ RamanujanSelberg.Pl ℚ}
    (hpl : ∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (s0 : ℚ →+* (⊥ : Fld)) x ∈ v.asIdeal)
    (u : RamanujanSelberg.Pl (⊥ : Fld)) (P : Ideal Zb) : P.under (𝓞 ℚ) = (pl u).asIdeal ↔ P.under (𝓞 (⊥ : Fld)) = u.asIdeal := by
  have c : (pl u).asIdeal = u.asIdeal.comap m0 := Ideal.ext fun x => (hpl u x)
  rw [under_m0, c]
  exact ⟨fun h => Ideal.comap_injective_of_surjective m0 m0_surj h, fun h => by rw [h]⟩
theorem poly {W : ℂ[X]} {a : Multiset ℂ} {t : ℂ} (hm : W.Monic) (h : a.map (fun z : ℂ => t ^ 1 * z) = W.roots) :
    W = (a.map fun z : ℂ => X - C (t * z)).prod := by
  calc W = (W.roots.map fun z => X - C z).prod := (IsAlgClosed.splits W).eq_prod_roots_of_monic hm
    _ = _ := by
      rw [← h, Multiset.map_map]
      simp only [Function.comp_def, pow_one]
theorem modular_of_system_modular (hB : T.AbelianBaseChangeBasics) {A : Over (AlgebraicGeometry.Spec (.of ℚ))} [GrpObj A] (A' : AV ℚ 2)
    (e : Additive (Pts A) ≃+ A'.Pt Qb) (he : ∀ σ x, e (.ofMul (act σ x)) = A'.act σ (e (.ofMul x))) (S : Sys) (hok : S.Ok)
    (b : ∀ (l : ℕ) [Fact l.Prime], Module.Basis (Fin 4) ℤ_[l] (TateModule l (A'.Pt Qb)))
    (hρ : ∀ (l : ℕ) [Fact l.Prime] g, (S.ρ l g).val = mat (b l) (A'.act g)) (hMd : S.IsModularSystem) : Modular A := by
  obtain ⟨l, hl, jj, S₀, u₀, r₀, B, hS₀⟩ := hMd
  obtain ⟨pl, hpl, hT⟩ := exists_isobaric_transport_satake s0
  obtain ⟨S', r', u', hs⟩ := hT S₀ u₀
  refine ⟨S', r'.trans r₀, u', ?_⟩
  let D : Finset ℕ := (B ∪ S.B ∪ {l}).filter Nat.Prime
  have hN : ((∏ p ∈ D, p : ℕ) : 𝓞 ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun p hp => (Finset.mem_filter.1 hp).2.ne_zero
  have hv : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ((∏ p ∈ D, p : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
    have := (Ideal.finite_factors (I := Ideal.span {((∏ p ∈ D, p : ℕ) : 𝓞 ℚ)}) (by simpa using hN)).compl_mem_cofinite
    filter_upwards [this] with v h h'
    exact h (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h'))
  filter_upwards [hv] with v hv
  have hoff : ∀ Q : Ideal Zb, Q.under (𝓞 ℚ) = v.asIdeal → Off (B ∪ S.B ∪ {l}) Q := fun Q hQ p hp hpp hm => hv (by
    rw [← hQ, Ideal.under_def, Ideal.mem_comap, map_natCast]
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem id (Finset.mem_filter.2 ⟨hp, hpp⟩ : p ∈ D)
    simp only [id] at hc
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hm)
  have hvp : ∀ Q : Ideal Zb, Q.under (𝓞 ℚ) = v.asIdeal ↔ Q.under (𝓞 (⊥ : Fld)) = (pl.symm v).asIdeal := fun Q => by
    have := under_iff hpl (pl.symm v) Q
    rwa [Equiv.apply_symm_apply] at this
  obtain ⟨P, hPm, hPu⟩ := WeilDeligneTheory.exists_over (⊥ : Fld) (pl.symm v)
  have hPv := (hvp P).2 hPu
  have oP := hoff P hPv
  obtain ⟨φ, hφ⟩ := exists_frob ⊥ P
  have oB : Off B P := fun p hp => oP p (by simp [hp])
  have oS : ∀ Q : Ideal Zb, Q.under (𝓞 ℚ) = v.asIdeal → Off S.B Q := fun Q hQ p hp => hoff Q hQ p (by simp [hp])
  have hlP : (l : Zb) ∉ P := oP l (by simp) hl.out
  obtain ⟨a, ha, hr⟩ := hS₀ P hPm oB φ hφ
  have hu : TotallyRealModularity.pl ⊥ P hPm = pl.symm v := HeightOneSpectrum.ext hPu
  rw [hu] at ha
  have hsat : S'.HasIsobaricSatakeParameters v a := by simpa using hs _ a ha
  have hcp := (hok.frob l P hPm (oS P hPv) hlP).2 φ hφ
  have hW : ((up (S.ρ l) φ).val.charpoly.map jj.toRingHom) = (S.Q P).map (Int.castRingHom ℂ) := by
    have : (up (S.ρ l) φ).val = (S.ρ l φ).val.map (zq l) := rfl
    rw [this, Matrix.charpoly_map, hcp, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hq : RamanujanSelberg.q v = (normOfPlaceUnder ⊥ P : ℝ) := by rw [nrm, hPv]; rfl
  refine ⟨a, S.Q P, hsat, ?_, fun P' σ n hP' hun hfr hn => ?_⟩
  · rw [hq]
    exact poly (((hok.pol P hPm (oS P hPv)).1).map _) (by rw [← hW]; exact hr)
  have hm' : P'.IsMaximal := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P'
    (by have := v.isMaximal; rw [← hun] at this; exact this)
  have oS' := oS P' hun
  rw [q_eq hok hPm hm' (oS P hPv) oS' (hPu.trans ((hvp P').1 hun).symm)]
  have hσ : IsFrob ⊥ P' σ := ⟨top_gal σ, fun x => by
    have : Nat.card (𝓞 (⊥ : Fld) ⧸ P'.under (𝓞 (⊥ : Fld))) = Ideal.absNorm v.asIdeal := by rw [← hun]; exact nrm P'
    rw [this]; exact hfr x⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  refine hasCharpoly_of_equiv e (he σ) (hc_all _ _ n hn0 fun l' hl' hd _ => ⟨(hB ℚ 2 A' Qb).2.2.2.2.1 l' hl' (Nat.cast_ne_zero.2 hl'.ne_zero),
    b l', ?_⟩)
  have hlP' : (l' : Zb) ∉ P' := fun h => hn (by
    obtain ⟨c, rfl⟩ := hd
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h)
  rw [← hρ]
  exact (hok.frob l' P' hm' oS' hlP').2 σ hσ
theorem mat_mul {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l M))
    (φ ψ : Module.End ℤ M) : mat b (φ * ψ) = mat b φ * mat b ψ := by
  rw [mat, mat, mat, map_mul]
  exact LinearMap.toMatrix_mul _ _ _
theorem mat_comm {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ_[l] (TateModule l M))
    (φ ψ : Module.End ℤ M) (h : ∀ (n : ℕ) x, (l ^ n) • x = 0 → φ (ψ x) = ψ (φ x)) :
    mat b φ * mat b ψ = mat b ψ * mat b φ := by
  rw [← mat_mul, ← mat_mul]
  refine congrArg (LinearMap.toMatrix b b) (?_ : TateModule.rep l M (Module.End ℤ M) (φ * ψ) = _)
  refine LinearMap.ext fun x => Subtype.ext (funext fun n => ?_)
  exact h n _ (by rw [← natCast_zsmul]; exact TateModule.torsion x n)
end IsobaricTransportTorsionCharpoly
open IsobaricTransportTorsionCharpoly
theorem e3 (hS : T.SystemFromGeometry) (hG : T.GroupObjectToAbelianVariety) (hU : T.NilpotentGivesRealProjector) (hB : T.AbelianBaseChangeBasics) : T.E3 := fun I A _ hA ⟨L, fd, hc⟩ => by
  obtain ⟨A', e, he, -⟩ := hG A hA
  obtain ⟨S, b, i, hok, -, -, -, hb⟩ := hS A'
  refine modular_of_system_modular hB A' e he S hok b (fun l _ g => (hb l).1 g) (I S hok ⟨L, fd, fun l _ g hg h hh => ?_⟩)
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, (hb l).1, (hb l).1]
  refine mat_comm _ _ _ fun n x hx => ?_
  obtain ⟨y, rfl⟩ := e.surjective x
  have hy : IsOfFinOrder y.toMul := isOfFinOrder_iff_pow_eq_one.2 ⟨l ^ n, pow_pos (Fact.out : l.Prime).pos n, by
    rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at hx
    exact hx⟩
  have t : ∀ (g h : G) (y : Pts A), e (.ofMul (act g (act h y))) = A'.act g (A'.act h (e (.ofMul y))) := fun g h y => by
    rw [he, he]
  rw [show y = .ofMul y.toMul from rfl, ← t, ← t, hc g hg h hh _ hy]
theorem e4 (hS : T.SystemFromGeometry) (hG : T.GroupObjectToAbelianVariety) (hU : T.NilpotentGivesRealProjector) (hB : T.AbelianBaseChangeBasics) : T.E4 := fun I A _ hA hE => by
  obtain ⟨A', e, he, hR⟩ := hG A hA
  obtain ⟨c, φ, hc, hφ, hcm, hne⟩ := hR hE
  obtain ⟨ψ, hψ, hψc, hψn⟩ := hU A' c φ hc hφ hcm hne
  obtain ⟨S, b, i, hok, -, hr, -, hb⟩ := hS A'
  obtain ⟨x, rfl⟩ := (hr ψ).1 hψ
  refine modular_of_system_modular hB A' e he S hok b (fun l _ g => (hb l).1 g) (I S c x hok ⟨hc, ?_, fun m hn => hψn m ?_⟩)
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply hok.inj 2
    have h1 := hok.eqv 2 c x
    have h2 : (S.ρ 2 c).val * S.τ 2 x = S.τ 2 x * (S.ρ 2 c).val := by
      rw [(hb 2).1, (hb 2).2, ← mat_mul, ← mat_mul, hψc]
    rw [h2] at h1
    exact (Units.mul_left_inj (S.ρ 2 c)).1 h1
  · have := hn.map i
    simpa using this
end AbelianSurfaceModularity
end
end
