import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.HeckeCharacterSatake
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.QuadraticHeckeCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k : Fld} [NumberField k]

theorem ex_cyc (χ : Hecke k) (h2 : ∀ x, χ.χ x ^ 2 = 1) (hn : ∃ x, χ.χ x ≠ 1) :
    ∃ (k' : Fld) (_ : NumberField k') (s : G) (σ : k' ≃+* k'), CycExt k k' 2 s σ χ := by
  obtain ⟨c, N, fN, hN, art⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf χ two_pos h2
  have cc : Continuous c := AutomorphicRepresentationsGL.cont_fin fN hN
  have spec : ∀ a g, WeilDeligneTheory.globalArtinMap₂ k a = toAb g → χ.χ a = (c g)⁻¹ := fun a g e => by
    rw [art a, WeilDeligneTheory.F.hecke_spec cc a g e]
  have c2 : ∀ g, c g ^ 2 = 1 := fun g => by
    obtain ⟨a, e⟩ := LocalCoefficients.Gal.phi_surj ClassFieldsTheory.classFieldTheory_of_reciprocity g
    have := h2 a
    rw [spec a g e, inv_pow, inv_eq_one] at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s, c s ≠ 1 := by
    obtain ⟨a, ha⟩ := hn
    obtain ⟨g, e⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ k a)
    refine ⟨g, fun h => ha ?_⟩
    rw [spec a g e, h, inv_one]
  have pm : ∀ g, c g = 1 ∨ c g = -1 := fun g => by
    have := congrArg Units.val (c2 g)
    have e : ((c g : ℂˣ) : ℂ) * (c g : ℂ) = 1 := by simpa [sq] using this
    exact (mul_self_eq_one_iff.1 e).imp (fun h => Units.ext h) (fun h => Units.ext (by simpa using h))
  have ind : c.ker.index = 2 := by
    have hs' : c s = -1 := (pm s).resolve_left hs
    refine Subgroup.index_eq_two_iff.2 ⟨s, fun b => ?_⟩
    simp only [MonoidHom.mem_ker, map_mul, hs']
    rcases pm b with e | e <;> simp [e]
  let H : Subgroup G := c.ker.map (Gal k).subtype
  have hH : ∀ g : Gal k, (g : G) ∈ H ↔ c g = 1 := fun g => by
    simp [H, Subgroup.mem_map]
  obtain ⟨L, nf, kL, eL⟩ := ClassFieldsTheory.G.exists_sub (k := k) (N := N ⊔ k) inferInstance H
    (by rintro _ ⟨g, -, rfl⟩; exact g.2) (fun g hg => by
      have a : g ∈ Gal k := Gal_anti le_sup_right hg
      exact (hH ⟨g, a⟩).2 (hN _ (Gal_anti le_sup_left hg)))
  have mem : ∀ g : Gal k, c g = 1 ↔ (g : G) ∈ Gal L := fun g => by rw [eL, hH]
  have nm : GalOver k L := ⟨kL, fun g hg h hh => by
    have hk : h ∈ Gal k := Gal_anti kL hh
    have := (mem ⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩).1 (by
      have e : (⟨g * h * g⁻¹, mul_mem (mul_mem hg hk) (inv_mem hg)⟩ : Gal k) = ⟨g, hg⟩ * ⟨h, hk⟩ * ⟨g, hg⟩⁻¹ := rfl
      rw [e, map_mul, map_mul, (mem ⟨h, hk⟩).2 hh, map_inv]; simp)
    exact this⟩
  have idx : (Gal L).relIndex (Gal k) = 2 := by
    have : (Gal L).subgroupOf (Gal k) = c.ker := by
      ext g; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, mem]
    rw [Subgroup.relIndex, this, ind]
  obtain ⟨t, σ, η, C⟩ := CMBaseChange.cyc_of kL Nat.prime_two nm idx
  exact ⟨L, nf, t, σ, { C with eta := ⟨c, fun g => (mem g), art⟩ }⟩

theorem sq_one (χ : Hecke k) (v0 : AutomorphicTensorProduct.Pl k) (u : χ.cusp.Unitary)
    (h : ∀ᶠ v in cofinite, ∀ a ∈ AutomorphicTensorProduct.sat (χ.cusp.loc v), a ^ 2 = 1) (x) : χ.χ x ^ 2 = 1 := by
  have hs : ∀ᶠ v in cofinite, AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (χ.pow 2).cusp one_pos} : AutomorphicTensorProduct.Isob k) v =
      AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf (Hecke.one k).cusp one_pos} : AutomorphicTensorProduct.Isob k) v := by
    filter_upwards [ArtinSatoTate.HeckeCharacterSatake₂.sat_char v0 χ, ArtinSatoTate.HeckeCharacterSatake₂.sat_char v0 (χ.pow 2), h] with v h1 h2 h3
    have hn : ‖((SymplecticTransfer.unif v : (AdelicSymplecticBasics.Fv k v)ˣ) : AdelicSymplecticBasics.Fv k v)‖ = (SymplecticTransfer.qv v)⁻¹ := SymplecticTransfer.norm_unif v
    have a := h3 _ (by rw [h1 _ hn]; exact Multiset.mem_singleton_self _)
    simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    have b : (((χ.pow 2).χ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂˣ) : ℂ) = 1 := by simpa [Hecke.pow] using a
    rw [h2 _ hn, (AutomorphicTensorProduct.one_sat AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v).2, b]
  have U1 : (χ.pow 2).cusp.Unitary := Hecke.unitary_of _ (by
    have := (Hecke.unitary_iff χ).1 u (aI 1); simp [Hecke.pow, this])
  have := AutomorphicTensorProduct.TensorProductFromCohomology.SP_unitaryIsobaricStrongMultiplicityOne k _ _ (fun π hπ => by
    rw [Multiset.mem_singleton] at hπ; subst hπ; exact U1) (fun π hπ => by
    rw [Multiset.mem_singleton] at hπ; subst hπ; exact AutomorphicTensorProduct.one_unit) hs
  have c1 := congrArg Subtype.val (Multiset.singleton_inj.1 this)
  have e1 : (χ.pow 2).cusp = (Hecke.one k).cusp := eq_of_heq (Sigma.mk.inj c1).2
  have o := congrArg Hecke.χ (Hecke.cusp_inj e1)
  simpa [Hecke.pow, Hecke.one] using congrArg (· x) o

theorem fld_cyc (χ : Hecke k) (u : χ.cusp.Unitary)
    (h : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (χ.cusp.loc v) = {1} ∨ AutomorphicTensorProduct.sat (χ.cusp.loc v) = {-1})
    (hn : ¬ ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (χ.cusp.loc v) = {1}) :
    ∃ (k' : Fld) (_ : NumberField k') (s : G) (σ : k' ≃+* k'), CycExt k k' 2 s σ χ := by
  obtain ⟨v0, -⟩ := (Filter.not_eventually.1 hn).exists
  refine ex_cyc χ (sq_one χ v0 u (h.mono fun v e a ha => ?_)) ?_
  · rcases e with e | e <;> rw [e, Multiset.mem_singleton] at ha <;> simp [ha]
  · by_contra c
    push Not at c
    have : χ = Hecke.one k := Hecke.ext' fun x => by simp [c x, Hecke.one]
    exact hn (.of_forall fun v => by rw [this]; exact (AutomorphicTensorProduct.one_sat AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v).2)

theorem sat_inert {k' : Fld} [NumberField k'] {s : G} {σ : k' ≃+* k'} {χ : Hecke k} (C : CycExt k k' 2 s σ χ) :
    ∀ᶠ v in cofinite, (∀ w w' : AutomorphicTensorProduct.Pl k', AutomorphicTensorProduct.und C.le w = v → AutomorphicTensorProduct.und C.le w' = v → w = w') →
      AutomorphicTensorProduct.sat (χ.cusp.loc v) = {-1} := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v hu hone
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ C.le v
  rcases TotallyRealFunctoriality.sgn C hu hw with ⟨-, sp, -⟩ | ⟨-, -, a⟩
  · exfalso
    have h1 : {w | AutomorphicTensorProduct.und C.le w = v}.ncard = 2 :=
      (show _ = _ from sp).trans (AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two)
    have h2 : {w | AutomorphicTensorProduct.und C.le w = v}.Subsingleton := fun a ha b hb => hone a b ha hb
    have : Finite {w | AutomorphicTensorProduct.und C.le w = v} := h2.finite
    have := Set.ncard_le_one_iff_subsingleton.2 h2
    omega
  · rw [PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ hu]
    exact congrArg (fun z : ℂ => ({z} : Multiset ℂ)) a
end TotallyRealModularity.QuadraticHeckeCharacter
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.QuadraticHeckeCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL

theorem one_over {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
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

theorem _root_.TotallyRealModularity.quad : Quad := fun F _ _ η h1 hs hn => by
  let f : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let σ : k ≃+* F := (AlgEquiv.ofInjectiveField f).symm.toRingEquiv
  have fdk : FiniteDimensional ℚ k := (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  have nk : NumberField k := { to_finiteDimensional := fdk }
  obtain ⟨pl, hpl, H⟩ := RamanujanSelberg.tr k F σ
  obtain ⟨π, r1, -, hπ⟩ := H η
  obtain ⟨c, hc, uc, -⟩ := UC.rank_one π (r1.trans h1)
  obtain ⟨p, h0, hu⟩ := π
  obtain rfl : p = ⟨1, c.cusp⟩ := hc
  have T : Tendsto pl cofinite cofinite := pl.injective.tendsto_cofinite
  have T' : Tendsto pl.symm cofinite cofinite := pl.symm.injective.tendsto_cofinite
  have eq1 : ∀ᶠ v : Pl F in cofinite, AutomorphicTensorProduct.sat (c.cusp.loc (pl v)) = RamanujanSelberg.sat η v :=
    (T.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae c)).mono fun v u =>
      (hπ v).2.1 ((hπ v).1.1 ((LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc c _)).2 u))
  have A : ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (c.cusp.loc v) = {1} ∨ AutomorphicTensorProduct.sat (c.cusp.loc v) = {-1} := by
    filter_upwards [T'.eventually (eq1.and hs)] with v e
    obtain ⟨a, b⟩ := e
    rw [pl.apply_symm_apply] at a
    rwa [a]
  have B : ¬ ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (c.cusp.loc v) = {1} := fun e => hn (by
    filter_upwards [T.eventually e, eq1] with v a b
    rw [← b]; exact a)
  obtain ⟨k', nf, s, τ, C⟩ := fld_cyc c uc A B
  letI alg : Algebra F k' := ((incl C.le).comp (σ.symm : F →+* k)).toAlgebra
  refine ⟨k', inferInstance, nf, alg, ?_, ?_⟩
  · have hf := AutomorphicTensorProduct.finrank_cyc C Nat.prime_two
    letI := (incl C.le).toAlgebra
    rw [← hf]
    exact Algebra.finrank_eq_of_equiv_equiv σ.symm (RingEquiv.refl ↥k') (by ext; rfl)
  · have key : ∀ (v : Pl F) (w : Pl k'), AutomorphicTensorProduct.und C.le w = pl v → ∀ x ∈ v.asIdeal,
        algebraMap (𝓞 F) (𝓞 k') x ∈ w.asIdeal := fun v w e x hx => by
      let y : 𝓞 k := RingOfIntegers.mapRingHom (σ.symm : F →+* k) x
      have hy : y ∈ (pl v).asIdeal := (hpl v y).2 (by
        convert hx using 1
        ext
        simp [y])
      rw [BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 e] at hy
      exact hy
    filter_upwards [T.eventually (sat_inert C), eq1] with v a b hp
    rw [← b]
    exact a fun w w' e e' => one_over v hp w w' (key v w e) (key v w' e')
end TotallyRealModularity.QuadraticHeckeCharacter
end
end
