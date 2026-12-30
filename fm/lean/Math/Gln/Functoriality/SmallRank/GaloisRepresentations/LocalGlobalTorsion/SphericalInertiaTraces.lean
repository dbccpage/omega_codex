import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace ModularityOverCMFields.SphericalInertiaTrace
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem t_eq {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} (hF : LocalGlobalTorsion.Fam H T n x t r val)
    (fd : FiniteDimensional ℚ_[l] E) {a b : G} (ha : a ∈ H) (hb : b ∈ H)
    (h : ∀ j, (r j a).val.trace = (r j b).val.trace) : t a = t b := by
  obtain ⟨B, _, u, v, c, vi⟩ := LocalGlobalTorsion.T.exists_inj T fd
  let Q : MvPolynomial (X ⊕ H) (Ol l) :=
    MvPolynomial.X (Sum.inr ⟨a, ha⟩) - MvPolynomial.X (Sum.inr ⟨b, hb⟩)
  have e := hF.clo B u v c Q fun j => by
    simp only [Q, map_sub, MvPolynomial.eval_X, Sum.elim_inr]
    exact sub_eq_zero.2 (h j)
  simp only [Q, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Sum.elim_inr] at e
  exact vi (sub_eq_zero.1 e)

theorem t_one {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} (hF : LocalGlobalTorsion.Fam H T n x t r val)
    (fd : FiniteDimensional ℚ_[l] E) : t 1 = n := by
  obtain ⟨B, _, u, v, c, vi⟩ := LocalGlobalTorsion.T.exists_inj T fd
  let Q : MvPolynomial (X ⊕ H) (Ol l) :=
    MvPolynomial.X (Sum.inr (1 : H)) - MvPolynomial.C (n : Ol l)
  have e := hF.clo B u v c Q fun j => by
    have h1 : r j 1 = 1 := by
      have := (hF.rep j).1 1 H.one_mem 1 H.one_mem
      rw [mul_one] at this
      exact left_eq_mul.1 this
    simp [Q, h1]
  simp only [Q, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Sum.elim_inr, map_natCast] at e
  apply vi
  rw [map_natCast]
  simpa using sub_eq_zero.1 e
end ModularityOverCMFields.SphericalInertiaTrace

namespace LocalGlobalTorsion.T.TwistedTraceFamily
theorem tOne_holds : TraceOneEqFour := by
  intro l _ ι E E' F _ _ D c w₀ X θ R Θ J r σ t fd _ hG
  simpa using ModularityOverCMFields.SphericalInertiaTrace.t_one hG.fam fd

theorem traceInertiaInvariance_holds : TraceInertiaInvariant := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R Θ J r σ t v P n g hP hG hv hl hcl hO hn hg
  refine ModularityOverCMFields.SphericalInertiaTrace.t_eq hG.fam hP.fd (mul_mem hg hn.2) hg fun j => ?_
  obtain ⟨Pi, -, -, sp, -, -, -, -, fr⟩ := hG.pi j
  have h0 : v ≠ w₀ := fun e => hl (e ▸ hP.w0)
  have h1 : v ≠ cP (E := F) w₀ := fun e => hcl (by
    have h2 : cP (E := F) (cP (E := F) w₀) = w₀ := AutomorphyLiftingStatement.cPl_cPl w₀
    rw [e, h2]; exact hP.w0)
  have hu := (fr v ⟨P, hO.1, hO.2.symm⟩ hl (sp v hv h0 h1)).1 n hn
  rw [(hG.fam.rep j).1 g hg n hn.2, hu, mul_one]
end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace ModularityOverCMFields.CyclotomicCharacterNearOne

theorem under_smul_of_mem_gal {L : Fld} [NumberField L] {g : G} (hg : g ∈ Gal L) (P : Ideal Zb) :
    (g • P).under (𝓞 L) = P.under (𝓞 L) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : g⁻¹ • (algebraMap (𝓞 L) Zb x) = algebraMap (𝓞 L) Zb x := by
    apply NumberField.RingOfIntegers.ext
    exact mem_Gal.1 (inv_mem hg) _ (x : L).2
  rw [e]

theorem conj_mem_inertia_smul₁₁ {s n : G} {P : Ideal Zb} (h : n ∈ Ine P) : s * n * s⁻¹ ∈ Ine (s • P) := by
  intro x
  show (s * n * s⁻¹) • x - x ∈ s • P
  have := Ideal.smul_mem_pointwise_smul s _ P (h (s⁻¹ • x))
  have e : s • (n • s⁻¹ • x - s⁻¹ • x) = (s * n * s⁻¹) • x - x := by
    rw [smul_sub, smul_inv_smul, mul_smul, mul_smul]
  rwa [e] at this

section conj
variable {F : Fld} [NumberField F] [IsCMField F] {s : G}

theorem conj_mem (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hk : s ∉ Gal F) {g : G} (hg : g ∈ Gal F) :
    s * g * s⁻¹ ∈ Gal F := by
  rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal F] at hs
  refine mem_Gal.2 fun x hx => ?_
  have h1 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq F (inv_mem hs) (fun e => hk (by simpa using inv_mem e)) ⟨x, hx⟩
  have h2 : (s * g * s⁻¹) x = s (g (s⁻¹ x)) := rfl
  have h3 : s (s⁻¹ x) = x := by
    show (s * s⁻¹) x = x
    simp
  rw [h2, h1, mem_Gal.1 hg _ (Subtype.prop _), ← h1, h3]

theorem conj_iff (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hk : s ∉ Gal F) (g : G) :
    g ∈ Gal F ↔ s * g * s⁻¹ ∈ Gal F :=
  ⟨conj_mem hs hk, fun h => by
    simpa [mul_assoc] using conj_mem (inv_mem hs) (fun e => hk (by simpa using inv_mem e)) h⟩

theorem sq_mem (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hk : s ∉ Gal F) : s * s ∈ Gal F := by
  have hs' := hs
  rw [← PolarisedDeformation.kb.maximalReal_eq_maximalReal F] at hs'
  refine mem_Gal.2 fun x hx => ?_
  have h1 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq F hs' hk ⟨x, hx⟩
  have h2 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq F hs' hk (IsCMField.complexConj F ⟨x, hx⟩)
  have h3 : (s * s) x = s (s x) := rfl
  rw [h3, h1, h2, IsCMField.complexConj_apply_apply]
end conj

section eps
variable {l : ℕ} [Fact l.Prime] (E : Cf l)

theorem integralCyclotomicChar_mul₂ (g h : G) : PolarisedDeformation.integralCyclotomicChar E (g * h) = PolarisedDeformation.integralCyclotomicChar E g * PolarisedDeformation.integralCyclotomicChar E h :=
  Subtype.ext (GaloisComparison.eps_mul l g h)

theorem integralCyclotomicChar_one₂ : PolarisedDeformation.integralCyclotomicChar E 1 = 1 := Subtype.ext (GaloisComparison.eps_one l)

theorem near (n : ℕ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ u ∈ Gal N, ∃ z : OE E, PolarisedDeformation.integralCyclotomicChar E u = 1 + (l : OE E) ^ n * z := by
  have hA : {g : G | ‖eps l g - 1‖ ≤ (l : ℝ) ^ (-(n : ℤ))} ∈ nhds (1 : G) := by
    have hp : (0 : ℝ) < (l : ℝ) ^ (-(n : ℤ)) :=
      zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
    have := (GaloisComparison.eps_cont l).continuousAt (x := (1 : G)) |>.preimage_mem_nhds
      (Metric.closedBall_mem_nhds (eps l 1) hp)
    refine Filter.mem_of_superset this fun g hg => ?_
    simpa [GaloisComparison.eps_one, dist_eq_norm] using hg
  obtain ⟨N, fN, hN⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hA
  refine ⟨N, fN, fun u hu => ?_⟩
  have h1 : ‖eps l u - 1‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := hN hu
  set c : ℤ_[l] := ((cyclotomicCharacter Qb l u.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) with hc
  have e0 : eps l u = algebraMap ℚ_[l] (Ql l) (c : ℚ_[l]) := rfl
  have h2 : ‖c - 1‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := by
    have e1 : eps l u - 1 = algebraMap ℚ_[l] (Ql l) ((c - 1 : ℤ_[l]) : ℚ_[l]) := by
      rw [e0]; simp
    rw [e1, norm_algebraMap'] at h1
    exact h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h2)
  refine ⟨⟨algebraMap ℚ_[l] (Ql l) (a : ℚ_[l]), mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _⟩⟩, Subtype.ext ?_⟩
  have e2 : c = 1 + (l : ℤ_[l]) ^ n * a := by linear_combination -ha
  show eps l u = 1 + (l : Ql l) ^ n * algebraMap ℚ_[l] (Ql l) (a : ℚ_[l])
  rw [e0, e2]
  simp

theorem l_nil (T : CompleteNoetherianLocalAlgebra E) (fin : Finite T.R) : ∃ n : ℕ, algebraMap (OE E) T.R (l : OE E) ^ n = 0 := by
  have : IsArtinianRing T.R := inferInstance
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
  have hm := T.lam (l : OE E) (by simpa using norm_l (l := l))
  refine ⟨n, ?_⟩
  have := Ideal.pow_mem_pow hm n
  rw [hn] at this
  exact this
end eps
end ModularityOverCMFields.CyclotomicCharacterNearOne

namespace LocalGlobalTorsion.T.TwistedTraceFamily
open ModularityOverCMFields.CyclotomicCharacterNearOne

theorem conjF_holds₂ : ConjugationActionOnPlaces := fun F _ _ s hs hk =>
  ⟨fun _ hg => conj_mem hs hk hg, sq_mem hs hk, fun w P o =>
    ⟨by have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hk; rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this; exact this,
      fun _ hφ => AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' inferInstance (conj_iff hs hk) o.1 hφ,
      fun _ hn => ⟨conj_mem_inertia_smul₁₁ hn.1, conj_mem hs hk hn.2⟩⟩⟩

theorem galP_holds : GalP := fun F _ h _ P hh o =>
  ⟨⟨WeilDeligneTheory.max_smul h o.1, (under_smul_of_mem_gal hh P).trans o.2⟩,
    fun _ hn => ⟨conj_mem_inertia_smul₁₁ hn.1, (Gal F).mul_mem ((Gal F).mul_mem hh hn.2) ((Gal F).inv_mem hh)⟩⟩

theorem epsF_holds₂ : CyclotomicCharacterLocallyConstant := fun l _ E T _ fin => by
  refine ⟨fun g => IsUnit.of_mul_eq_one (PolarisedDeformation.integralCyclotomicChar E g⁻¹) (by rw [← integralCyclotomicChar_mul₂, mul_inv_cancel, integralCyclotomicChar_one₂]),
    integralCyclotomicChar_mul₂ E, ?_⟩
  obtain ⟨n, hn⟩ := l_nil E T fin
  obtain ⟨N, fN, hN⟩ := near E n
  refine ⟨N, fN, fun g _ u _ hu => ?_⟩
  obtain ⟨z, hz⟩ := hN u hu
  simp only
  rw [integralCyclotomicChar_mul₂, hz, map_mul, map_add, map_mul, map_pow, hn]
  simp

theorem exS_holds : ExS := fun F _ _ =>
  let ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s F
  ⟨s, PolarisedDeformation.kb.maximalReal_eq_maximalReal F ▸ hs, hk⟩

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace ModularityOverCMFields.ArtinMapInertia
open LocalGlobalTorsion LocalGlobalTorsion.T.TwistedTraceFamily

theorem not_mem {l : ℕ} {F : Fld} [NumberField F] {v : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov v P)
    (hv : v ∉ UnitaryTraceFormula.ovP F l) : (l : Zb) ∉ P := fun h => hv (by
  show (l : 𝓞 F) ∈ v.asIdeal
  rw [← hO.2]
  exact Ideal.mem_comap.2 (by simpa using h))

theorem rc_ne {F : Fld} [NumberField F] {v : Pl F} {P : Ideal Zb} {n : G} (hO : TameTaylorWilesSystems.Ov v P)
    (hn : n ∈ Ine P ⊓ Gal F) : TameTaylorWilesSystems.rc v P n ≠ 0 := fun h => by
  have hr := (TameTaylorWilesSystems.T.rc F v P hO).1 n hn
  rw [h] at hr
  simp at hr

theorem Theta_eq_theta_on_inertia_of_unramified {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
    {c : Pc D E'} {θ : RC F (OE E')} {Θ : G → c.T.Rˣ} {v : Pl F} {P : Ideal Zb} {n : G}
    (hA : IsArtinGaloisCharacter F Θ (c.eta θ)) (hu : c.ψ.Unr v) (hO : TameTaylorWilesSystems.Ov v P) (hn : n ∈ Ine P ⊓ Gal F) :
    (Θ n : c.T.R) = algebraMap (OE E') c.T.R (θ.loc v (TameTaylorWilesSystems.rc v P n) : OE E') := by
  have hl : n ∈ loc F P := TameTaylorWilesSystems.TameInertiaGenerator.W_loc hO (TameTaylorWilesSystems.TameInertiaGenerator.I_W hO hn)
  rw [hA.2.2 v P n hO hl (rc_ne hO hn)]
  simp [Pc.eta, hu _ ((TameTaylorWilesSystems.T.rc F v P hO).1 n hn)]
end ModularityOverCMFields.ArtinMapInertia

namespace LocalGlobalTorsion.T.TwistedTraceFamily
open ModularityOverCMFields.ArtinMapInertia

theorem inertiaCharacterValues_holds (hC : ConjugationActionOnPlaces) : InertV := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ Θ s e v P n hP hA hs hs' he hE hX h1 h2 h3 hO hn
  have hu : c.ψ.Unr v := hP.pc.unr v hX h1
  have hcX : cP (E := F) v ∉ X := fun h => hX (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.xc _ h)
  have hu' : c.ψ.Unr (cP (E := F) v) := hP.pc.unr _ hcX h2
  have hv := (TameTaylorWilesSystems.T.rc F v P hO).1 n hn
  have hε : PolarisedDeformation.integralCyclotomicChar E' n = 1 := Subtype.ext (LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hO.1 (not_mem hO h1) hn.1)
  have hen : e n = 1 := Units.ext (by simpa [hε] using hE n)
  refine ⟨hv, Theta_eq_theta_on_inertia_of_unramified hA hu hO hn, hen, fun hθ => ?_⟩
  obtain ⟨-, -, hc⟩ := hC F s hs hs'
  obtain ⟨hO', -, hi⟩ := hc v P hO
  have hm := hi n hn
  have hT : Θ (s * n * s⁻¹) = 1 := Units.ext (by
    rw [Theta_eq_theta_on_inertia_of_unramified hA hu' hO' hm, hθ _ ((TameTaylorWilesSystems.T.rc F _ _ hO').1 _ hm)]
    simp)
  simp [cjT, hen, hT]

theorem ramEx_holds : RamEx := by
  intro l _ E' F _ _ θ q ⟨n, hn, hpow⟩ hU _
  obtain ⟨y, hy, hne⟩ : ∃ y, Valued.v y = 1 ∧ θ.loc q y ≠ 1 := by
    by_contra h
    exact hU fun y hy => by_contra fun hne => h ⟨y, hy, hne⟩
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  obtain ⟨P, a, b⟩ := CharactersWithLocalConditions.exists_over (k := F) q
  have hO : TameTaylorWilesSystems.Ov q P := ⟨a, congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal b⟩
  obtain ⟨g, hg, hr, hi, -⟩ := (TameTaylorWilesSystems.T.rc F q P hO).2.1 (Units.mk0 y hy0)
  have hr' : TameTaylorWilesSystems.rc q P g = y := hr
  have hun : θ.loc q y ^ n = 1 := by simp only [RC.loc, hy0, dite_false]; exact hpow _
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero l)
  have hd : orderOf (θ.loc q y) ∣ n := orderOf_dvd_of_pow_eq_one hun
  refine ⟨P, g, orderOf (θ.loc q y), _, hO, ⟨hi hy, hg.2⟩, ?_, fun h => hn (h.trans hd),
    (IsPrimitiveRoot.orderOf (θ.loc q y)).map_of_injective (f := Units.coeHom (OE E')) Units.val_injective, ?_⟩
  · have h0 : orderOf (θ.loc q y) ≠ 0 := fun h => hn0.ne' (by simpa [h] using hd)
    have h1 : orderOf (θ.loc q y) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
    omega
  · rw [hr']; rfl
end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace ModularityOverCMFields.CharacterValuesAtFrobenius
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : LocalGlobalTorsion.PGL2HeckeData F E}

theorem loc_units {A : Type} [CommRing A] (η : LocalGlobalTorsion.RC F A) (w : Pl F) (x y : (Fv w)ˣ) :
    η.loc w ((x * y : (Fv w)ˣ) : Fv w) = η.loc w (x : Fv w) * η.loc w (y : Fv w) := by
  have e : ∀ z : (Fv w)ˣ, η.loc w (z : Fv w) = η.η (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w z).2 := fun z => by
    rw [LocalGlobalTorsion.RC.loc, dif_neg z.ne_zero]
    congr 3
    exact Units.ext rfl
  rw [e, e, e, AutomorphicRepresentationsGL.localIdeleInclusion_mul, Prod.snd_mul, map_mul]

theorem loc_eq {A : Type} [CommRing A] (η : LocalGlobalTorsion.RC F A) {w : Pl F} (hU : η.Unr w) (x y : (Fv w)ˣ)
    (h : Valued.v (x : Fv w) = Valued.v (y : Fv w)) : η.loc w (x : Fv w) = η.loc w (y : Fv w) := by
  have hv : Valued.v (((x⁻¹ * y : (Fv w)ˣ)) : Fv w) = 1 := by
    rw [Units.val_mul, map_mul, ← h, ← map_mul, Units.inv_mul, map_one]
  have e := loc_units η w x (x⁻¹ * y)
  rw [mul_inv_cancel_left, hU _ hv, mul_one] at e
  exact e.symm

theorem not_mem (w : Pl F) {P : Ideal Zb} (hOv : TameTaylorWilesSystems.Ov w P) (hl : w ∉ UnitaryTraceFormula.ovP F l) : (l : Zb) ∉ P := by
  intro h
  apply hl
  change (l : 𝓞 F) ∈ w.asIdeal
  rw [← hOv.2]
  exact Ideal.mem_comap.2 (by simpa using h)

theorem eps_q {w : Pl F} {P : Ideal Zb} {φ : G} (hOv : TameTaylorWilesSystems.Ov w P) (hl : w ∉ UnitaryTraceFormula.ovP F l)
    (hφ : IsFrob F P φ) : PolarisedDeformation.integralCyclotomicChar E' φ⁻¹ * (LocalGlobalTorsion.qw w : OE E') = 1 := by
  have e := LocalLiftingRing.B.eps_mul (l := l) φ⁻¹ φ
  rw [inv_mul_cancel, LocalLiftingRing.B.eps_frob hOv.1 (not_mem w hOv hl) hφ] at e
  have q : GaloisComparison.qq F P = LocalGlobalTorsion.qw w := by rw [GaloisComparison.qq, hOv.2]; rfl
  rw [q] at e
  refine Subtype.ext ?_
  simpa [PolarisedDeformation.integralCyclotomicChar, GaloisComparison.eps_one] using e.symm

theorem theta_frob {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {c : LocalGlobalTorsion.Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}
    {θ : LocalGlobalTorsion.RC F (OE E')} {Θ : G → c.T.Rˣ} {w : Pl F} {P : Ideal Zb} {φ : G} (hP : LocalGlobalTorsion.PieceHypotheses ι ρb c w₀ X)
    (art : LocalGlobalTorsion.IsArtinGaloisCharacter F Θ (c.eta θ)) (hX : w ∉ X) (hl : w ∉ UnitaryTraceFormula.ovP F l) (hθ : θ.Unr w) (hOv : TameTaylorWilesSystems.Ov w P)
    (hφ : IsFrob F P φ) : Θ φ⁻¹ = c.eta θ w (D.ϖ w) := by
  have hv := (TameTaylorWilesSystems.T.rc F w P hOv).2.2.2 φ hφ
  have n0 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun e => by
    rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have hf : φ⁻¹ ∈ loc F P := inv_mem (LocalLiftingRing.B.frob_loc inferInstance hOv.1 hφ)
  rw [art.2.2 w P φ⁻¹ hOv hf n0]
  have hu : Valued.v (((Units.mk0 _ n0 : (Fv w)ˣ)) : Fv w) = Valued.v ((D.ϖ w : (Fv w)ˣ) : Fv w) := by
    rw [Units.val_mk0, hv]; exact (hP.ok.unif w).symm
  have h1 := loc_eq c.ψ (hP.pc.unr w hX hl) _ _ hu
  have h2 := loc_eq θ hθ _ _ hu
  rw [Units.val_mk0] at h1 h2
  rw [LocalGlobalTorsion.Pc.eta, LocalGlobalTorsion.Pc.eta, h1, h2]
end ModularityOverCMFields.CharacterValuesAtFrobenius

namespace LocalGlobalTorsion.T.TwistedTraceFamily
theorem frobeniusCharacterValues_holds (hC : ConjugationActionOnPlaces) : CharacterValuesAtFrobenius₂ := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ Θ s e w P φ hP art hs hs' he hE hw hcw hθ hθ' hOv hφ
  obtain ⟨-, -, hcj⟩ := hC F s hs hs'
  obtain ⟨hOv', hφ', -⟩ := hcj w P hOv
  have hB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
  have hX : w ∉ X := fun h => hw (Finset.mem_union_right _ h)
  have hl : w ∉ UnitaryTraceFormula.ovP F l := fun h => hB (hP.ok.sub.2.2 h)
  have hB' : cP (E := F) w ∉ D.B := fun h => hB (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.ok.cj.1 _ h)
  have hX' : cP (E := F) w ∉ X := fun h => hX (by simpa [UnitaryLift.conjPlace_conjPlace₆] using hP.xc _ h)
  have hl' : cP (E := F) w ∉ UnitaryTraceFormula.ovP F l := fun h => hB' (hP.ok.sub.2.2 h)
  have e1 : algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R) = 1 := by
    have := congrArg (algebraMap (OE E') c.T.R) (ModularityOverCMFields.CharacterValuesAtFrobenius.eps_q (E' := E') hOv hl hφ)
    simpa using this
  refine ⟨e1, ModularityOverCMFields.CharacterValuesAtFrobenius.theta_frob hP art hX hl hθ hOv hφ, ?_⟩
  have e2 : Θ (s * φ⁻¹ * s⁻¹) = c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)) := by
    have := ModularityOverCMFields.CharacterValuesAtFrobenius.theta_frob hP art hX' hl' hθ' hOv' (hφ' φ hφ)
    rwa [show (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ by group] at this
  have e3 : (e φ⁻¹ : c.T.R) = (qw w : c.T.R) ^ 2 := by
    have h := hE φ⁻¹
    calc (e φ⁻¹ : c.T.R) = (e φ⁻¹ : c.T.R) * (algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) * (qw w : c.T.R)) ^ 2 := by
          rw [e1, one_pow, mul_one]
      _ = ((e φ⁻¹ : c.T.R) * algebraMap (OE E') c.T.R (PolarisedDeformation.integralCyclotomicChar E' φ⁻¹) ^ 2) * (qw w : c.T.R) ^ 2 := by ring
      _ = (qw w : c.T.R) ^ 2 := by rw [h, one_mul]
  rw [cjT, Units.val_mul, e3, e2]
end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
