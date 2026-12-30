import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralActionTrivial
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterAbsValue
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Ql)

section gen
variable {k : Type} [Field k] [NumberField k]

theorem pow_gen (v : HeightOneSpectrum (𝓞 k)) :
    ∃ α : 𝓞 k, Ideal.span {α} = v.asIdeal ^ classNumber k := by
  have hI : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have hJ : v.asIdeal ^ classNumber k ∈ nonZeroDivisors (Ideal (𝓞 k)) := pow_mem hI _
  have hp : (v.asIdeal ^ classNumber k).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff hJ]
    rw [show (⟨v.asIdeal ^ classNumber k, hJ⟩ : nonZeroDivisors (Ideal (𝓞 k))) =
      ⟨v.asIdeal, hI⟩ ^ classNumber k from rfl, map_pow]
    exact pow_card_eq_one
  obtain ⟨α, hα⟩ := hp.principal
  exact ⟨α, hα.symm⟩

theorem val_self {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} (hα : Ideal.span {α} = v.asIdeal ^ classNumber k) :
    Valued.v ((α : k) : v.adicCompletion k) = WithZero.exp (-(classNumber k : ℤ)) := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have m : α ∈ v.asIdeal ^ classNumber k := hα ▸ Ideal.mem_span_singleton_self α
  have h1 := (v.intValuation_le_pow_iff_mem α _).2 m
  have h2 : ¬ v.intValuation α ≤ WithZero.exp (-((classNumber k + 1 : ℕ) : ℤ)) := fun h => by
    have m2 := (v.intValuation_le_pow_iff_mem α _).1 h
    have : v.asIdeal ^ classNumber k ≤ v.asIdeal ^ (classNumber k + 1) := by
      rw [← hα, Ideal.span_singleton_le_iff_mem]; exact m2
    exact (Ideal.pow_succ_lt_pow v.ne_bot (classNumber k)).not_ge this
  generalize v.intValuation α = x at h1 h2 ⊢
  have hx : x ≠ 0 := by rintro rfl; exact h2 zero_le
  rw [← WithZero.exp_log hx, WithZero.exp_le_exp] at h1 h2
  rw [← WithZero.exp_log hx]
  congr 1
  push_cast at h2
  omega

theorem val_off {α : 𝓞 k} {v : HeightOneSpectrum (𝓞 k)} (hα : Ideal.span {α} = v.asIdeal ^ classNumber k)
    {w : HeightOneSpectrum (𝓞 k)} (hw : w ≠ v) : Valued.v ((α : k) : w.adicCompletion k) = 1 := by
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', RingOfIntegers.coe_eq_algebraMap]
  refine le_antisymm (w.valuation_le_one α) (not_lt.1 fun h => hw ?_)
  rw [HeightOneSpectrum.valuation_lt_one_iff_mem] at h
  have h1 : v.asIdeal ^ classNumber k ≤ w.asIdeal := by
    rw [← hα, Ideal.span_singleton_le_iff_mem]; exact h
  exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le h1)).symm

def uS (w : RamanujanSelberg.Pl k) (n : ℕ) : (w.adicCompletionIntegers k)ˣ →* GL (Fin n) (w.adicCompletion k) :=
  sc.comp (Units.map (w.adicCompletionIntegers k).subtype.toMonoidHom)

theorem uS_mem_KO (w : RamanujanSelberg.Pl k) (n : ℕ) (u : (w.adicCompletionIntegers k)ˣ) : uS w n u ∈ RamanujanSelberg.KO w n :=
  ⟨sc u, map_sc (w.adicCompletionIntegers k).subtype u⟩

theorem exists_uS_eq_scalar_of_valuation_eq_one (w : RamanujanSelberg.Pl k) (n : ℕ) (x : (w.adicCompletion k)ˣ) (h : Valued.v (x : w.adicCompletion k) = 1) :
    ∃ u : (w.adicCompletionIntegers k)ˣ, uS w n u = sc x := by
  have h' : Valued.v ((x⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
  refine ⟨⟨⟨x.val, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h.le⟩,
    ⟨x⁻¹.val, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h'.le⟩,
    Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩, ?_⟩
  exact congrArg sc (Units.ext rfl)

theorem pow_open (w : RamanujanSelberg.Pl k) (n : ℕ) (H : Subgroup (GL (Fin n) (w.adicCompletion k)))
    (hH : IsOpen (H : Set (GL (Fin n) (w.adicCompletion k)))) :
    ∃ M : ℕ, 0 < M ∧ ∀ u, uS w n u ^ M ∈ H := by
  haveI : CompactSpace (w.adicCompletionIntegers k) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact w)
  have hc : Continuous (uS w n) := by
    refine Continuous.units_map (Matrix.scalar (Fin n)).toMonoidHom ?_ |>.comp
      (Continuous.units_map (w.adicCompletionIntegers k).subtype.toMonoidHom continuous_subtype_val)
    exact continuous_pi fun i => continuous_pi fun j => by
      show Continuous fun x => Matrix.scalar (Fin n) x i j
      by_cases h : i = j
      · subst h; simpa using continuous_id'
      · simpa [h] using continuous_const
  haveI : Finite ((w.adicCompletionIntegers k)ˣ ⧸ H.comap (uS w n)) :=
    Subgroup.quotient_finite_of_isOpen _ (hH.preimage hc)
  have := Subgroup.finiteIndex_of_finite_quotient (H := H.comap (uS w n))
  refine ⟨(H.comap (uS w n)).index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun u => ?_⟩
  rw [← map_pow]
  exact Subgroup.pow_index_mem (H.comap (uS w n)) u

end gen

section main
variable {B : Base} {D : Datum B} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}

theorem comp_eq (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : comp D g w = (atW D w g).val := rfl

theorem adelicGroup_ext₂ {g h : FiniteAdelicGL₁₁ D} (e : ∀ w, atW D w g = atW D w h) : g = h :=
  Units.ext (Matrix.ext fun a b => RestrictedProduct.ext _ _ fun w =>
    congrArg (fun q : GL (Fin D.N) (w.adicCompletion D.K) => q.val a b) (e w))

def CentralRightTranslation (s : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s) : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) :=
  Rep.ofHom
    ⟨{ toFun := fun f => ⟨fun g => f.1 (g * s), fun u hu g => by
          show f.1 (g * u * s) = f.1 (g * s)
          rw [mul_assoc, ← hs u, ← mul_assoc]
          exact f.2 u hu _⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl },
     fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show σ γ (f.1 ((iK D γ)⁻¹ * (g * s))) = σ γ (f.1 ((iK D γ)⁻¹ * g * s))
        rw [mul_assoc])⟩

theorem isHk_rightTranslation_of_central (s : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s) : IsDoubleCosetHeckeOperator₃ D U σ s (CentralRightTranslation s hs) := by
  intro f g
  have horb : MulAction.orbit U (s : FiniteAdelicGL₁₁ D ⧸ U) = {(s : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext x
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      show (((u : FiniteAdelicGL₁₁ D) * s : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [← hs, QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact U.inv_mem u.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  rw [horb, finsum_mem_singleton]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U s
  rw [hu, ← mul_assoc]
  exact (f.2 u u.2 (g * s)).symm

theorem cohomologyEnd_centralRightTranslation_pow (i : ℕ) (s : FiniteAdelicGL₁₁ D) (hs : ∀ g, s * g = g * s) :
    ∀ (m : ℕ) (hm : ∀ g, s ^ m * g = g * s ^ m),
      CohomologyEndomorphism₂ D U σ (CentralRightTranslation (s ^ m) hm) i = CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i ^ m := by
  intro m
  induction m with
  | zero =>
    intro hm
    have : (CentralRightTranslation (s ^ 0) hm : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = 𝟙 _ :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show f.1 (g * s ^ 0) = f.1 g
        rw [pow_zero, mul_one])))
    rw [this, pow_zero]
    unfold CohomologyEndomorphism₂
    rw [CategoryTheory.Functor.map_id]
    rfl
  | succ m ih =>
    intro hm
    have hm' : ∀ g, s ^ m * g = g * s ^ m := fun g => Commute.pow_left (hs g) m
    have : (CentralRightTranslation (s ^ (m + 1)) hm : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = CentralRightTranslation s hs ≫ CentralRightTranslation (s ^ m) hm' :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show f.1 (g * s ^ (m + 1)) = f.1 (g * s ^ m * s)
        rw [pow_succ, mul_assoc])))
    rw [this, pow_succ, ← ih hm']
    unfold CohomologyEndomorphism₂
    rw [Functor.map_comp]
    rfl

theorem eig_pow {H : Type} [AddCommGroup H] [Module ℂ H] (T : Module.End ℂ H) (a : ℂ) {x : H} (hx : x ≠ 0)
    (hk : ∃ k : ℕ, ((T - a • 1) ^ k) x = 0) {n : ℕ} (hn : T ^ n = 1) : a ^ n = 1 := by
  obtain ⟨k, hk⟩ := hk
  induction k generalizing x with
  | zero => exact absurd (by simpa using hk) hx
  | succ k ih =>
    by_cases h : (T - a • 1) x = 0
    · have h' : T x = a • x := sub_eq_zero.1 (by simpa using h)
      have hp : ∀ m : ℕ, (T ^ m) x = a ^ m • x := fun m => by
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ, Module.End.mul_apply, h', map_smul, ihm, smul_smul, pow_succ']
      have e := hp n
      rw [hn, Module.End.one_apply] at e
      have : (a ^ n - 1) • x = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hx)
    · exact ih h (by rw [← Module.End.mul_apply, ← pow_succ]; exact hk)

theorem main (D : Datum B) (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ) (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S)
    (hA : ∀ w ∉ S, (A w).card = D.N) (hGE : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) (w : RamanujanSelberg.Pl D.K) (hw : w ∉ S) :
    ‖(A w).prod‖ = 1 := by
  obtain ⟨⟨hU, -⟩, hSf, hKO, hopen, -⟩ := hL
  obtain ⟨x, hxm, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGE
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : (w.adicCompletion D.K)ˣ, RamanujanSelberg.Unif w ϖ := by
    obtain ⟨y, hy⟩ := w.valuation_exists_uniformizer D.K
    have hy' : Valued.v (y : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ) := by
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hy]
    exact ⟨Units.mk0 (y : w.adicCompletion D.K) (fun h => by rw [h, map_zero] at hy'; exact WithZero.exp_ne_zero hy'.symm), hy'⟩
  let t : FiniteAdelicGL₁₁ D := ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (sc ϖ)
  have tw : atW D w t = sc ϖ := ArtinGaloisProofs.DoubleCosetLeftReps.loc_map_self _
  have tne : ∀ w', w' ≠ w → atW D w' t = 1 := fun w' h => ArtinGaloisProofs.DoubleCosetLeftReps.loc_map_ne h _
  have ht : ∀ g, t * g = g * t := fun g => adelicGroup_ext₂ fun w' => by
    rw [map_mul, map_mul]
    by_cases h : w' = w
    · subst h; rw [tw, sc_comm]
    · rw [tne w' h, one_mul, mul_one]
  have hloc : IsLoc D w D.N ϖ t := by
    intro a b w'
    rw [comp_eq]
    by_cases h : w' = w
    · subst h
      rw [tw, dif_pos ⟨rfl, a.isLt⟩]
      show Matrix.scalar (Fin D.N) (ϖ : w'.adicCompletion D.K) a b = _
      simp [Matrix.scalar_apply, Matrix.diagonal]
    · rw [tne w' h, dif_neg fun h' => h h'.1, Units.val_one, Matrix.one_apply]
  have hev : ev D w D.N (A w) = (A w).prod := by
    rw [ev, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, ← hA w hw]
    simp [Multiset.esymm, Multiset.powersetCard_self]
  let T : Module.End ℂ (HcV D U σ i) := CohomologyEndomorphism₂ D U σ (CentralRightTranslation t ht) i
  have hk : ∃ k : ℕ, ((T - (A w).prod • 1) ^ k) x = 0 := by
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hxm
    have h := hxm w hw ⟨D.N, Nat.lt_succ_self _⟩ ϖ hϖ t hloc (CentralRightTranslation t ht) (isHk_rightTranslation_of_central t ht)
    rw [hev] at h
    have hmono : Monotone fun k : ℕ => LinearMap.ker ((T - (A w).prod • 1) ^ k) := fun p q hpq y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hpq
      rw [pow_add, Module.End.mul_apply, hy, map_zero]
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 h
    exact ⟨k, LinearMap.mem_ker.1 hk⟩
  choose M hM using fun w' : RamanujanSelberg.Pl D.K => pow_open w' D.N (Uw w') (hopen w').1
  let N : ℕ := ∏ w' ∈ hSf.toFinset, M w'
  have hN : 0 < N := Finset.prod_pos fun w' _ => (hM w').1
  have hin : ∀ w' (y : (w'.adicCompletion D.K)ˣ), Valued.v (y : w'.adicCompletion D.K) = 1 → sc y ^ N ∈ Uw w' := by
    intro w' y hy
    obtain ⟨u, hu⟩ := exists_uS_eq_scalar_of_valuation_eq_one w' D.N y hy
    rw [← hu]
    by_cases h : w' ∈ S
    · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem M (hSf.mem_toFinset.2 h)
      rw [show N = M w' * r from hr, pow_mul]
      exact pow_mem ((hM w').2 u) r
    · rw [hKO w' h]
      exact pow_mem (uS_mem_KO w' D.N u) N
  obtain ⟨α, hα⟩ := pow_gen (k := D.K) w
  have hα0 : (α : D.K) ≠ 0 := by
    intro h
    have := val_self hα
    rw [h] at this
    exact WithZero.exp_ne_zero (this.symm.trans (map_zero _))
  let c : (D.K)ˣ := Units.mk0 (α : D.K) hα0
  let m : ℕ := classNumber D.K * N
  let s : FiniteAdelicGL₁₁ D := t ^ m
  have hs : ∀ g, s * g = g * s := fun g => Commute.pow_left (ht g) m
  let g0 : FiniteAdelicGL₁₁ D := iK D (sc (c ^ N))
  have hu : g0⁻¹ * s ∈ U := by
    rw [hU]
    intro w'
    refine ⟨atW D w' (g0⁻¹ * s), ?_, (comp_eq _ _).symm⟩
    let c' : (w'.adicCompletion D.K)ˣ := Units.map (algebraMap D.K (w'.adicCompletion D.K)).toMonoidHom c
    have e0 : atW D w' g0 = sc c' ^ N := by
      rw [← map_pow, ← map_pow, ← map_sc]
      rfl
    rw [map_mul, map_inv, e0, map_pow, pow_mul, ← inv_pow]
    by_cases h : w' = w
    · subst h
      rw [tw, ← map_inv, ← map_pow (sc (R := w'.adicCompletion D.K)) ϖ, ← Commute.mul_pow (sc_comm _ _), ← map_mul]
      refine hin _ _ ?_
      have hc : Valued.v (c' : w'.adicCompletion D.K) = WithZero.exp (-(classNumber D.K : ℤ)) := val_self hα
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_mul, map_inv₀, map_pow, hc, hϖ,
        ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
      simp
    · rw [tne w' h, one_pow, one_pow, mul_one, ← map_inv]
      refine hin _ _ ?_
      have hc : Valued.v (c' : w'.adicCompletion D.K) = 1 := val_off hα h
      rw [Units.val_inv_eq_inv_val, map_inv₀, hc, inv_one]
  have hid : CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i = 1 := by
    have hz : ∀ g : GL (Fin D.N) D.K, sc (c ^ N)⁻¹ * g = g * sc (c ^ N)⁻¹ := fun g => sc_comm _ g
    have e : (CentralRightTranslation s hs : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) = zEnd (sc (c ^ N)⁻¹) hz _ :=
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show f.1 (g * s) = σ (sc (c ^ N)⁻¹) (f.1 ((iK D (sc (c ^ N)⁻¹))⁻¹ * g))
        rw [sigma_sc D σ hσ, map_inv, map_inv, inv_inv]
        have hg : g0 * g = g * g0 := by
          show iK D (sc (c ^ N)) * g = g * iK D (sc (c ^ N))
          unfold iK
          rw [map_sc]
          exact sc_comm _ g
        show f.1 (g * s) = f.1 (g0 * g)
        rw [show g * s = g0 * g * (g0⁻¹ * s) by rw [hg]; group]
        exact f.2 _ hu _)))
    rw [e]
    show (groupCohomology.map (MonoidHom.id _) (zEnd (sc (c ^ N)⁻¹) hz _) i).hom = 1
    exact (congrArg ModuleCat.Hom.hom (cochains_central (sc (c ^ N)⁻¹) hz (Rep.of (DiagonalInvariantFunctionsRep D U σ)) i)).trans rfl
  have hTm : T ^ m = 1 := (cohomologyEnd_centralRightTranslation_pow i t ht m hs).symm.trans hid
  have ha := eig_pow T _ hx hk hTm
  have hm : m ≠ 0 := Nat.mul_ne_zero Fintype.card_ne_zero hN.ne'
  have := congrArg norm ha
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

end main
end ArtinGaloisProofs.CentralCharacterAbsValue

theorem ArtinGalois.Fam.cenNorm_holds : ArtinGalois.Fam.CenNorm := by
  unfold ArtinGalois.Fam.CenNorm
  intro B D V _ _ σ hσ U Uw S A i hL hA hGE w hw
  exact ArtinGaloisProofs.CentralCharacterAbsValue.main D σ hσ U Uw S A i hL hA hGE w hw
