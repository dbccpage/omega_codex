import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Conjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField Matrix Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL CharactersWithLocalConditions WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
variable (F : FlathTheorem)
include F in
theorem lF : T.LocalComponentsAdmissible := locF_of_flath F inv cusps heckeAbs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem map_inj {X Y : Type} {T : (X → ℂ) →ₗ[ℂ] (Y → ℂ)} (h : Function.Injective T) {π π' : Submodule ℂ (X → ℂ)}
    (e : π.map T = π'.map T) : π = π' := Submodule.map_injective_of_injective h e
theorem cusp_eq_of_rank_zero (π π' : Cusp K (Fin 0)) : π = π' := by
  have s : Subsingleton (GA K (Fin 0)) := inferInstance
  have : ∀ π : Cusp K (Fin 0), π.1 = ⊤ := fun π => by
    obtain ⟨φ, a, g, b⟩ := π.exists_ne
    refine eq_top_iff.2 fun ψ _ => ?_
    have : ψ = (ψ g / φ g) • φ := funext fun x => by rw [Subsingleton.elim x g]; simp [b]
    exact this ▸ π.1.smul_mem _ a
  exact Subtype.ext ((this π).trans (this π').symm)
include F in
theorem tw_iso {π π' : Cusp K (Fin n)} {v} (h : IsIsomorphicRep (π.loc v) (π'.loc v)) (z : ℂ) :
    IsIsomorphicRep ((π.twAbs z).loc v) ((π'.twAbs z).loc v) := by
  have a := fun π : Cusp K (Fin n) => (lF F K n (π.twAbs z) v).2.2.1 _ ((lF F K n π v).2.2.2.2.1 z)
  refine Loc.RIso.trans (Loc.RIso.symm (a π)) (Loc.RIso.trans ?_ (a π'))
  exact h.imp fun e he g y => (e.map_smul _ _).trans (congrArg _ (he g y))
include F in
theorem unit_of {π π' : Cusp K (Fin n)} {v} (h : IsIsomorphicRep (π.loc v) (π'.loc v)) (u : π.Unitary) : π'.Unitary := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  obtain ⟨ω', hω'⟩ := π'.exists_cc
  obtain ⟨⟨r, hr⟩, -⟩ := (heckeAbs K).2 ω
  obtain ⟨⟨r', hr'⟩, -⟩ := (heckeAbs K).2 ω'
  obtain ⟨e, he⟩ := h
  have hl : ∀ z, ω.loc v z = ω'.loc v z := fun z => by
    obtain ⟨g, j, j0, -⟩ := (lF F K n π v).1
    obtain ⟨y, hy⟩ : ∃ y : (π.loc v).Y, y ≠ 0 := by
      by_contra c; push Not at c; exact j0 (LinearMap.ext fun y => by simp [c y])
    have := he (GeneralLinearGroup.scalar _ z) y
    rw [(lF F K n π v).2.2.2.2.2.1 ω hω z, (lF F K n π' v).2.2.2.2.2.1 ω' hω' z] at this
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul] at this
    exact Units.ext (smul_left_injective ℂ (by simpa using hy) this)
  obtain ⟨z, z0, z1⟩ : ∃ z : AdelicSymplecticBasics.Fv K v, 0 < ‖z‖ ∧ ‖z‖ < 1 := NormedField.exists_norm_lt_one _
  have rr : r = r' := by
    have a := hr (localIdeleEmbedding₂ v (Units.mk0 z (norm_pos_iff.1 z0)))
    rw [← (((heckeAbs K).2 ω).2 v).2, hl, (((heckeAbs K).2 ω').2 v).2, hr', ideleNorm_localIdeleInclusion] at a
    exact ((Real.rpow_right_inj z0 z1.ne).1 a).symm
  have c : ∀ (π : Cusp K (Fin n)) ω s, π.IsCC ω → Cen π.1 s → ‖(ω.χ (aI 1) : ℂ)‖ = Real.exp s.re := by
    intro π ω s a b
    obtain ⟨φ, p, g, q⟩ := π.exists_ne
    have := (a φ p _ g).symm.trans (b φ p 1 g)
    rw [mul_left_injective₀ q this, Complex.norm_exp]; simp
  obtain ⟨s, s0, hs⟩ := u
  obtain ⟨s', hs'⟩ := π'.2.1
  refine ⟨s', ?_, hs'⟩
  have := (c _ _ _ hω hs).symm.trans ((hr _).trans (rr ▸ (hr' _).symm.trans (c _ _ _ hω' hs')))
  rw [← Real.exp_injective this, s0]
def UnitaryStrongMultiplicityOne₂ : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π π' : Cusp k (Fin n)), 0 < n → π.Unitary → π'.Unitary →
  (∀ᶠ v in cofinite, IsIsomorphicRep (π.loc v) (π'.loc v)) → π = π'
include F in
theorem strongMultiplicityOne_of_unitary (h : UnitaryStrongMultiplicityOne₂) : StrongMultiplicityOne₃ := by
  have A : ∀ (k : Fld) [NumberField k] (n : ℕ) (π π' : Cusp k (Fin n)),
      (∀ᶠ v in cofinite, IsIsomorphicRep (π.loc v) (π'.loc v)) → π = π' := fun k _ n π π' H => by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact cusp_eq_of_rank_zero _ _
    obtain ⟨x, hx⟩ := (cusps k n π).2.2.2.2.2.2 hn
    have H' := H.mono fun v e => tw_iso F e x
    have : Infinite (AdelicSymplecticBasics.Pl k) := inferInstance
    obtain ⟨v, hv⟩ := H'.exists
    have e := congrArg Subtype.val (h k n _ _ hn hx (unit_of F hv hx) H')
    rw [Cusp.twAbs_val, Cusp.twAbs_val] at e
    refine Subtype.ext (map_inj (fun a b c => funext fun g => ?_) e)
    exact mul_left_cancel₀ (by simp [(ideleNorm_pos₂ _).ne']) (congrFun c g)
  intro K _ _ n π π' H
  let f : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := f.fieldRange
  let σ : k ≃+* K := (AlgEquiv.ofInjectiveField f).symm.toRingEquiv
  have : NumberField k := NumberField.of_ringEquiv K k σ.symm
  let c := fun π : Cusp K (Fin n) => (⟨_, isCusp_map_adelicTransport σ π.2⟩ : Cusp k (Fin n))
  have e : c π = c π' := A k n _ _ <| by
    have H' := (plE σ).symm.injective.tendsto_cofinite.eventually H
    filter_upwards [H'] with v ⟨e, he⟩
    have o : Over σ v ((plE σ).symm v) := by simpa using over_placeTransport σ ((plE σ).symm v)
    have l := fun π => locConj F inv cusps heckeAbs _ _ σ n (c π) π v _ ((isConj_iff σ).2 rfl) o
    obtain ⟨d, d1, d2, d3⟩ := l π
    obtain ⟨d', d1', d2', d3'⟩ := l π'
    obtain rfl : d = d' := DFunLike.coe_injective ((SymplecticTransfer.denseRange_toCompletion₃ v).equalizer d1.continuous d1'.continuous
      (funext fun a => (d2 a).trans (d2' a).symm))
    exact Loc.RIso.trans (Loc.RIso.symm ((lF F _ _ _ v).2.2.1 _ d3))
      (Loc.RIso.trans ⟨e, fun g y => he _ y⟩ ((lF F _ _ _ v).2.2.1 _ d3'))
  exact Subtype.ext (map_inj (LinearMap.funLeft_injective_of_surjective _ _ _ (cjE σ).surjective)
    (congrArg Subtype.val e))
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
open AutomorphicRepresentationsGL CharactersWithLocalConditions WeilDeligneTheory in
theorem LocalHarmonicAnalysis.strongMultiplicityOne_of_isobaric (F : FlathTheorem) (H : LocalLanglandsGL) (J : JacquetShalikaStrongMultiplicityOne) : StrongMultiplicityOne₃ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.strongMultiplicityOne_of_unitary F fun k _ n π π' hn u u' h => by
  have R : IsRecs rec' := Classical.epsilon_spec H
  have := J k {(⟨⟨n, π⟩, hn, u⟩, 0)} {(⟨⟨n, π'⟩, hn, u'⟩, 0)} (h.mono fun v e => by
    have := (R.1 (ptV k v)).iso _ _ (Equiv.refl _) _ _ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.lF F _ _ π v).1.1 (e.imp fun e he g y => he g y)
    simp only [isobaricSumParameter, Multiset.singleton_bind, Cusp.par]
    exact congrArg (fun x => SymmetricPowerDeduction.Loc.sat (SymmetricPowerDeduction.Loc.shift 0 x)) this)
  have := congrArg (fun p : UC k × ℝ => p.1.1) (Multiset.singleton_inj.1 this)
  exact eq_of_heq (Sigma.mk.inj this).2
