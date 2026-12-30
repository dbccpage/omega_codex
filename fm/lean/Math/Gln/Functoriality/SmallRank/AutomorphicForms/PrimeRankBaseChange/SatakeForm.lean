import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg RamanujanSelberg.RamificationInertiaTransport
open CharactersWithLocalConditions (Fld)
namespace SatakeCuspidalBaseChange
section tr
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem tr3 (hT : Tr) (σ : k ≃+* K) : ∃ pl : Pl K ≃ Pl k,
    (∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K)) ∧
    (∀ π : UC K, ∃ π' : UC k, π'.1.1 = π.1.1 ∧ Dat σ pl π π') ∧
    ∀ π' : UC k, ∃ π : UC K, π.1.1 = π'.1.1 ∧ Dat σ pl π π' := by
  obtain ⟨pl, h, fw⟩ := hT k K σ
  obtain ⟨pl2, h2, bw⟩ := hT K k σ.symm
  have hid : ∀ v, (pl v).asIdeal = v.asIdeal.comap (oi σ : 𝓞 k →+* 𝓞 K) := fun v => by
    ext x; exact h v x
  have hinv : ∀ v, pl2 (pl v) = v := fun v => by
    apply HeightOneSpectrum.ext; ext x
    rw [h2, h]
    have : RingOfIntegers.mapRingHom (σ : k →+* K) (RingOfIntegers.mapRingHom (σ.symm : K →+* k) x) = x :=
      RingOfIntegers.ext (by simp)
    rw [this]
  refine ⟨pl, hid, fun π => ?_, fun π' => ?_⟩
  · obtain ⟨π', e, h1, h3⟩ := fw π
    exact ⟨π', e, h1, fun v => (h3 v).1, fun v => (h3 v).2.1⟩
  · obtain ⟨π, e, h1, h3⟩ := bw π'
    refine ⟨π, e, fun τ => ?_, fun v => ?_, fun v hv => ?_⟩
    · have := h1 (τ.comp (σ : k →+* K))
      rw [← this]; congr 1; ext x; simp
    · have := (h3 (pl v)).1
      rw [hinv] at this; exact this.symm
    · have := (h3 (pl v)).2.1
      rw [hinv] at this
      exact (this ((by have := (h3 (pl v)).1; rw [hinv] at this; exact this.1 hv))).symm
end tr

theorem r6c {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
    (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x)) (hT : Tr) (hR : R6c f k) : R6c F K := by
  obtain ⟨plF, hF, fwF, -⟩ := tr3 hT s
  obtain ⟨plK, hK, -, bwK⟩ := tr3 hT σ
  intro π hp hz
  obtain ⟨π', e1, dπ⟩ := fwF π
  obtain ⟨τ, z, hzm, hzr⟩ := hz
  obtain ⟨ρ, e2, hv, hi⟩ := hR π' (by rw [e1]; exact hp)
    ⟨τ.comp (s : f →+* F), z, by rw [dπ.hinf]; exact hzm, hzr⟩
  obtain ⟨π₂, e3, dρ⟩ := bwK ρ
  refine ⟨π₂, e3.trans (e2.trans e1), fun w hw => ?_, fun τ' => ?_⟩
  · have hu := under_placeTransport s σ hc plF plK hF hK w
    have h1 := hv (plK w) (by rw [hu]; exact (dπ.hsph _).2 hw)
    rw [hu, dπ.hsat _ hw] at h1
    have hf : (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [hK]; exact f_eq s σ hc w
    rw [hf] at h1
    have h2 := (dρ.hsph w).1 h1.1
    exact ⟨h2, by rw [← dρ.hsat w h2, h1.2]⟩
  · rw [← dρ.hinf τ', hi, comp_alg s σ hc, dπ.hinf]
end SatakeCuspidalBaseChange

theorem brC : BaseChangeTransferStatement := fun U PS Rs T0 F K _ _ _ _ _ hi π hp hz => by
  have h := RamanujanSelberg.Ba.le_of_inc hi
  obtain ⟨π', e1, -, hR⟩ := T0 F K h π hp hz
  refine ⟨π', e1, fun w hw => ?_, fun τ => ?_⟩
  · obtain ⟨o, r⟩ := Rs F K h hi w
    obtain ⟨r1, r2⟩ := r _ ((U F π _).1.1 hw)
    have e := hR.1 _ w o
    have u : SymmetricPowerDeduction.Loc.Unr ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π').fin w) := e ▸ r1
    have p := (U K π' w).1.2 u
    refine ⟨p, ?_⟩
    rw [← (U K π' w).2 p, e, r2, (U F π _).2 hw]
  · have hr : (InfinitePlace.mk (τ.comp (algebraMap F K))).IsReal := IsTotallyReal.isReal _
    have hre : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    have hc : (InfinitePlace.mk τ).comap (incl h) = InfinitePlace.mk (τ.comp (algebraMap F K)) := by
      rw [InfinitePlace.comap_mk, RamanujanSelberg.Ba.alg_eq hi h]
    rw [RamanujanSelberg.Ba.inf_re π _ hr, RamanujanSelberg.Ba.inf_re π' _ hre]
    rw [show π'.1.2.parR ⟨_, hre⟩ = π.1.2.parR ⟨_, hr⟩ from hR.2.1 ⟨_, hr⟩ ⟨_, hre⟩ hc]

theorem cuspidalBaseChangeConclusion_holds : CuspidalBaseChangeConclusion := fun hT hM dn up hB F K _ _ _ _ _ _ _ f hn hz => by
  obtain ⟨f₀, k₀, _, _, _, _, s, σ, hi, hc, hk, -⟩ := hM.1 F K
  have : IsTotallyReal k₀ := hk inferInstance
  have R : R6c F K := SatakeCuspidalBaseChange.r6c s σ hc hT (hB f₀ k₀ hi)
  obtain ⟨π, n1, hs, hI, -, -⟩ := dn F f
  obtain ⟨τ, l, hl, z, hzl, hzr⟩ := hz
  obtain ⟨π', r, hv, hi2⟩ := R π (by rw [n1]; exact hn) ⟨τ, z, by rw [hI τ l hl]; exact hzl, hzr⟩
  obtain ⟨g, gn, gs, gi⟩ := up K π'
  refine ⟨g, gn.trans (r.trans n1), fun w a ha => ?_, fun τ' l' hl' => ?_⟩
  · obtain ⟨p, e⟩ := hs _ _ ha
    obtain ⟨p', e'⟩ := hv w p
    rw [e] at e'
    rw [← e']
    exact gs w p'
  · have := gi τ'
    rw [show π'.1.2.inf τ' = l' from (hi2 τ').trans (hI _ _ hl')] at this
    exact this
end CyclicBaseChange
