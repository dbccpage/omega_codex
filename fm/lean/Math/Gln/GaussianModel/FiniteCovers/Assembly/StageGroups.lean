import Gln.GaussianModel.FiniteCovers.Assembly.Defs
import Gln.GaussianModel.FiniteCovers.Assembly.GroundField
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Representation
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel
import Gln.GaussianModel.LanglandsGroup.Models.Transfer
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory LanglandsGroupTheory.Motivic NumberField
open GaussianFoundations.Motives hiding IsFrobenius
open Maass.Legs (primesAbove)

variable {L : Lin} [World L] [Integers.Large L] {Z : Flow}

theorem exists_stage_isMorphism_and_named [Sheaves L] [Places L] [GaloisCurveConstruction.Saturated L] [HasReadings L] {τ} {W : Maass.AllFields τ L} (G : RayClassTheory.Ground W) {D}
    (s : GaloisCurveConstruction.Spread G.Θ D) {N : Cover G.Θ Z} (a : IsAbsolute N) : ∃ S : Stage L Z, IsMorphism S.E.toCover N (.id Z) ∧ S.StageCoverCondition := by
  obtain ⟨M, t, fixes⟩ := exists_fixesFields G
  obtain ⟨fixes, 𝒲, true⟩ := of_eventually_covers a (fixes.eventually.and (SteinbergRankThree.Weil.eventually_isTrue G))
  obtain ⟨q, r⟩ := GaloisCurveConstruction.exists_restricts N M (a.le M)
  obtain ⟨Θ', F, same, spread, ground, ext⟩ := exists_spread_ground s t
  obtain ⟨⟨N', Fr, _, _, _⟩, rfl, gal⟩ := ext N r
  let S : Stage L Z := ⟨Θ', F, ground, ⟨same.cover N, Fr, ‹_›, ‹_›, ‹_›⟩, by rw [same.field]; exact a, spread, ‹_›⟩
  have frob {p z} : IsFrobenius S.E.toCover p z → IsFrobenius N p z := fun h => ⟨h.pos, h.point⟩
  refine ⟨S, .of_exists (fun _ => rfl) (.of_forall fun p => ⟨_, isFrobenius_frob _ p, frob (isFrobenius_frob _ p)⟩), fun E _ _ k _ e => ?_⟩
  let i := (algebraMap k Qbar).comp e.symm.toRingHom
  let Λ₀ := Labels.ofArtin (true E i) t (a.le M)
  let Λ : Labels S.E.toCover E := ⟨Λ₀.group, Λ₀.isOpen, Λ₀.index, Λ₀.cls, Λ₀.cycles.mono fun _ h θ f => h θ (frob f)⟩
  have fix {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : ∀ z ∈ (𝒲.artin i).group, (S.T.galois z : Qbar →+* Qbar).comp i = i := by
    rw [show S.T.galois = _ from gal]; exact fixes r (true _ i)
  refine ⟨Λ, ?_, ?_⟩
  · have le : Λ.group ≤ k.fixingSubgroup.comap S.T.galois.toMonoidHom := fun z m x => by
      simpa [i] using DFunLike.congr_fun (fix i z m) (e x)
    have index : (k.fixingSubgroup.comap S.T.galois.toMonoidHom).index = Module.finrank ℚ E := by
      rw [Subgroup.index_comap_of_surjective _ S.T.surjective, ← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact (AlgEquiv.ofRingEquiv (R := ℚ) (f := e) (by simp)).toLinearEquiv.finrank_eq
    have := Subgroup.relIndex_mul_index le
    rw [index, Λ.index, mul_eq_right₀ Module.finrank_pos.ne', Subgroup.relIndex_eq_one] at this
    exact fun z => ⟨@le z, @this z⟩
  · filter_upwards [S.eventually_inClass, Λ.eventually_good, eventually_primes_iff.2 (eventually_inertia_le k)] with p ⟨θ, cls, f⟩ good un v m
    have := Fact.mk p.2
    obtain ⟨g, names⟩ := good.cycle f v m
    obtain ⟨u, pow, val⟩ := names.takes
    obtain ⟨Ω, _, x, period, l⟩ := (frob (f.conj g)).point
    replace cls := SlidingFunctions.Packets.inClass_conj cls g
    obtain ⟨σ, at𝔭, near⟩ := exists_isFrobAt (W := 𝒲) (γ := S.T.galois)
      (fun i => decomposes_periods (SteinbergRankThree.Decomposition.isEuler (true _ i) t (a.le M)) l) fix e un period
      (SlidingFunctions.Packets.isFrobMod_of_inClass cls) (pnorm_eq_pow m) (pow ▸ SteinbergRankThree.Decomposition.hom_mem (𝒲.artin i) u) (QuotientGroup.eq_iff_div_mem.1 val)
    exact ⟨_, u, _, σ, cls, pow, ⟨val, p, _, m, f.conj g, pow⟩, rfl, at𝔭, pow ▸ near⟩

theorem exists_stage {Θ : Integers.Theta L} {N : Cover Θ Z} (h : Equipped L) (a : IsAbsolute N) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (S : Stage L' Z), Equipped L' ∧ IsMorphism S.E.toCover N (.id Z) ∧ S.StageCoverCondition := by
  obtain ⟨O, copy⟩ := h.exists_origin Integers.Large.swaps
  obtain ⟨L', _, _, _, φ, D, -, _, _, s⟩ := SteinbergRankThree.Full.exists_spread_keeps O.codes.Θ Integers.Large.swaps
  have equipped := (equipped_origin O).map φ
  have := equipped.readings
  obtain ⟨k, le, -, -, same⟩ := transfer Θ h.hard
  obtain ⟨Z', N', a'⟩ := CountablyMany.exists_absolute (O.codes.map φ).Θ
  obtain ⟨e, m⟩ := same _ ((copy.trans (hasCopy_ext φ)).mono le) a a'
  obtain ⟨S, n, named⟩ := exists_stage_isMorphism_and_named (O.codes.map φ) s (N := recast N' e m.pos) a'
  refine ⟨L', _, _, _, S, equipped, ?_, named⟩
  convert (m.symm.comp (isMorphism_recast N' e m.pos)).comp n
  exact DFunLike.ext _ _ fun z => (e.symm_apply_apply z).symm

end FiniteCoverTheory.Join
