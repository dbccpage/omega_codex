import Gln.GaussianModel.Corollaries.Galois.NumberFields
import Gln.GaussianModel.Corollaries.Galois.Transfer
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Representation

namespace ModelCorollaries.Statement.Galois

open GaussianFoundations GaussianFoundations.Integers Filter NumberField LanglandsGroupTheory LanglandsGroupTheory.Motivic
open GaussianFoundations.Motives hiding IsFrobenius
open NumberField.RingOfIntegers (mapRingHom)

variable {τ : Maass.Scale} {L : Lin} [World L] [Integers.Large L] [Sheaves L] [Places L] {W : Maass.AllFields τ L} {Θ : Integers.Theta L} {Z : Flow}
  (E M : Type) [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M] [IsGalois E M]

theorem exists_isFrobMod {N : Cover Θ Z} {C : Cover Θ (.prod GalQ)} (t : TrueFrobenius C) {q} (r : GaloisCurveConstruction.Restricts N C q) (p : Nat.Primes) :
    ∃ θ, IsFrobenius N p θ ∧ IsFrobMod p ((Flow.snd GalQ).comp q.hom θ) := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  have := Crossings.arith (GaloisCurveConstruction.arithmetic R)
  have : ∃ᵐ v, R.curve.ord p v ≠ 0 := MeasureTheory.frequently_ae_ne_zero_of_integral_ne_zero (by simp [R.curve.integral_ord])
  obtain ⟨v, n, l, usual⟩ := (this.and_eventually ((R.curve.ord_pos_iff p).and (Conductors.AllPrimes.out (GaloisCurveConstruction.matches_of_true R t r)))).exists
  replace l := l.1 ((R.curve.ord_nonneg p v).lt_of_ne' n)
  obtain ⟨θ, m, pos⟩ := l.mem
  exact ⟨θ, isFrobenius_of_stab R l m pos, (usual p p.2 l).imp fun _ h => ⟨h.1, h.2 θ m pos⟩⟩

theorem occurs_of_ground [HasReadings L] (G : RayClassTheory.Ground W) : Occurs G.Θ (IsArtin (E := E) (M := M)) := by
  have j : M →+* Qbar := Classical.arbitrary _
  obtain ⟨k, e, val⟩ : ∃ (k : IntermediateField ℚ Qbar) (e : k ≃+* E), ∀ x, e.symm x = j (algebraMap E M x) :=
    let i := (j.comp (algebraMap E M)).toRatAlgHom
    ⟨i.fieldRange, (AlgEquiv.ofInjectiveField i).toRingEquiv.symm, fun _ => rfl⟩
  have : NumberField k := .of_ringEquiv E _ e.symm
  obtain ⟨C, t, fixes⟩ := exists_fixesFields G
  obtain ⟨⟨Z, N⟩, le, fixes, 𝒲, artin⟩ := ((Maass.Legs.eventually_le_covers C).and (fixes.eventually.and (SteinbergRankThree.Weil.eventually_isTrue G))).exists
  obtain ⟨q, r⟩ := GaloisCurveConstruction.exists_restricts N C le
  let i := (algebraMap k Qbar).comp e.symm.toRingHom
  let Λ : Labels N E := .ofArtin (artin E i) t le
  let γ := (Flow.snd GalQ).comp q.hom
  obtain ⟨ρ, acts⟩ := exists_restriction (E := E) j (γ.comp ⟨Λ.group.subtype, continuous_subtype_val⟩) fun z x => by
    rw [← val]; exact RingHom.congr_fun (fixes r (artin E i) z z.2) x
  obtain ⟨Y, π, lie, a, b⟩ := exists_through Λ.isOpen Λ.cls ρ lie_ideleClasses Local.noSmall_discrete
  refine ⟨Z, N, Λ, ρ, Maass.Legs.eventually_primesAbove.1 ?_⟩
  filter_upwards [eventually_conj N π lie, eventually_primes_iff.2 (eventually_inertia_le k),
    eventually_primes_iff.2 (eventually_inertia_subset (eventually_fixes j))] with p conj un small v mem u ⟨c, p', θ, n, f, pow⟩
  obtain rfl := eq_of_primesAbove mem n
  have := Fact.mk p.2
  obtain ⟨z, frob, usual, eq⟩ : ∃ z, IsFrobenius N p z ∧ IsFrobMod p (γ z) ∧ π u = π (z ^ primeDegree v) := by
    obtain ⟨z, frob, usual⟩ := exists_isFrobMod t r p
    obtain ⟨g, eq⟩ := conj z θ frob f
    exact ⟨_, frob.conj g, by rw [map_mul, map_mul, map_inv]; exact usual.conj _, by rw [pow, map_pow, map_pow, eq]⟩
  obtain ⟨m, cls⟩ := a u _ eq
  obtain ⟨Ω, _, x, period, l⟩ := frob.point
  obtain ⟨σ, ⟨𝔓, _, lies, frob⟩, near⟩ := exists_isFrobAt (W := 𝒲) (γ := γ) (fun i => decomposes_periods (SteinbergRankThree.Decomposition.isEuler (artin _ i) t le) l)
    (fun i => fixes r (artin _ i)) e un period usual (pnorm_eq_pow mem) (SteinbergRankThree.Decomposition.hom_mem (𝒲.artin i) ⟨_, m⟩)
    (QuotientGroup.eq_iff_div_mem.1 (cls.trans c))
  refine ⟨𝔓.comap (mapRingHom j), inferInstance, ⟨Ideal.ext ((RingOfIntegers.mapRingEquiv e).surjective.forall.2 fun x => ?_)⟩, fun x => ?_⟩
  · have : algebraMap _ (𝓞 Qbar) x = mapRingHom j (algebraMap _ _ (RingOfIntegers.mapRingEquiv e x)) :=
      RingOfIntegers.ext ((congrArg Subtype.val (e.symm_apply_apply x)).symm.trans (val _))
    exact (SetLike.ext_iff.1 lies.1 x).trans (iff_of_eq (congrArg (· ∈ 𝔓) this))
  have : mapRingHom j (ρ u • x) = σ.1 • mapRingHom j x := RingOfIntegers.ext <| by
    rw [← (b u _ eq).2]; exact (acts _ x).trans (σ.1.symm_apply_eq.1 (small near x))
  rw [Ideal.mem_comap, map_sub, map_pow, this, ← show SlidingFunctions.normOf _ = v.asIdeal.absNorm from pnorm_under_equiv e]
  exact frob _

end ModelCorollaries.Statement.Galois
