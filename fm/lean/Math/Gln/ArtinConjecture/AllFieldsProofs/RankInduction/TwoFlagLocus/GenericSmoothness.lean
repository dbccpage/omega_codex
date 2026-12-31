import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.DominantSubstitution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.Smo ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

variable {p : ℕ} [Fact p.Prime] {O σ τ : Type} [CommRing O] [IsScal p O]

theorem of_tan' [IsCNL O] {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 : Ideal (Ser O σ)} {I 𝔭 : Ideal (Ser O τ)} [IsCNL (Ser O σ ⧸ 𝔠)]
    (h : SmoothAt (Algebra.ofId O (Ser O τ)) ⊥ I 𝔭) (l : 𝔠 ≤ I.comap f)
    (H : ∀ d ∈ Tan ((mkₐ O 𝔭).comp f) 𝔠, ∃ d' ∈ Tan (mkₐ O 𝔭) I, ∃ u ≠ 0, ∀ a, d' (f a) = u * d a) : SmoothAt f 𝔠 I 𝔭 := by
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have pr := h.prime
  obtain ⟨n, π, s, hc⟩ := pres l
  refine of_pres pr h.mem l π s hc fun t ht => ?_
  obtain ⟨u, hu, st⟩ := h.strong'
  have le : (⊥ : Ideal O) ≤ 𝔠.comap (Algebra.ofId O (Ser O σ)).toRingHom := bot_le
  obtain ⟨d, hd, dc, dk⟩ := Strong.weak st (MvPowerSeries.C.comp (Ideal.quotientMap 𝔠 (Algebra.ofId O (Ser O σ)).toRingHom le)) π s
    (mk_surjective.forall.2 fun a => (hc (algebraMap O _ a)).trans (by rw [f.commutes]; rfl)) ht
  replace dc (a : O) : d (.C (Ideal.Quotient.mk 𝔠 (algebraMap O _ a))) = 0 := dc (Ideal.Quotient.mk ⊥ a)
  obtain ⟨δ, m, e⟩ := (hd.comp (ψ := ((mkₐ O 𝔭).comp f).toRingHom) (MvPowerSeries.C.comp (Ideal.Quotient.mk 𝔠)) (by simp [hc])).tan (s := 𝔠)
    (fun a => dc a) (fun x m => by simpa [eq_zero_iff_mem.2 m] using dc 0)
  obtain ⟨δ', m', v, hv, q⟩ := H δ m
  obtain ⟨D, hD, e'⟩ := of_mem_tan m' (factor h.mem) fun _ => rfl
  exact ⟨v * u, mul_ne_zero hv hu, _, hd.lin (hD.comp π fun _ => rfl) v (-1), mk_surjective.forall.2 (by simp [hc, e', q, e]),
    fun x z => by simp [dk x z, z, show D 0 = 0 by simpa using e' 0, mul_assoc]⟩

theorem smoothAt_saturation_of_dualNumber_lift {f : Ser O σ →ₐ[O] Ser O τ} {𝔠 : Ideal (Ser O σ)} {I c : Ideal (Ser O τ)} [IsNoetherianRing (Ser O σ ⧸ 𝔠)]
    [IsNoetherianRing (Ser O τ ⧸ I)] (r : RegAt I c) (hp : (p : Ser O τ) ∉ c) (l : 𝔠 ≤ (sat I c).comap f)
    (H : ∀ d ∈ Tan ((mkₐ O (sat I c)).comp f) 𝔠, ∃ ψ : Ser O τ →ₐ[O] DualNumber (Ser O τ ⧸ sat I c), ∃ u ≠ 0,
      (∀ x, (ψ x).fst = mkₐ O (sat I c) x) ∧ I ≤ RingHom.ker ψ ∧ ∀ a, (ψ (f a)).snd = u * d a) :
    SmoothAt f 𝔠 (sat I c) (sat I c) := by
  have q := r.isPrime_sat
  have pc : c.IsPrime := r.1
  have l1 : I ≤ sat I c := le_sat pc
  have l2 : sat I c ≤ c := sat_le pc (le_of_regAt r) le_rfl
  have := FlaggedLoci.noeth l1 inferInstance
  have s := ((r.smoothAt hp).mono q l1 l2).congr (I' := sat I c) (l1.trans (le_sat q)) (sat_mono le_rfl l2) bot_le
  have : IsCNL (Ser O σ ⧸ 𝔠) := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (q.comap f).ne_top l)
  refine of_tan' s l fun d hd => ?_
  obtain ⟨ψ, u, hu, h1, h2, h3⟩ := H d hd
  let d' : Ser O τ →ₗ[O] (Ser O τ ⧸ sat I c) := ((TrivSqZeroExt.sndHom _ _).restrictScalars O).comp ψ.toLinearMap
  have e (x) : d' x = (ψ x).snd := rfl
  have mul (a b) : d' (a * b) = mkₐ O (sat I c) a * d' b + mkₐ O (sat I c) b * d' a := by
    simp only [e, map_mul, DualNumber.snd_mul, h1]; ring
  refine ⟨d', ⟨mul, fun x m => ?_⟩, u, hu, fun a => h3 a⟩
  obtain ⟨v, hv, m'⟩ := (mem_sat pc).1 m
  have z : d' (v * x) = 0 := by rw [e, show ψ (v * x) = 0 from h2 m']; rfl
  rw [mul, show mkₐ O (sat I c) x = 0 from eq_zero_iff_mem.2 m, zero_mul, add_zero] at z
  exact (mul_eq_zero.1 z).resolve_left fun k => hv (l2 (eq_zero_iff_mem.1 k))

theorem reg_dual {B : Type} [CommRing B] [IsDomain B] {x : DualNumber B} (h : x.fst ≠ 0) : x ∈ nonZeroDivisors (DualNumber B) := by
  refine mem_nonZeroDivisors_iff_right.2 fun y e => ?_
  have a : y.fst = 0 := by simpa [h] using congrArg TrivSqZeroExt.fst e
  have b := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul, a] at b
  exact TrivSqZeroExt.ext a (by simpa [h] using b)

end ArtinAllFieldsProofs.TwoFlagLocus.DivisorGermSmooth
