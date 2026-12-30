import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Injectivity
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open Polynomial IsLocalRing ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.AdicCompletionFacts

variable {S T : Type} [CommRing S] [CommRing T] [IsNoetherianRing S] [IsNoetherianRing T] [Algebra S T]
  [Module.Finite S T] {𝔮 : Ideal S} [𝔮.IsPrime] {𝔭 : Ideal T} [𝔭.IsPrime]

theorem tors_free (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) [IsDomain S] [IsDomain T]
    [IsDomain (Hat 𝔮)] (hinj : Function.Injective (algebraMap S T)) (r : Hat 𝔮) (hr : r ≠ 0) (a : Hat 𝔭)
    (ha : F r * a = 0) : a = 0 := by
  obtain ⟨e, he, -, G, H', -, hGF, hHG, -, -, -⟩ := core F hF
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (G a)
  have h1 : G (F r * a) = 0 := by rw [ha, map_zero]
  rw [map_mul, ← RingHom.comp_apply G F, hGF, ← hw, ← Ideal.Quotient.mk_algebraMap, ← map_mul] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  have h2' : algebraMap (Hat 𝔮) (TensorProduct S (Hat 𝔮) T) r * (w * e) = 0 := by
    rw [← mul_assoc, ← hc, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have h2 : r • (w * e) = 0 := by rw [← h2']; exact Algebra.smul_def r (w * e)
  have htf : ∀ (s : S) (t : T), s ≠ 0 → s • t = 0 → t = 0 := by
    intro s t hs h
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.1 h).resolve_left ((map_ne_zero_iff _ hinj).2 hs)
  obtain ⟨n, f, hf⟩ := exists_embedding (S := S) (V := T) htf
  haveI : Module.Flat S (Hat 𝔮) := Module.Flat.trans S (Localization.AtPrime 𝔮) _
  have h3 : w * e = 0 := tensor_eq_zero f hf r (w * e) hr h2
  calc a = H' (G a) := (RingHom.congr_fun hHG a).symm
    _ = H' (Ideal.Quotient.mk _ (w * e)) := by
      rw [← hw]
      exact congrArg H' (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨w, by rw [mul_sub, mul_one]⟩))
    _ = 0 := by rw [h3, map_zero, map_zero]

theorem gen_poly (F : Hat 𝔮 →+* Hat 𝔭) (hF : IsHatMap (algebraMap S T) 𝔮 𝔭 F) [IsDomain (Hat 𝔮)]
    (hS : ∀ s : S, s ≠ 0 → toHat 𝔮 s ≠ 0)
    (hcl : Subring.closure (Set.range F ∪ Set.range (toHat 𝔭)) = ⊤) (t0 : T)
    (hprim : ∀ u : T, ∃ s : S, s ≠ 0 ∧ ∃ g : S[X], algebraMap S T s * u = aeval t0 g) (a : Hat 𝔭) :
    ∃ r : Hat 𝔮, r ≠ 0 ∧ ∃ h : (Hat 𝔮)[X], F r * a = h.eval₂ F (toHat 𝔭 t0) := by
  have ha : a ∈ Subring.closure (Set.range F ∪ Set.range (toHat 𝔭)) := hcl ▸ Subring.mem_top a
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r', rfl⟩ | ⟨u, rfl⟩
    · exact ⟨1, one_ne_zero, C r', by rw [eval₂_C, map_one, one_mul]⟩
    · obtain ⟨s, hs, g, hg⟩ := hprim u
      refine ⟨toHat 𝔮 s, hS s hs, g.map (toHat 𝔮), ?_⟩
      rw [eval₂_map, hF.2, ← map_mul, hg, aeval_def, hom_eval₂]
      rw [show (toHat 𝔭).comp (algebraMap S T) = F.comp (toHat 𝔮) from RingHom.ext fun z => (hF.2 z).symm]
  | zero => exact ⟨1, one_ne_zero, 0, by rw [mul_zero, eval₂_zero]⟩
  | one => exact ⟨1, one_ne_zero, 1, by rw [mul_one, map_one, eval₂_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨r1, hr1, h1, e1⟩ := hx
    obtain ⟨r2, hr2, h2, e2⟩ := hy
    refine ⟨r1 * r2, mul_ne_zero hr1 hr2, C r2 * h1 + C r1 * h2, ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, ← e1, ← e2, map_mul]
    ring
  | neg x _ hx =>
    obtain ⟨r1, hr1, h1, e1⟩ := hx
    exact ⟨r1, hr1, -h1, by rw [eval₂_neg, ← e1, mul_neg]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r1, hr1, h1, e1⟩ := hx
    obtain ⟨r2, hr2, h2, e2⟩ := hy
    refine ⟨r1 * r2, mul_ne_zero hr1 hr2, h1 * h2, ?_⟩
    rw [eval₂_mul, ← e1, ← e2, map_mul]
    ring
end ArtinGaloisProofs.ConductorAdjoinRoot
