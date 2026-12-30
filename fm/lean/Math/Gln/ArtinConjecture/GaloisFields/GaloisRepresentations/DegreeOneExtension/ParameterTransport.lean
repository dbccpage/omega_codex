import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DegreeOneExtension.WeilGroupConjugation
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.Par
noncomputable section
namespace ArtinGaloisProofs.deg1

variable {x y : LF} {φ : x.W →* y.W} (hc : Continuous φ) (hn : ∀ s w, nrm s (φ w) = nrm s w)

def tp {n : ℕ} (V : WD y n) : WD x n where
  ρ := V.ρ.comp φ
  N := V.N
  smooth := V.smooth.preimage hc
  nil := V.nil
  rel := fun w => by rw [MonoidHom.comp_apply, V.rel, hn]
  ss := fun w => V.ss _

theorem tp_rho_apply {n : ℕ} (V : WD y n) (w : x.W) : (tp hc hn V).ρ w = V.ρ (φ w) := rfl

theorem tp_N_eq {n : ℕ} (V : WD y n) : (tp hc hn V).N = V.N := rfl

theorem tp_irreducible_of_surjective (hs : Function.Surjective φ) {n : ℕ} {V : WD y n} (h : V.Irr) : (tp hc hn V).Irr := by
  refine ⟨h.1, fun S hS => h.2 S fun w' a ha => ?_⟩
  obtain ⟨w, rfl⟩ := hs w'
  exact hS w a ha

theorem tp_isSp {m n k : ℕ} {V : WD y m} {U : WD y n} (h : V.IsSpecialTwist k U) : (tp hc hn V).IsSpecialTwist k (tp hc hn U) := by
  obtain ⟨h1, j, hj, hr⟩ := h
  refine ⟨h1, j, hj, fun w => ?_⟩
  rw [tp_rho_apply, tp_rho_apply, hr, hn]

theorem tp_ess_zero_of_surjective (hs : Function.Surjective φ) {n : ℕ} {U : WD y n} (h : U.IsEssentiallyDiscreteParameter 0) : (tp hc hn U).IsEssentiallyDiscreteParameter 0 := by
  obtain ⟨⟨m, k, V, hV, hsp⟩, hd⟩ := h
  refine ⟨⟨m, k, tp hc hn V, tp_irreducible_of_surjective hc hn hs hV, tp_isSp hc hn hsp⟩, fun w => ?_⟩
  rw [tp_rho_apply, hd, hn]

theorem isSum_transport {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD y (d i)} {s : ι → ℂ} {U : WD y n}
    (h : WD.IsSum V s U) : WD.IsSum (fun i => tp hc hn (V i)) s (tp hc hn U) := by
  obtain ⟨h1, j, hj, hr⟩ := h
  refine ⟨h1, j, hj, fun i => ⟨(hr i).1, fun w => ?_⟩⟩
  rw [tp_rho_apply, tp_rho_apply, (hr i).2, hn]

theorem tp_smallF_of_surjective (hs : Function.Surjective φ) {n : ℕ} {U : WD y n} (h : SmallF U) : SmallF (tp hc hn U) := by
  obtain ⟨k, d, V, t, h1, h2, h3⟩ := h
  exact ⟨k, d, fun i => tp hc hn (V i), t, fun i => ⟨tp_ess_zero_of_surjective hc hn hs (h1 i).1, (h1 i).2⟩,
    isSum_transport hc hn h2, isSum_transport hc hn h3⟩

end ArtinGaloisProofs.deg1
