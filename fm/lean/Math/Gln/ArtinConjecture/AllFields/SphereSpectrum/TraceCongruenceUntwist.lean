import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwist
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld BaseChange₃ Iwasawa IsLocalRing MvPolynomial
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F₁ Fₙ : Fld E} (S : F.Lev) (W : Type) [CommRing W] [IsCoef p W]

variable (N) in
def flagEquiv : Iwasawa W (S.Tor N) ≃ₐ[W] Iwasawa W (S.Tor N) := .ofBijective ⟨S.onFlags W N, S.onFlags_algebraMap⟩ S.onFlags_bijective

theorem map_aug (ψ w₀) : (augIdeal W (lam S ψ w₀ N)).map (S.onFlags W _) = augIdeal W (lam S ψ w₀ N) := by
  rw [augIdeal, Ideal.map_span, Set.image_image]
  refine congrArg _ (Set.image_congr ?_)
  rintro _ ⟨i, w, g, rfl, d, -⟩
  simp only [map_sub, map_one, S.onFlags_of, S.flagWt_deep d, Units.val_one, one_smul]

variable {W}

theorem le_map_sup (I : Ideal (Iwasawa W (S.Tor N))) :
    I ⊔ Ideal.span {(p : Iwasawa W (S.Tor N))} ≤ I.map (S.onFlags W N) ⊔ Ideal.span {(p : Iwasawa W (S.Tor N))} :=
  sup_le (fun a m => sub_sub_cancel (S.onFlags W N a) a ▸ Submodule.sub_mem_sup (Ideal.mem_map_of_mem _ m) (Ideal.mem_span_singleton.2 (S.dvd_onFlags a)))
    le_sup_right

theorem onFlags_aeval {s} (t : Fin s → S.Tor N) (h : MvPolynomial (Fin s) W) : S.onFlags W N (aeval (fun i => of W (t i)) h) =
    aeval (fun i => of W (t i)) (bind₁ (fun i => padicIntHom p W (S.flagWt N (t i)) • X i) h) := by
  simp only [aeval_bind₁, map_smul, aeval_X, ← S.onFlags_of]
  exact comp_aeval_apply _ (flagEquiv N S W).toAlgHom h

variable {S} in
theorem untwist {S₁ : F₁.Lev} {Sₙ : Fₙ.Lev} {k D} {ν₀ : Sₙ.Tor N → S.Tor N} {ν₁ : Sₙ.Tor N → S₁.Tor N} {g I₀ I₁ Iₙ}
    (w₀ : ∀ t, S.flagWt N (ν₀ t) = S₁.flagWt N (ν₁ t))
    (h : TraceCongr k D ν₀ ν₁ g (Ideal.map (S.onFlags W N) I₀) (Ideal.map (S₁.onFlags W N) I₁) (Ideal.map (Sₙ.onFlags W N) Iₙ)) :
    TraceCongr k D ν₀ ν₁ g I₀ I₁ Iₙ := by
  obtain ⟨s, t, dense, h⟩ := h
  refine ⟨s, t, dense, fun f z a b => ?_⟩
  obtain ⟨f', M, dv, h⟩ := h f z (a.trans (Ideal.radical_mono (sup_le_sup_right (le_map_sup ..) _)))
    (b.trans (Ideal.radical_mono (sup_le_sup_right (le_map_sup ..) _)))
  obtain ⟨f', rfl⟩ := (S.onFlags_bijective (W := W)).2.comp_left f'
  refine ⟨f', M, fun j => by simpa using (dv j).sub (S.dvd_onFlags (f' j)), fun q m => ?_⟩
  replace m := Ideal.mem_map_of_mem (S₁.onFlags W N) m
  rw [Ideal.map_sup, Ideal.map_pow, map_maximalIdeal_of_surjective _ S₁.onFlags_bijective.2, onFlags_aeval] at m
  have := h _ m
  simp only [← w₀, ← onFlags_aeval] at this
  exact this.trans (dvd_of_eq (Algebra.trace_eq_of_algEquiv (Ideal.quotientEquivAlg (I₀ ⊔ Ideal.span (Set.range f')) _ (flagEquiv N S W)
    (by rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp]; rfl)) (Ideal.Quotient.mk _ _)))

end ArtinAllFields.SphereSpectrum
