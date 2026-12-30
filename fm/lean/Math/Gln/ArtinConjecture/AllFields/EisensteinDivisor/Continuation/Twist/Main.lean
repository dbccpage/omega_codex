import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Twist.ThickLaw
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Node.LawDegree
namespace ArtinAllFields.EisensteinContinuation₃.Eis.Twist
open IsLocalRing
variable {Λ D U Z 𝒟 : Type} [CommRing Λ] [CommRing D] [CommRing Z] [IsLocalRing Z] [CommRing 𝒟] [IsDomain 𝒟]
  {S : Eis Λ U} {𝔶 : Ideal Λ} {χ : Λ →+* Z} {T : S.Twist 𝔶 χ} {ρ : Z →+* D} {γ γ' : U → Z}

structure IsFixed (T : S.Twist 𝔶 χ) (π : Λ →+* 𝒟) : Prop where
  prime : Prime (S.p : 𝒟)
  fix : ∀ x, π (T.gΛ x) = π x
  mapL : π S.L = 0
  good : S.Good ((Ideal.span {(S.p : 𝒟)}).comap π)
  le : (Ideal.span {(S.p : 𝒟)}).comap π ≤ 𝔶 ⊓ (maximalIdeal Z).comap χ
  not_dvd : ∀ s ∉ 𝔶, π (s * S.dL T.u) ∉ Ideal.span {(S.p : 𝒟), π (S.dL T.e)}

theorem IsThick.isLaw (site : S.Site 𝔶 (ρ.comp χ)) (h : T.IsThick γ) : S.IsLaw 𝔶 (ρ.comp χ) (ρ ∘ γ) := by
  have hL : ρ (χ S.L) = 0 := site.mapL
  have hL' : ρ (χ S.L') = 0 := site.mapL'
  refine ⟨⟨fun a b => ?_, h.unit.imp fun a u d => site.prime.not_dvd_one (d.trans (u.map ρ).dvd)⟩,
    fun k b 𝔤 le g a ha => ?_⟩
  · obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.1 (h.modp a b)
    exact Dvd.intro_left (ρ x) (by simpa [hL] using congrArg ρ e)
  · obtain ⟨s, hs, r, e⟩ := h.sec 𝔤 le g a ha b k
    rw [sup_comm, Ideal.mem_span_singleton_sup, plus, Ideal.map_span, Set.image_pair] at e
    obtain ⟨x, y, hy, e⟩ := e
    obtain ⟨y, z, rfl⟩ := Ideal.mem_span_pair.1 hy
    exact ⟨s, hs, r, Dvd.intro_left (ρ x) (by simpa [hL, hL'] using congrArg ρ e)⟩

theorem IsThick.not_trivial (flat : χ.Flat) (nodal : S.Nodal 𝔶) (site : S.Site 𝔶 (ρ.comp χ))
    {π : Λ →+* 𝒟} (fixed : T.IsFixed π) (h : T.IsThick γ) (h' : T.IsThick γ') :
    ¬ S.Iso 𝔶 (ρ.comp χ) (ρ ∘ γ * ρ ∘ γ') 1 := fun iso => by
  obtain ⟨R, _, ι, H⟩ := TrivialisationTwist.exists_loc nodal fixed.good (fixed.le.trans inf_le_left)
  have fix : ∀ s ∉ (Ideal.span {(S.p : 𝒟)}).comap π, T.gΛ s ∉ (Ideal.span {(S.p : 𝒟)}).comap π :=
    fun s hs => by rwa [Ideal.mem_comap, fixed.fix]
  obtain ⟨g, hg⟩ : ∃ g : R →+* R, ∀ r, g (ι r) = ι (T.gΛ r) :=
    H.lift R (ι.comp T.gΛ.toRingHom) (H.map_gL T) fun s hs => H.unit _ (fix s hs)
  obtain ⟨u, x, law, same⟩ := TrivialisationTwist.exists_isLocalRingLaw_of_isThick H flat (fixed.le.trans inf_le_right) hg fix h
  obtain ⟨u', x', law', same'⟩ := TrivialisationTwist.exists_isLocalRingLaw_of_isThick H flat (fixed.le.trans inf_le_right) hg fix h'
  obtain ⟨F, hF⟩ := TrivialisationTwist.exists_gen H site (γ := γ * γ') (u := u * u') (x := fun a => x a * x' a)
    (fun a => by rw [Pi.mul_apply, mul_mul_mul_comm]; exact (same a).mul (same' a)) (by rwa [map_comp_mul])
  obtain ⟨s, hs, e⟩ := H.divides site hg law law' hF fixed.prime fixed.fix fixed.mapL
    fun _ => Ideal.mem_comap.trans Ideal.mem_span_singleton
  exact fixed.not_dvd s hs e

theorem IsThick.iso (flat : χ.Flat) (site : S.Site 𝔶 (ρ.comp χ)) {π : Λ →+* 𝒟} (fixed : T.IsFixed π)
    (h : T.IsThick γ) (h' : T.IsThick γ') (pos : S.Positive 𝔶 (ρ.comp χ) (ρ ∘ γ')) :
    S.Iso 𝔶 (ρ.comp χ) (ρ ∘ γ) (ρ ∘ γ') := by
  rcases (h.isLaw site).trichotomy site pos with e | e | e
  · exact e
  · exact (h.not_trivial flat pos.nodal site fixed h (by simpa using e.mul site e)).elim
  · exact (h.not_trivial flat pos.nodal site fixed h' e).elim

end ArtinAllFields.EisensteinContinuation₃.Eis.Twist
