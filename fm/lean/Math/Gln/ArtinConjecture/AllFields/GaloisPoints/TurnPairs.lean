import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProducts.Triple
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z y : Point (Y n b S)} {v : F.Prime}

theorem Point.Mild.play_wronskian (ok : Ok n b S) {i k} (h : z.Mild {v} i k) (seed : y.IsSeed) (le : y.ker ≤ z.ker) (j : Fin n) :
    ∀ᶠ T in z.play, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → ∀ a ∈ T.U₀, (∀ m, T.proj ⟨v, m⟩ a = 1) →
      ∃ η ∈ T.homs ℤ_[p], ∃ η' ∈ T.homs ℤ_[p], (∀ g ∈ Dec v, η g = 0 ∧ η' g = 0) ∧
        (z.at l).DvdOn (y.at l) (Y0.ratio b T j.castSucc j.succ (wronskian T η η')) (Y0.ratio b T j.castSucc j.succ (T.zetaDifferential (T.kummerClass a)) ^ 2) := by
  obtain ⟨u, mu, u', mu', ne⟩ := TripleProducts.exists_e h.le j h.spans
  have cm {u} (m : u ∈ commutator F.G) : u ∈ clKer F.G S.set :=
    (QuotientGroup.eq_one_iff u).1 (Abelianization.commutator_subset_ker S.toCl.toMonoidHom m)
  have m : u * u' * u⁻¹ * u'⁻¹ ∈ BaseChange₃.comm₂ S := Subgroup.commutator_mem_commutator (cm mu) (cm mu')
  obtain ⟨w, hw⟩ := h.exists_apart
  have := (spots_prime h.le j.castSucc j.succ).1
  obtain ⟨h', m', W⟩ := TripleProducts.exists_wronskian (BaseChange₃.UnitsAndCharacters.hypU ok.full) (TripleProducts.link seed j) (z.characterRatioPrimes j.castSucc j.succ) (w := w.place)
    (by rw [collides_spots h.le, F.prime_place]; exact TripleProducts.not_collides h.le hw) m
  filter_upwards [TripleProducts.play_pair z m, TripleProducts.play_pair z m']
  rintro T ⟨q, q', η, P, t, t'⟩ ⟨r, r', η', P', s, s'⟩ l sp a ha one
  have spy : y.IsApartAtNewDeepPrimes T := fun w m => ⟨(sp w m).1, GenericPointOpenness.apart_of_le le (sp w m).2⟩
  have ok' := ok.mono l (sp.isDeep ok.deep)
  have seed' := seed.at ok l spy
  have hη := Fld.Lev.homs_mono _ (TripleProducts.add_le (TripleProducts.add_le l t) t') P.hom
  have old := S.mem_primes.1 (h.subset (Finset.mem_singleton_self v))
  refine ⟨η, hη, η', Fld.Lev.homs_mono _ (TripleProducts.add_le (TripleProducts.add_le l s) s') P'.hom, fun g hg => ⟨P.van _ old g hg, P'.van _ old g hg⟩, ?_⟩
  obtain ⟨c, hc, W⟩ := W T l (spy.spares seed.le Fin.castSucc_lt_succ.ne)
  obtain ⟨a', ha', e⟩ := BaseChange₃.UnitsAndCharacters.kummerClass_surjective (η := BaseChange₃.bar η) (BaseChange₃.UnitsAndCharacters.surj_of_full ok'.full) (by
    obtain ⟨ξ, c, e⟩ := BaseChange₃.UnitsAndCharacters.exists_additiveCharacter_comp_toCl hη
    rw [e]; exact BaseChange₃.UnitsAndCharacters.comp_mem_homs (ξ := fun x => PadicInt.toZMod (ξ x)) fun _ _ => by simp [BaseChange₃.UnitsAndCharacters.additiveCharacter_mul c])
  refine TripleProducts.dvdOn (z := z.at l) ok' seed' (fun _ m => le m) ha.1 ha' (fun w => ?_) (by rw [Point.pt_at]; exact ne)
    (TripleProducts.tripleAt_pair _ ok' seed'.apart (fun g m => ?_) (fun g m => ?_) mu mu' P t t' ha' e) (c := c) ?_ ?_
  · obtain rfl | n := eq_or_ne w.1 v
    exacts [.inl (one w.2), .inr ((h.at ok l sp).apart w w.2 (by simpa using n))]
  · rw [Point.pt_at]; exact TripleProducts.x_one y (TripleProducts.x_ramKer m)
  · rw [Point.pt_at]; exact y.isPt.unr g m
  · rwa [spots_at h.le]
  · rw [spots_at seed.le, e]; exact W P P' t t' s s'

end ArtinAllFields.Gal
