import Gln.ArtinConjecture.AllFields.GaloisPoints.TurnSimple
import Gln.ArtinConjecture.AllFields.GaloisPoints.TurnPairs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {v : F.Prime}
open GenericPointOpenness

theorem Point.Mild.play_turns (c : Seeded n b S) {i k} (h : z.Mild {v} i k) (deep : Deep v) (coranks : z.coranks = n) (jordan : z.pt.Jordan v i) :
    ∀ᶠ T in z.play, ∀ l : S ≤ T, z.IsApartAtNewDeepPrimes T → (z.at l).Turns v i k := by
  have ok := c.toOk
  have : (I0 n b S).IsPrime := c.isPrime_I0
  obtain ⟨y, e⟩ : ∃ y : Point (Y n b S), y.ker = I0 n b S := ⟨_, Point.ker_ofPrime _⟩
  have le := e.trans_le h.le
  filter_upwards [h.play_special ok, Filter.eventually_all.2 (h.play_wronskian ok (c.seed y e) le)] with T sp W l s
  rintro j rfl
  have d := s.isDeep ok.deep
  have seed := (c.seed y e).at ok l fun w m => ⟨(s w m).1, apart_of_le le (s w m).2⟩
  have le' : (y.at l).ker ≤ (z.at l).ker := fun _ m => le m
  have A := fun a => (sp l s).dvd_gap (ok.mono l d) deep (by simpa only [Point.coranks, corank_at h.le l d] using coranks)
    (by rw [Point.pt_at]; exact jordan) seed le' (a := a)
  obtain ⟨a, m, one, ne⟩ := (sp l s).unit j
  obtain ⟨η, a1, η', a2, a3, u, hu, r, e⟩ := W j l s a m fun _ => one _ (by simp)
  obtain ⟨u', hu', r', e'⟩ := A a m (fun _ => one _ (by simp)) ne
  have P : (z.at l).specialFibrePrime.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le (sp l s).le)
  refine ⟨_, seed, le', A, η, a1, η', a2, a3, _, P.mul_notMem hu (P.mul_notMem hu' hu'), r * r' ^ 2, ?_⟩
  rw [← Ideal.Quotient.eq] at e e' ⊢
  simp only [RingHom.map_mul, RingHom.map_pow] at e e' ⊢
  have key {R : Type} [CommRing R] {u u' r r' d w g c : R} (e : u * d ^ 2 = w * r) (e' : u' * g = c * d * r') :
    u * (u' * u') * g ^ 2 = c ^ 2 * w * (r * r' ^ 2) := by linear_combination u * (u' * g + c * d * r') * e' + (c * r') ^ 2 * e
  exact key e e'

end ArtinAllFields.Gal
