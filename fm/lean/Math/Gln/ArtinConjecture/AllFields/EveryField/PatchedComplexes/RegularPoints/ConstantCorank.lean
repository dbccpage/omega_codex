import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.IndependentCoincidences
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {b : Gal.Frame D.K} {z : Point (Y n b S)} {i l : Fin (n + 1)}
open Gal.GaloisCoincidences

theorem exists_stuck (dp : S.IsDeep) (l1 : S.L1) (h0 : I0 n b S ≤ z.ker) (ne : i ≠ l) {β γ} (hβ : β ∈ z.arrows i l) (hγ : γ ∈ z.arrows l i) :
    ∃ e, IsCorner (Y n b S) S (fun g (_ : Unit) => β.1 g) (fun g _ => γ.1 g) e ∧ ∀ T (h : S ≤ T), T.IsDeep → (∀ w ∈ T.primes \ S.primes, z.pt.Good w S) →
      ∀ y : Point (Y n b T), I0 n b T ≤ y.ker → y.ker ≤ (z.at h).ker → GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l y = GaloisCoincidences.rk (GaloisCoincidences.std D.K i l) i l z →
      ∀ d ∈ (upt n b T).fib (z.f.comp (lower n b h)) S.primes, (∀ a ∈ y.ker, d.1 a = 0) → ∀ c : D.K.Prime → z.k,
      (∀ w ∉ S.primes, ∀ j, d.1 ((upt n b T).χ j (tau w)) = c w * z.pt.χ j (frob w)) → ∑ w ∈ T.primes \ S.primes, c w * GaloisPointDerivations.th z.pt i l β.1 γ.1 e (frob w) = 0 := by
  obtain ⟨ρ, o⟩ := exists_opp h0 i l
  have hP := z.isPt.toIsFlagged
  have ht := (I0_le_iff.1 h0).2
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 o.char
  have key {v} (hv : v ∈ S.primes) {β} (a : GaloisCoincidences.IsLoc v (Y n b S) (z.pt.ratio i l) β) (sl : Deep v → β (tau v) = z.pt.slope b i l v * β (frob v))
      (w : Wild v ∧ up v = decide (l < i) → ∃ c, ∀ g ∈ Dec v, β g = (z.pt.ratio i l g - 1) * c) : GaloisCoincidences.pr v (Y n b S) β γ.1 = 0 :=
    (em _).elim (fun x => (w x).elim fun _ => o.localProduct_eq_zero_of_coboundary (GaloisCoincidences.isLoc hγ)) fun x => localProduct_eq_zero_of_slope dp h0 ne hγ hv x a sl
  have cβ := isCoc o.eq hβ.1 hβ.2.1 hβ.2.2.1
  have cγ := isCoc o.eq' hγ.1 hγ.2.1 hγ.2.2.1
  obtain ⟨e, he⟩ := exists_corner o.rep cβ cγ D.f1 l1 fun v hv => key hv (GaloisCoincidences.isLoc hβ) (hβ.2.2.2.1 v) fun w => ⟨_, hβ.2.2.2.2.1 v w⟩
  obtain ⟨u, hu⟩ := sum_pair_lift o.rep cβ cγ he
  refine ⟨e, he, fun T h dT good y y0 le rk d hd hy c τ => ?_⟩
  obtain ⟨β', ct, der⟩ : ∃ β' : D.K.G → z.k, IsCont (Y n b T) (X := (z.at h).k) β' ∧ GaloisCoincidences.IsDer b S.primes i l z.pt (GaloisCoincidences.std D.K i l)
      (S.primes ∪ T.primes \ S.primes : Finset _) (fun g => d.1 ((upt n b T).ratio i l g) / z.pt.ratio i l g) β.1 β' := by
    rw [Finset.union_sdiff_of_subset (primes_subset.2 h)]
    refine GaloisCoincidences.exists_der dT y0 le (z.pt_at h) (steady_std (y0.trans le)) (rk.trans (rk_at h0 h dT ..).symm) hd ⟨hd.1.1, hd.1.2.1, hy⟩ _ (fun w q => ?_) ?_
      (by rw [arrowsWith_at h0 h dT]; exact hβ)
    · refine ⟨fun x => q (x.mem T), z.isPt.η_zero w fun x => q (T.mem_primes.2 (h x.2)), fun j => ?_⟩
      rw [(isLocPt_universalPoint n b T).η_zero w fun x => q (T.mem_primes.2 x.2)]; exact GaloisCoincidences.d_zero hd.1
    · rintro g ⟨w, q, hg⟩
      exact (ratio_map _ z.f ..).trans ((congrArg z.f (ratio_unr ⟨w, fun m => q (T.prime_mem_primes.2 (h m)), hg⟩)).trans z.f.map_one)
  obtain ⟨h1, h2, h3, h4⟩ := GaloisPointDerivations.dlog_ratio h0 h hd i l _ fun _ => rfl
  have E := (hu (T.primes \ S.primes) _ (fun g _ => β' g) (fun w m => ⟨(good w m).1, by
      simpa [o.eq, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, sub_eq_zero, mul_inv_eq_one₀ (GaloisPointDerivations.χ_ne hP ht _ _)] using (good w m).2.ne ne⟩) h1 h2 h3
    ⟨fun g g' => by ext ⟨⟩; simp [Matrix.mulVec, dotProduct, o.eq, der.mul], .pi fun _ => cont_down h ct,
      fun g hg => ⟨funext fun _ => (der.unr g hg).1, (der.unr g hg).2⟩⟩).symm.trans (Finset.sum_eq_zero fun v hv =>
    key hv ⟨cont_down h ct, fun g hg g' => by simp only [der.mul, der.old v hv g hg, zero_mul, add_zero]⟩ (der.deep v hv) (der.wild v))
  refine .trans (Finset.sum_congr rfl fun w m => ?_) ((smul_eq_zero_iff_eq u).1 E)
  have g := good w m
  have := sub_ne_zero.2 (g.2.ne ne)
  have := GaloisPointDerivations.χ_ne hP ht l (frob w)
  simp only [h4, GaloisPointDerivations.χ_unr hP (Gal.Det.tau_off g.1.deep g.1.notMem), div_one, τ w g.1.notMem]
  simp [Gal.theta, GaloisPointDerivations.th, Matrix.mulVec, o.eq, GPt.ratio, GaloisPointDerivations.χ_inv hP ht, GaloisPointDerivations.Coc.inv hP ht hγ.1]
  field

theorem rk_mono {y : Point (Y n b S)} (y0 : I0 n b S ≤ y.ker) (le : y.ker ≤ z.ker) (L) : GaloisCoincidences.rk L i l y ≤ GaloisCoincidences.rk L i l z := by
  obtain ⟨J, h⟩ := openOn_rk (b := b) (S := S) L i l (GaloisCoincidences.rk L i l z)
  exact (h y y0).2 fun k => (h z (y0.trans le)).1 le_rfl (k.trans le)

end ArtinAllFields.EF.Sh.RegularPoints
