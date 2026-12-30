import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentVectorsFromPrimes
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.SystemOfParameters
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

theorem principleY (S₀ : F.Lev) (B : ∀ S, Point (Y n b S) → Prop) (m : ∀ S, Point (Y n b S) → ℕ) (c : ℕ)
    (hB : ∀ S, OpenOn (I0 n b S) fun z => ¬ B S z) (hm : ∀ S r, OpenOn (I0 n b S) fun z => m S z ≤ r)
    (down : ∀ S T (h : S ≤ T), T.IsDeep → ∀ z, I0 n b S ≤ z.ker → B T (z.at h) → B S z ∧ m T (z.at h) ≤ m S z)
    (step : ∀ᶠ S in big F, S₀ ≤ S → ∀ z, I0 n b S ≤ z.ker → B S z → expectedDimension n S < z.dim + c → ∀ᶠ T in big F, ∀ (h : S ≤ T) y,
      y.ker ≤ (z.at h).ker → I0 n b T ≤ y.ker → B T y → m T y = m S z → y.dim + c ≤ expectedDimension n T) :
    ∀ᶠ T in big F, S₀ ≤ T → ∀ y, I0 n b T ≤ y.ker → B T y → y.dim + c ≤ expectedDimension n T := by
  refine (principle (R := Y n b) (lower n b) (expectedDimension n) S₀ (fun S z => I0 n b S ≤ z.ker ∧ B S z) m c
    (fun S T h _ d => ⟨lower_surjective h, exists_ker_lower h d⟩) (fun S _ _ => ?_) (fun S T h _ d z y l a => ?_) ?_).mono
    fun T H l y a c => H l y ⟨a, c⟩
  · obtain ⟨I, H⟩ := hB S
    exact ⟨I0 n b S ⊔ I, fun z => by rw [sup_le_iff]; exact and_congr_right fun a => not_iff_not.1 (H z a)⟩
  · have h0 := (I0_le_at h).1 (a.1.trans l)
    obtain ⟨x, e⟩ := down S T h d z h0 (by_contra fun c => (hB T).of_le a.1 l c a.2)
    exact ⟨⟨h0, x⟩, (hm T _).of_le a.1 l e⟩
  · exact step.mono fun S H l z a e => (H l z a.1 a.2 e).mono fun T H h y l a e' => by have := H h y l a.1 a.2 e'; omega

theorem eventually_codim_free (h : F.IsBase (n + 1) b.A) (S : F.Lev) : ∀ᶠ T in big F, S ≤ T → ∀ z : Point (Y n b T),
    (p : Y n b T) ∈ z.ker → IsFree S.primes z ∨ z.dim + (F.d / 4 + 20) ≤ expectedDimension n T := by
  classical
  have hp {T : F.Lev} {I : Ideal (Y n b T)} := (Ideal.span_singleton_le_iff_mem I (x := p)).2
  refine (principleY (n := n) (b := b) S (fun _ z => ¬ IsFree S.primes z) (fun _ _ => 0) (F.d / 4 + 20 + n)
    (fun T => by simpa using (openOn_free S.primes).mono (hp p_mem_I0))
    (fun _ _ => ⟨⊤, fun z _ => by simpa using Ideal.IsPrime.ne_top inferInstance⟩)
    (fun _ _ l d z _ a => ⟨fun f => a (f.at l d), le_rfl⟩) ?_).mono fun T H l y a => or_iff_not_imp_left.2 fun f => ?_
  · filter_upwards [eventually_spans h, eventually_ok_of_isBase h] with T H ok l z h0 _ e
    filter_upwards [eventually_free ok h0 (by_contra fun c => (H z h0 c).not_gt e), eventually_deep] with U f d l' y le y0 c
    exact (c ((openOn_free _).of_le (hp (y0 p_mem_I0)) le ((f l').anti d (primes_subset.2 l)))).elim
  · obtain ⟨z, le, ht, e⟩ := y.exists_cut (Finset.univ.image (upt n b T).t) (by
      simpa [GPt.coord, Frame.o] using fun j => (isLocPt_universalPoint n b T).mem (.t j))
    have := H l z (Ideal.span_le.2 (Set.insert_subset (le a) (Set.range_subset_iff.2 fun j => ht _ (by simp))))
      fun c => f ((openOn_free _).of_le (hp a) le c)
    have := (Finset.card_image_le (s := .univ) (f := (upt n b T).t)).trans (Finset.card_fin n).le
    omega

theorem eventually_clean (h : F.IsBase (n + 1) b.A) : ∀ᶠ T in big F, Clean n b T := by
  filter_upwards [eventually_codim_free h (wildLev F), eventually_ok_of_isBase h] with T H ok
  exact ⟨ok, fun z a => (H (wildLev_le T) z a).imp_left (·.anti ok.deep (by simp))⟩

theorem Clean.mono (h : Clean n b S) (l : S ≤ T) (d : T.IsDeep) : Clean n b T := by
  refine ⟨h.toOk.mono l d, fun y a => ?_⟩
  obtain ⟨s, hs, c⟩ := exists_ker_lower (n := n) (b := b) l d
  obtain ⟨z, le, hz, e⟩ := y.exists_cut s fun x hx => le_maximalIdeal (RingHom.ker_ne_top (lower n b l)) (hs ▸ Ideal.subset_span hx)
  obtain ⟨z, rfl⟩ := z.exists_comap (lower_surjective l) (hs ▸ Ideal.span_le.2 hz)
  rw [Point.dim_comap (lower_surjective l)] at e
  exact (h.free z (map_natCast (lower n b l) p ▸ Ideal.mem_comap.1 (le a))).imp
    (fun f => (openOn_free _).of_le ((Ideal.span_singleton_le_iff_mem _).2 a) le (f.at l d)) (by omega)

theorem Clean.general (h : Clean n b S) (hp : (p : Y n b S) ∈ z.ker) (hz : expectedDimension n S < z.dim + 20) :
    IsFree ∅ z ∧ z.tangentDim (ts n b S) ≤ expectedDimension n S ∧ ∀ v, Wild v → z.pt.Indep v ∧ z.pt.Distinct v ∧ z.pt.SpansAt v :=
  have f := (h.free z hp).resolve_right (by omega)
  ⟨f, f.tangentDim_le h.toOk fun _ a => (f.general h.toOk hz a).2.1, fun _ => f.general h.toOk hz⟩

theorem I0_le_max : I0 n b S ≤ maximalIdeal _ := Ideal.span_le.2 (Set.insert_subset (isLocPt_universalPoint n b S).p_mem
  (Set.range_subset_iff.2 fun j => by simpa [GPt.coord, Frame.o] using (isLocPt_universalPoint n b S).mem (.t j)))

theorem Clean.nice (h : Clean n b S) : IsNice p ⊥ (upt n b S).t (expectedDimension n S) :=
  ⟨h.isCut, ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le bot_le I0_le_max), fun z a =>
    or_iff_not_imp_right.2 fun e =>
      have hp := a (Ideal.mem_sup_right p_mem_I0)
      (Point.tangentDim_anti hp Set.subset_union_right).trans (h.general hp (by omega)).2.1⟩

theorem Clean.nice_root (h : Clean n b S) (α : Root F n) :
    IsNice p ((upt n b S).rootIdeal α) (upt n b S).t (expectedDimension n S - (α.v.place.locDeg F.G + 1)) :=
  ⟨h.isCut_root α, ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le (rootIdeal_le_max α) I0_le_max), fun z a =>
    or_iff_not_imp_right.2 fun e =>
      have := h.base.deg_le _ α.wild
      Nat.le_sub_of_add_le (((h.free z (a (Ideal.mem_sup_right p_mem_I0))).resolve_right (by omega)).root h.toOk α
        (le_sup_left.trans a) (by omega)).1⟩

theorem Clean.isPrime (h : Clean n b S) (c) : (face p (upt n b S).t c).IsPrime := by simpa using h.nice.isPrime c
theorem Clean.isPrime_I0 (h : Clean n b S) : (I0 n b S).IsPrime := by simpa using h.isPrime .univ
theorem Clean.isDomain (h : Clean n b S) : IsDomain (Y n b S) :=
  have : (⊥ : Ideal (Y n b S)).IsPrime := by simpa using h.isPrime ∅
  .of_bot_isPrime _
theorem Clean.dim_generic (h : Clean n b S) (hz : z.ker = I0 n b S) : z.dim = expectedDimension n S := by
  simpa [← add_assoc] using h.nice.dim_eq .univ (z := z) (by simpa using hz)

end ArtinAllFields.Gal
