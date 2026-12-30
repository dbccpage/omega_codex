import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.Subdivision
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.OrbitRepresentatives
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FaceOrbitSplit
open ArtinGalois.Z ArtinGalois.SmallTriangulationOrientation

theorem orbit_split {G α β : Type} [Group G] (φ : G → α → α) (h1 : ∀ a, φ 1 a = a)
    (h2 : ∀ g h a, φ g (φ h a) = φ (g * h) a) (P : α → Prop) (s : Finset β) (w : β → ℤ) (p : β → α)
    (H : ∀ f : α → ℤ, (∀ g a, f (φ g a) = f a) → (∀ a, P a → f a = 0) → ∑ x ∈ s, w x * f (p x) = 0) :
    ∃ B : α →₀ ℤ, (∀ a ∈ B.support, P a ∧ ∃ x ∈ s, ∃ g, a = φ g (p x)) ∧
      ∀ f : α → ℂ, (∀ g a, f (φ g a) = f a) →
        ∑ x ∈ s, (w x : ℂ) * f (p x) = ∑ a ∈ B.support, (B a : ℂ) * f a := by
  let q : α → Set α := fun a => Set.range fun g => φ g a
  let good : α → Prop := fun a => ∃ g, P (φ g a)
  have hmem : ∀ a, a ∈ q a := fun a => ⟨1, h1 a⟩
  have hq : ∀ g a, q (φ g a) = q a := by
    intro g a
    ext b
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, (h2 h g a).symm⟩
    · rintro ⟨h, rfl⟩
      refine ⟨h * g⁻¹, ?_⟩
      show φ (h * g⁻¹) (φ g a) = φ h a
      rw [h2, inv_mul_cancel_right]
  have hgood : ∀ a b, q a = q b → good a → good b := by
    rintro a b he ⟨g, hg⟩
    obtain ⟨h, hh⟩ : a ∈ q b := he ▸ hmem a
    refine ⟨g * h, ?_⟩
    rw [← h2]
    exact (show φ h b = a from hh) ▸ hg
  let r : α → α := fun a => if h : good a then φ h.choose a else a
  let B : α →₀ ℤ := ∑ x ∈ s.filter (fun x => good (p x)), Finsupp.single (r (p x)) (w x)
  refine ⟨B, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, hx, hax⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ha)
    obtain ⟨hxs, hxg⟩ := Finset.mem_filter.1 hx
    have he : a = r (p x) := Finset.mem_singleton.1 (Finsupp.support_single_subset hax)
    have hr : r (p x) = φ hxg.choose (p x) := dif_pos hxg
    rw [he, hr]
    exact ⟨hxg.choose_spec, x, hxs, _, rfl⟩
  · intro f hf
    have hB : ∑ a ∈ B.support, (B a : ℂ) * f a = B.sum fun a n => (n : ℂ) * f a := rfl
    rw [hB, show B = ∑ x ∈ s.filter (fun x => good (p x)), Finsupp.single (r (p x)) (w x) from rfl,
      ← Finsupp.sum_finsetSum_index (h := fun a (n : ℤ) => (n : ℂ) * f a) (fun a => by simp)
      (fun a m n => by push_cast; ring)]
    have hs : ∀ x ∈ s.filter (fun x => good (p x)),
        (Finsupp.single (r (p x)) (w x)).sum (fun a n => (n : ℂ) * f a) = (w x : ℂ) * f (p x) := by
      intro x hx
      have hxg := (Finset.mem_filter.1 hx).2
      have hr : r (p x) = φ hxg.choose (p x) := dif_pos hxg
      rw [Finsupp.sum_single_index (by simp), hr, hf]
    rw [Finset.sum_congr rfl hs, ← Finset.sum_filter_add_sum_filter_not s (fun x => good (p x))]
    refine add_eq_left.2 ?_
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun x => q (p x)) (t := (s.filter fun x => ¬ good (p x)).image fun x => q (p x))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_eq_zero fun O hO => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hO
    have hb : ¬ good (p x₀) := (Finset.mem_filter.1 hx₀).2
    have hc : ∀ x ∈ (s.filter fun x => ¬ good (p x)).filter (fun x => q (p x) = q (p x₀)),
        (w x : ℂ) * f (p x) = (w x : ℂ) * f (p x₀) := by
      intro x hx
      obtain ⟨g, hg⟩ : p x ∈ q (p x₀) := (Finset.mem_filter.1 hx).2 ▸ hmem (p x)
      rw [← (show φ g (p x₀) = p x from hg), hf]
    have hset : (s.filter fun x => ¬ good (p x)).filter (fun x => q (p x) = q (p x₀)) =
        s.filter (fun x => q (p x) = q (p x₀)) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hx => hb (hgood _ _ h.2 hx)⟩, h.2⟩⟩
    rw [Finset.sum_congr rfl hc, ← Finset.sum_mul, hset, ← Int.cast_sum]
    have h0 := H (fun a => if q a = q (p x₀) then 1 else 0) (fun g a => by rw [hq])
      (fun a ha => if_neg fun he => hb (hgood _ _ he ⟨1, by rwa [h1]⟩))
    simp only [mul_ite, mul_one, mul_zero] at h0
    rw [Finset.sum_filter, h0, Int.cast_zero, zero_mul]

end ArtinGaloisProofs.FaceOrbitSplit

open ArtinGalois.Z ArtinGalois.SmallTriangulationOrientation in
theorem ArtinGalois.FactorFourRefinement.faceSplit_holds : ArtinGalois.FactorFourRefinement.FaceSplit := by
  unfold ArtinGalois.FactorFourRefinement.FaceSplit
  intro K _ _ N X c D _ _ _ hD H e
  obtain ⟨B, hB, hf⟩ := ArtinGaloisProofs.FaceOrbitSplit.orbit_split (fun g t => tr X g t) (fun t => ArtinGaloisProofs.TriangulationFreenessSplit.tr_one X t)
    (fun g h t => ArtinGaloisProofs.TriangulationFreenessSplit.tr_tr X g h t) (fun t => X.Bdc c (Finset.univ.image t))
    (D.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
    (fun x => D x.1 * (-1) ^ x.2.val) (fun x a => x.1 (e ▸ x.2.succAbove a)) (fun f h1 h2 => by
      rw [Finset.sum_product, ← H e f h1 h2]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _)
  refine ⟨B, fun τ hτ => ?_, fun f hfi => ?_⟩
  · obtain ⟨hP, ⟨σ, k⟩, hx, g, rfl⟩ := hB τ hτ
    obtain ⟨hc, hcomp, hsm⟩ := hD σ (Finset.mem_product.1 hx).1
    exact ⟨fun i => ArtinGaloisProofs.z6quo.act_cone X g (hc _), fun i j => congrArg (fun y => iK K N g • y) (hcomp _ _),
      ArtinGaloisProofs.TriangulationFreenessSplit.small_tr X g (fun i j v => hsm _ _ v), hP⟩
  · rw [← hf f hfi, Finset.sum_product]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
