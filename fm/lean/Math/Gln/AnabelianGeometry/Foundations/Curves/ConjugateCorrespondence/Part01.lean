import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Constants
noncomputable section
open Classical
namespace PadicSections.G.ConjugateCorrespondencePush
open PadicSections.B PadicSections.G.ZarhinThetaJacobians

variable {Ω F E : Type} [Field Ω] [Field F] [Field E] [Algebra Ω F] [Algebra Ω E]

theorem symm_comm (a : F →ₐ[Ω] E) (s : ConstantPreservingAut₃ Ω F) (si : ConstantPreservingAut₃ Ω E) (h : ∀ x, si.σ (a x) = a (s.σ x)) (x : F) :
    si.σ.symm (a x) = a (s.σ.symm x) := by
  rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]

theorem comap_push (a : F →ₐ[Ω] E) (s : ConstantPreservingAut₃ Ω F) (si : ConstantPreservingAut₃ Ω E) (h : ∀ x, si.σ (a x) = a (s.σ x))
    (W : HPlace Ω E) (V : HPlace Ω F) :
    (HPlace.push si W).1.comap a.toRingHom = (HPlace.push s V).1 ↔ W.1.comap a.toRingHom = V.1 := by
  have key : ∀ x, (x ∈ (HPlace.push si W).1.comap a.toRingHom ↔ a (s.σ.symm x) ∈ W.1) := fun x => by
    rw [ValuationSubring.mem_comap]
    show si.σ.symm (a x) ∈ W.1 ↔ _
    rw [symm_comm a s si h]
  have key2 : ∀ x, (x ∈ (HPlace.push s V).1 ↔ s.σ.symm x ∈ V.1) := fun x => Iff.rfl
  constructor
  · intro e
    ext y
    rw [ValuationSubring.mem_comap]
    have := (key (s.σ y)).symm.trans ((SetLike.ext_iff.1 e) (s.σ y) |>.trans (key2 (s.σ y)))
    simpa using this
  · intro e
    ext x
    rw [key, key2]
    have := SetLike.ext_iff.1 e (s.σ.symm x)
    rw [ValuationSubring.mem_comap] at this
    exact this

theorem pu_push_push (a : F →ₐ[Ω] E) (s : ConstantPreservingAut₃ Ω F) (si : ConstantPreservingAut₃ Ω E) (h : ∀ x, si.σ (a x) = a (s.σ x))
    {D : HDiv Ω F} {D' : HDiv Ω E} (hP : IsDivisorPullback₂ a D D') : IsDivisorPullback₂ a (HDiv.push s D) (HDiv.push si D') := by
  intro W V t u hWV ht hu
  obtain ⟨W₀, rfl⟩ : ∃ W₀, HPlace.push si W₀ = W := ⟨_, HPlace.push_inv si W⟩
  obtain ⟨V₀, rfl⟩ : ∃ V₀, HPlace.push s V₀ = V := ⟨_, HPlace.push_inv s V⟩
  have h0 := (comap_push a s si h W₀ V₀).1 hWV
  have ht0 := IsUnif.of_push s V₀ ht
  have hu0 := IsUnif.of_push si W₀ hu
  have e := hP W₀ V₀ _ _ h0 ht0 hu0
  rw [HDiv.push_apply, HDiv.push_apply]
  have h1 : (HPlace.push si W₀).1.valuation ((a t) ^ D V₀) = (HPlace.push si W₀).1.valuation (u ^ D' W₀) := by
    rw [HPlace.push_eq_iff, map_zpow₀ si.σ.symm, map_zpow₀ si.σ.symm, symm_comm a s si h,
      map_zpow₀ W₀.1.valuation, map_zpow₀ W₀.1.valuation]
    exact e
  rwa [map_zpow₀, map_zpow₀] at h1

theorem divisor_correspondence_push_of_compatible (b : F →ₐ[Ω] E) (s : ConstantPreservingAut₃ Ω F) (si : ConstantPreservingAut₃ Ω E) (h : ∀ x, si.σ (b x) = b (s.σ x))
    {D' : HDiv Ω E} {D'' : HDiv Ω F} (hP : IsDivisorPushforward b D' D'') : IsDivisorPushforward b (HDiv.push si D') (HDiv.push s D'') := by
  intro V
  obtain ⟨V₀, rfl⟩ : ∃ V₀, HPlace.push s V₀ = V := ⟨_, HPlace.push_inv s V⟩
  rw [HDiv.push_apply, hP V₀]
  show _ = (Finsupp.mapDomain (HPlace.push si) D').sum _
  have hs := Finsupp.sum_mapDomain_index (f := HPlace.push si) (s := D')
    (h := fun (W : HPlace Ω E) (n : ℤ) => if W.1.comap b.toRingHom = (HPlace.push s V₀).1 then n else 0)
    (fun _ => ite_self _) (fun _ _ _ => by split_ifs <;> simp)
  refine Eq.trans ?_ hs.symm
  apply Finsupp.sum_congr
  intro W _
  simp only [comap_push b s si h W V₀]

end PadicSections.G.ConjugateCorrespondencePush
