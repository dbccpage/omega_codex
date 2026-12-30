import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02

noncomputable section
open Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (ComplexAutomorphismsOver IntegersInComplex To AutomorphismCondition₂)
theorem eighthReduction_of_hypotheses (sh : SH) (ls : LS) (pa : PA) (ps : PS) : PE := by
  intro F g A E ι l _ rm
  obtain ⟨B, hB⟩ := A.pol.lat
  have hf : ∀ t, ∃ f : HilbertEigenformVarieties.TorusAmbientSpace g →ₗ[ℝ] HilbertEigenformVarieties.TorusAmbientSpace g, ∀ z : HilbertEigenformVarieties.TorusAmbientSpace g, ι t z = (f z : HilbertEigenformVarieties.TorusAmbientSpace g) := fun t => let ⟨f, _, h⟩ := (rm.hom t).1; ⟨f.restrictScalars ℝ, h⟩
  replace pa := pa _ A.Λ _ B hB E (IntegersInComplex E) rm.fin (fun _ => .rfl) ι (by rw [rm.dim]) hf l
  replace ps := ps _ A.Λ _ B hB E (IntegersInComplex E) rm.fin (fun _ => .rfl) ι (by rw [rm.dim]) hf l
  have tk : ∀ σ, ∀ x ∈ Tk A.Pt l, A.α σ ∘ x ∈ Tk A.Pt l := fun σ x m => ⟨(congrArg (A.α σ) m.1).trans (map_zero _), fun n => (map_nsmul (A.α σ) l _).symm.trans (congrArg (A.α σ) (m.2 n))⟩
  have h2 : ∀ (j : IntegersInComplex E →+* ℂ_[l]) c, Fn ι j c → ∃ r : _ → M2 ℂ_[l], ∀ x ∈ A.TorusTateModule l, ∀ σ, c (A.α σ ∘ x) = r σ *ᵥ c x := fun j c f => by
    choose m hm using fun σ i => (pa j).2 c (fun x => c (A.α σ ∘ x) i) f ⟨1, fun x a => ⟨(norm_le_pi_norm _ i).trans (f.2 _ (tk σ x a)).1, fun y b => by
      beta_reduce
      rw [show A.α σ ∘ (x + y) = A.α σ ∘ x + A.α σ ∘ y from funext fun n => map_add (A.α σ) _ _, (f.2 _ (tk σ x a)).2.1 _ (tk σ y b)]; rfl⟩⟩ fun x a t => by
      rw [show A.α σ ∘ ι t ∘ x = ι t ∘ A.α σ ∘ x from funext fun n => (DFunLike.congr_fun ((rm.hom t).2 σ).eq (x n)).symm, (f.2 _ (tk σ x a)).2.2]; rfl
    exact ⟨fun σ => Matrix.of (m σ), fun x a σ => funext fun i => hm σ i x a⟩
  have pl : ∀ (j : IntegersInComplex E →+* ℂ_[l]) c r, Fn ι j c → (∀ x ∈ A.TorusTateModule l, ∀ σ, c (A.α σ ∘ x) = r σ *ᵥ c x) → A.IsPlaneActionOfEmbedding ι j r := fun j c r f h =>
    ⟨c, f.1, fun x a => ⟨(f.2 x a).1, (f.2 x a).2.1, (f.2 x a).2.2, h x a⟩⟩
  refine ⟨fun j => let ⟨c, f⟩ := (pa j).1; (h2 j c f).imp fun r => pl j c r f, h2, fun σ h k y o => ?_⟩
  obtain ⟨x, a, rfl⟩ := (ls _ A.Λ _ B hB l).1 k y o
  obtain ⟨_, z⟩ := sh A.Pt l 0 ⟨0, by simp⟩
  refine sub_eq_zero.1 (congrFun (ps _ (z 0 _ (tk σ x a) x a).1 fun j c f => funext fun i => ?_) k)
  obtain ⟨r, hr⟩ := h2 j c f
  obtain ⟨_, w⟩ := sh A.Pt l (fun x => c x i) ⟨1, fun x a => ⟨(norm_le_pi_norm _ i).trans (f.2 x a).1, fun y b => congrFun ((f.2 x a).2.1 y b) i⟩⟩
  refine (w 0 _ (tk σ x a) x a).2.1.trans ?_
  simp [hr x a, h j r (pl j c r f hr)]
end ProPGrothendieck.GrothendieckReductions.S
