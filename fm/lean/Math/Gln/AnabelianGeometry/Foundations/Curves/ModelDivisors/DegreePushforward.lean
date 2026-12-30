import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.PicardPushforward
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

section A
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]

theorem exists_const_image_integral_iff {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : Ac b.j k τ) {σ : Au l}
    (hσ : IsIsometryFixingField k σ) : ∀ c, ∃ c', (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧ (c ∈ b.O ↔ c' ∈ b.O) := by
  intro c
  obtain ⟨c', h1, h2⟩ := hA.cst σ hσ c
  refine ⟨c', h1, ?_⟩
  rw [b.ok.2.2.1 c, b.ok.2.2.1 c', h2, hσ.1]

theorem isDivOf_push_of_isDivOf (s : ConstantPreservingAut₃ Ω F) {f : F} {D : HDiv Ω F} (hf : IsDivOf Ω F f D) :
    IsDivOf Ω F (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hf V _ (IsUnif.of_push s V ht)

theorem isDivOf_div_sub {f g : F} {D E : HDiv Ω F} (hf : IsDivOf Ω F f D) (hg : IsDivOf Ω F g E) :
    IsDivOf Ω F (f / g) (D - E) := by
  intro V t ht
  rw [map_div₀, hf V t ht, hg V t ht, Finsupp.sub_apply, zpow_sub₀ (Voc_unif_ne_zero V ht)]

variable {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem model_dg_add (E E' : HDiv Ω F) (i : Fin M.n) : M.dg (E + E') i = M.dg E i + M.dg E' i := by
  unfold GaussModel.dg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

theorem model_dg_neg (E : HDiv Ω F) (i : Fin M.n) : M.dg (-E) i = - M.dg E i := by
  have h := model_dg_add M E (-E) i
  rw [add_neg_cancel] at h
  have h0 : M.dg 0 i = 0 := by simp [GaussModel.dg]
  omega

theorem model_dg_sub (E E' : HDiv Ω F) (i : Fin M.n) : M.dg (E - E') i = M.dg E i - M.dg E' i := by
  rw [sub_eq_add_neg, model_dg_add, model_dg_neg]; ring

theorem model_dg_nsmul (N : ℕ) (E : HDiv Ω F) (i : Fin M.n) : M.dg (N • E) i = N * M.dg E i := by
  induction N with
  | zero => simp [GaussModel.dg]
  | succ n ih => rw [succ_nsmul, model_dg_add, ih]; push_cast; ring

theorem model_dg_single (Q : HPlace Ω F) (m : ℤ) (i : Fin M.n) :
    M.dg (Finsupp.single Q m) i = if ∃ W, M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0 := by
  unfold GaussModel.dg
  exact Finsupp.sum_single_index (by simp)

theorem model_dg_push (s : ConstantPreservingAut₃ Ω F) (D : HDiv Ω F) (i j : Fin M.n)
    (hP : ∀ P, (∃ W, M.PlaceReducesTo₂ (HPlace.push s P) ⟨j, W⟩) ↔ (∃ W, M.PlaceReducesTo₂ P ⟨i, W⟩)) :
    M.dg (HDiv.push s D) j = M.dg D i := by
  unfold GaussModel.dg HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  simp_rw [hP]

end A
end PadicSections.G.LocalCurveModels
