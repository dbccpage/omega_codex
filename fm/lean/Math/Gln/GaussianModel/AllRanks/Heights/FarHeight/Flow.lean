import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.AllRanks.ShtukaField.Legs

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Real

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {Λ s δ c : ℝ} {Z : L.Sub ι}

namespace FarHeight
variable (H H' : FarHeight (matrices L) n) (A : (Sht (matrices L) n).Sub ι) (ξ : ℝ)

variable {A} in
theorem to_values {Y} (v : Sht.HasValues A Y) : H.limit.To (fun k => Y (H.pt k)) (H.emb A) := to_emb_iff.2 (v.emb_eq _)

theorem tiltHt_flow (p : 0 ≤ Λ) : tiltHt (exp ξ * Λ) (H.emb (Sht.flow _ n ξ A)) = exp ξ * tiltHt Λ (H.emb A) := by
  obtain ⟨Y, v, -⟩ := Sht.exists_values A
  refine tendsto_nhds_unique (ModelUltralimit.tendsto_tiltHt (to_emb_iff.2 (v.emb_flow _ ξ)) (by positivity))
    (((ModelUltralimit.tendsto_tiltHt (H.to_values v) p).const_mul _).congr fun k => ?_)
  rw [mul_assoc, tiltHt_frob (v.mem _) (mul_nonneg p (H.unit_pos k).le), mul_div]

theorem hasSize_flow : HasSize (H.emb (Sht.flow _ n ξ A)) (exp ξ * s) δ ↔ HasSize (H.emb A) s δ :=
  hasSize_of_scale (exp_pos ξ) fun _ => H.tiltHt_flow A ξ

theorem size_flow (X : InvertibleMatrixClass (Sht (matrices L) n)) :
    (InvertibleMatrixClass.emb H.emb (InvertibleMatrixClass.emb (Sht.flow _ n ξ) X)).Size (exp ξ * s) δ ↔ (InvertibleMatrixClass.emb H.emb X).Size s δ := by
  rw [← InvertibleMatrixClass.emb_comp, InvertibleMatrixClass.size_emb, InvertibleMatrixClass.size_emb]; exact H.hasSize_flow ..

variable {H H'} in
theorem tiltHt_act {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) (u : H'.𝒰 = H.𝒰) (e : ∀ᶠ k in H.𝒰, H'.pt k = ⟨g⁻¹ * (H.pt k).g, (H.pt k).α⟩) (c0 : 0 < c)
    (t : Tendsto (fun k => H'.unit k / H.unit k) H.𝒰 (𝓝 c)) (p : 0 ≤ Λ) : tiltHt (c * Λ) (H.emb (Sht.act _ g A)) = c * tiltHt Λ (H'.emb A) := by
  obtain ⟨Y, y⟩ := H.limit.exists_to (H.emb (Sht.act _ g A))
  have y' : H'.limit.To Y (H'.emb A) := to_emb_iff.2 <| IsGeneric.emb_eq_of_le _ fun f => le_of_eq <| by
    rw [← Sht.gap_act A m, ← H.isGeneric.gap_emb, GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
    refine tendsto_nhds_unique (f.tendsto_gap H'.𝒰 _ _ Y) (((tendsto_gap y _).congr' (e.mono fun k e => ?_)).mono_left (by rw [u]))
    have act (T : FarModel L n) : (f.act g).gap (Integers.constants L).incl T = f.gap (Integers.constants L).incl (T.act g) := f.gap_relabel ..
    beta_reduce; rw [e, act, FarPoint.model_act]
  refine tiltHt_of_scale c0 (fun s δ => ?_) p
  rw [ModelUltralimit.hasSize_iff y, ModelUltralimit.hasSize_iff y', u]
  refine ⟨fun h ε q => ?_, fun h ε q => ?_⟩
  · obtain ⟨η, z, a, b⟩ := ((eventually_lt_nhds q).and (eventually_lt_nhds (mul_pos c0 q))).exists_gt
    filter_upwards [h η z, (t.const_mul (s + ε)).eventually_const_le (u := c * s + η) (by linarith)] with k h l
    exact h.mono (by rwa [mul_div, le_div_iff₀ (H.unit_pos k)] at l) (by linarith)
  · obtain ⟨η, z, a, b⟩ := ((eventually_lt_nhds q).and (eventually_lt_nhds (div_pos q c0))).exists_gt
    filter_upwards [h η z, (t.const_mul (s + η)).eventually_le_const (u := c * s + ε) (by linarith [(lt_div_iff₀ c0).1 b])] with k h l
    exact h.mono (by rwa [mul_div, div_le_iff₀ (H.unit_pos k)] at l) (by linarith)

variable [NeZero n] (z : legField L n Z)
include z

theorem emb_leg₁ : H.emb (Sht.leg₁ L n Z) = H.diag Z := (H.to_values (Sht.hasValues_leg₁ n z)).unique (H.to_diag Z)

theorem neutral_leg₁ : Neutral (H.emb (Sht.leg₁ L n Z)) := H.emb_leg₁ z ▸ H.neutral_diag Z

theorem tendsto_tiltHt_leg₂ (p : 0 ≤ Λ) : Tendsto (fun k => tiltHt (Λ * H.excess k) Z / H.excess k) H.𝒰 (𝓝 (tiltHt Λ (H.emb (Sht.leg₂ L n Z)))) := by
  refine (ModelUltralimit.tendsto_tiltHt (H.to_values (Sht.hasValues_leg₂ n z)) p).congr fun k => ?_
  have d := density_pos (H.pt k).g
  have := tiltHt_frob (legField_le_closure L n z) (mul_nonneg p (H.excess_pos k).le) (density (H.pt k).g).log
  rw [exp_log d] at this
  rw [unit, ← density_eq, mul_left_comm, this, mul_div_mul_left _ _ d.ne']

theorem tiltHt_leg₂ (e : ∀ k, H.excess k = c) (p : 0 ≤ Λ) : tiltHt Λ (H.emb (Sht.leg₂ L n Z)) = tiltHt (Λ * c) Z / c :=
  tendsto_nhds_unique (H.tendsto_tiltHt_leg₂ z p) (by simp [e])

theorem hasSize_leg₂ (e : ∀ k, H.excess k = c) : HasSize (H.emb (Sht.leg₂ L n Z)) s δ ↔ HasSize Z (c * s) δ :=
  have p := e 0 ▸ H.excess_pos 0
  (hasSize_of_scale p fun _ q => by rw [H.tiltHt_leg₂ z e q, mul_comm c]; field).symm

theorem neutral_leg₂ (t : Tendsto H.excess H.𝒰 atTop) : Neutral (H.emb (Sht.leg₂ L n Z)) := by
  refine neutral_iff_le.2 <| hasSize_zero.1 <| .of_forall_pos fun ε p => hasSize_iff_tiltHt.2 fun Λ q => le_of_tendsto (H.tendsto_tiltHt_leg₂ z q) ?_
  obtain ⟨s, h⟩ := exists_hasSize Z p
  filter_upwards [(t.const_mul_atTop p).eventually_ge_atTop s] with k l
  exact (div_le_iff₀ (H.excess_pos k)).2 (by linarith [h.tiltHt_le (mul_nonneg q (H.excess_pos k).le)])

end FarHeight
end Grand
