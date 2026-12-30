import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre
open GaussianFoundations.Motives.Fields (layer)
namespace Lim
variable {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N] {F F' : Pre}

abbrev l (n : ℕ) : layer n →+* Qbar := algebraMap (layer n) Qbar
abbrev q : ℚ →+* Qbar := algebraMap ℚ Qbar

theorem proper (B : F.Basic) : IsProperMap (F.a q) :=
  (B.2 _ q).proper.comp (f := fun w : F.W => (⟨w, mem_H_rat _ w⟩ : F.H q))
    (isProperMap_of_comp_of_inj (continuous_id.subtype_mk _) continuous_subtype_val isProperMap_id Subtype.val_injective)

theorem contAt {i : E →+* Qbar} (A : F.Ab i) {w : F.W} (h : w ∈ F.H i) : ContinuousAt (F.a i) w :=
  (continuousOn_iff_continuous_domRestrict.2 A.proper.continuous).continuousAt (isOpen_H.mem_nhds h)

theorem tendsto_one (h : F.IsWeil) {ι : Type} {𝓕 : Filter ι} {κ : ι → F.W}
    (c : ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), (∀ᶠ t in 𝓕, κ t ∈ F.H i) ∧ Tendsto (fun t => F.a i (κ t)) 𝓕 (𝓝 1)) : Tendsto κ 𝓕 (𝓝 1) := by
  refine (tendsto_iff_ultrafilter ..).2 fun 𝒰 u => ?_
  obtain ⟨x, -, hx⟩ := (proper h.1.basic).ultrafilter_le_nhds_of_tendsto (𝒰 := 𝒰.map κ) ((c ℚ q).2.mono_left u)
  have hx : Tendsto κ 𝒰 (𝓝 x) := hx
  rwa [h.2 x fun E _ _ i => ?_] at hx
  have m : x ∈ F.H i := isClosed_H.mem_of_tendsto hx (u (c E i).1)
  exact ⟨m, tendsto_nhds_unique ((contAt (h.1.basic.2 _ i) m).tendsto.comp hx) ((c E i).2.mono_left u)⟩

theorem ev_kills (B : F.Basic) {κ : ℕ → F.W} (c : ∀ n, F.Kills (l n) (κ n)) (i : E →+* Qbar) : ∀ᶠ n in atTop, F.Kills i (κ n) :=
  (GaussianFoundations.Motives.Fields.NumberFieldEmbedding.eventually_factors i).mono fun n ⟨f, e⟩ => e ▸ B.kills f (c n)

theorem tendsto_kills (h : F.IsWeil) {κ : ℕ → F.W} (c : ∀ n, F.Kills (l n) (κ n)) : Tendsto κ atTop (𝓝 1) :=
  tendsto_one h fun _ _ _ i => ⟨(ev_kills h.1.basic c i).mono fun _ a => a.1, tendsto_const_nhds.congr' ((ev_kills h.1.basic c i).mono fun _ a => a.2.symm)⟩

theorem down [IsGalois ℚ N] (h1 : St_ideles) (O : F.Ok) (O' : F'.Ok) {i : N →+* Qbar} {θ : F.W → F'.W} (a : ∀ z, F'.act (θ z) i = F.act z i)
    (b : ∀ z z', F'.Kills i ((θ (z * z'))⁻¹ * θ z * θ z')) (c : ∀ z ∈ F.H i, F'.a i (θ z) = F.a i z) (f : E →+* N) {z : F.W} (hz : z ∈ F.H (i.comp f)) :
    F'.a (i.comp f) (θ z) = F.a (i.comp f) z := by
  choose y hy using exists_act O.basic.1 i
  let := f.toAlgebra
  refine (h1 E N).1 ((O'.transfer _ _ f i (θ ∘ y) (fun j => (a _).trans (hy j)) _ (mem_H_iff.2 ?_)).trans (.trans (Finset.prod_congr rfl fun j _ => ?_) (O.transfer _ _ f i y hy z hz).symm))
  · rw [act_comp, a, ← act_comp, mem_H_iff.1 hz]
  obtain ⟨σ, s⟩ := exists_aut (K := ℚ) (i := i) (j := j) (Subsingleton.elim ..)
  have e : F'.act (θ z) j = F.act z j := by rw [s, act_comp, a, ← act_comp]
  have m : (y (F.act z j))⁻¹ * z * y j ∈ F.H i := by rw [mul_assoc, ← act_eq_iff, act_mul, hy, hy]
  have m' := mem_H_iff.2 ((a _).trans (mem_H_iff.1 m))
  have A := O'.basic.2 _ i
  have k := mul_mem (inv_mem (A.mem_J.2 (b (y (F.act z j)) ((y (F.act z j))⁻¹ * z * y j)))) (A.mem_J.2 (b z (y j)))
  rw [show y (F.act z j) * ((y (F.act z j))⁻¹ * z * y j) = z * y j by group] at k
  have k := A.mem_J.1 k
  rw [e, ← c _ m, ← mul_one (F'.a i (θ _)), ← k.2, ← A.mul _ m' _ k.1]
  congr 1
  simp only [Function.comp]
  group
end Lim

open Lim in
theorem s_limit (h1 : St_ideles) (h7 : St_rules) (h9 : St_level) : St_limit := fun F F' O h => by
  choose t a b c using fun n => h9 F F' O h.1 (layer n) (l n)
  have B := h.1.basic
  have ev : ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) z, ∀ᶠ n in atTop, F'.act (t n z) i = F.act z i ∧ (z ∈ F.H i → F'.a i (t n z) = F.a i z) := fun E _ _ i z =>
    (GaussianFoundations.Motives.Fields.NumberFieldEmbedding.eventually_factors i).mono fun n ⟨f, e⟩ => e ▸ ⟨by rw [act_comp, a, ← act_comp], down h1 O h.1 (a n) (b n) (c n) f⟩
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have : ∀ z, ∃ x, Tendsto (t · z) 𝒰 (𝓝 x) := fun z => ((proper B).ultrafilter_le_nhds_of_tendsto (𝒰 := 𝒰.map (t · z)) (y := F.a q z)
    (tendsto_map'_iff.2 (tendsto_const_nhds.congr' (u ((ev ℚ q z).mono fun n e => (e.2 (mem_H_rat _ _)).symm))))).imp fun _ e => e.2
  choose θ hθ using this
  have ac : ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) z, F'.act (θ z) i = F.act z i := fun E _ _ i z =>
    (isLocallyConstant_act.isClosed_fiber _).mem_of_tendsto (hθ z) (u ((ev E i z).mono fun n e => e.1))
  have mem : ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), ∀ z ∈ F.H i, θ z ∈ F'.H i := fun E _ _ i z m => mem_H_iff.2 ((ac E i z).trans (mem_H_iff.1 m))
  have ar : ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar), ∀ z ∈ F.H i, F'.a i (θ z) = F.a i z := fun E _ _ i z m =>
    tendsto_nhds_unique ((contAt (B.2 _ i) (mem E i z m)).tendsto.comp (hθ z)) (tendsto_const_nhds.congr' (u ((ev E i z).mono fun n e => (e.2 m).symm)))
  let φ : F.W →* F'.W := .mk' θ fun z z' => by
    have := tendsto_nhds_unique (((hθ (z * z')).inv.mul (hθ z)).mul (hθ z')) ((tendsto_kills h (b · z z')).mono_left u)
    rwa [mul_assoc, inv_mul_eq_one] at this
  have co : Continuous φ := continuous_of_tendsto_nhds_one φ (tendsto_one h fun E _ _ i => by
    have o : ∀ᶠ z in 𝓝 1, z ∈ F.H i := isOpen_H.mem_nhds (one_mem _)
    have A := O.basic.2 _ i
    exact ⟨o.mono (mem E i), (A.one ▸ (contAt A (one_mem _)).tendsto).congr' (o.mono fun z m => (ar E i z m).symm)⟩)
  have pr : IsProperMap φ := isProperMap_of_comp_of_t2 co (proper B).continuous (by
    convert proper O.basic using 1
    exact funext fun z => ar ℚ q z (mem_H_rat _ _))
  refine ⟨⟨φ, co⟩, fun w => ?_, pr, fun z => AlgEquiv.ext fun x => ?_, ar⟩
  · have : ∀ n, ∃ z, F'.Kills (l n) (w⁻¹ * φ z) := fun n => by
      obtain ⟨z, e⟩ := exists_act O.basic.1 (l n) (F'.act w (l n))
      have m : w⁻¹ * φ z ∈ F'.H (l n) := act_eq_iff.1 ((ac _ _ z).trans e).symm
      obtain ⟨v, hv, e'⟩ := (O.basic.2 _ (l n)).onto (F'.a (l n) (w⁻¹ * φ z))⁻¹
      refine ⟨z * v, ?_⟩
      rw [map_mul, ← mul_assoc]
      exact ⟨mul_mem m (mem _ _ v hv), ((B.2 _ _).mul _ m _ (mem _ _ v hv)).trans (by rw [ar _ _ v hv, e', mul_inv_cancel])⟩
    choose z hz using this
    have := (tendsto_kills h hz).const_mul w
    simp only [mul_inv_cancel_left, mul_one] at this
    exact pr.isClosedMap.isClosed_range.mem_of_tendsto this (.of_forall fun n => ⟨_, rfl⟩)
  · obtain ⟨n, m⟩ := GaussianFoundations.Motives.Fields.exists_mem_layer x
    exact RingHom.congr_fun (ac _ (l n) z) ⟨x, m⟩

end GeneralLinearForms.WeilForms
