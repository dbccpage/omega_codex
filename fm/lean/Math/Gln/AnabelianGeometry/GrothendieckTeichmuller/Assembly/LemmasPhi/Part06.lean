import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasPhi.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasTau.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
open PadicSections.GrothendieckTeichmullerTheory.Y.MeridianAsymptotics
theorem f3_split {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ) {t p : ℂ} (l : D.Pl)
    (ht : t ∉ ι '' (D.S : Set K)) (h : (t - ι l.1.1) * p = l.1.2.eval₂ ι t) :
    (∃ g : D.Gr, p = g.1.eval₂ ι t) ∨ ∃ u : D.UnsplitPlanes, u.1 = l ∧ p = D.u ι (.inr u) t := by
  have h0 : t - ι l.1.1 ≠ 0 := fun e => ht ⟨_, (D.sl _ l.2).1, (sub_eq_zero.1 e).symm⟩
  by_cases hr : l.1.2.IsRoot l.1.1
  · obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 hr
    refine .inl ⟨⟨g, (D.sl _ l.2).2.2 g hg⟩, mul_left_cancel₀ h0 ?_⟩
    show _ = _ * g.eval₂ ι t
    rw [h, hg]; simp [eval₂_mul, eval₂_sub]
  · exact .inr ⟨⟨l, hr⟩, rfl, by simp only [ClosedPlaneData.u, Sum.elim_inr]; rw [eq_div_iff h0, ← h, mul_comm]⟩
theorem k3_holds₂ : K3 := fun L _ xg b2 K _ ι d f h1 h2 h3 h4 h5 D y a ht => by
  classical
  have l := L.lib
  replace xg := xg K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨nS, nG, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z ⟨j, hz⟩ => ⟨hz.1, (xg z hz.1 hz.2.1).2 hz.2.2.1⟩) ?_)
  swap
  · have : ((a.H ⊓ a.AuxiliaryProductSubgroup : Subgroup _) : Set D.GG) = (a.H : Set D.GG) ∩ ({g | g.1 = 1} ∩ {g | g.2.1 = 1}) :=
      Set.ext fun g => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, (xg g h.1 h.2.1).2 h.2.2⟩⟩
    rw [this]
    exact (f1_Hc a).isClosed.inter ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const))
  rintro _ ⟨⟨p, hp, rfl⟩, g1, g2, -⟩
  replace g1 : profinitePathMap a.f0 p = 1 := g1
  replace g2 : profinitePathMap a.f1 p = 1 := g2
  obtain ⟨r1, r2⟩ := L.ru K ι d f h1 h2 h3 h4 h5 D
  obtain ⟨Z, z1, z2, ru⟩ := r2 y ht
  have y0 : ι y.1 ∉ ι '' (D.S : Set K) := fun h => z2 (z1 h)
  let a0 : PlaneConfiguration (D.Gr ⊕ D.UnsplitPlanes) := ⟨_, (ru.2.2.2 _ z2).1⟩
  let S := cf ι (Function.Embedding.subtype (· ∈ D.S))
  have hS : ∀ t : PuncturedLine S, t.1 ∉ ι '' (D.S : Set K) := fun t ⟨x, hx, e⟩ => t.2 ⟨⟨x, hx⟩, e⟩
  let k : C(PuncturedLine a0, FormSurface ι D.SurfaceFormSet) := ⟨fun q => ⟨(ι y.1, q.1), (r1 _ y0 _).2 fun j e => q.2 ⟨j, e.symm⟩⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
  have far : ∀ t j, ((1 + ∑ j, ‖D.u ι j t‖ : ℝ) : ℂ) ≠ D.u ι j t := fun t j e => by
    have h := Finset.single_le_sum (f := fun j => ‖D.u ι j t‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h' := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h'
    linarith
  let s : C(PuncturedLine S, FormSurface ι D.SurfaceFormSet) := ⟨fun t => ⟨(t.1, (1 + ∑ j, ‖D.u ι j t‖ : ℝ)), (r1 _ (hS t) _).2 (far _)⟩,
    by
      refine Continuous.subtype_mk (continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp ?_)) _
      refine Continuous.add continuous_const (continuous_finset_sum _ fun j _ => Continuous.norm ?_)
      cases j with
      | inl g => exact (continuous_polynomial_eval2_complex ι _).comp continuous_subtype_val
      | inr u => exact ((continuous_polynomial_eval2_complex ι _).comp continuous_subtype_val).div (by fun_prop) fun t e => hS t ⟨_, (D.sl _ u.1.2).1, (sub_eq_zero.1 e).symm⟩⟩
  let x : PuncturedLine S := ⟨ι y.1, fun ⟨x, hx⟩ => y0 ⟨_, x.2, hx⟩⟩
  let w : PuncturedLine a0 := ⟨_, fun ⟨j, e⟩ => far (ι y.1) j e.symm⟩
  let w0 : PuncturedLine a0 := ⟨ι y.2, fun ⟨j, e⟩ => (r1 _ y0 _).1 (a.hb ▸ a.b.2) j e.symm⟩
  have e0 : k w0 = a.b := Subtype.ext a.hb.symm
  haveI := (l.b.cn _).2.2 a0
  obtain ⟨q, hq⟩ := xa_ne w0 w
  have k0 : ∀ r, profinitePathMap a.f0 (profinitePathMap k r) = 1 := fun r => by
    rw [← profinitePathMap_comp]
    refine gmap_eq_one_of_const _ (inc S x) (fun z => ?_) r
    obtain ⟨b, hb, e⟩ := a.rep.1 (k z)
    exact e.trans (congrArg mk (Subtype.ext (hb.trans (by ext (_ | i) <;> simp [fv, ClosedPlaneData.g0] <;> rfl))))
  have s0 : a.f0.comp s = inc S := ContinuousMap.ext fun z => by
    obtain ⟨b, hb, e⟩ := a.rep.1 (s z)
    exact e.trans (congrArg mk (Subtype.ext (hb.trans (by ext (_ | i) <;> simp [fv, ClosedPlaneData.g0] <;> rfl))))
  have k1 : a.f1.comp k = (inc _).comp (fill .inl a0) := ContinuousMap.ext fun z => by
    obtain ⟨b, hb, e⟩ := a.rep.2.1 (k z)
    exact e.trans (congrArg mk (Subtype.ext (hb.trans (by ext (_ | i) <;> simp only [fv, ClosedPlaneData.g1, Option.elim, map_zero, map_one,
      zero_mul, zero_add, add_zero, one_mul, eval₂_zero] <;> rfl))))
  obtain ⟨α, hα, β, hβ, e⟩ := L.gen _ Z _ _ ru _ _ k s w x ((Set.finite_range S.1).subset fun _ h => not_not.1 h) z2
    (fun p h ⟨j, e⟩ => (r1 _ y0 _).1 h j e.symm) (fun _ => rfl) (fun _ => rfl) rfl _ (mem_Pi.1 (pi_mv (e0 ▸ hp) (P.map k hq)))
  have e1 := congrArg (profinitePathMap a.f0) e
  simp only [map_mul, map_inv, k0, g1, ← profinitePathMap_comp a.f0 s, s0, one_mul, inv_one] at e1
  rw [eq_one_of_gmap_inc_eq_one l.b S hβ e1.symm, map_one, mul_one] at e
  obtain rfl : p = profinitePathMap k (q⁻¹ * α * q) := by rw [map_mul, map_mul, map_inv, ← e]; group
  have hα0 := pi_mv' (mem_Pi.2 hα) hq
  rw [← profinitePathMap_comp, k1, profinitePathMap_comp] at g2
  have := ((l.b.fi _ _ .inl a0 w0 w0).2 _ hα0).1 (eq_one_of_gmap_inc_eq_one l.b _ (P.map _ (mem_Pi.1 hα0)) g2)
  refine Subgroup.topologicalClosure_minimal (t := (ProfiniteLoopLemmas.cl {z | ∃ j, a.SideElementCondition j z}).comap (a.Φ.comp (profinitePathMap k)).toMonoidHom) _
    ((Subgroup.closure_le _).2 ?_) ((Subgroup.isClosed_topologicalClosure _).preimage (a.Φ.comp (profinitePathMap k)).continuous) this
  rintro _ ⟨_ | u, hi, b, γ, hb, hγ, t, ht', rfl⟩
  · exact (hi ⟨_, rfl⟩).elim
  have ne : ∀ j ≠ Sum.inr u, ∀ p ∈ Metric.closedBall (a0.1 (.inr u)) ‖b.1 - a0.1 (.inr u)‖, p ≠ a0.1 j := fun j hj p hp e =>
    (hb j hj).not_ge (e ▸ mem_closedBall_iff_norm.1 hp)
  have h0 : ι y.1 - ι u.1.1.1 ≠ 0 := fun e => y0 ⟨_, (D.sl _ u.1.2).1, (sub_eq_zero.1 e).symm⟩
  have hc : ∀ s, ((k.comp γ.toContinuousMap) s).1 = (ι y.1, a0.1 (.inr u) + (b.1 - a0.1 (.inr u)) * unitCirclePoint₂ s) := fun s =>
    Prod.ext rfl ((hγ s).trans (by rw [mul_comm]; rfl))
  have ep : profinitePathMap k (t * cls γ * t⁻¹) = (profinitePathMap k t⁻¹)⁻¹ * curveClass₂ (k.comp γ.toContinuousMap) * profinitePathMap k t⁻¹ := by
    rw [← profinitePathMap_clc_eq_clc_comp, ← xa_cls]; simp
  refine sub_cl ⟨u.1, b2 K ι d f h1 h2 h3 h4 h5 D y a ht u.1 (ι y.1) (a0.1 (.inr u)) (b.1 - a0.1 (.inr u)) _
    ⟨norm_pos_iff.2 fun e => b.2 ⟨_, (sub_eq_zero.1 e).symm⟩, by
      rw [fv_g2_sub]; exact sub_eq_zero.2 (mul_div_cancel₀ _ h0), ?_⟩
    ⟨_, _, fun s => ⟨hc s, hc s⟩, profinitePathMap k t⁻¹, by simpa [e0] using P.map k (P.inv ht'), ep, ep⟩⟩
  rintro _ ((⟨x, rfl⟩ | ⟨g, rfl⟩) | ⟨j, rfl⟩) hg p hp
  · rw [fv_g0_sub]; exact fun e => y0 ⟨_, x.2, (sub_eq_zero.1 e).symm⟩
  · rw [fv_g1_sub]; exact sub_ne_zero.2 (ne (.inl g) (by simp) p hp)
  · rw [fv_g2_sub]; intro e
    obtain ⟨g, e⟩ | ⟨v, rfl, e'⟩ := f3_split D ι j y0 (sub_eq_zero.1 e)
    · exact ne (.inl g) (by simp) p hp e
    · exact ne (.inr v) (fun h => hg (by rw [Sum.inr.inj h])) p hp e'
end PadicSections.GrothendieckTeichmullerTheory.X
