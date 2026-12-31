import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TaylorPolynomial.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.ScalarMatrix

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {O : Subgroup Q} {Γ : Subgroup X.Au} {s g : X.Au} {f : X.Ω}
theorem mv_geo (m : g ∈ A.LayerAutomorphismSet O) : g ∈ X.PointwiseFixingSubgroup (insert A.t X.ConstantField₃) := re_le A.mp.rc A.mp.ft m.1
theorem proj_inv_of_mem_J (m : g ∈ A.J) : A.π g⁻¹ = (A.π g)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← A.mp.mul _ (inv_mem m) _ m, inv_mul_cancel, co_one A.mp])
theorem mv_inv (m : g ∈ A.LayerAutomorphismSet O) : g⁻¹ ∈ A.LayerAutomorphismSet O := ⟨inv_mem m.1, proj_inv_of_mem_J m.1 ▸ inv_mem m.2⟩
theorem mv_mul (k : s ∈ A.LayerAutomorphismSet O) (m : g ∈ A.LayerAutomorphismSet O) : s * g ∈ A.LayerAutomorphismSet O := ⟨mul_mem k.1 m.1, A.mp.mul _ k.1 _ m.1 ▸ mul_mem k.2 m.2⟩
theorem eval_smul_eq_of_mem_fibreSums (m : g ∈ A.LayerAutomorphismSet O) (h : f ∈ A.LayerFunctionSet O) (V : X.ValuationRings) : X.ev (g • V) f = X.ev V f := by simpa [h g m] using ev_smul_apply (mv_geo m) V f
theorem mv_kf {a : Qb p} (h : a ∈ Cu.Kf Γ) (m : s ∈ Γ) : X.res s a = a :=
  (Subfield.closure_le (s := {a | ∀ s ∈ Γ, X.res s a = a}) (t := (X.res s : Qb p →+* Qb p).eqLocusField (RingHom.id _))).2 (fun _ k => k s m) h
theorem smul_mem_sheet_of_near {V W : A.P} {ρ b} (h : A.LayerPlaceCondition O V ρ b) (m : g ∈ A.LayerAutomorphismSet O) (k : A.IsNearbyPlace V ρ b W) : g • W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b :=
  ⟨smul_mem_PP_of_mem_Fx_insert_Cs (mv_geo m) k.1, by rw [eval_smul_eq_of_mem_fibreSums m h.2.2.1]; exact k.2⟩
variable (gs : A.IsLayerInertiaGroup O Γ)
include gs
theorem mv_le (m : g ∈ A.LayerAutomorphismSet O) : g ∈ Γ := (gs.2.1.ge m).1
variable (hs : s ∈ Γ)
include hs
theorem conj_mem_preimage_subgroup (m : g ∈ A.LayerAutomorphismSet O) : s * g * s⁻¹ ∈ A.LayerAutomorphismSet O := by
  obtain ⟨κ, a, b⟩ := (gs.2.2.2.2 s hs).2
  exact ⟨(a.2 g m.1).1, (a.2 g m.1).2.2 ▸ (b _ m.2).1⟩
theorem smul_mem_places_over_compl {V : X.ValuationRings} (h : V ∈ X.PP A.t A.Bᶜ) : s • V ∈ X.PP A.t A.Bᶜ := by
  have := smul_mem_placesOver_of_res_mem s h (Z' := A.Bᶜ) fun z m k => m ((X.res s).injective (mv_kf (gs.2.2.2.1 k) hs) ▸ k)
  rwa [(gs.2.2.2.2 s hs).1] at this
theorem mv_lo (h : f ∈ A.LayerFunctionSet O) : s f ∈ A.LayerFunctionSet O := fun g m => by
  have := congrArg s (h _ (conj_mem_preimage_subgroup gs (inv_mem hs) m))
  simpa using this
theorem layerCondition_apply_automorphism (h : A.Lw O f) : A.Lw O (s f) := by
  have st := (gs.2.2.2.2 s hs).1
  refine ⟨mv_lo gs hs h.1, fun V => by simpa using (apply_mem_smul_valuationSubring_iff (s := s)).2 (h.2.1 ⟨_, smul_mem_places_over_compl gs (inv_mem hs) V.2⟩), fun V w w' pm => ?_⟩
  obtain ⟨U, rfl⟩ : ∃ U, V = s • U := ⟨s⁻¹ • V, by simp⟩
  have v : IsPlaceTrivialOnConstants ℚ_[p] U := by simpa using Pl_smul_valuationSubring (pl_of_pm_component pm) s⁻¹
  have tm : A.t ∈ s • U ↔ A.t ∈ U := by conv_lhs => rw [← st, apply_mem_smul_valuationSubring_iff]
  obtain ⟨a, b⟩ : IsParameterWithDlog A.t A.B U w w' ∧ s w' = w' := by
    rcases pm with ⟨m, rfl, rfl⟩ | ⟨-, m, rfl, rfl⟩
    · have k := mv_kf (gs.2.2.2.1 m.2.2) hs
      have e := ev_smul_apply_eq_res_ev v s (tm.1 m.2.1)
      rw [st] at e
      have e' := (X.res s).injective (k.trans e)
      exact ⟨.inl ⟨⟨v, tm.1 m.2.1, e' ▸ m.2.2⟩, by rw [e'], rfl⟩, by rw [map_sub, st, ← c_res_eq_apply_c, k]⟩
    · exact ⟨.inr ⟨v, mt tm.2 m, rfl, rfl⟩, by rw [map_neg, st]⟩
  obtain ⟨c, d⟩ := h.2.2 U w w' a
  rw [← b, ← map_mul, apply_mem_smul_valuationSubring_iff, valuation_smul_apply_lt_one_iff]
  refine ⟨c, d.imp_left fun ⟨_, g, m, e, n⟩ => ?_⟩
  obtain ⟨κ, k, -⟩ := (gs.2.2.2.2 s hs).2
  exact ⟨Pl_smul_valuationSubring v s, _, (k.2 g m).1, by simp [mul_smul, e], by simpa [(k.2 g m).2.2] using n⟩
theorem mv_ev {V : A.P} (rt : A.IsOrbitStablePlace O Γ V) (h : f ∈ A.LayerFunctionSet O) (m : f ∈ V.1) : X.ev V (s f) = X.res s (X.ev V f) := by
  obtain ⟨g, k, e⟩ := rt s hs
  rw [← ev_smul_apply_eq_res_ev V.2.1 s m, e, eval_smul_eq_of_mem_fibreSums k (mv_lo gs hs h)]
omit hs
theorem mv_avg (hp : p ≠ 2) (L : Submodule (Qb p) X.Ω) (hL : ∀ f, A.Lw O f ↔ f ∈ L) (h : A.Lw O f) {V : A.P} (rt : A.IsOrbitStablePlace O Γ V) (n : X.ev V f ≠ 0) :
    ∃ H, A.Lw O H ∧ (∀ s ∈ Γ, s H = H) ∧ X.ev V H ≠ 0 ∧ ∀ W : A.P, A.IsOrbitStablePlace O Γ W → X.ev W f = 0 → X.ev W H = 0 := by
  classical
  have k := (hL _).2 (L.smul_mem (X.ev V f)⁻¹ ((hL f).1 h))
  have e : ∀ W : A.P, X.ev W ((X.ev V f)⁻¹ • f) = (X.ev V f)⁻¹ * X.ev W f := fun W => by rw [Algebra.smul_def, ← c_eq_algebraMap₂, place_ev_c_mul W.2.1 _ (h.2.1 W)]
  generalize (X.ev V f)⁻¹ • f = y at k e
  have fin : {z | ∃ s ∈ Γ, s y = z}.Finite := (finite_orbit_Fx_singleton padicSimpson_w0.ev hp A.mp.rc.1 y).subset fun _ ⟨s, a, b⟩ => ⟨s, mem_Fx_iff_forall_apply_eq.2 (by simpa using (gs.2.2.2.2 s a).1), b⟩
  have l : ∀ z ∈ fin.toFinset, A.Lw O z := fun z m => by obtain ⟨s, a, rfl⟩ := fin.mem_toFinset.1 m; exact layerCondition_apply_automorphism gs a k
  have ev : ∀ (W : A.P) (c : ℕ), A.IsOrbitStablePlace O Γ W → X.ev W y = c → X.ev W (∑ z ∈ fin.toFinset, z) = fin.toFinset.card * c := fun W c r o => by
    rw [place_ev_sum W.2.1 _ _ fun z m => (l z m).2.1 W, Finset.sum_congr rfl (g := fun _ => (c : Qb p)) fun z m => ?_, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨s, a, rfl⟩ := fin.mem_toFinset.1 m
    rw [mv_ev gs a r k.1 (k.2.1 W), o, map_natCast]
  refine ⟨∑ z ∈ fin.toFinset, z, (hL _).2 (sum_mem fun z m => (hL z).1 (l z m)), fun s a => ?_, ?_, fun W r o => by simpa using ev W 0 r (by simp [e, o])⟩
  · rw [map_sum]
    refine Finset.sum_bijective s s.bijective (fun z => ?_) fun _ _ => rfl
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun ⟨u, b, c⟩ => ⟨s * u, mul_mem a b, by simp [c]⟩, fun ⟨u, b, c⟩ => ⟨s⁻¹ * u, mul_mem (inv_mem a) b, by simp [c]⟩⟩
  · rw [ev V 1 rt (by simp [e, n])]
    simpa using Set.nonempty_iff_ne_empty.1 (⟨y, 1, one_mem _, rfl⟩ : {z | ∃ s ∈ Γ, s y = z}.Nonempty)
end
end ProPGrothendieck.HyperbolicCurves
