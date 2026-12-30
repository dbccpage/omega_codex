import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem pol (p : ℂ[X]) (a : ℂ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, p ≠ 0 →
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → p.eval (a + ρ * z) ≠ 0 := by
  by_cases hp : p = 0
  · exact Eventually.of_forall fun _ h => (h hp).elim
  have hc : IsClosed ({x | p.IsRoot x} \ {a}) := ((finite_setOfPred_isRoot hp).subset Set.sdiff_subset).isClosed
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.1 hc.isOpen_compl a (by simp)
  filter_upwards [Ioo_mem_nhdsGT he] with ρ hρ _ z hz z0 h
  have h1 : ‖z‖ ≤ 1 := by simpa using hz
  refine hb (a := a + ρ * z) ?_ ⟨h, ?_⟩
  · have : ‖(ρ : ℂ) * z‖ < ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [hρ.1, hρ.2]
    simpa [Metric.mem_ball, dist_eq_norm] using this
  · simp [z0, hρ.1.ne']
private theorem frm {K : Type} [Field K] (ι : K →+* ℂ) (d : ℕ) {Fo : Set (SurfaceForm₂ K)} (hF : Fo.Finite) (a : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ g ∈ Fo, fv ι g (arc a ρ d 1) ≠ 0 →
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → fv ι g (arc a ρ d z) ≠ 0 := by
  refine (eventually_all_finite hF).2 fun g _ => ?_
  have e : ∀ t, fv ι g (t, a ^ d) = ((C (ι g.1) * X + C (ι g.2.1)) * C (a ^ d) + g.2.2.map ι).eval t := by
    intro t; simp [fv, eval_map]
  filter_upwards [pol ((C (ι g.1) * X + C (ι g.2.1)) * C (a ^ d) + g.2.2.map ι) a] with ρ h h1 z hz z0
  rw [arc, e] at h1 ⊢
  exact h (fun h0 => h1 (by rw [h0, eval_zero])) z hz z0
private theorem ext_hom {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (σ : K →+* ℂ)
    (α : L) (z : ℂ) (hz : (minpoly K α).eval₂ σ z = 0) :
    ∃ τ : L →+* ℂ, τ.comp (algebraMap K L) = σ ∧ τ α = z := by
  letI := σ.toAlgebra
  obtain ⟨φ, h⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := K) (E := L) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) (x := α) (y := z) hz
  exact ⟨φ, φ.comp_algebraMap, h⟩
private theorem formValue_map {K : Type} [Field K] (ι : K →+* ℂ) (g : SurfaceForm₂ K) (y : K × K) :
    fv ι g (ι y.1, ι y.2) = ι (fv (RingHom.id K) g y) := by
  simp [fv, eval₂_at_apply]
private theorem cv {X I : Type} [TopologicalSpace X] {φ : C(X, M I)} {F h z} (r : Rep φ F)
    (γ : C(unitInterval, X)) (e : ∀ s, F (γ s) = h s) (c : Cv h z) : z = profinitePathMap φ (curveClass₂ γ) := by
  obtain ⟨δ, r', rfl⟩ := c
  rw [MeridianAsymptotics.profinitePathMap_clc_eq_clc_comp]
  congr 1
  ext s
  obtain ⟨a, ha, e1⟩ := r (γ s)
  obtain ⟨b, hb, e2⟩ := r' s
  rw [e2, ContinuousMap.comp_apply, e1]
  congr 1
  exact Subtype.ext (by rw [ha, hb, e])
private theorem lp_mem (l : BaseFacts) {X : Type} [TopologicalSpace X] {x : X} {t} (h : t ∈ ProfiniteFundamentalGroup x) (m : ProfiniteInt₃) :
    lp t m ∈ ProfiniteFundamentalGroup x := by
  have h1 : zp t m ∈ cl {t} := by
    have := (l.p1.zp (G X) (G X) t).2.2.2.2.2.2.2.1
    rw [← SetLike.mem_coe, ← this]; exact ⟨m, rfl⟩
  have h2 : zp t m ∈ ProfiniteFundamentalGroup x := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 h)) (Subgroup.isClosed_topologicalClosure _) h1
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h2 h2) h
private theorem lp_inv_conj (l : BaseFacts) {X : Type} [TopologicalSpace X] (c t : G X) (m : ProfiniteInt₃) :
    lp (c⁻¹ * t * c) m = c⁻¹ * lp t m * c := by
  have := (l.p1.zp (G X) (G X) t).2.2.2.1 c⁻¹ m
  rw [inv_inv] at this
  rw [lp, lp, this]; group
theorem at_of_pm_eh (pm : AssemblyPremises) (heh : AssemblyAuxiliaryFirst) : AssemblyAuxStatementB := by
  intro m B K L _ _ _ s D y a a' hy Fo hF hH
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by rw [s.hd.2.1]; omega)
  have hi : IsIntegral K s.α := Algebra.IsIntegral.isIntegral _
  have xc := fun ι : K →+* ℂ => ((pm.xc K ι s.d _ s.hd.1 (minpoly.monic hi) (minpoly.irreducible hi)
    s.hd.2.2 s.spl).2 D y hy).2.2
  let i : ∀ ι : K →+* ℂ, C(FormSurface ι D.SurfaceFormSet, FormSurface ι Fo) := fun ι =>
    ⟨fun z => ⟨z.1, fun g hg => xc ι g (hF.2 g hg).2 (hH g hg) z⟩, continuous_subtype_val.subtype_mk _⟩
  have : Finite (Rts s.σ (minpoly K s.α)) := by
    have := finite_setOfPred_isRoot (map_ne_zero (f := s.σ) (minpoly.ne_zero hi))
    simp only [IsRoot.def, eval_map] at this
    exact this
  filter_upwards [frm s.i s.d hF.1 (s.ι s.α),
    eventually_all.2 fun z : Rts s.σ (minpoly K s.α) => frm s.σ s.d hF.1 z.1, self_mem_nhdsWithin]
    with ρ h1 h2 hρ z t t' ht ht' hc
  obtain ⟨γ, δ, hγ, π, hπ, rfl, -⟩ := ht
  obtain ⟨γ', δ', hγ', π', hπ', rfl, -⟩ := ht'
  obtain ⟨_, ⟨q, hq, rfl⟩, hc⟩ := hc
  obtain ⟨τ, hτ, hz⟩ := ext_hom s.σ s.α z.1 z.2
  have ρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hρ)
  have b0 : (γ 0).1 = arc (s.ι s.α) ρ s.d 1 := by simpa [MeridianAsymptotics.circle_param_zero₂] using (hγ 0).1
  have b1 : (γ 1).1 = arc (s.ι s.α) ρ s.d 1 := by simpa [MeridianAsymptotics.circle_param_one₂] using (hγ 1).1
  have b0' : (γ' 0).1 = arc z ρ s.d 1 := by simpa [MeridianAsymptotics.circle_param_zero₂] using (hγ' 0).1
  have b1' : (γ' 1).1 = arc z ρ s.d 1 := by simpa [MeridianAsymptotics.circle_param_one₂] using (hγ' 1).1
  have mt := MeridianAsymptotics.pi_mv' (MeridianAsymptotics.clc_mem_profiniteFundamentalGroup γ rfl (Subtype.ext (b1.trans b0.symm))) hπ
  have mt' := MeridianAsymptotics.pi_mv' (MeridianAsymptotics.clc_mem_profiniteFundamentalGroup γ' rfl (Subtype.ext (b1'.trans b0'.symm))) hπ'
  refine ⟨⟨τ, ρ, ρ, y, i _ a.b, i _ (γ 0), i _ a'.b, i _ (γ' 0), profinitePathMap (i _) π, profinitePathMap (i _) (π' * q), hτ,
    ⟨ρ0, ρ0, fun w hw w0 g hg => ⟨h1 g hg (b0 ▸ (i _ (γ 0)).2 g hg) w hw w0,
      hz ▸ h2 z g hg (b0' ▸ (i _ (γ' 0)).2 g hg) w hw w0⟩⟩,
    ⟨a.hb, a'.hb, b0, hz ▸ b0'⟩, ⟨P.map _ hπ, P.map _ (P.mul hπ' (mem_Pi.1 hq))⟩, ?_⟩⟩
  rintro I _ g c w w' li ⟨v, φ, φ', hv, r, r', rfl⟩ cw cw'
  have R : Rep (φ.comp (i _)) (fun z i => fv s.i (g i) z.1) := fun x => r (i _ x)
  have R' : Rep (φ'.comp (i _)) (fun z i => fv s.σ (g i) z.1) := fun x => r' (i _ x)
  rw [← profinitePathMap_comp, ← profinitePathMap_comp, cv R γ (fun x => by rw [(hγ x).1]) cw,
    cv R' γ' (fun x => by rw [(hγ' x).1, hz]) cw']
  generalize φ.comp (i _) = ψ at R ⊢
  generalize φ'.comp (i _) = ψ' at R' ⊢
  have k := (pm.xk m B K L s D y a a' hy).2 I g ψ ψ' ⟨li.1, fun i j h => hH _ (li.2 i j h)⟩ R R' _ mt _
    (MeridianAsymptotics.pi_mv' (lp_mem pm.lib mt' m) (mem_Pi.1 hq)) (by
      rw [map_mul a'.Φ, map_mul a'.Φ, map_inv, ((pm.lib.p1.zp _ _ _).2.2.1 a'.Φ m).2, hc]
      change _ = (a'.Φ q)⁻¹ * (a'.Φ q * _ * (a'.Φ q)⁻¹) * a'.Φ q
      group)
  have e : ψ a.b = pt s.i v := by
    obtain ⟨u, hu, e⟩ := R a.b
    rw [e, pt]; congr 1
    refine Subtype.ext (hu.trans (funext fun j => ?_))
    change _ = s.i (v j)
    rw [hv, ← formValue_map, ← a.hb]
  rw [s.gau.2 I v v _ (e ▸ mem_Pi.1 (MeridianAsymptotics.pi_map ψ mt)), lp_inv_conj pm.lib] at k
  simp only [tr, mv, map_mul, map_inv] at k ⊢
  rw [((pm.lib.p1.zp _ _ _).2.2.1 (profinitePathMap ψ') m).2] at k
  rw [← mul_right_inj ((profinitePathMap ψ' q)⁻¹ * (profinitePathMap ψ' π')⁻¹), ← mul_left_inj (profinitePathMap ψ' π' * profinitePathMap ψ' q)]
  refine Eq.trans ?_ (k.trans ?_) <;> group
end PadicSections.GrothendieckTeichmullerTheory.Y
end
