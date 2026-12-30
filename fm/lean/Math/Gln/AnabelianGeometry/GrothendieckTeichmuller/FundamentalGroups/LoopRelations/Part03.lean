import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopRelations.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasXi.Part01
noncomputable section
open Polynomial Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.X

section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
  {a : SurfaceSideData D ι y} {θ : ℝ} (n : TubeData a θ)
theorem psi_map_mul (p q : G (TubeAboutPowerCurve D ι)) : n.ψ (p * q) = n.ψ p * n.ψ q := by
  simp only [TubeData.ψ, map_mul]; group
theorem nb_psi_inv (p : G (TubeAboutPowerCurve D ι)) : n.ψ p⁻¹ = (n.ψ p)⁻¹ := by
  simp only [TubeData.ψ, map_inv]; group
theorem exists_monoidHom_zn_eq_conj [PathConnectedSpace (TubeAboutPowerCurve D ι)] (h : ∀ p ∈ ProfiniteFundamentalGroup n.b, a.Φ (n.ψ p) ∈ a.SubgroupOfMeridian n.m) {N : ℕ}
    (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N) (hχ : ProfiniteLoopLemmas.IsContinuousHomOn₂ (a.SubgroupOfMeridian n.m) χ) : ∃ κ : G (TubeAboutPowerCurve D ι) →* ProfiniteLoopLemmas.MultiplicativeZMod N,
      ∀ x, ∀ g ∈ P x x, ∀ π ∈ P n.b x, κ g = χ (a.Φ (n.ψ (π⁻¹ * g * π))) := by
  obtain ⟨R, hR, h2⟩ := xa_ext n.b
  let c : ProfiniteFundamentalGroup n.b →* ProfiniteLoopLemmas.MultiplicativeZMod N := MonoidHom.mk' (fun p => χ (a.Φ (n.ψ p.1))) fun p q => by
    rw [Subgroup.coe_mul, psi_map_mul, map_mul, hχ.1 _ (h _ p.2) _ (h _ q.2)]
  refine ⟨c.comp (R.toMonoidHom.codRestrict _ hR), fun x g hg π hπ => ?_⟩
  obtain ⟨z, hz, e⟩ := h2 x π hπ
  rw [e g hg]
  show c ⟨R g, hR g⟩ = c ((⟨z, hz⟩ : ProfiniteFundamentalGroup n.b)⁻¹ * ⟨R g, hR g⟩ * ⟨z, hz⟩)
  simp
def TubeData.v0 : XIn D ι := ⟨(ι y.1, θ), by
  rw [Complex.norm_real, Real.norm_of_nonneg n.discMeetsSingleCurve₂.1.le]; exact n.discMeetsSingleCurve₂⟩
theorem xj_v0_eq_b : xj D ι n.v0 = n.b := Subtype.ext (Subtype.ext n.hb.1.symm)
theorem m_eq_image_rotationHomotopy_class : n.m = a.Φ (n.ψ (profinitePathMap (xj D ι) (cls ((rotationHomotopy D ι).evalAt n.v0)))) := by
  obtain ⟨γ, h, e⟩ := n.hm
  rw [e, TubeData.ψ, ← profinitePathMap_comp, xa_cls, profinitePathMap_clc_of_apply_eq _ _ γ fun s => Subtype.ext (h s).symm]
end

theorem lKH_holds : Z.lKH := fun b0 K _ ι d f h1 h2 h3 h4 h5 D y a ht θ n N χ hχ => by
  obtain ⟨pc, -, h⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨κ, hκ⟩ := exists_monoidHom_zn_eq_conj n (h θ n).2.2.1 χ hχ
  exact ⟨κ.comp Hat.of, fun z γ π hπ => hκ z _ (cls_mem γ) π hπ⟩

theorem loop_k4_holds : K4 := fun L _ b0 K _ ι d f h1 h2 h3 h4 h5 D y a ht θ n => by
  obtain ⟨pc, -, h⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨nt, -, -, τ, υ, e, -, -, he, e0, -⟩ := L.th K ι d f h1 h2 h3 h4 h5 D y a
  obtain ⟨π, σ, hπ, hσ⟩ := exists_projection_and_section D ι L.rt h5
  have hrot : ∀ v w, ∀ p ∈ P v w, p * cls ((rotationHomotopy D ι).evalAt v) = cls ((rotationHomotopy D ι).evalAt w) * p :=
    fun v w p hp => by simpa only [gmap_id_apply] using (L.lib.ta.homotopy_holds _ _ _ _ (rotationHomotopy D ι) v w).2 p hp
  have hfg : ∀ q, profinitePathMap (fg .some) (profinitePathMap a.f0 q) = 1 := fun q => by
    rw [← profinitePathMap_comp]; exact gmap_eq_one_of_const _ (mk _) (fun z => by rw [e0]; exact fg_inc _ _) q
  refine ⟨fun x hx => ?_, ?_, fun t η g hl hg => ?_⟩
  · set pr := (PuncturedLineFamily.pr τ).comp ((PuncturedLineFamily.pr υ).comp e) with hpr
    let vl : C(TubeAboutPowerCurve D ι, FormSurface ι D.SurfaceFormSet) := ⟨Subtype.val, continuous_subtype_val⟩
    let i := pr.comp (vl.comp ((xj D ι).comp σ))
    have hi : ∀ t, (i t).1 = t.1 := fun t => (he _).1.trans (hσ t)
    have hc : a.f0.comp (vl.comp (xj D ι)) = (inc _).comp (i.comp π) := by
      rw [e0]; ext v
      exact congrArg (inc _) (Subtype.ext ((he _).1.trans ((hi _).trans (hπ v)).symm))
    have hb : a.f0 n.b.1 = inc _ (i (π n.v0)) := by
      rw [← xj_v0_eq_b n]; exact congrArg (· n.v0) hc
    have hp := P.map a.f0 n.hb.2
    have hx1 := P.mul (P.mul hp (mem_Pi.1 hx.1)) (P.inv hp)
    rw [hb] at hx1
    have hx2 : profinitePathMap (fg .some) x = 1 := hx.2
    obtain ⟨p1, hp1, e1⟩ := (L.lib.b.ex _ _ _ _).surjOn ⟨hx1, by simp [hfg, hx2]⟩
    obtain ⟨p2, hp2, rfl⟩ := xa_fill L.lib.b _ _ i hi _ _ hp1
    obtain ⟨p3, hp3, rfl⟩ := surjOn_profinitePathMap_of_section D ι π σ hπ hσ _ _ hp2
    refine ⟨profinitePathMap (xj D ι) p3, mem_Pi.2 (xj_v0_eq_b n ▸ P.map _ hp3), ?_, ?_⟩
    · rw [m_eq_image_rotationHomotopy_class n]
      show _ * _ = _ * _
      rw [← map_mul, ← map_mul, ← psi_map_mul, ← psi_map_mul, ← map_mul, ← map_mul, hrot _ _ _ hp3]
    · show profinitePathMap a.f0 (n.π⁻¹ * profinitePathMap vl (profinitePathMap (xj D ι) p3) * n.π) = x
      rw [map_mul, map_mul, map_inv, ← profinitePathMap_comp vl, ← profinitePathMap_comp a.f0, hc, profinitePathMap_comp, profinitePathMap_comp i, e1]
      group
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_Pi.2 (P.map a.f0 (mem_Pi.1 hp)), hfg p⟩
  · obtain ⟨p, ⟨-, -, -, γ, δ, hγ, π', hπ', rfl, -⟩, rfl⟩ := hg
    let v : XIn D ι := ⟨(t, η), hl⟩
    have := (L.lib.b.cn _).2.2 (xc D ι)
    obtain ⟨q0, hq0⟩ := xa_ne (π n.v0) (π v)
    obtain ⟨q, hq, -⟩ := surjOn_profinitePathMap_of_section D ι π σ hπ hσ _ _ hq0
    have e1 : curveClass₂ γ = profinitePathMap (xj D ι) (cls ((rotationHomotopy D ι).evalAt v)) := by
      rw [xa_cls, profinitePathMap_clc_of_apply_eq _ _ γ fun s => Subtype.ext (Subtype.ext (hγ s).1.symm)]
    have e2 : xj D ι v = γ 0 := Subtype.ext (Subtype.ext (by
      rw [(hγ 0).1]; simp [xj, v, unitCirclePoint_apply_zero]))
    have hq' := P.map (xj D ι) hq
    rw [xj_v0_eq_b, e2] at hq'
    refine ⟨_, (h θ n).2.2.1 _ (mem_Pi.2 (P.mul (P.inv hπ') hq')), ?_⟩
    rw [m_eq_image_rotationHomotopy_class n, e1, ← map_inv, ← map_mul, ← map_mul, ← nb_psi_inv, ← psi_map_mul, ← psi_map_mul,
      eq_mul_inv_of_mul_eq (hrot _ _ _ hq).symm, map_mul, map_mul, map_inv]
    congr 2; group

theorem loop_k6_holds : K6 := fun L _ b0 K _ ι d f h1 h2 h3 h4 h5 D y a ht => by
  obtain ⟨pc, -, h⟩ := b0 K ι d f h1 h2 h3 h4 h5 D y a ht
  obtain ⟨-, σ, -, hσ⟩ := exists_projection_and_section D ι L.rt h5
  refine ⟨xZ D ι, fun z => by simp [xZ], ?_⟩
  have ev1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z ∈ xZ D ι, ∀ w ∈ xZ D ι, w ≠ z → ρ < ‖w - z‖ := by
    simp only [eventually_all_finset, eventually_all]
    exact fun z _ w _ hn => nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 hn)))
  have ev2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z ∈ xZ D ι, ‖z‖ < ρ⁻¹ := by
    simp only [eventually_all_finset]
    exact fun z _ => tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop _)
  filter_upwards [ev1, ev2, self_mem_nhdsWithin] with ρ r1 r2 r0 θ n
  have r0 : 0 < ρ := r0
  have nρ : ‖(ρ : ℂ)‖ = ρ := by simp [r0.le]
  have inn : ∀ (t : ℝ → ℂ) (γ : C(unitInterval, PuncturedLine (xc D ι))), (∀ s, (γ s).1 = t s) → t 0 = t 1 →
      ∃ g, n.IsInnerLoop t g ∧ ∀ (N : ℕ) (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N) (κ : G (TubeAboutPowerCurve D ι) →* ProfiniteLoopLemmas.MultiplicativeZMod N),
        (∀ x, ∀ g ∈ P x x, ∀ π ∈ P n.b x, κ g = χ (a.Φ (n.ψ (π⁻¹ * g * π)))) →
        χ g = κ (profinitePathMap ((xj D ι).comp σ) (curveClass₂ γ)) := fun t γ hγ ht => by
    have e : γ 1 = γ 0 := Subtype.ext (by rw [hγ, hγ]; exact ht.symm)
    let δ := ((xj D ι).comp σ).comp γ
    obtain ⟨π, hπ⟩ := xa_ne n.b (δ 0)
    let w : ℝ → ℂ := fun s => (σ (γ (projIcc 0 1 zero_le_one s))).1.2
    have w01 : w 0 = w 1 := by simp [w, e]
    have hδ : ∀ s, (δ s).1.1 = (t s, t s ^ d + w s) := fun s => by
      simp [δ, xj, w, hσ, hγ]
    refine ⟨_, ⟨w, ⟨_, ⟨by simp [ht, w01], by simp [ht, w01], rfl, δ, δ, fun s => ⟨hδ s, hδ s⟩,
      π, hπ, rfl, rfl⟩, rfl⟩, fun s => ?_⟩, fun N χ κ hκ => ?_⟩
    · have := (σ (γ s)).2
      rw [hσ, hγ] at this
      simpa [w] using this
    · rw [profinitePathMap_clc_of_apply_eq _ γ δ fun _ => rfl]
      exact (hκ _ _ (clc_mem_p δ rfl (congrArg ((xj D ι).comp σ) e)) π hπ).symm
  have m0 : ∀ s : ℝ, (ρ : ℂ)⁻¹ * unitCirclePoint₂ s ∉ range (xc D ι).1 := by
    rintro s ⟨z, e⟩
    have := r2 z z.2
    rw [show (z : ℂ) = _ from e, norm_mul, xa_norm, norm_inv, nρ, mul_one] at this
    exact this.false
  have m1 : ∀ (z : xZ D ι) (s : ℝ), (z : ℂ) + ρ * unitCirclePoint₂ s ∉ range (xc D ι).1 := by
    rintro z s ⟨w, e⟩
    have e' : ‖(w : ℂ) - z‖ = ρ := by
      rw [show (w : ℂ) = _ from e, add_sub_cancel_left, norm_mul, xa_norm, nρ, mul_one]
    refine (r1 z z.2 w w.2 fun k => ?_).ne e'.symm
    rw [k] at e'; simp at e'; exact r0.ne e'
  let γ0 : C(unitInterval, PuncturedLine (xc D ι)) := ⟨fun s => ⟨_, m0 s⟩, by fun_prop⟩
  let γ1 : C(unitInterval, PuncturedLine (xc D ι)) := ⟨fun s => ⟨_, m0 (1 - s)⟩, by fun_prop⟩
  let γ : xZ D ι → C(unitInterval, PuncturedLine (xc D ι)) := fun z => ⟨fun s => ⟨_, m1 z s⟩, by fun_prop⟩
  obtain ⟨g0, i0, c0⟩ := inn (fun s => (ρ * unitCirclePoint₂ s)⁻¹) γ1 (fun s => by simp [γ1, xa_inv, mul_comm])
    (by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one])
  choose g i1 c1 using fun z : xZ D ι => inn (fun s => z + ρ * unitCirclePoint₂ s) (γ z) (fun _ => rfl)
    (by simp [unitCirclePoint_apply_zero, unitCirclePoint_apply_one])
  classical
  refine ⟨g0, fun z => if hz : z ∈ xZ D ι then g ⟨z, hz⟩ else 1, i0,
    fun z hz => by simpa only [dif_pos hz] using i1 ⟨z, hz⟩, fun N χ hχ => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_monoidHom_zn_eq_conj n (h θ n).2.2.1 χ hχ
  have := xa_prod L.lib.b (κ.comp (profinitePathMap ((xj D ι).comp σ)).toMonoidHom) γ0 γ
    ⟨_, fun k => by rw [norm_inv, nρ]; exact r2 k k.2, fun _ => rfl⟩
    fun z => ⟨ρ, fun k hk => by rw [nρ]; exact r1 z z.2 k k.2 fun e => hk (Subtype.ext e), fun _ => rfl⟩
  rw [c0 N χ κ hκ, xa_rev γ0 γ1 fun _ => rfl, map_inv, map_inv, mul_inv_eq_one, ← Finset.prod_coe_sort]
  refine Eq.trans (Finset.prod_congr rfl fun z _ => ?_) this.symm
  simp only [dif_pos z.2]
  exact c1 z N χ κ hκ

end PadicSections.GrothendieckTeichmullerTheory.X
