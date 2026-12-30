import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.LocalToGlobalStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.RankThreeLemmas

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_center {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hp : p ≠ 2) (hP : ProP p F)
    (hM : MarkSys p α β x) {c : F} (hc : ∀ s : F, s * c = c * s) : c = 1 := by
  by_contra h1
  obtain ⟨h2, h3, -⟩ := ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p F g n α β x hP hM
  obtain ⟨z, hz, hcz⟩ := h2 c h1
  have h4 : ∀ s : F, s ∈ Cyc z := fun s => h3 z s c hz h1 hcz (by rwa [hc, mul_inv_cancel_right])
  exact Fn.markSys_not_commutative hp hP hM fun u v => as_comm hP (h4 u) (h4 v)

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}

theorem as_chi_St (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (b : GraphFlag k n) : ∃ γ ∈ St G b, chE π γ ≠ 1 := by
  have h1 := (curve_hypotheses_at_vertex hS hp hH hG hN (G.vx b)).2.2.2.1
  obtain ⟨σ, ⟨a, ha⟩, h2⟩ := FreeProPHodgeTateWeights.exists_cyclotomicChar_ne_one_of_isOpen p ((prj π (VertexStabiliser₂ G (G.vx b))).range.comap (padicInertiaSubgroup p).subtype)
    (h1.preimage continuous_subtype_val)
  obtain ⟨d, -, hd⟩ := ((hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.1 b).2.2.2.2.2.2 a a.2
  refine ⟨_, hd, fun h3 => h2 ?_⟩
  have q : π d = 1 := d.2
  unfold chE at h3
  rw [map_mul, map_inv, q, inv_one, one_mul, ← as_prj, ha] at h3
  exact h3

theorem as_St_cen (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (b : GraphFlag k n) {j : π.ker} (hj : ∀ γ ∈ St G b, (j : E) * γ = γ * j) : j = 1 := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have S := (hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2.1 b
  have hy : (G.y b : E) ∈ St G b :=
    (Subgroup.mem_inf.1 (S.2.2.2.1.symm ▸ ⟨G.y b, grp_self _, rfl⟩ : _ ∈ St G b ⊓ π.ker)).1
  have h1 : j * G.y b * j⁻¹ = G.y b := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hj _ hy, Subgroup.coe_inv, mul_inv_cancel_right])
  obtain ⟨m, hm⟩ := exists_padicPower_of_mem_cyc hH.2.2.2.1 (as_norm hH.2.2.2.1 hH.2.2.2.2.1 S.2.2.2.2.1 (by rw [h1]; exact grp_self _))
  obtain ⟨γ, hγ, hχ⟩ := as_chi_St hS hp hH hG hN b
  have h2 := padic_pow_conjNormal_inv_mul hS hp hH hG hN hγ hm
  have h3 : MulAut.conjNormal γ j⁻¹ * j = j * j⁻¹ := Subtype.ext (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv,
      show γ * (j : E)⁻¹ * γ⁻¹ * j = γ * (j : E)⁻¹ * γ⁻¹ * (j * γ) * γ⁻¹ by group, hj γ hγ]
    group)
  rw [h3] at h2
  have h4 := padicPower_exponent_injective hH.2.2.2.1 hH.2.2.2.2.1 S.2.2.2.2.1.1 h2 (padicPower_add₂ hm (padicPower_neg₂ hm))
  have h5 : m = 0 := by
    rw [add_neg_cancel, neg_eq_zero, mul_eq_zero, sub_eq_zero] at h4
    exact h4.resolve_left hχ
  have h6 := padicPower_add₂ hm (padicPower_neg₂ hm)
  rw [add_neg_cancel, mul_inv_cancel, ← h5] at h6
  exact padicPower_unique hm h6

theorem as_inj : Inj_Cut p := by
  intro hS hL hp Γ E _ _ _ _ _ _ π g n α β x k G Θ hH hG hN hΘ hπ hf
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  choose f hf using hf
  have hk : ∀ e : E, e ∈ π.ker ↔ Θ e ∈ π.ker := fun e => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hπ]
  obtain ⟨φ, hφ⟩ : ∃ φ : π.ker ≃* π.ker, ∀ y : π.ker, (φ y : E) = Θ y := ⟨as_res Θ _ _ hk, as_res_val Θ _ _ hk⟩
  have hφc := as_cont Θ φ hΘ hφ
  have S := (hS hp Γ E π g n α β x k G hH hG hN).2.2.2.2.2.2
  have ht : ∀ e : Fin k, φ (G.t e) = f (G.vt e) * G.t e * (f (G.vo e))⁻¹ := fun e => by
    have h1 := as_St_cen hS hp hH hG hN (Sum.inl (e, true))
      (j := (f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) fun γ hγ => by
        have a1 := hf (G.vt e) γ ((S.1 _).2.1 hγ)
        have a2 := hf (G.vo e) _ ((S.1 _).2.1 (((S.2 _ _ _ ⟨e, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 γ).1 hγ))
        rw [map_mul, map_mul, map_inv, a1] at a2
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hφ]
        calc _ = (f (G.vt e) : E)⁻¹ * Θ (G.t e) * (f (G.vo e) * ((G.t e : E)⁻¹ * γ * G.t e) * (f (G.vo e) : E)⁻¹) *
            f (G.vo e) * (G.t e : E)⁻¹ := by group
          _ = _ := by rw [← a2]; group
    calc φ (G.t e) = f (G.vt e) * ((f (G.vt e))⁻¹ * φ (G.t e) * f (G.vo e) * (G.t e)⁻¹) * G.t e * (f (G.vo e))⁻¹ := by
          group
      _ = _ := by rw [h1, mul_one]
  have hu := (hL _ k n G hG.2.2.2.2.1 π.ker hH.2.2.2.1 (fun v => (G.D v).subtype) G.t
    (fun _ => continuous_subtype_val) hG.1.2.1).unique
    (y₁ := ((MulAut.conj (f 0)⁻¹).toMonoidHom.comp φ.toMonoidHom, fun v => (f 0)⁻¹ * f v))
    (y₂ := (MonoidHom.id _, fun _ => 1))
    ⟨(continuous_const.mul hφc).mul continuous_const, inv_mul_cancel _, fun v d => by
      have a1 : φ d = f v * d * (f v)⁻¹ := Subtype.ext ((hφ d).trans (hf v _ (inc G v d).2))
      change (f 0)⁻¹ * φ d * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f v * d * ((f 0)⁻¹ * f v)⁻¹
      rw [a1]; group, fun e => by
      change (f 0)⁻¹ * φ (G.t e) * (f 0)⁻¹⁻¹ = (f 0)⁻¹ * f (G.vt e) * G.t e * ((f 0)⁻¹ * f (G.vo e))⁻¹
      rw [ht]; group⟩
    ⟨continuous_id, rfl, fun v d => by simp, fun e => by simp⟩
  have h1 : ∀ y : π.ker, Θ y = f 0 * y * (f 0 : E)⁻¹ := fun y => by
    have a1 : (f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹ = y := DFunLike.congr_fun (congrArg Prod.fst hu) y
    have a2 : φ y = f 0 * y * (f 0)⁻¹ := by
      calc φ y = f 0 * ((f 0)⁻¹ * φ y * (f 0)⁻¹⁻¹) * (f 0)⁻¹ := by group
        _ = _ := by rw [a1]
    rw [← hφ, a2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨f 0, fun e => ?_⟩
  have h2 : (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ ∈ π.ker := by
    have q : π (f 0) = 1 := (f 0).2
    simp only [MonoidHom.mem_ker, map_mul, map_inv, q, hπ, inv_one, one_mul, mul_one, mul_inv_cancel]
  have h3 := congrArg Subtype.val (as_center hp hH.2.2.2.1 hH.2.2.2.2.1 (c := ⟨_, h2⟩) fun s => Subtype.ext (by
    have a1 := h1 (MulAut.conjNormal e⁻¹ s)
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv, map_inv, map_inv, h1] at a1
    change (s : E) * ((f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹) = (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ * s
    calc _ = (f 0 : E)⁻¹ * Θ e * ((Θ e)⁻¹ * (f 0 * s * (f 0 : E)⁻¹) * (Θ e)⁻¹⁻¹) * f 0 * e⁻¹ := by group
      _ = _ := by rw [a1]; group))
  change (f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹ = 1 at h3
  calc Θ e = f 0 * ((f 0 : E)⁻¹ * Θ e * f 0 * e⁻¹) * e * (f 0 : E)⁻¹ := by group
    _ = _ := by rw [h3, mul_one]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
