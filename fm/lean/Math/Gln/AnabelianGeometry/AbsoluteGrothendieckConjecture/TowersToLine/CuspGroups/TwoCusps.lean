import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Centraliser

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mul_comm_of_mem_cyc₄ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    {x s : F} (hs : s ∈ Cyc x) : s * x = x * s := by
  have hC : IsClosed ((Subgroup.centralizer ({x} : Set F) : Subgroup F) : Set F) := by
    have : ((Subgroup.centralizer ({x} : Set F) : Subgroup F) : Set F) = {g | x * g = g * x} := by
      ext g; simp [Subgroup.mem_centralizer_iff]
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hle : Cyc x ≤ Subgroup.centralizer ({x} : Set F) := by
    apply Subgroup.topologicalClosure_minimal _ _ hC
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
    intro h hh; rw [Set.mem_singleton_iff] at hh; rw [hh]
  have := (Subgroup.mem_centralizer_iff.1 (hle hs)) x rfl
  exact this.symm

theorem restrict_mem_weightOneHom₂ {X : Ctx p} (A : Arith X) {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) :
    (fun v : V => w v) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  obtain ⟨hwc, hwa, U, hU, hUa⟩ := hw
  refine ⟨(U.comap (padicInertiaSubgroup p).subtype) ⊓ X.H0, ?_, inf_le_right, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (hU.preimage continuous_subtype_val).inter X.hyp.1.2.1
  · exact hwc.comp_continuous continuous_subtype_val (fun v => v.2)
  · intro u v; exact hwa u u.2 v v.2
  · intro σ hσ u hu
    have hσU : ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ U := hσ.1
    let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
    have hres : A.ρ1 g = X.ρ σ := A.res σ g rfl
    obtain ⟨-, he⟩ := hUa g hσU u u.2
    show w (X.ρ σ (u : X.F)) = _
    rw [← hres, he, zpow_one]
    rfl

theorem perfectnessStatement_of_in (p : ℕ) [Fact p.Prime] (h : In p) : PerfectnessStatement p := by
  intro X A M hn hF v hv hcusp hab
  by_contra hv1
  obtain ⟨c0, t0, hvc⟩ := hcusp
  have hVo : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨-, N, c, t, huniq, hy⟩ := h.cuspCondition₂ X A M.V hVo
  obtain ⟨i, ⟨hci, v', hv', s, hs, ht0⟩, -⟩ := huniq c0 t0
  have : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨c1, hc1⟩ := exists_ne c0
  obtain ⟨j, ⟨hcj, -⟩, -⟩ := huniq c1 1
  have hij : i ≠ j := by
    rintro rfl; exact hc1 (hcj.symm.trans hci)
  obtain ⟨hcyc, -, hr⟩ := hy (fun k => (t k * X.x (c k) * (t k)⁻¹) ^
    M.V.relIndex (Cyc (t k * X.x (c k) * (t k)⁻¹))) (fun k => rfl)
  set y : Fin N → X.F := fun k => (t k * X.x (c k) * (t k)⁻¹) ^
    M.V.relIndex (Cyc (t k * X.x (c k) * (t k)⁻¹)) with hydef
  let r : Fin N → ℤ_[p] := Pi.single i 1 - Pi.single j 1
  have hrs : ∑ k, r k = 0 := by simp [r, Finset.sum_sub_distrib]
  have hri : r i = 1 := by simp [r, hij]
  obtain ⟨-, w, hwK, hwy⟩ := hr r hrs
  set y0 := t i * X.x (c i) * (t i)⁻¹ with hy0
  have hsx : s * X.x (c i) = X.x (c i) * s := by rw [hci]; exact mul_comm_of_mem_cyc₄ hs
  have hconj : t0 * X.x c0 * t0⁻¹ = v' * y0 * v'⁻¹ := by
    rw [ht0, ← hci, hy0]
    calc v' * t i * s * X.x (c i) * (v' * t i * s)⁻¹
        = v' * t i * (s * X.x (c i)) * s⁻¹ * (t i)⁻¹ * v'⁻¹ := by group
      _ = v' * t i * (X.x (c i) * s) * s⁻¹ * (t i)⁻¹ * v'⁻¹ := by rw [hsx]
      _ = v' * (t i * X.x (c i) * (t i)⁻¹) * v'⁻¹ := by group
  set u := v'⁻¹ * v * v' with hudef
  have hvu : v' * u * v'⁻¹ = v := by rw [hudef]; group
  have hu : u ∈ Cyc y0 := by
    apply mem_cyc_of_conj_mem_cyc_conj v'
    rw [hvu, ← hconj]; exact hvc
  have huV : u ∈ M.V := M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hv') hv) hv'
  have huy : u ∈ Cyc (y i) := by rw [hcyc i]; exact ⟨hu, huV⟩
  have hyi : y i ∈ M.V := by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self (y i)
    rw [hcyc i] at this; exact this.2
  obtain ⟨a, E, hEc, hE1, hEa⟩ := ((padicPowers_proof (p := p)) X (y i) u).1.1 huy
  have hkey := additiveOn_apply_padicPower hVo hwK.1 hwK.2.1 E hEc (by rw [hE1]; exact hyi) a
  rw [hE1, hEa, hwy i, hri, map_one, mul_one] at hkey
  have ha : a ≠ 0 := by
    rintro rfl
    apply hv1
    rw [← hvu, ← hEa, ofAdd_zero, map_one]; group
  have hza : GaussFieldAbelConverse.zc p a ≠ 0 := by
    intro h0
    have := AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction.norm_zc₂ a
    rw [h0, norm_zero] at this
    exact ha (norm_eq_zero.1 this.symm)
  have hwv : w v = w u := by
    rw [← hvu, hwK.2.1 _ (M.V.mul_mem hv' huV) _ (M.V.inv_mem hv'), hwK.2.1 _ hv' _ huV,
      additiveOn_apply_inv hwK.2.1 hv']
    ring
  have h0 := ((hF ⟨v, hv⟩).1 hab) _ (restrict_mem_weightOneHom₂ A hwK)
  have : w v = 0 := h0
  rw [hwv, hkey] at this
  exact hza this

end
end AbsoluteGrothendieck.TowerFormsPoints.CU
