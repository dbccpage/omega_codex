import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.CuspCentralisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem centralizer_eq_maximal_procyclic₂_atEveryPrime (h : InAtEveryPrime p) (X : CtxAtEveryPrime p) {y0 d : X.F} (hm : MaxCyc y0) (hd : d ∈ Cyc y0) (hd1 : d ≠ 1) :
    Subgroup.centralizer {d} = Cyc y0 ∧ ∀ y : X.F, d ∈ Cyc y → Cyc y ≤ Cyc y0 := by
  obtain ⟨-, c, hc, -, hle⟩ := h.gi X.F (sg_F_holds_atEveryPrime X) d hd1
  have h1 : Cyc y0 ≤ Cyc c := hle y0 hd
  have h2 : Cyc c ≤ Cyc y0 := hm.2 c h1
  exact ⟨hc.trans (le_antisymm h2 h1), fun y hy => (hle y hy).trans h2⟩

theorem genusZeroGroupCentreless_of_inputs₂_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : CentraliserPropertiesAtEveryPrime p := by
  intro X c t d hd hd1
  set y0 := t * X.x c * t⁻¹ with hy0
  have hm : MaxCyc y0 :=
    maxCyc_conj₃ t (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max_atEveryPrime p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c)
  have hA := centralizer_eq_maximal_procyclic₂_atEveryPrime h X hm hd hd1
  refine ⟨(h.gi X.F (sg_F_holds_atEveryPrime X) d hd1).1, hA.2, fun f hf => ?_⟩
  have hf1 : f * d * f⁻¹ ≠ 1 := by
    intro he; apply hd1
    have : d = f⁻¹ * (f * d * f⁻¹) * f := by group
    rw [this, he]; group
  have hB := centralizer_eq_maximal_procyclic₂_atEveryPrime h X hm hf hf1
  have hfw : ∀ g ∈ Cyc y0, f * g * f⁻¹ ∈ Cyc y0 := by
    intro g hg
    rw [← hA.1] at hg
    rw [← hB.1, Subgroup.mem_centralizer_iff]
    rw [Subgroup.mem_centralizer_iff] at hg
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    have := hg d rfl
    calc f * d * f⁻¹ * (f * g * f⁻¹) = f * (d * g) * f⁻¹ := by group
      _ = f * (g * d) * f⁻¹ := by rw [this]
      _ = f * g * f⁻¹ * (f * d * f⁻¹) := by group
  have hfy : Cyc (f * y0 * f⁻¹) ≤ Cyc y0 :=
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem (hfw y0 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self y0))
  have hfy' : Cyc y0 ≤ Cyc (f * y0 * f⁻¹) := (maxCyc_conj₃ f hm).2 y0 hfy
  have hy01 : y0 ≠ 1 := hm.1
  obtain ⟨-, c0, hc0, hn0, hle0⟩ := h.gi X.F (sg_F_holds_atEveryPrime X) y0 hy01
  have hc0le : Cyc c0 ≤ Cyc y0 := hm.2 c0 (hle0 y0 (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_self y0))
  apply hc0le
  rw [← hn0, Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · intro hg; exact hfw g hg
  · intro hg
    exact mem_cyc_of_conj_mem_cyc_conj f (hfy' hg)

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

theorem cap_projection_one_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) : π 1 = 1 := by
  have := hc.2.2.2.1 1 U.one_mem 1 U.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem cap_projection_inv_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) {u : X.F} (hu : u ∈ U) : π u⁻¹ = (π u)⁻¹ := by
  have := hc.2.2.2.1 u hu u⁻¹ (U.inv_mem hu)
  rw [mul_inv_cancel, cap_projection_one_atEveryPrime hc] at this
  exact eq_inv_of_mul_eq_one_right this.symm

def capPreimageSubgroupAtEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (V' : Subgroup Y.F) : Subgroup X.F where
  carrier := {v | v ∈ U ∧ π v ∈ V'}
  mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by
    show π (a * b) ∈ V'
    rw [hc.2.2.2.1 _ ha.1 _ hb.1]; exact V'.mul_mem ha.2 hb.2⟩
  one_mem' := ⟨U.one_mem, by show π 1 ∈ V'; rw [cap_projection_one_atEveryPrime hc]; exact V'.one_mem⟩
  inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
    show π a⁻¹ ∈ V'
    rw [cap_projection_inv_atEveryPrime hc ha.1]; exact V'.inv_mem ha.2⟩

theorem mem_capPreimageSubgroup_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (V' : Subgroup Y.F) (v : X.F) :
    v ∈ capPreimageSubgroupAtEveryPrime hc V' ↔ v ∈ U ∧ π v ∈ V' := Iff.rfl

theorem cap_proj_rho_comm_atEveryPrime (hc : CapAtEveryPrime A A' U y0 π) (σ : X.H0) (σ' : Y.H0) (he : (σ : padicInertiaSubgroup p) = σ')
    {u : X.F} (hu : u ∈ U) : X.ρ σ u ∈ U ∧ π (X.ρ σ u) = Y.ρ σ' (π u) := by
  let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
  let g' : A'.G1 := ⟨((σ' : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A'.mem σ').1 σ'.2⟩
  have h1 : A.ρ1 g = X.ρ σ := A.res σ g rfl
  have h2 : A'.ρ1 g' = Y.ρ σ' := A'.res σ' g' rfl
  have := hc.2.2.2.2.2.2.2.2.2 g g' (by simp [g, g', he]) u hu
  rw [h1, h2] at this
  exact this

end

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_Hw_one_of_mem_WK₂_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) :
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

theorem perfectnessStatement_of_In_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : PerfectnessStatementAtEveryPrime p := by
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
  obtain ⟨a, E, hEc, hE1, hEa⟩ := ((padicPowers_proof_atEveryPrime (p := p)) X (y i) u).1.1 huy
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
  have h0 := ((hF ⟨v, hv⟩).1 hab) _ (mem_Hw_one_of_mem_WK₂_atEveryPrime A hwK)
  have : w v = 0 := h0
  rw [hwv, hkey] at this
  exact hza this

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem form_coord_mem_WK_atEveryPrime {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V := by
  obtain ⟨U, hU, hUa⟩ := hz
  refine ⟨?_, fun v hv v' hv' => by simp only [ab_mul₃_atEveryPrime M hv hv', form_add_right₂], U, hU,
    fun u hu v hv => ⟨(hUa u hu v hv).1, (hUa u hu v hv).2 j⟩⟩
  show ContinuousOn (fun v => ∑ i, GaussFieldAbelConverse.zc p (M.ab v i) * z.c j i) M.V
  exact continuousOn_finsetSum _ fun i _ =>
    (continuous_zc_cuspGroups.comp_continuousOn (isHom_ab_apply₅_atEveryPrime M i).1).mul continuousOn_const

theorem algebraicFormsSpan_of_In_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : AlgebraicFormsSpanAtEveryPrime p := by
  intro X A M z hz
  refine ⟨form_coord_mem_WK_atEveryPrime A M z hz, fun w hw hor => ?_⟩
  have h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0 := by
    intro v hv hv0
    rcases hor with hF | hK
    · exact ((hF ⟨v, hv⟩).1 hv0) _ (mem_Hw_one_of_mem_WK₂_atEveryPrime A hw)
    · exact hK v hv hv0
  obtain ⟨c, hc⟩ := additive_factor_through_form_atEveryPrime M hw.1 hw.2.1 h0
  have hWt : M.FormHasWeight 1 c := by
    have := mem_Hw_one_of_mem_WK₂_atEveryPrime A hw
    have he : (fun v : M.V => form c (M.ab v)) = fun v : M.V => w v :=
      funext fun v => (hc v v.2).symm
    show (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1
    rw [he]; exact this
  have hspan := (((h.ex.2.2.2 X).2.2 M).2.2.2.2 z).1 c hWt
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hspan
  have hwb : ∀ v ∈ M.V, w v = ∑ j, b j * form (z.c j) (M.ab v) := by
    intro v hv; rw [hc v hv, ← hb, form_sum_smul₃]
  obtain ⟨-, -, U1, hU1, hU1a⟩ := hw
  obtain ⟨U2, hU2, hU2a⟩ := hz
  let U : Subgroup (padicAbsGaloisGroup p) := U1 ⊓ U2 ⊓ A.G1
  have hUo : IsOpen (U : Set (padicAbsGaloisGroup p)) := by
    show IsOpen (((U1 ⊓ U2 ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p))) : Set (padicAbsGaloisGroup p))
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hU1.inter hU2).inter A.G1_open
  have hfix : ∀ u ∈ U, ∀ j, u⁻¹ • b j = b j := by
    intro u hu
    let g : A.G1 := ⟨u, hu.2⟩
    have hgu : (g : padicAbsGaloisGroup p) = u := rfl
    have hd : ∀ v ∈ M.V, ∑ j, (u⁻¹ • b j - b j) * form (z.c j) (M.ab v) = 0 := by
      intro v hv
      obtain ⟨hρV, hwρ⟩ := hU1a g hu.1.1 v hv
      obtain ⟨-, hfρ⟩ := hU2a g hu.1.2 v hv
      rw [hwb _ hρV, hwb v hv] at hwρ
      simp only [hfρ, hgu, padicAbsGalois_smul_def, map_sum, map_mul] at hwρ
      have e1 : chi p u * ∑ j, (b j - galoisExtendCompletion u (b j)) * (galoisExtendCompletion u (form (z.c j) (M.ab v))) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hwρ
        rw [← hwρ]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e1' := (mul_eq_zero.1 e1).resolve_left (chi_ne_zero₃ u)
      have hinv : ∀ x : ℂ_[p], galoisExtendCompletion u⁻¹ (galoisExtendCompletion u x) = x := fun x => by
        rw [← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
        exact inv_smul_smul u x
      have e2 := congrArg (galoisExtendCompletion u⁻¹) e1'
      simp only [map_sum, map_mul, map_sub, hinv, map_zero] at e2
      simp only [padicAbsGalois_smul_def]
      exact e2
    intro j
    have := congrFun (eq_zero_of_sum_mul_form_eq_zero₂_atEveryPrime M z _ hd) j
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  choose a ha using fun j => exists_algebraMap_eq_of_fixed_by_open₂ U hUo (b j) (fun u hu => by
    have := hfix u⁻¹ (U.inv_mem hu) j
    rwa [inv_inv] at this)
  refine ⟨a, fun v hv => ?_⟩
  rw [hwb v hv]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j]

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.CU

end
