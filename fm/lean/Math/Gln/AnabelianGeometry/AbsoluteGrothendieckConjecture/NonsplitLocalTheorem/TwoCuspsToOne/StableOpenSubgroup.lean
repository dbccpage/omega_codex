import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (Ctx chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} (A : L0.Arith X)

def cuspMarkingHom₂ (c : Fin X.n) : Multiplicative ℤ_[p] →* X.F := Classical.choose (A.marked c)

theorem continuous_cuspMarkingHom₂ (c : Fin X.n) : Continuous (cuspMarkingHom₂ A c) := (Classical.choose_spec (A.marked c)).1
theorem cuspMarkingHom_ofAdd_one (c : Fin X.n) : cuspMarkingHom₂ A c (Multiplicative.ofAdd 1) = X.x c :=
  (Classical.choose_spec (A.marked c)).2.1

theorem continuous_arith_action₂ (σ : A.G1) : Continuous (A.ρ1 σ) :=
  A.cont.comp (continuous_const.prodMk continuous_id : Continuous fun z : X.F => ((σ, z) : A.G1 × X.F))

theorem action_cuspMarkingHom (σ : A.G1) (c : Fin X.n) : ∃ t : X.F, ∀ μ : ℤ_[p],
    A.ρ1 σ (cuspMarkingHom₂ A c (Multiplicative.ofAdd μ)) =
      t * cuspMarkingHom₂ A c (Multiplicative.ofAdd (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) * t⁻¹ := by
  obtain ⟨t, ht⟩ := (Classical.choose_spec (A.marked c)).2.2 σ
  refine ⟨t, fun μ => ?_⟩
  let χ : ℤ_[p] := ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])
  let m : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight χ)
  have hm : Continuous m := continuous_ofAdd.comp ((continuous_id.mul continuous_const).comp continuous_toAdd)
  have := padicHom_eq_of_apply_one_eq ((A.ρ1 σ).toMonoidHom.comp (cuspMarkingHom₂ A c))
    ((MulAut.conj t).toMonoidHom.comp ((cuspMarkingHom₂ A c).comp m)) ((continuous_arith_action₂ A σ).comp (continuous_cuspMarkingHom₂ A c))
    (((continuous_const.mul continuous_id).mul continuous_const).comp ((continuous_cuspMarkingHom₂ A c).comp hm)) (by
      show A.ρ1 σ (cuspMarkingHom₂ A c (Multiplicative.ofAdd 1)) = t * cuspMarkingHom₂ A c (m (Multiplicative.ofAdd 1)) * t⁻¹
      rw [cuspMarkingHom_ofAdd_one, ht]
      show _ = t * cuspMarkingHom₂ A c (Multiplicative.ofAdd (1 * χ)) * t⁻¹
      rw [one_mul]
      rfl) μ
  exact this

theorem exists_open_of_eventually_nhds_one {P : A.G1 → Prop} (hP : ∀ᶠ σ in 𝓝 (1 : A.G1), P σ) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → P σ := by
  obtain ⟨O', hO'P, hO'o, hO'1⟩ := eventually_nhds_iff.1 hP
  refine ⟨Subtype.val '' O', A.G1_open.isOpenMap_subtype_val O' hO'o, ⟨1, hO'1, rfl⟩, ?_⟩
  rintro σ ⟨σ', hσ', he⟩
  have : σ' = σ := Subtype.ext he
  exact this ▸ hO'P σ' hσ'

theorem exists_open_stabilizing_subgroup (U : Subgroup X.F) (hU : IsOpen (U : Set X.F)) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O →
      ∀ u ∈ U, A.ρ1 σ u ∈ U := by
  apply exists_open_of_eventually_nhds_one A
  have hK : IsCompact (U : Set X.F) := (Subgroup.isClosed_of_isOpen _ hU).isCompact
  refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
  have hc : ContinuousAt (fun q : A.G1 × X.F => A.ρ1 q.1 q.2) ((1 : A.G1), u) := A.cont.continuousAt
  have h1 : A.ρ1 (1 : A.G1) u ∈ (U : Set X.F) := by rw [A.ρ_one]; exact hu
  exact hc.preimage_mem_nhds (hU.mem_nhds h1)

theorem cusp_groups_malnormal (X : Ctx p) (c c' : Fin X.n) (t t' d : X.F) : d ≠ 1 → d ∈ Cyc (t * X.x c * t⁻¹) →
    d ∈ Cyc (t' * X.x c' * t'⁻¹) → c = c' ∧ t⁻¹ * t' ∈ Cyc (X.x c) :=
  AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c c' t t' d

theorem cyc_pow_relIndex_eq_cyc_inf₂ (X : Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (N : ℕ) (c : Fin N → Fin X.n) (t : Fin N → X.F),
      (∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t i * s) ∧
      ∀ y : Fin N → X.F, (∀ i, y i = (t i * X.x (c i) * (t i)⁻¹) ^ V.relIndex (Cyc (t i * X.x (c i) * (t i)⁻¹))) →
        ∀ i, Cyc (y i) = Cyc (t i * X.x (c i) * (t i)⁻¹) ⊓ V := by
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let e := (Fintype.equivFin (AbsoluteGrothendieck.CrossedProductTowers.CP.subgroupCusps V X.x)).symm
  refine ⟨_, fun k => (e k).1, fun k => AbsoluteGrothendieck.CrossedProductTowers.CP.subgroupCuspConjugator V X.x (e k), fun c0 t0 => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, hu⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.existsUnique_subgroupCusp_doubleCoset V X.x hV c0 t0
    refine ⟨e.symm i, by simpa using hi, fun k hk => ?_⟩
    rw [← hu (e k) hk, Equiv.symm_apply_apply]
  · have hy' : ∀ k, y k = AbsoluteGrothendieck.CrossedProductTowers.CP.subgroupCuspGenerator V X.x (e k) := hy
    exact fun k => by rw [hy']; exact AbsoluteGrothendieck.CrossedProductTowers.CP.cyc_y X.x V hV (e k)

theorem hodgeTate_restrict₂ {G1 G2 : Subgroup (padicAbsGaloisGroup p)} (h : G2 ≤ G1) {F : Type} [Group F] [TopologicalSpace F]
    (U : Subgroup F) (hU : IsOpen (U : Set F)) (ρ : G1 → MulAut F) (ρ' : G2 → MulAut U)
    (he : ∀ (σ : G2) (u : U), ((ρ' σ u : U) : F) = ρ (Subgroup.inclusion h σ) u) (hHT : L0.HomologyIsHodgeTate ρ) :
    L0.HomologyIsHodgeTate ρ' := by
  intro V hV φ hφ
  have hVo : IsOpen ((V.map U.subtype : Subgroup F) : Set F) := by
    rw [Subgroup.coe_map]
    exact hU.isOpenMap_subtype_val _ hV
  have hm : ∀ v : V.map U.subtype, ∃ hu : (v : F) ∈ U, (⟨v, hu⟩ : U) ∈ V := by
    rintro ⟨_, w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  let b : V.map U.subtype → V := fun v => ⟨⟨v, (hm v).1⟩, (hm v).2⟩
  let a : V → V.map U.subtype := fun v => ⟨(v : U), ⟨v, v.2, rfl⟩⟩
  have hb : Continuous b := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have ha : Continuous a := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h0 := hHT _ hVo (φ ∘ b) ⟨hφ.1.comp hb, fun u v => hφ.2 (b u) (b v)⟩
  have h1 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] a) h0
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ψ, ⟨hψ, k, H, hH, hE⟩, rfl⟩
  refine ⟨⟨hψ.1.comp ha, fun u v => hψ.2 (a u) (a v)⟩, k, H, hH, fun σ hσ u => ?_⟩
  obtain ⟨hu, e⟩ := hE (Subgroup.inclusion h σ) hσ (a u)
  have hu' : ρ' σ (u : U) ∈ V := by
    obtain ⟨w, hw, hwe⟩ := hu
    have : w = ρ' σ (u : U) := Subtype.ext (hwe.trans (he σ u).symm)
    exact this ▸ hw
  refine ⟨hu', ?_⟩
  have e2 : a ⟨ρ' σ (u : U), hu'⟩ = ⟨_, hu⟩ := Subtype.ext (he σ u)
  show ψ (a ⟨ρ' σ (u : U), hu'⟩) = _
  rw [e2]
  exact e

end
end AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
