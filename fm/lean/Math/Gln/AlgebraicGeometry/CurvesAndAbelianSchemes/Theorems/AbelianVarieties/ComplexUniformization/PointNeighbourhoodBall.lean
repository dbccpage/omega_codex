import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.IntersectionInSeparated
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.RationalPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_AlgebraicGeometry_exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

open scoped TensorProduct

namespace SepAlg29

variable {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)}

noncomputable def ev (p : Spec (CommRingCat.of ℂ) ⟶ G) (W : G.Opens) (h : ⊤ ≤ p ⁻¹ᵁ W) : Γ(G, W) →+* ℂ :=
  (p.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

theorem ev_apply (p : Spec (CommRingCat.of ℂ) ⟶ G) (W : G.Opens) (h : ⊤ ≤ p ⁻¹ᵁ W) (c : Γ(G, W)) :
    ev p W h c = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((p.appLE W ⊤ h) c) := rfl

theorem ev_map (p : Spec (CommRingCat.of ℂ) ⟶ G) {W W' : G.Opens} (e : W ≤ W') (h : ⊤ ≤ p ⁻¹ᵁ W)
    (h' : ⊤ ≤ p ⁻¹ᵁ W') (c : Γ(G, W')) :
    ev p W h (G.presheaf.map (homOfLE e).op c) = ev p W' h' c := by
  simp only [ev_apply]
  congr 1
  change (G.presheaf.map (homOfLE e).op ≫ p.appLE W ⊤ h) c = (p.appLE W' ⊤ h') c
  rw [Scheme.Hom.map_appLE]

theorem ev_comp_const (p : Spec (CommRingCat.of ℂ) ⟶ G) (hp : p ≫ f = 𝟙 _) (W : G.Opens) (h : ⊤ ≤ p ⁻¹ᵁ W) :
    (ev p W h).comp ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ W le_top).hom = RingHom.id ℂ := by
  ext a
  change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ W le_top ≫ p.appLE W ⊤ h ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) a = a
  rw [Scheme.Hom.appLE_comp_appLE_assoc]
  have key : ∀ (g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ)) (hg : g = 𝟙 _)
      (e : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ g ⁻¹ᵁ ⊤), g.appLE ⊤ ⊤ e = 𝟙 _ := by
    rintro g rfl e
    simp [Scheme.Hom.appLE]
  rw [key (p ≫ f) hp]
  simp

end SepAlg29

open SepAlg29

theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) (n : ℕ) (a : Fin n → Γ(G, U)) (b : Fin n → Γ(G, V)),
      (∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.1.appLE U ⊤ hx) (a i)) * (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.1.appLE V ⊤ hy) (b i)) ≠ 0) ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.1 ⁻¹ᵁ U) (hPV : ⊤ ≤ P.1 ⁻¹ᵁ V),
        ∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hPU) (a i)) * (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE V ⊤ hPV) (b i)) = 0 := by
  classical

  let pt : ↥(Spec (CommRingCat.of ℂ)) := Classical.arbitrary _
  have hpt : ∀ q : ↥(Spec (CommRingCat.of ℂ)), q = pt := fun q => Subsingleton.elim q pt

  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x.1.base pt)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    G.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (y.1.base pt)) isOpen_univ
  have hx : ⊤ ≤ x.1 ⁻¹ᵁ U := by rintro q -; show x.1.base q ∈ U; rw [hpt q]; exact hxU
  have hy : ⊤ ≤ y.1 ⁻¹ᵁ V := by rintro q -; show y.1.base q ∈ V; rw [hpt q]; exact hyV

  obtain ⟨hUV, hgen⟩ := AlgebraicGeometry.IsSeparated.isAffineOpen_inf_and_exists_eq_sum_mul_of_isAffineOpen f U V hU hV
  obtain ⟨huniq, hexist⟩ := AlgebraicGeometry.IsAffineOpen.eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom f (U ⊓ V) hUV

  let ρU : Γ(G, U) →+* Γ(G, U ⊓ V) := (G.presheaf.map (homOfLE inf_le_left).op).hom
  let ρV : Γ(G, V) →+* Γ(G, U ⊓ V) := (G.presheaf.map (homOfLE inf_le_right).op).hom
  let δ : Γ(G, U) ⊗[ℤ] Γ(G, V) →ₐ[ℤ] Γ(G, U ⊓ V) :=
    Algebra.TensorProduct.lift ρU.toIntAlgHom ρV.toIntAlgHom (fun _ _ => Commute.all _ _)
  let μ : Γ(G, U) ⊗[ℤ] Γ(G, V) →ₐ[ℤ] ℂ :=
    Algebra.TensorProduct.lift (ev x.1 U hx).toIntAlgHom (ev y.1 V hy).toIntAlgHom (fun _ _ => Commute.all _ _)
  have hδ : ∀ (a : Γ(G, U)) (b : Γ(G, V)), δ (a ⊗ₜ b) = ρU a * ρV b := fun a b =>
    Algebra.TensorProduct.lift_tmul _ _ _ a b
  have hμ : ∀ (a : Γ(G, U)) (b : Γ(G, V)), μ (a ⊗ₜ b) = ev x.1 U hx a * ev y.1 V hy b := fun a b =>
    Algebra.TensorProduct.lift_tmul _ _ _ a b
  have hδsurj : Function.Surjective δ := by
    intro c
    obtain ⟨n, a, b, rfl⟩ := hgen c
    exact ⟨∑ i, a i ⊗ₜ b i, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hδ (a i) (b i)⟩

  have key : ∃ t : Γ(G, U) ⊗[ℤ] Γ(G, V), δ t = 0 ∧ μ t ≠ 0 := by
    by_contra hcon
    push_neg at hcon

    have hker : RingHom.ker δ.toRingHom ≤ RingHom.ker μ.toRingHom := fun t ht => hcon t ht
    let ν : Γ(G, U ⊓ V) →+* ℂ :=
      (Ideal.Quotient.lift (RingHom.ker δ.toRingHom) μ.toRingHom hker).comp
        (RingHom.quotientKerEquivOfSurjective hδsurj).symm.toRingHom
    have hνδ : ∀ t, ν (δ t) = μ t := by
      intro t
      show (Ideal.Quotient.lift (RingHom.ker δ.toRingHom) μ.toRingHom hker)
        ((RingHom.quotientKerEquivOfSurjective hδsurj).symm (δ.toRingHom t)) = μ t
      rw [show (RingHom.quotientKerEquivOfSurjective hδsurj).symm (δ.toRingHom t) = Ideal.Quotient.mk _ t from
        (RingHom.quotientKerEquivOfSurjective hδsurj).symm_apply_eq.mpr rfl]
      rfl
    have hνU : ∀ a, ν (ρU a) = ev x.1 U hx a := by
      intro a
      have : ρU a = δ (a ⊗ₜ 1) := by rw [hδ, map_one, mul_one]
      rw [this, hνδ, hμ, map_one, mul_one]
    have hνV : ∀ b, ν (ρV b) = ev y.1 V hy b := by
      intro b
      have : ρV b = δ (1 ⊗ₜ b) := by rw [hδ, map_one, one_mul]
      rw [this, hνδ, hμ, map_one, one_mul]

    have hνconst : ν.comp ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ (U ⊓ V) le_top).hom = RingHom.id ℂ := by
      have h1 : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ (U ⊓ V) le_top).hom =
          ρU.comp ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top).hom := by
        change _ = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ U le_top ≫ G.presheaf.map (homOfLE inf_le_left).op).hom
        rw [Scheme.Hom.appLE_map]
      rw [h1, ← RingHom.comp_assoc, show ν.comp ρU = ev x.1 U hx from RingHom.ext hνU]
      exact ev_comp_const x.1 x.2 U hx
    obtain ⟨q, hqf, hq, hqev⟩ := hexist ν hνconst

    have hqU : ⊤ ≤ q ⁻¹ᵁ U := fun z hz => (hq hz).1
    have hqV : ⊤ ≤ q ⁻¹ᵁ V := fun z hz => (hq hz).2
    have hqev' : ev q (U ⊓ V) hq = ν := hqev
    have hqx : q = x.1 := by
      obtain ⟨huU, -⟩ := AlgebraicGeometry.IsAffineOpen.eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom f U hU
      refine huU q x.1 hqf x.2 hqU hx (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
      change ev q U hqU a = ev x.1 U hx a
      rw [← ev_map q inf_le_left hq hqU a, hqev', hνU]
    have hqy : q = y.1 := by
      obtain ⟨huV, -⟩ := AlgebraicGeometry.IsAffineOpen.eq_of_appLE_eq_and_exists_appLE_eq_of_ringHom f V hV
      refine huV q y.1 hqf y.2 hqV hy (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
      change ev q V hqV b = ev y.1 V hy b
      rw [← ev_map q inf_le_right hq hqV b, hqev', hνV]
    exact hxy (Subtype.ext (hqx.symm.trans hqy))

  obtain ⟨t, hδt, hμt⟩ := key
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset t
  have hsumt : ∑ i : Fin S.card, (S.equivFin.symm i).1.1 ⊗ₜ[ℤ] (S.equivFin.symm i).1.2 = t := by
    rw [hS, ← Finset.sum_coe_sort S]
    exact Equiv.sum_comp S.equivFin.symm (fun p : ↥S => p.1.1 ⊗ₜ[ℤ] p.1.2)
  refine ⟨U, V, hx, hy, S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, ?_, ?_⟩
  · change ∑ i : Fin S.card, ev x.1 U hx (S.equivFin.symm i).1.1 * ev y.1 V hy (S.equivFin.symm i).1.2 ≠ 0
    have : ∑ i : Fin S.card, ev x.1 U hx (S.equivFin.symm i).1.1 * ev y.1 V hy (S.equivFin.symm i).1.2 = μ t := by
      rw [← hsumt, map_sum]
      exact Finset.sum_congr rfl fun i _ => (hμ _ _).symm
    rw [this]; exact hμt
  · intro P hPU hPV
    have hPUV : ⊤ ≤ P.1 ⁻¹ᵁ (U ⊓ V) := fun z hz => ⟨hPU hz, hPV hz⟩
    change ∑ i : Fin S.card, ev P.1 U hPU (S.equivFin.symm i).1.1 * ev P.1 V hPV (S.equivFin.symm i).1.2 = 0
    have : ∀ (a : Γ(G, U)) (b : Γ(G, V)), ev P.1 U hPU a * ev P.1 V hPV b = ev P.1 (U ⊓ V) hPUV (δ (a ⊗ₜ b)) := by
      intro a b
      rw [hδ, map_mul, ev_map P.1 inf_le_left hPUV hPU, ev_map P.1 inf_le_right hPUV hPV]
    rw [Finset.sum_congr rfl fun i _ => this _ _, ← map_sum, ← map_sum, hsumt, hδt, map_zero]
end S_AlgebraicGeometry_exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

theorem AlgebraicGeometry.exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V) (n : ℕ) (a : Fin n → Γ(G, U)) (b : Fin n → Γ(G, V)),
      (∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.1.appLE U ⊤ hx) (a i)) * (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.1.appLE V ⊤ hy) (b i)) ≠ 0) ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.1 ⁻¹ᵁ U) (hPV : ⊤ ≤ P.1 ⁻¹ᵁ V),
        ∑ i : Fin n, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hPU) (a i)) * (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE V ⊤ hPV) (b i)) = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

open Filter

theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V)
      (fsU : Finset (Γ(G, U))) (fsV : Finset (Γ(G, V))) (ε : ℝ), 0 < ε ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.1 ⁻¹ᵁ U) (hPV : ⊤ ≤ P.1 ⁻¹ᵁ V),
        (∀ φ ∈ fsU, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hPU) φ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.1.appLE U ⊤ hx) φ)‖ < ε) →
        (∀ ψ ∈ fsV, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE V ⊤ hPV) ψ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.1.appLE V ⊤ hy) ψ)‖ < ε) → False := by
  classical
  obtain ⟨U, V, hx, hy, n, a, b, hne, hzero⟩ := AlgebraicGeometry.exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated x y hxy

  set α : Fin n → ℂ := fun i => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.1.appLE U ⊤ hx) (a i)) with hα
  set β : Fin n → ℂ := fun i => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.1.appLE V ⊤ hy) (b i)) with hβ
  have hne' : ∑ i : Fin n, α i * β i ≠ 0 := hne

  have hcont : ContinuousAt (fun p : (Fin n → ℂ) × (Fin n → ℂ) => ∑ i : Fin n, p.1 i * p.2 i) (α, β) :=
    (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)).continuousAt
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have hmem : (fun p : (Fin n → ℂ) × (Fin n → ℂ) => ∑ i : Fin n, p.1 i * p.2 i) (α, β) ∈ {z : ℂ | z ≠ 0} := hne'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (hopen.mem_nhds hmem))
  refine ⟨U, V, hx, hy, Finset.univ.image a, Finset.univ.image b, ε, hε, ?_⟩
  intro P hPU hPV hU hV
  set s : Fin n → ℂ := fun i => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hPU) (a i)) with hs
  set t : Fin n → ℂ := fun i => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE V ⊤ hPV) (b i)) with ht
  have hst : ((s, t) : (Fin n → ℂ) × (Fin n → ℂ)) ∈ Metric.ball (α, β) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hε]; intro i; rw [dist_eq_norm]; exact hU (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rw [dist_pi_lt_iff hε]; intro i; rw [dist_eq_norm]; exact hV (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h := hball hst
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at h
  exact h (hzero P hPU hPV)
end S_AlgebraicGeometry_exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

theorem AlgebraicGeometry.exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.1 ⁻¹ᵁ U) (hy : ⊤ ≤ y.1 ⁻¹ᵁ V)
      (fsU : Finset (Γ(G, U))) (fsV : Finset (Γ(G, V))) (ε : ℝ), 0 < ε ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.1 ⁻¹ᵁ U) (hPV : ⊤ ≤ P.1 ⁻¹ᵁ V),
        (∀ φ ∈ fsU, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hPU) φ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.1.appLE U ⊤ hx) φ)‖ < ε) →
        (∀ ψ ∈ fsV, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE V ⊤ hPV) ψ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.1.appLE V ⊤ hy) ψ)‖ < ε) → False := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

open Filter

namespace TorusNbhd

noncomputable def val {G : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(G, U)) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((p.appLE U ⊤ h) s)

theorem val_map {G : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ G) {U U' : G.Opens} (hle : U ≤ U')
    (h : ⊤ ≤ p ⁻¹ᵁ U) (h' : ⊤ ≤ p ⁻¹ᵁ U') (s : Γ(G, U')) :
    val p U h (G.presheaf.map (homOfLE hle).op s) = val p U' h' s := by
  unfold val
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

end TorusNbhd

namespace TorusNbhd

theorem top_le_preimage_iff {Y : Scheme.{0}} (q : Spec (CommRingCat.of ℂ) ⟶ Y) (U : Y.Opens) :
    ⊤ ≤ q ⁻¹ᵁ U ↔ q.base (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h
    exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h p _
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    subst hp
    exact h

theorem val_zero {G : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ G) (U : G.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) :
    val p U h 0 = 0 := by
  unfold val; rw [map_zero, map_zero]

end TorusNbhd

set_option maxHeartbeats 4000000 in
open TorusNbhd in
theorem solution
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f] {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))) :
    ∀ (v₀ : Fin g → ℂ) (r : ℝ), 0 < r →
      ∃ (U : G.Opens) (fs : Finset (Γ(G, U))) (ε : ℝ) (h₀ : ⊤ ≤ (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), 0 < ε ∧
        ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
          (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h₀) φ)‖ < ε) →
          ∃ w ∈ Metric.ball v₀ r, e P = (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  intro v₀ r hr
  classical

  set π : (Fin g → ℂ) → SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f := fun v => e.symm (v : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) with hπ

  set 𝒮 : Set (Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)) :=
    {S | ∃ (U : G.Opens) (φ : Γ(G, U)) (c : ℂ) (ε : ℝ),
      S = {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ U, ‖val P.1 U h φ - c‖ < ε}} with h𝒮
  letI τ : TopologicalSpace (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) := TopologicalSpace.generateFrom 𝒮
  have hbasic : ∀ (U : G.Opens) (φ : Γ(G, U)) (c : ℂ) (ε : ℝ),
      IsOpen {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ U, ‖val P.1 U h φ - c‖ < ε} :=
    fun U φ c ε => TopologicalSpace.GenerateOpen.basic _ ⟨U, φ, c, ε, rfl⟩

  have hπc : Continuous π := by
    refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨U, φ, c, ε, rfl⟩
    obtain ⟨hDopen, F, hFd, hFval⟩ := hAN U φ
    have hset : π ⁻¹' {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ U, ‖val P.1 U h φ - c‖ < ε} =
        {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∩ F ⁻¹' Metric.ball c ε := by
      ext v
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, hπ]
      constructor
      · rintro ⟨h, hlt⟩
        refine ⟨h, ?_⟩
        rw [hFval v h]; exact hlt
      · rintro ⟨h, hlt⟩
        refine ⟨h, ?_⟩
        rw [hFval v h] at hlt; exact hlt
    rw [hset]
    exact hFd.continuousOn.isOpen_inter_preimage hDopen Metric.isOpen_ball

  have hē : Continuous (fun t : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) => e.symm t) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (Λ.toAddSubgroup)).continuous_iff]
    exact hπc

  obtain ⟨b₀, hb₀⟩ := hL1
  haveI : CompactSpace ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
    have hbdd : Bornology.IsBounded (ZSpan.fundamentalDomain b₀) := ZSpan.fundamentalDomain_isBounded b₀
    have hK : IsCompact (closure (ZSpan.fundamentalDomain b₀)) := hbdd.isCompact_closure
    have himg : IsCompact ((QuotientAddGroup.mk : (Fin g → ℂ) → ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) '' closure (ZSpan.fundamentalDomain b₀)) :=
      hK.image continuous_quot_mk
    refine ⟨?_⟩
    refine himg.of_isClosed_subset isClosed_univ ?_
    intro t _
    induction t using QuotientAddGroup.induction_on with
    | H v =>
      refine ⟨ZSpan.fract b₀ v, subset_closure (ZSpan.fract_mem_fundamentalDomain b₀ v), ?_⟩
      rw [QuotientAddGroup.eq_iff_sub_mem]
      have : ZSpan.fract b₀ v - v = -((ZSpan.floor b₀ v : Fin g → ℂ)) := by
        rw [ZSpan.fract_apply]; abel
      rw [this]
      refine neg_mem ?_
      show ((ZSpan.floor b₀ v : Submodule.span ℤ (Set.range b₀)) : Fin g → ℂ) ∈ Λ.toAddSubgroup
      rw [hb₀]
      exact (ZSpan.floor b₀ v).2

  haveI : T2Space (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) := by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨U, V, hx, hy, fsU, fsV, ε, hε, hsep⟩ := AlgebraicGeometry.exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated x y hxy
    set Ox : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :=
      {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ U, ∀ φ ∈ fsU, ‖val P.1 U h φ - val x.1 U hx φ‖ < ε} with hOx
    set Oy : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :=
      {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ V, ∀ ψ ∈ fsV, ‖val P.1 V h ψ - val y.1 V hy ψ‖ < ε} with hOy
    have hopen : ∀ (W : G.Opens) (fs : Finset (Γ(G, W))) (cf : Γ(G, W) → ℂ),
        IsOpen {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ W, ∀ φ ∈ fs, ‖val P.1 W h φ - cf φ‖ < ε} := by
      intro W fs cf
      have : {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ W, ∀ φ ∈ fs, ‖val P.1 W h φ - cf φ‖ < ε} =
          {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ W, ‖val P.1 W h 0 - 0‖ < 1} ∩
            ⋂ φ ∈ fs, {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ W, ‖val P.1 W h φ - cf φ‖ < ε} := by
        ext P
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h, hall⟩
          exact ⟨⟨h, by rw [val_zero, sub_zero, norm_zero]; exact one_pos⟩, fun φ hφ => ⟨h, hall φ hφ⟩⟩
        · rintro ⟨⟨h, -⟩, hall⟩
          exact ⟨h, fun φ hφ => by obtain ⟨h', hh'⟩ := hall φ hφ; exact hh'⟩
      rw [this]
      exact (hbasic W 0 0 1).inter (isOpen_biInter_finset fun φ _ => hbasic W φ (cf φ) ε)
    refine ⟨Ox, Oy, hopen U fsU (fun φ => val x.1 U hx φ), hopen V fsV (fun ψ => val y.1 V hy ψ), ?_, ?_, ?_⟩
    · exact ⟨hx, fun φ _ => by rw [sub_self, norm_zero]; exact hε⟩
    · exact ⟨hy, fun ψ _ => by rw [sub_self, norm_zero]; exact hε⟩
    · rw [Set.disjoint_left]
      rintro P ⟨hPU, hPU'⟩ ⟨hPV, hPV'⟩
      exact hsep P hPU hPV hPU' hPV'

  have hopenmap : IsOpenMap (fun t : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) => e.symm t) :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.symm) hē).isOpenMap

  set W : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) :=
    (fun t : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) => e.symm t) '' ((QuotientAddGroup.mk : (Fin g → ℂ) → ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) '' Metric.ball v₀ r) with hW
  have hWopen : IsOpen W := hopenmap _ (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball)
  have hx0W : π v₀ ∈ W := ⟨(v₀ : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)), ⟨v₀, Metric.mem_ball_self hr, rfl⟩, rfl⟩

  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (t := τ) (s := 𝒮) rfl
  obtain ⟨Wb, ⟨Fam, ⟨hFfin, hFsub⟩, rfl⟩, hx0, hWb⟩ := hbasis.exists_subset_of_mem_open hx0W hWopen
  haveI : Fintype ↑Fam := hFfin.fintype
  have hdata : ∀ S : ↑Fam, ∃ (U : G.Opens) (φ : Γ(G, U)) (c : ℂ) (ε : ℝ),
      (S.1 : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)) = {P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f | ∃ h : ⊤ ≤ P.1 ⁻¹ᵁ U, ‖val P.1 U h φ - c‖ < ε} := fun S => hFsub S.2
  choose Uo φo co εo hSo using hdata

  have hx0S : ∀ S : ↑Fam, ∃ h : ⊤ ≤ (π v₀).1 ⁻¹ᵁ Uo S, ‖val (π v₀).1 (Uo S) h (φo S) - co S‖ < εo S := by
    intro S
    have : π v₀ ∈ (S.1 : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)) := hx0 S.1 S.2
    rw [hSo S] at this
    exact this

  set U : G.Opens := Finset.univ.inf Uo with hU
  have hUle : ∀ S : ↑Fam, U ≤ Uo S := fun S => Finset.inf_le (Finset.mem_univ S)
  have hmemU : ∀ (q : Spec (CommRingCat.of ℂ) ⟶ G), (∀ S : ↑Fam, ⊤ ≤ q ⁻¹ᵁ Uo S) → ⊤ ≤ q ⁻¹ᵁ U := by
    intro q hq
    rw [top_le_preimage_iff]
    show q.base (IsLocalRing.closedPoint ℂ) ∈ ((Finset.univ.inf Uo : G.Opens) : Set G)
    rw [TopologicalSpace.Opens.coe_finset_inf, Finset.inf_set_eq_iInter]
    simp only [Set.mem_iInter, Function.comp_apply]
    intro S _
    exact (top_le_preimage_iff q (Uo S)).1 (hq S)
  have h₀ : ⊤ ≤ (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U := hmemU _ fun S => (hx0S S).1
  set res : (S : ↑Fam) → Γ(G, U) := fun S => G.presheaf.map (homOfLE (hUle S)).op (φo S) with hres
  set fs : Finset (Γ(G, U)) := Finset.univ.image res with hfs
  set δ : ↑Fam → ℝ := fun S => εo S - ‖val (π v₀).1 (Uo S) (hx0S S).1 (φo S) - co S‖ with hδ
  have hδpos : ∀ S, 0 < δ S := fun S => by have := (hx0S S).2; simp only [hδ]; linarith
  obtain ⟨ε, hεpos, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ S : ↑Fam, ε ≤ δ S := by
    by_cases hne : Nonempty ↑Fam
    · obtain ⟨S₀, hS₀⟩ := Finite.exists_min δ
      exact ⟨δ S₀, hδpos S₀, hS₀⟩
    · exact ⟨1, one_pos, fun S => (hne ⟨S⟩).elim⟩
  refine ⟨U, fs, ε, h₀, hεpos, ?_⟩
  intro P hP hclose

  have hPS : ∀ S : ↑Fam, P ∈ (S.1 : Set (SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f)) := by
    intro S
    rw [hSo S]
    have hPU : ⊤ ≤ P.1 ⁻¹ᵁ Uo S := by
      rw [top_le_preimage_iff]; exact hUle S ((top_le_preimage_iff _ _).1 hP)
    refine ⟨hPU, ?_⟩
    have h1' := hclose (res S) (Finset.mem_image_of_mem _ (Finset.mem_univ S))
    have h1 : ‖val P.1 U hP (G.presheaf.map (homOfLE (hUle S)).op (φo S)) -
        val (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 U h₀ (G.presheaf.map (homOfLE (hUle S)).op (φo S))‖ < ε := h1'
    rw [val_map P.1 (hUle S) hP hPU, val_map _ (hUle S) h₀ (hx0S S).1] at h1
    have h2 := hεle S
    simp only [hδ] at h2
    calc ‖val P.1 (Uo S) hPU (φo S) - co S‖
        ≤ ‖val P.1 (Uo S) hPU (φo S) - val (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 (Uo S) (hx0S S).1 (φo S)‖ +
          ‖val (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 (Uo S) (hx0S S).1 (φo S) - co S‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < εo S := by linarith
  have hPW : P ∈ W := hWb (Set.mem_sInter.2 fun S hS => hPS ⟨S, hS⟩)
  obtain ⟨t, ⟨w, hw, rfl⟩, hPt⟩ := hPW
  exact ⟨w, hw, by rw [← hPt, Equiv.apply_symm_apply]⟩
end S_AlgebraicGeometry_exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM Topology

theorem AlgebraicGeometry.exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f] {g : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
    (hL1 : ∃ b₀ : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ), Λ = Submodule.span ℤ (Set.range b₀))
    (hAN : ∀ (U : G.Opens) (φ : Γ(G, U)),
      IsOpen {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
      ∃ F : (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} ∧
        ∀ (v : Fin g → ℂ) (h : ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
          F v = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((((e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h) φ))) :
    ∀ (v₀ : Fin g → ℂ) (r : ℝ), 0 < r →
      ∃ (U : G.Opens) (fs : Finset (Γ(G, U))) (ε : ℝ) (h₀ : ⊤ ≤ (e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U), 0 < ε ∧
        ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hP : ⊤ ≤ P.1 ⁻¹ᵁ U),
          (∀ φ ∈ fs, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.1.appLE U ⊤ hP) φ) -
              (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (((e.symm (v₀ : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1.appLE U ⊤ h₀) φ)‖ < ε) →
          ∃ w ∈ Metric.ball v₀ r, e P = (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated.solution
end
