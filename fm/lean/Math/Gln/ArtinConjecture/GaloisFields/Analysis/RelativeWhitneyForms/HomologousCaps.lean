import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.HomotopyFormula
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.Leibniz
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGalois.GaussianPrismHomotopy (sk pr)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

theorem bdc_image_vact {c : ℝ} {D : ℕ} (g : GL (Fin N) K) {t : Fin D → X.Z}
    (h : X.Bdc c (Finset.univ.image t)) : X.Bdc c (Finset.univ.image fun a => X.vertexAction₂ g (t a)) := by
  obtain ⟨a, ha, v, hv, hlat, hlen⟩ := h
  refine ⟨iK K N g * a, fun z hz => ?_, g.val *ᵥ v, fun e => hv ?_, ArtinGaloisProofs.z4trunc.inLattice_global_mul_mulVec g hlat, fun y hy => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    show iK K N g • (t i).2 = _
    rw [ha _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)]
    rfl
  · have := congrArg (fun w => (g⁻¹ : GL (Fin N) K).val *ᵥ w) e
    simpa [Matrix.mulVec_mulVec] using this
  · have e : (((Finset.univ.image fun a => X.vertexAction₂ g (t a)).image Prod.fst : Finset X.H) : Set X.H) =
        ArtinGaloisProofs.HeckeTermCochains.hermitianActionLinearMap X g '' (((Finset.univ.image t).image Prod.fst : Finset X.H) : Set X.H) := by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      rfl
    rw [e, ← LinearMap.image_convexHull] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact (ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_act X g y' a v).trans_lt (hlen y' hy')

theorem vertexAction_inv_cancel₂ (g : GL (Fin N) K) (z : X.Z) : X.vertexAction₂ g⁻¹ (X.vertexAction₂ g z) = z := by
  refine Prod.ext ?_ ?_
  · show X.act g⁻¹ (X.act g z.1) = z.1
    rw [← ArtinGaloisProofs.StabilizerFiniteness.act_mul, inv_mul_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one]
  · show iK K N g⁻¹ • iK K N g • z.2 = z.2
    rw [map_inv, inv_smul_smul]

theorem bdc_image_vact_iff {c : ℝ} {D : ℕ} (g : GL (Fin N) K) (t : Fin D → X.Z) :
    X.Bdc c (Finset.univ.image fun a => X.vertexAction₂ g (t a)) ↔ X.Bdc c (Finset.univ.image t) :=
  ⟨fun h => by simpa only [vertexAction_inv_cancel₂] using bdc_image_vact g⁻¹ h, bdc_image_vact g⟩

theorem boundaryCondition_of_le {c c' : ℝ} (h : c ≤ c') {s : Finset X.Z} (hb : X.Bdc c s) : X.Bdc c' s := by
  obtain ⟨a, ha, v, hv, hlat, hlen⟩ := hb
  exact ⟨a, ha, v, hv, hlat, fun y hy => (hlen y hy).trans_le h⟩

theorem exists_boundaryCondition_mul_lt_one {c : ℝ} (hc : 0 < c) {s : Finset X.Z} (hs : ∀ z ∈ s, z.1 ∈ X.cone) (hb : X.Bdc c s) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ X.Bdc (θ * c) s := by
  obtain ⟨a, ha, v, hv, hlat, hlen⟩ := hb
  set C := convexHull ℝ (s.image Prod.fst : Set X.H) with hC
  have hCc : C ⊆ X.cone := convexHull_min (by
    intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy; exact hs z hz) (ArtinGaloisProofs.CapProductCycle.cone_convex X)
  rcases C.eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, le_rfl, zero_lt_one, a, ha, v, hv, hlat, fun y hy => by
      rw [hC] at h0; rw [h0] at hy; exact absurd hy (Set.notMem_empty y)⟩
  obtain ⟨y₀, hy₀, hmax⟩ := ((Finset.finite_toSet (s.image Prod.fst)).isCompact_convexHull ℝ).exists_isMaxOn hne
    ((ArtinGaloisProofs.ShortLatticeVectorLengths.contDiffOn_scaleFreeLength X (QuotientGroup.mk a) v).continuousOn.mono hCc)
  have h0 : 0 ≤ X.scaleFreeLength (y₀, QuotientGroup.mk a) v := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := (y₀, QuotientGroup.mk a)) (hCc hy₀) v
  set M := (X.scaleFreeLength (y₀, QuotientGroup.mk a) v + c) / 2 with hM
  have h1 := hlen y₀ hy₀
  refine ⟨M / c, div_nonneg (by linarith) hc.le, (div_lt_one hc).2 (by linarith), a, ha, v, hv, hlat, fun y hy => ?_⟩
  rw [div_mul_cancel₀ M hc.ne']
  exact lt_of_le_of_lt (hmax hy) (by linarith)

theorem exists_uniform_boundaryCondition_mul_lt_one {ι : Type} {c : ℝ} (hc : 0 < c) (P : Finset ι) (s : ι → Finset X.Z)
    (hs : ∀ i ∈ P, ∀ z ∈ s i, z.1 ∈ X.cone) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i ∈ P, X.Bdc c (s i) → X.Bdc (θ * c) (s i) := by
  induction P using Finset.induction with
  | empty => exact ⟨0, le_rfl, zero_lt_one, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i P hi ih =>
    obtain ⟨θ, h0, h1, h⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨η, g0, g1, g⟩ : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ (X.Bdc c (s i) → X.Bdc (η * c) (s i)) := by
      by_cases hb : X.Bdc c (s i)
      · obtain ⟨η, g0, g1, g⟩ := exists_boundaryCondition_mul_lt_one hc (hs i (Finset.mem_insert_self i P)) hb
        exact ⟨η, g0, g1, fun _ => g⟩
      · exact ⟨0, le_rfl, zero_lt_one, fun h => absurd h hb⟩
    refine ⟨max θ η, le_max_of_le_left h0, max_lt h1 g1, fun j hj hb => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact boundaryCondition_of_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le) (g hb)
    · exact boundaryCondition_of_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le) (h j hj hb)

theorem leib {H ι : Type} [Fintype ι] (u : ℕ → H) (p q : ℕ) (G : (Fin (q + 1) → H) → ι → ℂ) (B : (ℕ → H) → ι → ℂ)
    (hB : ∀ g g' : ℕ → H, (∀ k < p + 1, g k = g' k) → B g = B g')
    (hG : ∑ l ∈ Finset.range (q + 2), (-1 : ℂ) ^ l • G (fun b => u (p + sk l b.val)) = 0) :
    ∑ k ∈ Finset.range (p + 1 + (q + 1)), (-1 : ℂ) ^ k * (G (fun b => u (sk k (p + b.val))) ⬝ᵥ B (u ∘ sk k)) =
      G (fun b => u (p + 1 + b.val)) ⬝ᵥ ∑ j ∈ Finset.range (p + 1 + 1), (-1 : ℂ) ^ j • B (u ∘ sk j) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ _ (p + 1), dotProduct_add]
  congr 1
  · simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 3
    funext b
    have := Finset.mem_range.1 hk
    simp only [ArtinGalois.GaussianPrismHomotopy.sk]
    rw [if_neg (by omega)]
    congr 1
    omega
  · have hb : ∀ k, p + 1 ≤ k → B (u ∘ sk k) = B u := fun k hk => hB _ _ fun l hl => by
      simp only [Function.comp, ArtinGalois.GaussianPrismHomotopy.sk]
      rw [if_pos (by omega)]
    rw [hb (p + 1) le_rfl, Finset.sum_congr rfl fun x _ => by rw [hb (p + 1 + x) (by omega)]]
    rw [Finset.sum_range_succ'] at hG
    have e0 : G (fun b => u (p + sk 0 b.val)) = G (fun b => u (p + 1 + b.val)) := by
      congr 1; funext b; simp only [ArtinGalois.GaussianPrismHomotopy.sk]; rw [if_neg (by omega)]; congr 1; omega
    rw [pow_zero, one_smul, e0, add_eq_zero_iff_neg_eq] at hG
    rw [← hG, neg_dotProduct, sum_dotProduct]
    have e1 : ∀ x : ℕ, (fun b : Fin (q + 1) => u (sk (p + 1 + x) (p + b.val))) = fun b => u (p + sk (x + 1) b.val) := by
      intro x; funext b; simp only [ArtinGalois.GaussianPrismHomotopy.sk]; split_ifs <;> first | rfl | omega
    simp only [e1, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_add _ (p + 1) x, pow_succ _ x]
    ring

variable {ε t : ℝ} (D : Dat X ε t)

def Dat.fH {n p q d : ℕ} (hd : p + 1 + q = d) (c θ : ℝ) (G : X.VertexCochain q) (F : X.VertexCochain n) (s : Fin d → X.Z) : ℂ :=
  if (∀ i, (s i).1 ∈ X.cone) ∧ (∀ i j, (s i).2 = (s j).2) ∧
      (X.Bdc c (Finset.univ.image s) → X.Bdc (θ * c) (Finset.univ.image s)) then
    G (s ⟨0, by omega⟩).2.out (fun b => (s ⟨p + b.val, by have := b.isLt; omega⟩).1) ⬝ᵥ
      D.B F (s ⟨0, by omega⟩).2.out (fun k => if h : k < d then (s ⟨k, h⟩).1 else (s ⟨0, by omega⟩).1)
  else 0

theorem Dat.fH_vact_invariant {n p q d : ℕ} (hd : p + 1 + q = d) {c c' θ : ℝ} {G : X.VertexCochain q}
    (hG : ∀ (g : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N), ∀ u ∈ X.U, ∀ y : Fin (q + 1) → X.H, (∀ i, y i ∈ X.cone) →
      G (iK K N g * a * u) (fun i => X.act g (y i)) = X.ρ false g *ᵥ G a y)
    {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c' F) (g : GL (Fin N) K) (s : Fin d → X.Z) :
    D.fH hd c θ G F (fun a => X.vertexAction₂ g (s a)) = D.fH hd c θ G F s := by
  have hc : ((∀ i, (X.vertexAction₂ g (s i)).1 ∈ X.cone) ∧ (∀ i j, (X.vertexAction₂ g (s i)).2 = (X.vertexAction₂ g (s j)).2) ∧
      (X.Bdc c (Finset.univ.image fun a => X.vertexAction₂ g (s a)) → X.Bdc (θ * c) (Finset.univ.image fun a => X.vertexAction₂ g (s a)))) ↔
      ((∀ i, (s i).1 ∈ X.cone) ∧ (∀ i j, (s i).2 = (s j).2) ∧
      (X.Bdc c (Finset.univ.image s) → X.Bdc (θ * c) (Finset.univ.image s))) := by
    simp only [bdc_image_vact_iff]
    simp only [Setup.vertexAction₂, StabilizerFiniteness.act_cone_iff, smul_left_cancel_iff]
  unfold Dat.fH
  by_cases h : (∀ i, (s i).1 ∈ X.cone) ∧ (∀ i j, (s i).2 = (s j).2) ∧
      (X.Bdc c (Finset.univ.image s) → X.Bdc (θ * c) (Finset.univ.image s))
  · rw [if_pos h, if_pos (hc.2 h)]
    simp only [Setup.vertexAction₂]
    set q0 := (s ⟨0, by omega⟩).2 with hq0
    have e : iK K N g • q0 = QuotientGroup.mk (iK K N g * q0.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q0]
      rfl
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U (iK K N g * q0.out)
    rw [e, hu, hG g _ u u.2 _ fun i => h.1 _]
    have e2 : (fun k => if hk : k < d then X.act g (s ⟨k, hk⟩).1 else X.act g (s ⟨0, by omega⟩).1) =
        fun k => X.act g (if hk : k < d then (s ⟨k, hk⟩).1 else (s ⟨0, by omega⟩).1) := by
      funext k; split_ifs <;> rfl
    rw [e2, D.B_act hF g _ u.2 _ fun k _ => by split_ifs <;> exact h.1 _]
    exact (dotProduct_comm _ _).trans ((ArtinGaloisProofs.CapProductCycle.dot_rho X g _ _).trans (dotProduct_comm _ _))
  · rw [if_neg h, if_neg (fun hh => h (hc.1 hh))]

theorem Dat.fH_eq_zero_of_bdc (hS : X.Std) (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) {p q d n : ℕ} (hn : n ≤ d)
    (hd : p + 1 + q = d) {c θ : ℝ} (hc : 0 < c) (hθ : (1 + t) * (1 + ε) / (1 - ε) * θ ≤ 1) {G : X.VertexCochain q} {F : X.VertexCochain n}
    (hF : ArtinGalois.Z4CPO.RelCo X c F) (s : Fin d → X.Z) (hb : X.Bdc c (Finset.univ.image s)) :
    D.fH hd c θ G F s = 0 := by
  unfold Dat.fH
  split_ifs with h
  · obtain ⟨a, ha, v, hv, hlat, hlen⟩ := h.2.2 hb
    have e := ha _ (Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
    rw [← e] at hu
    have hl : Setup.InLat (s ⟨0, by omega⟩).2.out v := by rw [hu]; exact ArtinGaloisProofs.z4trunc.inLat_mul hS u.2 hlat
    rw [D.B_zero hS hε hε1 ht hc hθ hF _ _ (fun k _ => by split_ifs <;> exact h.1 _) hv hl fun y hy => ?_,
      dotProduct_zero]
    rw [QuotientGroup.out_eq', e]
    refine hlen y (convexHull_mono (Set.range_subset_iff.2 fun k => ?_) hy)
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [dif_pos (k.isLt.trans_le hn)]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · rfl

theorem cap_sum {n m : ℕ} (hm : n + m + 1 = Fintype.card X.ι) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (F : X.VertexCochain n) (G : X.VertexCochain m) : ((X.cap hm ch F).sum fun p v => G p.1 p.2 ⬝ᵥ v) =
      ∑ σ ∈ ch.support, (ch σ : ℂ) *
        (G (X.tag σ).out (fun b => (σ ⟨n + b.val, by have := b.isLt; omega⟩).1) ⬝ᵥ
          F (X.tag σ).out (fun a => (σ ⟨a.val, by have := a.isLt; omega⟩).1)) := by
  rw [Setup.cap, Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp only [dotProduct_add])]
  refine Finset.sum_congr rfl fun σ _ => ?_
  beta_reduce
  rw [Finsupp.sum_single_index (by simp), dotProduct_smul, smul_eq_mul]

theorem Dat.homEq (hS : X.Std) (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) {n q : ℕ}
    (hm : n + q + 1 = Fintype.card X.ι) {o : Fin (Fintype.card X.ι) ≃ X.ι} {c θ : ℝ} (hc : 0 < c)
    (hθ : (1 + t) * (1 + ε) / (1 - ε) * θ ≤ 1) {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hch : X.IsFund o c ch)
    (hgood : ∀ σ ∈ ch.support, ∀ k : Fin (Fintype.card X.ι - 1 + 1), ∀ e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1,
      X.Bdc c (Finset.univ.image fun a => σ (e ▸ k.succAbove a)) →
        X.Bdc (θ * c) (Finset.univ.image fun a => σ (e ▸ k.succAbove a)))
    {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) :
    ArtinGalois.Z4CPO.HomEq X (X.cap hm ch (X.straightSimplexDeRhamMap (D.eta F))) (X.cap hm ch F) := by
  intro G hG hGc
  obtain ⟨hsupp, hcyc, -⟩ := hch
  rw [cap_sum, cap_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, ← dotProduct_sub]
  let u : (Fin (Fintype.card X.ι) → X.Z) → ℕ → X.H := fun σ j =>
    if h : j < Fintype.card X.ι then (σ ⟨j, h⟩).1 else (σ ⟨0, by omega⟩).1
  have hu : ∀ σ (j : Fin (Fintype.card X.ι)), (σ j).1 = u σ j.val := fun σ j => by
    simp only [u]; rw [dif_pos j.isLt]
  have huc : ∀ σ ∈ ch.support, ∀ j, u σ j ∈ X.cone := fun σ hσ j => by
    simp only [u]; split_ifs <;> exact (hsupp σ hσ).1 _
  have hdif : ∀ σ ∈ ch.support, X.straightSimplexDeRhamMap (D.eta F) (X.tag σ).out (fun a => u σ a.val) - F (X.tag σ).out (fun a => u σ a.val) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • D.B F (X.tag σ).out (u σ ∘ sk k) := fun σ hσ =>
    D.homotopy hF _ (u σ) fun k _ => huc σ hσ k
  simp only [hu]
  rw [Finset.sum_congr rfl fun σ hσ => by rw [hdif σ hσ]]
  cases n with
  | zero => simp [Dat.B]
  | succ p =>
    have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
    have hd : p + 1 + q = Fintype.card X.ι - 1 := by omega
    have hf := ArtinGaloisProofs.CapProductCycle.int_to_complex (ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
      (fun x => ch x.1 * (-1) ^ x.2.val) (fun x a => x.1 (e ▸ x.2.succAbove a)) (D.fH hd c θ G F)
      fun φ hφ => by
        refine Eq.trans ?_ (hcyc e (fun s => φ (D.fH hd c θ G F s))
          (fun g s => by rw [D.fH_vact_invariant hd hG hF]) fun s hs => by
            rw [D.fH_eq_zero_of_bdc hS hε hε1 ht (by omega) hd hc hθ hF s hs, hφ])
        rw [Finset.sum_product]
        simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_product] at hf
    refine Eq.trans (Finset.sum_congr rfl fun σ hσ => ?_) hf
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    set a := (X.tag σ).out with ha
    have hcast : ∀ x : Fin (Fintype.card X.ι - 1 + 1), (e ▸ x : Fin (Fintype.card X.ι)).val = x.val := by
      clear * -
      intro x
      revert x
      generalize Fintype.card X.ι - 1 + 1 = b at e ⊢
      subst e
      exact fun x => rfl
    have hface : ∀ k : Fin (Fintype.card X.ι - 1 + 1), D.fH hd c θ G F (fun i => σ (e ▸ k.succAbove i)) =
        G a (fun b => u σ (sk k.val (p + b.val))) ⬝ᵥ D.B F a (u σ ∘ sk k.val) := fun k => by
      obtain ⟨hcσ, htag⟩ := hsupp σ hσ
      rw [Dat.fH, if_pos ⟨fun i => hcσ _, fun i j => htag _ _, hgood σ hσ k e⟩]
      have ht0 : (σ (e ▸ k.succAbove ⟨0, by omega⟩)).2 = X.tag σ := by
        rw [Setup.tag, dif_pos (by omega)]
        exact htag _ _
      simp only [ht0, hu, hcast, sk_val, ← ha]
      congr 1
      refine D.B_congr F a fun l hl => ?_
      rw [dif_pos (by omega)]
      rfl
    simp only [hface]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => (-1 : ℂ) ^ k * (G a (fun b => u σ (sk k (p + b.val))) ⬝ᵥ D.B F a (u σ ∘ sk k))),
      show Fintype.card X.ι - 1 + 1 = p + 1 + (q + 1) by omega]
    refine (leib (u σ) p q (G a) (D.B F a) (fun g g' h => D.B_congr F a h) ?_).symm
    rw [Finset.sum_range (fun l => (-1 : ℂ) ^ l • G a (fun b => u σ (p + sk l b.val)))]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (hGc a (fun l => u σ (p + l.val)) fun l => huc σ hσ _)
    simp only [Function.comp_def, sk_val]

end ArtinGaloisProofs.RelativeWhitneyForms
