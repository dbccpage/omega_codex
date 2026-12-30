import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
section
variable (β : Blocks n) {m : Fin β.r → ℕ} (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i))
theorem refine : ∃ (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r),
    (∀ i a, o (γ.blk (e i a).1) = ⟨i, (β' i).blk a⟩) ∧
    ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val := by
  let L : LinearOrder (Σ i, Fin (β' i).r) := LinearOrder.lift' (fun k => toLex (k.1, k.2.val)) (by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj (toLex.injective h)
    exact congrArg (Sigma.mk i) (Fin.ext h))
  obtain ⟨o, ho⟩ : ∃ o : Fin (Fintype.card (Σ i, Fin (β' i).r)) ≃ Σ i, Fin (β' i).r,
      ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val := by
    let o := monoEquivOfFin (Σ i, Fin (β' i).r) rfl
    exact ⟨o.toEquiv, fun k k' => (@OrderIso.lt_iff_lt _ _ _ L.toPartialOrder.toPreorder o k k').symm.trans (Prod.Lex.toLex_lt_toLex (x := ((o k).1, (o k).2.val)) (y := ((o k').1, (o k').2.val)))⟩
  let c : Fin n → Σ i, Fin (β' i).r := fun a => ⟨β.blk a, (β' _).blk ((e _).symm ⟨a, rfl⟩)⟩
  have hc : ∀ i (b : β.B i), c b.1 = ⟨i, (β' i).blk ((e i).symm b)⟩ := by rintro _ ⟨b, rfl⟩; rfl
  refine ⟨⟨_, fun a => o.symm (c a), fun a b h => not_lt.1 fun h' => ?_, fun k => ?_⟩, o, fun i a => ?_, ho⟩
  · rw [ho, o.apply_symm_apply, o.apply_symm_apply] at h'
    rcases h' with h' | ⟨h1, h2⟩
    · exact (β.mono h).not_gt h'
    · rw [hc _ ⟨a, (show β.blk b = β.blk a from h1).symm⟩] at h2
      exact ((β' _).mono ((e _).symm.monotone (show (⟨a, _⟩ : β.B _) ≤ ⟨b, rfl⟩ from h))).not_gt h2
  · obtain ⟨a, ha⟩ := (β' _).surj (o k).2
    exact ⟨(e _ a).1, by simp [hc, ha]⟩
  · simp [hc]
variable {β e β'} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  (h1 : ∀ i a, o (γ.blk (e i a).1) = ⟨i, (β' i).blk a⟩)
  (h2 : ∀ k k', k < k' ↔ (o k).1 < (o k').1 ∨ (o k).1 = (o k').1 ∧ (o k).2.val < (o k').2.val)
omit h1 h2 in
theorem ex_e (e : ∀ i, Fin (m i) ≃o β.B i) (a : Fin n) : ∃ i b, a = (e i b).1 := ⟨_, (e _).symm ⟨a, rfl⟩, by simp⟩
include h1
theorem card_split (k) (r : Fin β.r → Prop) (r' : ℕ → Prop) (s : Fin n → Prop) [DecidablePred r] [DecidablePred r']
    [DecidablePred s] (hr : ¬ r (o k).1)
    (h : ∀ a, s a ↔ r (o (γ.blk a)).1 ∨ (o k).1 = (o (γ.blk a)).1 ∧ r' (o (γ.blk a)).2) :
    (Finset.univ.filter s).card = (Finset.univ.filter fun a => r (β.blk a)).card +
      (Finset.univ.filter fun a => r' ((β' (o k).1).blk a)).card := by
  rw [← Finset.card_image_of_injective (f := fun a => (e (o k).1 a).1) (Finset.univ.filter fun a => r' ((β' (o k).1).blk a))
    (Subtype.val_injective.comp (e _).injective), ← Finset.card_union_of_disjoint]
  · congr 1; ext a
    obtain ⟨i, b, rfl⟩ := ex_e e a
    have h3 : (o (γ.blk (e i b).1)).2.val = (β' i).blk b := congrArg (fun k => k.2.val) (h1 i b)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, h, h3]
    simp only [h1, (e i b).2]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨rfl, h⟩; exact ⟨b, h, rfl⟩
    · rintro ⟨a, h, h'⟩
      obtain rfl : (o k).1 = i := by rw [← (e i b).2, ← h', (e _ a).2]
      obtain rfl := (e _).injective (Subtype.ext h')
      exact ⟨rfl, h⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
    exact hr (by simpa [(e _ b).2] using ha)
theorem ex_f (k) : ∃ f : γ.B k ≃ (β' (o k).1).B (o k).2, ∀ a, (e _ (f a).1).1 = a.1 := by
  let g : (β' (o k).1).B (o k).2 → γ.B k := fun a => ⟨(e _ a.1).1, o.injective (by rw [h1, a.2])⟩
  have : Function.Bijective g := ⟨fun a b h => Subtype.ext ((e _).injective (Subtype.ext (congrArg (·.1) h))), by
    rintro ⟨a, ha⟩
    obtain ⟨i, b, rfl⟩ := ex_e e a
    have := h1 i b
    rw [ha] at this
    obtain rfl : (o k).1 = i := congrArg (·.1) this
    exact ⟨⟨b, (eq_of_heq (Sigma.mk.inj this).2).symm⟩, rfl⟩⟩
  exact ⟨(Equiv.ofBijective g this).symm, fun a => congrArg (·.1) ((Equiv.ofBijective g this).apply_symm_apply a)⟩
include h2
theorem rho_split (k) : γ.rho k = β.rho (o k).1 + (β' _).rho (o k).2 := by
  unfold Blocks.rho
  rw [card_split h1 k ((o k).1 < ·) ((o k).2.val < ·) (fun a => k < γ.blk a) (lt_irrefl _) fun a => h2 _ _,
    card_split h1 k (· < (o k).1) (· < (o k).2.val) (fun a => γ.blk a < k) (lt_irrefl _) fun a => by rw [h2, eq_comm]]
  simp only [Fin.lt_def]; push_cast; ring
end
theorem mem_reidx {γ : Blocks n} {J : Fin γ.r → Type} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    (f : ∀ k, γ.B k ≃ J k) (τ : ∀ k, Rp (GLv (J k) v)) {φ : GLv (Fin n) v → ⨂[ℂ] k, (τ k).Y} (h : FSmooth φ)
    (h' : ∀ l p g, γ.HasLeviComponent l p → φ (p * g) = map (fun k => (‖(l k).val.det‖ : ℂ) ^ γ.rho k • (τ k).π (rx (f k) (l k))) (φ g)) :
    φ ∈ ParabolicInducedSpace γ (fun k => reidx (f k) (τ k)) 0 := mem_parabolicInducedSpace.2 ⟨h, fun l p g e => by
  rw [h' l p g e, map_smul']; simp only [Pi.zero_apply, zero_add]; rfl⟩
theorem stage {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good) {m : Fin β.r → ℕ}
    (e : ∀ i, Fin (m i) ≃o β.B i) (β' : ∀ i, Blocks (m i)) (σ : ∀ i j, Rp (GLv ((β' i).B j) v))
    (h : ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (e i).toEquiv (π i))) :
    ∃ (γ : Blocks n) (o : Fin γ.r ≃ Σ i, Fin (β' i).r) (f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2),
      EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ (fun k => reidx (f k) (σ _ _)) 0) := by
  obtain ⟨γ, o, h1, h2⟩ := refine β e β'
  choose f hf using ex_f h1
  choose q q0 hq using fun i => (emb_fr (good_reidx _ (hπ i))).1 (h i)
  obtain ⟨N, hN⟩ := nest (fun i j => (σ i j).Y) o
  let q' : ∀ i, (π i).Y →ₗ[ℂ] ⨂[ℂ] j, (σ i j).Y := q
  let Q := N.toLinearMap ∘ₗ map q'
  have Q0 : Q ≠ 0 := fun e => by
    choose y hy using fun i => not_forall.1 fun e => (show q' i ≠ 0 from q0 i) (LinearMap.ext e)
    exact tprod_ne (y := fun i => q' i (y i)) hy (by rw [← map_tprod]; simpa [Q] using LinearMap.congr_fun e (tprod ℂ y))
  refine ⟨γ, o, f, Q.compLeft _, fun φ hφ => mem_reidx f (fun k => σ (o k).1 (o k).2) ((mem_I.1 hφ).1.comp Q) fun l p g hp => ?_,
    fun φ hφ h0 => funext fun g => ?_, fun _ _ => rfl⟩
  · obtain ⟨M, hM⟩ := β.exists_hasLeviComponent (p := p) fun a b h => hp.1 a b (by
      obtain ⟨i, a, rfl⟩ := ex_e e a; obtain ⟨j, b, rfl⟩ := ex_e e b
      rw [h2, h1, h1]; left; rwa [(e i a).2, (e j b).2] at h)
    have ev : ∀ i a b, (rx (e i).toEquiv.symm (M i)).val a b = p.val (e i a).1 (e i b).1 := fun i a b =>
      (hM.2 i _ _).symm
    choose L hL using fun i => (β' i).exists_hasLeviComponent (p := rx (e i).toEquiv.symm (M i)) fun a b h =>
      (ev i a b).trans (hp.1 _ _ (by rw [h2, h1, h1]; exact .inr ⟨rfl, h⟩))
    have lk : ∀ k, rx (f k) (l k) = L (o k).1 (o k).2 := fun k => Units.ext (Matrix.ext fun a b => by
      rw [reindexGL_val₅, ← hp.2, ← hf, ← hf, ← (hL _).2, ev]; simp)
    have e1 : ∀ i, q' i ∘ₗ ((‖(M i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) • (π i).π (M i)) =
        map (fun j => (‖(L i j).val.det‖ : ℂ) ^ (β.rho i + (β' i).rho j) • (σ i j).π (L i j)) ∘ₗ q' i :=
        fun i => LinearMap.ext fun y => by
      have : q' i ((π i).π (rx (e i).toEquiv _) y) = act (β' i) (σ i) 0 (L i) (q' i y) := hq i _ _ y (hL i)
      rw [rx_rx_symm (e i).toEquiv] at this
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_smul', this, act,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, ← det_reindexGL₂ (e i).toEquiv.symm, (hL i).det, norm_prod,
        cpow_prod _ _ fun _ => norm_nonneg _, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; simp
    show Q (φ (p * g)) = PiTensorProduct.map _ (Q (φ g))
    rw [(mem_I.1 hφ).2 M p g hM, act, ← map_smul']
    show N ((map q' ∘ₗ map _) (φ g)) = _
    rw [← PiTensorProduct.map_comp]
    simp only [e1]
    rw [PiTensorProduct.map_comp]
    refine (hN _ _).trans ?_
    congr 2; funext k
    rw [← lk, det_reindexGL₂, ← rho_split h1 h2]
  · refine tensor_eq_zero_of_forall_map_eq_zero (fun i => (π i).π) (fun i => (hπ i).2) (fun i T hT => ?_) Q Q0 fun l => ?_
    · obtain ⟨c, hc⟩ := (LocalHarmonicAnalysis.Jac.glD v _).schur (hπ i).1 (hπ i).2 T fun g => LinearMap.ext (hT g)
      exact ⟨c, fun x => by simp [hc]⟩
    · have : Q (φ (β.levi l * g)) = 0 := congrFun h0 _
      rw [(mem_I.1 hφ).2 l _ g (Blocks.hasLeviComponent_levi l), act, LinearMap.smul_apply, map_smul] at this
      exact (smul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ e =>
        norm_det_ne_zero _ ((Complex.cpow_eq_zero_iff _ _).1 e).1)
end AutomorphicRepresentationsGL.Lc
