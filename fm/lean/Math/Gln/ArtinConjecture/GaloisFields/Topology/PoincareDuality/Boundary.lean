import Gln.ArtinConjecture.GaloisFields.Topology.PoincareDuality.PointCount
set_option autoImplicit false
open NumberField Matrix MeasureTheory ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma seq_cone {d : ℕ} {σ : Fin d → X.Z} (hσ : ∀ i, (σ i).1 ∈ X.cone) : ∀ i < d, seq X σ i ∈ X.cone :=
  fun i hi => by rw [seq, dif_pos hi]; exact hσ _

lemma moved_cone {d : ℕ} (g : GL (Fin N) K) {σ : Fin d → X.Z} (hσ : ∀ i, (σ i).1 ∈ X.cone) :
    ∀ i < d, moved X g σ i ∈ X.cone := fun i hi => ArtinGaloisProofs.z6quo.act_cone X _ (seq_cone X hσ i hi)

def Supp (C : Set X.H) (d : ℕ) (f : (ℕ → X.H) → ℂ) : Prop :=
  ∀ u : ℕ → X.H, (∀ i < d, u i ∈ X.cone) → f u ≠ 0 → Meets X C d u

variable {d : ℕ}

lemma finite_support_moved_term (hS : X.Std) {C : Set X.H} (hC : IsCompact C) (hC' : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {σ : Fin d → X.Z}
    (hσ : ∀ i, (σ i).1 ∈ X.cone) {f : (ℕ → X.H) → ℂ} (hf : Supp X C d f) :
    (Function.support fun g : GL (Fin N) K => if iK K N g • q = X.tag σ then f (moved X g σ) else 0).Finite := by
  refine (meets_fin X hS hC hC' q (X.tag σ) (seq X σ) (seq_cone X hσ)).subset fun g hg => ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
  exact ⟨hg.1, hf _ (moved_cone X g hσ) hg.2⟩

lemma finsum_lin {α β : Type} (s : Finset α) (c : α → ℂ) (h : α → β → ℂ) (hf : ∀ a ∈ s, (Function.support (h a)).Finite) :
    ∑ᶠ g, ∑ a ∈ s, c a * h a g = ∑ a ∈ s, c a * ∑ᶠ g, h a g := by
  rw [finsum_sum_comm s (fun g a => c a * h a g) fun a ha => (hf a ha).subset fun g hg e => hg (show c a * h a g = 0 by rw [e, mul_zero])]
  exact Finset.sum_congr rfl fun a ha => (mul_finsum' _ _ (hf a ha)).symm

variable {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ}

lemma TS_finset_sum (hS : X.Std) (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone) {C : Set X.H} (hC : IsCompact C)
    (hC' : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {α : Type} (s : Finset α) (c : α → ℂ) (f : α → (ℕ → X.H) → ℂ)
    (hf : ∀ a ∈ s, Supp X C (Fintype.card X.ι) (f a)) :
    ChainValueAtComponent X ch q (fun u => ∑ a ∈ s, c a * f a u) = ∑ a ∈ s, c a * ChainValueAtComponent X ch q (f a) := by
  simp only [ChainValueAtComponent, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hfin := fun a (ha : a ∈ s) => finite_support_moved_term X hS hC hC' q (hch σ hσ) (hf a ha)
  have e : (fun g : GL (Fin N) K => if iK K N g • q = X.tag σ then ∑ a ∈ s, c a * f a (moved X g σ) else 0) =
      fun g => ∑ a ∈ s, c a * (if iK K N g • q = X.tag σ then f a (moved X g σ) else 0) := by
    funext g; split_ifs <;> simp
  rw [e, finsum_lin s c _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  ring

lemma TS_smul_eq_TS_act (g₀ : GL (Fin N) K) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (f : (ℕ → X.H) → ℂ) :
    ChainValueAtComponent X ch (iK K N g₀ • q) f = ChainValueAtComponent X ch q fun u => f fun i => X.act g₀ (u i) := by
  simp only [ChainValueAtComponent]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  symm
  rw [← finsum_comp_equiv (Equiv.mulRight g₀)]
  refine finsum_congr fun g => ?_
  have e : (fun i => X.act g₀ (moved X (g * g₀) σ i)) = moved X g σ := by
    funext i
    simp only [moved, _root_.mul_inv_rev, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel_left]
  simp only [Equiv.coe_mulRight, map_mul, mul_smul, e]

lemma TS_congr_on_cone (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (hch : ∀ σ ∈ ch.support, ∀ i, (σ i).1 ∈ X.cone) {f f' : (ℕ → X.H) → ℂ}
    (h : ∀ u : ℕ → X.H, (∀ i < Fintype.card X.ι, u i ∈ X.cone) → f u = f' u) : ChainValueAtComponent X ch q f = ChainValueAtComponent X ch q f' := by
  simp only [ChainValueAtComponent]
  refine Finset.sum_congr rfl fun σ hσ => congrArg (_ * ·) (finsum_congr fun g => ?_)
  rw [h _ (moved_cone X g (hch σ hσ))]

theorem TS_alternating_face_sum_eq_zero (hS : X.Std) {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ} (hch : X.IsFund o c ch) {C : Set X.H}
    (hC : IsCompact C) (hC' : C ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (hc : ∀ x ∈ C, ¬ X.Short c (x, q))
    (hd : 2 ≤ Fintype.card X.ι) (φ : (ℕ → X.H) → ℂ)
    (hloc : ∀ u v : ℕ → X.H, (∀ i < Fintype.card X.ι - 1, u i = v i) → φ u = φ v)
    (hφ : Supp X C (Fintype.card X.ι - 1) φ) :
    ChainValueAtComponent X ch q (fun u => ∑ k ∈ Finset.range (Fintype.card X.ι), (-1 : ℂ) ^ k * φ fun i => u (ArtinGaloisProofs.CapProductCycle.sk k i)) = 0 := by
  obtain ⟨hsupp, hcyc, -⟩ := hch
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := by omega
  let W : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ := fun t =>
    if (∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2 then
      ∑ᶠ g : GL (Fin N) K, if iK K N g • q = X.tag t then φ (moved X g t) else 0 else 0
  have hinv : ∀ g t, W (fun a => X.vertexAction₂ g (t a)) = W t := fun g t => by
    have hcnd : ((∀ i, (X.vertexAction₂ g (t i)).1 ∈ X.cone) ∧ ∀ i j, (X.vertexAction₂ g (t i)).2 = (X.vertexAction₂ g (t j)).2) ↔
        ((∀ i, (t i).1 ∈ X.cone) ∧ ∀ i j, (t i).2 = (t j).2) := by
      simp only [Setup.vertexAction₂, ArtinGaloisProofs.z6quo.act_cone_iff, smul_left_cancel_iff]
    simp only [W, hcnd]
    split_ifs with h
    swap; · rfl
    rw [← finsum_comp_equiv (Equiv.mulLeft g)]
    refine finsum_congr fun g' => ?_
    have ht : X.tag (fun a => X.vertexAction₂ g (t a)) = iK K N g • X.tag t := by
      simp only [Setup.tag, dif_pos (show 0 < Fintype.card X.ι - 1 by omega)]; rfl
    have hm : φ (moved X (g * g') fun a => X.vertexAction₂ g (t a)) = φ (moved X g' t) := hloc _ _ fun i hi => by
      simp only [moved, seq, dif_pos hi, _root_.mul_inv_rev, Setup.vertexAction₂, ← ArtinGaloisProofs.z6quo.act_mul, inv_mul_cancel_right]
    simp only [Equiv.coe_mulLeft, map_mul, mul_smul, ht, smul_left_cancel_iff, hm]
  have hbdc : ∀ t, X.Bdc c (Finset.univ.image t) → W t = 0 := by
    rintro t ⟨a, ha, v, hv, hva, hsm⟩
    simp only [W]
    split_ifs with h
    swap; · rfl
    refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
    split_ifs with hg
    swap; · rfl
    by_contra hne
    obtain ⟨w, hw, hns⟩ := meets_not_short X hC' hc (moved_cone X g h.1) (hφ _ (moved_cone X g h.1) hne)
    have htag : X.tag t = QuotientGroup.mk a := by
      rw [Setup.tag, dif_pos (show 0 < Fintype.card X.ι - 1 by omega)]
      exact ha _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    refine hns ((short_T_iff X hS c g (w, q)).1 ?_)
    show X.Short c (X.act g w, iK K N g • q)
    rw [hg, htag]
    refine ⟨v, hv, ?_, hsm _ ?_⟩
    · show Setup.InLat (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out v
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
      rw [hu]
      exact ArtinGaloisProofs.z4trunc.inLat_mul hS u.2 hva
    · have h1 : X.act g w ∈ (ArtinGaloisProofs.OrientationInvariance.conjugationActionLinearMap X g) '' convexHull ℝ
          (Set.range fun l : Fin (Fintype.card X.ι - 1) => moved X g t l) := ⟨w, hw, rfl⟩
      rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
      refine convexHull_mono ?_ h1
      rintro _ ⟨l, rfl⟩
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      refine ⟨l, ?_⟩
      show (t l).1 = X.act g (moved X g t l)
      simp only [moved, seq, dif_pos l.isLt, ← ArtinGaloisProofs.z6quo.act_mul, mul_inv_cancel, ArtinGaloisProofs.z6quo.act_one]
  have hf := ArtinGaloisProofs.CapProductCycle.int_to_complex (ch.support ×ˢ (Finset.univ : Finset (Fin (Fintype.card X.ι - 1 + 1))))
    (fun p => ch p.1 * (-1) ^ p.2.val) (fun p a => p.1 (e ▸ p.2.succAbove a)) W
    fun ψ hψ => by
      refine Eq.trans ?_ (hcyc e (fun t => ψ (W t)) (fun g t => by rw [hinv]) fun t ht => by rw [hbdc t ht, hψ])
      rw [Finset.sum_product]
      simp only [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_product] at hf
  refine Eq.trans ?_ hf
  simp only [ChainValueAtComponent]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  obtain ⟨hcσ, htag⟩ := hsupp σ hσ
  have hcast : ∀ x : Fin (Fintype.card X.ι - 1 + 1), (e ▸ x : Fin (Fintype.card X.ι)).val = x.val := by
    clear * -
    intro x
    revert x
    generalize Fintype.card X.ι - 1 + 1 = b at e ⊢
    subst e
    exact fun x => rfl
  let face : Fin (Fintype.card X.ι - 1 + 1) → Fin (Fintype.card X.ι - 1) → X.Z := fun k a => σ (e ▸ k.succAbove a)
  have hface : ∀ k, W (face k) = ∑ᶠ g : GL (Fin N) K,
      if iK K N g • q = X.tag σ then φ (fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i)) else 0 := fun k => by
    simp only [W, if_pos (show (∀ i, (face k i).1 ∈ X.cone) ∧ ∀ i j, (face k i).2 = (face k j).2 from
      ⟨fun i => hcσ _, fun i j => htag _ _⟩)]
    refine finsum_congr fun g => ?_
    have ht : X.tag (face k) = X.tag σ := by
      rw [Setup.tag, Setup.tag, dif_pos (show 0 < Fintype.card X.ι - 1 by omega),
        dif_pos (show 0 < Fintype.card X.ι by omega)]
      exact htag _ _
    have hm : φ (moved X g (face k)) = φ (fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i)) := hloc _ _ fun i hi => by
      have h2 : ArtinGaloisProofs.CapProductCycle.sk k.val i < Fintype.card X.ι := by
        simp only [ArtinGaloisProofs.CapProductCycle.sk]; split_ifs <;> omega
      simp only [moved, seq, dif_pos hi, dif_pos h2, face]
      congr 2
      apply congrArg σ
      ext
      rw [hcast, ArtinGaloisProofs.CapProductCycle.sk_val]
    rw [ht, hm]
  have hfin : ∀ k : Fin (Fintype.card X.ι - 1 + 1), (Function.support fun g : GL (Fin N) K =>
      if iK K N g • q = X.tag σ then φ (fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i)) else 0).Finite := fun k => by
    have hck : ∀ i < Fintype.card X.ι - 1, seq X σ (ArtinGaloisProofs.CapProductCycle.sk k i) ∈ X.cone := fun i hi =>
      seq_cone X hcσ _ (by simp only [ArtinGaloisProofs.CapProductCycle.sk]; split_ifs <;> omega)
    refine (meets_fin X hS hC hC' q (X.tag σ) (fun i => seq X σ (ArtinGaloisProofs.CapProductCycle.sk k i)) hck).subset fun g hg => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall, exists_prop] at hg
    exact ⟨hg.1, hφ _ (fun i hi => ArtinGaloisProofs.z6quo.act_cone X _ (hck i hi)) hg.2⟩
  have hsum : (fun g : GL (Fin N) K => if iK K N g • q = X.tag σ then
      ∑ k ∈ Finset.range (Fintype.card X.ι), (-1 : ℂ) ^ k * φ fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i) else 0) =
      fun g => ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ k.val *
        (if iK K N g • q = X.tag σ then φ (fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i)) else 0) := by
    funext g
    split_ifs
    · rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * φ fun i => moved X g σ (ArtinGaloisProofs.CapProductCycle.sk k i)), ← e]
    · simp
  rw [hsum, finsum_lin _ (fun k : Fin (Fintype.card X.ι - 1 + 1) => (-1 : ℂ) ^ k.val) _ fun k _ => hfin k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hface k]
  push_cast
  ring

end ArtinGaloisProofs.IntersectionSignPoincareDuality
