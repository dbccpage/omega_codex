import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.ExteriorPowerDiagonal
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.MinimalSumInequality

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_b11
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem hasHodgeTate_congr₂ {H : Subgroup (Γ p)} {n : ℕ} {ρ : LRep p n} {γ γ' : Γ p} {M : Multiset ℤ}
    (e : ∀ i, HodgeTateSpace H ρ γ i = HodgeTateSpace H ρ γ' i) (h : HasHT H ρ γ' M) : HasHT H ρ γ M := fun i => by
  rw [e]; exact h i

theorem single_uniq {H : Subgroup (Γ p)} {ρ : LRep p 1} {γ : Γ p} {x y : ℤ} (hx : HasHT H ρ γ {x})
    (hy : HasHT H ρ γ {y}) : x = y := by
  have h := (hx x).trans (hy x).symm
  rw [Multiset.count_singleton_self, Multiset.count_singleton] at h
  split_ifs at h with hxy
  exact hxy

theorem hodgeTateSpace_eq_of_restrict_eq (K : PadicCoeffField p) {n : ℕ} (ρ : LRep p n) {γ γ' : Γ p}
    (e : γ.toAlgHom.comp K.val = γ'.toAlgHom.comp K.val) (i : ℤ) :
    HodgeTateSpace K.fixingSubgroup ρ γ i = HodgeTateSpace K.fixingSubgroup ρ γ' i := by
  have hg : γ'⁻¹ * γ ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := congrArg (fun f => f ⟨x, hx⟩) e
    simp only [AlgHom.comp_apply, IntermediateField.val_mk] at this
    rw [AlgEquiv.mul_apply, show γ x = γ' x from this]
    show (γ'⁻¹ * γ') x = x
    rw [inv_mul_cancel]; rfl
  have := (local_admissibility_laws p).dep n K.fixingSubgroup ρ γ' _ hg
  rw [mul_inv_cancel_left] at this
  rw [this]

theorem eq_zero_of_isNilpotent_fin_one₄ {N : Matrix (Fin 1) (Fin 1) (Qp p)} (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  have : N 0 0 ^ k = 0 := by rw [← fin_one_matrix_pow_apply₂, hk]; rfl
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  first | exact pow_eq_zero this | exact eq_zero_of_pow_eq_zero this

open Classical in
theorem main : ArtinGalois.Data.B1_1 := by
  intro p _ n κ H χ U wt hκ hH hC hT hU hw i hi hin
  set u : Fin n → Γ p → (Qp p)ˣ := fun a => uv (χ a) with hu
  have hχ : ∀ a, χ a = ch (u a) := fun a => (ch_uv_eq_self (χ a)).symm
  have hC' : ∀ a, ∃ H' : Subgroup (Γ p), H' ≤ H ∧ IsOpen (H' : Set (Γ p)) ∧ Crys H' (ch (u a)) := fun a => by
    rw [← hχ a]
    rcases hC a with h | ⟨H', h1, h2, h3⟩
    · exact ⟨H, le_rfl, hH, h⟩
    · exact ⟨H', h1, h2, h3⟩
  choose H' hH'le hH'o hH'c using hC'
  have hT' : ∀ a γ, HasHT H (ch (u a)) γ {-(wt a γ)} := fun a γ => by rw [← hχ a]; exact hT a γ
  have hrep : ∀ a, IsRepL H (ch (u a)) := fun a => rep_of_HT hH (hH'le a) (hH'c a).1 (hT' a 1)
  set H₀ : Subgroup (Γ p) := H ⊓ ⨅ a, H' a with hH₀def
  have hH₀o : IsOpen (H₀ : Set (Γ p)) := by
    rw [hH₀def, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hH.inter (isOpen_iInter_of_finite fun a => hH'o a)
  have hH₀le : H₀ ≤ H := inf_le_left
  have hH₀a : ∀ a, H₀ ≤ H' a := fun a g hg => (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).2) a
  have hc0 : ∀ a, Crys H₀ (ch (u a)) := fun a =>
    ((local_admissibility_laws p).res 1 (H' a) H₀ (ch (u a)) (ch (u a)) 1 1 hH₀o (fun g hg => by simpa using hH₀a a hg) (fun g _ => by simp)).1 (hH'c a)
  have hT0 : ∀ a γ, HasHT H₀ (ch (u a)) γ {-(wt a γ)} := fun a γ => by
    have r := ((local_admissibility_laws p).res 1 H H₀ (ch (u a)) (ch (u a)) 1 1 hH₀o (fun g hg => by simpa using hH₀le hg) (fun g _ => by simp)).2.2.2.1
      ⟨hrep a, fun γ => ⟨_, rfl, hT' a γ⟩⟩
    exact (r.2 γ _).1 (by simpa using hT' a γ)
  obtain ⟨K, hKfd, hK⟩ := (PadicHodge.trans p).fixed H₀ hH₀o
  have hps := fun S => psi_props (κ * i * (n - i) / 2) hH hH₀o u (fun a γ => -(wt a γ)) hrep hc0 hT0 S
  set S : Fin (Fintype.card {I : Finset (Fin n) // I.card = i}) → Finset (Fin n) :=
    fun k => ((Fintype.equivFin {I : Finset (Fin n) // I.card = i}).symm k).1 with hSdef
  set ψ' : Fin (Fintype.card {I : Finset (Fin n) // I.card = i}) → Γ p → (Qp p)ˣ :=
    fun k => psi (κ * i * (n - i) / 2) u (S k) with hψ'
  have hWi : ∀ g ∈ H, ArtinGalois.Data.TwistedExteriorPower κ i U g = dgL ψ' g := fun g hg =>
    twistedExteriorPower_eq_diagonal κ i U u g (by rw [hU g hg]; simp [hu, coe_uv_eq_entry])
  have hwd : ∀ k, ∃ r : Γ p → Matrix (Fin 1) (Fin 1) (Qp p), IsWeilDeligneRepOf H (ch (ψ' k)) r 0 := fun k => by
    obtain ⟨r, J, hr⟩ := SemistableCompatibility.wd_ex p SemistableCompatibility.jordan_rkLe_iff_and_rank_map_pow_eq_rkJ 1 H H₀ (ch (ψ' k)) (hps (S k)).1 hH₀le (semistable_of_crystalline (hps (S k)).2.1)
    have h0 := eq_zero_of_isNilpotent_fin_one₄ (SemistableCompatibility.wd_str 1 H _ r _ hr).1
    rw [h0] at hr
    exact ⟨r, hr⟩
  choose r₀ hr₀ using hwd
  have hrepD : IsRepL H (dgL ψ') := isLocalRep_diagonal_iff.2 ⟨hH, fun k => (isLocalRep_character_iff.1 (hps (S k)).1).2⟩
  let γτ : (K →ₐ[ℚ_[p]] Qp p) → Γ p := fun τ =>
    if h : ∃ γ : Γ p, γ.toAlgHom.comp K.val = τ then h.choose else 1
  have hγτ : ∀ γ : Γ p, (γτ (γ.toAlgHom.comp K.val)).toAlgHom.comp K.val = γ.toAlgHom.comp K.val := fun γ => by
    have h : ∃ γ' : Γ p, γ'.toAlgHom.comp K.val = γ.toAlgHom.comp K.val := ⟨γ, rfl⟩
    simp only [γτ, dif_pos h]; exact h.choose_spec
  let A : Fin (Fintype.card {I : Finset (Fin n) // I.card = i}) → (K →ₐ[ℚ_[p]] Qp p) → ℤ :=
    fun k τ => -((κ * i * (n - i) / 2 : ℕ) : ℤ) + ∑ a ∈ S k, -(wt a (γτ τ))
  have hA : ∀ k γ, HasHT H₀ (ch (ψ' k)) γ {A k (γ.toAlgHom.comp K.val)} := fun k γ => by
    have h1 := (hps (S k)).2.2 (γτ (γ.toAlgHom.comp K.val))
    rw [← hK] at h1 ⊢
    exact hasHodgeTate_congr₂ (hodgeTateSpace_eq_of_restrict_eq K _ (hγτ γ).symm) h1
  have hwtτ : ∀ a γ, wt a (γτ (γ.toAlgHom.comp K.val)) = wt a γ := fun a γ => by
    have h1 := hT0 a (γτ (γ.toAlgHom.comp K.val))
    have h2 := hT0 a γ
    rw [← hK] at h1 h2
    have := single_uniq (hasHodgeTate_congr₂ (hodgeTateSpace_eq_of_restrict_eq K _ (hγτ γ).symm) h1) h2
    linarith
  let σ : Fin (Fintype.card {I : Finset (Fin n) // I.card = i}) → ℝ :=
    fun k => -(∑ τ, (A k τ : ℝ)) / Module.finrank ℚ_[p] K
  have hsl : ∀ k, ∀ γ ∈ H, ∀ f : ℕ, 0 < f → Deg γ 0 f → Real.logb p ‖r₀ k γ 0 0‖ / f = σ k :=
    fun k γ hγ f hf hd => slope_one hH₀o hH₀le K hK (ψ' k) (r₀ k) (hr₀ k) (hps (S k)).2.1 (A k) (hA k) hγ hf hd
  have hcomb : ∀ k τ, 0 ≤ -(A k τ) ∧
      (-(A k τ) = 0 ↔ ∀ a ∈ S k, ∀ b ∉ S k, wt a (γτ τ) < wt b (γτ τ)) := fun k τ => by
    have e : -(A k τ) = ((κ * i * (n - i) / 2 : ℕ) : ℤ) + ∑ a ∈ S k, wt a (γτ τ) := by
      simp only [A, Finset.sum_neg_distrib]; ring
    rw [e]
    exact comb κ hκ (fun a => wt a (γτ τ)) (hw (γτ τ)) hi hin (S k) ((Fintype.equivFin _).symm k).2
  have hσ : ∀ k, σ k = 0 ↔ ∀ γ, ∀ a ∈ S k, ∀ b ∉ S k, wt a γ < wt b γ := fun k => by
    have hD : (0 : ℝ) < Module.finrank ℚ_[p] K := by exact_mod_cast Module.finrank_pos
    have e : σ k = (∑ τ, (((-(A k τ)) : ℤ) : ℝ)) / Module.finrank ℚ_[p] K := by
      simp only [σ, Int.cast_neg, Finset.sum_neg_distrib]
    rw [e, div_eq_zero_iff, or_iff_left hD.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => by exact_mod_cast (hcomb k τ).1)]
    constructor
    · intro h γ
      have := (hcomb k (γ.toAlgHom.comp K.val)).2.1 (by exact_mod_cast h _ (Finset.mem_univ _))
      simpa [hwtτ] using this
    · intro h τ _
      have := (hcomb k τ).2.2 (h (γτ τ))
      exact_mod_cast this
  have hslopes : ∀ (r : Γ p → Matrix (Fin (Fintype.card {I : Finset (Fin n) // I.card = i}))
      (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) (Qp p)) N, IsWeilDeligneRepOf H (ArtinGalois.Data.TwistedExteriorPower κ i U) r N →
      ∀ γ ∈ H, ∀ f : ℕ, 0 < f → Deg γ 0 f →
      ((r γ).charpoly.roots).map (fun α => Real.logb p ‖α‖ / f) = Finset.univ.val.map σ := by
    intro r N h γ hγ f hf hd
    have h' : IsWeilDeligneRepOf H (dgL ψ') r N := isWeilDeligne_congr₂ h fun g hg => (hWi g hg).symm
    rw [roots_eq ψ' r₀ hr₀ hrepD h' hγ hd, Multiset.map_map]
    exact Multiset.map_congr rfl fun k _ => hsl k γ hγ f hf hd
  obtain ⟨f₀, hRD, γ₀, hγ₀, hd₀⟩ := EichlerShimuraIwahori.EmbeddingPlaceFrobenius.frob_open EichlerShimuraIwahori.rDw H₀ hH₀o
  have hf₀ : 0 < f₀ := hRD.1
  unfold ArtinGalois.Data.Break ArtinGalois.Data.Slopes
  constructor
  · rintro ⟨-, -, s, ⟨r, N, hWD, hs⟩, h0⟩
    rw [hs γ₀ (hH₀le hγ₀) f₀ hf₀ hd₀, hslopes r N hWD γ₀ (hH₀le hγ₀) f₀ hf₀ hd₀] at h0
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 h0
    exact ⟨S k, ((Fintype.equivFin _).symm k).2, (hσ k).1 hk⟩
  · rintro ⟨I, hI, hlow⟩
    have hW : IsWeilDeligneRepOf H (ArtinGalois.Data.TwistedExteriorPower κ i U) (fun g => Matrix.diagonal fun k => r₀ k g 0 0) 0 :=
      isWeilDeligne_congr₂ (wd_diag ψ' r₀ hr₀ hrepD) fun g hg => hWi g hg
    refine ⟨hi, hin, Finset.univ.val.map σ, ⟨_, 0, hW, fun γ hγ f hf hd => (hslopes _ 0 hW γ hγ f hf hd).symm⟩, ?_⟩
    have hSk : S (Fintype.equivFin _ ⟨I, hI⟩) = I := by simp [hSdef]
    exact Multiset.mem_map.2 ⟨Fintype.equivFin _ ⟨I, hI⟩, by simp, (hσ _).2 (by rw [hSk]; exact hlow)⟩
end ArtinGaloisProofs.b1_b11
