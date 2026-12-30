import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FiniteResolution.ResolutionOfEndomorphism
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CellResolutionFiniteness
open ArtinGalois.ArithmeticFiniteResolution

lemma map_linearCombination_eq {ι M M' : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] (L : M →ₗ[ℂ] M')
    (v : ι → M) (w : ι →₀ ℂ) : L (Finsupp.linearCombination ℂ v w) = Finsupp.linearCombination ℂ (fun i => L (v i)) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => simp [Finsupp.linearCombination_single, map_smul]

lemma linearCombination_congr_support {ι M : Type} [AddCommGroup M] [Module ℂ M] (v w : ι → M) (z : ι →₀ ℂ)
    (h : ∀ i ∈ z.support, v i = w i) : Finsupp.linearCombination ℂ v z = Finsupp.linearCombination ℂ w z := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun u hu => by rw [h u hu]

lemma linearCombination_const {ι M : Type} [AddCommGroup M] [Module ℂ M] (v : M) (z : ι →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun _ => v) z = (z.sum fun _ a => a) • v := by
  rw [Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [Finset.sum_smul]

variable {G : Type} [Group G] {C : Type} [MulAction G C]

def trC (γ : G) : (C →₀ ℂ) →ₗ[ℂ] (C →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ (γ • · : C → C)

lemma cellTranslate_single (γ : G) (c : C) (a : ℂ) : trC γ (Finsupp.single c a) = Finsupp.single (γ • c) a := by
  simp [trC, Finsupp.mapDomain_single]

def rep (G : Type) [Group G] {C : Type} [MulAction G C] (c : C) : C :=
  Quotient.out (Quotient.mk (MulAction.orbitRel G C) c)

lemma rep_smul (γ : G) (c : C) : rep G (γ • c) = rep G c := by
  unfold rep
  congr 1
  exact Quotient.sound (MulAction.mem_orbit c γ)

lemma rep_mem (c : C) : ∃ γ : G, γ • rep G c = c := by
  have h : rep G c ∈ MulAction.orbit G c := Quotient.mk_out (s := MulAction.orbitRel G C) c
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩

def gg (c : C) : G := Classical.choose (rep_mem (G := G) c)

lemma gg_cell_spec (c : C) : gg (G := G) c • rep G c = c := Classical.choose_spec (rep_mem (G := G) c)

lemma smul_cancel (hfree : ∀ (γ : G) (c : C), γ • c = c → γ = 1) (a b : G) (ρ : C) (h : a • ρ = b • ρ) : a = b := by
  have e : (b⁻¹ * a) • ρ = ρ := by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  have := hfree _ _ e
  rw [inv_mul_eq_one] at this
  exact this.symm

lemma orbitTransporter_smul (hfree : ∀ (γ : G) (c : C), γ • c = c → γ = 1) (γ : G) (c : C) : gg (γ • c) = γ * gg c := by
  apply smul_cancel hfree _ _ (rep G c)
  rw [mul_smul, gg_cell_spec, ← rep_smul γ c, gg_cell_spec]

variable (d : C → (C →₀ ℂ)) (dim : C → ℕ)

def phN : ℕ → C → (List G →₀ ℂ)
  | 0, c => Finsupp.single [gg (G := G) c] 1
  | n + 1, c => tr (gg c) (cn 1 (Finsupp.linearCombination ℂ (phN n) (d (rep G c))))

def ph (c : C) : List G →₀ ℂ := phN (G := G) d (dim c) c

variable {d dim}

lemma dim_rep (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c) (c : C) : dim (rep G c) = dim c := by
  conv_rhs => rw [← gg_cell_spec (G := G) c]
  rw [hdim]

lemma cellToBar_of_dim_zero (c : C) (h : dim c = 0) : ph (G := G) d dim c = Finsupp.single [gg (G := G) c] 1 := by
  unfold ph; rw [h]; rfl

lemma ph_of_dim_eq_succ (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c) (hdd : ∀ c, ∀ c' ∈ (d c).support, dim c' + 1 = dim c)
    (n : ℕ) (c : C) (h : dim c = n + 1) :
    ph (G := G) d dim c = tr (gg c) (cn 1 (Finsupp.linearCombination ℂ (ph d dim) (d (rep G c)))) := by
  unfold ph; rw [h, phN]
  rw [linearCombination_congr_support (phN d n) (fun c' => phN (G := G) d (dim c') c') _ ?_]
  intro c' hc'
  have := hdd _ c' hc'
  rw [dim_rep hdim] at this
  rw [show dim c' = n by omega]

lemma cellToBar_smul (hfree : ∀ (γ : G) (c : C), γ • c = c → γ = 1) (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c)
    (γ : G) (c : C) : ph (G := G) d dim (γ • c) = tr γ (ph d dim c) := by
  unfold ph
  rw [hdim]
  rcases Nat.eq_zero_or_eq_succ_pred (dim c) with h | h
  · rw [h, phN, phN, tr_single, orbitTransporter_smul hfree]; rfl
  · rw [h, phN, phN, orbitTransporter_smul hfree, rep_smul, tr_mul]

lemma linearCombination_cellToBar_translate (hfree : ∀ (γ : G) (c : C), γ • c = c → γ = 1) (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c)
    (γ : G) (z : C →₀ ℂ) :
    Finsupp.linearCombination ℂ (ph (G := G) d dim) (trC γ z) = tr γ (Finsupp.linearCombination ℂ (ph d dim) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c => rw [cellTranslate_single, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      cellToBar_smul hfree hdim, map_smul]

lemma bd_ph_of_dim_eq_zero (c : C) (h : dim c = 0) : bd (ph (G := G) d dim c) = Finsupp.single [] 1 := by
  rw [cellToBar_of_dim_zero c h, bd_single, one_smul, listBoundary_cons]
  simp [bdL]

theorem bd_ph_of_dim_eq_succ (hfree : ∀ (γ : G) (c : C), γ • c = c → γ = 1) (hdim : ∀ (γ : G) (c : C), dim (γ • c) = dim c)
    (hdeq : ∀ (γ : G) (c : C), d (γ • c) = trC γ (d c))
    (hdd : ∀ c, ∀ c' ∈ (d c).support, dim c' + 1 = dim c)
    (hd2 : ∀ c, Finsupp.linearCombination ℂ d (d c) = 0)
    (haug : ∀ c, dim c = 1 → ((d c).sum fun _ a => a) = 0) :
    ∀ n (c : C), dim c = n + 1 → bd (ph (G := G) d dim c) = Finsupp.linearCombination ℂ (ph d dim) (d c) := by
  intro n
  induction n with
  | zero =>
    intro c hc
    have hY : bd (Finsupp.linearCombination ℂ (ph (G := G) d dim) (d (rep G c))) = 0 := by
      rw [map_linearCombination_eq, linearCombination_congr_support _ (fun _ => Finsupp.single [] 1) _ (fun c' hc' => bd_ph_of_dim_eq_zero c' (by
        have := hdd _ c' hc'; rw [dim_rep hdim] at this; omega)), linearCombination_const,
        haug _ (by rw [dim_rep hdim]; exact hc), zero_smul]
    rw [ph_of_dim_eq_succ hdim hdd 0 c hc, bd_tr, boundary_consChain₂, hY, map_zero, sub_zero, ← linearCombination_cellToBar_translate hfree hdim, ← hdeq, gg_cell_spec]
  | succ n ih =>
    intro c hc
    have hY : bd (Finsupp.linearCombination ℂ (ph (G := G) d dim) (d (rep G c))) = 0 := by
      rw [map_linearCombination_eq, linearCombination_congr_support _ (fun c' => Finsupp.linearCombination ℂ (ph d dim) (d c')) _ (fun c' hc' => ih c' (by
        have := hdd _ c' hc'; rw [dim_rep hdim] at this; omega)), ← map_linearCombination_eq, hd2, map_zero]
    rw [ph_of_dim_eq_succ hdim hdd (n + 1) c hc, bd_tr, boundary_consChain₂, hY, map_zero, sub_zero, ← linearCombination_cellToBar_translate hfree hdim, ← hdeq, gg_cell_spec]

end ArtinGaloisProofs.CellResolutionFiniteness
