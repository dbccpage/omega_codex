import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.FrobeniusReciprocity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
open Matrix

section inv
variable {κ : Type} [Fintype κ] {G : Type} [Group G] {L : κ → Type} [∀ i, Group (L i)]
  {ι : ∀ i, L i →* G} [∀ i, Fintype (G ⧸ (ι i).range)] {n m : ℕ}
  {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {σ : ∀ i, L i →* Matrix (Fin m) (Fin m) ℂ}
  {j : κ → Matrix (Fin n) (Fin m) ℂ}

theorem mk_mul' {H : Subgroup G} (w g : G) : (QuotientGroup.mk (w * g) : G ⧸ H) = w • (QuotientGroup.mk g : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

theorem mk_mul_out {H : Subgroup G} (w : G) (c : G ⧸ H) : (QuotientGroup.mk (w * c.out) : G ⧸ H) = w • c := by
  rw [mk_mul', QuotientGroup.out_eq']

theorem mulVec_sum' {β : Type} {a b : ℕ} (s : Finset β) (M : Matrix (Fin a) (Fin b) ℂ) (x : β → Fin b → ℂ) :
    M *ᵥ (∑ c ∈ s, x c) = ∑ c ∈ s, M *ᵥ x c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]

def tw (g : G) (u : ∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) : ∀ i, (G ⧸ (ι i).range) → Fin m → ℂ :=
  fun i c => σ i (lr ι i (g * (g⁻¹ • c).out)) *ᵥ u i (g⁻¹ • c)

def orbitSupportedVector (I : Subgroup G) (i : κ) (u : Fin m → ℂ) (c : G ⧸ (ι i).range) : Fin m → ℂ :=
  if h : ∃ g, g ∈ I ∧ (QuotientGroup.mk g : G ⧸ (ι i).range) = c then σ i (lr ι i h.choose) *ᵥ u else 0

variable (hj : ∀ i l, ρ (ι i l) * j i = j i * σ i l)
include hj

theorem spread_tw (g : G) (u : ∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) :
    ρ g *ᵥ spread ι ρ j u = spread ι ρ j (tw (σ := σ) g u) := by
  rw [spread_apply, spread_apply, mulVec_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_sum']
  refine (Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ (ι i).range))
    (fun c => (ρ c.out * j i) *ᵥ tw (σ := σ) g u i c)).symm.trans ?_ |>.symm
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [MulAction.toPerm_apply, tw, inv_smul_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul ρ, mul_rep hj i (g * c.out),
    mk_mul_out]

variable (hs : ⨆ i, ⨆ w, LinearMap.range (ρ w * j i).mulVecLin = ⊤)
  (hn : n = ∑ i, Fintype.card (G ⧸ (ι i).range) * m)
  (I : Subgroup G) [I.Normal] (IL : ∀ i, Subgroup (L i)) (hI : ∀ i l, ι i l ∈ I ↔ l ∈ IL i)
  (hinj : ∀ i, Function.Injective (ι i))
include hs hn hI

theorem inv_fwd (hinj : ∀ i, Function.Injective (ι i)) :
    (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ g ∈ I, ρ g *ᵥ v = v) → ∃ i, ∃ u : Fin m → ℂ, u ≠ 0 ∧ ∀ l ∈ IL i, σ i l *ᵥ u = u := by
  rintro ⟨v, hv0, hv⟩
  obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.1 (spread_top hj hs) v
  have hinv : ∀ g ∈ I, tw (σ := σ) g u = u := fun g hg =>
    spread_inj hj hs hn ((spread_tw hj g u).symm.trans (hv g hg))
  have : ∃ i c, u i c ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hv0 (by rw [show u = 0 from funext fun i => funext fun c => hc i c, map_zero])
  obtain ⟨i, c, hc⟩ := this
  refine ⟨i, u i c, hc, fun l hl => ?_⟩
  set g : G := c.out * ι i l * c.out⁻¹ with hg
  have gI : g ∈ I := Subgroup.Normal.conj_mem inferInstance _ ((hI i l).2 hl) _
  have hgc : g * c.out = c.out * ι i l := by rw [hg, inv_mul_cancel_right]
  have hgs : g • c = c := by
    rw [← mk_mul_out, hgc, QuotientGroup.mk_mul_of_mem _ (MonoidHom.mem_range.2 ⟨l, rfl⟩), QuotientGroup.out_eq']
  have hgs' : g⁻¹ • c = c := inv_smul_eq_iff.2 hgs.symm
  have e := congrFun (congrFun (hinv g gI) i) c
  simp only [tw, hgs'] at e
  have hl' : lr ι i (g * c.out) = l := by
    have s := lr_spec ι i (g * c.out)
    rw [mk_mul_out, hgs] at s
    rw [hgc] at s ⊢
    exact (hinj i (mul_left_cancel s)).symm
  rwa [hl'] at e

omit hj hs hn hI in
theorem orbitSupportedVector_key (I : Subgroup G) (IL : ∀ i, Subgroup (L i)) (hI : ∀ i l, ι i l ∈ I ↔ l ∈ IL i)
    (i : κ) (u : Fin m → ℂ) (hu : ∀ l ∈ IL i, σ i l *ᵥ u = u) (w : G) (hw : w ∈ I) (c : G ⧸ (ι i).range) :
    σ i (lr ι i (w * c.out)) *ᵥ orbitSupportedVector (σ := σ) I i u c = orbitSupportedVector (σ := σ) I i u (w • c) := by
  by_cases h : ∃ g, g ∈ I ∧ (QuotientGroup.mk g : G ⧸ (ι i).range) = c
  · have h' : ∃ g, g ∈ I ∧ (QuotientGroup.mk g : G ⧸ (ι i).range) = w • c :=
      ⟨w * h.choose, I.mul_mem hw h.choose_spec.1, by rw [mk_mul', h.choose_spec.2]⟩
    simp only [orbitSupportedVector, dif_pos h, dif_pos h']
    have hg := h.choose_spec
    have hg' := h'.choose_spec
    have e1 := lr_spec ι i h.choose
    rw [hg.2] at e1
    have e2 := lr_spec ι i (w * c.out)
    rw [mk_mul_out] at e2
    have e3 := lr_spec ι i h'.choose
    rw [hg'.2] at e3
    set k := (lr ι i h'.choose)⁻¹ * (lr ι i (w * c.out) * lr ι i h.choose) with hkdef
    have hk : ι i k ∈ I := by
      have : ι i k = h'.choose⁻¹ * w * h.choose := by
        rw [hkdef, map_mul, map_mul, map_inv, eq_inv_mul_of_mul_eq e3.symm, eq_inv_mul_of_mul_eq e2.symm,
          eq_inv_mul_of_mul_eq e1.symm]
        simp [mul_assoc]
      rw [this]
      exact I.mul_mem (I.mul_mem (I.inv_mem hg'.1) hw) hg.1
    have hk' := hu k ((hI i k).1 hk)
    have hm : lr ι i (w * c.out) * lr ι i h.choose = lr ι i h'.choose * k := by
      rw [hkdef, mul_inv_cancel_left]
    rw [Matrix.mulVec_mulVec, ← map_mul, hm, map_mul, ← Matrix.mulVec_mulVec, hk']
  · have h' : ¬ ∃ g, g ∈ I ∧ (QuotientGroup.mk g : G ⧸ (ι i).range) = w • c := by
      rintro ⟨g', hg'I, hg'⟩
      exact h ⟨w⁻¹ * g', I.mul_mem (I.inv_mem hw) hg'I, by rw [mk_mul', hg', inv_smul_smul]⟩
    simp only [orbitSupportedVector, dif_neg h, dif_neg h', Matrix.mulVec_zero]

theorem exists_invariant_of_inducing_invariant :
    (∃ i, ∃ u : Fin m → ℂ, u ≠ 0 ∧ ∀ l ∈ IL i, σ i l *ᵥ u = u) → ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ g ∈ I, ρ g *ᵥ v = v := by
  rintro ⟨i, u, hu0, hu⟩
  have σinv : ∀ l, σ i l *ᵥ u ≠ 0 := fun l h0 => hu0 (by
    have := congrArg (fun z => σ i l⁻¹ *ᵥ z) h0
    simpa [Matrix.mulVec_mulVec, ← map_mul] using this)
  refine ⟨spread ι ρ j (Pi.single i (orbitSupportedVector (σ := σ) I i u)), ?_, fun w hw => ?_⟩
  · intro h0
    have := spread_inj hj hs hn (h0.trans (map_zero _).symm)
    have h1 := congrFun (congrFun this i) (QuotientGroup.mk 1)
    rw [Pi.single_eq_same] at h1
    have hex : ∃ g, g ∈ I ∧ (QuotientGroup.mk g : G ⧸ (ι i).range) = QuotientGroup.mk 1 := ⟨1, I.one_mem, rfl⟩
    simp only [orbitSupportedVector, dif_pos hex, Pi.zero_apply] at h1
    exact σinv _ h1
  · rw [spread_tw hj]
    congr 1
    funext i' c'
    by_cases h : i' = i
    · subst h
      simp only [tw, Pi.single_eq_same]
      rw [orbitSupportedVector_key I IL hI i' u hu w hw, smul_inv_smul]
    · simp only [tw]
      rw [Pi.single_eq_of_ne h]
      simp
end inv
end ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
