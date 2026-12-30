import Mathlib

namespace AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
variable {K : Type} [Field K]

theorem of_fac {M N L : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup L]
    [Module K L] (S : Submodule K M) (A : M →ₗ[K] N) (B : M →ₗ[K] L) (h : ∀ x ∈ S, A x = 0 → B x = 0) :
    ∃ C : N →ₗ[K] L, ∀ x ∈ S, C (A x) = B x := by
  have hk : LinearMap.ker (A ∘ₗ S.subtype) ≤ LinearMap.ker (B ∘ₗ S.subtype) := fun x hx => h x x.2 hx
  obtain ⟨C, hC⟩ := LinearMap.exists_extend
    (((LinearMap.ker (A ∘ₗ S.subtype)).liftQ (B ∘ₗ S.subtype) hk) ∘ₗ
      (A ∘ₗ S.subtype).quotKerEquivRange.symm.toLinearMap)
  refine ⟨C, fun x hx => ?_⟩
  have := LinearMap.congr_fun hC ⟨A x, ⟨⟨x, hx⟩, rfl⟩⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at this
  rw [this]
  have e := (A ∘ₗ S.subtype).quotKerEquivRange_symm_apply_image ⟨x, hx⟩ ⟨⟨x, hx⟩, rfl⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
  rw [e]
  simp

variable {g : ℕ}
def of_con (B : Fin g × Bool → Fin g × Bool → K) : K := ∑ i : Fin g, (B (i, false) (i, true) - B (i, true) (i, false))
def intersectionFormOnCoords (a b : Fin g × Bool → K) : K := of_con fun r s => a r * b s
def pureTripleTensor (a b c : Fin g × Bool → K) : Fin g × Bool → Fin g × Bool → Fin g × Bool → K :=
  fun r s t => a r * b s * c t
def pureTripleTensorSpan (X Y Z : Submodule K (Fin g × Bool → K)) : Submodule K (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) :=
  Submodule.span K {τ | ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, τ = pureTripleTensor a b c}

theorem of_con_add (B B' : Fin g × Bool → Fin g × Bool → K) :
    of_con (fun r s => B r s + B' r s) = of_con B + of_con B' := by
  simp only [of_con, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem of_con_mul (a : K) (B : Fin g × Bool → Fin g × Bool → K) :
    of_con (fun r s => a * B r s) = a * of_con B := by
  simp only [of_con, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem of_con_zero : of_con (fun _ _ : Fin g × Bool => (0 : K)) = 0 := by simp [of_con]

theorem of_con_congr {B B' : Fin g × Bool → Fin g × Bool → K} (h : ∀ r s, B r s = B' r s) : of_con B = of_con B' := by
  rw [show B = B' from funext fun r => funext (h r)]

theorem intersectionFormOnCoords_antisymm (a b : Fin g × Bool → K) : intersectionFormOnCoords a b = -intersectionFormOnCoords b a := by
  simp only [intersectionFormOnCoords, of_con, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem intersectionFormOnCoords_nondegenerate {a : Fin g × Bool → K} (h : ∀ b, intersectionFormOnCoords a b = 0) : a = 0 := by
  funext ⟨i, e⟩
  cases e
  · have := h (Pi.single (i, true) 1)
    simpa [intersectionFormOnCoords, of_con, Pi.single_apply] using this
  · have := h (Pi.single (i, false) 1)
    simpa [intersectionFormOnCoords, of_con, Pi.single_apply] using this

theorem intersectionFormOnCoords_add_right (a b c : Fin g × Bool → K) : intersectionFormOnCoords a (b + c) = intersectionFormOnCoords a b + intersectionFormOnCoords a c := by
  rw [intersectionFormOnCoords, intersectionFormOnCoords, intersectionFormOnCoords, ← of_con_add]
  exact of_con_congr fun r s => by simp [mul_add]

theorem pureTripleTensorSpan_induction {X Y Z : Submodule K (Fin g × Bool → K)}
    {P : (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) → Prop}
    (h1 : ∀ a ∈ X, ∀ b ∈ Y, ∀ c ∈ Z, P (pureTripleTensor a b c)) (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (a : K) x, P x → P (a • x)) {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K}
    (h : τ ∈ pureTripleTensorSpan X Y Z) : P τ := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨a, h2, b, h3, c, h4, rfl⟩ := hx; exact h1 a h2 b h3 c h4
  | zero => exact h0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul a x _ hx => exact hs a x hx

theorem pureTripleTensor_mem {X Y Z : Submodule K (Fin g × Bool → K)} {a b c : Fin g × Bool → K} (ha : a ∈ X) (hb : b ∈ Y)
    (hc : c ∈ Z) : pureTripleTensor a b c ∈ pureTripleTensorSpan X Y Z := Submodule.subset_span ⟨a, ha, b, hb, c, hc, rfl⟩

theorem contraction_eq_zero_of_cols_mem_rows_orthogonal (U : Submodule K (Fin g × Bool → K)) (B : Fin g × Bool → Fin g × Bool → K)
    (h1 : ∀ s, (fun r => B r s) ∈ U) (h2 : ∀ r, ∀ u ∈ U, intersectionFormOnCoords (B r) u = 0) : of_con B = 0 := by
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id : U →ₗ[K] U)
  have e : ∀ r s, B r s = ∑ r', (P (Pi.single r' 1) : Fin g × Bool → K) r * B r' s := by
    intro r s
    have h3 := LinearMap.congr_fun hP ⟨_, h1 s⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h3
    have h4 : (fun r => B r s) = ∑ r', B r' s • (Pi.single r' (1 : K) : Fin g × Bool → K) := by
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    have h5 : (P fun r => B r s : Fin g × Bool → K) r = B r s := congrFun (congrArg Subtype.val h3) r
    rw [h4, map_sum] at h5
    simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h5
    rw [← h5]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : of_con B = ∑ r', intersectionFormOnCoords (P (Pi.single r' 1) : Fin g × Bool → K) (B r') := by
    rw [of_con_congr e]
    simp only [intersectionFormOnCoords, of_con, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [e2]
  exact Finset.sum_eq_zero fun r' _ => by rw [intersectionFormOnCoords_antisymm, h2 r' _ (P _).2, neg_zero]

theorem of_disj (U Θ : Submodule K (Fin g × Bool → K)) (hU : ∀ a ∈ U, ∀ b ∈ U, intersectionFormOnCoords a b = 0)
    (hΘ : ∀ a ∈ Θ, ∀ b ∈ Θ, intersectionFormOnCoords a b = 0) (hT : ∀ x, ∃ a ∈ U, ∃ b ∈ Θ, x = a + b)
    {τ : Fin g × Bool → Fin g × Bool → Fin g × Bool → K} (h0 : τ ∈ pureTripleTensorSpan U U U)
    (h1 : τ ∈ pureTripleTensorSpan Θ ⊤ ⊤ ⊔ pureTripleTensorSpan ⊤ Θ ⊤ ⊔ pureTripleTensorSpan ⊤ ⊤ Θ) : τ = 0 := by
  obtain ⟨P, hP⟩ := of_fac ⊤ (U.subtype.coprod Θ.subtype) (U.subtype ∘ₗ LinearMap.fst K U Θ) (by
    rintro ⟨a, b⟩ - h
    simp only [LinearMap.coprod_apply, Submodule.subtype_apply] at h
    refine intersectionFormOnCoords_nondegenerate fun x => ?_
    obtain ⟨c, hc, d, hd, rfl⟩ := hT x
    have e : (a : Fin g × Bool → K) ∈ Θ := by rw [eq_neg_of_add_eq_zero_left h]; exact Θ.neg_mem b.2
    rw [intersectionFormOnCoords_add_right]
    exact (congrArg₂ (· + ·) (hU _ a.2 c hc) (hΘ _ e d hd)).trans (add_zero _))
  have pU : ∀ a ∈ U, P a = a := fun a ha => by simpa using hP (⟨a, ha⟩, 0) trivial
  have pT : ∀ a ∈ Θ, P a = 0 := fun a ha => by simpa using hP (0, ⟨a, ha⟩) trivial
  let Q : (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) →ₗ[K] (Fin g × Bool → Fin g × Bool → Fin g × Bool → K) :=
    { toFun := fun σ r s t => P (fun r' => P (fun s' => P (σ r' s') t) s) r
      map_add' := fun σ σ' => by
        funext r s t
        simp only [Pi.add_apply, map_add, ← Pi.add_def]
      map_smul' := fun a σ => by
        funext r s t
        simp only [Pi.smul_apply, map_smul, ← Pi.smul_def, RingHom.id_apply] }
  have hQ : ∀ a b c, Q (pureTripleTensor a b c) = pureTripleTensor (P a) (P b) (P c) := by
    intro a b c
    funext r s t
    have e1 : ∀ r' s', pureTripleTensor a b c r' s' = (a r' * b s') • c := fun r' s' => rfl
    have e2 : ∀ r', (fun s' => a r' * b s' * P c t) = (a r' * P c t) • b := fun r' => by
      funext s'; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have e3 : (fun r' => a r' * P c t * P b s) = (P c t * P b s) • a := by
      funext s'; simp only [Pi.smul_apply, smul_eq_mul]; ring
    show P (fun r' => P (fun s' => P (pureTripleTensor a b c r' s') t) s) r = _
    simp only [e1, map_smul, Pi.smul_apply, smul_eq_mul, e2, e3, pureTripleTensor]
    ring
  have z : ∀ X Y Z : Submodule K (Fin g × Bool → K), (X = Θ ∨ Y = Θ ∨ Z = Θ) → pureTripleTensorSpan X Y Z ≤ LinearMap.ker Q := by
    intro X Y Z h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
    show Q _ = 0
    rw [hQ]
    funext r s t
    rcases h with rfl | rfl | rfl
    · simp [pureTripleTensor, pT _ ha]
    · simp [pureTripleTensor, pT _ hb]
    · simp [pureTripleTensor, pT _ hc]
  have q1 : Q τ = 0 := sup_le (sup_le (z _ _ _ (by simp)) (z _ _ _ (by simp))) (z _ _ _ (by simp)) h1
  rw [← q1]
  exact (pureTripleTensorSpan_induction (P := fun σ => Q σ = σ) (fun a ha b hb c hc => by rw [hQ, pU a ha, pU b hb, pU c hc])
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy]) (fun a x hx => by rw [map_smul, hx]) h0).symm

end AbsoluteGrothendieck.DepthThreeToAllJets.DepthFour
