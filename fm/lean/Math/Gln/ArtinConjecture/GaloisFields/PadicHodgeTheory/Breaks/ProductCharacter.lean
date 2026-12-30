import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.CharacterSlope

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.b1_b11
open PadicHodge
open scoped TensorProduct Kronecker
variable {p : ℕ} [Fact p.Prime]

theorem tensorMap_mul (g h : Γ p) (y : Qp p ⊗[ℚ_[p]] ℂ_[p]) :
    algClosureTensorMap (σCa (g * h)) y = algClosureTensorMap (σCa g) (algClosureTensorMap (σCa h) y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact σC_mul g h b

theorem isLocalRep_character_iff {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} :
    IsRepL H (ch ψ) ↔ IsOpen (H : Set (Γ p)) ∧ (∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b) ∧
      ContinuousOn (fun g => (ψ g : Qp p)) H := by
  unfold ch; rw [isLocalRep_diagonal_iff]
  exact ⟨fun h => ⟨h.1, (h.2 0).1, (h.2 0).2⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

theorem rep_of_HT {H H' : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hH : IsOpen (H : Set (Γ p)))
    (hle : H' ≤ H) (hc : IsRepL H' (ch ψ)) {γ : Γ p} {i : ℤ} (hT : HasHT H (ch ψ) γ {i}) :
    IsRepL H (ch ψ) := by
  obtain ⟨hH', -, hcont⟩ := isLocalRep_character_iff.1 hc
  have hne : HodgeTateSpace H (ch ψ) γ i ≠ ⊥ := by
    intro e
    have := hT i
    rw [e, finrank_bot, Multiset.count_singleton_self] at this
    exact one_ne_zero this
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let c : Γ p → Qp p := fun g => ((epsL g ^ i : (Qp p)ˣ) : Qp p) * ψ g
  have key : ∀ g ∈ H, c g • algClosureTensorMap (σCa g) (x 0) = x 0 := fun g hg => by
    refine Eq.trans ?_ (congrFun (hx.1 g hg) 0)
    rw [Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, character_val_apply, ← Algebra.smul_def,
      ← mul_smul]
  have x0 : x 0 ≠ 0 := fun h0 => hx0 (funext fun l => by rw [Subsingleton.elim l 0, h0]; rfl)
  have cmul : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * c b := fun a ha b hb => by
    have e1 := key (a * b) (mul_mem ha hb)
    have e2 : (c a * c b) • algClosureTensorMap (σCa (a * b)) (x 0) = x 0 := by
      rw [tensorMap_mul, mul_smul, ← map_smul, key b hb, key a ha]
    have hT0 : algClosureTensorMap (σCa (a * b)) (x 0) ≠ 0 := fun h0 => x0 (by rw [← e1, h0, smul_zero])
    have : (c (a * b) - c a * c b) • algClosureTensorMap (σCa (a * b)) (x 0) = 0 := by rw [sub_smul, e1, e2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hT0)
  have hmul : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b := by
    intro a ha b hb
    have h1 := cmul a ha b hb
    simp only [c, cyclotomicCharacter_map_mul, mul_zpow, Units.val_mul] at h1
    apply Units.ext
    rw [Units.val_mul]
    have hu : ((epsL a ^ i : (Qp p)ˣ) : Qp p) * ((epsL b ^ i : (Qp p)ˣ) : Qp p) ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    apply mul_left_cancel₀ hu
    linear_combination h1
  refine isLocalRep_character_iff.2 ⟨hH, hmul, ?_⟩
  · intro g₀ hg₀
    refine ContinuousAt.continuousWithinAt ?_
    have hm : Continuous fun x : Γ p => g₀⁻¹ * x := continuous_const.mul continuous_id
    have ho : IsOpen ((fun x : Γ p => g₀⁻¹ * x) ⁻¹' (H' : Set (Γ p))) := hm.isOpen_preimage _ hH'
    have hg : g₀ ∈ (fun x : Γ p => g₀⁻¹ * x) ⁻¹' (H' : Set (Γ p)) := by simp [H'.one_mem]
    have c1 : ContinuousAt (fun g : Γ p => (ψ g : Qp p)) 1 := hcont.continuousAt (hH'.mem_nhds H'.one_mem)
    have c2 : ContinuousAt (fun x : Γ p => (ψ g₀ : Qp p) * (ψ (g₀⁻¹ * x) : Qp p)) g₀ := by
      refine continuousAt_const.mul ?_
      have : ContinuousAt (fun g : Γ p => (ψ g : Qp p)) (g₀⁻¹ * g₀) := by rw [inv_mul_cancel]; exact c1
      exact this.comp hm.continuousAt
    refine c2.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hg) fun x hx => ?_)
    have hxH : g₀⁻¹ * x ∈ H := hle hx
    have := congrArg (fun u : (Qp p)ˣ => (u : Qp p)) (hmul g₀ hg₀ _ hxH)
    simpa using this.symm

def psi {n : ℕ} (m : ℕ) (u : Fin n → Γ p → (Qp p)ˣ) (S : Finset (Fin n)) (g : Γ p) : (Qp p)ˣ :=
  epsL g ^ m * ∏ a ∈ S, u a g

theorem hasHT_singleton_shift {H : Subgroup (Γ p)} {ρ τ : LRep p 1} {γ : Γ p} {x : ℤ} (c : ℤ)
    (h : ∀ j, HodgeTateSpace H τ γ j = HodgeTateSpace H ρ γ (j + c)) (hρ : HasHT H ρ γ {x}) : HasHT H τ γ {x - c} := by
  intro j
  rw [h, ← hρ (j + c), Multiset.count_singleton, Multiset.count_singleton]
  split_ifs <;> omega

theorem psi_props {n : ℕ} (m : ℕ) {H H₀ : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p)))
    (hH₀ : IsOpen (H₀ : Set (Γ p))) (u : Fin n → Γ p → (Qp p)ˣ) (w : Fin n → Γ p → ℤ)
    (hrep : ∀ a, IsRepL H (ch (u a))) (hc : ∀ a, Crys H₀ (ch (u a)))
    (hT : ∀ a γ, HasHT H₀ (ch (u a)) γ {w a γ}) (S : Finset (Fin n)) :
    IsRepL H (ch (psi m u S)) ∧ Crys H₀ (ch (psi m u S)) ∧
      ∀ γ, HasHT H₀ (ch (psi m u S)) γ {-(m : ℤ) + ∑ a ∈ S, w a γ} := by
  induction S using Finset.induction_on with
  | empty =>
    have hτ : ∀ (K : Subgroup (Γ p)) g, g ∈ K → (ch (psi m u ∅) g).val =
        ((epsL g ^ (m : ℤ) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val := fun K g _ => by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, character_val_apply]
      simp [psi]
    have t0 := (local_admissibility_laws p).twist 1 H₀ 1 (ch (psi m u ∅)) m (hτ H₀)
    have t1 := (local_admissibility_laws p).twist 1 H 1 (ch (psi m u ∅)) m (hτ H)
    refine ⟨(t1.1 ((local_admissibility_laws p).triv 1 H hH).1).1, t0.1 ((local_admissibility_laws p).triv 1 H₀ hH₀).1, fun γ => ?_⟩
    have := hasHT_singleton_shift (m : ℤ) (t0.2.2.2 γ) (x := 0) (by simpa using ((local_admissibility_laws p).triv 1 H₀ hH₀).2 γ)
    simpa using this
  | insert a S ha ih =>
    obtain ⟨r1, c1, h1⟩ := ih
    have e : ∀ g, psi m u (insert a S) g = psi m u S g * u a g := fun g => by
      simp only [psi]; rw [Finset.prod_insert ha, mul_comm (u a g) _, ← mul_assoc]
    have hτ : ∀ g ∈ H₀, (ch (psi m u (insert a S)) g).val =
        Matrix.reindex finProdFinEquiv finProdFinEquiv ((ch (psi m u S) g).val ⊗ₖ (ch (u a) g).val) := by
      intro g _
      ext i j
      fin_cases i; fin_cases j
      simp [character_val_apply, e, Matrix.kroneckerMap_apply]
    have tt := (local_admissibility_laws p).tens 1 1 H₀ (ch (psi m u S)) (ch (u a)) (ch (psi m u (insert a S))) hτ
    have htl : ∀ {ψ : Γ p → (Qp p)ˣ} {v : Γ p → ℤ}, Crys H₀ (ch ψ) → (∀ γ, HasHT H₀ (ch ψ) γ {v γ}) →
        IsHodgeTateLocal H₀ (ch ψ) := fun hc hv => ⟨hc.1, fun γ => ⟨_, rfl, hv γ⟩⟩
    refine ⟨?_, tt.1 c1 (hc a), fun γ => ?_⟩
    · obtain ⟨o, m1, k1⟩ := isLocalRep_character_iff.1 r1
      obtain ⟨-, m2, k2⟩ := isLocalRep_character_iff.1 (hrep a)
      refine isLocalRep_character_iff.2 ⟨o, fun x hx y hy => ?_, ?_⟩
      · rw [e, e, e, m1 x hx y hy, m2 x hx y hy]; exact mul_mul_mul_comm _ _ _ _
      · have : (fun g => ((psi m u (insert a S) g : (Qp p)ˣ) : Qp p)) =
            fun g => (psi m u S g : Qp p) * (u a g : Qp p) := funext fun g => by rw [e, Units.val_mul]
        rw [this]; exact k1.mul k2
    · have := (tt.2.2 (htl c1 h1) (htl (hc a) (hT a))).2 γ _ _ (h1 γ) (hT a γ)
      simp only [Multiset.singleton_bind, Multiset.map_singleton] at this
      convert this using 2
      rw [Finset.sum_insert ha]; ring
end ArtinGaloisProofs.b1_b11
