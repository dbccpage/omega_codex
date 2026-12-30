import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.BlockDiagonal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped Matrix Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

def blockDiagMatrix {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

theorem blockDiagMatrix_mul {R : Type} [CommRing R] (A A' : Matrix (Fin n) (Fin n) R) (B B' : Matrix (Fin m) (Fin m) R) :
    blockDiagMatrix A B * blockDiagMatrix A' B' = blockDiagMatrix (A * A') (B * B') := by
  simp only [blockDiagMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem blockDiagMatrix_map {R S : Type} [CommRing R] [CommRing S] (f : R → S) (h0 : f 0 = 0)
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    (blockDiagMatrix A B).map f = blockDiagMatrix (A.map f) (B.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with a | a <;> rcases j with b | b <;> simp [blockDiagMatrix, h0]

theorem mulVec_inl {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (v : Fin (n + m) → R) (l : Fin n) :
    (blockDiagMatrix A B *ᵥ v) (finSumFinEquiv (Sum.inl l)) = (A *ᵥ fun b => v (finSumFinEquiv (Sum.inl b))) l := by
  simp only [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp (fun x => blockDiagMatrix A B _ x * v x)]
  simp [blockDiagMatrix, Fintype.sum_sum_type]

theorem mulVec_inr {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (v : Fin (n + m) → R) (l : Fin m) :
    (blockDiagMatrix A B *ᵥ v) (finSumFinEquiv (Sum.inr l)) = (B *ᵥ fun b => v (finSumFinEquiv (Sum.inr b))) l := by
  simp only [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp (fun x => blockDiagMatrix A B _ x * v x)]
  simp [blockDiagMatrix, Fintype.sum_sum_type]

def smL (ρ : PadicHodge.LRep p n) (σ : PadicHodge.LRep p m) : PadicHodge.LRep p (n + m) := fun g => bd (ρ g) (σ g)

theorem isRepL_smL {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {σ : PadicHodge.LRep p m} (h : PadicHodge.IsRepL H ρ)
    (h' : PadicHodge.IsRepL H σ) : PadicHodge.IsRepL H (smL ρ σ) := by
  refine ⟨h.1, fun a ha b hb => by simp only [smL, h.2.1 a ha b hb, h'.2.1 a ha b hb, bd_mul], ?_⟩
  simp only [smL, bd_val]
  have c : Continuous fun x : Matrix (Fin n) (Fin n) (PadicHodge.Qp p) × Matrix (Fin m) (Fin m) (PadicHodge.Qp p) =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x.1 0 0 x.2) :=
    (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _
  exact c.comp_continuousOn (h.2.2.prodMk h'.2.2)

theorem admissible_smL {R B : Type} [CommRing R] [CommRing B] [Algebra R (PadicHodge.Qp p)] [Algebra R B]
    {s : PadicHodge.Γ p → B →ₐ[R] B} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {σ : PadicHodge.LRep p m}
    (h : PadicHodge.Adm s H ρ) (h' : PadicHodge.Adm s H σ) : PadicHodge.Adm s H (smL ρ σ) := by
  obtain ⟨W₁, h₁⟩ := h
  obtain ⟨W₂, h₂⟩ := h'
  refine ⟨bd W₁ W₂, fun g hg => ?_⟩
  simp only [PadicHodge.act, smL, bd_val] at h₁ h₂ ⊢
  change (blockDiagMatrix _ _).map _ * (blockDiagMatrix _ _).map _ = blockDiagMatrix _ _
  rw [blockDiagMatrix_map _ (map_zero _), blockDiagMatrix_map _ (map_zero _), blockDiagMatrix_mul, h₁ g hg, h₂ g hg]

theorem mem_hodgeTateSpace_smL_iff {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {σ : PadicHodge.LRep p m} {γ : PadicHodge.Γ p} {i : ℤ}
    (x : Fin (n + m) → PadicHodge.Qp p ⊗[ℚ_[p]] ℂ_[p]) :
    x ∈ PadicHodge.HodgeTateSpace H (smL ρ σ) γ i ↔ (fun b => x (finSumFinEquiv (Sum.inl b))) ∈ PadicHodge.HodgeTateSpace H ρ γ i ∧
      (fun b => x (finSumFinEquiv (Sum.inr b))) ∈ PadicHodge.HodgeTateSpace H σ γ i := by
  have e : ∀ g, (smL ρ σ g).val.map (algebraMap (PadicHodge.Qp p) (PadicHodge.Qp p ⊗[ℚ_[p]] ℂ_[p])) =
      blockDiagMatrix ((ρ g).val.map (algebraMap _ _)) ((σ g).val.map (algebraMap _ _)) := fun g => by
    rw [smL, bd_val]; exact blockDiagMatrix_map _ (map_zero _) _ _
  constructor
  · intro hx
    refine ⟨⟨fun g hg => funext fun b => ?_, fun c hc l => hx.2 c hc _⟩,
      ⟨fun g hg => funext fun b => ?_, fun c hc l => hx.2 c hc _⟩⟩
    · have := congrFun (hx.1 g hg) (finSumFinEquiv (Sum.inl b))
      rwa [e, Pi.smul_apply, mulVec_inl] at this
    · have := congrFun (hx.1 g hg) (finSumFinEquiv (Sum.inr b))
      rwa [e, Pi.smul_apply, mulVec_inr] at this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun g hg => funext fun l => ?_, fun c hc l => ?_⟩
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective l
      rcases s with b | b
      · rw [e, Pi.smul_apply, mulVec_inl]; exact congrFun (h₁.1 g hg) b
      · rw [e, Pi.smul_apply, mulVec_inr]; exact congrFun (h₂.1 g hg) b
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective l
      rcases s with b | b
      · exact h₁.2 c hc b
      · exact h₂.2 c hc b

theorem finrank_prod_le {K V₁ V₂ : Type} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] : Module.finrank K (V₁ × V₂) ≤ Module.finrank K V₁ + Module.finrank K V₂ := by
  by_cases f : Module.Finite K (V₁ × V₂)
  · have := Module.Finite.of_surjective (LinearMap.fst K V₁ V₂) LinearMap.fst_surjective
    have := Module.Finite.of_surjective (LinearMap.snd K V₁ V₂) LinearMap.snd_surjective
    exact (Module.finrank_prod).le
  · rw [Module.finrank_of_not_finite f]; exact Nat.zero_le _

theorem finrank_hodgeTateSpace_smL_le (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) (σ : PadicHodge.LRep p m) (γ : PadicHodge.Γ p) (i : ℤ) :
    Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H (smL ρ σ) γ i) ≤
      Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H ρ γ i) + Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace H σ γ i) := by
  let E : PadicHodge.HodgeTateSpace H (smL ρ σ) γ i ≃ₗ[PadicHodge.Qp p] (PadicHodge.HodgeTateSpace H ρ γ i × PadicHodge.HodgeTateSpace H σ γ i) :=
    { toFun := fun x => (⟨_, ((mem_hodgeTateSpace_smL_iff x.1).1 x.2).1⟩, ⟨_, ((mem_hodgeTateSpace_smL_iff x.1).1 x.2).2⟩)
      invFun := fun y => ⟨fun l => Sum.elim y.1.1 y.2.1 (finSumFinEquiv.symm l),
        (mem_hodgeTateSpace_smL_iff _).2 ⟨by simpa using y.1.2, by simpa using y.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun l => by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective l
        rcases s with b | b <;> simp)
      right_inv := fun y => by ext <;> simp }
  exact E.finrank_eq.trans_le finrank_prod_le

theorem hasHT_smL_add {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {σ : PadicHodge.LRep p m}
    (hd : PadicHodge.IsHodgeTateLocal H (smL ρ σ)) (h₁ : PadicHodge.IsHodgeTateLocal H ρ) (h₂ : PadicHodge.IsHodgeTateLocal H σ) {γ : PadicHodge.Γ p}
    {M₁ M₂ : Multiset ℤ} (m₁ : PadicHodge.HasHT H ρ γ M₁) (m₂ : PadicHodge.HasHT H σ γ M₂) :
    PadicHodge.HasHT H (smL ρ σ) γ (M₁ + M₂) := by
  obtain ⟨M', c, w⟩ := hd.2 γ
  suffices M' = M₁ + M₂ from this ▸ w
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun a => ?_) ?_
  · rw [w a, Multiset.count_add, m₁ a, m₂ a]; exact finrank_hodgeTateSpace_smL_le H ρ σ γ a
  · rw [Multiset.card_add, m₁.card h₁, m₂.card h₂, c]

end ArtinGaloisProofs.B3approx
