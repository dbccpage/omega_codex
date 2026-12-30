import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.FrobeniusMean
import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.Main
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.BaseChangeForAll
open ComplexPowerSumRoots FrobeniusMeanData
variable {E : Type} [Field E] {G : Type} [Group G] {k : ℕ}
def tw {α β : Fin k → Type} (M : (s : Fin k) → Matrix (α s) (β s) E) : Matrix ((s : Fin k) → α s) ((s : Fin k) → β s) E := Matrix.of fun u v => ∏ s, M s (u s) (v s)
theorem tw_mul {α β γ : Fin k → Type} [∀ s, Fintype (β s)] (M : (s : Fin k) → Matrix (α s) (β s) E) (M' : (s : Fin k) → Matrix (β s) (γ s) E) :
    tw M * tw M' = tw fun s => M s * M' s := by
  ext u v
  simp only [tw, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]; simp
theorem tw_one {α : Fin k → ℕ} : (tw fun s => (1 : Matrix (Fin (α s)) (Fin (α s)) E)) = 1 := by
  ext u v
  simp only [tw, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, funext_iff]; simp

theorem lower {I : Type} {δ : I → ℕ} (τ : (i : I) → G → Matrix (Fin (δ i)) (Fin (δ i)) E) (N : Subgroup G) (hk : ∀ i, k ≤ δ i) (w w' : Fin k → I) :
    Nat.card {σ : Equiv.Perm (Fin k) // w ∘ σ = w'} ≤ Module.finrank E (SubgroupIntertwiners N (fun g => tw fun s => τ (w s) g) fun g => tw fun s => τ (w' s) g) := by
  let e : {σ : Equiv.Perm (Fin k) // w ∘ σ = w'} → SubgroupIntertwiners N (fun g => tw fun s => τ (w s) g) fun g => tw fun s => τ (w' s) g := fun σ =>
    ⟨Matrix.of fun a' a => if ∀ s, (a' s : ℕ) = a (σ.1 s) then 1 else 0, by
      obtain ⟨σ, rfl⟩ := σ
      intro h _
      ext a' a
      let q := (Equiv.piCongrLeft (fun t => Fin (δ (w t))) σ).symm
      have hq : ∀ (y : (s : Fin k) → Fin (δ ((w ∘ σ) s))) (x : (s : Fin k) → Fin (δ (w s))), (∀ s, (y s : ℕ) = x (σ s)) ↔ y = q x := fun y x =>
        ⟨fun h => funext fun s => Fin.ext (h s), fun h s => by rw [h]; rfl⟩
      obtain ⟨x, rfl⟩ := q.surjective a'
      simp only [Matrix.mul_apply, Matrix.of_apply, hq]
      refine (Fintype.sum_eq_single (q a) fun y hy => mul_eq_zero_of_right _ (if_neg hy)).trans (Eq.trans ?_
        (Fintype.sum_eq_single x fun y hy => mul_eq_zero_of_left (if_neg fun e => hy (q.injective e).symm) _).symm)
      exact ((congrArg _ (if_pos rfl)).trans (mul_one _)).trans ((Equiv.prod_comp σ fun t => τ (w t) h (x t) (a t)).trans
        ((congrArg (· * _) (if_pos rfl)).trans (one_mul _)).symm)⟩
  rw [Nat.card_eq_fintype_card]
  refine LinearIndependent.fintype_card_le_finrank (b := e) (Fintype.linearIndependent_iff.2 fun c hc σ => ?_)
  have := congrFun (congrFun (congrArg Subtype.val hc) fun s => ⟨σ.1 s, (σ.1 s).2.trans_le (hk _)⟩) fun s => ⟨s, s.2.trans_le (hk _)⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, e, Matrix.of_apply, smul_eq_mul] at this
  rw [Finset.sum_eq_single σ (fun τ _ hτ => by rw [if_neg fun h => hτ (Subtype.ext (Equiv.ext fun s => Fin.ext (h s).symm)), mul_zero]) (by simp)] at this
  simpa using this

theorem upper {ι κ B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype B] (N : Subgroup G) (Φ : G → Matrix ι ι E) (ρ : B → G → Matrix κ κ E)
    (P : B → Matrix ι κ E) (P' : B → Matrix κ ι E) (h1 : ∀ b, P' b * P b = 1) (h0 : ∀ b b', b ≠ b' → P' b * P b' = 0)
    (h2 : ∀ b, ∀ h ∈ N, Φ h * P b = P b * ρ b h ∧ P' b * Φ h = ρ b h * P' b) :
    ∑ x : B × B, Module.finrank E (SubgroupIntertwiners N (ρ x.1) (ρ x.2)) ≤ Module.finrank E (SubgroupIntertwiners N Φ Φ) := by
  rw [← Module.finrank_pi_fintype]
  let r : SubgroupIntertwiners N Φ Φ →ₗ[E] (x : B × B) → SubgroupIntertwiners N (ρ x.1) (ρ x.2) :=
    { toFun := fun X x => ⟨P' x.2 * X.1 * P x.1, fun h hh => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← (h2 _ h hh).2, Matrix.mul_assoc _ (P x.1), ← (h2 _ h hh).1, Matrix.mul_assoc _ _ X.1, X.2 h hh]
        simp only [Matrix.mul_assoc]⟩
      map_add' := fun X Y => funext fun x => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => funext fun x => Subtype.ext (by simp) }
  refine LinearMap.finrank_le_finrank_of_surjective (f := r) fun Y => ⟨⟨∑ x : B × B, P x.2 * (Y x).1 * P' x.1, Submodule.sum_mem _ fun x _ h hh => ?_⟩, funext fun x => Subtype.ext ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (h2 _ h hh).1, Matrix.mul_assoc _ (P' x.1), (h2 _ h hh).2, Matrix.mul_assoc _ _ (Y x).1, (Y x).2 h hh]
    simp only [Matrix.mul_assoc]
  · show P' x.2 * (∑ y : B × B, P y.2 * (Y y).1 * P' y.1) * P x.1 = _
    have : ∀ y : B × B, P' x.2 * (P y.2 * (Y y).1 * P' y.1) * P x.1 = (P' x.2 * P y.2) * (Y y).1 * (P' y.1 * P x.1) := fun y => by simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_sum, Matrix.sum_mul, this]
    rw [Finset.sum_eq_single x _ (by simp), h1, h1, Matrix.one_mul, Matrix.mul_one]
    intro y _ hy
    by_cases e : y.1 = x.1
    · rw [h0 x.2 y.2 fun e' => hy (Prod.ext e e'.symm)]; simp
    · rw [h0 _ _ e]; simp

theorem isSemisimpleRing_adjoin_range_of_intertwining {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (N : Subgroup G) (Φ : G → Matrix ι ι E) (ρ : N → Matrix κ κ E)
    (P : Matrix ι κ E) (P' : Matrix κ ι E) (h1 : P' * P = 1) (h2 : ∀ h : N, Φ h * P = P * ρ h) (hs : IsSemisimpleRing (Algebra.adjoin E (Φ '' N))) :
    IsSemisimpleRing (Algebra.adjoin E (Set.range ρ)) := by
  have h3 : ∀ h : N, P' * Φ h * P = ρ h := fun h => by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h4 : ∀ x ∈ Algebra.adjoin E (Φ '' N), x * P = P * (P' * x * P) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨h, hh, rfl⟩ := hx; rw [h3 ⟨h, hh⟩, h2 ⟨h, hh⟩]
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, h1]
    | add x y _ _ hx hy => simp only [Matrix.add_mul, Matrix.mul_add, ← hx, ← hy]
    | mul x y _ _ hx hy =>
      have : P' * (x * y) * P = P' * x * P * (P' * y * P) := by rw [Matrix.mul_assoc _ P, ← hy]; simp only [Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc P, ← hx, Matrix.mul_assoc x P, ← hy, Matrix.mul_assoc]
  let f : Algebra.adjoin E (Φ '' N) →ₐ[E] Matrix κ κ E :=
    { toFun := fun x => P' * x.1 * P
      map_one' := by simp [h1]
      map_mul' := fun x y => by rw [Matrix.mul_assoc _ P, ← h4 _ y.2]; simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.add_mul, Matrix.mul_add]
      commutes' := fun r => by simp [Algebra.algebraMap_eq_smul_one, h1] }
  have : f.range = Algebra.adjoin E (Set.range ρ) := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1
    ext y
    exact ⟨by rintro ⟨⟨x, _⟩, ⟨h, hh, rfl⟩, rfl⟩; exact ⟨⟨h, hh⟩, (h3 _).symm⟩,
      by rintro ⟨h, rfl⟩; exact ⟨⟨Φ h, Algebra.subset_adjoin ⟨h, h.2, rfl⟩⟩, ⟨h, h.2, rfl⟩, h3 h⟩⟩
  rw [← this]
  exact RingHom.isSemisimpleRing_of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective

def cnt {n : ℕ} (c : Fin n → ℕ) (ω : Fin k → Fin n) : ℕ := ∑ x : ((s : Fin k) → Fin (c (ω s))) × ((s : Fin k) → Fin (c (ω s))),
  Nat.card {σ : Equiv.Perm (Fin k) // (fun s => (⟨ω s, x.1 s⟩ : (o : Fin n) × Fin (c o))) ∘ σ = fun s => ⟨ω s, x.2 s⟩}

theorem dens {r : ℕ} [Fact r.Prime] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G) [CompactSpace N] {n : ℕ} {d D c : Fin n → ℕ}
    (Φ : (o : Fin n) → G →* Matrix (Fin (d o)) (Fin (d o)) (PadicAlgCl r)) (ρ : (i : (o : Fin n) × Fin (c o)) → N →* Matrix (Fin (D i.1)) (Fin (D i.1)) (PadicAlgCl r))
    (P : (o : Fin n) → Fin (c o) → Matrix (Fin (d o)) (Fin (D o)) (PadicAlgCl r)) (P' : (o : Fin n) → Fin (c o) → Matrix (Fin (D o)) (Fin (d o)) (PadicAlgCl r))
    (h1 : ∀ o b, P' o b * P o b = 1) (h0 : ∀ o b b', b ≠ b' → P' o b * P o b' = 0)
    (h2 : ∀ o b (h : N), Φ o h * P o b = P o b * ρ ⟨o, b⟩ h ∧ P' o b * Φ o h = ρ ⟨o, b⟩ h * P' o b)
    (hc : ∀ i, Continuous (ρ i)) (hE : ∃ E : IntermediateField ℚ_[r] (PadicAlgCl r), FiniteDimensional ℚ_[r] E ∧ ∀ i g a b, ρ i g a b ∈ E)
    (hd : ∀ i, (Set.range fun g => (ρ i g).det).Finite) (hD : ∀ o, 12 ≤ D o)
    (hs : ∀ (k : ℕ) (ω : Fin k → Fin n), IsSemisimpleRing (Algebra.adjoin (PadicAlgCl r) (LarsenMatrixCoefficients.wd Φ ω '' N)))
    (hr : ∀ k ≤ 12, ∀ ω : Fin k → Fin n, Module.finrank (PadicAlgCl r) (SubgroupIntertwiners N (LarsenMatrixCoefficients.wd Φ ω) (LarsenMatrixCoefficients.wd Φ ω)) = cnt c ω)
    (F : MvPolynomial ((o : Fin n) × Fin (c o) × Fin (D o) × Fin (D o)) (PadicAlgCl r))
    (hF : ∀ h : N, MvPolynomial.eval (fun x => ρ ⟨x.1, x.2.1⟩ h x.2.2.1 x.2.2.2) F = 0)
    (s : (o : Fin n) → Fin (c o) → Matrix (Fin (D o)) (Fin (D o)) (PadicAlgCl r)) (hs1 : ∀ o b, (s o b).det = 1) :
    MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2.1 x.2.2.2) F = 0 := by
  let e := (Fintype.equivFin ((o : Fin n) × Fin (c o))).symm
  let q : ((j : Fin _) × Fin (D (e j).1) × Fin (D (e j).1)) ≃ ((i : (o : Fin n) × Fin (c o)) × Fin (D i.1) × Fin (D i.1)) :=
    Equiv.sigmaCongrLeft (β := fun i : (o : Fin n) × Fin (c o) => Fin (D i.1) × Fin (D i.1)) e
  have hq : ∀ m : (i : (o : Fin n) × Fin (c o)) → Matrix (Fin (D i.1)) (Fin (D i.1)) (PadicAlgCl r),
      MvPolynomial.eval (fun x => m (e x.1) x.2.1 x.2.2) (MvPolynomial.rename (fun x => q.symm ⟨⟨x.1, x.2.1⟩, x.2.2⟩) F) =
        MvPolynomial.eval (fun x => m ⟨x.1, x.2.1⟩ x.2.2.1 x.2.2.2) F := by
    intro m
    rw [MvPolynomial.eval_rename]
    congr 2
    ext x
    exact congrArg (fun y : (i : (o : Fin n) × Fin (c o)) × Fin (D i.1) × Fin (D i.1) => m y.1 y.2.1 y.2.2) (q.apply_symm_apply _)
  rw [← hq fun i => s i.1 i.2]
  obtain ⟨E, hE, hE'⟩ := hE
  refine LocalSystemEquidistribution.larsen_alternative_holds r N _ (fun j => D (e j).1) (fun j => ρ (e j)) (fun j => hc _) ⟨E, hE, fun j => hE' _⟩ (fun j => hd _) (fun k w => ⟨?_, fun hk => ?_⟩) ⊤ _ isOpen_univ
    (fun g _ => (hq fun i => ρ i g).trans (hF g)) (fun j => s (e j).1 (e j).2) fun j => hs1 _ _
  · refine isSemisimpleRing_adjoin_range_of_intertwining N _ _ (tw fun t => P _ (e (w t)).2) (tw fun t => P' _ (e (w t)).2) (by rw [tw_mul]; simp only [h1, tw_one]) (fun h => ?_) (hs k fun t => (e (w t)).1)
    exact (tw_mul _ _).trans ((congrArg tw (funext fun t => (h2 _ _ h).1)).trans (tw_mul _ _).symm)
  · let ω := fun t => (e (w t)).1
    let τ : (i : (o : Fin n) × Fin (c o)) → G → Matrix (Fin (D i.1)) (Fin (D i.1)) (PadicAlgCl r) := fun i g => if h : g ∈ N then ρ i ⟨g, h⟩ else 0
    have hu := upper N (LarsenMatrixCoefficients.wd Φ ω) (fun (β : (t : Fin k) → Fin (c (ω t))) g => tw fun t => τ ⟨ω t, β t⟩ g) (fun β => tw fun t => P _ (β t)) (fun β => tw fun t => P' _ (β t))
      (fun β => by rw [tw_mul]; simp only [h1, tw_one])
      (fun β β' hb => by
        obtain ⟨t, ht⟩ := Function.ne_iff.1 hb
        rw [tw_mul]; ext u v
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [h0 _ _ _ ht]))
      fun β h hh => by
        simp only [τ, dif_pos hh]
        exact ⟨(tw_mul _ _).trans ((congrArg tw (funext fun t => (h2 _ _ ⟨h, hh⟩).1)).trans (tw_mul _ _).symm),
          (tw_mul _ _).trans ((congrArg tw (funext fun t => (h2 _ _ ⟨h, hh⟩).2)).trans (tw_mul _ _).symm)⟩
    rw [hr k hk] at hu
    have hl := fun (x : ((s : Fin k) → Fin (c (ω s))) × ((s : Fin k) → Fin (c (ω s)))) (_ : x ∈ Finset.univ) =>
      lower τ N (fun i => hk.trans (hD i.1)) (fun s => ⟨ω s, x.1 s⟩) fun s => ⟨ω s, x.2 s⟩
    have := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) hu) (fun t => (e (w t)).2, fun t => (e (w t)).2) (Finset.mem_univ _)
    rw [← Subalgebra.finrank_toSubmodule]
    refine Eq.trans ?_ (this.symm.trans (Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)))
    · refine congrArg (fun S : Submodule _ _ => Module.finrank (PadicAlgCl r) S) (Submodule.ext fun X => ?_)
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_range, Subtype.forall]
      refine forall₂_congr fun h hh => ?_
      simp only [τ, dif_pos hh]; rfl
    · exact e.injective.comp_left.eq_iff (a := w ∘ σ) (b := w)
end PadicSections.G.FunctionFieldLanglands.BaseChangeForAll
