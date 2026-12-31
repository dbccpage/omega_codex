import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
section
variable {D F V R : Type} [Group D] [Group F] [AddCommGroup V] [AddCommGroup R] {g n : ℕ}
def InitialProd (f : Fin n → D) (i : ℕ) : D := ((List.ofFn f).take i).prod
theorem initialProd_succ (f : Fin n → D) (i : Fin n) : InitialProd f (i + 1) = InitialProd f i * f i := by
  unfold InitialProd
  rw [List.prod_take_succ _ _ (by simp)]
  simp
theorem initialProd_zero (f : Fin n → D) : InitialProd f 0 = 1 := by simp [InitialProd]
theorem initialProd_top (f : Fin n → D) : InitialProd f n = (List.ofFn f).prod := by
  unfold InitialProd
  rw [List.take_of_length_le (by simp)]
theorem map_initialProd (π : D →* F) (f : Fin n → D) (f' : Fin n → F) (h : ∀ i, π (f i) = f' i) (i : ℕ) : π (InitialProd f i) = InitialProd f' i := by
  unfold InitialProd
  rw [map_list_prod, List.map_take, List.map_ofFn]
  congr 3
  funext i
  exact h i
theorem initialProd_mem (H : Subgroup D) (f : Fin n → D) (h : ∀ i : Fin n, InitialProd f i ∈ H → f i ∈ H) (i : ℕ) (hi : i ≤ n) : InitialProd f i ∈ H := by
  induction i with
  | zero => rw [initialProd_zero]; exact H.one_mem
  | succ i ih =>
    have h1 := ih (by omega)
    rw [initialProd_succ f ⟨i, hi⟩]
    exact H.mul_mem h1 (h ⟨i, hi⟩ h1)
def HandlePrefixWord (a b : Fin g → D) (i : ℕ) : D := InitialProd (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) i
def CuspPrefixWord (a b : Fin g → D) (c : Fin n → D) (k : ℕ) : D := HandlePrefixWord a b g * InitialProd c k
def DualGenerators (a b : Fin g → D) (c : Fin n → D) : (Fin g ⊕ Fin g) ⊕ Fin n → D
  | .inl (.inl i) => HandlePrefixWord a b i * a i * b i * (a i)⁻¹ * (HandlePrefixWord a b i)⁻¹
  | .inl (.inr i) => HandlePrefixWord a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ * (HandlePrefixWord a b i * a i)⁻¹
  | .inr k => CuspPrefixWord a b c k * c k * (CuspPrefixWord a b c k)⁻¹
theorem generators_mem_of_modified_mem (H : Subgroup D) (a b : Fin g → D) (c : Fin n → D) (h : ∀ s, DualGenerators a b c s ∈ H) :
    (∀ i, a i ∈ H) ∧ (∀ i, b i ∈ H) ∧ ∀ k, c k ∈ H := by
  have h1 : ∀ i : Fin g, HandlePrefixWord a b i ∈ H → a i ∈ H ∧ b i ∈ H := by
    intro i hw
    have e : a i * b i ∈ H := by
      have := H.mul_mem (H.mul_mem (H.inv_mem hw) (H.mul_mem (H.inv_mem (h (.inl (.inr i)))) (h (.inl (.inl i))))) hw
      convert this using 1
      simp only [DualGenerators]
      group
    have ea : a i ∈ H := by
      have := H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hw) (H.inv_mem (h (.inl (.inl i))))) hw) e
      convert this using 1
      simp only [DualGenerators]
      group
    exact ⟨ea, by simpa using H.mul_mem (H.inv_mem ea) e⟩
  have h2 : ∀ i ≤ g, HandlePrefixWord a b i ∈ H := initialProd_mem H _ fun i hw =>
    H.mul_mem (H.mul_mem (H.mul_mem (h1 i hw).1 (h1 i hw).2) (H.inv_mem (h1 i hw).1)) (H.inv_mem (h1 i hw).2)
  have h3 : ∀ k : Fin n, InitialProd c k ∈ H → c k ∈ H := by
    intro k hk
    have hv : CuspPrefixWord a b c k ∈ H := H.mul_mem (h2 g le_rfl) hk
    have := H.mul_mem (H.mul_mem (H.inv_mem hv) (h (.inr k))) hv
    convert this using 1
    simp only [DualGenerators]
    group
  exact ⟨fun i => (h1 i (h2 i i.2.le)).1, fun i => (h1 i (h2 i i.2.le)).2, fun k => h3 k (initialProd_mem H c h3 k k.2.le)⟩
theorem sum_fin_telescope_module (G : ℕ → V) : ∑ i : Fin n, (G (i + 1) - G i) = G n - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => G (i + 1) - G i), Finset.sum_range_sub]
theorem fox_cocycle_apply_surface_word (ρ : F → V →+ V) (hρ : ∀ x y v, ρ (x * y) v = ρ x (ρ y v)) (π : D →* F) (o : D → V)
    (ho : ∀ x y, o (x * y) = o x + ρ (π x) (o y)) (o1 : o 1 = 0) (a b : Fin g → D) (c : Fin n → D) (a' b' : Fin g → F) (c' : Fin n → F)
    (ha : ∀ i, π (a i) = a' i) (hb : ∀ i, π (b i) = b' i) (hc : ∀ i, π (c i) = c' i) :
    o (rel a b c) = (∑ i : Fin g, (ρ (HandlePrefixWord a' b' i) (o (a i)) - ρ (DualGenerators a' b' c' (.inl (.inl i))) (ρ (HandlePrefixWord a' b' i) (o (a i)))) +
      ∑ i : Fin g, (ρ (HandlePrefixWord a' b' i * a' i) (o (b i)) - ρ (DualGenerators a' b' c' (.inl (.inr i))) (ρ (HandlePrefixWord a' b' i * a' i) (o (b i))))) +
      ∑ k : Fin n, ρ (CuspPrefixWord a' b' c' k) (o (c k)) := by
  have hw : ∀ i, π (HandlePrefixWord a b i) = HandlePrefixWord a' b' i := map_initialProd π _ _ fun i => by simp [ha, hb]
  have hv : ∀ i, π (CuspPrefixWord a b c i) = CuspPrefixWord a' b' c' i := fun i => by rw [CuspPrefixWord, CuspPrefixWord, map_mul, hw, map_initialProd π c c' hc]
  have hi : ∀ x y, o (x * y⁻¹) = o x - ρ (π (x * y⁻¹)) (o y) := fun x y => by
    have := ho (x * y⁻¹) y
    rw [inv_mul_cancel_right] at this
    rw [this]; abel
  have t1 := sum_fin_telescope_module (n := g) fun i => o (HandlePrefixWord a b i)
  have t2 := sum_fin_telescope_module (n := n) fun i => o (CuspPrefixWord a b c i)
  have e0 : HandlePrefixWord a b 0 = 1 := initialProd_zero _
  have e1 : CuspPrefixWord a b c 0 = HandlePrefixWord a b g := by rw [CuspPrefixWord, initialProd_zero, mul_one]
  have e2 : CuspPrefixWord a b c n = rel a b c := by rw [CuspPrefixWord, HandlePrefixWord, initialProd_top, initialProd_top, rel]
  simp only [e0, e1, e2, o1, sub_zero] at t1 t2
  rw [← Finset.sum_add_distrib, ← sub_add_cancel (o (rel a b c)) (o (HandlePrefixWord a b g)), ← t2, ← t1, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : HandlePrefixWord a b (i + 1) = HandlePrefixWord a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹ := by
      rw [HandlePrefixWord, initialProd_succ, HandlePrefixWord]; group
    rw [this, hi, hi, ho, ho, ← hρ, ← hρ]
    simp only [DualGenerators, map_mul, map_inv, hw, ha, hb, inv_mul_cancel_right]
    abel
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : CuspPrefixWord a b c (i + 1) = CuspPrefixWord a b c i * c i := by
      rw [CuspPrefixWord, initialProd_succ, CuspPrefixWord, mul_assoc]
    rw [this, ho, hv]
    abel
theorem surfaceMeasureCocycleLemma_key (ρ : F → V →+ V) (hρ : ∀ x y v, ρ (x * y) v = ρ x (ρ y v)) (h1 : ∀ v, ρ 1 v = v) (O : F → V →+ R)
    (hO : ∀ x y v, O (x * y) v = O y v + O x (ρ y v)) (a b : Fin g → F) (c : Fin n → F) (hr : rel a b c = 1)
    (hc : ∀ k v, ρ (c k)⁻¹ v = v → O (c k)⁻¹ v = 0) (ξ : V) (ψ : (Fin g ⊕ Fin g) ⊕ Fin n → V)
    (ea : ∀ i : Fin g, ρ (HandlePrefixWord a b i) (ρ (a i) ξ - ξ) = -ψ (.inl (.inl i))) (eb : ∀ i : Fin g, ρ (HandlePrefixWord a b i * a i) (ρ (b i) ξ - ξ) = -ψ (.inl (.inr i)))
    (ec : ∀ k : Fin n, ρ (CuspPrefixWord a b c k) (ρ (c k) ξ - ξ) = ρ (DualGenerators a b c (.inr k)) (ψ (.inr k)) - ψ (.inr k)) :
    ∑ s, O (DualGenerators a b c s) (ψ s) = 0 := by
  have O1 : ∀ v, O 1 v = 0 := fun v => by
    have := hO 1 1 v
    rw [h1, mul_one] at this
    simpa using this
  let σ : F → V × R →+ V × R := fun x => AddMonoidHom.mk' (fun z => (ρ x z.1, z.2 + O x z.1)) fun z z' => by
    ext
    · simp
    · simp; abel
  have hs : ∀ x z, σ x z = (ρ x z.1, z.2 + O x z.1) := fun _ _ => rfl
  have hσ : ∀ x y z, σ (x * y) z = σ x (σ y z) := fun x y z => by simp [hs, hρ, hO, add_assoc]
  have σ1 : ∀ z, σ 1 z = z := fun z => by simp [hs, h1, O1]
  have fx := fox_cocycle_apply_surface_word σ hσ (MonoidHom.id F) (fun x => σ x (ξ, 0) - (ξ, 0)) (fun x y => by simp [hσ]) (by simp [σ1]) a b c a b c
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [hr, σ1, sub_self] at fx
  have fy := congrArg Prod.snd fx
  simp only [Prod.snd_add, Prod.snd_sum, Prod.snd_zero] at fy
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, fy]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hs, Prod.fst_sub, Prod.snd_sub, ea, map_neg]
      abel
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hs, Prod.fst_sub, Prod.snd_sub, eb, map_neg]
      abel
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e := ec k
    simp only [DualGenerators] at e ⊢
    generalize CuspPrefixWord a b c k = w at e ⊢
    generalize ψ (.inr k) = y at e ⊢
    have q : ρ (c k) (ρ w⁻¹ y - ξ) = ρ w⁻¹ y - ξ := by
      have := congrArg (ρ w⁻¹) e
      rw [← hρ, inv_mul_cancel, h1, map_sub, ← hρ, show w⁻¹ * (w * c k * w⁻¹) = c k * w⁻¹ by group, hρ] at this
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub, this]
    have q' : ρ (c k)⁻¹ (ρ w⁻¹ y - ξ) = ρ w⁻¹ y - ξ := by
      conv_lhs => rw [← q, ← hρ, inv_mul_cancel, h1]
    have q2 := hO (c k) (c k)⁻¹ (ρ w⁻¹ y - ξ)
    rw [mul_inv_cancel, O1, hc k _ q', q', zero_add, map_sub, eq_comm, sub_eq_zero] at q2
    have q3 := hO w w⁻¹ y
    rw [mul_inv_cancel, O1] at q3
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub] at q
    simp only [hs, Prod.fst_sub, Prod.snd_sub]
    rw [hO, hO, q2, ← q, map_sub, eq_neg_of_add_eq_zero_left q3.symm]
    abel
end
end ProPGrothendieck.CuspidalExtension
