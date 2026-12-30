import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.CentralElement
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IdempotentSplitting
open CentralElement₂
variable {k G : Type} [Field k] [CharZero k] [Group G] [Fintype G]
theorem eig [IsAlgClosed k] {N : Subgroup G} {ψ : G → k} {s : MonoidAlgebra k G} (m : IsCharacterIdempotent N ψ s) (a : G) (ha : cj a s = s) (v : MonoidAlgebra k G)
    (hv : ∀ φ t, IsCharacterIdempotent (Subgroup.closure (insert a (N : Set G))) φ t → s * t = t → t * s = t → t * v = 0) : s * v = 0 := by
  by_contra h0
  set A := Subgroup.closure (insert a (N : Set G))
  have haA : a ∈ A := Subgroup.subset_closure (Set.mem_insert _ _)
  have hNA : ∀ h ∈ N, h ∈ A := fun h hh => Subgroup.subset_closure (Set.mem_insert_of_mem _ hh)
  let V : Submodule k (MonoidAlgebra k G) :=
    { carrier := {w | s * w = w ∧ ∀ φ t, IsCharacterIdempotent A φ t → s * t = t → t * s = t → t * w = 0}
      add_mem' := fun h h' => ⟨by rw [mul_add, h.1, h'.1], fun φ t a b c => by rw [mul_add, h.2 φ t a b c, h'.2 φ t a b c, add_zero]⟩
      zero_mem' := ⟨mul_zero _, fun _ _ _ _ _ => mul_zero _⟩
      smul_mem' := fun c _ h => ⟨by rw [mul_smul_comm, h.1], fun φ t a b c => by rw [mul_smul_comm, h.2 φ t a b c, smul_zero]⟩ }
  have hsa : s * u k a = u k a * s := by rw [← groupAlgebraConj_mul_of, ha]
  have hV : ∀ w ∈ V, LinearMap.mulLeft k (u k a) w ∈ V := fun w hw =>
    ⟨by rw [LinearMap.mulLeft_apply, ← mul_assoc, hsa, mul_assoc, hw.1],
     fun φ t x y z => by rw [LinearMap.mulLeft_apply, ← mul_assoc, x.right haA, smul_mul_assoc, hw.2 φ t x y z, smul_zero]⟩
  have : Nontrivial V := ⟨⟨s * v, by rw [← mul_assoc, m.idem], fun φ t x y z => by rw [← mul_assoc, z, hv φ t x y z]⟩, 0,
    fun h => h0 (congrArg Subtype.val h)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((LinearMap.mulLeft k (u k a)).restrict hV)
  obtain ⟨⟨w, hw⟩, hw1⟩ := hc.exists_hasEigenvector
  have w0 : w ≠ 0 := fun h => hw1.2 (Subtype.ext h)
  have hc' : u k a * w = c • w := congrArg Subtype.val hw1.apply_eq_smul
  have hN : ∀ h ∈ N, u k h * w = ψ h • w := fun h hh => by
    rw [← hw.1, ← mul_assoc, m.left hh, smul_mul_assoc]
  have hA : ∀ x, ∃ c : k, x ∈ A → u k x * w = c • w := by
    intro x
    by_cases hx : x ∈ A
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    suffices ∃ c : k, u k x * w = c • w from this.imp fun _ h _ => h
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      exacts [⟨c, hc'⟩, ⟨_, hN x hx⟩]
    | one => exact ⟨1, by rw [map_one, one_mul, one_smul]⟩
    | mul x y _ _ h1 h2 =>
      obtain ⟨c1, h1⟩ := h1
      obtain ⟨c2, h2⟩ := h2
      exact ⟨c2 * c1, by rw [map_mul, mul_assoc, h2, mul_smul_comm, h1, smul_smul]⟩
    | inv x _ h1 =>
      obtain ⟨c1, h1⟩ := h1
      have h2 : w = c1 • (u k x⁻¹ * w) := by rw [← mul_smul_comm, ← h1, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      have h3 : c1 ≠ 0 := fun h => w0 (by rw [h2, h, zero_smul])
      exact ⟨c1⁻¹, by rw [eq_inv_smul_iff₀ h3, ← h2]⟩
  choose φ hφ using hA
  obtain ⟨t, ht⟩ := ex A φ (smul_left_injective k w0 (by simp only [← hφ 1 A.one_mem, map_one, one_mul, one_smul]))
    fun g hg h hh => smul_left_injective k w0 (by
      show φ (g * h) • w = (φ g * φ h) • w
      rw [← hφ _ (A.mul_mem hg hh), map_mul, mul_assoc, hφ h hh, mul_smul_comm, hφ g hg, smul_smul, mul_comm])
  have e : ∀ h ∈ N, φ h = ψ h := fun h hh => smul_left_injective k w0 ((hφ h (hNA h hh)).symm.trans (hN h hh))
  exact w0 ((ht.fixl hφ).symm.trans (hw.2 φ t ht (m.fixl fun h hh => by rw [ht.left (hNA h hh), e h hh])
    (m.mul_characterIdempotent_eq_self fun h hh => by rw [ht.right (hNA h hh), e h hh])))
def IsCharacterIdempotentOfLevel (n : ℕ) (s : MonoidAlgebra k G) : Prop := ∃ H φ, IsCharacterIdempotent H φ s ∧ (n ≤ Nat.card H ∨ ∀ g, cj g s = s → g ∈ H)
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotentOfLevel.conj {n : ℕ} {s : MonoidAlgebra k G} (h : IsCharacterIdempotentOfLevel n s) (g : G) : IsCharacterIdempotentOfLevel n (cj g s) := by
  obtain ⟨H, φ, m, h⟩ := h
  have hH : ∀ x, x ∈ H.comap (MulAut.conj g⁻¹).toMonoidHom ↔ g⁻¹ * x * g ∈ H := fun x => by simp
  obtain ⟨c, m'⟩ := m.conj g hH
  refine ⟨_, _, m', h.imp (fun h => c ▸ h) fun h x hx => (hH x).2 (h _ ?_)⟩
  rw [← groupAlgebraConj_conj, ← groupAlgebraConj_conj, hx, groupAlgebraConj_conj, inv_mul_cancel, groupAlgebraConj_one]
theorem step [IsAlgClosed k] [Group.IsNilpotent G] {n : ℕ} {s : MonoidAlgebra k G} (h : IsCharacterIdempotentOfLevel n s) : ∃ T : Set (MonoidAlgebra k G),
    (∀ t ∈ T, IsCharacterIdempotentOfLevel (n + 1) t ∧ s * t = t ∧ t * s = t ∧ (∀ g, cj g s = s → cj g t ∈ T) ∧ ∀ t' ∈ T, t ≠ t' → t * t' = 0) ∧
    ∀ v, (∀ t ∈ T, t * v = 0) → s * v = 0 := by
  obtain ⟨N, ψ, m, h⟩ := h
  by_cases hg : ∀ g, cj g s = s → g ∈ N
  · refine ⟨{s}, ?_, fun v hv => hv s rfl⟩
    rintro t rfl
    exact ⟨⟨N, ψ, m, .inr hg⟩, m.idem, m.idem, fun g h => h, fun t' ht' h => absurd ht'.symm h⟩
  have h := h.resolve_right hg
  let K : Subgroup G :=
    { carrier := {g | cj g s = s}
      mul_mem' := fun {a b} (ha : cj a s = s) (hb : cj b s = s) => show cj _ s = s by rw [← groupAlgebraConj_conj, hb, ha]
      one_mem' := groupAlgebraConj_one s
      inv_mem' := fun {a} (ha : cj a s = s) => show cj _ s = s by conv_lhs => rw [← ha, groupAlgebraConj_conj, inv_mul_cancel, groupAlgebraConj_one] }
  have hn : ∀ g ∈ K, ∀ x ∈ N, g * x * g⁻¹ ∈ N := fun g hg x hx => by
    have h1 := coeff_groupAlgebraConj g⁻¹ x s
    rw [show cj g⁻¹ s = s from K.inv_mem hg, inv_inv] at h1
    rw [← m.supp, ← h1, m.supp]; exact hx
  obtain ⟨a, haK, haN, ha⟩ := grp N K hn hg
  set A := Subgroup.closure (insert a (N : Set G))
  have haA : a ∈ A := Subgroup.subset_closure (Set.mem_insert _ _)
  have hNA : ∀ h ∈ N, h ∈ A := fun h hh => Subgroup.subset_closure (Set.mem_insert_of_mem _ hh)
  have hA : ∀ g ∈ K, ∀ x ∈ A, g⁻¹ * x * g ∈ A := fun g hg => by
    have : A ≤ A.comap (MulAut.conj g⁻¹).toMonoidHom := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x (rfl | hx)
      · simpa using A.mul_mem haA (hNA _ (ha g hg))
      · simpa using hNA _ (hn _ (K.inv_mem hg) x hx)
    intro x hx
    simpa using this hx
  have hc : n + 1 ≤ Nat.card A := by
    refine Nat.succ_le_of_lt (h.trans_lt (lt_of_not_ge fun h1 => haN ?_))
    rw [Subgroup.eq_of_le_of_card_ge (show N ≤ A from hNA) h1]; exact haA
  refine ⟨{t | ∃ φ, IsCharacterIdempotent A φ t ∧ s * t = t ∧ t * s = t}, ?_, fun v hv => eig m a haK v fun φ t x y z => hv t ⟨φ, x, y, z⟩⟩
  rintro t ⟨φ, x, y, z⟩
  refine ⟨⟨A, φ, x, .inl hc⟩, y, z, fun g hg => ⟨_, (x.conj g fun b => ⟨hA g hg b, fun hb => ?_⟩).2, ?_, ?_⟩, ?_⟩
  · simpa [mul_assoc] using hA _ (K.inv_mem hg) _ hb
  · conv_lhs => rw [← hg, groupAlgebraConj_mul, y]
  · conv_lhs => rw [← hg, groupAlgebraConj_mul, z]
  · rintro t' ⟨φ', x', -⟩ h; exact x.orth x' h
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.IdempotentSplitting
