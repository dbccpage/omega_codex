import Mathlib
noncomputable section
open Matrix
namespace ArtinSoluble.Jacquet
variable {n K : Type} [Fintype n] [DecidableEq n] [Field K] {i j k l : n}

def el (i j : n) (b : K) : GL n K := if h : i = j then 1 else
  ⟨transvection i j b, transvection i j (-b), by simp [transvection_mul_transvection_same _ _ h],
    by simp [transvection_mul_transvection_same _ _ h]⟩

def diag : (n → Kˣ) →* GL n K := (Units.map (diagonalRingHom n K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

def dg (k : n) (s : Kˣ) : GL n K := diag (Pi.mulSingle k s)

theorem coe_elementary_eq_transvection (h : i ≠ j) (b : K) : (el i j b).val = transvection i j b := by simp [el, h]
theorem coe_diag (t : n → Kˣ) : (diag t).val = diagonal fun i => (t i : K) := rfl

theorem elementary_add (i j : n) (a b : K) : el i j (a + b) = el i j a * el i j b := by
  by_cases h : i = j
  · simp [el, h]
  · exact Units.ext (by simp [coe_elementary_eq_transvection h, transvection_mul_transvection_same _ _ h])

@[simp] theorem elementary_zero₂ (i j : n) : el i j (0 : K) = 1 := by simpa using elementary_add i j (0 : K) 0

def act (g : GL n K) (x : n → K) : n → K := x ᵥ* g.val

theorem act_ext {g h : GL n K} (e : ∀ x m, act g x m = act h x m) : g = h := by
  ext a b; simpa [act] using e (Pi.single a 1) b
theorem act_mul (g h : GL n K) (x) : act (g * h) x = act h (act g x) := by simp [act]
theorem act_elementary₂ (h : i ≠ j) (b : K) (x m) : act (el i j b) x m = if m = j then x j + x i * b else x m := by
  rw [act, coe_elementary_eq_transvection h, transvection, vecMul_add, vecMul_one]
  split_ifs with e
  · simp [e, vecMul, dotProduct, single_apply]
  · simp [Ne.symm e, vecMul, dotProduct]
theorem act_diag (t : n → Kˣ) (x m) : act (diag t) x m = x m * t m := by simp [act, coe_diag, vecMul_diagonal]
theorem act_diagonal_single (s : Kˣ) (x m) : act (dg k s) x m = if m = k then x k * s else x m := by
  rw [dg, act_diag]; split_ifs with e <;> simp [e]

theorem elementary_comm (h : i ≠ j) (h' : k ≠ l) (a : k ≠ j) (a' : l ≠ i) (b c : K) : el k l c * el i j b = el i j b * el k l c :=
  act_ext fun x m => by simp only [act_mul, act_elementary₂ h, act_elementary₂ h']; grind
theorem elementary_commutator_left (h : i ≠ j) (h' : k ≠ i) (a : k ≠ j) (b c : K) : el k i c * el i j b = el i j b * el k i c * el k j (c * b) :=
  act_ext fun x m => by simp only [act_mul, act_elementary₂ h, act_elementary₂ h', act_elementary₂ a]; grind
theorem elementary_commutator_right (h : i ≠ j) (h' : j ≠ l) (a : i ≠ l) (b c : K) : el j l c * el i j b = el i j b * el j l c * el i l (-(b * c)) :=
  act_ext fun x m => by simp only [act_mul, act_elementary₂ h, act_elementary₂ h', act_elementary₂ a]; grind
theorem elementary_mul_elementary_opposite (h : i ≠ j) {b c : K} {s : Kˣ} (e : s = 1 + b * c) :
    el j i c * el i j b = el i j (b / s) * dg i s⁻¹ * dg j s * el j i (c / s) :=
  act_ext fun x m => by have := s.ne_zero; simp only [act_mul, act_elementary₂ h, act_elementary₂ h.symm, act_diagonal_single, Units.val_inv_eq_inv_val]; grind
theorem diag_mul_elementary (h : i ≠ j) (t : n → Kˣ) (b : K) : diag t * el i j b = el i j (b / (t j / t i : K)) * diag t :=
  act_ext fun x m => by have := (t i).ne_zero; have := (t j).ne_zero; simp only [act_mul, act_elementary₂ h, act_diag]; grind

def refl (i j : n) (β : K) : GL n K := el j i (-β⁻¹) * el i j β * el j i (-β⁻¹)

variable {β : K}
theorem act_refl (h : i ≠ j) (h0 : β ≠ 0) (x m) : act (refl i j β) x m = if m = j then x i * β else if m = i then -x j / β else x m := by
  simp only [refl, act_mul, act_elementary₂ h, act_elementary₂ h.symm]; grind
theorem elementary_mul_reflection (h : i ≠ j) (h0 : β ≠ 0) (b : K) : el i j (β * b) * refl i j β = refl i j β * el j i (β⁻¹ * -b) :=
  act_ext fun x m => by simp only [act_mul, act_elementary₂ h, act_elementary₂ h.symm, act_refl h h0]; grind
theorem elementary_swap_mul_reflection (h : i ≠ j) (h0 : β ≠ 0) (b : K) : el j i (β⁻¹ * b) * refl i j β = refl i j β * el i j (β * -b) :=
  act_ext fun x m => by simp only [act_mul, act_elementary₂ h, act_elementary₂ h.symm, act_refl h h0]; grind
theorem diag_refl (h : i ≠ j) (h0 : β ≠ 0) (t : n → Kˣ) : diag t * refl i j β = refl i j β * diag (t ∘ Equiv.swap i j) :=
  act_ext fun x m => by simp only [act_mul, act_diag, act_refl h h0, Function.comp, Equiv.swap_apply_def]; grind

theorem mem_of_entries (P : n → n → AddSubgroup K) (mul : ∀ k l m, ∀ a ∈ P k l, ∀ b ∈ P l m, a * b ∈ P k m)
    (one : ∀ k, 1 ∉ P k k) (div : ∀ k l s, s - 1 ∈ P k k → ∀ a ∈ P k l, a / s ∈ P k l) (H : Subgroup (GL n K))
    (hel : ∀ k l, k ≠ l → ∀ b ∈ P k l, el k l b ∈ H) (hdg : ∀ k (s : Kˣ), (s : K) - 1 ∈ P k k → dg k s ∈ H)
    {g : GL n K} (hg : ∀ k l, g.val k l - (1 : Matrix n n K) k l ∈ P k l) : g ∈ H := by
  have ne k (s : K) (h : s - 1 ∈ P k k) : s ≠ 0 := fun e => one k (by simpa [e] using h)
  obtain ⟨s, hs⟩ : ∃ s : Finset n, ∀ k ∉ s, ∀ l, g.val k l = (1 : Matrix n n K) k l := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing g with
  | empty => convert H.one_mem; ext k l; exact hs k (by simp) l
  | insert k s _ ih =>
  obtain ⟨t, ht⟩ : ∃ t : Finset n, ∀ l ∉ t, g.val k l = (1 : Matrix n n K) k l := ⟨.univ, by simp⟩
  induction t using Finset.induction generalizing g with
  | empty => exact ih hg fun a ha l => if e : a = k then e ▸ ht l (by simp) else hs a (by simp [e, ha]) l
  | insert l t _ ih' =>
  have hk : g.val k k - 1 ∈ P k k := by simpa using hg k k
  obtain ⟨b, hb, e⟩ : ∃ b ∈ P k l, g.val k l + g.val k k * b = (1 : Matrix n n K) k l :=
    ⟨_, div k l _ hk _ (neg_mem (hg k l)), by rw [mul_div_cancel₀ _ (ne k _ hk)]; ring⟩
  obtain ⟨u, hu, eu⟩ : ∃ u ∈ H, ∀ a m, (g * u).val a m = if m = l then g.val a l + g.val a k * b else g.val a m := by
    rcases eq_or_ne k l with rfl | h
    · exact ⟨dg k (.mk0 (1 + b) (ne k _ (by simpa))), hdg _ _ (by simpa), fun a m => (act_diagonal_single _ (g.val a) m).trans (by simp [mul_add])⟩
    · exact ⟨_, hel k l h b hb, fun a => act_elementary₂ h b (g.val a)⟩
  refine (H.mul_mem_cancel_right hu).1 (ih' (fun a m => ?_) (fun a ha m => ?_) fun m hm => ?_) <;> rw [eu] <;> split_ifs with h
  · rw [h, add_sub_right_comm, ← sub_add_cancel (g.val a k) ((1 : Matrix n n K) a k), add_mul]
    exact add_mem (hg a l) (add_mem (mul _ _ _ _ (hg a k) b hb) (by by_cases e : a = k <;> simp [one_apply, e, hb]))
  · exact hg a m
  · simp [hs a ha, one_apply, h, show a ≠ k from fun e => ha (by simp [e])]
  · exact hs a ha m
  · rwa [h]
  · exact ht m (by simp [h, hm])

variable {C Γ M : Type} [Field C] [Group Γ] [AddCommGroup M] [Module C M] (σ : Representation C Γ M)

def co (S : Set Γ) : Submodule C M := .span C {x | ∃ g ∈ S, ∃ m, σ g m - m = x}

variable {σ} {S S' : Set Γ}
theorem sub_mem_co {g : Γ} (h : g ∈ S) (m : M) : σ g m - m ∈ co σ S := Submodule.subset_span ⟨g, h, m, rfl⟩
theorem co_le {P : Submodule C M} (h : ∀ g ∈ S, ∀ m, σ g m - m ∈ P) : co σ S ≤ P :=
  Submodule.span_le.2 fun _ ⟨g, hg, m, e⟩ => e ▸ h g hg m
theorem co_mono (h : S ⊆ S') : co σ S ≤ co σ S' := co_le fun _ hg => sub_mem_co (h hg)
theorem rep_mul (g h : Γ) (m : M) : σ (g * h) m = σ g (σ h m) := by simp

variable [CharZero C]

theorem mean_sub_mem {ι : Type} {s : Finset ι} (hs : s.Nonempty) {P : Submodule C M} {f : ι → M} {v : M} (h : ∀ i ∈ s, f i - v ∈ P) :
    (s.card : C)⁻¹ • ∑ i ∈ s, f i - v ∈ P := by
  have := P.smul_mem (s.card : C)⁻¹ (P.sum_mem h)
  rwa [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul C, smul_sub, inv_smul_smul₀ (by simpa using hs.ne_empty)] at this

theorem exists_mean (fin : ∀ m, (Set.range (σ · m)).Finite) {ι : Type} [Finite ι] (m : ι → M) : ∃ A : M →ₗ[C] M,
    (∀ (P : Submodule C M) v, (∀ g, σ g v - v ∈ P) → A v - v ∈ P) ∧ ∀ i g, σ g (A (m i)) = A (m i) ∧ A (σ g (m i)) = A (m i) := by
  let _ : MulAction Γ M := MulAction.compHom M σ
  have : (⨅ i, MulAction.stabilizer Γ (m i)).FiniteIndex := Subgroup.finiteIndex_iInf fun i =>
    ⟨by rw [MulAction.index_stabilizer]; exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (fin _)⟩
  let N := (⨅ i, MulAction.stabilizer Γ (m i)).normalCore
  have := Fintype.ofFinite (Γ ⧸ N)
  have key i (a b : Γ) (e : (a : Γ ⧸ N) = b) : σ a (m i) = σ b (m i) := by
    have : σ (a⁻¹ * b) (m i) = m i := Subgroup.mem_iInf.1 (Subgroup.normalCore_le _ (QuotientGroup.eq.1 e)) i
    simpa using congrArg (σ a) this.symm
  refine ⟨(Fintype.card (Γ ⧸ N) : C)⁻¹ • ∑ q : Γ ⧸ N, σ q.out, fun P v h => ?_, fun i g => ?_⟩
  · simpa using mean_sub_mem Finset.univ_nonempty fun (q : Γ ⧸ N) _ => h q.out
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.map_smul, map_sum, ← rep_mul]
    exact ⟨congrArg _ (Fintype.sum_equiv (.mulLeft (g : Γ ⧸ N)) _ _ fun q => key _ _ _ (by simp)),
      congrArg _ (Fintype.sum_equiv (.mulRight (g : Γ ⧸ N)) _ _ fun q => key _ _ _ (by simp))⟩

theorem mem_of_fixed (fin : ∀ m, (Set.range (σ · m)).Finite) {P : Submodule C M} (hP : ∀ g, ∀ m ∈ P, σ g m ∈ P) {v : M}
    (hv : ∀ g, σ g v - v ∈ P) (h : v ∈ P ⊔ co σ S) : v ∈ P := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨r, c, x, rfl⟩ := Submodule.mem_span_set'.1 hb
  choose g _ m hm using fun i => (x i).2
  obtain ⟨A, h1, h2⟩ := exists_mean fin m
  have : A v = A a := by simp [← e, ← hm, fun i g => (h2 i g).2]
  simpa [this] using add_mem (sub_mem (h1 P a fun g => sub_mem (hP g a ha) ha) (h1 P v hv)) ha

end ArtinSoluble.Jacquet
