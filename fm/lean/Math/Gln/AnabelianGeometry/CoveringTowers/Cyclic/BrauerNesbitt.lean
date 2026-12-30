import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.DualFamily

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner

open Module Matrix

variable {S S₀ M N A : Type} [CommRing S] [CommRing S₀] [AddCommGroup M] [Module S M] [AddCommGroup N]
  [Module S₀ N] [Ring A] [Algebra S A] {j : S →+* S₀} {n : ℕ} {s : S} {m : M}

variable (j M) in
def vanishing : Submodule S M := ⨅ l : Dual S M, Submodule.comap l (RingHom.ker j)

theorem mem_vanishing : m ∈ vanishing M j ↔ ∀ l : Dual S M, j (l m) = 0 := by
  simp [vanishing]

theorem apply_mem_vanishing (g : End S M) (h : m ∈ vanishing M j) : g m ∈ vanishing M j :=
  mem_vanishing.2 fun l => mem_vanishing.1 h (l ∘ₗ g)

variable [IsDomain S₀]

theorem smul_mem_vanishing (hs : j s ≠ 0) : s • m ∈ vanishing M j ↔ m ∈ vanishing M j := by
  simp [mem_vanishing, hs]

theorem mem_vanishing_of_form (F : DualFamily M n s) (hs : j s ≠ 0) (h : ∀ i, j (F.form i m) = 0) :
    m ∈ vanishing M j :=
  mem_vanishing.2 fun l => by simpa [h, hs] using (congrArg j (F.sum_mul l m)).symm

theorem eq_zero_of_mem_vanishing [IsTorsionFree S₀ N] (F : DualFamily M n s) (hs : j s ≠ 0)
    (f : M →ₛₗ[j] N) (h : m ∈ vanishing M j) : f m = 0 := by
  simpa [mem_vanishing.1 h, hs] using (congrArg f (F.sum_eq m)).symm

theorem vanishing_ne_top [IsDomain S] [CharZero S₀] [Module.Finite S M] (F : DualFamily M n s)
    (hs : j s ≠ 0) (hM : finrank S M ≠ 0) : vanishing M j ≠ ⊤ := fun h => by
  have h₁ : HasTrace (1 : End S M) (finrank S M) := by
    simp [HasTrace, LinearMap.baseChange_one, (TensorProduct.isBaseChange S M (FractionRing S)).finrank_eq]
  have h₂ (m : M) (l : Dual S M) : j (l m) = 0 := mem_vanishing.1 (h ▸ Submodule.mem_top) l
  simpa [F.trace_apply, h₂, hs, hM] using congrArg j (F.trace_eq h₁)

theorem pow_mem_vanishing [CharZero S₀] (F : DualFamily M n s) (hs : j s ≠ 0) {g : End S M}
    (h : ∀ k, j (F.trace (g ^ (k + 1))) = 0) (m : M) : (g ^ n) m ∈ vanishing M j := by
  let κ (m : M) (i : Fin n) := j (F.form i m)
  let X : Matrix (Fin n) (Fin n) S₀ := .of fun i k => κ (g (F.vec k)) i
  have h₁ (m) : X *ᵥ κ m = j s • κ (g m) := funext fun i => by
    simpa [X, κ, mulVec, dotProduct] using congrArg j (F.sum_mul (F.form i ∘ₗ g) m)
  have h₂ (k m) : X ^ k *ᵥ κ m = j s ^ k • κ ((g ^ k) m) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h₁, smul_smul, pow_succ, pow_succ']; rfl
  have h₃ : X.charpoly = (0 : Matrix (Fin n) (Fin n) S₀).charpoly := by
    refine Charpoly.eq_of_trace_pow_eq fun k => ?_
    rcases k with _ | k
    · simp
    have (i : Fin n) : (X ^ (k + 1)) i i = j s ^ k * j (F.form i ((g ^ (k + 1)) (F.vec i))) := by
      rw [pow_succ, pow_succ]
      exact congrFun (h₂ k (g (F.vec i))) i
    simp [Matrix.trace, this, ← Finset.mul_sum, ← map_sum, ← F.trace_apply, h]
  have h₄ : X ^ n = 0 := by simpa [h₃] using X.aeval_self_charpoly
  exact mem_vanishing_of_form F hs fun i => by simpa [h₄, hs, κ] using (congrFun (h₂ n m) i).symm

theorem exists_smul_eq_sum (F : DualFamily M n s) (hs : j s ≠ 0) {x : Fin n → M}
    (hx : ∀ a : Fin n → S, ∑ i, a i • x i ∈ vanishing M j → ∀ i, j (a i) = 0) :
    ∃ b, j b ≠ 0 ∧ ∀ m : M, ∃ a : Fin n → S, b • m = ∑ i, a i • x i := by
  let B : Matrix (Fin n) (Fin n) S := .of fun i k => F.form i (x k)
  have hB (a : Fin n → S) (i) : F.form i (∑ k, a k • x k) = (B *ᵥ a) i := by
    simp [B, mulVec, dotProduct, mul_comm]
  have := RingHom.ker_isPrime j
  have hd : j B.det ≠ 0 := fun h => by
    let π := Ideal.Quotient.mk (RingHom.ker j)
    obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.2
      ((π.map_det B).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left a
    refine ha (funext fun k => Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    refine hx a (mem_vanishing_of_form F hs fun i => ?_) k
    rw [hB, ← RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_mulVec]
    exact congrFun h i
  refine ⟨s * B.det, by simp [hs, hd], fun m => ⟨s • B.adjugate *ᵥ fun i => F.form i m, ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [← F.sum_eq, ← F.sum_eq]
  simp only [hB, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_smul, Pi.smul_apply]

variable (ρ : A →ₐ[S] End S M) (ρ₀ : A →+* End S₀ N)

omit [IsDomain S₀] in
theorem exists_killed [IsNoetherian S M] (hM : vanishing M j ≠ ⊤)
    (h : ∀ z, ρ₀ z = 0 → ∀ m, (ρ z ^ n) m ∈ vanishing M j) :
    ∃ w ∉ vanishing M j, ∀ z, ρ₀ z = 0 → ρ z w ∈ vanishing M j := by
  let Z := vanishing M j
  let : LieRing (End S (M ⧸ Z)) := .ofAssociativeRing
  let θ : A →ₐ[S] End S (M ⧸ Z) :=
    { toFun z := Z.mapQ Z (ρ z) fun _ => apply_mem_vanishing _
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_zero' := by ext; simp
      map_add' _ _ := by ext; simp
      commutes' _ := by ext; simp }
  have hθ (z m) : θ z (Submodule.Quotient.mk m) = 0 ↔ ρ z m ∈ Z := Submodule.Quotient.mk_eq_zero Z
  let L : LieSubalgebra S (End S (M ⧸ Z)) :=
    { __ := ((RingHom.ker ρ₀).restrictScalars S).map θ.toLinearMap
      lie_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b - b * a, (RingHom.ker ρ₀).sub_mem (Ideal.mul_mem_left _ _ hb)
          (Ideal.mul_mem_left _ _ ha), by simp [Ring.lie_def]⟩ }
  have : Nontrivial (M ⧸ Z) := Submodule.Quotient.nontrivial_iff.2 hM
  have : LieModule.IsNilpotent L (M ⧸ Z) := (LieModule.isNilpotent_iff_forall' (R := S)).2 <| by
    rintro ⟨_, z, hz, rfl⟩
    refine ⟨n, show θ z ^ n = 0 from ?_⟩
    rw [← map_pow]
    ext m
    exact (hθ _ m).2 (map_pow ρ z n ▸ h z hz m)
  have := LieModule.nontrivial_max_triv_of_isNilpotent S L (M ⧸ Z)
  obtain ⟨⟨w, hw⟩, h0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule S L (M ⧸ Z))
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Z w
  exact ⟨w, fun h => h0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero Z).2 h)),
    fun z hz => (hθ z w).1 (hw ⟨θ z, z, hz, rfl⟩)⟩

omit [IsDomain S₀] in
theorem exists_graph [Module.Finite S₀ N] {Z : Submodule S M} {w : M} (hw : w ∉ Z)
    (h : ∀ z, ρ₀ z = 0 → ρ z w ∈ Z) :
    ∃ Γ : AddSubgroup (M × N), (∀ z {m v}, (m, v) ∈ Γ → (ρ z m, ρ₀ z v) ∈ Γ) ∧
      (∀ {m}, (m, 0) ∈ Γ → m ∈ Z) ∧ ∃ m v, (m, v) ∈ Γ ∧ m ∉ Z := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S₀) (M := N)
  replace h (z) (hz : ∀ v ∈ t, ρ₀ z v = 0) : ρ z w ∈ Z := h z (LinearMap.ext_on ht hz)
  clear ht
  induction t using Finset.induction_on with
  | empty => exact (hw (by simpa using h 1)).elim
  | insert v t _ ih =>
    by_cases! h' : ∀ z, (∀ v ∈ t, ρ₀ z v = 0) → ρ z w ∈ Z
    · exact ih h'
    obtain ⟨z, hz, hzw⟩ := h'
    let Γ : AddSubgroup (M × N) :=
      { carrier := {x | ∃ z, (∀ u ∈ t, ρ₀ z u = 0) ∧ ρ z w = x.1 ∧ ρ₀ z v = x.2}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨a, h₁, h₂, h₃⟩ ⟨b, k₁, k₂, k₃⟩ =>
          ⟨a + b, by simp +contextual [h₁, h₂, h₃, k₁, k₂, k₃]⟩
        neg_mem' := fun ⟨a, h₁, h₂, h₃⟩ => ⟨-a, by simp +contextual [h₁, h₂, h₃]⟩ }
    refine ⟨Γ, fun b _ _ ⟨a, h₁, h₂, h₃⟩ => ⟨b * a, by simp +contextual [h₁, h₂, h₃]⟩, ?_,
      _, _, ⟨z, hz, rfl, rfl⟩, hzw⟩
    rintro _ ⟨a, h₁, rfl, h₃⟩
    exact h a (Finset.forall_mem_insert .. |>.2 ⟨h₃, h₁⟩)

theorem exists_semilinear [CharZero S₀] [IsNoetherian S M] [Module.Finite S₀ N] (F : DualFamily M n s)
    (hs : j s ≠ 0) (hM : vanishing M j ≠ ⊤) (hρ₀ : ∀ a v, ρ₀ (algebraMap S A a) v = j a • v)
    (htr : ∀ z, ρ₀ z = 0 → j (F.trace (ρ z)) = 0)
    (hirr : ∀ v : N, v ≠ 0 → ∀ u : N, ∃ z b, j b ≠ 0 ∧ ρ₀ z v = j b • u) {u : Fin n → N}
    (hu : ∀ a : Fin n → S, ∑ i, j (a i) • u i = 0 → ∀ i, j (a i) = 0) :
    ∃ f : M →ₛₗ[j] N, (∀ z m, f (ρ z m) = ρ₀ z (f m)) ∧ ∀ m, f m = 0 → m ∈ vanishing M j := by
  obtain ⟨w, hw, h⟩ := exists_killed ρ ρ₀ hM fun z hz =>
    pow_mem_vanishing F hs fun k => map_pow ρ z _ ▸ htr _ (by simp [hz])
  obtain ⟨Γ, act, hZ, m₀, v₀, h₀, hm₀⟩ := exists_graph ρ ρ₀ hw h
  have smul (a : S) {m v} (h : (m, v) ∈ Γ) : (a • m, j a • v) ∈ Γ := by
    simpa [hρ₀] using act (algebraMap S A a) h
  have zero {m v} (h : (m, v) ∈ Γ) (hm : m ∈ vanishing M j) : v = 0 := by
    by_contra hv
    obtain ⟨z, b, hb, hz⟩ := hirr v hv v₀
    have : b • m₀ - ρ z m ∈ vanishing M j := hZ (by simpa [hz] using Γ.sub_mem (smul b h₀) (act z h))
    rw [Submodule.sub_mem_iff_left _ (apply_mem_vanishing _ hm), smul_mem_vanishing hb] at this
    exact hm₀ this
  choose z c hc hz using fun i => hirr v₀ (fun h => hm₀ (hZ (h ▸ h₀))) (u i)
  have sum (a : Fin n → S) : (∑ i, a i • ρ (z i) m₀, ∑ i, j (a i * c i) • u i) ∈ Γ := by
    rw [prod_mk_sum]
    exact Γ.sum_mem fun i _ => by simpa [hz, mul_smul] using smul (a i) (act (z i) h₀)
  obtain ⟨b, hb, span⟩ := exists_smul_eq_sum F hs (x := fun i => ρ (z i) m₀) fun a h i => by
    simpa [hc] using hu _ (zero (sum a) h) i
  have (m : M) : ∃ v, (b • m, v) ∈ Γ := (span m).elim fun a h => ⟨_, h ▸ sum a⟩
  choose f hf using this
  have unique {m v} (h : (b • m, v) ∈ Γ) : f m = v :=
    sub_eq_zero.1 (zero (Γ.sub_mem (hf m) h) (by simp))
  exact ⟨⟨⟨f, fun x y => unique (by simpa using Γ.add_mem (hf x) (hf y))⟩,
    fun a x => unique (smul_comm a b x ▸ smul a (hf x))⟩,
    fun z m => unique (by simpa using act z (hf m)),
    fun m (h : f m = 0) => (smul_mem_vanishing hb).1 (hZ (h ▸ hf m))⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner
