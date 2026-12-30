import Gln.AnabelianGeometry.Foundations.LieTheory.LarsenAlternative.MatrixCoefficients
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LarsenEquivariantMaps
open LarsenMatrixCoefficients
variable {E : Type} [Field E] {G : Type} [Group G]
variable {N : ℕ} {d : Fin N → ℕ} (ρ : (i : Fin N) → G →* Matrix (Fin (d i)) (Fin (d i)) E)

def ConjugationEquivariantMaps (i j : Fin N) : Submodule E (Matrix (Fin (d i)) (Fin (d i)) E →ₗ[E] Matrix (Fin (d j)) (Fin (d j)) E) where
  carrier := {f | ∀ g X, f (ρ i g * X * ρ i g⁻¹) = ρ j g * f X * ρ j g⁻¹}
  zero_mem' := by simp
  add_mem' := fun ha hb g X => by simp [ha g X, hb g X, mul_add, add_mul]
  smul_mem' := fun c f ha g X => by simp [ha g X]

theorem sum_pi_fin_two {α : Fin 2 → Type} [∀ s, Fintype (α s)] (F : α 0 → α 1 → E) : ∑ t : (s : Fin 2) → α s, F (t 0) (t 1) = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv α) _ _ fun _ => rfl

theorem finrank_conjugationEquivariantMaps_le_centralizer (w : Fin 2 → Fin N) : Module.finrank E (ConjugationEquivariantMaps ρ (w 0) (w 1)) ≤ Module.finrank E (Subalgebra.centralizer E (Set.range (wd ρ w))) := by
  let T : ConjugationEquivariantMaps ρ (w 0) (w 1) →ₗ[E] Subalgebra.centralizer E (Set.range (wd ρ w)) :=
    { toFun := fun f => ⟨Matrix.of fun u v => f.1 (single (v 0) (u 0) 1) (u 1) (v 1), by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ ⟨g, rfl⟩
        ext u v
        have h := f.2 g (single (v 0) (u 0) 1 * ρ (w 0) g)
        have h' : f.1 (ρ (w 0) g * single (v 0) (u 0) 1) * ρ (w 1) g = ρ (w 1) g * f.1 (single (v 0) (u 0) 1 * ρ (w 0) g) := by
          rw [mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h
          rw [h, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
        have e1 : ρ (w 0) g * single (v 0) (u 0) 1 = ∑ a, ρ (w 0) g a (v 0) • single a (u 0) (1 : E) := by
          ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, single, ite_and]
        have e2 : single (v 0) (u 0) 1 * ρ (w 0) g = ∑ a, ρ (w 0) g (u 0) a • single (v 0) a (1 : E) := by
          ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, single, ite_and]
        rw [e1, e2] at h'
        have h2 := congrFun (congrFun h' (u 1)) (v 1)
        simp only [map_sum, map_smul, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum] at h2
        simp only [Matrix.mul_apply, wd, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Fin.prod_univ_two]
        rw [sum_pi_fin_two (α := fun s => Fin (d (w s))) (fun a b => ρ (w 0) g (u 0) a * ρ (w 1) g (u 1) b * f.1 (single (v 0) a 1) b (v 1)),
          sum_pi_fin_two (α := fun s => Fin (d (w s))) (fun a b => f.1 (single a (u 0) 1) (u 1) b * (ρ (w 0) g a (v 0) * ρ (w 1) g b (v 1))),
          Finset.sum_comm]
        rw [Finset.sum_comm] at h2
        refine Eq.trans ?_ (h2.symm.trans ?_) <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := T) ((injective_iff_map_eq_zero T).2 fun f hf => ?_)
  have h : ∀ a b, f.1 (single a b 1) = 0 := by
    intro a b; ext x y
    exact congrFun (congrFun (congrArg Subtype.val hf) ((piFinTwoEquiv fun s => Fin (d (w s))).symm (b, x))) ((piFinTwoEquiv fun s => Fin (d (w s))).symm (a, y))
  refine Subtype.ext (LinearMap.ext fun X => ?_)
  rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : single a b (X a b) = X a b • single a b (1 : E) := by simp
  rw [this, map_smul, h]; simp

def t1 (i j : Fin N) : ConjugationEquivariantMaps ρ i j := ⟨(traceLinearMap _ E E).smulRight 1, fun g X => by
  simp [trace_mul_cycle (ρ i g), ← map_mul]⟩

theorem nonempty_of_ne {n : ℕ} {X : Matrix (Fin n) (Fin n) E} (h : X ≠ 0) : Nonempty (Fin n) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  exact h (Subsingleton.elim _ _)

theorem t1_ne {i j : Fin N} [Nonempty (Fin (d j))] (a : Fin (d i)) : (t1 ρ i j).1 (single a a 1) ≠ 0 := by
  simp [t1]

theorem Hm_apply_eq_zero_of_trace_eq_zero {i j : Fin N} (h : Module.finrank E (ConjugationEquivariantMaps ρ i j) ≤ 1) (f : ConjugationEquivariantMaps ρ i j) (X) (hX : X.trace = 0) : f.1 X = 0 := by
  by_contra hne
  have := nonempty_of_ne hne
  obtain ⟨a⟩ := nonempty_of_ne (X := X) (by rintro rfl; simp at hne)
  obtain ⟨v, hv⟩ := (finrank_le_one_iff).1 h
  obtain ⟨c, hc⟩ := hv (t1 ρ i j)
  obtain ⟨e, rfl⟩ := hv f
  have hc0 : c ≠ 0 := by rintro rfl; apply t1_ne ρ (j := j) a; rw [← hc]; simp
  have : c • v.1 X = 0 := by
    have := congrArg (fun f : ConjugationEquivariantMaps ρ i j => f.1 X) hc
    simpa [t1, hX] using this
  simp [(smul_eq_zero.1 this).resolve_left hc0] at hne

theorem hm_eq {i : Fin N} (h : Module.finrank E (ConjugationEquivariantMaps ρ i i) ≤ 2) (f : ConjugationEquivariantMaps ρ i i) (X) (hX : X.trace = 0) (h0 : X ≠ 0) (hf : f.1 X = X)
    (Y) (hY : Y.trace = 0) : f.1 Y = Y := by
  have := nonempty_of_ne h0
  obtain ⟨a⟩ := this
  have : Nonempty (Fin (d i)) := ⟨a⟩
  let e : ConjugationEquivariantMaps ρ i i := ⟨LinearMap.id, fun _ _ => rfl⟩
  have hn : ¬ LinearIndependent E ![f, e, t1 ρ i i] := fun hl => by
    have := hl.fintype_card_le_finrank; simp at this; omega
  rw [Fintype.not_linearIndependent_iff] at hn
  obtain ⟨c, hc, k, hk⟩ := hn
  have hz : ∀ Z, c 0 • f.1 Z + c 1 • Z + c 2 • (t1 ρ i i).1 Z = 0 := fun Z => by
    have := congrArg (fun f : ConjugationEquivariantMaps ρ i i => f.1 Z) hc
    simpa [Fin.sum_univ_three, e] using this
  have h1 : c 1 = - c 0 := by
    have := hz X
    simp only [t1, hf, LinearMap.smulRight_apply, traceLinearMap_apply, hX, zero_smul, smul_zero, add_zero, ← add_smul] at this
    linear_combination (smul_eq_zero.1 this).resolve_right h0
  have h2 : c 0 ≠ 0 := by
    intro h0
    have := hz (single a a 1)
    rw [h1, h0] at this
    have h3 : c 2 = 0 := by simpa [t1_ne ρ a] using this
    apply hk; fin_cases k <;> simp [h0, h1, h3]
  have := hz Y
  simp only [t1, h1, LinearMap.smulRight_apply, traceLinearMap_apply, hY, zero_smul, smul_zero, add_zero, neg_smul, ← sub_eq_add_neg, ← smul_sub] at this
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left h2)

def ad : G →* Module.End E ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E) where
  toFun g := { toFun := fun X i => ρ i g * X i * ρ i g⁻¹
               map_add' := fun X Y => by ext1 i; simp [mul_add, add_mul]
               map_smul' := fun c X => by ext1 i; simp }
  map_one' := by ext1 X; ext1 i; simp
  map_mul' g h := by refine LinearMap.ext fun X => ?_; ext1 i; simp [mul_assoc]

theorem full (hd : ∀ i, (Set.range fun g => (ρ i g).det).Finite)
    (hs : ∀ (k : ℕ) (w : Fin k → Fin N), IsSemisimpleRing (Algebra.adjoin E (Set.range (wd ρ w))))
    (hr : ∀ w : Fin 2 → Fin N, Module.finrank E (Subalgebra.centralizer E (Set.range (wd ρ w))) = Nat.card {s : Equiv.Perm (Fin 2) // w ∘ s = w})
    (L : Submodule E ((i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E)) (hL : ∀ g, ∀ X ∈ L, ad ρ g X ∈ L)
    (ht : ∀ X ∈ L, ∀ i, (X i).trace = 0) (i : Fin N) (hn : ∃ X ∈ L, X i ≠ 0) (Y : Matrix (Fin (d i)) (Fin (d i)) E) (hY : Y.trace = 0) :
    Pi.single i Y ∈ L := by
  obtain ⟨k, w, hw⟩ := exists_wd ρ hd
  obtain ⟨P, h1, h2, h3⟩ := proj (wd ρ w) (ad ρ) (hs k w) (by
    intro c hc
    have hco : ∀ φ ∈ MatrixCoefficientSpan₃ (wd ρ w), ∑ g ∈ c.support, c g * φ g = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        simpa [Finsupp.sum, Matrix.sum_apply] using congrFun (congrFun hc y.1) y.2
      | zero => simp
      | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
      | smul a x _ hx => simp [mul_left_comm _ a, ← Finset.mul_sum, hx]
    refine LinearMap.ext fun X => ?_
    ext j a e
    have := hco (∑ c', ∑ b, X j b c' • fun g => ρ j g a b * ρ j g⁻¹ c' e)
      (Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hw _ _ _ _ _))
    simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply, LinearMap.smul_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, Matrix.zero_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
    show (ρ j g * X j * ρ j g⁻¹) a e = _
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) L hL
  let f : ∀ a b, ConjugationEquivariantMaps ρ a b := fun a b => ⟨(LinearMap.proj b).comp (P.comp (LinearMap.single E (fun i => Matrix (Fin (d i)) (Fin (d i)) E) a)), fun g X => by
    have : Pi.single a (ρ a g * X * ρ a g⁻¹) = ad ρ g (Pi.single a X) := by
      ext1 j
      show _ = ρ j g * _ * ρ j g⁻¹
      by_cases h : j = a
      · subst h; simp
      · simp [h]
    show P (Pi.single a _) b = _
    rw [this, h3]; rfl⟩
  have hf : ∀ a b X, (f a b).1 X = P (Pi.single a X) b := fun _ _ _ => rfl
  have hne : ∀ a b, a ≠ b → ∀ X, X.trace = 0 → (f a b).1 X = 0 := by
    intro a b hab
    refine Hm_apply_eq_zero_of_trace_eq_zero ρ ((finrank_conjugationEquivariantMaps_le_centralizer ρ ![a, b]).trans ?_) _
    rw [hr, Finite.card_le_one_iff_subsingleton]
    have hinj : Function.Injective ![a, b] := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [hab, hab.symm]
    exact ⟨fun s t => Subtype.ext (Equiv.ext fun x => hinj ((congrFun s.2 x).trans (congrFun t.2 x).symm))⟩
  obtain ⟨X, hX, hXi⟩ := hn
  have hfix : (f i i).1 (X i) = X i := by
    conv_rhs => rw [← h2 X hX, ← Finset.univ_sum_single X, map_sum, Finset.sum_apply]
    exact (Finset.sum_eq_single (f := fun c => P (Pi.single c (X c)) i) i (fun j _ hj => hne j i hj _ (ht X hX j)) (by simp)).symm
  have hYY := hm_eq ρ ((finrank_conjugationEquivariantMaps_le_centralizer ρ fun _ => i).trans (by
    rw [hr]
    exact (Finite.card_subtype_le _).trans (by simp [Fintype.card_perm]))) (f i i) _ (ht X hX i) hXi hfix Y hY
  have : P (Pi.single i Y) = Pi.single i Y := by
    ext1 j
    by_cases h : j = i
    · subst h; rw [← hf, hYY]; simp
    · rw [← hf, hne i j (Ne.symm h) Y hY]; simp [h]
  rw [← this]; exact h1 _
end PadicSections.G.FunctionFieldLanglands.LarsenEquivariantMaps
