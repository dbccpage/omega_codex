import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.ArrangementDefs
namespace ArtinAllFields.SphereSpectrum.PerfectRings.ArrangementCech
open Module
variable {E V k A : Type} [Field E] [AddCommGroup V] [Module E V] [Field k] [CommRing A] [Algebra k A] {𝒜 : Arr E V k A}
  {S T : Set V} {v w : V} {ξ : Dual E V} {B C : Subalgebra k A} {M : Submodule k A} {f : A}

scoped notation "⟪" B "⟫" => Subalgebra.toSubmodule B
theorem up (h : B ≤ C) : ⟪B⟫ ≤ ⟪C⟫ := h
theorem mul_eq (B C : Subalgebra k A) : ⟪B⟫ * ⟪C⟫ = ⟪B ⊔ C⟫ := Subalgebra.mul_toSubmodule B C

theorem scale {P Q U P' Q' U' : Subalgebra k A} (h : ⟪P⟫ ≤ ⟪Q⟫ ⊔ ⟪U⟫) (B) (hP : P' ≤ B ⊔ P) (hQ : B ⊔ Q ≤ Q') (hU : B ⊔ U ≤ U') :
    ⟪P'⟫ ≤ ⟪Q'⟫ ⊔ ⟪U'⟫ := by
  have := mul_le_mul' (le_refl ⟪B⟫) h
  rw [Submodule.mul_sup, mul_eq, mul_eq, mul_eq] at this
  exact (up hP).trans (this.trans (sup_le_sup (up hQ) (up hU)))

theorem R_mono (h : S ⊆ T) : 𝒜.R S ≤ 𝒜.R T := biSup_mono h
theorem K_le (h : v ∈ S) : 𝒜.K v ≤ 𝒜.R S := le_biSup _ h
theorem R_insert : 𝒜.R (insert v S) = 𝒜.R S ⊔ 𝒜.K v := iSup_insert.trans (sup_comm _ _)
theorem R_le : 𝒜.R S ≤ 𝒜.ArrangementSubalgebra S := le_sup_right
theorem O_le : 𝒜.O ≤ 𝒜.ArrangementSubalgebra S := le_sup_left
theorem arrangementFunctions_mono (h : S ⊆ T) : 𝒜.ArrangementSubalgebra S ≤ 𝒜.ArrangementSubalgebra T := sup_le_sup_left (R_mono h) _
theorem Oh_insert_eq_sup : 𝒜.ArrangementSubalgebra (insert v S) = 𝒜.ArrangementSubalgebra S ⊔ 𝒜.K v := by rw [Arr.ArrangementSubalgebra, R_insert, Arr.ArrangementSubalgebra, sup_assoc]

theorem stab (H : ∀ w ∈ S, ⟪𝒜.K w⟫ * M ≤ M) (hB : ⟪B⟫ ≤ M) : ⟪𝒜.R S ⊔ B⟫ ≤ M := by
  let C : Subalgebra k A := (M / M).toSubalgebra (fun y hy => by rwa [one_mul]) fun a b ha hb y hy => by
    rw [mul_assoc]; exact ha _ (hb y hy)
  have : 𝒜.R S ≤ C := iSup₂_le fun w hw a ha y hy => H w hw (Submodule.mul_mem_mul ha hy)
  rw [← mul_eq]
  exact Submodule.mul_le.2 fun a ha y hy => this ha y (hB hy)

variable (𝒜) in
def Off (v : V) : Subalgebra k A := 𝒜.ArrangementSubalgebra {w | w ∉ E ∙ v}
variable (𝒜) in
def PolarCoefficientAlgebra (ξ : Dual E V) : Subalgebra k A := 𝒜.I ξ ⊔ 𝒜.R {w | ξ w = 0}
theorem K_off (h : w ∉ E ∙ v) : 𝒜.K w ≤ Off 𝒜 v := (K_le (S := {w | w ∉ E ∙ v}) h).trans R_le

variable (h : 𝒜.Valid)
include h

theorem K_line (hw : w ∈ E ∙ v) : 𝒜.K w ≤ 𝒜.K v := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw; exact h.K_smul a v
theorem K_eq {a : E} (ha : a ≠ 0) (v) : 𝒜.K (a • v) = 𝒜.K v := le_antisymm (h.K_smul a v) (by simpa [ha] using h.K_smul a⁻¹ (a • v))
theorem le_off (H : ∀ a : E, a • v ∈ S → a = 0) : 𝒜.ArrangementSubalgebra S ≤ Off 𝒜 v := sup_le O_le (iSup₂_le fun w hw => by
  by_cases d : w ∈ E ∙ v
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 d
    simp [H a hw, h.K_zero]
  · exact K_off d)
theorem ker_off (e : ξ v = 1) : 𝒜.ArrangementSubalgebra {w | ξ w = 0} ≤ Off 𝒜 v := le_off h (by simp [e])
theorem co_off (e : ξ v = 1) : PolarCoefficientAlgebra 𝒜 ξ ≤ Off 𝒜 v := (sup_le_sup_right (h.I_le ξ) _).trans (ker_off h e)

theorem fay_identity (a : E) (H : 𝒜.K (w + a • v) ≤ B) : ⟪B ⊔ 𝒜.K v ⊔ 𝒜.K w⟫ ≤ ⟪B ⊔ 𝒜.K w⟫ ⊔ ⟪B ⊔ 𝒜.K v⟫ := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, add_zero] at H
    exact le_sup_of_le_right (up (by order))
  have := Submodule.mul_le (M := ⟪𝒜.K w⟫) (N := ⟪𝒜.K (a • v)⟫).2 (h.fay_identity w (a • v))
  rw [Submodule.sup_mul, mul_eq, mul_eq, mul_eq, K_eq h ha] at this
  exact scale this B (by order) (by order) (by order)

theorem div (e : ξ v = 1) : ⟪𝒜.O ⊔ 𝒜.K v⟫ ≤ ⟪𝒜.O⟫ ⊔ ⟪𝒜.I ξ ⊔ 𝒜.K v⟫ := by
  rw [← mul_eq, ← mul_eq]
  exact Submodule.mul_le.2 fun f hf g hg => by simpa using h.div v ξ ∅ e (by simp) f hf (by simp) g hg

theorem move (H : ∀ w ∈ S, ∃ a : E, w + a • v ∈ T) : ⟪𝒜.R S ⊔ 𝒜.K v⟫ ≤ ⟪Off 𝒜 v⟫ ⊔ ⟪𝒜.R T ⊔ 𝒜.K v⟫ := by
  refine (up (sup_le (iSup₂_le fun w hw => ?_) le_sup_right)).trans
    (stab (𝒜 := 𝒜) (S := {w ∈ S | w ∉ E ∙ v}) (B := 𝒜.K v) (fun w hw => ?_) (le_sup_of_le_right (up le_sup_right)))
  · by_cases d : w ∈ E ∙ v
    exacts [le_sup_of_le_right (K_line h d), le_sup_of_le_left (K_le ⟨hw, d⟩)]
  obtain ⟨a, ha⟩ := H w hw.1
  have o := K_off (𝒜 := 𝒜) hw.2
  have o1 : 𝒜.R {w ∈ T | w ∉ E ∙ v} ≤ Off 𝒜 v := (R_mono fun _ t => t.2).trans R_le
  have o2 : 𝒜.R {w ∈ T | w ∉ E ∙ v} ≤ 𝒜.R T := R_mono fun _ t => t.1
  have o3 : 𝒜.R T ≤ 𝒜.R {w ∈ T | w ∉ E ∙ v} ⊔ 𝒜.K v := iSup₂_le fun w hw => by
    by_cases d : w ∈ E ∙ v
    exacts [le_sup_of_le_right (K_line h d), le_sup_of_le_left (K_le ⟨hw, d⟩)]
  rw [Submodule.mul_sup, mul_eq, mul_eq]
  exact sup_le (le_sup_of_le_left (up (by order))) (scale (fay_identity h a (K_le (S := {w ∈ T | w ∉ E ∙ v})
    ⟨ha, mt (Submodule.add_mem_iff_left _ (Submodule.mem_span_singleton.2 ⟨a, rfl⟩)).1 hw.2⟩)) ⊥ (by order) (by order) (by order))

theorem exists_polar (e : ξ v = 1) : ∃ P : Subalgebra k A → Submodule k A, Monotone P ∧ (∀ B, ⟪B ⊔ 𝒜.K v⟫ = ⟪B⟫ ⊔ P B) ∧
    (∀ f ∈ P (PolarCoefficientAlgebra 𝒜 ξ), f ∈ Off 𝒜 v → f = 0) ∧ ∀ B ≤ PolarCoefficientAlgebra 𝒜 ξ, ∀ C ≤ PolarCoefficientAlgebra 𝒜 ξ, P B ⊓ P C ≤ P (B ⊓ C) := by
  obtain ⟨K', dj, sp⟩ := IsModularLattice.exists_disjoint_and_sup_eq (up (bot_le (a := 𝒜.K v)))
  obtain ⟨β, g⟩ := (Module.Free.exists_basis (R := k) (M := K')).some
  let Φ : (β →₀ A) →ₗ[A] A := Finsupp.linearCombination A fun i => (g i : A)
  have rep : ∀ (B : Subalgebra k A), ∀ f ∈ ⟪B⟫ * K', ∃ r : β →₀ A, (∀ i, r i ∈ B) ∧ Φ r = f := fun B f hf => by
    refine Submodule.mul_induction_on hf (fun b hb x hx => ?_) fun x y ⟨r, r1, r2⟩ ⟨s, s1, s2⟩ =>
      ⟨r + s, fun i => add_mem (r1 i) (s1 i), by rw [map_add, r2, s2]⟩
    refine ⟨b • (g.repr ⟨x, hx⟩).mapRange (algebraMap k A) (map_zero _), fun i => B.mul_mem hb (B.algebraMap_mem _), ?_⟩
    have := congrArg K'.subtype (g.linearCombination_repr ⟨x, hx⟩)
    rw [Finsupp.apply_linearCombination, Finsupp.linearCombination_apply] at this
    rw [map_smul, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    exact congrArg (b * ·) (by simpa [Algebra.smul_def] using this)
  have ind : ∀ r : β →₀ A, (∀ i, r i ∈ PolarCoefficientAlgebra 𝒜 ξ) → Φ r ∈ Off 𝒜 v → r = 0 := fun r r1 r2 => by
    have := h.indep v ξ e r.support (fun i => g i) (fun i => r i) (fun i => sp.le (Submodule.mem_sup_right (g i).2)) (fun i => r1 i)
      (fun c hc => funext (Fintype.linearIndependent_iff.1 ((g.linearIndependent.map' K'.subtype K'.ker_subtype).comp _ Subtype.val_injective) c
        (Submodule.disjoint_def.1 dj _ hc (sum_mem fun i _ => K'.smul_mem _ (g i).2))))
      (by rw [Finset.sum_coe_sort r.support fun i => r i * g i]; exact r2)
    ext i
    by_contra ne
    exact ne (congrFun this ⟨i, Finsupp.mem_support_iff.2 ne⟩)
  refine ⟨fun B => ⟪B⟫ * K', fun B C le => mul_le_mul' (up le) le_rfl,
    fun B => by rw [← mul_eq, ← sp, Submodule.mul_sup, mul_eq, sup_bot_eq], fun f hf o => ?_, fun B hB C hC f hf => ?_⟩
  · obtain ⟨r, r1, rfl⟩ := rep _ f hf
    rw [ind r r1 o, map_zero]
  · obtain ⟨r, r1, r2⟩ := rep _ f hf.1
    obtain ⟨s, s1, s2⟩ := rep _ f hf.2
    obtain rfl := sub_eq_zero.1 (ind (r - s) (fun i => sub_mem (hB (r1 i)) (hC (s1 i))) (by simp [r2, s2]))
    rw [← r2, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ⟨r1 i, s1 i⟩ (g i).2

theorem no_pole (e : ξ v = 1) (hB : B ≤ PolarCoefficientAlgebra 𝒜 ξ) (hM : M ≤ ⟪Off 𝒜 v⟫) (le : ⟪B⟫ ≤ M) (hf : f ∈ M ⊔ ⟪B ⊔ 𝒜.K v⟫) (o : f ∈ Off 𝒜 v) : f ∈ M := by
  obtain ⟨P, m, sp, z, -⟩ := exists_polar h e
  rw [sp, ← sup_assoc, sup_eq_left.2 le] at hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rwa [z b (m hB hb) ((Submodule.add_mem_iff_right _ (hM ha)).1 o), add_zero]

theorem coef_inf (e : ξ v = 1) (hB : B ≤ PolarCoefficientAlgebra 𝒜 ξ) (hC : C ≤ PolarCoefficientAlgebra 𝒜 ξ) (h1 : f ∈ ⟪Off 𝒜 v⟫ ⊔ ⟪B ⊔ 𝒜.K v⟫)
    (h2 : f ∈ ⟪Off 𝒜 v⟫ ⊔ ⟪C ⊔ 𝒜.K v⟫) : f ∈ ⟪Off 𝒜 v⟫ ⊔ ⟪B ⊓ C ⊔ 𝒜.K v⟫ := by
  obtain ⟨P, m, sp, z, i⟩ := exists_polar h e
  rw [sp, ← sup_assoc, sup_eq_left.2 (up (le_trans ‹_› (co_off h e)))] at h2
  rw [sp, ← sup_assoc, sup_eq_left.2 (up (hB.trans (co_off h e)))] at h1
  obtain ⟨a, ha, b, hb, e1⟩ := Submodule.mem_sup.1 h1
  obtain ⟨c, hc, d, hd, e2⟩ := Submodule.mem_sup.1 h2
  obtain rfl := sub_eq_zero.1 (z _ (sub_mem (m hB hb) (m hC hd)) (by
    rw [show b - d = c - a by linear_combination e1 - e2]; exact sub_mem hc ha))
  rw [← e1, sp]
  exact Submodule.add_mem_sup ha (Submodule.mem_sup_right (i B hB C hC ⟨hb, hd⟩))

theorem hartogs (hf : f ∈ 𝒜.ArrangementSubalgebra (insert v S)) (o : f ∈ Off 𝒜 v) : f ∈ 𝒜.ArrangementSubalgebra S := by
  by_cases v0 : v = 0; · simpa [Oh_insert_eq_sup, v0, h.K_zero] using hf
  obtain ⟨ξ, e⟩ := Projective.exists_dual_eq_one E v0
  let P : A → Prop := fun f => ∀ y, (∀ a ∈ 𝒜.O, a * f ∈ 𝒜.O ⊔ 𝒜.K v → a * y ∈ 𝒜.ArrangementSubalgebra S) → y ∈ 𝒜.ArrangementSubalgebra S
  have one : ∀ f ∈ 𝒜.O ⊔ 𝒜.K v, P f := fun f hf y H => by simpa using H 1 (one_mem _) (by simpa using hf)
  have two : ∀ f g t, P f → P g → (∀ a ∈ 𝒜.O ⊔ 𝒜.K v, ∀ b ∈ 𝒜.O ⊔ 𝒜.K v, a * f ∈ 𝒜.O ⊔ 𝒜.K v → b * g ∈ 𝒜.O ⊔ 𝒜.K v →
      b * a * t ∈ 𝒜.O ⊔ 𝒜.K v) → P t := fun f g t pf pg c y H => pf y fun a ha af => pg _ fun b hb bg => by
    rw [← mul_assoc]; exact H _ (mul_mem hb ha) (c a (Algebra.mem_sup_left ha) b (Algebra.mem_sup_left hb) af bg)
  let C : Subalgebra k A :=
    { carrier := {f | P f}
      mul_mem' := fun pf pg => two _ _ _ pf pg fun a _ b _ af bg => by convert mul_mem af bg using 1; ring
      add_mem' := fun pf pg => two _ _ _ pf pg fun a ha b hb af bg => by convert add_mem (mul_mem hb af) (mul_mem ha bg) using 1; ring
      algebraMap_mem' := fun c => one _ (algebraMap_mem _ c) }
  have l1 : 𝒜.O ⊔ 𝒜.K v ≤ C := one
  have l2 : 𝒜.R S ≤ C := iSup₂_le fun w hw g hg y H => by
    have s : Submodule.span k {a | a ∈ 𝒜.O ∧ a * g ∈ 𝒜.O} ≤ ⟪𝒜.ArrangementSubalgebra S⟫.comap (LinearMap.mulRight k y) :=
      Submodule.span_le.2 fun a ha => H a ha.1 (Algebra.mem_sup_left ha.2)
    rw [← one_mul y]
    refine Submodule.mul_induction_on (C := fun t => t * y ∈ 𝒜.ArrangementSubalgebra S) (h.flat w g hg) (fun a ha b hb => ?_)
      fun a b ha hb => by rw [add_mul]; exact add_mem ha hb
    rw [mul_right_comm]; exact mul_mem (s ha) (sup_le_sup_left (K_le hw) 𝒜.O hb)
  have l : 𝒜.ArrangementSubalgebra (insert v S) ≤ C := by rw [Oh_insert_eq_sup, Arr.ArrangementSubalgebra, sup_right_comm]; exact sup_le l1 l2
  exact l hf f fun a ha af => O_le (no_pole h e le_sup_left (up O_le) (up (h.I_le ξ)) (div h e af) (mul_mem (O_le ha) o))

theorem regular_mem (W : Submodule E V) (ξ : Dual E V) (hf : f ∈ 𝒜.R W) (o : f ∈ 𝒜.O) : f ∈ 𝒜.R ↑(W ⊓ LinearMap.ker ξ) := by
  classical
  have co : 𝒜.R ↑(W ⊓ LinearMap.ker ξ) ≤ PolarCoefficientAlgebra 𝒜 ξ := le_sup_of_le_right (R_mono fun _ t => t.2)
  have kB : ∀ w ∈ W, ξ w = 0 → 𝒜.K w ≤ 𝒜.R ↑(W ⊓ LinearMap.ker ξ) := fun w a b => K_le ⟨a, b⟩
  generalize 𝒜.R ↑(W ⊓ LinearMap.ker ξ) = B at co kB ⊢
  let G : {v // v ∈ W ∧ ξ v = 1} → Submodule k A := fun v => ⟪B ⊔ 𝒜.K v⟫
  have mG : ∀ v, G v ≤ ⟪B⟫ ⊔ ⨆ v, G v := fun v => le_sup_of_le_right (le_iSup G v)
  have := stab (𝒜 := 𝒜) (S := W) (B := B) (M := ⟪B⟫ ⊔ ⨆ v, G v) (fun w hw => ?_) le_sup_left (Algebra.mem_sup_left hf)
  · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨J, hJ⟩ := Submodule.exists_finset_of_mem_iSup _ hb
    have m := e ▸ Submodule.add_mem_sup ha hJ
    clear hJ
    induction J using Finset.induction with
    | empty => simpa using m
    | insert v J hv ih =>
      rw [Finset.iSup_insert, sup_comm (G v), ← sup_assoc] at m
      have ob := co.trans (co_off h v.2.2)
      refine ih (no_pole h v.2.2 co (sup_le (up ob) (iSup₂_le fun w hw => up (sup_le ob (K_off fun d => ?_)))) le_sup_left m (O_le o))
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 d
      obtain rfl : c = 1 := by simpa [v.2.2, w.2.2] using congrArg ξ hc
      rw [one_smul] at hc
      exact hv (Subtype.ext hc ▸ hw)
  rw [mul_comm, Submodule.sup_mul, Submodule.iSup_mul, sup_le_iff, iSup_le_iff]
  simp only [G, mul_eq]
  by_cases z : ξ w = 0
  · have := kB w hw z
    exact ⟨le_sup_of_le_left (up (sup_le le_rfl this)), fun v => (up (sup_le le_rfl (this.trans le_sup_left))).trans (mG v)⟩
  obtain ⟨x, e⟩ : ∃ x : {v // v ∈ W ∧ ξ v = 1}, 𝒜.K x = 𝒜.K w := ⟨⟨(ξ w)⁻¹ • w, W.smul_mem _ hw, by simp [z]⟩, K_eq h (inv_ne_zero z) w⟩
  rw [← e]
  exact ⟨mG x, fun v => (fay_identity h (-1) (kB _ (add_mem x.2.1 (W.smul_mem _ v.2.1)) (by simp [x.2.2, v.2.2]))).trans (sup_le (mG x) (mG v))⟩

theorem rational_fin [FiniteDimensional E V] (W : Submodule E V) (fin : S.Finite) (sub : S ⊆ W) : 𝒜.R W ⊓ 𝒜.ArrangementSubalgebra S ≤ 𝒜.R S := by
  induction W using WellFoundedLT.induction generalizing S with | _ W IH
  have ex : ∀ v ∈ W, v ≠ 0 → ∃ ξ : Dual E V, ξ v = 1 ∧ W ⊓ LinearMap.ker ξ < W := fun v hv v0 =>
    (Projective.exists_dual_eq_one E v0).imp fun ξ e => ⟨e, inf_lt_left.2 fun le => by simpa [e] using le hv⟩
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    by_cases z : W = ⊥; · simp [z, Arr.R, h.K_zero]
    obtain ⟨v, hv, v0⟩ := W.ne_bot_iff.1 z
    obtain ⟨ξ, -, lt⟩ := ex v hv v0
    exact fun f hf => IH _ lt Set.finite_empty (by simp) ⟨regular_mem h W ξ hf.1 (by simpa [Arr.ArrangementSubalgebra, Arr.R] using hf.2), hf.2⟩
  | @insert v S _ fin ih =>
    obtain ⟨hv, hS⟩ := Set.insert_subset_iff.1 sub
    by_cases v0 : v = 0; · simpa [Oh_insert_eq_sup, R_insert, v0, h.K_zero] using ih hS
    obtain ⟨ξ, e, lt⟩ := ex v hv v0
    let T := (fun w => w + (-ξ w) • v) '' S
    have pW : ∀ w ∈ W, w + (-ξ w) • v ∈ W ⊓ LinearMap.ker ξ := fun w hw => ⟨W.add_mem hw (W.smul_mem _ hv), by simp [e]⟩
    have TW : T ⊆ ↑(W ⊓ LinearMap.ker ξ) := Set.image_subset_iff.2 fun w hw => pW w (hS hw)
    have m1 : ⟪𝒜.ArrangementSubalgebra (insert v S)⟫ ≤ ⟪Off 𝒜 v⟫ ⊔ ⟪𝒜.O ⊔ (𝒜.R T ⊔ 𝒜.K v)⟫ :=
      scale (move h (S := S) (T := T) (v := v) fun w hw => ⟨_, w, hw, rfl⟩) 𝒜.O (by rw [Arr.ArrangementSubalgebra, R_insert]) (sup_le O_le le_rfl) le_rfl
    have m2 : ⟪𝒜.O ⊔ (𝒜.R T ⊔ 𝒜.K v)⟫ ≤ ⟪Off 𝒜 v⟫ ⊔ ⟪𝒜.I ξ ⊔ 𝒜.R T ⊔ 𝒜.K v⟫ := scale (div h e) (𝒜.R T) (sup_left_comm _ _ _).le
      ((sup_comm _ _).trans_le ((arrangementFunctions_mono fun _ t => (TW t).2).trans (ker_off h e))) (by rw [sup_left_comm, sup_assoc])
    have m4 : 𝒜.R ↑(W ⊓ LinearMap.ker ξ) ⊓ (𝒜.I ξ ⊔ 𝒜.R T) ≤ 𝒜.R T :=
      (inf_le_inf_left _ (sup_le_sup_right (h.I_le ξ) (𝒜.R T))).trans (IH _ lt (S := T) (fin.image _) TW)
    have m3 := move h (S := T) (T := S) (v := v) (by rintro _ ⟨w, hw, rfl⟩; exact ⟨ξ w, by simpa using hw⟩)
    replace m3 := (up (sup_le_sup_right m4 (𝒜.K v))).trans m3
    have m0 := move h (S := (W : Set V)) (T := ((W ⊓ LinearMap.ker ξ : Submodule E V) : Set V)) (v := v) fun w hw => ⟨_, pW w hw⟩
    replace m0 := (up (le_sup_left (a := 𝒜.R W) (b := 𝒜.K v))).trans m0
    rintro f ⟨(f1 : f ∈ 𝒜.R W), (f2 : f ∈ 𝒜.ArrangementSubalgebra _)⟩
    have := coef_inf h e (B := 𝒜.R ↑(W ⊓ LinearMap.ker ξ)) (C := 𝒜.I ξ ⊔ 𝒜.R T) (le_sup_of_le_right (R_mono fun _ t => t.2))
      (sup_le_sup_left (R_mono fun _ t => (TW t).2) _) (m0 f1)
      (m1.trans (sup_le le_sup_left m2) f2)
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (sup_le le_sup_left m3 this)
    rw [← R_insert, Subalgebra.mem_toSubmodule] at hb
    exact add_mem (R_mono (Set.subset_insert _ _) (ih hS ⟨(add_mem_cancel_right (R_mono sub hb)).1 f1,
      hartogs h ((add_mem_cancel_right (R_le hb)).1 f2) ha⟩)) hb

theorem rational [FiniteDimensional E V] (h1 : f ∈ 𝒜.R T) (h2 : f ∈ 𝒜.ArrangementSubalgebra S) : f ∈ 𝒜.R S := by
  classical
  have le : 𝒜.ArrangementSubalgebra S ≤ ⨆ J : Finset S, 𝒜.ArrangementSubalgebra (Subtype.val '' (J : Set S)) :=
    sup_le (le_iSup_of_le ∅ O_le) (iSup₂_le fun w hw => le_iSup_of_le {⟨w, hw⟩} ((K_le (by simp)).trans R_le))
  have := le h2
  rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed (Monotone.directed_le fun (J J' : Finset S) l => arrangementFunctions_mono (Set.image_mono (Finset.coe_subset.2 l))),
    Set.mem_iUnion] at this
  obtain ⟨J, hJ⟩ := this
  exact R_mono (by simp) (rational_fin h ⊤ (J.finite_toSet.image Subtype.val) (by simp) ⟨R_mono (by simp) h1, hJ⟩)

theorem mem_Oh_of_mem_insert_of_mem_insert (d : w ∉ E ∙ v) (h1 : f ∈ 𝒜.ArrangementSubalgebra (insert v S)) (h2 : f ∈ 𝒜.ArrangementSubalgebra (insert w S)) : f ∈ 𝒜.ArrangementSubalgebra S := by
  by_cases! H : ∀ a : E, a • v ∈ S → a = 0
  · rw [Oh_insert_eq_sup] at h2; exact hartogs h h1 (sup_le (le_off h H) (K_off d) h2)
  · obtain ⟨a, ha, a0⟩ := H
    rwa [Oh_insert_eq_sup, ← K_eq h a0, sup_eq_left.2 ((K_le ha).trans R_le)] at h1

theorem exists_ret (e : ξ v = 1) : ∃ ρ : A →ₗ[k] A, ∀ X, X = 𝒜.ArrangementSubalgebra ∨ X = 𝒜.R → ∀ S ⊆ {w | ξ w = 0},
    ⟪X (insert v S)⟫.map ρ ≤ ⟪X S⟫ ∧ ⟪X S⟫ ≤ LinearMap.eqLocus ρ .id := by
  obtain ⟨P, m, sp, z, -⟩ := exists_polar h e
  obtain ⟨ρ, r1, r0⟩ : ∃ ρ : A →ₗ[k] A, (∀ f ∈ Off 𝒜 v, ρ f = f) ∧ ∀ f ∈ P (PolarCoefficientAlgebra 𝒜 ξ), ρ f = 0 := by
    obtain ⟨g, hg⟩ := ((P (PolarCoefficientAlgebra 𝒜 ξ)).mkQ ∘ₗ ⟪Off 𝒜 v⟫.subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun f hf => Subtype.ext (z f ((Submodule.Quotient.mk_eq_zero _).1 hf) f.2))
    exact ⟨⟪Off 𝒜 v⟫.subtype ∘ₗ g ∘ₗ (P (PolarCoefficientAlgebra 𝒜 ξ)).mkQ, fun f hf => congrArg Subtype.val (LinearMap.congr_fun hg ⟨f, hf⟩),
      fun f hf => by simp [(Submodule.Quotient.mk_eq_zero _).2 hf]⟩
  refine ⟨ρ, fun X hX S hS => ?_⟩
  have o := (arrangementFunctions_mono hS).trans (ker_off h e)
  obtain ⟨o, B, b1, b2, b3⟩ : X S ≤ Off 𝒜 v ∧ ∃ B ≤ PolarCoefficientAlgebra 𝒜 ξ, B ≤ X S ∧ ⟪X (insert v S)⟫ ≤ ⟪X S⟫ ⊔ ⟪B ⊔ 𝒜.K v⟫ := by
    rcases hX with rfl | rfl
    · exact ⟨o, 𝒜.I ξ ⊔ 𝒜.R S, sup_le_sup_left (R_mono hS) _, sup_le_sup_right (h.I_le ξ) _,
        scale (div h e) (𝒜.R S) (by rw [Arr.ArrangementSubalgebra, R_insert, sup_left_comm]) (sup_comm _ _).le (by rw [sup_left_comm, sup_assoc])⟩
    · exact ⟨R_le.trans o, 𝒜.R S, le_sup_of_le_right (R_mono hS), le_rfl, by rw [R_insert]; exact le_sup_right⟩
  rw [sp, ← sup_assoc, sup_eq_left.2 (up b2)] at b3
  exact ⟨Submodule.map_le_iff_le_comap.2 (b3.trans (sup_le (fun f hf => by rwa [Submodule.mem_comap, r1 f (o hf)])
    fun f hf => by rw [Submodule.mem_comap, r0 f (m b1 hf)]; exact zero_mem _)), fun f hf => r1 f (o hf)⟩

theorem top_le {n} (b : Basis (Fin n) E V) : ⟪𝒜.ArrangementSubalgebra (.range b)⟫ ≤ ⟪𝒜.R (.range b)⟫ ⊔ lower 𝒜.ArrangementSubalgebra b := by
  have key : ∀ J : Set (Fin n), ⟪𝒜.ArrangementSubalgebra (.range b)⟫ ≤ lower 𝒜.ArrangementSubalgebra b ⊔ ⟪(𝒜.O ⊓ ⨅ η ∈ b.coord '' J, 𝒜.I η) ⊔ 𝒜.R (.range b)⟫ := fun J => by
    induction J, J.toFinite using Set.Finite.induction_on with
    | empty => simp [Arr.ArrangementSubalgebra]
    | @insert j J hj _ ih =>
      have d := Submodule.mul_le (M := ⟪𝒜.O ⊓ ⨅ η ∈ b.coord '' J, 𝒜.I η⟫) (N := ⟪𝒜.K (b j)⟫).2 fun f hf =>
        h.div (b j) (b.coord j) (b.coord '' J) (by simp) (Set.forall_mem_image.2 fun i hi => by simp [ne_of_mem_of_not_mem hi hj]) f hf.1
          fun η hη => biInf_le 𝒜.I hη hf.2
      rw [mul_eq, mul_eq] at d
      refine ih.trans (sup_le le_sup_left (le_trans ?_ (sup_le_sup_right (le_iSup (fun i => ⟪𝒜.ArrangementSubalgebra (b '' {i}ᶜ)⟫) j) _)))
      rw [Set.image_insert_eq, iInf_insert, ← Set.insert_image_compl_eq_range b j, R_insert, Arr.ArrangementSubalgebra]
      have := h.I_le (b.coord j)
      exact scale d (𝒜.R (b '' {j}ᶜ)) (by order) (by order) (by order)
  rw [sup_comm]
  refine (key .univ).trans (sup_le_sup_left (up (sup_le (le_trans (fun f hf => ?_) bot_le) le_rfl)) _)
  exact h.const (b.coord '' .univ) (by simpa using b.dualBasis.span_eq) f hf.1 fun η hη => biInf_le 𝒜.I hη hf.2
end ArtinAllFields.SphereSpectrum.PerfectRings.ArrangementCech
