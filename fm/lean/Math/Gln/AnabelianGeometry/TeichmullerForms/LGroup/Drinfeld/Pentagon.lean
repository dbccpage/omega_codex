import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Drinfeld.Hexagon

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
open Function SurfaceGroup

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] {φ : Aut Tripod} {f : Tripod} {m : Completion (Multiplicative ℤ)}

abbrev loop (i : Fin 4) : ProSurface 0 4 := η (c i)

theorem c_three : (c 3 : SurfaceGroup 0 4) = (c 0 * c 1 * c 2)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [AnabelianReciprocityLaw.surfaceWord, mul_assoc] using relation (g := 0) (n := 4))

attribute [local simp] c_three Tripod.c_two mul_assoc loop x y

theorem exists_hom (u v w : P) : ∃ j : ProSurface 0 4 →ₜ* P, j (loop 0) = u ∧ j (loop 1) = v ∧ j (loop 2) = w :=
  ⟨Completion.lift (lift ![] ![] ![u, v, w, (u * v * w)⁻¹] (by simp [AnabelianReciprocityLaw.surfaceWord])), by simp⟩

omit [CompactSpace P] in
theorem map_apply_eq_conj {j : ProSurface 0 4 →ₜ* P} {A : Aut (ProSurface 0 4)} {u : P}
    (h : ∀ z ∈ [loop 0, loop 1, loop 2], j (A z) = u * j z * u⁻¹) (z) : j (A z) = u * j z * u⁻¹ := by
  simp only [List.forall_mem_cons] at h
  exact congr($(ProSurface.hom_ext (f := j.comp A.hom) (f' := (inn u).hom.comp j) (by simp) (by simp)
    fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2.1]) z)

def extendable : Subgroup (Aut (ProSurface 0 4)) where
  carrier := {A | ∃ φ, Extends A φ}
  one_mem' := ⟨1, extends_of_mem_braids (h := le_rfl) (one_mem _)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, h.inv⟩

theorem innerAut_mem_extendable (γ) : inn γ ∈ extendable := ⟨1, extends_of_mem_braids (innerAut_mem_braids le_rfl γ)⟩

theorem isClosed_extendable : IsClosed (extendable : Set (Aut (ProSurface 0 4))) := by
  simpa [Set.image, extendable] using isClosedMap_fst_of_compactSpace _ (isClosed_extends (g := 0) (n := 4))

theorem exists_rotation : ∃ R ∈ extendable, R (loop 0) = loop 1 ∧ R (loop 1) = loop 2 ∧ R (loop 2) = loop 3 := by
  obtain ⟨A, h, -, e⟩ := exists_mappingClass (n := 3) ![c 1, c 2, c 3, c 0] ![c 3, c 0, c 1, c 2] 1
    (.addRight 1) (by simp [AnabelianReciprocityLaw.surfaceWord]) (by simp [AnabelianReciprocityLaw.surfaceWord]) fun i => by fin_cases i <;> simp
  exact ⟨A, ⟨1, h⟩, e 0, e 1, e 2⟩

theorem exists_twist : ∃ T ∈ extendable, T (loop 0) = (loop 1)⁻¹ * loop 0 * loop 1 ∧
    T (loop 1) = (loop 0 * loop 1)⁻¹ * loop 1 * (loop 0 * loop 1) ∧ T (loop 2) = loop 2 := by
  obtain ⟨A, h, -, e⟩ := exists_mappingClass (n := 3) ![c 1, (c 1)⁻¹ * c 0 * c 1, c 2, c 3]
    ![c 0 * c 1 * (c 0)⁻¹, c 0, c 2, c 3] ![1, (c 1)⁻¹, 1, 1] (.swap 0 1) (by simp [AnabelianReciprocityLaw.surfaceWord])
    (by simp [AnabelianReciprocityLaw.surfaceWord]) fun i => by fin_cases i <;> simp [Equiv.swap_apply_def]
  exact ⟨A * A, ⟨_, h.mul h⟩, by simp [e]⟩

theorem exists_twist' : ∃ T ∈ extendable, T (loop 0) = loop 0 ∧ T (loop 1) = (loop 2)⁻¹ * loop 1 * loop 2 ∧
    T (loop 2) = (loop 1 * loop 2)⁻¹ * loop 2 * (loop 1 * loop 2) := by
  obtain ⟨A, h, -, e⟩ := exists_mappingClass (n := 3) ![c 0, c 2, (c 2)⁻¹ * c 1 * c 2, c 3]
    ![c 0, c 1 * c 2 * (c 1)⁻¹, c 1, c 3] ![1, 1, (c 2)⁻¹, 1] (.swap 1 2) (by simp [AnabelianReciprocityLaw.surfaceWord])
    (by simp [AnabelianReciprocityLaw.surfaceWord]) fun i => by fin_cases i <;> simp [Equiv.swap_apply_def]
  exact ⟨A * A, ⟨_, h.mul h⟩, by simp [e]⟩

theorem image_inertia {g n} {i : Fin n} {A : Aut (ProSurface g n)} (h : A (η (c i)) = η (c i)) :
    A '' inertia g i = inertia g i := Set.EqOn.image_eq_self fun z hz => by
  obtain ⟨k, rfl⟩ := mem_inertia.1 hz
  simp [h]

theorem IsSymmetric.exists_glued (S : IsSymmetric φ f m) (h : Extends φ φ) : ∃ X ∈ extendable,
    Acts X 1 (loop 0 * loop 1) (loop 2) φ ∧ Acts X 1 (loop 0 * loop 1)⁻¹ (loop 1) φ := by
  obtain ⟨γ, hγ⟩ : ∃ γ, Acts φ γ (η (c 2)) y φ := ⟨_, by simpa using S.swap (S.halfTwist S.acts_swap)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, Acts φ δ (η (c 2)) x φ := ⟨_, by simpa using S.halfTwist hγ⟩
  have hα : Extends (inn γ * φ) φ := h.congr (by simp) rfl
  have hz : (inn γ * φ) (η (c 2)) = _ := S.apply_left hγ
  obtain ⟨β, ψ, hβ, hψ, left, right⟩ := hα.exists_glued (n := 2) (by simp) <| by
    obtain ⟨ε, hε⟩ := (mapsCusp_iff (i := 2) (j := 2) (α := inn γ * φ) (by simp)).2
      ⟨1, _, by rw [hz, one_mul, inv_one, mul_one]⟩
    obtain ⟨z, hk, e⟩ := hε.le ⟨η (c 2), mem_inertia.2 ⟨η (.ofAdd 1), by simp⟩, rfl⟩
    obtain ⟨k, rfl⟩ := mem_inertia.1 hk
    obtain ⟨l, rfl⟩ := exists_power_eq (inn γ * φ) (ε := ε⁻¹) (by rw [← e, map_inv, Aut.inv_apply_self]) (e.trans hz)
    exact hε.trans (image_inertia (commute_power (.refl _) l).symm.mul_inv_cancel)
  obtain ⟨ε, hε⟩ := outer_eq_outer.1 hψ.symm
  replace hδ : Acts ψ (δ * ε) (η (c 2)) x φ := .acts_of_innerAut_mul (hε ▸ hδ)
  have h₁ : Acts β 1 (loop 0 * loop 1)⁻¹ (loop 1) φ := fun w => by
    simpa [splitLast, Fin.snoc] using (left _).trans congr(hat splitLast $(hγ w))
  have tz : tripod (g := 0) (n := 2) (η (c 2)) = loop 0 * loop 1 := by simp [tripod]
  have tx : tripod (g := 0) (n := 2) x = loop 2 := by simp [tripod]
  have hψz : ψ (η (c 2)) = power (η (c 2)) (m ^ 2 * η (.ofAdd 1)) := by
    refine tripod_injective (g := 0) (n := 2) (by simp) ?_
    have := S.apply_left h₁
    rwa [one_mul, inv_one, mul_one, map_inv, power_inv, inv_inj, ← tz, right, ← map_power tripod] at this
  obtain ⟨k, hk⟩ := exists_power_eq ψ (ε := 1) (δ := δ * ε) (by rw [map_one, Aut.one_apply, hψz])
    ((congr(δ * ε * $hψz * (δ * ε)⁻¹)).symm.trans (S.apply_left hδ))
  have h₂ : Acts β (power (loop 0 * loop 1) k) (loop 0 * loop 1) (loop 2) φ := fun w => by
    have := congr(tripod (g := 0) (n := 2) $(hδ w))
    rwa [← hk, map_mul, map_mul, map_inv, ← right, map_word tripod, map_word tripod, map_power, tz, tx] at this
  obtain ⟨T, hT, e⟩ := exists_twist
  have fixed (z) (hz : (inn (loop 0 * loop 1) * T) z = z) : power (inn (loop 0 * loop 1) * T) k z = z := by
    rw [power_apply (e := 1) (map_one _) (by rw [hz]; simp)]; simp
  refine ⟨power (inn (loop 0 * loop 1) * T) k * β, mul_mem ?_ ⟨φ, hα.step (by simp) hβ⟩,
    h₂.mul (fixed _ (by simp [e])) (power_apply (by simp [e]) (by simp [e]) k)
      (power_apply (by simp [e]) (by simp [e]) k),
    h₁.mul (map_one _) ((fixed _ (by simp [e])).trans (by simp)) ((fixed _ (by simp [e])).trans (by simp))⟩
  simpa using word_mem isClosed_extendable (mul_mem (innerAut_mem_extendable (loop 0 * loop 1)) hT) (one_mem _) (power x k)

section cusp
variable {R X Y A B : Aut (ProSurface 0 4)} {t : ProSurface 0 4} {q : ProSurface 0 4 →ₜ* Tripod}
  (ht : R t = η (c (.last 3))) (hq : ∀ z, hat fillLast (R z) = q z)
include ht hq

theorem exists_descent {l} (hX : X t = power t l) : ∃ α : Aut Tripod, ∀ z, q (X z) = α (q z) := by
  obtain ⟨α, hα⟩ := exists_fill (n := 3) (by simp) (R * X * R⁻¹) fun i hi => by
    obtain rfl : i = .last 3 := Fin.last_le_iff.1 hi
    exact (mapsCusp_iff (by simp)).2 ⟨1, l, by rw [← ht]; simp [hX]⟩
  exact ⟨α, fun z => by simpa [← hq] using hα (R z)⟩

theorem exists_eq_innerAut_power (hR : R ∈ extendable) (hX : X ∈ extendable) (h : X t = t) (h' : ∀ z, q (X z) = q z) :
    ∃ k, X = inn (power t k) := by
  obtain ⟨ψ, hψ⟩ := mul_mem (mul_mem hR hX) (inv_mem hR)
  have hc := image_inertia (A := R * X * R⁻¹) (i := .last 3) (by rw [← ht]; simp [h])
  obtain ⟨α, hα⟩ := hψ.exists_isStep (n := 3) (by simp) ⟨1, by rw [hc, image_inertia (by simp)]⟩
  obtain ⟨γ, hγ, e⟩ := eq_innerAut_of_fillLast_eq (n := 3) (by simp) (fun p => (hα.normalises p).2) hc
    ((EquivLike.surjective R).forall.2 (by simp [hq, h']))
  obtain ⟨k, rfl⟩ := mem_inertia.1 hγ
  rw [← ht, ← map_power R, ← conj_innerAut] at e
  exact ⟨k, mul_left_cancel (mul_right_cancel e)⟩

theorem IsSymmetric.compare (S : IsSymmetric φ f m) (hR : R ∈ extendable) (hX : X ∈ extendable)
    (hY : Y ∈ extendable) (hA : A ∈ extendable) (hB : B ∈ extendable) {γ δ γ' s s' u v u' v'}
    (h₁ : Acts X γ t s φ) (h₂ : Acts Y δ t s' φ) (h₃ : Acts X γ' u v φ) (h₄ : Acts Y 1 v' u' φ)
    (hs : Surjective (word (q u) (q v)))
    (h : q γ' = q γ ∧ q δ = 1 ∧ q u' = q u ∧ q v' = q v ∧ A t = t ∧ B t = t ∧
      ∀ z ∈ [loop 0, loop 1, loop 2], q (A z) = q u * q z * (q u)⁻¹ ∧ q (B z) = q v * q z * (q v)⁻¹) :
    ∃ k l, Y = inn (δ⁻¹ * power (power t l) k) * word A B f * inn γ * X := by
  obtain ⟨hγ, hδ, hu, hv, hAt, hBt, h⟩ := h
  have e₁ : (word A B f * (inn γ * X)) t = power t (m ^ 2 * η (.ofAdd 1)) := by
    rw [Aut.mul_apply, Aut.mul_apply, innerAut_apply, S.apply_left h₁, map_power, word_apply_eq_self hAt hBt]
  have e₂ : (inn δ * Y) t = _ := S.apply_left h₂
  obtain ⟨α, hα⟩ := exists_descent ht hq e₁
  obtain ⟨β, hβ⟩ := exists_descent ht hq e₂
  obtain rfl : α = β := Aut.ext <| hs.forall.2 fun w => by
    have e₃ := congr(q $(h₃ w))
    have e₄ := congr(q $(S.swap h₄ w))
    conv_rhs => rw [← hu, ← hv]
    rw [← map_word q, ← map_word q, ← hα, ← hβ, Aut.mul_apply, map_word_apply q
      (map_apply_eq_conj fun z hz => (h z hz).1) (map_apply_eq_conj fun z hz => (h z hz).2)]
    simp only [map_mul, map_inv, map_word q, hu, hv, hγ, mul_one, S.twoCycle (q u) (q v)] at e₃ e₄
    simp only [Aut.mul_apply, innerAut_apply, map_mul, map_inv, e₃, hδ, ← e₄]
    group
  obtain ⟨k, hk⟩ := exists_eq_innerAut_power ht hq hR (mul_mem (inv_mem (mul_mem (word_mem isClosed_extendable hA hB f)
    (mul_mem (innerAut_mem_extendable γ) hX))) (mul_mem (innerAut_mem_extendable δ) hY))
    (by rw [Aut.mul_apply, e₂, ← e₁, Aut.inv_apply_self])
    fun z => EquivLike.injective α (by rw [← hα, Aut.mul_apply _⁻¹, Aut.apply_inv_self, hβ])
  refine ⟨k, m ^ 2 * η (.ofAdd 1), ?_⟩
  rw [map_mul, ← e₁, ← map_power (word A B f * (inn γ * X)), ← conj_innerAut, ← hk, map_inv]
  group

end cusp

def AreTwists (s t u v w : P) : Prop :=
  inn s u = v⁻¹ * u * v ∧ inn s v = (u * v)⁻¹ * v * (u * v) ∧ inn s w = w ∧
    inn t u = u ∧ inn t v = w⁻¹ * v * w ∧ inn t w = (v * w)⁻¹ * w * (v * w)

theorem IsSymmetric.exists_pentagon (S : IsSymmetric φ f m) (h : Extends φ φ) : ∃ k l k' l', ∀ s t u v w : P,
    AreTwists s t u v w →
    (word (v * w) (u * v * w)⁻¹ f)⁻¹ * power (power (u * v * w)⁻¹ l) k * word s t f * word w (u * v * w)⁻¹ f =
      (word (v * w)⁻¹ w f)⁻¹ * power (power w l') k' * word s (v * w * t) f := by
  obtain ⟨R, hR, r⟩ := exists_rotation
  obtain ⟨A, hA, a⟩ := exists_twist
  obtain ⟨B, hB, b⟩ := exists_twist'
  obtain ⟨X, hX, h₁, h₂⟩ := S.exists_glued h
  have hY := mul_mem (mul_mem hR hX) (inv_mem hR)
  have h₃ : Acts (R * X * R⁻¹) 1 (loop 1 * loop 2) (loop 0 * loop 1 * loop 2)⁻¹ φ := by
    simpa [r] using h₁.conj R
  have h₄ : Acts (R * X * R⁻¹) 1 (loop 1 * loop 2)⁻¹ (loop 2) φ := by simpa [r] using h₂.conj R
  have h₅ := S.halfTwist (S.swap h₁)
  have f₁ (z : Tripod) : word z 1 f = 1 := word_eq_one S.commutator (.one_right z)
  have f₂ : word (x * y) (y⁻¹ * x⁻¹) f = 1 := word_eq_one S.commutator (by simp [commute_iff_eq])
  obtain ⟨k, l, e⟩ := S.compare (R := 1) (q := hat fillLast) (by simp) (fun _ => rfl) (one_mem _) hX hY hA hB
    (S.swap h₅) (S.swap h₃) (S.halfTwist h₂) h₄ (word_surjective y (x * y)⁻¹ (by simp) (by simp))
    (by simp [a, b, f₁, f₂])
  obtain ⟨k', l', e'⟩ := S.compare (q := (hat fillLast).comp R.hom) r.2.2 (fun _ => rfl) hR hX hY hA
    (mul_mem (innerAut_mem_extendable (loop 1 * loop 2)) hB) h₅ (S.swap h₄) h₂ h₃
    (word_surjective x (y * x)⁻¹ (by simp [r]) (by simp [r])) (by simp [r, a, b, f₁])
  refine ⟨k, l, k', l', fun s t u v w H => ?_⟩
  obtain ⟨j, hj⟩ := exists_hom u v w
  simp only [AreTwists, innerAut_apply, mul_assoc] at H
  have hs := map_apply_eq_conj (j := j) (A := A) (u := s) (by simp [a, hj, H])
  have ht := map_apply_eq_conj (j := j) (A := B) (u := t) (by simp [b, hj, H])
  obtain ⟨z, hz, hz'⟩ := exists_word_innerAut_mul j hs ht (loop 1 * loop 2) f
  have transfer {p p' p'' γ} (e : inn p * word A B f * inn (p' * γ) * X =
      inn p'' * word A (inn (loop 1 * loop 2) * B) f * inn γ * X) :
      j p * word s t f * j p' = j p'' * word s (j (loop 1 * loop 2) * t) f := by
    have : p * word A B f p' = p'' * z := innerAut_injective (by simp) <| by
      rw [hz] at e
      simpa [← conj_innerAut] using congr($e * (word A B f * inn γ * X)⁻¹)
    rw [hz']
    simpa [map_word_apply j hs ht] using congr((j $this) * word s t f)
  simpa [hj] using transfer (e.symm.trans e')

theorem IsSymmetric.pentagon (S : IsSymmetric φ f m) (h : Extends φ φ) {s t u v w : P} (H : AreTwists s t u v w) :
    word s (v * w * t) f * word (u * v * w)⁻¹ w f =
      word (v * w)⁻¹ w f * word (u * v * w)⁻¹ (v * w) f * word s t f := by
  obtain ⟨k, l, k', l', e⟩ := S.exists_pentagon (P := P) h
  have h₁ (z : P) : power (power z l) k = 1 := by
    simpa [word_eq_one S.commutator] using e 1 1 z⁻¹ 1 1 (by simp [AreTwists])
  have h₂ : 1 = power (power w l') k' := by
    simpa [word_eq_one S.commutator] using e 1 1 w⁻¹ 1 w (by simp [AreTwists])
  have := e s t u v w H
  rw [h₁, ← h₂, mul_one, mul_one, eq_inv_mul_iff_mul_eq] at this
  rw [← this, S.twoCycle w (u * v * w)⁻¹, S.twoCycle (v * w) (u * v * w)⁻¹]
  simp

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Drinfeld
