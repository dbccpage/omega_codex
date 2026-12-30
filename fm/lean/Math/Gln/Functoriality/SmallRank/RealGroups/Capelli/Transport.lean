import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
open NumberField Matrix Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.CapelliAlongHomomorphism
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H]
def op (j : GLFin n 𝕜 →* H) (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) (f : H → ℂ) (x : H) : ℂ :=
  elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0
theorem cap_eq (j : GLFin n 𝕜 →* H) (u : ℂ) (φ : H → ℂ) (g : H) : capelli j u φ g =
    ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * (List.finRange n).foldr (op j σ u) φ g := rfl
theorem elementaryLieDerivative_comp_leftTranslate (j : GLFin n 𝕜 →* H) (g : H) (φ : H → ℂ) (a b : Fin n) :
    elementaryLieDerivative (.id _) a b (fun h => φ (g * j h)) = fun h => elementaryLieDerivative j a b φ (g * j h) := funext fun h => by
  simp only [elementaryLieDerivative, lie, MonoidHom.id_apply, map_mul, mul_assoc]
theorem fold_R (j : GLFin n 𝕜 →* H) (g : H) (φ : H → ℂ) (σ u) (L : List (Fin n)) :
    L.foldr (op (.id _) σ u) (fun h => φ (g * j h)) = fun h => L.foldr (op j σ u) φ (g * j h) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.foldr_cons, ih]
    funext h
    simp only [op]
    rw [elementaryLieDerivative_comp_leftTranslate j g (L.foldr (op j σ u) φ)]
theorem cap_R (j : GLFin n 𝕜 →* H) (g : H) (φ : H → ℂ) (u) (h) :
    capelli (.id _) u (fun h => φ (g * j h)) h = capelli j u φ (g * j h) := by
  simp only [cap_eq, fold_R]
theorem cap_one (j : GLFin n 𝕜 →* H) (g : H) (φ : H → ℂ) (u) :
    capelli j u φ g = capelli (.id _) u (fun h => φ (g * j h)) 1 := by
  rw [cap_R, map_one, mul_one]
theorem smooth_translate_of_smoothAt {j : GLFin n 𝕜 →* H} {φ : H → ℂ} (h : SmoothAt j φ) (g : H) : SmoothG fun x => φ (g * j x) := by
  obtain ⟨Φ, a, b⟩ := h g
  exact ⟨Φ, a, fun x => b x⟩
theorem cap_add (C : CapCalc) {f f' : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (hf' : SmoothG f') (u) :
    capelli (.id _) u (f + f') = capelli (.id _) u f + capelli (.id _) u f' := by
  obtain ⟨W, E, θ, hW, -, -, hc, -⟩ := C 𝕜 n
  have := congrArg Subtype.val (map_add (capelliColumnDet E u) ⟨f, (hW f).2 hf⟩ ⟨f', (hW f').2 hf'⟩)
  simpa only [hc, Submodule.coe_add, Submodule.coe_mk] using this
theorem cap_smul (C : CapCalc) {f : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (c : ℂ) (u) :
    capelli (.id _) u (c • f) = c • capelli (.id _) u f := by
  obtain ⟨W, E, θ, hW, -, -, hc, -⟩ := C 𝕜 n
  have := congrArg Subtype.val (map_smul (capelliColumnDet E u) c (⟨f, (hW f).2 hf⟩ : W))
  simpa only [hc, Submodule.coe_smul, Submodule.coe_mk] using this
def Good (j : GLFin n 𝕜 →* H) (l : Multiset ℂ) (φ : H → ℂ) : Prop :=
  SmoothAt j φ ∧ ∀ u g, capelli j u φ g = (l.map (u + ·)).prod * φ g
theorem sa_add {j : GLFin n 𝕜 →* H} {φ φ' : H → ℂ} (h : SmoothAt j φ) (h' : SmoothAt j φ') : SmoothAt j (φ + φ') := fun g => by
  obtain ⟨Φ, a, b⟩ := h g
  obtain ⟨Φ', a', b'⟩ := h' g
  exact ⟨Φ + Φ', a.add a', fun x => congrArg₂ (· + ·) (b x) (b' x)⟩
theorem sa_smul {j : GLFin n 𝕜 →* H} {φ : H → ℂ} (h : SmoothAt j φ) (c : ℂ) : SmoothAt j (c • φ) := fun g => by
  obtain ⟨Φ, a, b⟩ := h g
  exact ⟨c • Φ, a.const_smul c, fun x => congrArg (c • ·) (b x)⟩
theorem sa_zero (j : GLFin n 𝕜 →* H) : SmoothAt j (0 : H → ℂ) := fun g => ⟨0, contDiffOn_const, fun _ => rfl⟩
theorem good_add (C : CapCalc) {j : GLFin n 𝕜 →* H} {l} {φ φ' : H → ℂ} (h : Good j l φ) (h' : Good j l φ') :
    Good j l (φ + φ') := ⟨sa_add h.1 h'.1, fun u g => by
  have e : (fun x => (φ + φ') (g * j x)) = (fun x => φ (g * j x)) + fun x => φ' (g * j x) := rfl
  rw [cap_one, e, cap_add C (smooth_translate_of_smoothAt h.1 g) (smooth_translate_of_smoothAt h'.1 g), Pi.add_apply, ← cap_one, ← cap_one, h.2, h'.2, Pi.add_apply, mul_add]⟩
theorem good_smul (C : CapCalc) {j : GLFin n 𝕜 →* H} {l} {φ : H → ℂ} (h : Good j l φ) (c : ℂ) : Good j l (c • φ) :=
  ⟨sa_smul h.1 c, fun u g => by
    have e : (fun x => (c • φ) (g * j x)) = c • fun x => φ (g * j x) := rfl
    rw [cap_one, e, cap_smul C (smooth_translate_of_smoothAt h.1 g), Pi.smul_apply, ← cap_one, h.2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring⟩
theorem good_zero (C : CapCalc) (j : GLFin n 𝕜 →* H) (l) : Good j l (0 : H → ℂ) := ⟨sa_zero j, fun u g => by
  have e : (fun x => (0 : H → ℂ) (g * j x)) = (0 : ℂ) • fun x => (0 : H → ℂ) (g * j x) := funext fun x => by simp
  have s : SmoothG (fun x => (0 : H → ℂ) (g * j x)) := smooth_translate_of_smoothAt (sa_zero j) g
  rw [cap_one, e, cap_smul C s]; simp⟩
variable {j : GLFin n 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} {P : Submodule ℂ (GLFin n 𝕜 → ℂ)} {T : (GLFin n 𝕜 → ℂ) →ₗ[ℂ] (H → ℂ)}
  {c : GLFin n 𝕜 →* GLFin n 𝕜}
theorem lie_T (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (X) :
    lie c X f ∈ P ∧ lie (j.comp c) X (T f) = T (lie c X f) := by
  obtain ⟨Y, hY⟩ := hc X
  have e : lie c X f = lieDerivativeAlong (.id _) Y f := funext fun g => by
    show deriv (fun t : ℝ => f (g * c (matrixExpGL X t))) 0 = deriv (fun t : ℝ => f (g * MonoidHom.id _ (matrixExpGL Y t))) 0
    simp only [hY, MonoidHom.id_apply]
  refine ⟨e ▸ (hP f hf).2.2.2 Y, funext fun g => ?_⟩
  rw [e]
  show deriv (fun t : ℝ => T f (g * j (c (matrixExpGL X t)))) 0 = _
  simp only [hY]
  exact ((hT f hf).2.2 Y g).deriv
theorem elementaryLieDerivative_eq_lie_single {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (a b : Fin n) (φ : H → ℂ) : elementaryLieDerivative j a b φ =
    (1 / (Module.finrank ℝ 𝕜 : ℂ)) • lie j (single a b 1) φ + (-I / (Module.finrank ℝ 𝕜 : ℂ)) • lie j (single a b RCLike.I) φ :=
  funext fun g => by
    simp only [elementaryLieDerivative, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
theorem elementaryLieDerivative_intertwine (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (a b) :
    elementaryLieDerivative c a b f ∈ P ∧ elementaryLieDerivative (j.comp c) a b (T f) = T (elementaryLieDerivative c a b f) := by
  have h1 := lie_T hc hP hT hf (single a b 1)
  have h2 := lie_T hc hP hT hf (single a b RCLike.I)
  rw [elementaryLieDerivative_eq_lie_single, elementaryLieDerivative_eq_lie_single, h1.2, h2.2, map_add, map_smul, map_smul]
  exact ⟨P.add_mem (P.smul_mem _ h1.1) (P.smul_mem _ h2.1), rfl⟩
theorem op_eq {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (σ u b) (φ : H → ℂ) : op j σ u b φ =
    elementaryLieDerivative j (σ b) b φ + (if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) else 0) • φ := funext fun g => by
  simp only [op, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp
theorem op_T (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (σ u b) :
    op c σ u b f ∈ P ∧ op (j.comp c) σ u b (T f) = T (op c σ u b f) := by
  have h := elementaryLieDerivative_intertwine hc hP hT hf (σ b) b
  rw [op_eq, op_eq, h.2, map_add, map_smul]
  exact ⟨P.add_mem h.1 (P.smul_mem _ hf), rfl⟩
theorem fold_T (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (σ u)
    (L : List (Fin n)) : L.foldr (op c σ u) f ∈ P ∧ L.foldr (op (j.comp c) σ u) (T f) = T (L.foldr (op c σ u) f) := by
  induction L with
  | nil => exact ⟨hf, rfl⟩
  | cons b L ih =>
    have := op_T hc hP hT ih.1 σ u b
    simp only [List.foldr_cons, ih.2]
    exact this
theorem cap_T (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P) (u) :
    capelli (j.comp c) u (T f) = T (capelli c u f) := by
  have e : capelli c u f = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) • (List.finRange n).foldr (op c σ u) f :=
    funext fun g => by simp only [cap_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e, map_sum]
  funext g
  simp only [cap_eq, (fold_T hc hP hT hf _ u _).2, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
theorem gen (C : CapCalc) (hc : ∀ X, ∃ Y, ∀ t, c (matrixExpGL X t) = matrixExpGL Y t) {S : Set (GLFin n 𝕜 → ℂ)}
    (hP : IsGK (Submodule.span ℂ S)) (hT : IsGKModuleMap j (Submodule.span ℂ S) V T)
    (hs : ∀ f ∈ Submodule.span ℂ S, SmoothAt (j.comp c) (T f)) {l : Multiset ℂ}
    (hS : ∀ f ∈ S, ∀ z g, capelli c z f g = (l.map (z + ·)).prod * f g) :
    ∀ f ∈ Submodule.span ℂ S, Good (j.comp c) l (T f) := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    refine ⟨hs f (Submodule.subset_span hf), fun u g => ?_⟩
    have e : capelli c u f = (l.map (u + ·)).prod • f := funext fun g => hS f hf u g
    rw [cap_T hc hP hT (Submodule.subset_span hf), e, map_smul]
    rfl
  | zero => rw [map_zero]; exact good_zero C _ l
  | add a b _ _ ha hb => rw [map_add]; exact good_add C ha hb
  | smul r a _ ha => rw [map_smul]; exact good_smul C ha r
theorem clo (C : CapCalc) {j : GLFin n 𝕜 →* H} {l : Multiset ℂ} {S : Set (H → ℂ)} (hS : ∀ φ ∈ S, Good j l φ) :
    ∀ φ ∈ Submodule.span ℂ S, Good j l φ := fun f hf => by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hS f hf
  | zero => exact good_zero C _ l
  | add a b _ _ ha hb => exact good_add C ha hb
  | smul r a _ ha => exact good_smul C ha r
end
end RamanujanSelberg.CapelliAlongHomomorphism
