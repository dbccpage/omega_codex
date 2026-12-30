import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {S J J' : Type} [CommRing S] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {m k : ℕ}

def glEv (w : Ten S J n) (A : Matrix (Fin n) (Fin m) S) : Ten S J m :=
  fun I => ∑ i : J → Fin n, w i * ∏ s, A (i s) (I s)

theorem glEv_mul (w : Ten S J n) (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin k) S) :
    glEv (glEv w A) B = glEv w (A * B) := by
  funext I
  simp only [glEv, Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem glEv_smul (c : S) (w : Ten S J n) (A : Matrix (Fin n) (Fin m) S) :
    glEv (c • w) A = c • glEv w A := by
  funext I
  simp [glEv, Finset.mul_sum, mul_assoc]

theorem glEv_eig {w : Ten S J n} {A : Matrix (Fin n) (Fin m) S} {R R'} {c : S}
    (h : A * R' = R * A) (hw : ev w R = c • w) : ev (glEv w A) R' = c • glEv w A := by
  show glEv (glEv w A) R' = _
  have hw' : glEv w R = c • w := hw
  rw [glEv_mul, h, ← glEv_mul, hw', glEv_smul]

theorem glEv_ne {w : Ten S J n} {A : Matrix (Fin n) (Fin m) S} {B : Matrix (Fin m) (Fin n) S}
    (h : A * B = 1) (hw : w ≠ 0) :
    glEv w A ≠ 0 := fun h0 => hw <| by
  have := glEv_mul w A B
  rw [h0, h] at this
  rw [← ev_one w]
  refine this.symm.trans ?_
  funext I
  simp [glEv]

def glPi (S : Type) [CommRing S] (ι : Fin n → Fin m) : Matrix (Fin n) (Fin m) S :=
  of fun a b => if ι a = b then 1 else 0

theorem glPi_mul (ι : Fin n → Fin m) (B : Matrix (Fin m) (Fin k) S) :
    glPi S ι * B = B.submatrix ι id := by
  ext a b
  simp [glPi, Matrix.mul_apply]

theorem glEv_pi {ι : Fin n → Fin m} (hι : Function.Injective ι) (w : Ten S J n) (I : J → Fin n) :
    glEv w (glPi S ι) (ι ∘ I) = w I := by
  rw [← congrFun (ev_one w) I]
  simp [glEv, ev, glPi, hι.eq_iff, Matrix.one_apply]

theorem gl_der_pi {ι : Fin n → Fin m} (hι : Function.Injective ι) (w : Ten S J n) (X : Mat S m)
    (I : J → Fin n) : der X (glEv w (glPi S ι)) (ι ∘ I) = der (X.submatrix ι ι) w I := by
  refine Finset.sum_congr rfl fun s _ => (Fintype.sum_of_injective ι hι _ _ (fun b hb => ?_)
    fun a => ?_).symm
  · have : glEv w (glPi S ι) (Function.update (ι ∘ I) s b) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ s), mul_zero]
        have : ι (i s) ≠ b := fun h => hb ⟨_, h⟩
        simp [glPi, this]
    rw [this, zero_mul]
  · rw [← Function.comp_update, glEv_pi hι]
    rfl

def tensorProductSum (u : Ten S J n) (v : Ten S J' n) : Ten S (J ⊕ J') n :=
  fun I => u (I ∘ Sum.inl) * v (I ∘ Sum.inr)

theorem eval_tensorProductSum (u : Ten S J n) (v : Ten S J' n) (R) : ev (tensorProductSum u v) R = tensorProductSum (ev u R) (ev v R) := by
  funext I
  simp only [tensorProductSum, ev, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun i => ?_
  rw [Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

theorem derivation_tensorProductSum (u : Ten S J n) (v : Ten S J' n) (X) (I I') :
    der X (tensorProductSum u v) (Sum.elim I I') = der X u I * v I' + u I * der X v I' := by
  simp only [der, tensorProductSum, Fintype.sum_sum_type, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  · simp only [Sum.update_elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl]
    ring
  · simp only [Sum.update_elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr]
    ring

def tensorProductFamily (u : J' → Ten S J n) : Ten S (J' × J) n := fun I => ∏ q, u q fun s => I (q, s)

theorem eval_tensorProductFamily (u : J' → Ten S J n) (R) : ev (tensorProductFamily u) R = tensorProductFamily fun q => ev (u q) R := by
  funext I
  simp only [tensorProductFamily, ev, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun i => ?_
  rw [Fintype.prod_prod_type, Finset.prod_mul_distrib]
  rfl

theorem tensorProductFamily_eigenvector {u : J' → Ten S J n} {R} {c : J' → S} (h : ∀ q, ev (u q) R = c q • u q) :
    ev (tensorProductFamily u) R = (∏ q, c q) • tensorProductFamily u := by
  rw [eval_tensorProductFamily]
  funext I
  simp [tensorProductFamily, h, Finset.prod_mul_distrib]

theorem tensorProductSum_eigenvector {u : Ten S J n} {v : Ten S J' n} {R} {a b : S} (h : ev u R = a • u)
    (h' : ev v R = b • v) : ev (tensorProductSum u v) R = (a * b) • tensorProductSum u v := by
  rw [eval_tensorProductSum, h, h']
  funext I
  simp only [tensorProductSum, Pi.smul_apply, smul_eq_mul]
  ring

theorem tensor_eval_comp_equiv (φ : J ≃ J') (w : Ten S J n) (R) :
    ev (fun I : J' → Fin n => w (I ∘ φ)) R = fun I => ev w R (I ∘ φ) := by
  funext I
  refine Fintype.sum_equiv (φ.symm.arrowCongr (Equiv.refl _)) _ _ fun i => ?_
  rw [← φ.prod_comp]
  rfl

theorem tensor_derivation_comp_equiv (φ : J ≃ J') (w : Ten S J n) (X) (I : J' → Fin n) :
    der X (fun I : J' → Fin n => w (I ∘ φ)) I = der X w (I ∘ φ) := by
  refine (Fintype.sum_equiv φ _ _ fun s => Finset.sum_congr rfl fun a _ => ?_).symm
  simp only [Function.update_comp_eq_of_injective _ φ.injective]
  rfl

def glKill (ξ : Mat ℝ n) : Set (Mat ℚ n) :=
  {X | ∀ t : Σ m : ℕ, {w : Ten ℚ (Fin m) n // der ξ (fun i => (w i : ℝ)) = 0}, der X t.2.1 = 0}

theorem gl_mem_kill (ξ : Mat ℝ m) (ι : Fin n → Fin m) : ξ.submatrix ι ι ∈
    Submodule.span ℝ (qr '' ((fun X => X.submatrix ι ι) '' glKill ξ)) := by
  have := der_baseChange (F := ℝ) (X := ξ)
    (fun t : Σ k : ℕ, {w : Ten ℚ (Fin k) m // der ξ (fun i => (w i : ℝ)) = 0} => t.2.1)
    fun t => t.2.2
  generalize hK : glKill ξ = K
  change ξ ∈ Submodule.span ℝ (_ '' glKill ξ) at this
  rw [hK] at this
  clear hK
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    exact Submodule.subset_span ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul c x _ a => exact Submodule.smul_mem _ c a

theorem gl_hodge {K : IntermediateField ℚ ℂ} {X : GalRep K n} {ξ} (h : TensorAll X ξ) {l j : ℕ}
    [Fact l.Prime] {e : Ten ℚ_[l] J n} (he : e ≠ 0) (ht : IsTateTensorAt X l j e) :
    Fintype.card J = 2 * j ∧ ∀ Y ∈ glKill ξ, der (Y.map (↑)) e = 0 := by
  let φ := Fintype.equivFin J
  have back : ∀ I : J → Fin n, (I ∘ φ.symm) ∘ φ = I := fun I => funext fun s => by simp
  obtain ⟨F, hF, H⟩ := ht
  rcases (h _ j l fun I => e (I ∘ φ)).1 ⟨F, hF, fun γ h1 R h2 => by
    rw [tensor_eval_comp_equiv, H γ h1 R h2]; rfl⟩ with h0 | ⟨h1, h2⟩
  · exact (he (funext fun I => by simpa [back] using congrFun h0 (I ∘ φ.symm))).elim
  refine ⟨h1, fun Y hY => funext fun I => ?_⟩
  rw [← back I, ← tensor_derivation_comp_equiv]
  obtain ⟨L, hL⟩ := exists_derLin (S := ℚ_[l]) (J := Fin (Fintype.card J)) (n := n)
  obtain ⟨L', hL'⟩ := exists_derLin (S := ℚ) (J := Fin (Fintype.card J)) (n := n)
  have k1 : Hdg ξ (Fin (Fintype.card J)) ≤ LinearMap.ker (L' Y) :=
    Submodule.span_le.2 fun w hw => (hL' Y w).trans (hY ⟨_, w, hw⟩)
  have k2 : bc ℚ_[l] (Hdg ξ (Fin (Fintype.card J))) ≤ LinearMap.ker (L (Y.map (↑))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    have h3 : der Y w = 0 := (hL' Y w).symm.trans (k1 hw)
    have := der_map (algebraMap ℚ ℚ_[l]) w Y
    rw [h3] at this
    refine (hL _ _).trans (this.symm.trans ?_)
    funext i
    simp
  exact congrFun ((hL _ _).symm.trans (k2 h2)) _

end MumfordTateTateForms
