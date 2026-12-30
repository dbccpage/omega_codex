import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusCharacters
set_option autoImplicit false
open NumberField
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.ConjugateTorusFrobenius

theorem exists_perm {N : ℕ} {α : Type} [DecidableEq α] (f g : Fin N → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Fin N ≃ Fin N, ∀ a, g (σ a) = f a := by
  classical
  have hc : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := by
    intro c
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : ∀ (p : Fin N → Prop) [DecidablePred p], (Finset.univ.filter p).card = (Multiset.filter p Finset.univ.val).card :=
      fun p _ => rfl
    rw [e1, e1]
    simpa [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), fun a => Equiv.ofFiberEquiv_map _ a⟩

theorem reparam {N : ℕ} (P : Multiset (ℤ × ℂ)) (kk tg : Fin N → ℤ) (uu : Fin N → ℂ)
    (hP : P = Finset.univ.val.map (fun a => (kk a, uu a))) (hk : Finset.univ.val.map kk = Finset.univ.val.map tg)
    (hu : ∀ a, (uu a).re = 0) :
    ∃ u : Fin N → ℂ, P = Finset.univ.val.map (fun a => (tg a, u a)) ∧ ∀ a, (u a).re = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm tg kk hk.symm
  refine ⟨fun a => uu (σ a), ?_, fun a => hu _⟩
  rw [hP]
  have : (fun a => (tg a, uu (σ a))) = (fun b => (kk b, uu b)) ∘ σ := by
    funext a; simp [hσ a]
  rw [this, ← Multiset.map_map, Multiset.map_univ_val_equiv]

def cjG {N : ℕ} : GL (Fin N) ℂ →* GL (Fin N) ℂ := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)

theorem conjGL_val_apply₂ {N : ℕ} (t : GL (Fin N) ℂ) (a b : Fin N) : (cjG t).val a b = (starRingEnd ℂ) (t.val a b) := rfl

def IsUnitaryElement₂ {N : ℕ} (t : GL (Fin N) ℂ) : Prop := t.valᴴ * t.val = 1

theorem isUnitaryElement_inv_val {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : (t⁻¹).val = t.valᴴ := by
  have : t.valᴴ * t.val * (t⁻¹).val = (t⁻¹).val := by rw [h, one_mul]
  rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem isUnitaryElement_mul_conjTranspose {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : t.val * t.valᴴ = 1 :=
  mul_eq_one_comm.1 h

theorem isUnitaryElement_mul {N : ℕ} {a b : GL (Fin N) ℂ} (ha : IsUnitaryElement₂ a) (hb : IsUnitaryElement₂ b) : IsUnitaryElement₂ (a * b) := by
  unfold IsUnitaryElement₂ at *
  rw [Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᴴ, ha, Matrix.one_mul, hb]

theorem isUnitaryElement_inv {N : ℕ} {a : GL (Fin N) ℂ} (ha : IsUnitaryElement₂ a) : IsUnitaryElement₂ a⁻¹ := by
  unfold IsUnitaryElement₂
  rw [isUnitaryElement_inv_val ha, Matrix.conjTranspose_conjTranspose]
  exact isUnitaryElement_mul_conjTranspose ha

theorem isUnitaryElement_of_mem_unitaryGroup {N : ℕ} {t : GL (Fin N) ℂ} (h : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : IsUnitaryElement₂ t := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => simp [IsUnitaryElement₂]
  | mul a b _ _ ha hb => exact isUnitaryElement_mul ha hb
  | inv a _ ha => exact isUnitaryElement_inv ha

theorem mem_KU_of_isU {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) :=
  Subgroup.subset_closure h

theorem conjGL_val_eq_map {N : ℕ} (t : GL (Fin N) ℂ) : (cjG t).val = t.val.map (starRingEnd ℂ) := rfl

theorem isUnitaryElement_conjGL {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : IsUnitaryElement₂ (cjG t) := by
  unfold IsUnitaryElement₂ at *
  have := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M.map (starRingEnd ℂ)) h
  rw [conjGL_val_eq_map]
  ext a b
  have h2 := congrFun (congrFun this a) b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul] at h2 ⊢
  have h3 : (starRingEnd ℂ) ((1 : Matrix (Fin N) (Fin N) ℂ) a b) = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [h3] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.star_def]

theorem conjGL_conjGL₆ {N : ℕ} (t : GL (Fin N) ℂ) : cjG (cjG t) = t := by
  ext a b; simp [conjGL_val_apply₂]

theorem theta_eq_conjGL_of_isUnitaryElement {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : ArtinGalois.Fam.inverseTransposeHom₄ t = cjG t := by
  ext a b
  show ((t⁻¹).val)ᵀ a b = _
  rw [isUnitaryElement_inv_val h, conjGL_val_apply₂]
  simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]

theorem theta_conjGL_of_isUnitaryElement {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) : ArtinGalois.Fam.inverseTransposeHom₄ (cjG t) = t := by
  rw [theta_eq_conjGL_of_isUnitaryElement (isUnitaryElement_conjGL h), conjGL_conjGL₆]

theorem diag_conj {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) (hd : ∀ a b, a ≠ b → t.val a b = 0) (a : Fin N) :
    (starRingEnd ℂ) (t.val a a) * t.val a a = 1 := by
  have := congrFun (congrFun h a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at this
  · simpa [Matrix.conjTranspose_apply] using this
  · intro b _ hb; rw [hd b a hb, mul_zero]
  · simp

theorem diag_ne {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) (hd : ∀ a b, a ≠ b → t.val a b = 0) (a : Fin N) :
    t.val a a ≠ 0 := fun h0 => by simpa [h0] using diag_conj h hd a

theorem prod_conjGL_zpow_eq_torusCharacter_neg {N : ℕ} {t : GL (Fin N) ℂ} (h : IsUnitaryElement₂ t) (hd : ∀ a b, a ≠ b → t.val a b = 0) (e : Fin N → ℤ) :
    (∏ a, ((cjG t).val a a) ^ (e a)) = ArtinGalois.HarmonicFormComparison.chT (fun a => -e a) t := by
  unfold ArtinGalois.HarmonicFormComparison.chT
  refine Finset.prod_congr rfl fun a _ => ?_
  have h1 : (starRingEnd ℂ) (t.val a a) = (t.val a a)⁻¹ := eq_inv_of_mul_eq_one_left (diag_conj h hd a)
  rw [conjGL_val_apply₂, h1, inv_zpow, zpow_neg]

end ArtinGaloisProofs.ConjugateTorusFrobenius
