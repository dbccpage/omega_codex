import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.PadicHomomorphism
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence
variable {K : Type} [Field K] [NumberField K] (σ τ : K ≃+* K)

def E (a b : ℚ) : Submodule ℚ K where
  carrier := {x | σ x = a • x ∧ τ x = b • x}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => ⟨by rw [map_add, hx.1, hy.1, smul_add], by rw [map_add, hx.2, hy.2, smul_add]⟩
  smul_mem' := fun c x hx => ⟨by rw [map_rat_smul σ, hx.1, smul_comm], by rw [map_rat_smul τ, hx.2, smul_comm]⟩

lemma mem_E {a b : ℚ} {x : K} : x ∈ E σ τ a b ↔ σ x = a • x ∧ τ x = b • x := Iff.rfl

def pr (a b : ℚ) (x : K) : K := (1 / 4 : ℚ) • (x + a • σ x + b • τ x + (a * b) • σ (τ x))

variable {σ τ}

lemma proj_mem₂ (hs : ∀ x, σ (σ x) = x) (ht : ∀ x, τ (τ x) = x) (hc : ∀ x, σ (τ x) = τ (σ x)) {a b : ℚ}
    (ha : a * a = 1) (hb : b * b = 1) (x : K) : pr σ τ a b x ∈ E σ τ a b := by
  have ha' : (a : K) * a = 1 := by exact_mod_cast ha
  have hb' : (b : K) * b = 1 := by exact_mod_cast hb
  have h1 : τ (σ x) = σ (τ x) := (hc x).symm
  have h2 : τ (σ (τ x)) = σ x := by rw [← hc (τ x), ht]
  constructor
  · simp only [pr, map_add, hs, Rat.smul_def, map_mul, map_ratCast]
    push_cast
    linear_combination (-(1 / 4 : K) * (σ x + b * σ (τ x))) * ha'
  · simp only [pr, map_add, Rat.smul_def, map_mul, map_ratCast, ht, h1, h2]
    push_cast
    linear_combination (-(1 / 4 : K) * (τ x + a * σ (τ x))) * hb'

lemma sum_eigenProjection_eq_self (x : K) : pr σ τ 1 1 x + pr σ τ (-1) 1 x + pr σ τ 1 (-1) x + pr σ τ (-1) (-1) x = x := by
  simp only [pr, Rat.smul_def]
  push_cast
  ring

lemma ne_of_four (h : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ) :
    (∃ x, σ x ≠ x) ∧ (∃ x, τ x ≠ x) ∧ (∃ x, σ (τ x) ≠ x) := by
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.ns w
    exact ⟨x, fun e => hx (by rw [e])⟩
  · obtain ⟨w, x, hx⟩ := h.nt
    exact ⟨x, fun e => hx (by rw [e])⟩
  · obtain ⟨x, hx⟩ := h.nst w
    exact ⟨x, fun e => hx (by rw [e])⟩

lemma exists_eigenProjection_ne_zero (h : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ) (a b : ℚ) : ∃ x, pr σ τ a b x ≠ 0 := by
  obtain ⟨⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩⟩ := ne_of_four h
  by_contra hn
  simp only [not_exists, not_not] at hn
  let f : Fin 4 → (K →* K) := ![MonoidHom.id K, σ.toMonoidHom, τ.toMonoidHom, σ.toMonoidHom.comp τ.toMonoidHom]
  have hf : Function.Injective f := by
    intro i j e
    have e' := fun x => DFunLike.congr_fun e x
    fin_cases i <;> fin_cases j <;> simp [f] at e' ⊢
    · exact h1 (e' x1).symm
    · exact h2 (e' x2).symm
    · exact h3 (e' x3).symm
    · exact h1 (e' x1)
    · exact h3 (by rw [e', h.t2])
    · exact h2 (e' x2).symm
    · exact h2 (e' x2)
    · exact h3 (by rw [← e' (τ x3), h.t2])
    · exact h1 (by have := e' (τ x1); rw [h.t2] at this; exact this.symm)
    · exact h3 (e' x3)
    · exact h2 (e' x2)
    · exact h1 (by have := e' (τ x1); rw [h.t2] at this; exact this)
  have li := (linearIndependent_monoidHom K K).comp f hf
  have := Fintype.linearIndependent_iff.1 li ![1, (a : K), (b : K), ((a * b : ℚ) : K)] (by
    funext x
    have := hn x
    simp only [pr, Rat.smul_def] at this
    push_cast at this
    simp [Fin.sum_univ_four, f]
    linear_combination (4 : K) * this) 0
  simp at this

lemma le_chi (h : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ) {a b : ℚ} (ha : a * a = 1) (hb : b * b = 1) :
    Module.finrank ℚ (E σ τ a b) ≤ Module.finrank ℚ (E σ τ (-1) 1) := by
  have ha' : (a : K) * a = 1 := by exact_mod_cast ha
  have hb' : (b : K) * b = 1 := by exact_mod_cast hb
  obtain ⟨y, hy⟩ := exists_eigenProjection_ne_zero h (-a) b
  have fm : pr σ τ (-a) b y ∈ E σ τ (-a) b := proj_mem₂ h.s2 h.t2 h.cm (by rw [neg_mul_neg, ha]) hb y
  generalize pr σ τ (-a) b y = f at fm hy
  let g : E σ τ a b →ₗ[ℚ] E σ τ (-1) 1 :=
    { toFun := fun x => ⟨f * x, by
        obtain ⟨x, hx⟩ := x
        rw [mem_E] at fm hx ⊢
        simp only [map_mul, fm.1, fm.2, hx.1, hx.2, Rat.smul_def]
        push_cast
        constructor
        · linear_combination (-(f * x)) * ha'
        · linear_combination (f * x) * hb'⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c f (x : K)) }
  exact LinearMap.finrank_le_finrank_of_injective (f := g)
    (fun x y e => Subtype.ext (mul_left_cancel₀ hy (congrArg Subtype.val e)))

theorem eig (h : ArtinGalois.AutomorphyLiftingGlobalData.Four σ τ) : ∃ (r : ℕ) (e : Fin r → K), LinearIndependent ℚ e ∧ (∀ j, σ (e j) = -e j) ∧
    (∀ j, τ (e j) = e j) ∧ Module.finrank ℚ K ≤ 4 * r := by
  have P := fun a b ha hb x => proj_mem₂ (σ := σ) (τ := τ) h.s2 h.t2 h.cm (a := a) (b := b) ha hb x
  have top : (⊤ : Submodule ℚ K) ≤ E σ τ 1 1 ⊔ E σ τ (-1) 1 ⊔ E σ τ 1 (-1) ⊔ E σ τ (-1) (-1) := fun x _ => by
    rw [← sum_eigenProjection_eq_self (σ := σ) (τ := τ) x]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (P 1 1 (by norm_num) (by norm_num) x)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (P (-1) 1 (by norm_num) (by norm_num) x)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (P 1 (-1) (by norm_num) (by norm_num) x))
    · exact Submodule.mem_sup_right (P (-1) (-1) (by norm_num) (by norm_num) x)
  have d0 : Module.finrank ℚ K ≤ Module.finrank ℚ ↥(E σ τ 1 1 ⊔ E σ τ (-1) 1 ⊔ E σ τ 1 (-1) ⊔ E σ τ (-1) (-1)) := by
    have := Submodule.finrank_mono top
    rwa [finrank_top] at this
  have d1 := Submodule.finrank_add_le_finrank_add_finrank (E σ τ 1 1 ⊔ E σ τ (-1) 1 ⊔ E σ τ 1 (-1)) (E σ τ (-1) (-1))
  have d2 := Submodule.finrank_add_le_finrank_add_finrank (E σ τ 1 1 ⊔ E σ τ (-1) 1) (E σ τ 1 (-1))
  have d3 := Submodule.finrank_add_le_finrank_add_finrank (E σ τ 1 1) (E σ τ (-1) 1)
  have l1 := le_chi h (a := 1) (b := 1) (by norm_num) (by norm_num)
  have l2 := le_chi h (a := 1) (b := -1) (by norm_num) (by norm_num)
  have l3 := le_chi h (a := -1) (b := -1) (by norm_num) (by norm_num)
  let b := Module.finBasis ℚ (E σ τ (-1) 1)
  refine ⟨_, fun j => (b j : K), b.linearIndependent.map' (E σ τ (-1) 1).subtype (Submodule.ker_subtype _),
    fun j => ?_, fun j => ?_, ?_⟩
  · rw [(b j).2.1, neg_smul, one_smul]
  · rw [(b j).2.2, one_smul]
  · clear_value b
    omega

end ArtinGaloisProofs.PadicHomomorphismExistence
