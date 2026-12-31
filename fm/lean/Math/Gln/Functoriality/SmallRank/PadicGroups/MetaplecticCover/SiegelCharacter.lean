import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.UnipotentSquareRoots
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
theorem exists_inner_eq_on_finite_set {V : Type} [AddCommGroup V] [Module ℂ V] (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re) (S : Set V) (hS : S.Finite) (φ : V →ₗ[ℂ] ℂ) :
    ∃ x, ∀ y ∈ S, ip x y = φ y := by
  let W := Submodule.span ℂ S
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hS
  let D : Submodule ℂ (Module.Dual ℂ W) :=
    { carrier := {f | ∃ x, f = (ip x).domRestrict W}
      zero_mem' := ⟨0, by simp; rfl⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by ext; simp⟩
      smul_mem' := by rintro c _ ⟨x, rfl⟩; exact ⟨starRingEnd ℂ c • x, by ext; simp⟩ }
  have h0 : D.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    by_contra z
    have h1 := (Submodule.mem_dualCoannihilator _).1 hy _ ⟨y.1, rfl⟩
    have h2 := pos y.1 fun e => z (Subtype.ext e)
    rw [show ip y.1 y.1 = 0 from h1] at h2; simp at h2
  have h1 : D = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), h0, Submodule.dualAnnihilator_bot]
  obtain ⟨x, hx⟩ : φ.domRestrict W ∈ D := h1 ▸ Submodule.mem_top
  exact ⟨x, fun y hy => (congrArg (fun f => f ⟨y, Submodule.subset_span hy⟩) hx).symm⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (𝔣 : Fam n v)
theorem cof_tprod (x y : ∀ i, (𝔣.δ i).V) :
    𝔣.cof x (PiTensorProduct.tprod ℂ y) = ∏ i, (𝔣.δ i).ip (x i) (y i) := by simp [Fam.cof]
theorem cof_sep (y : 𝔣.Y) (h : ∀ x, 𝔣.cof x y = 0) : y = 0 := by
  have hy : y ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ)) := by
    rw [PiTensorProduct.span_tprod_eq_top]; trivial
  obtain ⟨m, c, t, rfl⟩ := Submodule.mem_span_set'.1 hy
  choose s hs using fun j => (t j).2
  let b := fun i => Module.Basis.ofVectorSpace ℂ (𝔣.δ i).V
  refine (Basis.piTensorProduct b).ext_elem fun p => ?_
  choose x hx using fun i => exists_inner_eq_on_finite_set (𝔣.δ i).ip (𝔣.δ i).ip_pos (Set.range fun j => s j i)
    (Set.finite_range _) ((b i).coord (p i))
  have := h x
  simp only [← hs, map_sum, map_smul, cof_tprod] at this ⊢
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, map_zero, Finsupp.zero_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.prod_congr rfl fun i _ => (hx i _ ⟨j, rfl⟩).symm)
theorem leviRho_baseChamber (du : Bool) (i) :
    𝔣.rhoL (𝔣.l0 du) i = 𝔣.β.rho i + (if du then -1 else 1) * (((n : ℂ) + 1) / 2) := by
  have hs : ∀ a, 𝔣.β.blk a ≠ i → (𝔣.l0 du i - 𝔣.up (𝔣.l0 du) a).sign + (𝔣.l0 du i + 𝔣.up (𝔣.l0 du) a).sign =
      ((if i < 𝔣.β.blk a then 1 else 0) - (if 𝔣.β.blk a < i then 1 else 0)) + if du then -1 else 1 := by
    intro a ha
    have h1 := (𝔣.β.blk a).2
    have h2 := i.2
    congr 1
    · rcases lt_or_gt_of_ne ha with h | h
      · rw [if_pos h, if_neg h.not_gt, Int.sign_eq_neg_one_of_neg]; · rfl
        have : (𝔣.β.blk a : ℕ) < i := h
        cases du <;> simp [Fam.l0, Fam.up] <;> omega
      · rw [if_pos h, if_neg h.not_gt, Int.sign_eq_one_of_pos]; · rfl
        have : (i : ℕ) < 𝔣.β.blk a := h
        cases du <;> simp [Fam.l0, Fam.up] <;> omega
    · cases du
      · exact Int.sign_eq_one_of_pos (by simp [Fam.l0, Fam.up]; omega)
      · exact Int.sign_eq_neg_one_of_neg (by simp [Fam.l0, Fam.up]; omega)
  have h3 : (𝔣.l0 du i).sign = if du then -1 else 1 := by
    have h2 := i.2
    cases du
    · exact Int.sign_eq_one_of_pos (by simp [Fam.l0])
    · exact Int.sign_eq_neg_one_of_neg (by simp [Fam.l0]; omega)
  have h4 : ((Finset.univ.filter fun a => 𝔣.β.blk a ≠ i).card : ℂ) + Fintype.card (𝔣.β.B i) = n := by
    rw [Fintype.card_subtype, add_comm]
    exact_mod_cast (Finset.card_filter_add_card_filter_not _).trans (by simp)
  have f1 : (Finset.univ.filter fun a => 𝔣.β.blk a ≠ i).filter (fun a => i < 𝔣.β.blk a) =
      Finset.univ.filter fun a => i < 𝔣.β.blk a := by
    ext a; simpa using fun h => ne_of_gt h
  have f2 : (Finset.univ.filter fun a => 𝔣.β.blk a ≠ i).filter (fun a => 𝔣.β.blk a < i) =
      Finset.univ.filter fun a => 𝔣.β.blk a < i := by
    ext a; simpa using fun h => ne_of_lt h
  rw [Fam.rhoL, Finset.sum_congr rfl fun a ha => hs a (Finset.mem_filter.1 ha).2, h3, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, f1, f2, Finset.sum_const, Blocks.rho, ← h4]
  cases du <;> simp <;> ring
theorem norm_det_twist_cpow {β : Blocks n} {b : ∀ i, GL (β.B i) (Fv F v)} {p} (h : β.HasLeviComponent b p) (du : Bool) (s : ℂ) :
    ((‖(tw du p).val.det‖ : ℝ) : ℂ) ^ s = ∏ i, ((‖(b i).val.det‖ : ℝ) : ℂ) ^ ((if du then -1 else 1) * s) := by
  have hb : ∀ i, ‖(b i).val.det‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (b i).det_ne_zero
  have hl : Real.log ‖(tw du p).val.det‖ = (if du then -1 else 1) * ∑ i, Real.log ‖(b i).val.det‖ := by
    rw [← Real.log_prod fun i _ => hb i, ← norm_prod, ← h.det]
    cases du
    · simp [tw]
    · simp [tw, starGL_det]
  rw [Complex.cpow_def_of_ne_zero (LA.ofReal_norm_det_ne_zero _), ← Complex.ofReal_log (norm_nonneg _), hl,
    Finset.prod_congr rfl fun i _ => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (hb i)) _,
    ← Complex.exp_sum]
  congr 1
  simp only [← Complex.ofReal_log (norm_nonneg _)]
  rw [← Finset.sum_mul]
  cases du <;> simp
theorem prod_norm_det_cpow_add_leviRho_eq {b : ∀ i, GL (𝔣.β.B i) (Fv F v)} {p} (h : 𝔣.β.HasLeviComponent b p) (du : Bool) (z : 𝔣.Z) :
    ∏ i, ((‖(b i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.rhoL (𝔣.l0 du) i) =
      ((‖(tw du p).val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) + 1) / 2) *
        ∏ i, ((‖(b i).val.det‖ : ℝ) : ℂ) ^ (z i + 𝔣.β.rho i) := by
  rw [norm_det_twist_cpow h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (b i).det_ne_zero)), leviRho_baseChamber]
  congr 1; ring
end G1
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
def e (x : M.G) : ℂ := θ M (oS n v) x
def InP (g : Sp n (Fv F v)) : Prop := g.val.toBlocks₂₁ = 0
theorem siegelLevi_mul_unipotent_mem_siegelParabolic (a b) : InP (mS a * nS b : Sp n (Fv F v)) := by
  rw [InP, siegelLevi_mul_siegelUnipotent_val]; rfl
theorem siegelLevi_mem_siegelParabolic (a) : InP (mS a : Sp n (Fv F v)) := by simpa using siegelLevi_mul_unipotent_mem_siegelParabolic a 0
theorem InP.mul {g h : Sp n (Fv F v)} (hg : InP g) (hh : InP h) : InP (g * h) :=
  (sieg (Fin n) _).mul_mem hg hh
theorem lift_P {x : M.G} {a b} (h : M.pr x = mS a * nS b) :
    x = M.mt a * M.nt b ∨ x = M.zz * (M.mt a * M.nt b) :=
  M.eq_or_eq_central_mul_of_proj_eq (by rw [h, map_mul, M.proj_auxMap_eq, M.proj_unipotentLift])
theorem e_one : e M 1 = 1 := θ_one M
theorem siegelCharacter_central_mul (x) : e M (M.zz * x) = -e M x := theta_central_mul M _ x
theorem siegelCharacter_leviLift_mul_unipotentLift (a b) : e M (M.mt a * M.nt b) = M.γψ a.val.det * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  have := θ_P M (oS n v) a b 1
  rwa [mul_one, θ_one, mul_one] at this
theorem θ_mul {x : M.G} (h : InP (M.pr x)) (Φ y) : θ M Φ (x * y) = e M x * θ M Φ y := by
  obtain ⟨a, b, h⟩ := exists_eq_siegelLevi_mul_siegelUnipotent h
  rcases lift_P M h with rfl | rfl
  · rw [θ_P, siegelCharacter_leviLift_mul_unipotentLift]
  · rw [mul_assoc, theta_central_mul, θ_P, siegelCharacter_central_mul, siegelCharacter_leviLift_mul_unipotentLift]; ring
theorem e_mul {x : M.G} (h : InP (M.pr x)) (y) : e M (x * y) = e M x * e M y := θ_mul M h _ y
theorem hp_ne (a : GL (Fin n) (Fv F v)) (s : ℂ) : ((‖a.val.det‖ : ℝ) : ℂ) ^ s ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => ofReal_norm_det_ne_zero a h.1
theorem e_ne {x : M.G} (h : InP (M.pr x)) : e M x ≠ 0 := by
  obtain ⟨a, b, h⟩ := exists_eq_siegelLevi_mul_siegelUnipotent h
  have := mul_ne_zero (γ_ne M a) (hp_ne a (1 / 2))
  rcases lift_P M h with rfl | rfl
  · rwa [siegelCharacter_leviLift_mul_unipotentLift]
  · rwa [siegelCharacter_central_mul, siegelCharacter_leviLift_mul_unipotentLift, neg_ne_zero]
theorem eq_of_e {x y : M.G} (h : M.pr x = M.pr y) (h0 : e M y ≠ 0) (he : e M x = e M y) : x = y := by
  rcases M.eq_or_eq_central_mul_of_proj_eq h with h | h
  · exact h
  · rw [h, siegelCharacter_central_mul] at he
    exact absurd (by linear_combination (-1 / 2 : ℂ) * he) h0
theorem unipotentLift_zero : M.nt 0 = 1 := by
  refine eq_of_ω M (Φ := oS n v) (by simp [M.proj_unipotentLift]) (by simpa using oS_ne_zero) ?_
  ext x; simp [M.ω_n]
theorem siegelCharacter_leviLift (a) : e M (M.mt a) = M.γψ a.val.det * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [← siegelCharacter_leviLift_mul_unipotentLift M a 0, unipotentLift_zero, mul_one]
theorem siegelCharacter_unipotentLift (b) : e M (M.nt b) = 1 := by simp [e, θ, M.ω_n, oS_apply_zero]
theorem γ_one_sq : M.γψ 1 * M.γψ 1 = 1 := by
  have h := siegelCharacter_leviLift M 1
  simp only [Units.val_one, det_one, norm_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
  rw [← h]
  rcases (M.ker (M.mt 1)).1 (by simp [M.proj_auxMap_eq]) with h | h
  · simp [h, e_one]
  · rw [h, ← mul_one M.zz, siegelCharacter_central_mul, e_one]; simp
theorem det_of_nil {a : GL (Fin n) (Fv F v)} {b} (h : IsNilpotent ((mS a * nS b).val - 1)) :
    a.val.det = 1 := by
  have := nil_blk (siegelLevi_mul_unipotent_mem_siegelParabolic a b) h
  rw [siegelLevi_mul_siegelUnipotent_val, toBlocks_fromBlocks₁₁] at this
  exact det_unip this
theorem e_sq {x : M.G} (h : InP (M.pr x)) (hn : IsNilpotent ((M.pr x).val - 1)) : e M x * e M x = 1 := by
  obtain ⟨a, b, h⟩ := exists_eq_siegelLevi_mul_siegelUnipotent h
  have d := det_of_nil (h ▸ hn)
  rcases lift_P M h with rfl | rfl <;> simp [siegelCharacter_central_mul, siegelCharacter_leviLift_mul_unipotentLift, d, γ_one_sq]
theorem sq_lift {x y : M.G} (h : M.pr x = M.pr y) : x * x = y * y := by
  rcases M.eq_or_eq_central_mul_of_proj_eq h with h | h
  · rw [h]
  · rw [h, mul_assoc, ← mul_assoc y, ← M.central, ← mul_assoc, ← mul_assoc, M.central_mul_self, one_mul]
theorem can_nil {x : M.G} (h : Can M x) : IsNilpotent ((M.pr x).val - 1) := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [map_mul]; exact nil_sq hy
theorem existsUnique_canonicalLift (u : Sp n (Fv F v)) (hu : IsNilpotent (u.val - 1)) : ∃! x, M.pr x = u ∧ Can M x := by
  obtain ⟨r, h1, h2, -, h4⟩ := exists_unique_unipotent_sqrt_symplectic hu
  refine ⟨M.lift r * M.lift r, ⟨by rw [map_mul, M.proj_lift₂, h2], _, by rwa [M.proj_lift₂], rfl⟩, ?_⟩
  rintro x ⟨hx, y, hy, rfl⟩
  exact sq_lift M (by rw [M.proj_lift₂]; exact h4 _ hy (by rw [← map_mul, hx]))
theorem can_spec {u : Sp n (Fv F v)} (hu : IsNilpotent (u.val - 1)) :
    M.pr (can M u) = u ∧ Can M (can M u) := Classical.epsilon_spec (existsUnique_canonicalLift M u hu).exists
theorem can_eq {x : M.G} (h : Can M x) : can M (M.pr x) = x :=
  (existsUnique_canonicalLift M _ (can_nil M h)).unique (can_spec M (can_nil M h)) ⟨rfl, h⟩
theorem can_conj {x : M.G} (y) (h : Can M x) : Can M (y * x * y⁻¹) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨y * z * y⁻¹, ?_, by group⟩
  rw [map_mul, map_mul, map_inv]
  exact nil_conj hz (congrArg Subtype.val (inv_mul_cancel (M.pr y)))
    (congrArg Subtype.val (mul_inv_cancel (M.pr y)))
theorem e_can {x : M.G} (h : Can M x) (hP : InP (M.pr x)) : e M x = 1 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := exists_unique_unipotent_sqrt_symplectic (can_nil M h)
  obtain ⟨y, hy, rfl⟩ := h
  have hr : InP (M.pr y) := by rw [h4 _ hy (by rw [map_mul])]; exact h3 (sieg _ _) hP hf_sieg
  rw [e_mul M hr, e_sq M hr hy]
theorem can_of_e {x : M.G} (hP : InP (M.pr x)) (hn : IsNilpotent ((M.pr x).val - 1)) (h : e M x = 1) :
    Can M x := by
  obtain ⟨h1, h2⟩ := can_spec M hn
  have := e_can M h2 (by rwa [h1])
  rw [eq_of_e M h1.symm (by simp [this]) (by rw [this, h])]; exact h2
theorem isCanonicalLift_unipotentLift (b) : Can M (M.nt b) := by
  refine can_of_e M (by simpa [M.proj_unipotentLift] using siegelLevi_mul_unipotent_mem_siegelParabolic 1 b) ⟨2, ?_⟩ (siegelCharacter_unipotentLift M b)
  rw [M.proj_unipotentLift, siegelUnipotent_val, ← fromBlocks_one]
  have : fromBlocks (1 : Matrix (Fin n) (Fin n) (Fv F v)) b.1 0 (1 : Matrix (Fin n) (Fin n) (Fv F v)) - fromBlocks 1 0 0 1 = fromBlocks (0 : Matrix (Fin n) (Fin n) (Fv F v)) b.1 0 0 := by
    ext1 (i | i) (j | j) <;> simp [one_apply]
  rw [this, pow_two, fromBlocks_multiply]; simp
theorem can_mul_P {x y : M.G} (hx : Can M x) (hy : Can M y) (px : InP (M.pr x)) (py : InP (M.pr y))
    (h : IsNilpotent ((M.pr (x * y)).val - 1)) : Can M (x * y) :=
  can_of_e M (by rw [map_mul]; exact px.mul py) h (by rw [e_mul M px, e_can M hx px, e_can M hy py, one_mul])
theorem isGam_iff {x c} : IsGam M x c ↔
    ∃ a, M.pr x = mS a ∧ e M x = c * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨a, M.proj_auxMap_eq a, siegelCharacter_leviLift M a⟩
    · exact ⟨a, by simp [M.proj_auxMap_eq, M.metaplectic_pr_zz_eq_one], by rw [siegelCharacter_central_mul, siegelCharacter_leviLift]; ring⟩
  · rintro ⟨a, h, he⟩
    refine ⟨a, ?_⟩
    rcases M.eq_or_eq_central_mul_of_proj_eq (h.trans (M.proj_auxMap_eq a).symm) with h | h
    · rw [h, siegelCharacter_leviLift] at he; exact Or.inl ⟨h, (mul_right_cancel₀ (hp_ne a _) he).symm⟩
    · rw [h, siegelCharacter_central_mul, siegelCharacter_leviLift, ← neg_mul] at he; exact Or.inr ⟨h, (mul_right_cancel₀ (hp_ne a _) he).symm⟩
theorem isGam_e {x c a} (h : IsGam M x c) (ha : M.pr x = mS a) :
    e M x = c * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  obtain ⟨a', h1, h2⟩ := (isGam_iff M).1 h
  rwa [siegelLevi_injective (ha.symm.trans h1)]
theorem exists_gam {x a} (ha : M.pr x = mS a) : ∃ c, IsGam M x c :=
  ⟨e M x / _, (isGam_iff M).2 ⟨a, ha, (div_mul_cancel₀ _ (hp_ne a _)).symm⟩⟩
theorem isGam_leviLift_weilIndex_det (a) : IsGam M (M.mt a) (M.γψ a.val.det) := ⟨a, Or.inl ⟨rfl, rfl⟩⟩
theorem gam_unique {x c c'} (h : IsGam M x c) (h' : IsGam M x c') : c = c' := by
  obtain ⟨a, h1, h2⟩ := (isGam_iff M).1 h
  exact mul_right_cancel₀ (hp_ne a _) (h2.symm.trans (isGam_e M h' h1))
theorem gam_mul {x y c c'} (h : IsGam M x c) (h' : IsGam M y c') : IsGam M (x * y) (c * c') := by
  obtain ⟨a, h1, h2⟩ := (isGam_iff M).1 h
  obtain ⟨a', h1', h2'⟩ := (isGam_iff M).1 h'
  refine (isGam_iff M).2 ⟨a * a', by rw [map_mul, h1, h1', siegelLevi_mul], ?_⟩
  rw [e_mul M (h1 ▸ siegelLevi_mem_siegelParabolic a), h2, h2', cpow_det_mul]; ring
theorem gam_norm {x c} (h : IsGam M x c) : ‖c‖ = 1 := by
  rcases h with ⟨a, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> simp [M.γψ_norm _ (det_ne a)]
theorem gam_can {x a} (h : Can M x) (ha : M.pr x = mS a) : IsGam M x 1 := by
  have d : a.val.det = 1 := det_of_nil (b := 0) (by simpa [ha] using can_nil M h)
  exact (isGam_iff M).2 ⟨a, ha, by simp [e_can M h (ha ▸ siegelLevi_mem_siegelParabolic a), d]⟩
theorem e_fix {x} (h : M.ω x (oS n v) = oS n v) : e M x = 1 := by simp [e, θ, h, oS_apply_zero]
theorem gam_ev : ∀ᶠ k : M.K' in 𝓝 1, ∀ a, k.1 = mS a → IsGam M (M.s k) 1 := by
  filter_upwards [ev_ω M (oS n v), eventually_mem_maximalCompact M] with k h1 h2 a ha
  exact (isGam_iff M).2 ⟨a, by rw [M.projSection, ha], by
    simp [e_fix M h1, norm_det_integralGLSubgroup (siegelLevi_mem_Kv_iff.1 (ha ▸ h2))]⟩
theorem gam_ω {x c a} (h : IsGam M x c) (ha : M.pr x = mS a) (Φ : SchwartzBruhatSpace n v) (t) :
    (M.ω x Φ).1 t = c⁻¹ * (‖a.val.det‖ ^ (1 / 2 : ℝ) : ℝ) * Φ.1 (t ᵥ* a.val) := by
  rcases h with ⟨a', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [M.proj_auxMap_eq] at ha; rw [← siegelLevi_injective ha, M.ω_m]
  · rw [map_mul, M.metaplectic_pr_zz_eq_one, one_mul, M.proj_auxMap_eq] at ha
    rw [← siegelLevi_injective ha, ω_mul, M.weilRep_central_eq_neg, Submodule.coe_neg, Pi.neg_apply, M.ω_m, inv_neg]; ring
def integralMatrixSubring (v : Pl F) (ι : Type) [Fintype ι] [DecidableEq ι] : Subring (Matrix ι ι (Fv F v)) where
  carrier := {g | IsIntegralMatrix₃ v g}
  mul_mem' := IsIntegralMatrix₃.mul
  one_mem' := IsIntegralMatrix₃.one
  add_mem' := IsIntegralMatrix₃.add
  zero_mem' := fun i j => by simp
  neg_mem' := IsIntegralMatrix₃.neg
theorem can_s (h : OddUnram v ψ) (k : M.K') (hk : IsNilpotent (k.1.val - 1)) : Can M (M.s k) := by
  obtain ⟨r, h1, h2, h3, -⟩ := exists_unique_unipotent_sqrt_symplectic hk
  have hK := (M.good h).1
  have hr : r ∈ M.K' := by
    rw [hK, mem_integralSp_iff]
    refine h3 (integralMatrixSubring v _) (mem_integralSp_iff.1 (hK ▸ k.2)) fun i j => ?_
    rw [hf, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, h.1]
    simpa using IsIntegralMatrix₃.one (v := v) i j
  exact ⟨M.s ⟨r, hr⟩, by rwa [M.projSection], by rw [← map_mul]; congr 1; exact Subtype.ext h2.symm⟩
end G1
end SymplecticTransfer
end
end
