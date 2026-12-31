import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.PositiveWeight
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main

set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.ConnectingCharacterSums
noncomputable section
variable {p : ℕ} [Fact p.Prime]


theorem ht_uniq {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {γ : Γ p} {M M' : Multiset ℤ}
    (h : HasHT H ρ γ M) (h' : HasHT H ρ γ M') : M = M' := by
  ext i; rw [h i, h' i]

theorem stepWeights_nodup {b κ : ℕ} (hκ : 0 < κ) : (ArtinGalois.Data.stepWeights b κ).Nodup :=
  Multiset.Nodup.map (mul_left_injective₀ (by exact_mod_cast hκ.ne')) (Finset.nodup _)

theorem card_stepWeights₂ (b κ : ℕ) : Multiset.card (ArtinGalois.Data.stepWeights b κ) = 2 * b + 1 := by
  rw [ArtinGalois.Data.stepWeights, Multiset.card_map, Finset.card_val, Int.card_Icc]; omega

theorem stepWeights_map_neg₃ (b κ : ℕ) : (ArtinGalois.Data.stepWeights b κ).map (fun x => -x) = ArtinGalois.Data.stepWeights b κ := by
  have e : (Finset.Icc (-(b : ℤ)) b).val.map (fun x => -x) = (Finset.Icc (-(b : ℤ)) b).val := by
    rw [Multiset.Nodup.ext ((Finset.nodup _).map neg_injective) (Finset.nodup _)]
    intro a
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩; omega
    · intro h; exact ⟨-a, by omega, by ring⟩
  rw [ArtinGalois.Data.stepWeights, Multiset.map_map]
  conv_rhs => rw [← e, Multiset.map_map]
  congr 1; funext x; simp [Function.comp]

section brk
variable {n : ℕ} (a : Γ p → Fin n → ℤ)
theorem break_zero₂ : PhiModuleTheory.P.Brk a 0 := ⟨∅, rfl, fun _ i hi => by simp at hi⟩
theorem isBreak_top₃ : PhiModuleTheory.P.Brk a n := ⟨Finset.univ, by simp, fun _ _ _ j hj => absurd (Finset.mem_univ j) hj⟩
theorem not_break_of_lt₂ {m : ℕ} (h : n < m) : ¬ PhiModuleTheory.P.Brk a m := fun ⟨I, hI, _⟩ => by
  have := I.card_le_univ; simp at this; omega
theorem break_iff_exists_finset {m : ℕ} (hm : m ≤ n) : PhiModuleTheory.P.Brk a m ↔
    ∃ I : Finset (Fin n), I.card = n - m ∧ ∀ γ, ∀ x ∈ I, ∀ y ∉ I, -a γ x < -a γ y := by
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨Iᶜ, by rw [Finset.card_compl, hI, Fintype.card_fin], fun γ x hx y hy => ?_⟩
    rw [Finset.mem_compl] at hx; rw [Finset.mem_compl, not_not] at hy
    exact neg_lt_neg (h γ y hy x hx)
  · rintro ⟨I, hI, h⟩
    refine ⟨Iᶜ, by rw [Finset.card_compl, hI, Fintype.card_fin]; omega, fun γ x hx y hy => ?_⟩
    rw [Finset.mem_compl] at hx; rw [Finset.mem_compl, not_not] at hy
    exact neg_lt_neg_iff.1 (h γ y hy x hx)
end brk

theorem nm1 {x : Qp p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this; exact this

theorem mul_near {x y : Qp p} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul, nm1 hx, one_mul]; exact hy

theorem inv_near {x : Qp p} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h0 : x ≠ 0 := fun h => by rw [h, zero_sub, norm_neg, norm_one] at hx; exact lt_irrefl _ hx
  have e : x⁻¹ - 1 = x⁻¹ * (1 - x) := by field_simp
  rw [e, norm_mul, norm_inv, nm1 hx, inv_one, one_mul, norm_sub_rev]; exact hx

theorem f_one {H : Subgroup (Γ p)} {f : Γ p → (Qp p)ˣ} (hom : ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x * f y) :
    f 1 = 1 := by
  have h := hom 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem small_sub {m : ℕ} {H : Subgroup (Γ p)} (f : Fin m → Γ p → (Qp p)ˣ) (hH : IsOpen (H : Set (Γ p)))
    (hom : ∀ a, ∀ x ∈ H, ∀ y ∈ H, f a (x * y) = f a x * f a y)
    (cont : ∀ a, ContinuousOn (fun g => (f a g : Qp p)) H) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ ∀ g ∈ U, ∀ a, ‖(f a g : Qp p) - 1‖ < 1 := by
  let U : Subgroup (Γ p) :=
    { carrier := {g | g ∈ H ∧ ∀ a, ‖(f a g : Qp p) - 1‖ < 1}
      one_mem' := ⟨H.one_mem, fun a => by rw [f_one (hom a)]; simp⟩
      mul_mem' := fun {x y} hx hy => ⟨H.mul_mem hx.1 hy.1, fun a => by
        rw [hom a x hx.1 y hy.1, Units.val_mul]; exact mul_near (hx.2 a) (hy.2 a)⟩
      inv_mem' := fun {x} hx => ⟨H.inv_mem hx.1, fun a => by
        have e : f a x⁻¹ = (f a x)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← hom a _ (H.inv_mem hx.1) _ hx.1, inv_mul_cancel, f_one (hom a)]
        rw [e, Units.val_inv_eq_inv_val]; exact inv_near (hx.2 a)⟩ }
  refine ⟨U, ?_, fun g hg => hg.1, fun g hg a => hg.2 a⟩
  have e : (U : Set (Γ p)) = (H : Set (Γ p)) ∩ ⋂ a, ((H : Set (Γ p)) ∩ (fun g => (f a g : Qp p)) ⁻¹' Metric.ball 1 1) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    change (g ∈ H ∧ ∀ a, _) ↔ _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun a => ⟨h1, h2 a⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun a => (h2 a).2⟩
  rw [e]
  exact hH.inter (isOpen_iInter_of_finite fun a => (cont a).isOpen_inter_preimage hH Metric.isOpen_ball)

theorem red_of_near {n : ℕ} {σ : Rep n (Ol p)} {g : G}
    (h : ∀ i j, ‖((gen σ g).val - 1) i j‖ < 1) : red σ g = 1 := by
  ext i j
  have h2 : IsLocalRing.residue (Ol p) (((σ g).val - 1) i j) = 0 :=
    res_zero (lt_of_eq_of_lt (congrArg norm (by by_cases e : i = j <;> simp [gen, e])) (h i j))
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h2
  refine h2.trans ?_
  change _ = (1 : Matrix (Fin n) (Fin n) (kl p)) i j
  rw [Matrix.one_apply, Matrix.one_apply, apply_ite (IsLocalRing.residue _), map_one, map_zero]

theorem repAt_diagonal {n : ℕ} {k : Fld} {P : Ideal Zb} {χ : Fin n → G → (Ql p)ˣ}
    (h : ∀ a, ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg fun _ : Fin 1 => χ a)) : ArtinGalois.Loc.RepAt k P (TensorProductLifting.dg χ) := by
  have e : ∀ a, ∀ x ∈ loc k P, ∀ y ∈ loc k P, (χ a (x * y) : Ql p) = χ a x * χ a y := fun a x hx y hy => by
    have := congrArg (fun M : GL (Fin 1) (Ql p) => M.val 0 0) ((h a).1 x hx y hy)
    simpa [TensorProductLifting.dg] using this
  have c : ∀ a, ContinuousOn (fun g => (χ a g : Ql p)) (loc k P) := fun a => by
    have := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 1))).comp_continuousOn (h a).2
    refine ContinuousOn.congr this fun g _ => ?_
    exact (Matrix.diagonal_apply_eq (fun _ : Fin 1 => (χ a g : Ql p)) 0).symm
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · ext i j
    simp only [TensorProductLifting.dg, Units.val_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; exact e i x hx y hy
    · rfl
  · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simp only [TensorProductLifting.dg, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simpa using c i
    · simpa [hij] using continuousOn_const

theorem isLocalRep_pullback₂ {n : ℕ} {j : Qb →+* Qp p} {P : Ideal Zb} (h : Ind j P) {k : Fld} [FiniteDimensional ℚ k]
    {U : Rep n (Ql p)} (hU : ArtinGalois.Loc.RepAt k P U) : IsRepL (localGaloisComap j k P) (DworkFamily.St.pullbackToLocalGalois j U) :=
  ⟨isOpen_localGaloisSubgroup h k, fun a ha b hb => by simp only [DworkFamily.St.pullbackToLocalGalois, map_mul]; exact hU.1 _ ha _ hb,
    hU.2.comp (res_cont j).continuousOn fun _ a => a⟩

theorem reach_rel {n : ℕ} {j : Qb →+* Qp p} {P : Ideal Zb} {k : Fld} (h : Ind j P) {ρ : Rep n (Ol p)}
    {a b : LRep p n} (base : Reach j k P ρ a) (r : Rel a b) : Reach j k P ρ b := by
  have L := local_admissibility_laws p
  have S := local_connectedness_laws (fun q _ => local_admissibility_laws q) BreuilKisin.kisin_potentially_crystalline_lifting_rings
  induction r with
  | refl => exact base
  | tail _ s ih => exact s.elim (ih.conj L S h) (ih.fam L S h)

end
end ArtinGaloisProofs.ConnectingCharacterSums
