import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Transfer
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Classification
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Admissible

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

namespace Covers
variable {h s g n : ℕ} {R : Subgroup (SurfaceGroup h (s + 1) × SurfaceGroup g (n + 1))}

theorem exists_double_cover (g n : ℕ) : ∃ (s : ℕ) (R : Subgroup (SurfaceGroup 0 (s + 1) × SurfaceGroup g (n + 1))),
    3 ≤ s ∧ IsPointedCover R ∧ (dom (base R)).index = 2 ∧ Monotone fun i : Fin s => c i ∈ dom (base R) := by
  induction n with
  | zero => exact exists_hyperelliptic g
  | succ n ih =>
    obtain ⟨s, R, hs, hR, two, mono⟩ := ih
    refine ⟨s + 1, _, by omega, hR.succ, by rwa [base_succ, ← hR.index_base], fun i j hij => ?_⟩
    simp only [base_succ, ← hR.fill_mem_dom, fill_c]
    by_cases hj : j.1 < s
    · rw [dite_eq_left hj, dite_eq_left (by omega)]
      exact mono hij
    · simp [hj]

theorem power_zpow {G : Type} [Group G] (z : Completion G) (k : ℤ) : ∀ m, power (z ^ k) m = power z m ^ k :=
  Completion.ext (fun _ => by simp only [power_η, ← zpow_mul, mul_comm]) (map_continuous _)
    ((map_continuous _).zpow k)

def KeepsPoints (R : Subgroup (SurfaceGroup h s × SurfaceGroup g n)) (β : Aut (ProSurface h s)) : Prop :=
  ∀ i t, ∃ u ∈ dom (completed R), ∃ m, β (η (t * c i * t⁻¹)) = u * power (η (t * c i * t⁻¹)) m * u⁻¹

theorem KeepsPoints.exists_mem {β} (hc : KeepsPoints (base R) β) {x y} (ho : IsOld x) (hx : (x, y) ∈ R) :
    ∃ v m, (β (η (fillLast x)), v * power (η (fillLast y)) m * v⁻¹) ∈ completed (base R) := by
  obtain rfl | ⟨i, t, k, hk⟩ := ho
  · exact ⟨1, 1, by simp [Prod.mk_one_one]⟩
  obtain ⟨u, hu, m, e⟩ := hc i (fillLast t)
  obtain ⟨v, hv⟩ := mem_dom.1 hu
  have : β (η (fillLast x)) = u * power (η (fillLast x)) m * u⁻¹ := by
    rw [show η (fillLast x) = η (fillLast t * c i * (fillLast t)⁻¹) ^ k by simp [← hk],
      power_zpow, map_zpow β, e, conj_zpow]
  refine ⟨v, m, ?_⟩
  rw [this]
  exact conj_mem hv (power_mem (mem_completed (fill_mem_base hx)) m)

theorem IsPointedCover.exists_keepsCusps (hR : IsPointedCover R) (hn : 2 < 2 * g + n) {β : Aut (ProSurface h s)}
    (hd : ∀ x, β x ∈ dom (completed (base R)) ↔ x ∈ dom (completed (base R))) (hc : KeepsPoints (base R) β) :
    ∃ α, Induces (base R) β α ∧ KeepsCusps α := by
  let S : Set (SurfaceGroup h s) := fillLast '' {x | IsOld x ∧ (x, 1) ∈ R}
  have ker (x) (hx : (x, 1) ∈ base R) : x ∈ Subgroup.closure S := by
    obtain ⟨x, rfl⟩ := fill_surjective (s.le_add_right 1) x
    obtain ⟨x', hx', e⟩ := hR.exists_kernel hx
    rw [← e]
    refine (Subgroup.closure_le ((Subgroup.closure S).comap fillLast)).2 ?_ (hR.ker x' hx')
    rintro x (hx | ⟨t, -, rfl⟩)
    · exact Subgroup.subset_closure (k := S) ⟨x, hx, rfl⟩
    · simp
  obtain ⟨α, H⟩ := hR.isGraph_base.exists_induces hd ker (by
    rintro _ ⟨x, ⟨ho, hx⟩, rfl⟩
    simpa using hc.exists_mem ho hx)
  refine ⟨α, H, fun j => (mapsCusp_iff hn).2 ?_⟩
  obtain ⟨x, ho, hx⟩ := hR.cusp j
  obtain ⟨v, m, e⟩ := hc.exists_mem ho hx
  exact ⟨v, m, by simpa using H.apply_eq hR.isGraph_base (mem_completed (fill_mem_base hx)) e⟩

theorem exists_sign {G H : Type} [Group G] [Group H] {R : Subgroup (G × H)} (two : (dom R).index = 2) :
    ∃ χ : Completion G →ₜ* ℤˣ, ∀ x, x ∈ dom (completed R) ↔ χ x = 1 := by
  classical
  let χ := Completion.lift (P := ℤˣ) <| .mk' (fun x : G => if x ∈ dom R then 1 else -1) fun x y => by
    by_cases x ∈ dom R <;> by_cases y ∈ dom R <;> simp [*, Subgroup.mul_mem_iff_of_index_two two]
  exact ⟨χ, SetLike.ext_iff.1 (dom_completed_eq (V := χ.1.ker) ((isOpen_discrete {1}).preimage χ.2)
    (Subgroup.ext fun x => show χ (η x) = 1 ↔ _ by simp [χ]))⟩

theorem partialProd_mem {U : Subgroup (SurfaceGroup 0 s)} (k : Fin (s + 1))
    (h : ∀ j : Fin s, k ≤ j.castSucc → c j ∈ U) : Fin.partialProd c k ∈ U := by
  induction k using Fin.reverseInduction with
  | last =>
    have : (List.ofFn (c (g := 0) (n := s))).prod = 1 := by simpa [AnabelianReciprocityLaw.surfaceWord] using relation (g := 0) (n := s)
    simp [Fin.partialProd, List.take_of_length_le, this]
  | cast i ih =>
    have := ih fun j hj => h j (i.castSucc_le_succ.trans hj)
    rwa [Fin.partialProd_succ, mul_mem_cancel_right (h i le_rfl)] at this

end Covers
open Covers

theorem exists_section {g n : ℕ} (hyp : 2 < 2 * g + n) : ∃ S : grothendieckTeichmullerGroup →ₜ* Out (ProSurface g n),
    ∀ t, S t ∈ admissible g n ∧ TripodValue (S t) t.1 := by
  obtain ⟨s, R, hs, hR, two, mono⟩ := exists_double_cover g n
  obtain ⟨B, hB⟩ := exists_action hs grothendieckTeichmullerGroup rfl
  obtain ⟨χ, hχ⟩ := exists_sign two
  have hG := hR.isGraph_base
  have key (t) : ∃ α, Induces (base R) (B t) α ∧ KeepsCusps α := by
    choose γ m e hγ using (hB t).2.2
    have sign (x) : χ (B t x) = χ x := congr($(ProSurface.hom_ext (f := χ.comp (B t).hom) (f' := χ) (by simp) (by simp)
      fun i => show χ (B t _) = _ by rw [e, map_mul, map_mul, map_inv, mul_inv_cancel_comm]; simp) x)
    refine hR.exists_keepsCusps hyp (by simp [hχ, sign]) fun i x => ?_
    obtain ⟨z, hz, even⟩ : ∃ z ∈ inertia 0 i, χ (γ i * z) = 1 := by
      by_cases h : χ (γ i) = 1
      · exact ⟨1, one_mem _, by simpa⟩
      have : χ (η (c i)) ≠ 1 := fun hc => h <| hγ i _ χ <| (hχ _).1 <| hG.η_mem_dom.2 <|
        partialProd_mem _ fun j hj => mono (a := i) (b := j) hj (hG.η_mem_dom.1 ((hχ _).2 hc))
      exact ⟨_, Cusps.self_mem _, by simp [Int.units_ne_iff_eq_neg.1 h, Int.units_ne_iff_eq_neg.1 this]⟩
    obtain ⟨k, hk⟩ : ∃ k, power (η (c (g := 0) i)) (m i) ^ 2 * η (c i) = z * power (η (c i)) k * z⁻¹ :=
      ⟨m i ^ 2 * η (.ofAdd 1), by
        rw [(Cusps.commute_of_mem hz (mem_inertia.2 ⟨_, rfl⟩)).mul_inv_cancel]; simp⟩
    refine ⟨B t (η x) * (γ i * z) * (η x)⁻¹, (hχ _).2 ?_, k, ?_⟩
    · rw [map_mul, map_mul, even, sign, map_inv, mul_one, mul_inv_cancel]
    · simp only [map_mul, map_inv, conj_power, e, hk]
      group
  obtain ⟨A, hA⟩ := exists_continuousHom (fun t α => Induces (base R) (B t) α) isClosed_induces
    (fun t => (key t).imp fun _ h => ⟨h.1, fun _ h' => h'.unique hG h.1⟩)
    fun _ _ _ _ h h' => by simpa using h.mul h'
  refine ⟨.comp ⟨outer, continuous_outer⟩ A, fun t => ?_⟩
  obtain ⟨α, H, hc⟩ := key t
  obtain rfl := (hA t α).1 H
  obtain ⟨φ, e, hφ⟩ := (hB t).2.1
  exact e ▸ (admissible_tripodValue_iff hyp _ φ).2 ⟨hc, hR.extends_of_induces (by omega) hyp H hφ⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
