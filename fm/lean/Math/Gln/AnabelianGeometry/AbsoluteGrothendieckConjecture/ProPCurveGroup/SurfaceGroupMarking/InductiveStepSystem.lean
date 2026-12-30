import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.InductiveStep

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights

section
variable {P : Type} [Group P]

theorem exists_rel_mem_lowerCentralSeries_add_two {g n k : ℕ} (hk : 1 ≤ k) (α β : Fin g → P) (x : Fin n → P)
    (hy : Subgroup.closure (Set.range (Fin.append (Fin.append α β) x)) ⊔ mk_L P 1 = ⊤)
    (hw : rel α β x ∈ mk_L P (k + 1)) :
    ∃ (δ G : Fin g → P) (u : Fin n → P), (∀ l, δ l ∈ mk_L P k) ∧ (∀ l, G l ∈ mk_L P k) ∧
      rel (fun l => α l * δ l) (fun l => β l * (G l)⁻¹) (fun c => u c * x c * (u c)⁻¹) ∈ mk_L P (k + 2) := by
  obtain ⟨Gk, hGk, hGw⟩ := mk_step _ hy k (inv_mem hw)
  have hc : ∀ (a : P), a ∈ mk_L P k → ∀ h : P,
      ((⁅a, h⁆ : P) : P ⧸ mk_L P (k + 2)) ∈ Subgroup.center (P ⧸ mk_L P (k + 2)) :=
    fun a ha h => mk_cen (commutator_mem_lowerCentralSeries_succ ha h)
  let cα : Fin g → Subgroup.center (P ⧸ mk_L P (k + 2)) := fun l =>
    ⟨_, hc _ (hGk (Fin.castAdd n (Fin.castAdd g l))) (α l)⟩
  let cβ : Fin g → Subgroup.center (P ⧸ mk_L P (k + 2)) := fun l =>
    ⟨_, hc _ (hGk (Fin.castAdd n (Fin.natAdd g l))) (β l)⟩
  let cx : Fin n → Subgroup.center (P ⧸ mk_L P (k + 2)) := fun c =>
    ⟨_, hc _ (hGk (Fin.natAdd (g + g) c)) (x c)⟩
  have hm : ∀ {k' : ℕ} (f : Fin k' → P), ((List.ofFn f).prod : P ⧸ mk_L P (k + 2)) =
      (List.ofFn fun i => (f i : P ⧸ mk_L P (k + 2))).prod := fun f => mk_map_prod (QuotientGroup.mk' _) f
  have hsum : (((∏ l, cα l) * (∏ l, cβ l) * (∏ c, cx c) : Subgroup.center (P ⧸ mk_L P (k + 2))) :
      P ⧸ mk_L P (k + 2)) = ((rel α β x : P) : P ⧸ mk_L P (k + 2))⁻¹ := by
    rw [← QuotientGroup.mk_inv, ← hGw, hm, ← mk_cen_prod (fun i => (⟨_, hc _ (hGk i) _⟩ :
      Subgroup.center (P ⧸ mk_L P (k + 2))))]
    congr 1
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun i _ => Subtype.ext (by simp only [cα, Fin.append_left, Fin.append_right])
      · exact Finset.prod_congr rfl fun i _ => Subtype.ext (by simp only [cβ, Fin.append_left, Fin.append_right])
    · exact Finset.prod_congr rfl fun i _ => Subtype.ext (by simp only [cx, Fin.append_left, Fin.append_right])
  refine ⟨fun l => Gk (Fin.castAdd n (Fin.natAdd g l)), fun l => Gk (Fin.castAdd n (Fin.castAdd g l)),
    fun c => Gk (Fin.natAdd (g + g) c), fun l => hGk _, fun l => hGk _, ?_⟩
  rw [← QuotientGroup.eq_one_iff]
  have hp : ∀ l, ((α l * Gk (Fin.castAdd n (Fin.natAdd g l)) * (β l * (Gk (Fin.castAdd n (Fin.castAdd g l)))⁻¹) *
      (α l * Gk (Fin.castAdd n (Fin.natAdd g l)))⁻¹ * (β l * (Gk (Fin.castAdd n (Fin.castAdd g l)))⁻¹)⁻¹ : P) :
        P ⧸ mk_L P (k + 2)) = ((cβ l * cα l : Subgroup.center (P ⧸ mk_L P (k + 2))) : P ⧸ mk_L P (k + 2)) *
          ((α l * β l * (α l)⁻¹ * (β l)⁻¹ : P) : P ⧸ mk_L P (k + 2)) := fun l => by
    rw [mk_pair hk _ _ _ _ (hGk _) (hGk _)]
    rfl
  have hx : ∀ c, ((Gk (Fin.natAdd (g + g) c) * x c * (Gk (Fin.natAdd (g + g) c))⁻¹ : P) : P ⧸ mk_L P (k + 2)) =
      ((cx c : Subgroup.center (P ⧸ mk_L P (k + 2))) : P ⧸ mk_L P (k + 2)) * (x c : P ⧸ mk_L P (k + 2)) :=
    fun c => mk_conj_x _ _
  have hrel : ((rel α β x : P) : P ⧸ mk_L P (k + 2)) =
      (List.ofFn fun l => ((α l * β l * (α l)⁻¹ * (β l)⁻¹ : P) : P ⧸ mk_L P (k + 2))).prod *
        (List.ofFn fun c => (x c : P ⧸ mk_L P (k + 2))).prod := by
    rw [rel, QuotientGroup.mk_mul, hm, hm]
  rw [rel, QuotientGroup.mk_mul, hm, hm]
  simp only [hp, hx]
  rw [mk_prod_central _ _ (fun l => (cβ l * cα l).2), mk_prod_central _ _ (fun c => (cx c).2),
    ← mk_cen_prod, ← mk_cen_prod]
  rw [mul_assoc, ← mul_assoc _ (((∏ c, cx c : Subgroup.center _) : P ⧸ mk_L P (k + 2))),
    Subgroup.mem_center_iff.1 (∏ c, cx c).2, mul_assoc (((∏ c, cx c : Subgroup.center _) : P ⧸ mk_L P (k + 2))),
    ← hrel, ← mul_assoc, ← Subgroup.coe_mul]
  have e : (∏ l, (cβ l * cα l)) * ∏ c, cx c = (∏ l, cα l) * (∏ l, cβ l) * (∏ c, cx c) := by
    rw [Finset.prod_mul_distrib, mul_comm (∏ l, cβ l)]
  rw [e, hsum, inv_mul_cancel]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
