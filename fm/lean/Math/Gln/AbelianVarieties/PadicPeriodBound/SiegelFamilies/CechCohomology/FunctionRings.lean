import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.ChangeOfRing
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.AnalyticZeros

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} (Φ : Raw K₀ n g) (S : Set (Fin n → ℂ)) (O : Set ℂ)

def LL : Subring (Tot Φ S → ℂ) := Subring.closure ({f | ∃ c ∈ O, f = fun _ => c} ∪ {f | ∃ h ∈ Φ.Reg, f = fun w => h w.1.1})
def xx (i : Φ.ι) : (Tot Φ S → ℂ)ˣ := ⟨fun w => Φ.Ψ i w.1.2 w.1.1 0, fun w => (Φ.Ψ i w.1.2 w.1.1 0)⁻¹,
  funext fun w => mul_inv_cancel₀ (w.2.2 i), funext fun w => inv_mul_cancel₀ (w.2.2 i)⟩
def TotalSpaceChartFunction (i : Φ.ι) (k : Fin g) : Tot Φ S → ℂ := fun w => pd k (Φ.Ψ i w.1.2 w.1.1) 0 / Φ.Ψ i w.1.2 w.1.1 0
abbrev BB (s : Set Φ.ι) := chB (LL Φ S O) (uu (xx Φ S)) s
abbrev CohA : Prop := Coh (LL Φ S O) (BB Φ S O) (TotalSpaceChartFunction Φ S)
abbrev FunctionRingCondition : Prop := ∀ i j k, TotalSpaceChartFunction Φ S i k - TotalSpaceChartFunction Φ S j k ∈ BB Φ S O {i, j}
variable {Φ S O}
lemma cst_mem {c} (h : c ∈ O) : (fun _ => c) ∈ LL Φ S O := Subring.subset_closure (.inl ⟨c, h, rfl⟩)
lemma reg_mem {h} (k : h ∈ Φ.Reg) : (fun w => h w.1.1) ∈ LL Φ S O := Subring.subset_closure (.inr ⟨h, k, rfl⟩)
lemma baseRing_mono {O'} (h : O ⊆ O') : LL Φ S O ≤ LL Φ S O' :=
  Subring.closure_mono (Set.union_subset_union_left _ fun _ ⟨c, a, b⟩ => ⟨c, h a, b⟩)

section
variable {n' : ℕ} {r : Fin n' → Fin n} {A : Subring (Tot Φ S → ℂ)} {X : Dat A n' g Φ.ι} (h : Model Φ S O r A X)
include h
lemma subtype_chartFunction_eq : (fun i k => A.subtype (X.ph i k)) = TotalSpaceChartFunction Φ S := by
  funext i k w; exact (h.val w).2.1 i k
lemma B_eq : (fun s => (X.B s).map A.subtype) = BB Φ S O := by
  funext s
  rw [(h.gen.1 s).1, chB_map, h.L_eq]
  congr 1
  funext i j w
  exact ((h.val w).1 i j).trans (by rw [uu, div_eq_mul_inv, div_eq_mul_inv]; rfl)
lemma mem_B {s} {x : A} : x ∈ X.B s ↔ x.1 ∈ BB Φ S O s := by
  rw [← B_eq h]; exact (mem_inj A.subtype_injective).symm
lemma mem_L {x : A} : x ∈ X.L ↔ x.1 ∈ LL Φ S O := by
  rw [LL, ← h.L_eq]; exact (mem_inj A.subtype_injective).symm
lemma coh_iff : Coh X.L X.B X.ph ↔ CohA Φ S O := by
  rw [CohA, ← B_eq h, ← subtype_chartFunction_eq h, LL, ← h.L_eq]
  exact ⟨coh_push A.subtype_injective Φ.o, coh_pull A.subtype_injective Φ.o⟩
lemma zt (hR : X.Rules) : FunctionRingCondition Φ S O := fun i j k => by
  rw [← subtype_chartFunction_eq h]; exact (mem_B h).1 (zeta_mem h.gen hR i j k)
lemma flat_inclusion_chartRing (H : ∀ s (h : X.L ≤ X.B s), (Subring.inclusion h).Flat) (s) : (Subring.inclusion (le_chartRing (LL Φ S O) (uu (xx Φ S)) s)).Flat := by
  have h1 : X.L ≤ X.B s := by rw [(h.gen.1 s).1]; exact le_chartRing _ _ _
  have : ∀ (L B : Subring (Tot Φ S → ℂ)) (k : L ≤ B), X.L.map A.subtype = L → (X.B s).map A.subtype = B → (Subring.inclusion k).Flat := by
    rintro _ _ k rfl rfl
    exact flat_map A.subtype_injective h1 k (H s h1)
  exact this _ _ _ h.L_eq (congrFun (B_eq h) s)
end

lemma fin_type {P : Type} [CommRing P] (j : P →+* ℂ) (hO : O = Set.range j) (hj : ∀ x ∈ K₀, IsIntegral ℤ x → x ∈ O) :
    ∃ f : P →+* LL Φ S O, f.FiniteType ∧ ∀ c, (f c).1 = fun _ => j c := by
  letI := ((Pi.constRingHom (Tot Φ S) ℂ).comp j).toAlgebra
  let pl : Fn n →+* (Tot Φ S → ℂ) := Pi.ringHom fun w => Pi.evalRingHom _ w.1.1
  let t : Set (Fn n) := insert Φ.a (insert (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) (Set.range fun i τ => Φ.y τ i))
  let D := Algebra.adjoin P (pl '' insert (fun _ => (Φ.b : ℂ)⁻¹) t)
  have hc : ∀ c ∈ O, (fun _ => c) ∈ D := by
    rw [hO]; rintro _ ⟨c, rfl⟩; exact D.algebraMap_mem c
  have e : D.toSubring = LL Φ S O := by
    refine le_antisymm (fun x hx => ?_) (Subring.closure_le.2 ?_)
    · induction hx using Algebra.adjoin_induction with
      | mem _ h =>
        obtain ⟨y, rfl | h, rfl⟩ := h
        · exact reg_mem (Φ.Reg.algebraMap_mem ⟨_, Subring.subset_closure (.inl rfl)⟩)
        · exact reg_mem (Algebra.subset_adjoin h)
      | algebraMap c => exact cst_mem (hO ▸ ⟨c, rfl⟩)
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    · rintro _ (⟨c, h, rfl⟩ | ⟨h, k, rfl⟩)
      · exact hc c h
      · show pl h ∈ D
        induction k using Algebra.adjoin_induction with
        | mem _ h => exact Algebra.subset_adjoin ⟨_, .inr h, rfl⟩
        | algebraMap c =>
          refine (Subring.closure_le (t := D.toSubring.comap (Pi.constRingHom (Tot Φ S) ℂ))).2 ?_ c.2
          rintro _ (rfl | h)
          · exact Algebra.subset_adjoin ⟨_, .inl rfl, rfl⟩
          · exact hc _ (hj _ h.1 h.2)
        | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
        | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
  rw [← e]
  refine ⟨algebraMap P D, (RingHom.finiteType_algebraMap.2 ?_ : (algebraMap P D).FiniteType), fun _ => rfl⟩
  exact (Subalgebra.fg_iff_finiteType D).1 (Subalgebra.fg_def.2 ⟨_, ((((Set.finite_range _).insert _).insert _).insert _).image _, rfl⟩)
lemma noeth {P L : Type} [CommRing P] [CommRing L] [IsNoetherianRing P] {f : P →+* L} (h : f.FiniteType) : IsNoetherianRing L :=
  letI := f.toAlgebra
  haveI : Algebra.FiniteType P L := h
  Algebra.FiniteType.isNoetherianRing P L

def rs {τ} (h : τ ∈ S) : (Tot Φ S → ℂ) →+* (Tot Φ {τ} → ℂ) :=
  Pi.ringHom fun w => Pi.evalRingHom _ ⟨w.1, Set.singleton_subset_iff.2 h w.2.1, w.2.2⟩
lemma map_restrict_coordinates_eq {τ} (h : τ ∈ S) : xm (rs h) (xx Φ S) = xx Φ {τ} := funext fun _ => Units.ext rfl
lemma mem_pt {τ} (f) : f ∈ LL Φ {τ} Set.univ ↔ ∃ c, f = algebraMap ℂ _ c := by
  refine ⟨fun h => ?_, fun ⟨c, e⟩ => e ▸ cst_mem trivial⟩
  obtain ⟨c, e⟩ := (Subring.closure_le (t := (algebraMap ℂ (Tot Φ {τ} → ℂ)).range)).2 (by
    rintro _ (⟨c, h, rfl⟩ | ⟨h, k, rfl⟩)
    · exact ⟨c, rfl⟩
    · exact ⟨h τ, funext fun w => congrArg h (show w.1.1 = τ from w.2.1).symm⟩) h
  exact ⟨c, e.symm⟩
lemma map_restrict_baseRing_le {τ} (h : τ ∈ S) : (LL Φ S O).map (rs h) ≤ LL Φ {τ} Set.univ := by
  refine Subring.map_le_iff_le_comap.2 (Subring.closure_le.2 ?_)
  rintro _ (⟨c, h, rfl⟩ | ⟨h, k, rfl⟩)
  exacts [cst_mem trivial, reg_mem k]
lemma map_restrict_chartRing_le {τ} (h : τ ∈ S) (s) : (BB Φ S O s).map (rs h) ≤ BB Φ {τ} Set.univ s := by
  rw [chB_map]
  exact chB_mono (map_restrict_baseRing_le h) _ le_rfl

lemma ev_psi {F : MP Φ.ι ℂ} {e} (h : F.IsHomogeneous e) (τ x) : MvPolynomial.eval (fun i => Φ.Ψ i x τ 0) F = 0 ↔ frm Φ τ F (Φ.P τ *ᵥ x) = 0 := by
  have := D.eval_smul h (exp (-((Φ.η τ *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P τ *ᵥ x + 0)))) fun i => Φ.θ i τ (Φ.P τ *ᵥ x + 0)
  refine (Eq.congr_left this).trans ?_
  rw [mul_eq_zero, add_zero (Φ.P τ *ᵥ x)]
  exact or_iff_right (pow_ne_zero _ (exp_ne_zero _))
lemma th_ne (hK : Stk) {Z c} (hS : Std Φ Z c) {τ} (hτ : τ ∈ Φ.T) (i) : ∃ v, Φ.θ i τ v ≠ 0 := by
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, h1⟩ := hβ τ hτ
  obtain ⟨y, hy⟩ := (hK.facts g).big _ (hS.sieg τ hτ).1
  refine ⟨_, right_ne_zero_of_mul (show Φ.Ψ i (rc (y - ch (β i))) τ 0 ≠ 0 from ?_)⟩
  rw [h1, X0, tr, sub_add_cancel, Q.exp_half_symplecticForm_eq]
  exact mul_ne_zero h0 (mul_ne_zero (exp_ne_zero _) (norm_pos_iff.1 (one_pos.trans_le hy)))
lemma frm_zero (hK : Stk) {Z c} (hS : Std Φ Z c) (hF : Φ.Fam l) {τ} (hτ : τ ∈ Φ.T) {F : MP Φ.ι ℂ}
    (h : ∀ w : Tot Φ {τ}, frm Φ τ F (Φ.P τ *ᵥ w.1.2) = 0) : frm Φ τ F = 0 := by
  classical
  have : ∀ (t : Finset Φ.ι) (G : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ G Set.univ → (∀ v, (∀ i ∈ t, Φ.θ i τ v ≠ 0) → G v = 0) → ∀ v, G v = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun G _ h v => h v (by simp)
    | insert a t _ ih =>
      intro G h1 h2 v
      have h3 : AnalyticOnNhd ℂ (Φ.θ a τ) Set.univ := fun v _ => Q.function_is_analytic hF hτ a v
      obtain ⟨z, hz⟩ := th_ne hK hS hτ a
      refine K.cancel isOpen_univ isPreconnected_univ h3 h1 ⟨z, trivial, hz⟩ (fun v _ => ih _ (h3.mul h1) (fun v hv => ?_) v) v trivial
      by_cases c : Φ.θ a τ v = 0
      · exact mul_eq_zero_of_left c _
      · exact mul_eq_zero_of_right _ (h2 v (Finset.forall_mem_insert _ _ _ |>.2 ⟨c, hv⟩))
  refine funext (this Finset.univ _ ?_ fun v hv => ?_)
  · clear h
    unfold frm
    induction F using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.eval_C]; exact analyticOnNhd_const
    | add p q a b => simp only [map_add]; exact a.add b
    | mul_X p i a => simp only [map_mul, MvPolynomial.eval_X]; exact a.mul fun v _ => Q.function_is_analytic hF hτ i v
  · obtain ⟨x, rfl⟩ := Q.onto hF hτ v
    exact h ⟨(τ, rc x), rfl, fun i => mul_ne_zero (exp_ne_zero _) (by rw [add_zero]; exact hv i (Finset.mem_univ i))⟩

end MumfordTateTateForms.LG.LevelRing.P
