import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.BlockHeightAdditivity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
variable {A : Arith} {dg : Degree A} {C : ℝ}
section
variable {ι κ μ ν R : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype R]
theorem mem_piS {S : ν → A.M.Sub (ι × R)} {x} : x ∈ (piS (W := A.toLeveledPartitionPartyModel) S).1 ↔ ∀ q, (fun p => x ((p.1, q), p.2)) ∈ (S q).1 := by
  rw [piS, Sub.mem_comap_selection_iff, Sub.mem_pi]; rfl
def cpO (ρ : ν → GG Name) (X : Obj A (ι × R)) : Obj A ((ι × ν) × R) :=
  { ι := X.ι × ν, S := Sub.pi fun q => rn (W := A.toLeveledPartitionPartyModel) (ρ q) X.S
    Q := ∑ q, X.Q.comp (LinearMap.funLeft ℝ ℝ fun i => (i, q)), a := (bd ν X.a).submatrix (fun k => ((k.1.1, k.2), k.1.2)) id }
variable {ρ : ν → GG Name} {X Y : Obj A (ι × R)}
omit [Fintype ι] [Fintype R] in
theorem copy_quadratic_form_eq_sum (x) : (cpO ρ X).Q x = ∑ q, X.Q fun i => x (i, q) := QuadraticMap.sum_apply _ _ _
omit [Fintype ι] [Fintype R] in
theorem copy_mulVec_apply (x k) : ((cpO ρ X).a *ᵥ x) k = (X.a *ᵥ fun i => x (i, k.1.2)) (k.1.1, k.2) := bd_mulVec X.a x _ _
theorem euclidean_eq_sum_copies (v : (ι × ν) × R → ℝ) : euc _ v = ∑ q, euc (ι × R) fun k => v ((k.1, q), k.2) := by
  simp only [euclideanForm_apply, Fintype.sum_prod_type]; exact Finset.sum_comm
theorem admissibility_holds₂ (h : X.IsAdmissibleObject) : (cpO ρ X).IsAdmissibleObject := ⟨Arith.word_pi fun _ => Arith.word_act _ h.word, pos_pi h.pos copy_quadratic_form_eq_sum, fun x => by
  rw [euclidean_eq_sum_copies, copy_quadratic_form_eq_sum]; exact Finset.sum_le_sum fun q _ => by simp only [copy_mulVec_apply]; exact h.le _⟩
theorem copy_morphism {r h} : Obj.Mor r h X Y → Obj.Mor r h (cpO ρ X) (cpO ρ Y)
  | ⟨φ, a, k⟩ => ⟨bd ν φ, (bd_pi _ _).trans_le (Sub.pi_mono fun q => by rw [← Hom.app_map]; exact Hom.mono _ a), fun x => by
    have e : ∀ i q, (re (bd ν φ) *ᵥ x) (i, q) = (re φ *ᵥ fun i => x (i, q)) i := fun i q => by rw [re_bd]; exact bd_mulVec _ x i q
    refine ⟨?_, ?_⟩
    · rw [copy_quadratic_form_eq_sum, copy_quadratic_form_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun q _ => le_trans (congrArg Y.Q (funext fun i => e i q)).le (k _).1
    · rw [euclidean_eq_sum_copies, copy_quadratic_form_eq_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => le_trans (le_of_eq ?_) (k _).2
      congr 2
      funext p
      rw [Pi.sub_apply, Pi.sub_apply, copy_mulVec_apply, copy_mulVec_apply]
      exact congrArg (fun v => _ - (Y.a *ᵥ v) p) (funext fun i => e i q)⟩
theorem abs_length_copy_sub_le (T : TauLaws dg) (H : HtLaws dg C) (h : X.IsAdmissibleObject) (r) :
    |(cpO ρ X).len dg r - card ν * X.len dg r| ≤ 16 * C * mu (cpO ρ X).n := by
  have w := fun q => Arith.word_act (ρ q) h.word
  have a := ht_pi T H _ _ _ w h.pos (copy_quadratic_form_eq_sum (ρ := ρ))
  have c := ht_pi T H _ (X.Q + Real.exp (2 * r) • normSqForm X.a) ((cpO ρ X).Q + Real.exp (2 * r) • normSqForm (cpO ρ X).a) w
    (posDef_add h.pos (exp_smul_normSqForm_nonneg _ _)) fun x => by
      change (cpO ρ X).Q x + _ * euc _ ((cpO ρ X).a *ᵥ x) = _
      erw [copy_quadratic_form_eq_sum, euclidean_eq_sum_copies, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => congrArg (fun v => _ + _ * euc _ v) (funext fun k => copy_mulVec_apply x _)
  simp only [H.act _ _ _ h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a c
  have k : ∀ {x y u v n m : ℝ}, |x - n * u| ≤ 8 * C * m → |y - n * v| ≤ 8 * C * m → |y - x - n * (v - u)| ≤ 16 * C * m := fun a c => by
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  exact k a c
theorem morphism_of_reindex {X Y : Obj A κ} (h : X.IsAdmissibleObject) (f : Y.ι → X.ι) (s : ∀ x ∈ X.S.1, x ∘ f ∈ Y.S.1) (q : ∀ x, Y.Q (x ∘ f) = X.Q x)
    (a : ∀ x, Y.a *ᵥ (x ∘ f) = X.a *ᵥ x) (r) : Obj.Mor r 0 X Y := by
  refine ⟨sel ℚ f, fun y hy => ?_, fun x => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map_selection_iff.1 hy; exact s x hx
  have e : re (sel ℚ f) *ᵥ x = x ∘ f := funext fun k => by simp [re, sel, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  simpa [Obj.Near, e, q, a] using h.pos.nonneg x
omit [Fintype κ] in
theorem kron_mulVec [DecidableEq ν] (t : Matrix κ ι ℂ) (v : ι × ν → ℂ) (a q) :
    ((t ⊗ₖ (1 : Matrix ν ν ℂ)) *ᵥ v) (a, q) = (t *ᵥ fun i => v (i, q)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]
omit [Fintype κ] in
theorem cm_mul [DecidableEq ν] {P : Type} [Fintype P] (a : Matrix (ι × P × Bool) μ ℝ) (t : P → Matrix κ ι ℂ) :
    realMatrixOfComplexFamily (fun p => t p ⊗ₖ (1 : Matrix ν ν ℂ)) * (bd ν a).submatrix (fun k => ((k.1.1, k.2), k.1.2)) id =
      (bd ν (realMatrixOfComplexFamily t * a)).submatrix (fun k => ((k.1.1, k.2), k.1.2)) id := ext_mulVec fun x => by
  funext ⟨⟨i, q⟩, p, e⟩
  refine (congrFun (mulVec_mulVec _ _ _).symm _).trans (Eq.trans ?_ (bd_mulVec _ x _ _).symm)
  rw [← mulVec_mulVec, realMatrixOfComplexFamily_mulVec, realMatrixOfComplexFamily_mulVec, kron_mulVec]
  exact congrArg (fun v => realOrImaginaryPart e ((t p *ᵥ v) i)) (funext fun i => Complex.ext (bd_mulVec a x _ _) (bd_mulVec a x _ _))
theorem copy_map_eq_map_kronecker_one₂ [DecidableEq ν] {P : Type} [Fintype P] (X : Obj A (ι × P × Bool)) (t : P → Matrix κ ι ℂ) :
    cpO ρ (X.map (realMatrixOfComplexFamily t)) = (cpO ρ X).map (realMatrixOfComplexFamily fun p => t p ⊗ₖ (1 : Matrix ν ν ℂ)) := by
  have e := cm_mul (ν := ν) X.a t
  refine congrArg₂ (Obj.mk (X.ι × ν) _) (QuadraticMap.ext fun x => ?_) e.symm
  refine (copy_quadratic_form_eq_sum (ρ := ρ) (X := X.map (realMatrixOfComplexFamily t)) x).trans (Finset.sum_add_distrib.trans (congrArg₂ (· + ·) (copy_quadratic_form_eq_sum (ρ := ρ) (X := X) x).symm ?_))
  refine Eq.trans ?_ (congrArg (fun m => euc _ (m *ᵥ x)) e.symm)
  refine Eq.trans ?_ (euclidean_eq_sum_copies _).symm
  exact Finset.sum_congr rfl fun q _ => congrArg (euc _) (funext fun k => (bd_mulVec _ x k q).symm)
theorem mor_red {L P : Type} [Field L] [NumberField L] [Fintype P] (σ : P → L →+* ℂ) {S : A.M.Sub (ι × B L)} (h : (redL σ S).IsAdmissibleObject) (r) :
    Obj.Mor r 0 (cpO ρ (redL σ S)) (redL σ (piS (W := A.toLeveledPartitionPartyModel) fun q => rn (ρ q) S)) := by
  refine morphism_of_reindex (admissibility_holds₂ h) (fun k : (ι × ν) × B L => ((k.1.1, k.2), k.1.2)) (fun x hx => mem_piS.2 (Sub.mem_pi.1 hx)) (fun x => ?_) (fun x => ?_) r
  · rw [copy_quadratic_form_eq_sum]
    refine (QL_apply _).trans (Eq.trans ?_ (Finset.sum_congr rfl fun q _ => QL_apply _).symm)
    exact (Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type_right _).trans Finset.sum_comm
  · funext ⟨⟨i, q⟩, p, e⟩
    exact (embeddingMatrix_mulVec _ _ _ _ _).trans ((copy_mulVec_apply _ _).trans (embeddingMatrix_mulVec _ _ _ _ _)).symm
omit [Fintype κ] in
theorem mem_rationalDescent {S : A.M.Sub (ι × B ℚ)} {y} : y ∈ (un0 S).1 ↔ ∃ x ∈ S.1, ∀ a, ∑ c, x (a, c) = y a :=
  exists_congr fun x => and_congr_right fun _ => funext_iff.trans (forall_congr' fun a => by
    simp [act_apply, mx, Fintype.sum_prod_type_right, ite_smul])
theorem mor_fam {P : Type} [Fintype P] {S : P → A.M.Sub (ι × B ℚ)} (h : (Obj.plain (fam fun p => un0 (S p))).IsAdmissibleObject) (r) :
    Obj.Mor r 0 (cpO ρ (.plain (fam fun p => un0 (S p))))
      (.plain (fam fun p => un0 (piS (W := A.toLeveledPartitionPartyModel) fun q => rn (ρ q) (S p)))) := by
  refine morphism_of_reindex (admissibility_holds₂ h) (fun k : (ι × ν) × P × Bool => ((k.1.1, k.2), k.1.2)) (fun x hx => Sub.mem_pi.2 fun p => ?_) (fun x => ?_) (fun x => ?_) r
  · have : ∀ q, ∃ y ∈ (rn (W := A.toLeveledPartitionPartyModel) (ρ q) (S p.1)).1, ∀ a, ∑ c, y (a, c) = x ((a, p), q) := fun q => by
      have := Sub.mem_pi.1 (Sub.le_def.1 (Hom.app_pi _ _).le (Sub.mem_pi.1 hx q)) p
      exact mem_rationalDescent.1 (Sub.le_def.1 (Hom.app_map _ _ _).le this)
    choose y m e using this
    exact mem_rationalDescent.2 ⟨fun k => y k.1.2 (k.1.1, k.2), mem_piS.2 m, fun a => e a.2 a.1⟩
  · rw [copy_quadratic_form_eq_sum]; exact euclidean_eq_sum_copies _
  · funext k
    exact (congrFun (@one_mulVec _ _ _ _ (fun _ _ => propDecidable _) _) _).trans ((copy_mulVec_apply _ _).trans
      (congrFun (@one_mulVec _ _ _ _ (fun _ _ => propDecidable _) _) _)).symm
end

end GB
end PeriodBoundConeSystems
