import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.DeterminantPieces
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SumIntegralInterchange
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector μV inf adI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem piece_e₁ {F : YL v n → ℂ} {H : Subgroup (GLv (Fin n) v)} {c : GLv (Fin n) v → ℂ} (l : H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (e : ∀ j ∈ H, ∀ a b x y, F (a * j, b, x, y) = conj (c j) * F (a, b, x, y)) (ρ : ℝ × ℝ) :
    ∀ j ∈ H, ∀ a b x y, piece F ρ (a * j, b, x, y) = conj (c j) * piece F ρ (a, b, x, y) := fun j hj a b x y => by
  simp only [piece, normDet_mul, normDet_eq_one_of_mem_integral (l hj), mul_one, e j hj]; split_ifs <;> simp
theorem piece_e₂ {F : YL v n → ℂ} {H : Subgroup (GLv (Fin n) v)} {c : GLv (Fin n) v → ℂ} (l : H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (e : ∀ j ∈ H, ∀ a b x y, F (a, b * j, x, y) = conj (c j) * F (a, b, x, y)) (ρ : ℝ × ℝ) :
    ∀ j ∈ H, ∀ a b x y, piece F ρ (a, b * j, x, y) = conj (c j) * piece F ρ (a, b, x, y) := fun j hj a b x y => by
  simp only [piece, normDet_mul, normDet_eq_one_of_mem_integral (l hj), mul_one, e j hj]; split_ifs <;> simp
open Classical in
def HomogeneousPartOfTestData (T : Top K n) (ρ : Pl K → ℝ × ℝ) : Top K n :=
  { T with
    F := fun v => if v ∈ T.S' then piece (T.F v) (ρ v) else T.F v
    lcc := fun v hv => by simp only [if_pos hv]; exact lcc_piece_of_lcc (T.lcc v hv) _
    e₂ := by simp only [if_pos T.m₂]; exact piece_e₁ T.t₂.le T.e₂ _
    e₃ := by simp only [if_pos T.m₃]; exact piece_e₂ T.t₃.le T.e₃ _ }
theorem Tp_F_eq_piece (T : Top K n) (ρ : Pl K → ℝ × ℝ) (hv : v ∈ T.S') : (HomogeneousPartOfTestData T ρ).F v = piece (T.F v) (ρ v) := if_pos hv
open Classical in
def io (ρ : ℝ × ℝ) (g₁ g₂ : GLv (Fin n) v) : ℂ := if nd g₁ = ρ.1 ∧ nd g₂ = ρ.2 then 1 else 0
def ind (T : Top K n) (ρ : Pl K → ℝ × ℝ) (a₁ a₂ : GF K n) : ℂ := ∏ v ∈ T.S', io (ρ v) (cp v a₁) (cp v a₂)
theorem piece_eq_mul_indicator (F : YL v n → ℂ) (ρ : ℝ × ℝ) (x : YL v n) : piece F ρ x = F x * io ρ x.1 x.2.1 := by
  classical
  by_cases h : nd x.1 = ρ.1 ∧ nd x.2.1 = ρ.2 <;> simp [piece, io, h]
theorem Bx_Tp_eq_mul_ind (T : Top K n) (ρ : Pl K → ℝ × ℝ) (a₁ a₂ : GF K n) (y y' : AdelicRowVector K (Fin n)) :
    FiniteVectorTestPart (HomogeneousPartOfTestData T ρ) a₁ a₂ y y' = FiniteVectorTestPart T a₁ a₂ y y' * ind T ρ a₁ a₂ := by
  have e : ∏ v ∈ T.S', (HomogeneousPartOfTestData T ρ).F v (cp v a₁, cp v a₂, cv v y, cv v y') =
      (∏ v ∈ T.S', T.F v (cp v a₁, cp v a₂, cv v y, cv v y')) * ind T ρ a₁ a₂ := by
    rw [ind, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => by rw [Tp_F_eq_piece T ρ hv, piece_eq_mul_indicator]
  have e' : FiniteVectorTestPart (HomogeneousPartOfTestData T ρ) a₁ a₂ y y' = T.P 0 (inf y) * T.P 1 (inf y') * (∏ v ∈ T.S', (HomogeneousPartOfTestData T ρ).F v (cp v a₁, cp v a₂, cv v y, cv v y')) *
    (open Classical in if ∀ v ∉ T.S', cp v a₁ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v a₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1 then 1 else 0) := rfl
  rw [e', e, FiniteVectorTestPart]
  ring
theorem Tp_f_eq_mul_ind (T : Top K n) (ρ : Pl K → ℝ × ℝ) (x : Y (G K n) (AdelicRowVector K (Fin n))) :
    (HomogeneousPartOfTestData T ρ).f x = T.f x * ind T ρ x.1.2 x.2.1.2 := by
  rw [f_eq, f_eq, Bx_Tp_eq_mul_ind]
  have e : ∀ i, ArchimedeanTestFactor (HomogeneousPartOfTestData T ρ) i = ArchimedeanTestFactor T i := fun _ => rfl
  rw [e, e]
  ring
theorem Fd_ind {F F' : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ} {c : G K n → G K n → ℂ} (h : ∀ x, F' x = F x * c x.1 x.2.1)
    (x : Y (G K n) (AdelicRowVector K (Fin n))) : DualTestFunction F' x = c x.1⁻¹ x.2.1⁻¹ * DualTestFunction F x := by
  simp only [DualTestFunction]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show ∫ y', _ ∂_ = _ * ∫ y', _ ∂_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y' => ?_)
  show F' (x.1⁻¹, x.2.1⁻¹, y, y') * _ = _
  rw [h]
  ring
theorem F_ne_zero_of_Bx_ne_zero {T : Top K n} {a₁ a₂ : GF K n} {y y' : AdelicRowVector K (Fin n)} (h : FiniteVectorTestPart T a₁ a₂ y y' ≠ 0) :
    ∀ v ∈ T.S', T.F v (cp v a₁, cp v a₂, cv v y, cv v y') ≠ 0 := by
  unfold FiniteVectorTestPart at h
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h))
theorem ind_sum (S : Finset (Pl K)) (R : Pl K → Finset (ℝ × ℝ)) (a₁ a₂ : GF K n)
    (h : ∀ v ∈ S, (nd (cp v a₁), nd (cp v a₂)) ∈ R v) [Fintype (∀ v : {v // v ∈ S}, {ρ // ρ ∈ R v.1})] :
    ∑ b : (∀ v : {v // v ∈ S}, {ρ // ρ ∈ R v.1}), ∏ v : {v // v ∈ S}, io (b v).1 (cp v.1 a₁) (cp v.1 a₂) = 1 := by
  classical
  have e := Finset.prod_univ_sum (fun v : {v // v ∈ S} => (Finset.univ : Finset {ρ // ρ ∈ R v.1}))
    (fun v ρ => io ρ.1 (cp v.1 a₁) (cp v.1 a₂))
  rw [Fintype.piFinset_univ] at e
  have e1 : ∏ v : {v // v ∈ S}, ∑ ρ : {ρ // ρ ∈ R v.1}, io ρ.1 (cp v.1 a₁) (cp v.1 a₂) = 1 := by
    refine Finset.prod_eq_one fun v _ => ?_
    rw [Finset.sum_eq_single ⟨_, h v.1 v.2⟩]
    · simp [io]
    · intro b _ hb
      refine if_neg fun hc => hb (Subtype.ext (Prod.ext hc.1.symm hc.2.symm))
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [e1] at e
  convert e.symm
theorem tyJ {v : Pl K} (t : SimpleTraceFormula.SimpleSupercuspidalType v n) : IsOpenCompactCharacter t.J t.χ := ⟨t.op, t.cpt, t.mul, t.one⟩
theorem exists_equivariant_subgroup_fst (T : Top K n) (v : Pl K) {U : Subgroup (GLv (Fin n) v)} (tU : IsOpenCompactCharacter U fun _ => 1) (lU : U ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (e : ∀ j ∈ U, ∀ a b x y, T.F v (a * j, b, x, y) = T.F v (a, b, x, y)) :
    ∃ (H : Subgroup (GLv (Fin n) v)) (c : GLv (Fin n) v → ℂ), IsOpenCompactCharacter H c ∧ H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧
      (∀ j ∈ H, ∀ a b x y, T.F v (a * j, b, x, y) = conj (c j) * T.F v (a, b, x, y)) ∧
      ∀ h : T.v₂ = v, ∀ j ∈ T.t₂.J, (h ▸ j) ∈ H ∧ c (h ▸ j) = T.t₂.χ j := by
  by_cases h : T.v₂ = v
  · subst h
    exact ⟨T.t₂.J, T.t₂.χ, tyJ _, T.t₂.le, T.e₂, fun _ j hj => ⟨hj, rfl⟩⟩
  · exact ⟨U, fun _ => 1, tU, lU, fun j hj a b x y => by simp [e j hj], fun h' => absurd h' h⟩
theorem exists_equivariant_subgroup_snd (T : Top K n) (v : Pl K) {U : Subgroup (GLv (Fin n) v)} (tU : IsOpenCompactCharacter U fun _ => 1) (lU : U ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (e : ∀ j ∈ U, ∀ a b x y, T.F v (a, b * j, x, y) = T.F v (a, b, x, y)) :
    ∃ (H : Subgroup (GLv (Fin n) v)) (c : GLv (Fin n) v → ℂ), IsOpenCompactCharacter H c ∧ H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧
      (∀ j ∈ H, ∀ a b x y, T.F v (a, b * j, x, y) = conj (c j) * T.F v (a, b, x, y)) ∧
      ∀ h : T.v₃ = v, ∀ j ∈ T.t₃.J, (h ▸ j) ∈ H ∧ c (h ▸ j) = T.t₃.χ j := by
  by_cases h : T.v₃ = v
  · subst h
    exact ⟨T.t₃.J, T.t₃.χ, tyJ _, T.t₃.le, T.e₃, fun _ j hj => ⟨hj, rfl⟩⟩
  · exact ⟨U, fun _ => 1, tU, lU, fun j hj a b x y => by simp [e j hj], fun h' => absurd h' h⟩
theorem nonempty_homogeneousDecomposition (T : Top K n) (ρ : Pl K → ℝ × ℝ) (hρ : ∀ v, 0 < (ρ v).1 ∧ 0 < (ρ v).2) : Nonempty (HomogeneousDecomposition (HomogeneousPartOfTestData T ρ)) := by
  classical
  have hv : ∀ v : Pl K, ∃ (m : ℕ) (p : Fin m → Fin 2 → GLv (Fin n) v → ℂ) (q : Fin m → Fin 2 → (Fin n → Fv K v) → ℂ),
      (∀ a i, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (p a i) ∧ q a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v) ∧
      (v ∈ T.S' → ∀ x, (HomogeneousPartOfTestData T ρ).F v x = ∑ a, p a 0 x.1 * p a 1 x.2.1 * q a 0 x.2.2.1 * q a 1 x.2.2.2) ∧
      (∀ a i g, p a i g ≠ 0 → ‖g.val.det‖ = ![(ρ v).1, (ρ v).2] i) ∧
      (∀ h : T.v₂ = v, ∀ a, ∀ j ∈ T.t₂.J, ∀ g, p a 0 (g * (h ▸ j)) = conj (T.t₂.χ j) * p a 0 g) ∧
      (∀ h : T.v₃ = v, ∀ a, ∀ j ∈ T.t₃.J, ∀ g, p a 1 (g * (h ▸ j)) = conj (T.t₃.χ j) * p a 1 g) := fun v => by
    by_cases hS : v ∈ T.S'
    · obtain ⟨U, lU, tU, u₁, u₂⟩ := exU (T.lcc v hS)
      obtain ⟨H₁, c₁, t₁, l₁, e₁, s₁⟩ := exists_equivariant_subgroup_fst T v tU lU u₁
      obtain ⟨H₂, c₂, t₂, l₂, e₂, s₂⟩ := exists_equivariant_subgroup_snd T v tU lU u₂
      obtain ⟨m, p, q, a1, a2, a3, a4, a5⟩ := placeDec (T.lcc v hS) t₁ t₂ l₁ l₂ e₁ e₂ (ρ v)
      refine ⟨m, p, q, a1, fun _ x => by rw [Tp_F_eq_piece T ρ hS]; exact a2 x, a3, fun h a j hj g => ?_, fun h a j hj g => ?_⟩
      · rw [← (s₁ h j hj).2]; exact a4 a _ (s₁ h j hj).1 g
      · rw [← (s₂ h j hj).2]; exact a5 a _ (s₂ h j hj).1 g
    · exact ⟨0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun h => absurd h hS, fun a => a.elim0,
        fun _ a => a.elim0, fun _ a => a.elim0⟩
  choose m p q h1 h2 h3 h4 h5 using hv
  exact ⟨{ m := m, p := p, q := q, r := fun v => ![(ρ v).1, (ρ v).2], lc := h1, eq := h2
           hom := fun v a i g => ⟨by fin_cases i; exacts [(hρ v).1, (hρ v).2], h3 v a i g⟩
           e₂ := fun a j hj g => h4 T.v₂ rfl a j hj g
           e₃ := fun a j hj g => h5 T.v₃ rfl a j hj g }⟩
theorem hom0 : HomogeneousReduction := fun K _ _ n hn T => by
  classical
  have hR : ∀ v : Pl K, ∃ R : Finset (ℝ × ℝ), (∀ ρ ∈ R, 0 < ρ.1 ∧ 0 < ρ.2) ∧
      (v ∈ T.S' → ∀ x, T.F v x ≠ 0 → (nd x.1, nd x.2.1) ∈ R) := fun v => by
    by_cases hv : v ∈ T.S'
    · obtain ⟨R, a, b⟩ := exR (T.lcc v hv)
      exact ⟨R, a, fun _ => b⟩
    · exact ⟨∅, by simp, fun h => absurd h hv⟩
  choose R hp hc using hR
  let B := ∀ v : {v // v ∈ T.S'}, {ρ // ρ ∈ R v.1}
  let rb : B → Pl K → ℝ × ℝ := fun b v => if h : v ∈ T.S' then (b ⟨v, h⟩).1 else (1, 1)
  have rp : ∀ b v, 0 < (rb b v).1 ∧ 0 < (rb b v).2 := fun b v => by
    by_cases h : v ∈ T.S'
    · simp only [rb, dif_pos h]; exact hp _ _ (b ⟨v, h⟩).2
    · simp only [rb, dif_neg h]; exact ⟨one_pos, one_pos⟩
  have ind_b : ∀ b a₁ a₂, ind T (rb b) a₁ a₂ = ∏ v : {v // v ∈ T.S'}, io (b v).1 (cp v.1 a₁) (cp v.1 a₂) := fun b a₁ a₂ => by
    rw [ind, ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [rb, dif_pos v.2]
  have isum : ∀ a₁ a₂ (y y' : AdelicRowVector K (Fin n)), FiniteVectorTestPart T a₁ a₂ y y' ≠ 0 → ∑ b : B, ind T (rb b) a₁ a₂ = 1 := fun a₁ a₂ y y' h => by
    simp only [ind_b]
    have hm : ∀ v ∈ T.S', (nd (cp v a₁), nd (cp v a₂)) ∈ R v := fun v hv =>
      hc v hv (cp v a₁, cp v a₂, cv v y, cv v y') (F_ne_zero_of_Bx_ne_zero h v hv)
    exact ind_sum T.S' R a₁ a₂ hm
  let e := Fintype.equivFin B
  have eqs : ∀ f : B → ℂ, ∑ i, f (e.symm i) = ∑ b, f b := fun f => Equiv.sum_comp e.symm f
  have fs : ∀ x, T.f x = ∑ i, (HomogeneousPartOfTestData T (rb (e.symm i))).f x := fun x => by
    refine Eq.trans ?_ (eqs fun b => (HomogeneousPartOfTestData T (rb b)).f x).symm
    simp only [Tp_f_eq_mul_ind]
    rw [← Finset.mul_sum]
    by_cases h : T.f x = 0
    · rw [h, zero_mul]
    · have h' : FiniteVectorTestPart T x.1.2 x.2.1.2 x.2.2.1 x.2.2.2 ≠ 0 := fun c => h (by rw [f_eq, c, mul_zero])
      rw [isum _ _ _ _ h', mul_one]
  have ds : ∀ x, DualTestFunction T.f x = ∑ i, DualTestFunction (HomogeneousPartOfTestData T (rb (e.symm i))).f x := fun x => by
    refine Eq.trans ?_ (eqs fun b => DualTestFunction (HomogeneousPartOfTestData T (rb b)).f x).symm
    have e1 : ∀ b, DualTestFunction (HomogeneousPartOfTestData T (rb b)).f x = ind T (rb b) (x.1⁻¹).2 (x.2.1⁻¹).2 * DualTestFunction T.f x := fun b =>
      Fd_ind (c := fun g₁ g₂ => ind T (rb b) g₁.2 g₂.2) (Tp_f_eq_mul_ind T (rb b)) x
    simp only [e1]
    rw [← Finset.sum_mul]
    by_cases h : DualTestFunction T.f x = 0
    · rw [h, mul_zero]
    · obtain ⟨g₁, g₂, l, l'⟩ := x
      have h2 : Bd T (g₁⁻¹).2 (g₂⁻¹).2 l l' ≠ 0 := fun c => h (by rw [Fd_eq, c, mul_zero])
      obtain ⟨y, y', h3⟩ : ∃ y y', FiniteVectorTestPart T (g₁⁻¹).2 (g₂⁻¹).2 y y' ≠ 0 := by
        by_contra c
        push Not at c
        exact h2 (by simp only [Bd, c, zero_mul, integral_zero])
      rw [isum _ _ _ _ h3, one_mul]
  refine ⟨Fintype.card B, fun i => HomogeneousPartOfTestData T (rb (e.symm i)), fun i => ⟨nonempty_homogeneousDecomposition T _ (rp _), rfl, rfl, rfl, fun C v hv => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun C z y => ⟨?_, ?_⟩⟩
  · rw [Tp_F_eq_piece T _ hv]; exact mono_piece h _
  · rw [Tp_F_eq_piece T _ hv, Fdv_piece_eq_piece_inv]; exact mono_piece h _
  · rw [funext fs]
    exact TOi_sum Finset.univ _ (fun i _ l l' => T_cs hn _ l l') C z y
  · rw [funext ds]
    exact TOi_sum Finset.univ _ (fun i _ l l' => Fd_cs hn _ l l') C z y
end CyclicBaseChange.E.S.HomogeneousDataLemmas
namespace CyclicBaseChange.E.S
theorem hom : HomogeneousReduction := HomogeneousDataLemmas.hom0
end CyclicBaseChange.E.S
