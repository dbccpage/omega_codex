import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneStatements
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.Rb
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
section gen
variable {k : Type} [Field k] [StarRing k]
def RankOneLowerMatrix (u x b : k) : Matrix (Fin 3) (Fin 3) k := !![1, 0, 0; x / u, 1, 0; b / (u * star u), -star x / star u, 1]
def RankOneUpperMatrix (u x b : k) : Matrix (Fin 3) (Fin 3) k :=
  !![u / star b, u * star x / b, u; 0, -star b / b, x; 0, 0, b / star u]
theorem reflection_mul_rankOneUnipotent_mul_eq_lower {u : k} (hu : u ≠ 0) (x b : k) : Mam u * XBm x b * Mam (star u) = RankOneLowerMatrix u x b := by
  have : star u ≠ 0 := by simpa using hu
  ext p q; fin_cases p <;> fin_cases q <;> simp [RankOneLowerMatrix, Mam, XBm, Matrix.mul_apply, Fin.sum_univ_three, hu, this] <;>
    field_simp
theorem hy {u x b : k} (hb : b ≠ 0) (h : b + star b + star x * x = 0) :
    u * star u / b + star (u * star u / b) + star (u * x / star b) * (u * x / star b) = 0 := by
  have hb' : star b ≠ 0 := by simpa using hb
  simp only [star_div₀, star_mul', star_star]
  field_simp
  linear_combination (u * star u) * h
theorem monomial_mul_rootMatrix_eq_upper_mul_lower {u x b : k} (hu : u ≠ 0) (hb : b ≠ 0) (h : b + star b + star x * x = 0) :
    Mam u * XBm x b = RankOneUpperMatrix u x b * RankOneLowerMatrix u (u * x / star b) (u * star u / b) := by
  have hb' : star b ≠ 0 := by simpa using hb
  have hu' : star u ≠ 0 := by simpa using hu
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [RankOneLowerMatrix, RankOneUpperMatrix, Mam, XBm, Matrix.mul_apply, Fin.sum_univ_three, hu, hu', hb, hb', star_div₀] <;> field_simp <;>
    first | ring1 | linear_combination h | linear_combination (-u) * h
end gen
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
theorem mem_unitaryIwahori_of_blockEmbedding {r : ℕ} {f : Fin r → OddUnitaryIndex n} (hf : Function.Injective f) {M : Matrix (Fin r) (Fin r) (Fv F v)}
    {g : OddUnitaryAtPlace n v} (hg : mat g = Φ f M)
    (h1 : ∀ p q, ‖M p q‖ ≤ 1) (h2 : ∀ p q, pp (f p) < pp (f q) → ‖M p q‖ ≤ (qv v)⁻¹) : g ∈ UnitaryIwahori n v := by
  refine mem_I.2 ⟨fun i j => ?_, fun i j hl => ?_⟩ <;> rw [hg]
  · by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h1 p q
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply]; split_ifs <;> simp
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply]; split_ifs <;> simp
  · have ij : i ≠ j := fun z => by rw [z] at hl; exact hl.false
    by_cases hi : ∃ p, i = f p
    · by_cases hj : ∃ q, j = f q
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj; rw [blockEmbedding_apply_apply hf]; exact h2 p q hl
      · push Not at hj; rw [Φ_off _ (.inr hj), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
    · push Not at hi; rw [Φ_off _ (.inl hi), one_apply_ne ij, norm_zero]; exact (inv_pos.2 (residueCard_pos₃ v)).le
theorem qle : (qv v)⁻¹ ≤ 1 := (qInv_lt (v := v)).le
theorem q0 : 0 ≤ (qv v)⁻¹ := (inv_pos.2 (residueCard_pos₃ v)).le
theorem qp : 0 < qv v := residueCard_pos₃ v
theorem mat_reflectionConjRootElem {u : Fv F v} (hu : u ≠ 0) (x b : Fv F v) (h) :
    mat (mA a u hu * rankOneRootElement a x b h * (mA a u hu)⁻¹) = Φ (f3 a) (RankOneLowerMatrix u x b) := by
  rw [monomialElement_inv, mat_mul, mat_mul, ← reflection_mul_rankOneUnipotent_mul_eq_lower hu, Φ_mul (f3_inj a), Φ_mul (f3_inj a)]; rfl
theorem rankOneUnipotent_apply_tripleIndex (x b : Fv F v) (h) (p q) : mat (rankOneRootElement a x b h) (f3 a p) (f3 a q) = XBm x b p q := blockEmbedding_apply_apply (f3_inj a) _ p q
theorem positions_of_weight_eq_one (hw : wtB n a = 1) : pp (l a : OddUnitaryIndex n) = 1 ∧ pp (o : OddUnitaryIndex n) = 0 ∧ pp (l a.swap : OddUnitaryIndex n) = -1 := by
  simp [position_isotropic_eq_weight, pp_o_eq_zero, borelWeight_swap_eq_neg, hw]
theorem pos1 (hw : wtB n a = -n) : pp (l a : OddUnitaryIndex n) = -n ∧ pp (o : OddUnitaryIndex n) = 0 ∧ pp (l a.swap : OddUnitaryIndex n) = n ∧ 1 ≤ n := by
  have := borelWeight_bounds a
  simp [position_isotropic_eq_weight, pp_o_eq_zero, borelWeight_swap_eq_neg, hw]; omega
theorem mem_unitaryIwahori_of_lower_entries_small (hw : wtB n a = 1) {M : Matrix (Fin 3) (Fin 3) (Fv F v)} {g : OddUnitaryAtPlace n v} (hg : mat g = Φ (f3 a) M)
    (h1 : ∀ p q, ‖M p q‖ ≤ 1) (e10 : ‖M 1 0‖ ≤ (qv v)⁻¹) (e20 : ‖M 2 0‖ ≤ (qv v)⁻¹) (e21 : ‖M 2 1‖ ≤ (qv v)⁻¹) :
    g ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2⟩ := positions_of_weight_eq_one hw
  have P : ∀ p, pp (f3 a p) = ![1, 0, -1] p := fun p => by
    fin_cases p
    exacts [p0, p1, p2]
  refine mem_unitaryIwahori_of_blockEmbedding (f3_inj a) hg h1 fun p q hl => ?_
  rw [P, P] at hl
  fin_cases p <;> fin_cases q <;> first | exact e10 | exact e20 | exact e21 | (simp at hl; done)
theorem mem_unitaryIwahori_of_upper_entries_small (hw : wtB n a = -n) {M : Matrix (Fin 3) (Fin 3) (Fv F v)} {g : OddUnitaryAtPlace n v} (hg : mat g = Φ (f3 a) M)
    (h1 : ∀ p q, ‖M p q‖ ≤ 1) (e01 : ‖M 0 1‖ ≤ (qv v)⁻¹) (e02 : ‖M 0 2‖ ≤ (qv v)⁻¹) (e12 : ‖M 1 2‖ ≤ (qv v)⁻¹) :
    g ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2, p3⟩ := pos1 hw
  have P : ∀ p, pp (f3 a p) = ![-(n : ℤ), 0, n] p := fun p => by
    fin_cases p
    exacts [p0, p1, p2]
  refine mem_unitaryIwahori_of_blockEmbedding (f3_inj a) hg h1 fun p q hl => ?_
  rw [P, P] at hl
  fin_cases p <;> fin_cases q <;> first | exact e01 | exact e02 | exact e12 | (simp at hl <;> omega)
theorem norm_rankOneUnipotentMatrix_le_one {x b : Fv F v} (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ∀ p q, ‖XBm x b p q‖ ≤ 1 := fun p q => by
  fin_cases p <;> fin_cases q <;> simp [XBm, hx, hb]
theorem LM_le {u x b : Fv F v} (e1 : ‖x / u‖ ≤ 1) (e2 : ‖b / (u * star u)‖ ≤ 1) (e3 : ‖-star x / star u‖ ≤ 1) :
    ∀ p q, ‖RankOneLowerMatrix u x b p q‖ ≤ 1 := fun p q => by
  fin_cases p <;> fin_cases q <;> first | exact e1 | exact e2 | exact e3 | simp [RankOneLowerMatrix]
theorem xB_mem_iwahori_of_weight_one (hw : wtB n a = 1) {x b : Fv F v} (h) (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1) : rankOneRootElement a x b h ∈ UnitaryIwahori n v :=
  mem_unitaryIwahori_of_lower_entries_small hw rfl (norm_rankOneUnipotentMatrix_le_one hx hb) (by simp [XBm, (residueCard_pos₃ v).le]) (by simp [XBm, (residueCard_pos₃ v).le]) (by simp [XBm, (residueCard_pos₃ v).le])
theorem xB_mem_iwahori_of_weight_neg (hw : wtB n a = -n) {x b : Fv F v} (h) (hx : ‖x‖ ≤ (qv v)⁻¹) (hb : ‖b‖ ≤ (qv v)⁻¹) :
    rankOneRootElement a x b h ∈ UnitaryIwahori n v :=
  mem_unitaryIwahori_of_upper_entries_small hw rfl (norm_rankOneUnipotentMatrix_le_one (hx.trans qle) (hb.trans qle)) (by simpa [XBm] using hx) hb hx
theorem low0 (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) {x b : Fv F v} (h)
    (hx : ‖x‖ ≤ (qv v)⁻¹) (hb : ‖b‖ ≤ (qv v)⁻¹) : mA a u hu * rankOneRootElement a x b h * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  have e1 : ‖x / u‖ ≤ (qv v)⁻¹ := by rw [norm_div, u1, div_one]; exact hx
  have e2 : ‖b / (u * star u)‖ ≤ (qv v)⁻¹ := by rw [norm_div, norm_mul, norm_star, u1]; simpa using hb
  have e3 : ‖-star x / star u‖ ≤ (qv v)⁻¹ := by rw [norm_div, norm_neg, norm_star, norm_star, u1, div_one]; exact hx
  exact mem_unitaryIwahori_of_lower_entries_small hw (mat_reflectionConjRootElem hu x b h) (LM_le (e1.trans qle) (e2.trans qle) (e3.trans qle)) e1 e2 e3
theorem conj_rankOneUnipotent_mem_unitaryIwahori (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = (qv v)⁻¹) {x b : Fv F v} (h)
    (hx : ‖x‖ ≤ (qv v)⁻¹) (hb : ‖b‖ ≤ (qv v)⁻¹ ^ 2) : mA a u hu * rankOneRootElement a x b h * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  have qq := qp (v := v)
  have e1 : ‖x / u‖ ≤ 1 := by rw [norm_div, u1]; exact (div_le_one (by positivity)).2 hx
  have e2 : ‖b / (u * star u)‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_star, u1]; exact (div_le_one (by positivity)).2 (by rw [← sq]; exact hb)
  have e3 : ‖-star x / star u‖ ≤ 1 := by rw [norm_div, norm_neg, norm_star, norm_star]; rwa [norm_div] at e1
  exact mem_unitaryIwahori_of_upper_entries_small hw (mat_reflectionConjRootElem hu x b h) (LM_le e1 e2 e3) (by simp [RankOneLowerMatrix, (residueCard_pos₃ v).le]) (by simp [RankOneLowerMatrix, (residueCard_pos₃ v).le])
    (by simp [RankOneLowerMatrix, (residueCard_pos₃ v).le])
end UnitaryLift.UnitaryCasselmanShalika₂.Rb
