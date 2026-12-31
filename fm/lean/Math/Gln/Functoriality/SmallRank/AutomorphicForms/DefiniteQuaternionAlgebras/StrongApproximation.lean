import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionStrongApproximation
section elem
variable {R : Type} [CommRing R]
def UpperUnipotent₂ (m : R) : GL (Fin 2) R :=
  ⟨!![1, m; 0, 1], !![1, -m; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
def LowerUnipotentMatrix₂ (m : R) : GL (Fin 2) R :=
  ⟨!![1, 0; m, 1], !![1, 0; -m, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩
theorem Nu_val (m : R) : (UpperUnipotent₂ m).val = !![1, m; 0, 1] := rfl
theorem lowerUnipotent_val (m : R) : (LowerUnipotentMatrix₂ m).val = !![1, 0; m, 1] := rfl
theorem Nu_zero : UpperUnipotent₂ (0 : R) = 1 := Units.ext (by simp [Nu_val, Matrix.one_fin_two])
theorem lowerUnipotent_zero : LowerUnipotentMatrix₂ (0 : R) = 1 := Units.ext (by simp [lowerUnipotent_val, Matrix.one_fin_two])
theorem lowerUnipotent_add (a b : R) : LowerUnipotentMatrix₂ (a + b) = LowerUnipotentMatrix₂ a * LowerUnipotentMatrix₂ b :=
  Units.ext (by simp [lowerUnipotent_val, Matrix.mul_fin_two, add_comm])
theorem Nu_add (a b : R) : UpperUnipotent₂ (a + b) = UpperUnipotent₂ a * UpperUnipotent₂ b :=
  Units.ext (by simp [Nu_val, Matrix.mul_fin_two, add_comm])
theorem Y_val (m n : R) : (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m).val = !![1, m; n, 1 + m * n] :=
  by simp [lowerUnipotent_val, Nu_val, Matrix.mul_fin_two, mul_comm, add_comm]
theorem map_Nu {S : Type} [CommRing S] (f : R →+* S) (m : R) :
    GeneralLinearGroup.map f (UpperUnipotent₂ m) = UpperUnipotent₂ (f m) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [Nu_val])
theorem map_lowerUnipotent {S : Type} [CommRing S] (f : R →+* S) (m : R) :
    GeneralLinearGroup.map f (LowerUnipotentMatrix₂ m) = LowerUnipotentMatrix₂ (f m) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnipotent_val])
theorem det_conj (c h : GL (Fin 2) R) : (c * h * c⁻¹).val.det = h.val.det := by
  have e : c.val.det * (c⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  simp only [Units.val_mul, Matrix.det_mul]
  linear_combination h.val.det * e
end elem
section gen
variable {E : Type} [Field E] [CharZero E]
theorem sl2_step (H : Subgroup (GL (Fin 2) E)) (hl : ∀ r, LowerUnipotentMatrix₂ r ∈ H) (hu : ∀ r, UpperUnipotent₂ r ∈ H)
    (g : GL (Fin 2) E) (hg : g.val.det = 1) (hc : g.val 1 0 ≠ 0) : g ∈ H := by
  have e : g = UpperUnipotent₂ ((g.val 0 0 - 1) / g.val 1 0) * LowerUnipotentMatrix₂ (g.val 1 0) * UpperUnipotent₂ ((g.val 1 1 - 1) / g.val 1 0) := by
    refine Units.ext ?_
    rw [Matrix.det_fin_two] at hg
    simp only [Units.val_mul, Nu_val, lowerUnipotent_val, Matrix.mul_fin_two]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> first | ring1 | linear_combination hg | linear_combination -hg
  rw [e]
  exact mul_mem (mul_mem (hu _) (hl _)) (hu _)
theorem sl2_gen (H : Subgroup (GL (Fin 2) E)) (hn : ∀ h ∈ H, ∀ g, g * h * g⁻¹ ∈ H)
    (hy : ∀ s : E, s ≠ 0 → LowerUnipotentMatrix₂ s * UpperUnipotent₂ 1 ∈ H) (g : GL (Fin 2) E) (hg : g.val.det = 1) : g ∈ H := by
  have h2 : ∀ r s : E, s ≠ 0 → r + s ≠ 0 → LowerUnipotentMatrix₂ r ∈ H := fun r s hs hr => by
    have := mul_mem (hy (r + s) hr) (inv_mem (hy s hs))
    rwa [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left, lowerUnipotent_add, mul_inv_cancel_right] at this
  have hl : ∀ r : E, LowerUnipotentMatrix₂ r ∈ H := fun r => by
    by_cases e : r = -1
    · exact h2 r 2 two_ne_zero (by rw [e]; norm_num)
    · exact h2 r 1 one_ne_zero fun h => e (by linear_combination h)
  have h1 : UpperUnipotent₂ (1 : E) ∈ H := by
    have := mul_mem (inv_mem (hl 1)) (hy 1 one_ne_zero)
    rwa [inv_mul_cancel_left] at this
  have hu : ∀ r : E, UpperUnipotent₂ r ∈ H := fun r => by
    by_cases e : r = 0
    · rw [e, Nu_zero]; exact one_mem _
    · let d : GL (Fin 2) E := ⟨!![r, 0; 0, 1], !![r⁻¹, 0; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two, e],
        by simp [Matrix.mul_fin_two, Matrix.one_fin_two, e]⟩
      have e2 : d * UpperUnipotent₂ 1 * d⁻¹ = UpperUnipotent₂ r := by
        rw [mul_inv_eq_iff_eq_mul]
        exact Units.ext (by simp [d, Nu_val, Matrix.mul_fin_two])
      exact e2 ▸ hn _ h1 d
  by_cases hc : g.val 1 0 = 0
  · have e1 : g * LowerUnipotentMatrix₂ 1 ∈ H := by
      refine sl2_step H hl hu _ ?_ ?_
      · simp [lowerUnipotent_val, hg, Matrix.det_fin_two_of]
      · rw [Matrix.det_fin_two, hc] at hg
        intro h
        have : g.val 1 1 = 0 := by simpa [lowerUnipotent_val, Matrix.mul_apply, Fin.sum_univ_two, hc] using h
        simp [this] at hg
    have := mul_mem e1 (inv_mem (hl 1))
    rwa [mul_inv_cancel_right] at this
  · exact sl2_step H hl hu g hg hc
end gen
section cyc
theorem cyc_eq {E : Type} [CommRing E] (α β γ δ e f : E) (dt : α * δ - β * γ = 1) :
    !![α, β; γ, δ] * !![e, α * e + β * f; f, γ * e + δ * f] =
      !![e, α * e + β * f; f, γ * e + δ * f] * !![0, -1; 1, α + δ] := by
  simp only [Matrix.mul_fin_two]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination (-e) * dt | linear_combination (-f) * dt
variable {F : Type} [Field F] [NumberField F]
theorem sel (p : Pl F) (α β γ δ : Fv F p) (dt : α * δ - β * γ = 1) (ns : ¬(β = 0 ∧ γ = 0 ∧ α = δ)) :
    ∃ e f : Fv F p, ‖e‖ ≤ 1 ∧ ‖f‖ ≤ 1 ∧ e * (γ * e + δ * f) - f * (α * e + β * f) ≠ 0 ∧
      (‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖γ‖ ≤ 1 → ‖δ‖ ≤ 1 → ‖(α + δ) ^ 2 - 4‖ = 1 →
        ‖e * (γ * e + δ * f) - f * (α * e + β * f)‖ = 1) := by
  have qa : ∀ e f : Fv F p, e = 1 → f = 0 → e * (γ * e + δ * f) - f * (α * e + β * f) = γ := by
    rintro _ _ rfl rfl; ring
  have qb : ∀ e f : Fv F p, e = 0 → f = 1 → e * (γ * e + δ * f) - f * (α * e + β * f) = -β := by
    rintro _ _ rfl rfl; ring
  have qc : ∀ e f : Fv F p, e = 1 → f = 1 → e * (γ * e + δ * f) - f * (α * e + β * f) = γ + δ - α - β := by
    rintro _ _ rfl rfl; ring
  by_cases H : ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧ ‖γ‖ ≤ 1 ∧ ‖δ‖ ≤ 1 ∧ ‖(α + δ) ^ 2 - 4‖ = 1
  · obtain ⟨ha, hb, hc, hd, h⟩ := H
    by_cases h1 : ‖γ‖ = 1
    · refine ⟨1, 0, by simp, by simp, ?_, fun _ _ _ _ _ => ?_⟩
      · rw [qa _ _ rfl rfl]; exact norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
      · rwa [qa _ _ rfl rfl]
    by_cases h2 : ‖β‖ = 1
    · refine ⟨0, 1, by simp, by simp, ?_, fun _ _ _ _ _ => ?_⟩
      · rw [qb _ _ rfl rfl]; exact norm_ne_zero_iff.1 (by rw [norm_neg, h2]; exact one_ne_zero)
      · rwa [qb _ _ rfl rfl, norm_neg]
    by_cases h3 : ‖γ + δ - α - β‖ = 1
    · refine ⟨1, 1, by simp, by simp, ?_, fun _ _ _ _ _ => ?_⟩
      · rw [qc _ _ rfl rfl]; exact norm_ne_zero_iff.1 (by rw [h3]; exact one_ne_zero)
      · rwa [qc _ _ rfl rfl]
    exfalso
    have add_lt : ∀ x y : Fv F p, ‖x‖ < 1 → ‖y‖ < 1 → ‖x + y‖ < 1 := fun x y a b =>
      (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)
    have add_le : ∀ x y : Fv F p, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun x y a b =>
      (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
    have lc := lt_of_le_of_ne hc h1
    have lb := lt_of_le_of_ne hb h2
    have l3 : ‖γ + δ - α - β‖ < 1 := by
      refine lt_of_le_of_ne ?_ h3
      rw [show γ + δ - α - β = (γ + δ) + (-α + -β) by ring]
      exact add_le _ _ (add_le _ _ hc hd) (add_le _ _ (by rwa [norm_neg]) (by rwa [norm_neg]))
    have l4 : ‖δ - α‖ < 1 := by
      rw [show δ - α = (γ + δ - α - β + -γ) + β by ring]
      exact add_lt _ _ (add_lt _ _ l3 (by rwa [norm_neg])) lb
    have n4 : ‖(4 : Fv F p)‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one (Fv F p) 4
    have l5 : ‖(α + δ) ^ 2 - 4‖ < 1 := by
      have e : (α + δ) ^ 2 - 4 = (δ - α) * (δ - α) + 4 * (β * γ) := by linear_combination 4 * dt
      rw [e, ]
      refine add_lt _ _ ?_ ?_
      · rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l4 l4.le
      · rw [norm_mul, norm_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_right n4 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lb lc.le)
    exact l5.ne h
  · by_cases h1 : γ = 0
    · by_cases h2 : β = 0
      · refine ⟨1, 1, by simp, by simp, ?_, fun a b c d e => (H ⟨a, b, c, d, e⟩).elim⟩
        rw [qc _ _ rfl rfl, h1, h2]
        intro h
        exact ns ⟨h2, h1, by linear_combination -h⟩
      · exact ⟨0, 1, by simp, by simp, by rw [qb _ _ rfl rfl]; exact neg_ne_zero.2 h2,
          fun a b c d e => (H ⟨a, b, c, d, e⟩).elim⟩
    · exact ⟨1, 0, by simp, by simp, by rw [qa _ _ rfl rfl]; exact h1,
        fun a b c d e => (H ⟨a, b, c, d, e⟩).elim⟩
theorem cyc (p : Pl F) (α β γ δ : Fv F p) (dt : α * δ - β * γ = 1) (ns : ¬(β = 0 ∧ γ = 0 ∧ α = δ)) :
    ∃ b : GL (Fin 2) (Fv F p), !![α, β; γ, δ] * b.val = b.val * !![0, -1; 1, α + δ] ∧
      (‖α‖ ≤ 1 → ‖β‖ ≤ 1 → ‖γ‖ ≤ 1 → ‖δ‖ ≤ 1 → ‖(α + δ) ^ 2 - 4‖ = 1 → b ∈ SymplecticTransfer.IntegralGLSubgroup p (Fin 2)) := by
  obtain ⟨e, f, he, hf, h0, h1⟩ := sel p α β γ δ dt ns
  have hd : (!![e, α * e + β * f; f, γ * e + δ * f] : Matrix _ _ (Fv F p)).det =
      e * (γ * e + δ * f) - f * (α * e + β * f) := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (hd ▸ h0), cyc_eq α β γ δ e f dt, fun a b c d t => ?_⟩
  have add_le : ∀ x y : Fv F p, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun x y a b =>
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
  have mul_le : ∀ x y : Fv F p, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun x y a b => by
    rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact he
    · exact add_le _ _ (mul_le _ _ a he) (mul_le _ _ b hf)
    · exact hf
    · exact add_le _ _ (mul_le _ _ c he) (mul_le _ _ d hf)
  · show ‖(!![e, α * e + β * f; f, γ * e + δ * f] : Matrix _ _ (Fv F p)).det‖ = 1
    rw [hd]; exact h1 a b c d t
end cyc
end QuaternionJacquetLanglands.QuaternionStrongApproximation
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE ev upd)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionStrongApproximation
variable {F : Type} [Field F] [NumberField F]
theorem finiteAdelicGL2_ext {g h : FiniteAdelicGL2 F} (e : ∀ p, SimpleTraceFormula.cp p g = SimpleTraceFormula.cp p h) : g = h := AutomorphicRepresentationsGL.Loc.gl_ext e
theorem localComponent_localEmbedding_self₂ (v : Pl F) (h : GLv (Fin 2) v) : SimpleTraceFormula.cp v (localToFiniteAdelicGL2 v h) = h := AutomorphicRepresentationsGL.Loc.cp_jF_snd v h
theorem localComponent_localEmbedding_eq_one {v w : Pl F} (e : w ≠ v) (h : GLv (Fin 2) v) : SimpleTraceFormula.cp w (localToFiniteAdelicGL2 v h) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e h
theorem conj_localEmbedding (g : FiniteAdelicGL2 F) (w : Pl F) (h : GLv (Fin 2) w) :
    g * localToFiniteAdelicGL2 w h * g⁻¹ = localToFiniteAdelicGL2 w (SimpleTraceFormula.cp w g * h * (SimpleTraceFormula.cp w g)⁻¹) := finiteAdelicGL2_ext fun p => by
  by_cases e : p = w
  · subst e; simp [localComponent_localEmbedding_self₂]
  · simp [localComponent_localEmbedding_eq_one e]
theorem continuous_localEmbedding (w : Pl F) : Continuous (localToFiniteAdelicGL2 (F := F) w) := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)
theorem det_inv1 {R : Type} [CommRing R] {g : GL (Fin 2) R} (h : g.val.det = 1) : (g⁻¹).val.det = 1 := by
  have e : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  rwa [h, one_mul] at e
theorem det_localComponent_eq_one (p : Pl F) {g : FiniteAdelicGL2 F} (h : g.val.det = 1) : (SimpleTraceFormula.cp p g).val.det = 1 := by
  have : (SimpleTraceFormula.cp p g).val.det = ev p g.val.det := (RingHom.map_det (ev p) g.val).symm
  rw [this, h, map_one]
section LL
variable (Q : Quat F) (v : Pl F)
def LL (hm : ∀ a b : Q.D, Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b) (h1 : Q.reducedNorm₂ 1 = 1) : Subgroup (FiniteAdelicGL2 F) where
  carrier := {g | ∃ (d : Q.Dˣ) (h : GLv (Fin 2) v), Q.reducedNorm₂ d = 1 ∧ h.val.det = 1 ∧ g = Q.u d * localToFiniteAdelicGL2 v h}
  one_mem' := ⟨1, 1, by simpa using h1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨d, h, a, b, rfl⟩ ⟨d', h', a', b', rfl⟩
    refine ⟨d * d', SimpleTraceFormula.cp v (Q.u d'⁻¹) * h * (SimpleTraceFormula.cp v (Q.u d'⁻¹))⁻¹ * h', ?_, ?_, ?_⟩
    · rw [Units.val_mul, hm, a, a', one_mul]
    · rw [Units.val_mul, Matrix.det_mul, det_conj, b, b', one_mul]
    · rw [map_mul Q.u, map_mul (localToFiniteAdelicGL2 v) _ h', ← conj_localEmbedding, map_inv]; group
  inv_mem' := by
    rintro _ ⟨d, h, a, b, rfl⟩
    refine ⟨d⁻¹, SimpleTraceFormula.cp v (Q.u d) * h⁻¹ * (SimpleTraceFormula.cp v (Q.u d))⁻¹, ?_, ?_, ?_⟩
    · have := hm (d⁻¹ : Q.Dˣ).val d.val
      rw [Units.inv_mul, h1, a, mul_one] at this
      exact this.symm
    · rw [det_conj]; exact det_inv1 b
    · rw [← conj_localEmbedding, map_inv, map_inv]; group
theorem conj_mem_LL (hm : ∀ a b : Q.D, Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b) (h1 : Q.reducedNorm₂ 1 = 1) (x : Q.Dˣ) {g : FiniteAdelicGL2 F}
    (hg : g ∈ LL Q v hm h1) : Q.u x * g * (Q.u x)⁻¹ ∈ LL Q v hm h1 := by
  obtain ⟨d, h, a, b, rfl⟩ := hg
  refine ⟨x * d * x⁻¹, SimpleTraceFormula.cp v (Q.u x) * h * (SimpleTraceFormula.cp v (Q.u x))⁻¹, ?_, ?_, ?_⟩
  · have e := hm x.val (x⁻¹ : Q.Dˣ).val
    rw [Units.mul_inv, h1] at e
    rw [Units.val_mul, Units.val_mul, hm, hm, a, mul_one, ← e]
  · rw [det_conj]; exact b
  · rw [← conj_localEmbedding, map_mul, map_mul, map_inv]; group
end LL
theorem sl_in {Q : Quat F} {w : Pl F} (hd : DenseRange fun d : Q.Dˣ => SimpleTraceFormula.cp w (Q.u d)) (H : Subgroup (FiniteAdelicGL2 F))
    (hc : IsClosed (H : Set (FiniteAdelicGL2 F))) (hN : ∀ x : Q.Dˣ, ∀ g ∈ H, Q.u x * g * (Q.u x)⁻¹ ∈ H)
    (hy : ∀ s : Fv F w, s ≠ 0 → ∃ e : FiniteAdelicGL2 F, e * localToFiniteAdelicGL2 w (LowerUnipotentMatrix₂ s * UpperUnipotent₂ 1) * e⁻¹ ∈ H)
    (g : GLv (Fin 2) w) (hg : g.val.det = 1) : localToFiniteAdelicGL2 w g ∈ H := by
  have hn : ∀ h ∈ H.comap (localToFiniteAdelicGL2 w), ∀ g, g * h * g⁻¹ ∈ H.comap (localToFiniteAdelicGL2 w) := fun h hh g => by
    have c0 : Continuous fun g : GLv (Fin 2) w => g * h * g⁻¹ := (continuous_id.mul continuous_const).mul continuous_inv
    have cl : IsClosed {g : GLv (Fin 2) w | localToFiniteAdelicGL2 w (g * h * g⁻¹) ∈ H} := hc.preimage ((continuous_localEmbedding w).comp c0)
    refine hd.induction_on (p := fun g => g * h * g⁻¹ ∈ H.comap (localToFiniteAdelicGL2 w)) g cl fun d => ?_
    have := hN d _ hh
    rw [conj_localEmbedding] at this
    exact this
  refine sl2_gen (H.comap (localToFiniteAdelicGL2 w)) hn (fun s hs => ?_) g hg
  obtain ⟨e, he⟩ := hy s hs
  rw [conj_localEmbedding] at he
  have := hn _ he (SimpleTraceFormula.cp w e)⁻¹
  rw [inv_inv] at this
  simpa [mul_assoc] using this
theorem all_in (H : Subgroup (FiniteAdelicGL2 F)) (hc : IsClosed (H : Set (FiniteAdelicGL2 F)))
    (hj : ∀ (w : Pl F) (g : GLv (Fin 2) w), g.val.det = 1 → localToFiniteAdelicGL2 w g ∈ H) (g : FiniteAdelicGL2 F) (hg : g.val.det = 1) : g ∈ H := by
  have fin : ∀ T : Finset (Pl F), ∃ a ∈ H, ∀ p, SimpleTraceFormula.cp p a = if p ∈ T then SimpleTraceFormula.cp p g else 1 := fun T => by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, one_mem _, fun p => by simp⟩
    | insert q T hq ih =>
      obtain ⟨a, ha, e⟩ := ih
      refine ⟨a * localToFiniteAdelicGL2 q (SimpleTraceFormula.cp q g), mul_mem ha (hj _ _ (det_localComponent_eq_one q hg)), fun p => ?_⟩
      by_cases c : p = q
      · subst c; simp [e, hq, localComponent_localEmbedding_self₂]
      · simp [e, localComponent_localEmbedding_eq_one c, c]
  rw [← SetLike.mem_coe, ← hc.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hU1 : (fun k => g * k) ⁻¹' U ∈ 𝓝 (1 : FiniteAdelicGL2 F) :=
    (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨S, V, hV, hk⟩ := (SimpleTraceFormula.soft F 2).nhd _ hU1
  have fb : {p : Pl F | SimpleTraceFormula.cp p g ∉ SymplecticTransfer.IntegralGLSubgroup p (Fin 2)}.Finite := (SimpleTraceFormula.soft F 2).ae g
  obtain ⟨a, ha, e⟩ := fin (S ∪ fb.toFinset)
  have := hk (g⁻¹ * a) (fun p hp => ?_) (fun p hp => ?_)
  · exact ⟨a, by simpa using this, ha⟩
  · rw [map_mul, e, if_pos (by simp [hp])]
    simpa using mem_of_mem_nhds (hV p)
  · rw [map_mul, e]
    split_ifs with c
    · simp
    · have : SimpleTraceFormula.cp p g ∈ SymplecticTransfer.IntegralGLSubgroup p (Fin 2) := by
        by_contra h
        exact c (by simp [h])
      simpa using this
end QuaternionJacquetLanglands.QuaternionStrongApproximation
end
end
section
open scoped NumberField Classical Topology
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE ev upd)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionStrongApproximation
variable {F : Type} [Field F] [NumberField F]
theorem Nu_cont {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (UpperUnipotent₂ : R → GL (Fin 2) R) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · show Continuous fun m : R => (!![1, m; 0, 1] : Matrix _ _ R) i j
    fin_cases i <;> fin_cases j <;> simp <;> first | exact continuous_const | exact continuous_id
  · show Continuous fun m : R => (!![1, -m; 0, 1] : Matrix _ _ R) i j
    fin_cases i <;> fin_cases j <;> simp <;> first | exact continuous_const | exact continuous_neg
theorem continuous_lowerUnipotent {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (LowerUnipotentMatrix₂ : R → GL (Fin 2) R) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · show Continuous fun m : R => (!![1, 0; m, 1] : Matrix _ _ R) i j
    fin_cases i <;> fin_cases j <;> simp <;> first | exact continuous_const | exact continuous_id
  · show Continuous fun m : R => (!![1, 0; -m, 1] : Matrix _ _ R) i j
    fin_cases i <;> fin_cases j <;> simp <;> first | exact continuous_const | exact continuous_neg
theorem closed_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (C : Set G) (hC : IsCompact C)
    (H : Set G) (hH : IsClosed H) : IsClosed {g | ∃ e ∈ C, e * g * e⁻¹ ∈ H} := by
  have := isCompact_iff_compactSpace.1 hC
  have c : Continuous fun q : C × G => q.1.1 * q.2 * q.1.1⁻¹ :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst).inv
  have := isClosedMap_snd_of_compactSpace (X := C) (Y := G) _ (hH.preimage c)
  convert this using 1
  ext g
  exact ⟨fun ⟨e, he, h⟩ => ⟨(⟨e, he⟩, g), h, rfl⟩, fun ⟨q, h, e⟩ => ⟨q.1.1, q.1.2, e ▸ h⟩⟩
def rho (v : Pl F) : FiniteAdeles₄ F := upd v 1 0
theorem ev_rho (v : Pl F) : ev v (rho v) = 0 := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem ev_rho_ne {v p : Pl F} (h : p ≠ v) : ev p (rho v) = 1 := by
  rw [rho, AutomorphicRepresentationsGL.ev_update_ne h, map_one]
theorem rho_mul_upd_self (v : Pl F) (y : Fv F v) : rho v * upd v 0 y = 0 := AutomorphicRepresentationsGL.ext_ev fun p => by
  by_cases h : p = v
  · subst h; simp [ev_rho]
  · simp [AutomorphicRepresentationsGL.ev_update_ne h]
theorem rho_mul_upd_of_ne {v w : Pl F} (hw : w ≠ v) (y : Fv F w) : rho v * upd w 0 y = upd w 0 y := AutomorphicRepresentationsGL.ext_ev fun p => by
  by_cases h : p = v
  · subst h; simp [ev_rho, AutomorphicRepresentationsGL.ev_update_ne hw.symm]
  · simp [ev_rho_ne h]
theorem exists_small_additive_approximation (hS : AdditiveStrongApproximation) [IsTotallyReal F] (v : Pl F) (τ : FiniteAdeles₄ F) {W : Set (FiniteAdeles₄ F)} (hW : W ∈ 𝓝 τ) :
    ∃ (a : F) (y : Fv F v), (∀ i, |reE i a| < 1) ∧ algebraMap F _ a + upd v 0 y ∈ W := by
  obtain ⟨a, y, h⟩ := (hS F ((0 : RP F → ℝ), τ) (Metric.ball 0 1 ×ˢ W)
    (prod_mem_nhds (Metric.ball_mem_nhds _ one_pos) hW)).2 v
  refine ⟨a, y, fun i => ?_, h.2⟩
  simpa [Real.dist_eq] using (dist_pi_lt_iff one_pos).1 (Metric.mem_ball.1 h.1) i
theorem glob_cyc (hA : Alg) [IsTotallyReal F] (Q : Quat F) (d : Q.D) (t : F) (ht : Q.trd d = t) (hn : Q.reducedNorm₂ d = 1)
    (hnc : d ∉ (algebraMap F Q.D).range) (h4 : t ^ 2 - 4 ≠ 0) :
    ∃ b : FiniteAdelicGL2 F, Q.ι d * b.val = b.val * !![0, -1; 1, algebraMap F (FiniteAdeles₄ F) t] := by
  obtain ⟨-, h2, -, -, -, -⟩ := hA F Q
  obtain ⟨tr, dt, -, -, -, -, -⟩ := h2 d
  set M := Q.ι d with hM
  have trp : ∀ p, ev p (M 0 0) + ev p (M 1 1) = ev p (algebraMap F _ t) := fun p => by
    rw [← map_add, ← Matrix.trace_fin_two, tr, ht]
  have dtp : ∀ p, ev p (M 0 0) * ev p (M 1 1) - ev p (M 0 1) * ev p (M 1 0) = 1 := fun p => by
    rw [← map_mul, ← map_mul, ← map_sub, ← Matrix.det_fin_two, dt, hn]; simp
  have nsp : ∀ p, ¬(ev p (M 0 1) = 0 ∧ ev p (M 1 0) = 0 ∧ ev p (M 0 0) = ev p (M 1 1)) := by
    rintro p ⟨a, b, c⟩
    refine hnc ⟨t / 2, (sub_eq_zero.1 ((h2 (d - algebraMap F _ (t / 2))).2.2.2.2.2.2 p ?_)).symm⟩
    have h2t : ev p (algebraMap F (FiniteAdeles₄ F) t) = 2 * ev p (algebraMap F (FiniteAdeles₄ F) (t / 2)) := by
      rw [← map_ofNat (ev p) 2, ← map_ofNat (algebraMap F (FiniteAdeles₄ F)) 2, ← map_mul, ← map_mul]; congr 2; ring
    have c2 : ev p (M 0 0) = ev p (algebraMap F (FiniteAdeles₄ F) (t / 2)) := by
      have : 2 * ev p (M 0 0) = 2 * ev p (algebraMap F (FiniteAdeles₄ F) (t / 2)) := by
        rw [← h2t, ← trp, ← c]; ring
      exact mul_left_cancel₀ two_ne_zero this
    have e : ∀ i j, Q.ι (d - algebraMap F _ (t / 2)) i j =
        M i j - (if i = j then algebraMap F (FiniteAdeles₄ F) (t / 2) else 0) := fun i j => by
      rw [map_sub, AlgHom.commutes, Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, e, map_sub]
    fin_cases i <;> fin_cases j <;> simp [a, b, ← c, c2]
  choose b hb hK using fun p => cyc p _ _ _ _ (dtp p) (nsp p)
  have ae : ∀ᶠ p in cofinite, b p ∈ SymplecticTransfer.IntegralGLSubgroup p (Fin 2) := by
    filter_upwards [AutomorphicRepresentationsGL.ev_int (M 0 0), AutomorphicRepresentationsGL.ev_int (M 0 1), AutomorphicRepresentationsGL.ev_int (M 1 0), AutomorphicRepresentationsGL.ev_int (M 1 1),
      AutomorphicRepresentationsGL.ev_int (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)), AutomorphicRepresentationsGL.ev_int (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)⁻¹)] with p a1 a2 a3 a4 a5 a6
    refine hK p a1 a2 a3 a4 ?_
    have e : (ev p (M 0 0) + ev p (M 1 1)) ^ 2 - 4 = ev p (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)) := by
      rw [trp, map_sub, map_sub, map_pow, map_pow, map_ofNat, map_ofNat]
    have m : ‖ev p (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4))‖ * ‖ev p (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)⁻¹)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ h4]; simp
    rw [e]
    have n1 := norm_nonneg (ev p (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)))
    have n2 := norm_nonneg (ev p (algebraMap F (FiniteAdeles₄ F) (t ^ 2 - 4)⁻¹))
    nlinarith
  obtain ⟨g, hg⟩ := (SimpleTraceFormula.soft F 2).glue b ae
  refine ⟨g, Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun p => ?_⟩
  have e1 : (ev p).mapMatrix (M * g.val) = (ev p).mapMatrix (g.val * !![0, -1; 1, algebraMap F (FiniteAdeles₄ F) t]) := by
    have e2 : (ev p).mapMatrix g.val = (b p).val := congrArg Units.val (hg p)
    have e3 : (ev p).mapMatrix M = !![ev p (M 0 0), ev p (M 0 1); ev p (M 1 0), ev p (M 1 1)] := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> rfl
    have e4 : (ev p).mapMatrix !![0, -1; 1, algebraMap F (FiniteAdeles₄ F) t] =
        !![0, -1; 1, ev p (M 0 0) + ev p (M 1 1)] := by
      rw [trp]
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp
    rw [map_mul, map_mul, e2, e3, e4, hb]
  exact congrFun (congrFun e1 i) j
end QuaternionJacquetLanglands.QuaternionStrongApproximation
end
end
section
open scoped NumberField Classical Topology Pointwise
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP FiniteAdeles₄ reE ev upd)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionStrongApproximation
variable {F : Type} [Field F] [NumberField F]
theorem localComponent_lower_mul_upperUnipotent (p : Pl F) (m n : FiniteAdeles₄ F) : SimpleTraceFormula.cp p (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m) = LowerUnipotentMatrix₂ (ev p n) * UpperUnipotent₂ (ev p m) := by
  rw [map_mul]
  exact congrArg₂ (· * ·) (map_lowerUnipotent (ev p) n) (map_Nu (ev p) m)
theorem det_Y {R : Type} [CommRing R] (m n : R) : (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m).val.det = 1 := by
  rw [Y_val, Matrix.det_fin_two_of]; ring
theorem conj_Y (hA : Alg) [IsTotallyReal F] (Q : Quat F) (x : Q.Dˣ) (t ε μ : F) (ht : Q.trd x = t) (hn : Q.reducedNorm₂ x = 1)
    (hnc : x.val ∉ (algebraMap F Q.D).range) (h4 : t ^ 2 - 4 ≠ 0) (hμ : μ ≠ 0) (hte : t = 2 + ε * μ) :
    ∃ B : FiniteAdelicGL2 F, Q.u x = B * (LowerUnipotentMatrix₂ (algebraMap F (FiniteAdeles₄ F) μ) * UpperUnipotent₂ (algebraMap F (FiniteAdeles₄ F) ε)) * B⁻¹ := by
  obtain ⟨b, hb⟩ := glob_cyc hA Q x.val t ht hn hnc h4
  set A := algebraMap F (FiniteAdeles₄ F) with hAdef
  set Y : FiniteAdelicGL2 F := LowerUnipotentMatrix₂ (A μ) * UpperUnipotent₂ (A ε) with hY
  have hdet : (!![1, 1; 0, μ] : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hμ
  let c : FiniteAdelicGL2 F := GeneralLinearGroup.map A (GeneralLinearGroup.mkOfDetNeZero _ hdet)
  have cv : c.val = !![1, 1; 0, A μ] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [c, GeneralLinearGroup.mkOfDetNeZero]
  have htr : A t = 2 + A ε * A μ := by rw [hte, map_add, map_mul, map_ofNat]
  have hYc : Y.val * c.val = c.val * !![0, -1; 1, A t] := by
    rw [hY, Y_val, cv]
    simp only [Matrix.mul_fin_two]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination -htr | linear_combination (-(A μ)) * htr
  have hC : (c⁻¹ * Y * c).val = !![0, -1; 1, A t] := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, hYc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]
    simp
  have hx : Q.u x * b = b * (c⁻¹ * Y * c) := Units.ext (by rw [Units.val_mul, Units.val_mul, hC]; exact hb)
  refine ⟨b * c⁻¹, ?_⟩
  rw [eq_mul_inv_of_mul_eq hx]; group
theorem split_Y (v : Pl F) (m n : FiniteAdeles₄ F) :
    LowerUnipotentMatrix₂ n * UpperUnipotent₂ m = (LowerUnipotentMatrix₂ (rho v * n) * UpperUnipotent₂ (rho v * m)) * localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m)) := finiteAdelicGL2_ext fun p => by
  have h := map_mul (SimpleTraceFormula.cp p) (LowerUnipotentMatrix₂ (rho v * n) * UpperUnipotent₂ (rho v * m)) (localToFiniteAdelicGL2 v (SimpleTraceFormula.cp v (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m)))
  rw [h, localComponent_lower_mul_upperUnipotent p m n, localComponent_lower_mul_upperUnipotent p (rho v * m) (rho v * n)]
  by_cases e : p = v
  · subst e; rw [localComponent_localEmbedding_self₂, localComponent_lower_mul_upperUnipotent]; simp [ev_rho, lowerUnipotent_zero, Nu_zero]
  · rw [localComponent_localEmbedding_eq_one e]; simp [ev_rho_ne e]
theorem pick (hA : Alg) (hS : AdditiveStrongApproximation) (hE : CMExtensionsEmbedInQuaternion) [IsTotallyReal F] (Q : Quat F) {v w : Pl F} (hw : w ≠ v) (s : Fv F w)
    {W W' : Set (FiniteAdeles₄ F)} (hW : W ∈ 𝓝 (upd w 0 1)) (hW' : W' ∈ 𝓝 (upd w 0 s)) :
    ∃ (d : Q.Dˣ) (t ε μ : F), Q.trd d = t ∧ Q.reducedNorm₂ d = 1 ∧ d.val ∉ (algebraMap F Q.D).range ∧ t ^ 2 - 4 ≠ 0 ∧ μ ≠ 0 ∧
      t = 2 + ε * μ ∧ rho v * algebraMap F _ ε ∈ W ∧ rho v * algebraMap F _ μ ∈ W' := by
  let m0 : FiniteAdeles₄ F := upd w 0 1
  let n0 : FiniteAdeles₄ F := upd w 0 s
  set A := algebraMap F (FiniteAdeles₄ F) with hAdef
  have hmZeroNe : m0 ≠ 0 := fun h => by
    have := congrArg (ev w) h
    simp [m0, AutomorphicRepresentationsGL.ev_update_self] at this
  have W2 : (fun a => rho v * a) ⁻¹' (W ∩ {0}ᶜ) ∈ 𝓝 m0 := by
    refine (continuous_const_mul (rho v)).continuousAt.preimage_mem_nhds ?_
    rw [rho_mul_upd_of_ne hw]
    exact inter_mem hW (isOpen_compl_singleton.mem_nhds hmZeroNe)
  obtain ⟨ε, y, -, hε, hε0⟩ := exists_small_additive_approximation hS v m0 W2
  simp only [mul_add, rho_mul_upd_self, add_zero] at hε hε0
  have ε0 : ε ≠ 0 := fun h => hε0 (by simp [h])
  have W3 : (fun τ => rho v * ((τ - A 2) * A ε⁻¹)) ⁻¹' W' ∈ 𝓝 (A 2 + A ε * n0) := by
    have c : Continuous fun τ => rho v * ((τ - A 2) * A ε⁻¹) :=
      continuous_const.mul ((continuous_id.sub continuous_const).mul continuous_const)
    refine c.continuousAt.preimage_mem_nhds ?_
    have e : rho v * ((A 2 + A ε * n0 - A 2) * A ε⁻¹) = n0 := by
      have : A ε * A ε⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ε0, map_one]
      rw [add_sub_cancel_left, mul_comm (A ε), mul_assoc, this, mul_one, rho_mul_upd_of_ne hw]
    rw [e]; exact hW'
  obtain ⟨t, y', hr, ht⟩ := exists_small_additive_approximation hS v _ W3
  let μ : F := (t - 2) / ε
  have i0 : Nonempty (RP F) := ⟨⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩⟩
  have rp : ∀ i, reE i (t ^ 2 - 4 * 1) < 0 := fun i => by
    have := abs_lt.1 (hr i)
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]
    nlinarith [this.1, this.2]
  obtain ⟨i⟩ := i0
  have h4 : t ^ 2 - 4 ≠ 0 := fun h => by
    have := rp i
    rw [mul_one, h, map_zero] at this
    exact lt_irrefl _ this
  have t2 : t - 2 ≠ 0 := fun h => h4 (by linear_combination (t + 2) * h)
  have μ0 : μ ≠ 0 := div_ne_zero t2 ε0
  obtain ⟨d, h1, h2⟩ := hE F Q t 1 rp
  have hnc : d ∉ (algebraMap F Q.D).range := by
    rintro ⟨c, rfl⟩
    obtain ⟨-, -, -, h5, -, -⟩ := hA F Q
    obtain ⟨a, b⟩ := h5 c
    exact h4 (by rw [← h1, a]; linear_combination 4 * (b.symm.trans h2))
  have d0 : d ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  refine ⟨Units.mk0 d d0, t, ε, μ, h1, h2, hnc, h4, μ0, by simp only [μ]; field_simp; ring, hε, ?_⟩
  have e2 : rho v * ((A t + upd v 0 y' - A 2) * A ε⁻¹) = rho v * A μ := by
    have e3 : A μ = (A t - A 2) * A ε⁻¹ := by simp only [μ, div_eq_mul_inv, map_mul, map_sub]
    have := rho_mul_upd_self v y'
    rw [e3]; linear_combination A ε⁻¹ * this
  exact e2 ▸ ht
theorem conj_eq_conj_mul_conj_inv {G : Type} [Group G] (e Y j Z : G) (h : Y = Z * j) : e * Z * e⁻¹ = (e * Y * e⁻¹) * (e * j⁻¹ * e⁻¹) := by
  subst h; group
theorem conj_eq_inv_conj_of_eq_mul {G : Type} [Group G] (u B Y d e : G) (h : u = B * Y * B⁻¹) (h' : B = d * e) :
    e * Y * e⁻¹ = d⁻¹ * u * (d⁻¹)⁻¹ := by
  subst h h'; group
theorem fin_step (Q : Quat F) (v : Pl F) (H : Subgroup (FiniteAdelicGL2 F)) (hU : ∀ d : Q.Dˣ, Q.reducedNorm₂ d = 1 → Q.u d ∈ H)
    (hN : ∀ x : Q.Dˣ, ∀ g ∈ H, Q.u x * g * (Q.u x)⁻¹ ∈ H)
    (hJ : ∀ h : GLv (Fin 2) v, h.val.det = 1 → localToFiniteAdelicGL2 v h ∈ H) (x : Q.Dˣ) (h2 : Q.reducedNorm₂ x = 1) (B : FiniteAdelicGL2 F) (a b : FiniteAdeles₄ F)
    (hB : Q.u x = B * (LowerUnipotentMatrix₂ a * UpperUnipotent₂ b) * B⁻¹) (d : Q.Dˣ) (e : FiniteAdelicGL2 F) (e0 : B = Q.u d * e) :
    e * (LowerUnipotentMatrix₂ (rho v * a) * UpperUnipotent₂ (rho v * b)) * e⁻¹ ∈ H := by
  rw [conj_eq_conj_mul_conj_inv e _ _ _ (split_Y v b a), conj_eq_inv_conj_of_eq_mul _ _ _ _ _ hB e0, ← map_inv Q.u, ← map_inv (localToFiniteAdelicGL2 v), conj_localEmbedding]
  refine mul_mem (hN _ _ (hU _ h2)) (hJ _ ?_)
  rw [det_conj]
  exact det_inv1 (det_localComponent_eq_one v (det_Y _ _))
theorem near (hA : Alg) (hS : AdditiveStrongApproximation) (hE : CMExtensionsEmbedInQuaternion) [IsTotallyReal F] (Q : Quat F) {v w : Pl F} (hw : w ≠ v)
    (H : Subgroup (FiniteAdelicGL2 F)) (hU : ∀ d : Q.Dˣ, Q.reducedNorm₂ d = 1 → Q.u d ∈ H)
    (hN : ∀ x : Q.Dˣ, ∀ g ∈ H, Q.u x * g * (Q.u x)⁻¹ ∈ H)
    (hJ : ∀ h : GLv (Fin 2) v, h.val.det = 1 → localToFiniteAdelicGL2 v h ∈ H) (s : Fv F w) (C : Set (FiniteAdelicGL2 F))
    (hX : ∀ x : FiniteAdelicGL2 F, ∃ d : Q.Dˣ, ∃ e ∈ C, x = Q.u d * e) {W W' : Set (FiniteAdeles₄ F)}
    (hW : W ∈ 𝓝 (upd w 0 1)) (hW' : W' ∈ 𝓝 (upd w 0 s)) :
    ∃ m ∈ W, ∃ n ∈ W', ∃ e ∈ C, e * (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m) * e⁻¹ ∈ H := by
  obtain ⟨x, t, ε, μ, h1, h2, hnc, h4, μ0, hte, hε, hμ⟩ := pick hA hS hE Q hw s hW hW'
  obtain ⟨B, hB⟩ := conj_Y hA Q x t ε μ h1 h2 hnc h4 μ0 hte
  obtain ⟨d₁, e, he, e0⟩ := hX B
  exact ⟨_, hε, _, hμ, e, he, fin_step Q v H hU hN hJ x h2 B _ _ hB d₁ e e0⟩
theorem T_eq (w : Pl F) (s : Fv F w) : LowerUnipotentMatrix₂ (upd w 0 s) * UpperUnipotent₂ (upd w 0 1) = localToFiniteAdelicGL2 w (LowerUnipotentMatrix₂ s * UpperUnipotent₂ 1) := finiteAdelicGL2_ext fun p => by
  rw [localComponent_lower_mul_upperUnipotent]
  by_cases e : p = w
  · subst e; rw [localComponent_localEmbedding_self₂]; simp [AutomorphicRepresentationsGL.ev_update_self]
  · rw [localComponent_localEmbedding_eq_one e]; simp [AutomorphicRepresentationsGL.ev_update_ne e, lowerUnipotent_zero, Nu_zero]
theorem lim_in {a b : FiniteAdeles₄ F} (C : Set (FiniteAdelicGL2 F)) (Cc : IsCompact C) (H : Subgroup (FiniteAdelicGL2 F)) (hc : IsClosed (H : Set (FiniteAdelicGL2 F)))
    (h : ∀ W ∈ 𝓝 a, ∀ W' ∈ 𝓝 b, ∃ m ∈ W, ∃ n ∈ W', ∃ e ∈ C, e * (LowerUnipotentMatrix₂ n * UpperUnipotent₂ m) * e⁻¹ ∈ H) :
    ∃ e ∈ C, e * (LowerUnipotentMatrix₂ b * UpperUnipotent₂ a) * e⁻¹ ∈ H := by
  have Pc := closed_conj C Cc _ hc
  suffices LowerUnipotentMatrix₂ b * UpperUnipotent₂ a ∈ closure {g | ∃ e ∈ C, e * g * e⁻¹ ∈ (H : Set (FiniteAdelicGL2 F))} by
    rw [Pc.closure_eq] at this
    exact this
  rw [mem_closure_iff_nhds]
  intro U hU'
  have fc : Continuous fun z : FiniteAdeles₄ F × FiniteAdeles₄ F => LowerUnipotentMatrix₂ z.2 * UpperUnipotent₂ z.1 :=
    (continuous_lowerUnipotent.comp continuous_snd).mul (Nu_cont.comp continuous_fst)
  obtain ⟨W, hW, W', hW', hWW⟩ := mem_nhds_prod_iff.1 (fc.continuousAt.preimage_mem_nhds (x := (a, b)) hU')
  obtain ⟨m, hm, n, hn, e, he, h⟩ := h W hW W' hW'
  have hz : ((m, n) : FiniteAdeles₄ F × FiniteAdeles₄ F) ∈ (fun z : FiniteAdeles₄ F × FiniteAdeles₄ F => LowerUnipotentMatrix₂ z.2 * UpperUnipotent₂ z.1) ⁻¹' U := hWW ⟨hm, hn⟩
  have hz' : LowerUnipotentMatrix₂ n * UpperUnipotent₂ m ∈ U := Set.mem_preimage.1 hz
  exact ⟨LowerUnipotentMatrix₂ n * UpperUnipotent₂ m, hz', e, he, h⟩
theorem approx (hA : Alg) (hC : Cls) (hS : AdditiveStrongApproximation) (hE : CMExtensionsEmbedInQuaternion) [IsTotallyReal F] (Q : Quat F) {v w : Pl F} (hw : w ≠ v)
    (H : Subgroup (FiniteAdelicGL2 F)) (hc : IsClosed (H : Set (FiniteAdelicGL2 F))) (hU : ∀ d : Q.Dˣ, Q.reducedNorm₂ d = 1 → Q.u d ∈ H)
    (hN : ∀ x : Q.Dˣ, ∀ g ∈ H, Q.u x * g * (Q.u x)⁻¹ ∈ H)
    (hJ : ∀ h : GLv (Fin 2) v, h.val.det = 1 → localToFiniteAdelicGL2 v h ∈ H) (s : Fv F w) :
    ∃ e : FiniteAdelicGL2 F, e * localToFiniteAdelicGL2 w (LowerUnipotentMatrix₂ s * UpperUnipotent₂ 1) * e⁻¹ ∈ H := by
  obtain ⟨X, hX⟩ := (hC F Q).1 (AutomorphicRepresentationsGL.Loc.Kf F (Fin 2)) LocalHarmonicAnalysis.NumberFieldFlath.Kf_open
  have hX' : ∀ x : FiniteAdelicGL2 F, ∃ d : Q.Dˣ, ∃ e ∈ (X : Set (FiniteAdelicGL2 F)) * (AutomorphicRepresentationsGL.Loc.Kf F (Fin 2) : Set (FiniteAdelicGL2 F)), x = Q.u d * e := fun x => by
    obtain ⟨γ, hγ, y₀, hy₀, k, hk, e0⟩ := hX x
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, Q.u d₁ = γ := hγ
    exact ⟨d₁, y₀ * k, Set.mul_mem_mul hy₀ hk, by rw [e0, hd₁, mul_assoc]⟩
  obtain ⟨e, -, h⟩ := lim_in _ (X.finite_toSet.isCompact.mul AutomorphicRepresentationsGL.Loc.Kf_compact) H hc
    fun W hW W' hW' => near hA hS hE Q hw H hU hN hJ s _ hX' hW hW'
  rw [T_eq] at h
  exact ⟨e, h⟩
end QuaternionJacquetLanglands.QuaternionStrongApproximation
namespace QuaternionJacquetLanglands
theorem sa : Alg → QuaternionWeakApproximation₂ → Cls → AdditiveStrongApproximation → CMExtensionsEmbedInQuaternion → NormOneStrongApproximation := fun hA hW hC hS hE F _ _ _ Q v K g hK hg => by
  obtain ⟨-, -, h3, h4, -, -⟩ := hA F Q
  have hm : ∀ a b : Q.D, Q.reducedNorm₂ (a * b) = Q.reducedNorm₂ a * Q.reducedNorm₂ b := fun a b => (h3 a b).1
  have h1 : Q.reducedNorm₂ 1 = 1 := by simpa using (h4 1).2
  let L := QuaternionStrongApproximation.LL Q v hm h1
  have hc : IsClosed (L.topologicalClosure : Set (FiniteAdelicGL2 F)) := L.isClosed_topologicalClosure
  have hLH : L ≤ L.topologicalClosure := L.le_topologicalClosure
  have hU : ∀ d : Q.Dˣ, Q.reducedNorm₂ d = 1 → Q.u d ∈ L.topologicalClosure := fun d a =>
    hLH ⟨d, 1, a, by simp, by simp⟩
  have hJ : ∀ h : AutomorphicComparison.GLv (Fin 2) v, h.val.det = 1 → localToFiniteAdelicGL2 v h ∈ L.topologicalClosure := fun h b =>
    hLH ⟨1, h, by simpa using h1, b, by simp⟩
  have hN : ∀ x : Q.Dˣ, ∀ g ∈ L.topologicalClosure, Q.u x * g * (Q.u x)⁻¹ ∈ L.topologicalClosure := fun x g hg =>
    map_mem_closure (f := fun g => Q.u x * g * (Q.u x)⁻¹) ((continuous_const.mul continuous_id).mul continuous_const) hg
      fun _ h => QuaternionStrongApproximation.conj_mem_LL Q v hm h1 x h
  have hloc : ∀ (w : AdelicSymplecticBasics.Pl F) (h : AutomorphicComparison.GLv (Fin 2) w), h.val.det = 1 → localToFiniteAdelicGL2 w h ∈ L.topologicalClosure := fun w h b => by
    by_cases e : w = v
    · subst e; exact hJ h b
    have hd : DenseRange fun d : Q.Dˣ => SimpleTraceFormula.cp w (Q.u d) := by
      have s0 : w ∈ ({w} : Finset (AdelicSymplecticBasics.Pl F)) := Finset.mem_singleton_self w
      exact (Function.surjective_eval (⟨w, s0⟩ : ({w} : Finset (AdelicSymplecticBasics.Pl F)))).denseRange.comp (hW F Q {w})
        (continuous_apply _)
    exact QuaternionStrongApproximation.sl_in hd _ hc hN (fun s _ => QuaternionStrongApproximation.approx hA hC hS hE Q e _ hc hU hN hJ s) h b
  have hg' := QuaternionStrongApproximation.all_in _ hc hloc g hg
  have hO : (fun x => g⁻¹ * x) ⁻¹' (K : Set (FiniteAdelicGL2 F)) ∈ nhds g :=
    (hK.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simpa using K.one_mem)
  obtain ⟨l, hl1, d, h, a, b, rfl⟩ := mem_closure_iff_nhds.1 hg' _ hO
  exact ⟨d, h, a, b, (g⁻¹ * (Q.u d * localToFiniteAdelicGL2 v h))⁻¹, inv_mem hl1, by group⟩
end QuaternionJacquetLanglands
end
end
