import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedFrobenius
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius 
namespace PadicSections.G.ContinuousCharacters
variable {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {r : ℕ}
variable (l) in
def Fr (x : Fin r → D) : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ y : Fin r → P, ∃! f : D →* P, IsOpen (f.ker : Set D) ∧ ∀ i, f (x i) = y i
def red (n : ℕ) : Multiplicative ℤ_[l] →* Multiplicative (ZMod (l ^ n)) := AddMonoidHom.toMultiplicative (PadicInt.toZModPow n).toAddMonoidHom
theorem red_eq_one {n : ℕ} {z : Multiplicative ℤ_[l]} : red n z = 1 ↔ ‖z.toAdd‖ ≤ (l : ℝ) ^ (-n : ℤ) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]; rfl
theorem pg (n : ℕ) : IsPGroup l (Multiplicative (ZMod (l ^ n))) := IsPGroup.of_card (n := n) (by simp)
omit [IsTopologicalGroup D] in
theorem open_red {χ : D →* Multiplicative ℤ_[l]} (h : Continuous χ) (n : ℕ) : IsOpen (((red n).comp χ).ker : Set D) := by
  have : (((red n).comp χ).ker : Set D) = (fun g => (χ g).toAdd) ⁻¹' Metric.closedBall 0 ((l : ℝ) ^ (-n : ℤ)) := by
    ext g; simp [red_eq_one]
  rw [this]
  refine (IsUltrametricDist.isOpen_closedBall _ ?_).preimage (continuous_toAdd.comp h)
  exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
omit [IsTopologicalGroup D] in
theorem chi_ext {x : Fin r → D} (hx : Fr l x) {χ χ' : D →* Multiplicative ℤ_[l]} (h : Continuous χ) (h' : Continuous χ')
    (e : ∀ i, χ (x i) = χ' (x i)) : χ = χ' := by
  ext g
  apply PadicInt.ext_of_toZModPow.1
  intro n
  have := (hx _ (pg n) fun i => red n (χ' (x i))).unique ⟨open_red h n, fun i => by simp [e]⟩ ⟨open_red h' n, fun i => rfl⟩
  exact DFunLike.congr_fun this g
theorem chi_ex {x : Fin r → D} (hx : Fr l x) (y : Fin r → ℤ_[l]) :
    ∃ χ : D →* Multiplicative ℤ_[l], Continuous χ ∧ ∀ i, (χ (x i)).toAdd = y i := by
  choose f hf hu using fun n => hx _ (pg n) fun i => red n (Multiplicative.ofAdd (y i))
  have hc : ∀ n g, ((f (n + 1) g).toAdd.cast : ZMod (l ^ n)) = (f n g).toAdd := by
    intro n g
    let p : Multiplicative (ZMod (l ^ (n + 1))) →* Multiplicative (ZMod (l ^ n)) :=
      AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow l n.le_succ) (ZMod (l ^ n))).toAddMonoidHom
    have := hu n (p.comp (f (n + 1))) ⟨Subgroup.isOpen_mono (fun g hg => by
      rw [MonoidHom.mem_ker] at *; simp [hg]) (hf (n + 1)).1, fun i => by
        rw [MonoidHom.comp_apply, (hf _).2]
        exact PadicInt.cast_toZModPow n (n + 1) n.le_succ (y i)⟩
    exact DFunLike.congr_fun this g
  have hz : ∀ g, ∃ z : ℤ_[l], ∀ n, PadicInt.toZModPow n z = (f n g).toAdd := by
    intro g
    have hd : ∀ n, (l : ℤ) ^ n ∣ ((f (n + 1) g).toAdd.val : ℤ) - ((f n g).toAdd.val : ℤ) := by
      intro n
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hc]
    exact ⟨_, fun n => by rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => ((f n g).toAdd.val : ℤ)) l hd n]; simp⟩
  choose z hz using hz
  let χ : D →* Multiplicative ℤ_[l] := MonoidHom.mk' (fun g => Multiplicative.ofAdd (z g)) fun a b => by
    rw [← ofAdd_add]; congr 1
    exact PadicInt.ext_of_toZModPow.1 fun n => by simp [hz]
  refine ⟨χ, continuous_of_continuousAt_one χ ?_, fun i => PadicInt.ext_of_toZModPow.1 fun n => ?_⟩
  · have h1 : z 1 = 0 := χ.map_one
    refine continuous_ofAdd.continuousAt.comp (f := z) ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
    filter_upwards [(hf n).1.mem_nhds (one_mem _)] with g hg
    rw [h1, dist_zero_right]
    refine lt_of_le_of_lt ((red_eq_one (z := Multiplicative.ofAdd (z g))).1 ?_) hn
    exact (hz g n).trans hg
  · exact (hz _ n).trans ((hf n).2 i)
theorem chi_fix {x : Fin r → D} (hx : Fr l x) (c : D →* D) (hc : Continuous c)
    (h : ∀ χ : D →* Multiplicative ℤ_[l], Continuous χ → χ.comp c = χ → χ = 1) :
    ∃ e : ℕ, ∀ k, ∃ χ : D →* Multiplicative ℤ_[l], Continuous χ ∧
      ∀ j, (χ (c (x j))).toAdd - (χ (x j)).toAdd = if j = k then (l : ℤ_[l]) ^ e else 0 := by
  choose χ χc χx using fun k => chi_ex hx (Pi.single k 1)
  let A : Matrix (Fin r) (Fin r) ℤ_[l] := Matrix.of fun k j => (χ k (c (x j))).toAdd - (χ k (x j)).toAdd
  let X : (Fin r → ℤ_[l]) → D →* Multiplicative ℤ_[l] := fun s =>
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (∑ k, s k * (χ k g).toAdd)) fun a b => by
      rw [← ofAdd_add, ← Finset.sum_add_distrib]; simp only [map_mul, toAdd_mul, mul_add]
  have X0 : ∀ s g, (X s g).toAdd = ∑ k, s k * (χ k g).toAdd := fun _ _ => rfl
  have Xc : ∀ s, Continuous (X s) := fun s =>
    continuous_ofAdd.comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_toAdd.comp (χc k)))
  have XA : ∀ s j, (X s (c (x j))).toAdd - (X s (x j)).toAdd = Matrix.vecMul s A j := by
    intro s j
    rw [X0, X0, ← Finset.sum_sub_distrib]
    simp only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, mul_sub]
  have hd : A.det ≠ 0 := by
    intro e
    obtain ⟨s, hs, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
    have := h (X s) (Xc s) (chi_ext hx ((Xc s).comp hc) (Xc s) fun j => by
      have := XA s j
      rw [e, Pi.zero_apply, sub_eq_zero] at this
      exact this)
    apply hs
    ext j
    have h2 := X0 s (x j)
    rw [this] at h2
    simpa [χx, Pi.single_apply] using h2.symm
  refine ⟨A.det.valuation, fun k => ⟨X (((PadicInt.unitCoeff hd)⁻¹).1 • A.adjugate k), Xc _, fun j => ?_⟩⟩
  have h1 : Matrix.vecMul (A.adjugate k) A j = (A.adjugate * A) k j := rfl
  rw [XA, Matrix.smul_vecMul, Pi.smul_apply, h1, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases e : j = k
  · rw [if_pos e, if_pos e.symm, smul_eq_mul, smul_eq_mul, mul_one, Units.inv_mul_eq_iff_eq_mul]
    exact PadicInt.unitCoeff_spec hd
  · rw [if_neg e, if_neg (Ne.symm e)]; simp
end PadicSections.G.ContinuousCharacters
