import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Chain

noncomputable section
namespace GeneralLinearForms.Arcs.OtherRowsComparison
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open scoped Classical ENNReal
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

section
variable {R : Type} [CommRing R]

def P (m : ℕ) (γ : GL (Fin r) R) : Prop := ∀ i l : Fin r, m ≤ i.1 → l ≤ i → γ i l = (1 : GL (Fin r) R) i l

lemma P.zero {m : ℕ} {γ : GL (Fin r) R} (h : P m γ) {i l : Fin r} (hi : m ≤ i.1) (hl : l < i) : γ.1 i l = 0 := by
  rw [h i l hi hl.le]; simp [hl.ne']

lemma P.entry {m : ℕ} {γ : GL (Fin r) R} (h : P m γ) (y : Above r → R) {i l : Fin r} (hi : m ≤ i.1 + 1) (hl : l ≤ i) :
    (upper y * γ).1 i l = γ.1 i l := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, upper_self, one_mul]
  · intro k _ e
    rcases lt_or_gt_of_ne e with e | e
    · rw [upper_of_lt _ e, zero_mul]
    · rw [h.zero (hi.trans e) (hl.trans_lt e), mul_zero]
  · simp

lemma P.upper {m : ℕ} {γ : GL (Fin r) R} (h : P m γ) (y : Above r → R) : P m (upper y * γ) := fun i l hi hl =>
  (h.entry y (hi.trans (Nat.le_succ _)) hl).trans (h i l hi hl)

lemma upper_iff {m : ℕ} {γ : GL (Fin r) R} (y : Above r → R) : P m (upper y * γ) ↔ P m γ :=
  ⟨fun h => by simpa [upper_unipotentInv] using h.upper (uinv y), fun h => h.upper y⟩

def top (J : Fin r) (t : Fin r → R) (l : Fin r) : R := if l < J then t l else 0
def col (J : Fin r) (t : Fin r → R) (p : Above r) : R := if p.1.2 = J then t p.1.1 else 0

lemma upper_col (J : Fin r) (t : Fin r → R) : (upper (col J t)).1 = 1 + vecMulVec (top J t) (Pi.single J 1) := by
  ext i l
  have : (upper (col J t)).1 i l = if h : i < l then col J t ⟨(i, l), h⟩ else if i = l then 1 else 0 := rfl
  rw [this]
  simp only [col, top, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply, Pi.single_apply]
  by_cases e : l = J
  · subst e
    by_cases h : i < l
    · simp [h, h.ne]
    · simp [h]
  · by_cases h : i < l
    · simp [h, h.ne, e]
    · simp [h, e]

lemma P.inv {J : Fin r} {γ : GL (Fin r) R} (h : P J.1 γ) : (∀ l < J, γ⁻¹.1 J l = 0) ∧ γ⁻¹.1 J J = 1 := by
  have b : γ.1.BlockTriangular fun i => max (i.1 + 1) J.1 := fun i l e => h.zero (by simp only at e; omega) (by rw [Fin.lt_def]; simp only at e; omega)
  let _ := γ.invertible
  have b' := blockTriangular_inv_of_blockTriangular b
  rw [← Matrix.coe_units_inv] at b'
  have z : ∀ l < J, γ⁻¹.1 J l = 0 := fun l e => b' (by rw [Fin.lt_def] at e; simp only; omega)
  refine ⟨z, ?_⟩
  have := congrFun (congrFun γ.inv_mul J) J
  rw [Matrix.mul_apply, Finset.sum_eq_single J, h J J le_rfl le_rfl] at this
  · simpa using this
  · intro k _ e
    rcases lt_or_gt_of_ne e with e | e
    · rw [z k e, zero_mul]
    · rw [h.zero e.le e, mul_zero]
  · simp

lemma P.conj {I J : Fin r} (e : I.1 + 1 = J.1) {γ : GL (Fin r) R} (h : P J.1 γ) (t : Fin r → R) :
    ∃ z, γ * RamanujanBound.Change.upper (col J t) = RamanujanBound.Change.upper z * γ ∧ simple z = top J (γ.1 I) ⬝ᵥ t := by
  obtain ⟨z, o⟩ := h.inv
  have c : ∀ i l, (γ * RamanujanBound.Change.upper (col J t) * γ⁻¹).1 i l = (if i = l then 1 else 0) + (γ.1 i ⬝ᵥ top J t) * γ⁻¹.1 J l := fun i l => by
    rw [Units.val_mul, Units.val_mul, upper_col, mul_add, add_mul, mul_one, γ.mul_inv, mul_vecMulVec, vecMulVec_mul, single_one_vecMul]
    rfl
  have d : ∀ i, J ≤ i → γ.1 i ⬝ᵥ top J t = 0 := fun i hi => Finset.sum_eq_zero fun l _ => by
    unfold top
    split_ifs with m
    · rw [h.zero hi (m.trans_le hi), zero_mul]
    · rw [mul_zero]
  have f : ∀ i l, J ≤ i ∨ l < J → (γ.1 i ⬝ᵥ top J t) * γ⁻¹.1 J l = 0 := fun i l m =>
    m.elim (fun m => by rw [d i m, zero_mul]) fun m => by rw [z l m, mul_zero]
  refine ⟨entries (γ * RamanujanBound.Change.upper (col J t) * γ⁻¹).1, ?_, ?_⟩
  · rw [upper_entries, inv_mul_cancel_right]
    · intro i l m
      rw [c, ite_eq_right m.ne', f i l ((le_or_gt J i).imp_right m.trans), add_zero]
    · intro i
      rw [c, ite_eq_left rfl, f i i (le_or_gt J i), add_zero]
  · have lt : I < J := by rw [Fin.lt_def]; omega
    rw [simple, Finset.sum_eq_single ⟨(I, J), lt⟩]
    · rw [entries, c, ite_eq_right lt.ne, o, zero_add, mul_one]
      exact Finset.sum_congr rfl fun l _ => by simp [top]
    · rintro ⟨⟨i, l⟩, m⟩ s ne
      have s := (Finset.mem_filter.1 s).2
      rw [entries, c, ite_eq_right m.ne, f, add_zero]
      by_contra! u
      simp only [Fin.lt_def, Fin.le_def] at u s
      exact ne (Subtype.ext (Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))))
    · intro u
      exact (u (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)).elim

lemma P_iff {I J : Fin r} (e : I.1 + 1 = J.1) {γ : GL (Fin r) R} : P I.1 γ ↔ P J.1 γ ∧ top J (γ.1 I) = top J ((1 : GL (Fin r) R).1 I) := by
  refine ⟨fun h => ⟨fun i l hi => h i l (by omega), funext fun l => ite_congr rfl (fun m => h I l le_rfl ?_) fun _ => rfl⟩, fun ⟨h, u⟩ i l hi hl => ?_⟩
  · rw [Fin.lt_def] at m; rw [Fin.le_def]; omega
  · rcases hi.eq_or_lt with m | m
    · obtain rfl : I = i := Fin.ext m
      have : l < J := by rw [Fin.lt_def]; rw [Fin.le_def] at hl; omega
      simpa only [top, ite_eq_left this] using congrFun u l
    · exact h i l (by omega) hl

lemma tsum_zero_of {f : GL (Fin r) R → ℂ} (s : Summable f) (h : ∀ γ, ∑' y, f (upper y * γ) = 0) : ∑' γ, f γ = 0 := by
  rw [← (s.hasSum.tsum_fiberwise fun γ => Set.range fun y => upper y * γ).tsum_eq]
  refine (tsum_congr fun S => ?_).trans tsum_zero
  rcases ((fun γ : GL (Fin r) R => Set.range fun y => upper y * γ) ⁻¹' {S}).eq_empty_or_nonempty with e | ⟨γ, rfl⟩
  · rw [e]; simp
  · have : (fun γ : GL (Fin r) R => Set.range fun y => upper y * γ) ⁻¹' {Set.range fun y => upper y * γ} = Set.range fun y => upper y * γ := by
      ext δ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun u => u ▸ ⟨0, by simp [upper_zero]⟩, ?_⟩
      rintro ⟨y, rfl⟩
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨umul z y, by simp [upper_unipotentMul, mul_assoc]⟩
      · rintro ⟨z, rfl⟩
        exact ⟨umul z (uinv y), by simp [upper_unipotentMul, upper_unipotentInv, mul_assoc]⟩
    rw [this, tsum_range f fun y z u => upper_injective (mul_right_cancel u), h]
end

open TwistedChainBound RecursiveChain

lemma P.global {m : ℕ} {γ : GL (Fin r) E} (h : P m γ) : P m (global γ) := fun i l hi hl => by
  rw [← map_one RamanujanBound.Cusp.global]
  exact congrArg (algebraMap E _) (h i l hi hl)

lemma top_global (I J : Fin r) (γ : GL (Fin r) E) : top J ((global γ).1 I) = rat (top J (γ.1 I)) := by
  funext l
  show _ = algebraMap E _ (top J (γ.1 I) l)
  unfold top
  split_ifs
  · rfl
  · rw [map_zero]

lemma cont_col (J : Fin r) : Continuous fun t : Fin r → Adele E => upper (col J t) :=
  continuous_upper.comp (continuous_pi fun p => by unfold col; split_ifs <;> fun_prop)

variable {D : Data E n} {a : ℕ → Place E → ℂ} {I J : Fin (n + 1)}

lemma summable_of_support_subset {F : GA r E → ℂ} (N : Nice F) (g : GA r E) {T : GL (Fin r) E → ℂ} (h : ∀ γ, F (global γ * g) = 0 → T γ = 0) : Summable T := by
  obtain ⟨s, hs⟩ := N.finite (isCompact_singleton (x := g))
  exact summable_of_ne_finset_zero (s := s) fun γ m => h γ (hs g rfl γ m)

lemma rows_col (N : Nice (D.chain a (n + 1))) (u : ∀ y g, D.rows a 0 (upper y * g) = adeleClassCharacter 1 (simple y) * D.rows a 0 g)
    (e : I.1 + 1 = J.1) (t : Fin (n + 1) → Adele E) (g : GA (n + 1) E) : D.rows a J.1 (upper (col J t) * g) =
      ∑' γ, if P J.1 γ then D.chain a (n + 1) (global γ * g) * psi (rat (top J (γ.1 I)) ⬝ᵥ t) else 0 := by
  have s1 : Summable fun γ => if P J.1 γ then D.chain a (n + 1) (global γ * (upper (col J t) * g)) else 0 :=
    summable_of_support_subset N _ fun γ m => by rw [m, ite_self]
  have s2 : Summable fun γ => if P J.1 γ then D.chain a (n + 1) (global γ * g) * psi (rat (top J (γ.1 I)) ⬝ᵥ t) else 0 :=
    summable_of_support_subset N g fun γ m => by rw [m, zero_mul, ite_self]
  have : D.rows a J.1 (upper (col J t) * g) = ∑' γ, if P J.1 γ then D.chain a (n + 1) (global γ * (upper (col J t) * g)) else 0 :=
    tsum_congr fun γ => if_congr Iff.rfl rfl rfl
  rw [this, ← sub_eq_zero, ← s1.tsum_sub s2]
  refine tsum_zero_of (s1.sub s2) fun γ => ?_
  have inj : Function.Injective fun y => upper y * γ := fun y z u => upper_injective (mul_right_cancel u)
  refine ((s1.comp_injective inj).tsum_sub (s2.comp_injective inj)).trans (sub_eq_zero.2 ?_)
  simp only [Function.comp, upper_iff]
  by_cases h : P J.1 γ
  · have v : ∀ y, top J ((upper y * γ).1 I) = top J (γ.1 I) := fun y => funext fun l =>
      ite_congr rfl (fun m => h.entry y e.ge (by rw [Fin.lt_def] at m; rw [Fin.le_def]; omega)) fun _ => rfl
    obtain ⟨z, z1, z2⟩ := h.global.conj e t
    have := u z (global γ * g)
    rw [← mul_assoc, ← z1, z2, top_global, adeleClassCharacter_apply, map_one, one_mul, rows_zero, rows_zero, W, W, mul_comm, ← tsum_mul_right] at this
    simpa only [ite_eq_left h, v, map_mul, mul_assoc] using this
  · simp only [ite_eq_right h]

lemma rows_eq (N : Nice (D.chain a (n + 1))) (u : ∀ y g, D.rows a 0 (upper y * g) = adeleClassCharacter 1 (simple y) * D.rows a 0 g)
    (e : I.1 + 1 = J.1) (g : GA (n + 1) E) : D.rows a I.1 g =
      ∫ t, D.rows a J.1 (upper (col J t) * g) * psi (-(rat (top J ((1 : GL (Fin (n + 1)) E).1 I)) ⬝ᵥ t)) ∂cell E (Fin (n + 1)) := by
  obtain ⟨s, hs⟩ := N.finite (isCompact_singleton (x := g))
  have h := hs g rfl
  have : ∀ t : Fin (n + 1) → Adele E, D.rows a J.1 (upper (col J t) * g) =
      ∑ γ ∈ s, (if P J.1 γ then D.chain a (n + 1) (global γ * g) else 0) * psi (rat (top J (γ.1 I)) ⬝ᵥ t) := fun t => by
    rw [rows_col N u e, tsum_eq_sum (s := s) fun γ hγ => by simp [h γ hγ]]
    simp only [ite_mul, zero_mul]
  simp only [this, Finset.sum_mul, mul_assoc]
  rw [Data.rows, tsum_eq_sum (s := s) fun γ hγ => by simp [h γ hγ], integral_finsetSum _ fun γ _ => integrable_cell (by fun_prop)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [integral_const_mul, integral_cell_psi, mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr ((P_iff e).trans and_comm) rfl rfl

theorem main (hc : St_chain E) : St_rows E := by
  intro n D a v ha j hj h Ω hs hΩ ε hε
  obtain ⟨N, -, c, u⟩ := hc n D a ha
  let J : Fin (n + 1) := ⟨j + 1, by omega⟩
  obtain ⟨M, -, hM⟩ := exists_domain_subset E
  let K : Set (Fin (n + 1) → Adele E) := Set.univ.pi fun _ => cube E M
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_cube
  let Ω' := (fun p : (Fin (n + 1) → Adele E) × GA (n + 1) E => upper (col J p.1) * p.2) '' K ×ˢ Ω
  have cm : Continuous fun p : (Fin (n + 1) → Adele E) × GA (n + 1) E => upper (col J p.1) * p.2 :=
    ((cont_col J).comp continuous_fst).mul continuous_snd
  have c' : IsCompact Ω' := (hK.prod hΩ).image cm
  have s' : Ω' ⊆ boundedDeterminantSet₂ (n + 1) E (1 / 2) := by
    rintro _ ⟨p, m, rfl⟩
    rw [mem_boundedDeterminantSet_iff, detPos_mul, detPos_upper, zero_add]
    exact mem_boundedDeterminantSet_iff.1 (hs m.2)
  have pr : IsProbabilityMeasure (cell E (Fin (n + 1))) := by unfold cell; infer_instance
  filter_upwards [h Ω' s' c' ε hε] with k hk
  set z : GA (n + 1) E := deep v k
  calc _ ≤ ∫⁻ g in Ω, ∫⁻ t, ‖D.rows a (j + 1) (z * (upper (col J t) * g))‖ₑ ∂cell E (Fin (n + 1)) ∂.haar := by
        refine lintegral_mono fun g => ?_
        rw [rows_eq (I := ⟨j, by omega⟩) (J := J) (N _) u rfl]
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => le_of_eq ?_)
        rw [enorm_mul, ← ofReal_norm (_ : Circle).1, Circle.norm_coe, ENNReal.ofReal_one, mul_one, ← mul_assoc, ← mul_assoc,
          show z * upper (col J t) = upper (col J t) * z from Spectrum.commute_centre _ _]
    _ ≤ ∫⁻ _, .ofReal (ε ^ k) ∂cell E (Fin (n + 1)) := by
        rw [lintegral_lintegral_swap ((c _).comp (continuous_const.mul (cm.comp continuous_swap))).enorm.measurable.aemeasurable]
        refine lintegral_mono_ae ?_
        rw [cell_eq]
        filter_upwards [ae_restrict_mem (.univ_pi fun _ => measurableSet_domain)] with t ht
        refine le_trans ?_ hk
        rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_indicator c'.measurableSet,
          ← lintegral_mul_left_eq_self (Ω'.indicator _) (upper (col J t))]
        refine lintegral_mono fun g => Set.indicator_apply_le' (fun m => ?_) fun _ => bot_le
        rw [Set.indicator_of_mem (show _ ∈ Ω' from ⟨(t, g), ⟨fun i m => hM (ht i m), m⟩, rfl⟩)]
    _ = _ := by simp

end GeneralLinearForms.Arcs.OtherRowsComparison

theorem GeneralLinearForms.Arcs.s_rows {E : Type} [Field E] [NumberField E] (hc : GeneralLinearForms.Arcs.St_chain E) : GeneralLinearForms.Arcs.St_rows E := OtherRowsComparison.main hc
