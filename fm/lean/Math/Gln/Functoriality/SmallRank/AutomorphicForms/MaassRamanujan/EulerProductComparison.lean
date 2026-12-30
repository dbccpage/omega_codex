import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.NonsplitPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.RamanujanFromBaseChange
section
open Filter Topology
noncomputable section
namespace AutomorphicTensorProduct
def Ep (a b x : ℂ) : ℂ := (1 - a * a⁻¹ * x) * (1 - a * b⁻¹ * x) * ((1 - b * a⁻¹ * x) * (1 - b * b⁻¹ * x))
theorem norm_Ep_le_one_sub_pow_four {a b : ℂ} {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : (starRingEnd ℂ) a = b⁻¹)
    (h1 : ‖a‖ ^ 2 * x < 1) (h2 : ‖a⁻¹‖ ^ 2 * x < 1) : 0 < ‖Ep a b x‖ ∧ ‖Ep a b x‖ ≤ (1 - x) ^ 4 := by
  set R : ℝ := ‖a‖ ^ 2 with hR
  have R0 : 0 < R := by have := norm_pos_iff.2 ha; positivity
  have e1 : a * b⁻¹ = (R : ℂ) := by
    rw [← hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e2 : b * a⁻¹ = ((R⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, ← e1, mul_inv, inv_inv, mul_comm]
  have e3 : Ep a b x = (((1 - x) ^ 2 * ((1 - R * x) * (1 - R⁻¹ * x)) : ℝ) : ℂ) := by
    rw [Ep, e1, e2, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    push_cast; ring
  have p1 : 0 < 1 - R * x := by linarith
  have p2 : 0 < 1 - R⁻¹ * x := by
    rw [norm_inv, inv_pow] at h2; linarith
  have p3 : 0 < 1 - x := by linarith
  have pos : 0 < (1 - x) ^ 2 * ((1 - R * x) * (1 - R⁻¹ * x)) := by positivity
  rw [e3, Complex.norm_real, Real.norm_of_nonneg pos.le]
  refine ⟨pos, ?_⟩
  have am : 2 ≤ R + R⁻¹ := by
    have : R + R⁻¹ - 2 = (R - 1) ^ 2 / R := by field_simp; ring
    have h0 : 0 ≤ (R - 1) ^ 2 / R := by positivity
    linarith
  have m : R * R⁻¹ = 1 := mul_inv_cancel₀ R0.ne'
  have : (1 - R * x) * (1 - R⁻¹ * x) ≤ (1 - x) ^ 2 := by
    have : (1 - R * x) * (1 - R⁻¹ * x) = 1 - (R + R⁻¹) * x + (R * R⁻¹) * x ^ 2 := by ring
    rw [this, m]; nlinarith
  calc _ ≤ (1 - x) ^ 2 * (1 - x) ^ 2 := by gcongr
    _ = _ := by ring
theorem norm_Ep_le_one_of_norm_eq_one {a b : ℂ} {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    0 < ‖Ep a b x‖ ∧ ‖Ep a b x‖ ≤ 1 := by
  have a0 : a ≠ 0 := norm_pos_iff.1 (by rw [ha]; exact one_pos)
  have b0 : b ≠ 0 := norm_pos_iff.1 (by rw [hb]; exact one_pos)
  have n1 : ‖a * b⁻¹ * x‖ = x := by simp [ha, hb, abs_of_pos x0]
  have n2 : ‖b * a⁻¹ * x‖ = x := by simp [ha, hb, abs_of_pos x0]
  have l1 : ‖1 - a * b⁻¹ * (x : ℂ)‖ ≤ 1 + x := (norm_sub_le _ _).trans (by rw [n1]; simp)
  have l2 : ‖1 - b * a⁻¹ * (x : ℂ)‖ ≤ 1 + x := (norm_sub_le _ _).trans (by rw [n2]; simp)
  have g1 : 0 < ‖1 - a * b⁻¹ * (x : ℂ)‖ := norm_pos_iff.2 fun e => by
    have : a * b⁻¹ * (x : ℂ) = 1 := (sub_eq_zero.1 e).symm
    rw [this] at n1; simp at n1; linarith
  have g2 : 0 < ‖1 - b * a⁻¹ * (x : ℂ)‖ := norm_pos_iff.2 fun e => by
    have : b * a⁻¹ * (x : ℂ) = 1 := (sub_eq_zero.1 e).symm
    rw [this] at n2; simp at n2; linarith
  have e : ‖Ep a b x‖ = (1 - x) ^ 2 * (‖1 - a * b⁻¹ * (x : ℂ)‖ * ‖1 - b * a⁻¹ * (x : ℂ)‖) := by
    have e1 : ‖1 - (x : ℂ)‖ = 1 - x := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [Ep, mul_inv_cancel₀ a0, mul_inv_cancel₀ b0, one_mul]
    simp only [norm_mul, e1]; ring
  have p3 : 0 < 1 - x := by linarith
  rw [e]
  refine ⟨by positivity, ?_⟩
  calc _ ≤ (1 - x) ^ 2 * ((1 + x) * (1 + x)) := by gcongr
    _ = (1 - x ^ 2) ^ 2 := by ring
    _ ≤ 1 := by
      have : 0 ≤ 1 - x ^ 2 := by nlinarith
      have : 1 - x ^ 2 ≤ 1 := by nlinarith
      nlinarith
theorem pair_cases {p q r s : ℂ} (h : ({p, q} : Multiset ℂ) = {r, s}) : (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have m : p ∈ ({r, s} : Multiset ℂ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with m | m
  · left
    subst m
    exact ⟨rfl, by simpa using (Multiset.cons_inj_right _).1 h⟩
  · right
    subst m
    rw [Multiset.pair_comm r p] at h
    exact ⟨rfl, by simpa using (Multiset.cons_inj_right _).1 h⟩
theorem norm_Ep_dichotomy {a b : ℂ} {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ({(starRingEnd ℂ) a, (starRingEnd ℂ) b} : Multiset ℂ) = {a⁻¹, b⁻¹})
    (h1 : ‖a‖ ^ 2 * x < 1) (h2 : ‖a⁻¹‖ ^ 2 * x < 1) :
    0 < ‖Ep a b x‖ ∧ ‖Ep a b x‖ ≤ 1 ∧ (‖a‖ ≠ 1 ∨ ‖b‖ ≠ 1 → ‖Ep a b x‖ ≤ (1 - x) ^ 4) := by
  have p3 : 0 ≤ 1 - x := by linarith
  have le1 : (1 - x) ^ 4 ≤ 1 := pow_le_one₀ p3 (by linarith)
  have norm1 : ∀ c : ℂ, c ≠ 0 → (starRingEnd ℂ) c = c⁻¹ → ‖c‖ = 1 := fun c c0 e => by
    have : ‖c‖⁻¹ = ‖c‖ := by rw [← norm_inv, ← e, Complex.norm_conj]
    have n0 : 0 < ‖c‖ := norm_pos_iff.2 c0
    have m : ‖c‖ * ‖c‖ = 1 := by
      nth_rewrite 1 [← this]; exact inv_mul_cancel₀ n0.ne'
    nlinarith
  have dich : ((starRingEnd ℂ) a = a⁻¹ ∧ (starRingEnd ℂ) b = b⁻¹) ∨ (starRingEnd ℂ) a = b⁻¹ := by
    have m : (starRingEnd ℂ) a ∈ ({a⁻¹, b⁻¹} : Multiset ℂ) := by rw [← hc]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with m | m
    · left
      refine ⟨m, ?_⟩
      rw [m] at hc
      simpa using (Multiset.cons_inj_right _).1 hc
    · exact Or.inr m
  rcases dich with ⟨e1, e2⟩ | e
  · have n1 := norm1 a ha e1
    have n2 := norm1 b hb e2
    obtain ⟨p, q⟩ := norm_Ep_le_one_of_norm_eq_one x0 x1 n1 n2
    exact ⟨p, q, fun h => by rcases h with h | h <;> exact absurd (by assumption) h⟩
  · obtain ⟨p, q⟩ := norm_Ep_le_one_sub_pow_four x0 x1 ha hb e h1 h2
    exact ⟨p, q.trans le1, fun _ => q⟩
theorem prod_cmp {ι : Type} (z e : ι → ℂ) (Z L : ℂ) (c : ι → ℝ) (C : ℝ) (hz : HasProd z Z) (he : HasProd e L)
    (hC : ∀ F : Finset ι, ∏ i ∈ F, c i ≤ C) (h : ∀ i, ‖z i‖ ^ 4 ≤ c i * ‖e i‖) : ‖Z‖ ^ 4 ≤ C * ‖L‖ := by
  have t1 : Tendsto (fun F : Finset ι => ‖∏ i ∈ F, z i‖ ^ 4) atTop (𝓝 (‖Z‖ ^ 4)) :=
    ((continuous_norm.tendsto Z).comp hz).pow 4
  have t2 : Tendsto (fun F : Finset ι => C * ‖∏ i ∈ F, e i‖) atTop (𝓝 (C * ‖L‖)) :=
    ((continuous_norm.tendsto L).comp he).const_mul C
  refine le_of_tendsto_of_tendsto' t1 t2 fun F => ?_
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  calc _ ≤ ∏ i ∈ F, (c i * ‖e i‖) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h i
    _ = (∏ i ∈ F, c i) * ∏ i ∈ F, ‖e i‖ := Finset.prod_mul_distrib
    _ ≤ _ := by gcongr; exact hC F
theorem inv_le_exp {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h := Real.add_one_le_exp (2 * x)
  have p : 0 < 1 - x := by linarith
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ p]
  nlinarith
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem ms2 (α : Fin 2 → ℂ) : ms α = {α 0, α 1} := by
  simp [ms, Fin.univ_val_map, List.ofFn_succ]; rfl
theorem ms1 (α : Fin 1 → ℂ) : ms α = {α 0} := by
  simp [ms]
theorem eul_eq {α β : Fin 2 → ℂ} (h : ms β = (ms α).map (·⁻¹)) (x : ℂ) : RankinSelbergTheory.eul α β x = Ep (α 0) (α 1) x := by
  rw [ms2, ms2] at h
  have h' : ({β 0, β 1} : Multiset ℂ) = {(α 0)⁻¹, (α 1)⁻¹} := by simpa using h
  rcases pair_cases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
  · simp only [RankinSelbergTheory.eul, Fin.prod_univ_two, Ep, e1, e2]; try ring
theorem qx (v : Pl k) {s : ℝ} (hs : 1 < s) : ∃ x : ℝ, ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-(s : ℂ)) = (x : ℂ) ∧ 0 < x ∧ x * SymplecticTransfer.qv v < 1 := by
  have q1 := one_lt_q v
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  refine ⟨(SymplecticTransfer.qv v : ℝ) ^ (-s), ?_, by positivity, ?_⟩
  · rw [Complex.ofReal_cpow q0.le]; push_cast; rfl
  · have : (SymplecticTransfer.qv v : ℝ) ^ (-s) * SymplecticTransfer.qv v = (SymplecticTransfer.qv v : ℝ) ^ (-s + 1) := by rw [Real.rpow_add_one q0.ne']
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg q1 (by linarith)
theorem loc_fac (E : BaseChangeAndInduction.LocalExponentBounds) {π : Cusp k (Fin 2)} (u : π.Unitary) {v : Pl k} {α β : Fin 2 → ℂ} (hα : HeckeM (π.loc v) α)
    (hβ : ms β = (ms α).map (·⁻¹)) {x : ℝ} (x0 : 0 < x) (xq : x * SymplecticTransfer.qv v < 1) :
    0 < ‖RankinSelbergTheory.eul α β x‖ ∧ ‖RankinSelbergTheory.eul α β x‖ ≤ 1 ∧ ((∃ a ∈ sat (π.loc v), ‖a‖ ≠ 1) → ‖RankinSelbergTheory.eul α β x‖ ≤ (1 - x) ^ 4) := by
  obtain ⟨b, st⟩ := (E k 2 π v two_pos u).1 hα.1
  rw [sat_of_hecke hα] at b st
  have q1 := one_lt_q v
  have x1 : x < 1 := by nlinarith
  have m0 : α 0 ∈ ms α := by rw [ms2]; simp
  have hc : ({(starRingEnd ℂ) (α 0), (starRingEnd ℂ) (α 1)} : Multiset ℂ) = {(α 0)⁻¹, (α 1)⁻¹} := by
    rw [ms2] at st; simpa using st
  have l1 : ∀ t : ℝ, t < SymplecticTransfer.qv v → 0 ≤ t → t * x < 1 := fun t h h0 => by nlinarith
  obtain ⟨p1, p2, p3⟩ := norm_Ep_dichotomy x0 x1 (RankinSelbergTheory.hecke_ne hα 0) (RankinSelbergTheory.hecke_ne hα 1) hc (l1 _ (b _ m0).1 (by positivity))
    (l1 _ (b _ m0).2 (by positivity))
  rw [eul_eq hβ]
  refine ⟨p1, p2, fun ⟨a, ha, hn⟩ => p3 ?_⟩
  rw [sat_of_hecke hα, ms2] at ha
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Or.inl hn
  · exact Or.inr hn
theorem one_hecke (G : BaseChangeAndInduction.Glob) [Fact CharCusp] (v : Pl k) : HeckeM ((Hecke.one k).cusp.loc v) fun _ => 1 := by
  obtain ⟨s, e⟩ := one_sat G v
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := G k 1 (Hecke.one k).cusp v one_pos
  obtain ⟨α, hα, ea⟩ := (hs s).1
  rw [e, ms1] at ea
  have : α = fun _ => 1 := funext fun i => by
    rw [Subsingleton.elim i 0]; exact (Multiset.singleton_inj.1 ea).symm
  exact this ▸ hα
theorem prod_exp {ι : Type} (d : ι → ℝ) {T : ℝ} (hT : ∀ F : Finset ι, ∑ i ∈ F, d i ≤ T) (F : Finset ι) :
    ∏ i ∈ F, Real.exp (8 * d i) ≤ Real.exp (8 * T) := by
  rw [← Real.exp_sum, ← Finset.mul_sum]
  exact Real.exp_le_exp.2 (by linarith [hT F])
theorem existsTemperedSplitPlace_of_inputs [Fact CharCusp] (I : In) (F : Fl) : ExistsTemperedSplitPlace := by
  intro k _ _ π bad u
  by_contra hcon
  have hcon' : ∀ w ∉ bad, Split w → (π.loc w).Sph → (π.loc (cv w)).Sph → ∃ α ∈ sat (π.loc w), ‖α‖ ≠ 1 := fun w h1 h2 h3 h4 => by
    by_contra c
    push Not at c
    exact hcon ⟨w, h1, h2, h3, h4, c⟩
  have cc : ∀ v : Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  obtain ⟨D, d, sd, d0, hd⟩ := exists_summable_majorant_nonsplit (k := k)
  have f1 : {v : Pl k | ¬ (π.loc v).Sph}.Finite := BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π
  let B := f1.toFinset
  let S : Finset (Pl k) := bad ∪ D ∪ B ∪ B.image cv
  have a1 : ∀ v ∉ S, v ∉ bad ∧ v ∉ D ∧ (π.loc v).Sph ∧ (π.loc (cv v)).Sph := fun v hv => by
    simp only [S, Finset.mem_union, not_or] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
    refine ⟨h1, h2, ?_, ?_⟩
    · by_contra c; exact h3 (f1.mem_toFinset.2 c)
    · by_contra c; exact h4 (Finset.mem_image.2 ⟨cv v, f1.mem_toFinset.2 c, cc v⟩)
  have ex : ∀ v, ∃ p : (Fin 2 → ℂ) × (Fin 2 → ℂ), v ∉ S → HeckeM (π.loc v) p.1 ∧ HeckeM (π.dual.loc v) p.2 ∧
      ms p.2 = (ms p.1).map (·⁻¹) := fun v => by
    by_cases h : v ∈ S
    · exact ⟨0, fun c => absurd h c⟩
    · have s := (a1 v h).2.2.1
      obtain ⟨s', e⟩ := sat_dual I.glob I.exp two_pos u s
      obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := I.glob k 2 π v two_pos
      obtain ⟨-, -, -, -, -, -, -, -, -, hs', -, -, -⟩ := I.glob k 2 π.dual v two_pos
      obtain ⟨α, hα, ea⟩ := (hs s).1
      obtain ⟨β, hβ, eb⟩ := (hs' s').1
      exact ⟨(α, β), fun _ => ⟨hα, hβ, by rw [← eb, e, ea]⟩⟩
  choose p hp using ex
  obtain ⟨f, L, df, -, hL, -, hf⟩ := (I.part k 2 2 π π.dual S (fun v => (p v).1) (fun v => (p v).2) two_pos two_pos u u.dual
    (fun v hv => (hp v hv).1) (fun v hv => (hp v hv).2.1)).2 0 ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  obtain ⟨f₁, L₁, df₁, -, hL₁, nz₁, hf₁⟩ := (I.part k 1 1 (Hecke.one k).cusp (Hecke.one k).cusp S (fun _ _ => 1) (fun _ _ => 1)
    one_pos one_pos one_unit one_unit (fun v _ => one_hecke I.glob v) (fun v _ => one_hecke I.glob v)).2 0
    ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero, Hecke.one_dual]⟩
  have bd : ∀ G : Finset {v // v ∉ S}, ∑ v ∈ G, d v.1 ≤ ∑' v, d v := fun G => by
    have := sd.sum_le_tsum (G.map ⟨Subtype.val, Subtype.val_injective⟩) fun v _ => d0 v
    simpa using this
  have main : ∀ s : ℝ, 1 < s → ‖L₁ s‖ ^ 4 ≤ Real.exp (8 * ∑' v, d v) * ‖L s‖ := fun s hs => by
    refine prod_cmp _ _ _ _ (fun v : {v // v ∉ S} => Real.exp (8 * d v.1)) _ (hL₁ s (by simpa)) (hL s (by simpa))
      (prod_exp _ bd) fun v => ?_
    obtain ⟨x, hx, x0, xq⟩ := qx v.1 hs
    obtain ⟨b1, b2, s1, s2⟩ := a1 v.1 v.2
    obtain ⟨h1, -, h3⟩ := hp v.1 v.2
    obtain ⟨p1, p2, p3⟩ := loc_fac I.exp u h1 h3 x0 xq
    have q1 := one_lt_q v.1
    have x1 : x < 1 := by nlinarith
    have x2 : 0 < 1 - x := by linarith
    have e1 : RankinSelbergTheory.eul (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)) (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp [RankinSelbergTheory.eul]
    beta_reduce
    rw [hx, e1, norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg x2.le]
    set E := ‖RankinSelbergTheory.eul (p v.1).1 (p v.1).2 (x : ℂ)‖
    have ex1 : 1 ≤ Real.exp (8 * d v.1) := Real.one_le_exp (by have := d0 v.1; positivity)
    by_cases sp : Split v.1
    · have := p3 (hcon' v.1 b1 sp s1 s2)
      have e2 : ((1 - x)⁻¹) ^ 4 ≤ E⁻¹ := by
        rw [inv_pow]; exact inv_anti₀ p1 this
      have e3 : 0 ≤ E⁻¹ := by positivity
      nlinarith
    · have hq := hd v.1 b2 sp
      have hx2 : x ≤ 1 / 2 := by
        have : 2 ≤ (SymplecticTransfer.qv v.1 : ℝ) := SymplecticTransfer.two_le_residueCard₃ v.1
        nlinarith
      have hx3 : x ≤ d v.1 := by
        refine le_trans ?_ hq
        rw [← one_div, le_div_iff₀ (by linarith)]
        exact xq.le
      have e2 : (1 - x)⁻¹ ≤ Real.exp (2 * d v.1) := (inv_le_exp x0.le hx2).trans (Real.exp_le_exp.2 (by linarith))
      have e3 : ((1 - x)⁻¹) ^ 4 ≤ Real.exp (8 * d v.1) := by
        calc _ ≤ (Real.exp (2 * d v.1)) ^ 4 := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e4 : 1 ≤ E⁻¹ := (one_le_inv₀ p1).2 p2
      nlinarith
  set C := Real.exp (8 * ∑' v, d v) with hC
  have C0 : 0 ≤ C := (Real.exp_pos _).le
  have key : ∀ s : ℝ, 1 < s → ‖f₁ s‖ ^ 4 ≤ C * ‖f s‖ * (s - 1) ^ 3 := fun s hs => by
    have re : 1 < ((s : ℂ)).re := by simpa
    rw [hf₁ s re, hf s re]
    have e : ‖(s : ℂ) - 1 - ((0 : ℝ) : ℂ) * Complex.I‖ = s - 1 := by
      have : (s : ℂ) - 1 - ((0 : ℝ) : ℂ) * Complex.I = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [norm_mul, norm_mul, e, mul_pow]
    have m := main s hs
    have h0 : 0 ≤ s - 1 := by linarith
    calc (s - 1) ^ 4 * ‖L₁ s‖ ^ 4 ≤ (s - 1) ^ 4 * (C * ‖L s‖) := by gcongr
      _ = C * ((s - 1) * ‖L s‖) * (s - 1) ^ 3 := by ring
  have c1 : Continuous fun s : ℝ => ‖f₁ s‖ ^ 4 := ((df₁.continuous.comp Complex.continuous_ofReal).norm).pow 4
  have c2 : Continuous fun s : ℝ => C * ‖f s‖ * (s - 1) ^ 3 :=
    (continuous_const.mul (df.continuous.comp Complex.continuous_ofReal).norm).mul
      ((continuous_id.sub continuous_const).pow 3)
  have lim := le_of_tendsto_of_tendsto ((c1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
    ((c2.tendsto 1).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun s hs => key s hs)
  simp only [Complex.ofReal_one, sub_self] at lim
  have z : ‖f₁ 1‖ ^ 4 ≤ 0 := by simpa using lim
  have n0 : 0 < ‖f₁ 1‖ := norm_pos_iff.2 (nz₁ 1 (by simp))
  have : 0 < ‖f₁ 1‖ ^ 4 := by positivity
  linarith
end AutomorphicTensorProduct
end
end
section
noncomputable section
namespace AutomorphicTensorProduct
theorem tempered_places [Fact AutomorphicRepresentationsGL.CharCusp] (I : In) (F : Fl) : ExistsTemperedSplitPlace := existsTemperedSplitPlace_of_inputs I F
theorem pow (T : TensorMaassType) (P : ExistsTemperedSplitPlace) (I : In) (F : Fl) : Pow := pow_of T P I F
theorem maass_ramanujan_selberg (B : MaassBC') (R : RamanujanOverBaseField) (S : SelbergOverBaseField) : MaassRamanujanSelberg := maassParameterBound_of_baseChange B R S
end AutomorphicTensorProduct
end
end
