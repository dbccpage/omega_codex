import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Patching
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation)
section
variable {k : Fld} [NumberField k]
theorem sph_U {π : CF k} {v : AutomorphicTensorProduct.Pl k} (h : (π.f.loc v).Sph) : ((uu π).loc v).Sph := AutomorphicTensorProduct.Sl.sph_abs _ h
theorem tens_bind {ι κ : Type} (X : Multiset ι) (Z : Multiset κ) (f : ι → Multiset ℂ) (g : κ → Multiset ℂ) :
    tens (X.bind f) (Z.bind g) = X.bind fun a => Z.bind fun b => tens (f a) (g b) := by
  simp only [tens, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  exact Multiset.bind_bind _ _
theorem tens_map (s t : Multiset ℂ) (c d : ℂ) :
    tens (s.map (· * c)) (t.map (· * d)) = (tens s t).map fun a => (c * d) * a := by
  simp only [tens, Multiset.bind_map, Multiset.map_bind, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  simp only [Function.comp]; ring
theorem satake_singleton₃ (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI ({π} : Isob k) v = sat (π.f.loc v) := by simp [satI]
theorem spherical_singleton_iff {π : CF k} {v : AutomorphicTensorProduct.Pl k} : SphI ({π} : Isob k) v ↔ (π.f.loc v).Sph := by simp [SphI]
theorem sph_bind {ι : Type} {A : Multiset ι} {f : ι → Isob k} {v : AutomorphicTensorProduct.Pl k} (h : ∀ a ∈ A, SphI (f a) v) : SphI (A.bind f) v := by
  intro π m
  obtain ⟨a, ma, mf⟩ := Multiset.mem_bind.1 m
  exact h a ma π mf
theorem rank_bind {ι : Type} (A : Multiset ι) (f : ι → Isob k) : rank (A.bind f) = (A.map fun a => rank (f a)).sum := by
  simp [rank, Multiset.map_bind, Multiset.sum_bind]
theorem rank_single (π : CF k) : rank ({π} : Isob k) = π.rk := by simp [rank]
theorem satake_normTwist_eq_tensor (I : In) {ρ τ : CF k} {B : Isob k} {v : AutomorphicTensorProduct.Pl k} (hρ : (ρ.f.loc v).Sph) (hτ : (τ.f.loc v).Sph) (s : SphI B v)
    (e : satI B v = tens (sat ((uu ρ).loc v)) (sat ((uu τ).loc v))) :
    SphI (twA (yy ρ + yy τ) B) v ∧ satI (twA (yy ρ + yy τ) B) v = tens (sat (ρ.f.loc v)) (sat (τ.f.loc v)) := by
  have s' := AutomorphicTensorProduct.Pn.spherical_twist_of_spherical (yy ρ + yy τ) s
  refine ⟨s', ?_⟩
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  rw [isobaricSatake_absTwist I _ s s', e, (satake_eq_map_unitaryNormalisation I.glob I.exp ρ v (sph_U hρ)).2, (satake_eq_map_unitaryNormalisation I.glob I.exp τ v (sph_U hτ)).2, tens_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Complex.ofReal_add, neg_add, Complex.cpow_add _ _ q0]
end
theorem t1n (I : In) (t : AutomorphicTensorProduct.T1) : T1N := fun k _ _ b X Z => by
  have u : ∀ ρ : CF k, AutomorphicTensorProduct.Unit ({U ρ} : Isob k) := fun ρ π m => by
    rw [Multiset.mem_singleton.1 m]; exact unitaryNormalisation_unitary ρ
  choose Bf hB using fun ρ τ : CF k => t k {U ρ} {U τ} b (u ρ) (u τ)
  let B : Isob k := X.bind fun ρ => Z.bind fun τ => twA (yy ρ + yy τ) (Bf ρ τ)
  have key : ∀ v, SphI X v → SphI Z v → SphI X (cv v) → SphI Z (cv v) →
      SphI B v ∧ satI B v = tens (satI X v) (satI Z v) := fun v sX sZ cX cZ => by
    have pr : ∀ ρ ∈ X, ∀ τ ∈ Z, SphI (twA (yy ρ + yy τ) (Bf ρ τ)) v ∧
        satI (twA (yy ρ + yy τ) (Bf ρ τ)) v = tens (sat (ρ.f.loc v)) (sat (τ.f.loc v)) := fun ρ mρ τ mτ => by
      have h := (hB ρ τ).2.1 v
        (by
          intro π m
          rcases Multiset.mem_add.1 m with m | m <;> rw [Multiset.mem_singleton.1 m]
          · exact sph_U (cX ρ mρ)
          · exact sph_U (cZ τ mτ))
        (spherical_singleton_iff.2 (sph_U (sX ρ mρ))) (spherical_singleton_iff.2 (sph_U (sZ τ mτ)))
      rw [satake_singleton₃, satake_singleton₃] at h
      exact satake_normTwist_eq_tensor I (sX ρ mρ) (sZ τ mτ) h.1 h.2
    refine ⟨sph_bind fun ρ mρ => sph_bind fun τ mτ => (pr ρ mρ τ mτ).1, ?_⟩
    show satI (X.bind _) v = tens (X.bind _) (Z.bind _)
    rw [isobaricSatake_bind, tens_bind]
    refine Multiset.bind_congr fun ρ mρ => ?_
    rw [isobaricSatake_bind]
    exact Multiset.bind_congr fun τ mτ => (pr ρ mρ τ mτ).2
  refine ⟨B, ?_, fun v gX gZ => ?_⟩
  · have e : ∀ ρ τ : CF k, rank (twA (yy ρ + yy τ) (Bf ρ τ)) = ρ.rk * τ.rk := fun ρ τ => by
      rw [rank_absTwist, (hB ρ τ).1, rank_single, rank_single]; rfl
    have e2 : ∀ ρ : CF k, rank (Z.bind fun τ => twA (yy ρ + yy τ) (Bf ρ τ)) = ρ.rk * rank Z := fun ρ => by
      rw [rank_bind]; simp only [e]; rw [Multiset.sum_map_mul_left]; rfl
    show rank (X.bind _) = _
    rw [rank_bind]; simp only [e2]; rw [Multiset.sum_map_mul_right]; rfl
  · have a := key v gX.1 gZ.1 gX.2 gZ.2
    have c := key (cv v) gX.2 gZ.2 (by rw [conjPlace_conjPlace₂]; exact gX.1) (by rw [conjPlace_conjPlace₂]; exact gZ.1)
    exact ⟨⟨a.1, c.1⟩, a.2⟩
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy xu U unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation one_lt_residueCard₁₁ norm_prod_sat)
def IsMaxModulus (s : Multiset ℂ) (q δ : ℝ) : Prop := (∀ α ∈ s, ‖α‖ ≤ q ^ δ) ∧ ∃ α ∈ s, ‖α‖ = q ^ δ
theorem isMaxModulus_tensorPower {s : Multiset ℂ} {q δ : ℝ} (hq : 0 < q) (h : IsMaxModulus s q δ) : ∀ j : ℕ, IsMaxModulus (multisetTensorPow s j) q (j * δ)
  | 0 => by simp [IsMaxModulus, multisetTensorPow]
  | j + 1 => by
    obtain ⟨b, c, hc, ec⟩ := h
    obtain ⟨b', c', hc', ec'⟩ := isMaxModulus_tensorPower hq ⟨b, c, hc, ec⟩ j
    have e : q ^ (((j + 1 : ℕ) : ℝ) * δ) = q ^ δ * q ^ ((j : ℝ) * δ) := by
      rw [← Real.rpow_add hq]; push_cast; ring_nf
    simp only [IsMaxModulus, multisetTensorPow, tens, e]
    constructor
    · intro α m
      obtain ⟨a, ma, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨a', ma', rfl⟩ := Multiset.mem_map.1 m
      rw [norm_mul]
      exact mul_le_mul (b a ma) (b' a' ma') (norm_nonneg _) (Real.rpow_nonneg hq.le _)
    · exact ⟨c * c', Multiset.mem_bind.2 ⟨c, hc, Multiset.mem_map.2 ⟨c', hc', rfl⟩⟩, by rw [norm_mul, ec, ec']⟩
theorem prod_le {s : Multiset ℂ} (h : ∀ a ∈ s, ‖a‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact mul_le_one₀ (h a (Multiset.mem_cons_self _ _)) (norm_nonneg _) (ih fun b m => h b (Multiset.mem_cons_of_mem m))
theorem prod_lt {s : Multiset ℂ} (h : ∀ a ∈ s, ‖a‖ ≤ 1) {a : ℂ} (m : a ∈ s) (l : ‖a‖ < 1) : ‖s.prod‖ < 1 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem m
  rw [Multiset.prod_cons, norm_mul]
  have := prod_le fun b m => h b (Multiset.mem_cons.2 (Or.inr m))
  nlinarith [norm_nonneg a, norm_nonneg t.prod]
section
variable {k : Fld} [NumberField k]
theorem nonempty_sat (I : In) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) {v : AutomorphicTensorProduct.Pl k} (h : (π.loc v).Sph) :
    ∃ a, a ∈ sat (π.loc v) := by
  have e := card_isobaricSatake_of_spherical I (A := ({cf π hn} : Isob k)) (v := v) (spherical_singleton_iff.2 h)
  rw [satake_singleton₃, rank_single] at e
  exact Multiset.card_pos_iff_exists_mem.1 (by rw [e]; exact hn)
theorem big (I : In) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) {v : AutomorphicTensorProduct.Pl k} (h : (π.loc v).Sph) :
    ∃ a ∈ sat (π.loc v), 1 ≤ ‖a‖ := by
  by_contra c
  push Not at c
  obtain ⟨a, m⟩ := nonempty_sat I π hn h
  have := prod_lt (fun b mb => (c b mb).le) m (c a m)
  rw [norm_prod_sat I.glob I.exp π hn u v h] at this
  exact lt_irrefl _ this
theorem small (I : In) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) {v : AutomorphicTensorProduct.Pl k} (h : (π.loc v).Sph)
    {a : ℂ} (m : a ∈ sat (π.loc v)) : ‖a‖ < (SymplecticTransfer.qv v : ℝ) ^ (1 / 2 : ℝ) := by
  have := (((I.exp k n π v hn u).1 h).1 a m).1
  rw [← Real.sqrt_eq_rpow]
  exact Real.lt_sqrt_of_sq_lt this
theorem norm_c (v : AutomorphicTensorProduct.Pl k) (y : ℝ) : ‖(SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ))‖ = (SymplecticTransfer.qv v : ℝ) ^ (-y) := by
  have hq := one_lt_residueCard₁₁ v
  have := Complex.norm_cpow_eq_rpow_re_of_pos (x := (SymplecticTransfer.qv v : ℝ)) (by linarith) (-(y : ℂ))
  simpa using this
theorem exists_e (I : In) (P : Isob k) (h : P ≠ 0) : ∃ e : ℝ, ∀ (v : AutomorphicTensorProduct.Pl k) d, SphI P v → Top P v d → e ≤ d ∧ d < e + 1 / 2 := by
  have ne : P.toFinset.Nonempty := by
    obtain ⟨ρ, m⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨ρ, Multiset.mem_toFinset.2 m⟩
  obtain ⟨ρ₀, m₀, mx⟩ := Finset.exists_max_image P.toFinset (fun ρ => -yy ρ) ne
  refine ⟨-yy ρ₀, fun v d s ⟨hle, α, m, hα⟩ => ?_⟩
  have hq := one_lt_residueCard₁₁ v
  have m₀' := Multiset.mem_toFinset.1 m₀
  constructor
  · obtain ⟨a, ma, ha⟩ := big I (uu ρ₀) ρ₀.2 (unitaryNormalisation_unitary ρ₀) (sph_U (s ρ₀ m₀'))
    have m1 : a * (SymplecticTransfer.qv v : ℂ) ^ (-(yy ρ₀ : ℂ)) ∈ satI P v := by
      refine Multiset.mem_bind.2 ⟨ρ₀, m₀', ?_⟩
      rw [(satake_eq_map_unitaryNormalisation I.glob I.exp ρ₀ v (sph_U (s ρ₀ m₀'))).2]
      exact Multiset.mem_map_of_mem _ ma
    have := hle _ m1
    rw [norm_mul, norm_c] at this
    have p : 0 < (SymplecticTransfer.qv v : ℝ) ^ (-yy ρ₀) := Real.rpow_pos_of_pos (by linarith) _
    exact (Real.rpow_le_rpow_left_iff hq).1 (by nlinarith)
  · obtain ⟨ρ, mρ, mα⟩ := Multiset.mem_bind.1 m
    rw [(satake_eq_map_unitaryNormalisation I.glob I.exp ρ v (sph_U (s ρ mρ))).2] at mα
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 mα
    have sm := small I (uu ρ) ρ.2 (unitaryNormalisation_unitary ρ) (sph_U (s ρ mρ)) ma
    rw [norm_mul, norm_c] at hα
    have p : 0 < (SymplecticTransfer.qv v : ℝ) ^ (-yy ρ) := Real.rpow_pos_of_pos (by linarith) _
    have l : (SymplecticTransfer.qv v : ℝ) ^ d < (SymplecticTransfer.qv v : ℝ) ^ (-yy ρ + 1 / 2) := by
      rw [Real.rpow_add (by linarith), ← hα]; nlinarith
    have := (Real.rpow_lt_rpow_left_iff hq).1 l
    have := mx ρ (Multiset.mem_toFinset.2 mρ)
    linarith
theorem ex_top (I : In) {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) (h : X ≠ 0) {v : AutomorphicTensorProduct.Pl k} (s : SphI X v) : ∃ δ : ℝ, 0 ≤ δ ∧ Top X v δ := by
  have hq := one_lt_residueCard₁₁ v
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨a, ma, ha⟩ := big I π.f π.2 (uX π m) (s π m)
  have ma' : a ∈ satI X v := Multiset.mem_bind.2 ⟨π, m, ma⟩
  obtain ⟨α, mα, mx⟩ := Finset.exists_max_image (satI X v).toFinset (fun α => ‖α‖) ⟨a, Multiset.mem_toFinset.2 ma'⟩
  have h1 : 1 ≤ ‖α‖ := ha.trans (mx a (Multiset.mem_toFinset.2 ma'))
  have e : (SymplecticTransfer.qv v : ℝ) ^ Real.logb (SymplecticTransfer.qv v) ‖α‖ = ‖α‖ := Real.rpow_logb (by linarith) hq.ne' (by linarith)
  refine ⟨Real.logb (SymplecticTransfer.qv v) ‖α‖, Real.logb_nonneg hq h1, fun b m => ?_, α, Multiset.mem_toFinset.1 mα, e.symm⟩
  rw [e]; exact mx b (Multiset.mem_toFinset.2 m)
theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  simp only [tens, Multiset.map_singleton, mul_one]
  rw [Multiset.bind_singleton, Multiset.map_id']
theorem rank_pos {X : Isob k} (h : X ≠ 0) : 0 < rank X := by
  obtain ⟨π, m⟩ := Multiset.exists_mem_of_ne_zero h
  exact lt_of_lt_of_le π.2 (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ m))
theorem ne_of_rank {X : Isob k} (h : 0 < rank X) : X ≠ 0 := by
  rintro rfl; simp [rank] at h
end
theorem isobaric_tensor_product_nonunitary (I : In) (T : T1N) : DelC := fun k _ _ b X uX h0 => by
  have chain : ∀ j : ℕ, ∃ P : Isob k, 0 < rank P ∧ ∀ v, Gd X v → Gd P v ∧ satI P v = multisetTensorPow (satI X v) (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨X, rank_pos h0, fun v g => ⟨g, by simp [multisetTensorPow, tens_one]⟩⟩
    | succ j ih =>
      obtain ⟨P, hP, hv⟩ := ih
      obtain ⟨B, r, t⟩ := T k b X P
      refine ⟨B, by rw [r]; exact Nat.mul_pos (rank_pos h0) hP, fun v g => ?_⟩
      have a := t v g (hv v g).1
      exact ⟨a.1, by rw [a.2, (hv v g).2]; rfl⟩
  have eq : ∀ v v' δ δ', Gd X v → Gd X v' → Top X v δ → Top X v' δ' → δ' ≤ δ := fun v v' δ δ' g g' t t' => by
    by_contra c
    push Not at c
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / (δ' - δ))
    obtain ⟨P, hP, hv⟩ := chain j
    obtain ⟨e, he⟩ := exists_e I P (ne_of_rank hP)
    have q1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
    have q2 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v'
    have a := he v (((j + 1 : ℕ) : ℝ) * δ) (hv v g).1.1 (by
      show IsMaxModulus _ _ _
      rw [(hv v g).2]; exact isMaxModulus_tensorPower (by linarith) t _)
    have a' := he v' (((j + 1 : ℕ) : ℝ) * δ') (hv v' g').1.1 (by
      show IsMaxModulus _ _ _
      rw [(hv v' g').2]; exact isMaxModulus_tensorPower (by linarith) t' _)
    have d : 0 < δ' - δ := by linarith
    have : 1 < (j : ℝ) * (δ' - δ) := by rwa [div_lt_iff₀ d] at hj
    push_cast at a a'
    nlinarith
  by_cases g : ∃ v, Gd X v
  · obtain ⟨v₀, g₀⟩ := g
    obtain ⟨δ, d0, t0⟩ := ex_top I uX h0 g₀.1
    refine ⟨δ, d0, fun v gv => ?_⟩
    obtain ⟨δ', -, t'⟩ := ex_top I uX h0 gv.1
    have e : δ' = δ := le_antisymm (eq _ _ _ _ g₀ gv t0 t') (eq _ _ _ _ gv g₀ t' t0)
    exact e ▸ t'
  · exact ⟨0, le_rfl, fun v gv => (g ⟨v, gv⟩).elim⟩
theorem isobaric_tensor_product_general (I : In) (D : DelC) : TemperedAtGoodPlaces := fun k _ _ b X uX inf v gv => by
  by_cases h0 : X = 0
  · subst h0; exact ⟨by simp [SphI], by simp [satI]⟩
  obtain ⟨δ, d0, hδ⟩ := D k b X uX h0
  have inj : Function.Injective (cv : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) := fun a c h => by rw [← conjPlace_conjPlace₂ a, h, conjPlace_conjPlace₂]
  have ev : ∀ᶠ w in cofinite, Gd X w := (sph_ev I X).and (inj.tendsto_cofinite.eventually (sph_ev I X))
  obtain ⟨w, tw, gw⟩ := ((frequently_cofinite_iff_infinite.2 inf).and_eventually ev).exists
  obtain ⟨-, α, m, e⟩ := hδ w gw
  have hq := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w
  have e1 : (SymplecticTransfer.qv w : ℝ) ^ δ = 1 := e ▸ tw.2 α m
  have z : δ = 0 := by
    rcases d0.eq_or_lt with h | h
    · exact h.symm
    · exact absurd e1 (Real.one_lt_rpow hq h).ne'
  subst z
  obtain ⟨hle, -⟩ := hδ v gv
  simp only [Real.rpow_zero] at hle
  refine ⟨gv.1, fun α m => le_antisymm (hle α m) ?_⟩
  obtain ⟨π, mπ, ma⟩ := Multiset.mem_bind.1 m
  by_contra c
  push Not at c
  have := prod_lt (fun a ha => hle a (Multiset.mem_bind.2 ⟨π, mπ, ha⟩)) ma c
  rw [norm_prod_sat I.glob I.exp π.f π.2 (uX π mπ) v (gv.1 π mπ)] at this
  exact lt_irrefl _ this
end CMBaseChange
end
end
