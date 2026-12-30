import Gln.GaussianModel.AllRanks.Families.TopDegree.LinearSystem
import Gln.GaussianModel.AllRanks.Complexes.TopDegreeNullClasses

noncomputable section

namespace Grand.ParametrisedFamilies

open Finset Toric Filter Topology Blocks
open Chow (of ch)

variable {k E R M : Type} [Field k] [AddCommGroup E] {𝒜 : ToricAlg E} [Algebra k 𝒜.A] [Ring R] [AddCommGroup M] [Module R M] [Module 𝒜.A M]
  [SMulCommClass 𝒜.A R M] {V : Blocks} {Γ : (Val E → ℝ) → Submodule R M} {u : V.ι ⊕ V.β → E} {l : V.ι ⊕ V.β → kˣ} {a : V.Lat →₀ 𝒜.A}
  {Λ : Val (E × V.Lat) → ℝ} {P H : Val E → ℝ} {𝔤 : QuaternionForms.Gauge R} {d : ℕ} {Y : Numbers E d} {J : Finset V.β} {b : V.β}

variable (𝒜) in
def member (u : V.ι ⊕ V.β → E) (l : V.ι ⊕ V.β → kˣ) (b : V.β) : 𝒜.A := ∑ j ∈ V.terms b, V.sgn j • char 𝒜 u l (Pi.single j 1)

abbrev system (u : V.ι ⊕ V.β → E) (b : V.β) : Val E → ℝ := bar u (V.simplex E b)

theorem special_rel (f) : special R M 𝒜 u l (V.rel R M b f) = member 𝒜 u l b • special R M 𝒜 u l f := by
  simp only [rel, member, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul, special_shift, sum_smul, smul_assoc]

theorem member_eq : member 𝒜 u l b = special ℚ 𝒜.A 𝒜 u l (V.rel ℚ 𝒜.A b (.single 0 1)) := by simp [special_rel, char, mono]

def reach {ι : Type} (Γ : (Val E → ℝ) → Submodule R M) (g : ι → 𝒜.A) (D : ι → Val E → ℝ) (Q : Val E → ℝ) : Submodule R M :=
  ⨆ i, (Γ (Q - D i)).map (DistribSMul.toLinearMap R M (g i))

variable [Module ℚ M]

variable (k 𝒜) in
structure Solves (𝔤 : QuaternionForms.Gauge R) (Γ : (Val E → ℝ) → Submodule R M) (Y : Numbers E d) : Prop extends Acts k 𝒜 Γ where
  ring : Acts k 𝒜 𝒜.sec
  counts : CountsFrom 𝔤 Γ ⊥ 0 Y.num
  onto : ∃ w : ℕ → Val E → ℝ, (∀ n, IsPolytope (w n)) ∧ ∀ (ι : Type) [Fintype ι] (g : ι → 𝒜.A) (D Q),
    (∀ n, 𝔤 (Γ (Q + w n)) (reach Γ g D (Q + w n)) = 0) → ∀ a ∈ 𝒜.sec Q, ∃ b : ι → 𝒜.A, (∀ i, b i ∈ 𝒜.sec (Q - D i)) ∧ ∑ i, g i * b i = a
  unit {ι κ : Type} [Fintype ι] [Finite κ] (g : κ → ι → ℚ) (p : ι → ℚ) {D : ι → Val E → ℝ} {ξ : ι → M} : (∀ j, ξ j ∈ Γ (D j)) →
    (∀ i, ∑ j, g i j • ξ j = 0) → ∑ j, p j • ξ j ≠ 0 → ∃ b : ι → 𝒜.A, (∀ j, b j ∈ 𝒜.sec (D j)) ∧ (∀ i, ∑ j, g i j • b j = 0) ∧ IsUnit (∑ j, p j • b j)

variable [Module ℚ E]

namespace Solves

variable (h : Solves k 𝒜 𝔤 Γ Y)
include h

omit [Module ℚ E] in
theorem member_mem : member 𝒜 u l b ∈ 𝒜.cen (system u b) := by
  refine ⟨sum_mem fun j t => zsmul_mem ?_ _, fun x => .sum_left _ _ _ fun j _ => (commute_char ..).smul_left _⟩
  rw [char, Algebra.smul_def]
  exact h.ring.mem (h.scalar _) (𝒜.unit_mem _) fun G => by simpa [Pi.single_apply] using! le_simplex t (G.comp (subst u))

theorem tendsto (u : V.ι ⊕ V.β → E) (le : d ≤ #J + 1) (p : IsPolytope (Λ - ∑ b ∈ J, V.simplex E b)) :
    (∀ n : ℕ, 𝔤 (torus Γ (Λ + cube u 0 n)) (V.ideal R M J) ≠ ⊤) ∧
    Tendsto (fun n : ℕ => (𝔤 (torus Γ (Λ + cube u 0 n)) (V.ideal R M J)).toReal / n ^ Fintype.card (V.ι ⊕ V.β)) atTop
      (𝓝 (Y.num (∏ b ∈ J, (1 - ch (-system u b))) + Y.num (of (bar u Λ) * ∏ b ∈ J, of (system u b)))) := by
  have c (n : ℕ) := (V.counts_partly h.exact h.counts J).at (D := Λ + cube u 0 n) (by convert p.add (isPolytope_cube u 0 n) using 1; ext; simp [left]; ring)
  have q : IsToric Λ := by simpa using (p.add (.sum (s := J) fun b _ => isPolytope_simplex b)).toric
  simp only [partly, 𝔤.sup_self] at c
  refine ⟨fun n => (c n).1, ?_⟩
  have t := tendsto_cube u Y.num ((∏ b ∈ J, (1 - ch (-V.simplex E b))) * ch Λ)
  rw [map_mul, map_prod, Chow.map_chernCharacter _ q] at t
  simp only [map_sub, map_one, Chow.map_chernCharacter _ (isPolytope_simplex _).toric.neg] at t
  rw [← num_mul_chernCharacter Y le]
  exact t.congr fun n => by rw [(c n).2, Chow.chernCharacter_add q (isPolytope_cube ..).toric, mul_assoc]; rfl

variable [Uncountable k]

theorem exists_small (card : #J = d) (p : IsPolytope Λ) (ha : a ∈ torus 𝒜.sec Λ) (inj : (V.ideal R M J).comap (ParametrisedFamilies.times R M a) = V.ideal R M J)
    (q : IsPolytope P) {D} (eq : bar u Λ + ∑ b ∈ J, system u b + P = D) {ε : ℝ} (pos : 0 < ε) : ∃ l : V.ι ⊕ V.β → kˣ,
    𝔤 (Γ D) (reach Γ (fun i : Option J => i.elim (special ℚ 𝒜.A 𝒜 u l a) (member 𝒜 u l ·)) (·.elim (bar u Λ) (system u ·)) D) < .ofReal ε := by
  by_contra! big
  have y : IsPolytope (∑ b ∈ J, V.simplex E b) := .sum fun b _ => isPolytope_simplex b
  obtain ⟨B, hB, e, le⟩ : ∃ B, IsPolytope (B - ∑ b ∈ J, V.simplex E b) ∧ bar u (Λ + B) = D ∧ left _ D ≤ Λ + B := by
    obtain ⟨C, c, z, le⟩ := exists_left_le u ((p.add y).add (isPolytope_left q))
    exact ⟨∑ b ∈ J, V.simplex E b + (left _ P + C), by simpa using (isPolytope_left q).add c, by simp [z, ← eq, add_assoc], by simpa [← eq, add_assoc] using le⟩
  have r : IsPolytope B := by simpa using hB.add y
  have s : IsPolytope (Λ + B - ∑ b ∈ J, V.simplex E b) := add_sub_assoc Λ B _ ▸ p.add hB
  obtain ⟨f, t⟩ := h.tendsto u (J := J) (by omega) s
  obtain ⟨f', t'⟩ := h.tendsto u (J := J) (by omega) hB
  have zero (D) : Y.num (of D * ∏ b ∈ J, of (system u b)) = 0 := num_eq_zero Y <| by
    rw [pow_succ', ← card, ← prod_const]; exact Ideal.mul_mem_mul of_mem_positive (Ideal.prod_mem_prod fun _ _ => of_mem_positive)
  rw [zero] at t t'
  refine pos.not_ge ((ge_of_tendsto (t.sub t') ((eventually_gt_atTop 0).mono fun n hn => ?_)).trans (sub_self _).le)
  have c := isPolytope_cube u 0 n
  specialize f n
  set T := torus Γ (Λ + B + cube u 0 n)
  let W := (torus Γ (B + cube u 0 n)).map (ParametrisedFamilies.times R M a)
  have sub : W ≤ T := by rintro _ ⟨f, m, rfl⟩; simpa only [T, add_assoc] using h.times_mem p (r.add c) ha m
  have sum := 𝔤.sup_left W T (V.ideal R M J)
  rw [sup_of_le_right sub, 𝔤.map_left, inj, ← 𝔤.inf_self T (W ⊔ _), sup_inf_assoc_of_le _ sub] at sum
  have low := h.grid_le (u := u) (Z := W ⊔ V.ideal R M J ⊓ T) 𝔤 (e ▸ isPolytope_bar u (p.add r)) (p.add r) le
    (fun l => (big l).trans (𝔤.anti_right (Submodule.map_le_iff_le_comap.2 (sup_le ?_ fun f m => ?_)))) n
  · rw [sum, ENNReal.add_ne_top] at f
    rw [sum, ENNReal.toReal_add f.1 f.2, ← sub_div, add_sub_cancel_left, le_div_iff₀' (by positivity)]
    simpa [pos.le] using ENNReal.toReal_mono f.2 low
  · rintro _ ⟨f, m, rfl⟩
    exact Submodule.mem_iSup_of_mem none ⟨_, by simpa [← e] using h.special_mem (u := u) (l := l) (r.add c) m, special_times.symm⟩
  · refine (Finset.sup_le fun b j => ?_ : _ ≤ Submodule.comap _ _) (mem_sup_rel h.exact (by convert s.add c using 1; ext; simp [left]; ring) m.2 m.1)
    rintro _ ⟨f, m, rfl⟩
    have : IsPolytope (Λ + B + cube u 0 n - V.simplex E b) := by
      convert (s.add c).add (.sum (s := J.erase b) fun b _ => isPolytope_simplex b) using 1; rw [sum_erase_eq_sub j]; abel
    exact Submodule.mem_iSup_of_mem (some ⟨b, j⟩) ⟨_, by simpa [← e] using h.special_mem (u := u) (l := l) this m, (special_rel f).symm⟩

theorem eventually_vanishes (card : #J = d) (p : IsPolytope Λ) (ha : a ∈ torus 𝒜.sec Λ) {y} (pos : ∀ j, 0 < y j) (unit : IsUnit (eval (point J y) a))
    {n : ℕ} (fan : IsPolytope (n • H - (bar u Λ + ∑ b ∈ J, system u b))) : ∀ᶠ l in generic _ kˣ,
    𝒜.Vanishes H (insert (bar u Λ, special ℚ 𝒜.A 𝒜 u l a) ((fun b => (system u b, member 𝒜 u l b)) '' J)) 0 1 := by
  let g (l : V.ι ⊕ V.β → kˣ) (i : Option J) := i.elim (special ℚ 𝒜.A 𝒜 u l a) (member 𝒜 u l ·)
  let L (i : Option J) := i.elim (bar u Λ) (system u ·)
  have poly : ∀ i, IsPolytope (L i) := Option.rec (isPolytope_bar u p) fun b => isPolytope_bar u (isPolytope_simplex b.1)
  have sum : bar u Λ + ∑ b ∈ J, system u b = ∑ i, L i := by rw [Fintype.sum_option, ← sum_coe_sort J]; rfl
  have key {P} (q : IsPolytope P) {D} (eq : bar u Λ + ∑ b ∈ J, system u b + P = D) : ∀ᶠ l in generic _ kˣ, 𝔤 (Γ D) (reach Γ (g l) L D) = 0 := by
    have le (l) : reach Γ (g l) L D ≤ Γ D := iSup_le fun i _ ⟨x, m, e⟩ =>
      e ▸ h.mem (P := L i) (by cases i; exacts [h.ring.special_mem p ha, h.member_mem.1]) m (by simp)
    have fin (l) : 𝔤 (reach Γ (g l) L D) ⊥ ≠ ⊤ := ne_top_of_le_ne_top
      (h.counts.at (by rw [sub_zero, ← eq, sum]; exact .add (.sum fun i _ => poly i) q)).1 (𝔤.mono_left (le l))
    choose μ small using fun n : ℕ => h.exists_small card p ha (comap_times pos unit) q eq (Nat.one_div_pos_of_nat (n := n))
    have := eventually_le_image 𝔤 (Y := fun l => reach Γ (g l) L D) (fun i : Option J =>
      (i.elim a (V.rel ℚ 𝒜.A · (.single 0 1))).sum fun m x => Finsupp.single m (𝒜.unit (∑ j, m j • u j) * x)) (fun i => Γ (D - L i))
      (fun _ c _ => h.smul_mem c) (fun l => iSup_congr fun i => by
        rw [Finsupp.sum_sum_index (by simp) (by simp)]
        congr 2
        cases i <;> simp [g, member_eq, special_apply, char, -Finsupp.single_mul] <;> rfl) fin
    filter_upwards [eventually_countable_forall.2 fun n => this (μ n)] with l big
    refine le_zero_iff.1 <| ENNReal.ofReal_zero ▸ ge_of_tendsto' (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun n =>
      le_trans (ENNReal.le_of_add_le_add_right (fin l) ?_) (small n).le
    rw [𝔤.add_of_le (le l) bot_le, ← 𝔤.add_of_le (le (μ n)) bot_le]
    exact add_le_add le_rfl (big n)
  obtain ⟨w, hw, onto⟩ := h.onto
  filter_upwards [eventually_countable_forall.2 fun n => key (hw n) rfl] with l z
  rw [sum] at fan z
  have q : IsPolytope (∑ i, L i) := .sum fun i _ => poly i
  refine ⟨_, n, q, fan, fun φ le => ?_⟩
  obtain ⟨b, m, e⟩ := onto _ _ _ _ z _ (h.ring.exact.mono (isPolytope_unit φ) q le (𝒜.unit_mem φ))
  rw [mul_one, ← e]
  refine sum_mem fun i _ => AddSubgroup.subset_closure ⟨(L i, g l i), ?_, b i, le_full (N := 𝒜.sec) ?_ (by rw [add_zero]) (m i), rfl⟩
  · rcases i with _ | b
    exacts [.inl rfl, .inr ⟨b, b.2, rfl⟩]
  · rw [← sum_erase_eq_sub (mem_univ i)]; exact .sum fun i _ => poly i

end Solves

end Grand.ParametrisedFamilies
