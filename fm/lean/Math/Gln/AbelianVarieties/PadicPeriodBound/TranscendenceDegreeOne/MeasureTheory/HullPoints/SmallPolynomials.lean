import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part03

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc pr variableMap₂ FunOf)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.LG (Low)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open HadamardCones (IsometryFamily co)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] {Γ Γ' Γ'' : ℕ → Type}
open Rc HullContext JetTheory.FiniteVariables
namespace TE
section
variable {R R₁ : ∀ j, NameSampleSpace → Γ j} {R' R₁' : ∀ j, NameSampleSpace → Γ' j} {I I' J : ℕ → Finset Name} {g g' : ℕ → Ren}
def Dep (c : Rc A 𝕂 k ℛ 𝒞) (I : ℕ → Finset Name) (R : ∀ j, NameSampleSpace → Γ j) : Prop := ∀ᶠ j in c.UU, DependsOn (R j) (I j : Set Name)
def Sub (c : Rc A 𝕂 k ℛ 𝒞) (I I' : ℕ → Finset Name) : Prop := ∀ᶠ j in c.UU, I j ⊆ I' j
theorem ae_eq (h : ∀ᶠ j in c.UU, Loc (R j) ∧ R j = R₁ j) : c.AlmostEverywhereEqual R R₁ := fun _ e => h.mono fun _ h => ⟨h.1, h.2 ▸ h.1, (prob_eq_zero_of_forall_not fun ω => by simp [h.2]).trans_le e.le⟩
theorem ae_of {S S₁ : ∀ j, NameSampleSpace → Γ' j} (h : c.AlmostEverywhereEqual R R₁) (l : ∀ᶠ j in c.UU, Loc (S j) ∧ Loc (S₁ j) ∧ ∀ ω, R j ω = R₁ j ω → S j ω = S₁ j ω) : c.AlmostEverywhereEqual S S₁ :=
  fun ε e => ((h ε e).and l).mono fun _ h => ⟨h.2.1, h.2.2.1, (JetTheory.Vars.prob_mono₄ fun ω => mt (h.2.2.2 ω)).trans h.1.2.2⟩
theorem fr_loc (h : c.Fr I R) : ∀ᶠ j in c.UU, Loc (R j) := h.mono fun _ h => h.imp fun _ h => h.1
theorem fr_two (h : c.Fr I R) (h' : c.Fr I R') (f : ∀ j, Γ j → Γ' j → Γ'' j) : c.Fr I fun j ω => f j (R j ω) (R' j ω) := (h.and h').mono fun j ⟨⟨_, a, b⟩, _, a', b'⟩ =>
  ⟨_, dependsOn_funOf (dependsOn_pair a a') (funOf_comp (JetTheory.pair (R j) (R' j)) fun p => f j p.1 p.2), Finset.disjoint_union_left.2 ⟨b, b'⟩⟩
theorem fr_of (h : Dep c J R) (d : c.DisjointNames J I) : c.Fr I R := (h.and d).mono fun _ h => ⟨_, h⟩
theorem fr_mono (h : c.Fr I R) (l : Sub c I' I) : c.Fr I' R := (h.and l).mono fun _ ⟨⟨_, a, b⟩, l⟩ => ⟨_, a, b.mono_right l⟩
theorem namesDisjoint_symm (h : c.DisjointNames I J) : c.DisjointNames J I := h.mono fun _ h => h.symm
theorem namesDisjoint_mono (h : c.DisjointNames J I) (l : Sub c I' I) : c.DisjointNames J I' := (h.and l).mono fun _ h => h.1.mono_right h.2
theorem namesDisjoint_sup_right : c.DisjointNames J (I ⊔ I') ↔ c.DisjointNames J I ∧ c.DisjointNames J I' := by simp [DisjointNames, Finset.disjoint_union_right]
theorem namesDisjoint_sup_left : c.DisjointNames (I ⊔ I') J ↔ c.DisjointNames I J ∧ c.DisjointNames I' J := by simp [DisjointNames, Finset.disjoint_union_left]
theorem sub_l : Sub c I (I ⊔ I') := .of_forall fun _ => Finset.subset_union_left
theorem sub_r : Sub c I' (I ⊔ I') := .of_forall fun _ => Finset.subset_union_right
theorem Sub.trans (h : Sub c I I') (h' : Sub c I' J) : Sub c I J := (h.and h').mono fun _ h => h.1.trans h.2
theorem Dep.mono (h : Dep c I R) (l : Sub c I I') : Dep c I' R := (h.and l).mono fun _ h => h.1.mono h.2
theorem Dep.comp (h : Dep c I R) (f : ∀ j, Γ j → Γ' j) : Dep c I fun j ω => f j (R j ω) := Eventually.mono h fun j h _ _ e => congrArg (f j) (h e)
theorem fr_dep (h : c.Fr I R) : ∃ J, Dep c J R ∧ c.DisjointNames J I := let ⟨_, h⟩ := h.choice; ⟨_, eventually_and.1 h⟩
theorem keepsNames_mono (h : c.KeepsNames I g) (l : Sub c I' I) : c.KeepsNames I' g := (h.and l).mono fun _ h ω a m => h.1 ω a (h.2 m)
theorem keeps_of_on_of_disjoint (h : c.RenamingOnNames J g) (d : c.DisjointNames J I) : c.KeepsNames I g := (h.and d).mono fun _ h ω a m => h.1 ω a (Finset.disjoint_right.1 h.2 m)
theorem rename_eq_of_keeps (h : c.KeepsNames I g) (d : Dep c I R) : ∀ᶠ j in c.UU, vm g R j = R j := (h.and d).mono fun j h => funext fun ω =>
  h.2 fun a m => (h.1 _ a m).symm.trans (congrFun ((g j).1.apply_symm_apply ω) a)
theorem rename_eq_of_on_of_free (h : c.RenamingOnNames I g) (d : c.Fr I R) : ∀ᶠ j in c.UU, vm g R j = R j := let ⟨_, a, a'⟩ := fr_dep d; rename_eq_of_keeps (keeps_of_on_of_disjoint h (namesDisjoint_symm a')) a
theorem dep_x (ξ : c.BoxesWithCopies σ) (n i) : Dep c (ξ.I i) (ξ.x V n i) := .of_forall fun j _ _ z => funext fun p => by
  simp only [BoxesWithCopies.x, iv, coord, z _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ p)))]
theorem namesDisjoint_of_ne_index (ξ : c.BoxesWithCopies σ) {i i'} (h : i ≠ i') : c.DisjointNames (ξ.I i) (ξ.I i') := .of_forall fun j => Finset.disjoint_left.2 fun a m m' => by
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 m
  obtain ⟨p', -, e⟩ := Finset.mem_image.1 m'
  exact h (congrArg Prod.fst ((ξ.e j).injective (congrArg Prod.snd e))).symm
def sub (ξ : c.BoxesWithCopies σ) (f : ℕ ↪ ℕ) : c.BoxesWithCopies σ := ⟨ξ.m, fun j => (f.prodMap (.refl _)).trans (ξ.e j), ξ.ok⟩
def odd : ℕ ↪ ℕ := ⟨fun i => 2 * i + 1, fun _ _ h => by simpa using h⟩
theorem exists_with_prescribed_size (M : c.Nms V) (σ) [Fintype σ] (m : ℕ → ℕ) (h : ∀ᶠ j in c.UU, 2 ≤ m j) (I) : ∃ ξ : c.BoxesWithCopies σ, ξ.m = m ∧ ξ.Off I :=
  let ⟨f, i⟩ := exists_injective_nat (ℕ × σ); let ⟨x, a, a', _⟩ := (M.new σ I).2 ⟨m, fun _ => ⟨f, i⟩, h⟩; ⟨sub x odd, a, a'⟩
def all (ξ : c.BoxesWithCopies σ) (j : ℕ) : Finset Name := (Finset.range j).biUnion (ξ.I · j)
theorem sub_all (ξ : c.BoxesWithCopies σ) (i) : Sub c (ξ.I i) (all ξ) := ((eventually_gt_atTop i).filter_mono c.b.le).mono fun j h => Finset.subset_biUnion_of_mem (ξ.I · j) (Finset.mem_range.2 h)
end
section
open MvPolynomial
variable {K K' : ℕ → ℕ} {R R' : Nam V σ}
def Big (c : Rc A 𝕂 k ℛ 𝒞) (K : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, c.κ j ≤ K j ∧ K j ≤ c.κ j ^ c.E
theorem big (N : c.PartialDegreeName V σ) : Big c N.K := N.ok.mono fun _ h => h.2
theorem Big.ev (h : Big c K) (M : ℕ) : ∀ᶠ j in c.UU, M ≤ K j ∧ K j < c.Q j := by
  filter_upwards [h, c.κ_top.eventually_ge_atTop (M + 2), c.κ_le, c.Q₀_le] with j a b d e
  have := c.E_pos
  exact ⟨by omega, a.2.trans_lt ((Nat.pow_lt_pow_right (by omega) (by omega)).trans_le (d.trans e))⟩
def L (Q s : ℕ) (p : PolynomialsIn V) : Prop := p.totalDegree ≤ s ∧ ∀ α, |p.coeff α| ≤ Q ^ s
theorem lo_iff (b : Big c K) : c.Lo K R ↔ ∀ C, ∀ᶠ j in c.UU, ∀ ω p, L (c.Q j) (K j / (C + 1)) (R j ω p) := by
  refine ⟨fun h C => ?_, fun h C => ?_⟩
  · filter_upwards [h (2 * (C + 1)), b.ev (C + 1)] with j h b ω p
    have e : K j ≤ K j / (C + 1) * (2 * (C + 1)) := by
      have := Nat.div_pos b.1 C.succ_pos
      have := Nat.lt_div_mul_add (a := K j) C.succ_pos
      nlinarith
    exact ⟨(Nat.le_div_iff_mul_le C.succ_pos).2 (le_trans (by gcongr; omega) (h ω p).1), fun α => le_of_pow_le_pow_left₀ (n := 2 * (C + 1)) (by omega) (by positivity)
      (((h ω p).2 α).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) e))⟩
  · filter_upwards [h C, b.ev 0] with j h b ω p
    have e : K j / (C + 1) * C ≤ K j := le_trans (by gcongr; omega) (Nat.div_mul_le_self _ (C + 1))
    exact ⟨le_trans (by gcongr; exact (h ω p).1) e, fun α => (pow_le_pow_left₀ (abs_nonneg _) ((h ω p).2 α) _).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ (by omega) e)⟩
variable {Q s s' : ℕ} {p q : PolynomialsIn V}
omit [Fintype V] in
theorem L.mono (h : L Q s p) (q1 : 0 < Q) (l : s ≤ s') : L Q s' p := ⟨h.1.trans l, fun α => (h.2 α).trans (pow_le_pow_right₀ (by omega) l)⟩
omit [Fintype V] in
theorem L.sum {ι : Type} [Fintype ι] {p : ι → PolynomialsIn V} (h : ∀ i, L Q s (p i)) (l : card ι ≤ Q) : L Q (s + 1) (∑ i, p i) :=
  ⟨(totalDegree_finsetSum_le fun i _ => (h i).1).trans s.le_succ, fun α => by
    rw [coeff_sum, pow_succ']
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2 α).trans (by rw [nsmul_eq_mul]; gcongr; exact_mod_cast l))⟩
theorem L.mul (h : L Q s p) (h' : L Q s q) (l : s < Q) : L Q (2 * s + card V) (p * q) := ⟨(totalDegree_mul _ _).trans (by have := h.1; have := h'.1; omega), fun α => by
  have n : p.support.card ≤ Q ^ card V := (Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : V => Finset.range Q) (fun m u => m u)
    (fun m a => by
      exact Fintype.mem_piFinset.2 fun u => Finset.mem_range.2 ((((monomial_le_degreeOf u a).trans (degreeOf_le_totalDegree _ _)).trans h.1).trans_lt l)) (fun _ _ _ _ z => Finsupp.ext (congrFun z))).trans_eq (by simp)
  rw [p.as_sum, Finset.sum_mul, coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((Q : ℤ) ^ s * Q ^ s) fun m _ => ?_).trans ?_)
  · rw [coeff_monomial_mul']
    split_ifs
    · rw [abs_mul]; exact mul_le_mul (h.2 _) (h'.2 _) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity
  · rw [nsmul_eq_mul, two_mul, pow_add, pow_add, mul_comm]; gcongr; exact_mod_cast n⟩
theorem room (a C : ℕ) {K : ℕ} (h : 3 * (C + 1) * a ≤ K) : 2 * (K / (3 * C + 2 + 1)) + a ≤ K / (C + 1) := (Nat.le_div_iff_mul_le C.succ_pos).2 (by
  have := Nat.div_mul_le_self K (3 * C + 2 + 1)
  nlinarith)
theorem lo_ap (b : Big c K) {g : NameMap₂ V σ' σ} (a : c.IsLowMap K g) (h : c.Lo K R) : c.Lo K (g.ap R) := (lo_iff b).2 fun C => by
  filter_upwards [(lo_iff b).1 a (3 * C + 2), (lo_iff b).1 h (3 * C + 2), b.ev (3 * (C + 1) * (card V + 1) + card σ)] with j a h b ω p
  exact (L.sum (fun i => (a ω (p, i)).mul (h ω i) ((Nat.div_le_self _ _).trans_lt b.2)) (by omega)).mono (by omega) (room (card V + 1) C (by omega))
theorem lo_sum (b : Big c K) {ι : Type} [Fintype ι] {R : ι → Nam V σ} (h : ∀ i, c.Lo K (R i)) : c.Lo K (∑ i, R i) := (lo_iff b).2 fun C => by
  filter_upwards [eventually_all.2 fun i => (lo_iff b).1 (h i) (3 * C + 2), b.ev (3 * (C + 1) * 1 + card ι)] with j h b ω p
  simp only [Finset.sum_apply]
  exact (L.sum (fun i => h i ω p) (by omega)).mono (by omega) (le_trans (by omega) (room 1 C (by omega)))
theorem lo_add (b : Big c K) (h : c.Lo K R) (h' : c.Lo K R') : c.Lo K (R + R') := by
  simpa using lo_sum b (R := fun i : Bool => cond i R R') (by rintro (_ | _); exacts [h', h])
omit [Fintype V] [Fintype σ] in
theorem lo_neg (h : c.Lo K R) : c.Lo K (-R) := fun C => (h C).mono fun _ h ω p => by simpa using h ω p
omit [Fintype V] [Fintype σ] in
theorem lo_mono (h : c.Lo K R) (l : ∀ᶠ j in c.UU, K j ≤ K' j) : c.Lo K' R := fun C => by
  filter_upwards [h C, l, c.Q_top.eventually_gt_atTop 0] with j h l q ω p
  exact ⟨(h ω p).1.trans l, fun α => ((h ω p).2 α).trans (pow_le_pow_right₀ (by omega) l)⟩
theorem lo_C (b : Big c K) (C : ℕ) {z : ℕ → NameSampleSpace → σ → ℤ} (h : ∀ᶠ j in c.UU, ∀ ω p, |z j ω p| ≤ c.Q j ^ C) : c.Lo (V := V) K fun j ω p => .C (z j ω p) := fun n => by
  filter_upwards [h, b.ev (C * n)] with j h b ω p
  refine ⟨by rw [totalDegree_C, zero_mul]; exact Nat.zero_le _, fun α => le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ _) ((pow_mul _ C n).ge.trans (pow_le_pow_right₀ (by omega) b.1))⟩
  rw [coeff_C]; split_ifs
  exacts [h ω p, by rw [abs_zero]; positivity]
theorem intValue_coord_nonneg_and_lt {β l : ℕ} (h : 2 ≤ β) (ω) : 0 ≤ iv (coord β l) ω ∧ iv (coord β l) ω < β := have : NeZero β := ⟨by omega⟩
  ⟨Int.natCast_nonneg _, by rw [iv]; exact_mod_cast ZMod.val_lt _⟩
theorem lo_x (b : Big c K) (ξ : c.BoxesWithCopies σ) {n : ℕ → ℤ} {C : ℕ} (h : ∀ᶠ j in c.UU, ξ.m j ≤ c.Q j ^ C ∧ |n j| ≤ c.Q j ^ C) (i) : c.Lo K (ξ.x V n i) :=
  lo_C b (C + C) ((h.and ξ.ok).mono fun j h ω p => by
    have := intValue_coord_nonneg_and_lt (l := ξ.e j (i, p)) h.2 ω
    rw [abs_mul, pow_add, abs_of_nonneg this.1]
    exact mul_le_mul h.1.2 (this.2.le.trans (by exact_mod_cast h.1.1)) this.1 (by positivity))
theorem fit_zero (N : c.PartialDegreeName V σ) : N.Fit (0 : Nam V σ') := ⟨.of_forall fun _ => ⟨∅, fun _ _ _ => rfl, by simp⟩, by
  convert lo_C (V := V) (σ := σ') (big N) 0 (z := 0) (.of_forall (by simp)) using 4
  exact (map_zero _).symm⟩
theorem fit_add {N : c.PartialDegreeName V σ'} (h : N.Fit R) (h' : N.Fit R') : N.Fit (R + R') := ⟨fr_two h.1 h'.1 fun _ => (· + ·), lo_add (big N) h.2 h'.2⟩
omit [Fintype V] [Fintype σ'] in
theorem fr_ap {I} (h : c.Fr I R) (g : NameMap₂ V σ' σ) : c.Fr I (g.ap R) := fr_two h h fun j a _ => g j *ᵥ a
end
end TE

end TranscendenceDegreeOne.E
