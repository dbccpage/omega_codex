import Gln.Functoriality.SmallRank.Statements.SatoTate.Chambers
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace CrossingLemmaHypotheses
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

def ImageWeightSet : Set (W n) := {β | ∃ y : R, g.k y = g.Φ β}

theorem gap_mono {C C' : ℤ} (h : C ≤ C') {β : W n} (hb : Gap C' β) : Gap C β :=
  fun i j hij => h.trans (hb i j hij)

theorem unit_sq (e : ℤˣ) : (e : ℤ) * (e : ℤ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

theorem Y_sub (e : ℤˣ) : g.Y e ⊆ ImageWeightSet g := by
  rintro β ⟨ρ, hρ⟩
  refine ⟨(e : ℤ) • D.b ρ, ?_⟩
  rw [map_zsmul, hρ, smul_smul, unit_sq, one_smul]

theorem closed (hFa : g.CoefficientLinearity) (β : W n) (a : Fin n) (h1 : β + er a ∈ ImageWeightSet g)
    (h2 : ∀ r, r ≠ a → β + er a - er r ∈ ImageWeightSet g) : β ∈ ImageWeightSet g := by
  obtain ⟨-, -, -, -, -, hbar, -⟩ := hFa
  obtain ⟨y₁, hy₁⟩ := h1
  choose! y hy using h2
  refine ⟨D.θ D.π * y₁ - ∑ r ∈ Finset.univ.erase a, y r, ?_⟩
  obtain ⟨-, -, hθ⟩ := g.sh
  rw [map_sub, map_mul, hθ, hy₁, hbar, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    Finset.sum_congr rfl fun r hr => hy r (Finset.ne_of_mem_erase hr)]
  simp

theorem int_near_one {z : ℤ} (h : ‖(z : ℂ) - 1‖ ≤ 1 / 2) : z = 1 := by
  have h0 : (((z - 1 : ℤ)) : ℂ) = (z : ℂ) - 1 := by push_cast; ring
  rw [← h0, Complex.norm_intCast] at h
  have h2 : |((z - 1 : ℤ) : ℝ)| < 1 := by linarith
  have h3 : |z - 1| < 1 := by exact_mod_cast h2
  have := Int.abs_lt_one_iff.1 h3
  omega

theorem inner_eq_coeff_of_image_eq (hE : g.E) (x y : R) (β : W n) (h : g.k y = g.Φ β) :
    (D.ip x y : ℂ) = g.co (g.k x) β := hE.2.2.2.2 x y β h

theorem gap_clause (hFi : D.ScalarProductProperties) (hE : g.E) (hFj : g.CoefficientOrbitExpansion) :
    ∃ C : ℤ, ∀ β ∈ ImageWeightSet g, Gap C β → ∃ e, β ∈ g.Y e := by
  obtain ⟨-, -, -, -, hO⟩ := hFj
  obtain ⟨C, hC⟩ := hO (1 / 2) (by norm_num) 0 0
  refine ⟨C, fun β hβ hg => ?_⟩
  obtain ⟨y, hy⟩ := hβ
  have h1 : ‖g.co (g.Φ β) β - 1‖ ≤ 1 / 2 := by simpa using hC β hg
  have h2 : (D.ip y y : ℂ) = g.co (g.Φ β) β := by rw [inner_eq_coeff_of_image_eq g hE y y β hy, hy]
  rw [← h2] at h1
  have h3 := int_near_one h1
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hFi
  obtain ⟨a, h | h⟩ := h7 y h3
  · refine ⟨1, a, ?_⟩
    rw [← h, hy]; simp
  · refine ⟨-1, a, ?_⟩
    have : D.b a = -y := by rw [h]; simp
    rw [this, map_neg, hy]; simp

theorem co_zero (hFa : g.CoefficientLinearity) (β : W n) : g.co 0 β = 0 := by
  have := hFa.2.1 0 0 β
  simpa using this

theorem co_sum (hFa : g.CoefficientLinearity) {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (β : W n) :
    g.co (∑ i ∈ s, f i) β = ∑ i ∈ s, g.co (f i) β := by
  induction s using Finset.cons_induction with
  | empty => simpa using co_zero g hFa β
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hFa.1, ih]

theorem basedRing_inner_zsmul_right (x y : R) (z : ℤ) : D.ip x (z • y) = z * D.ip x y := by
  unfold Dat.ip
  rw [map_zsmul, mul_smul_comm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem repr_b_nonneg (ρ c : B) : 0 ≤ D.b.repr (D.b ρ) c := by
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem pairing (hFi : D.ScalarProductProperties) (hE : g.E) (hFa : g.CoefficientLinearity) {β : W n} {r : Fin n} {e e' : ℤˣ} {ρ ρ' : B}
    (h : g.k (D.b ρ) = (e : ℤ) • g.Φ β) (h' : g.k (D.b ρ') = (e' : ℤ) • g.Φ (β - er r)) :
    ∃ m : ℤ, 0 ≤ m ∧ ((e : ℤ) : ℂ) * (m : ℂ) =
      ((e' : ℤ) : ℂ) * ∑ j, g.co (g.Φ (β + (er j - er r))) β := by
  obtain ⟨-, hθ, hm, hp, hb, hsym, -, hpos⟩ := hFi
  refine ⟨D.ip (D.θ D.π * D.b ρ) (D.b ρ'), ?_, ?_⟩
  · rw [hb]
    exact hpos _ _ hp (fun c => repr_b_nonneg ρ c) ρ'
  · have hy : g.k ((e : ℤ) • D.b ρ) = g.Φ β := by
      rw [map_zsmul, h, smul_smul, unit_sq, one_smul]
    have h1 : D.ip (D.θ D.π * D.b ρ) (D.b ρ') = D.ip (D.π * D.b ρ') (D.b ρ) := by
      rw [mul_comm, hm, hθ, hsym]
    have h2 := inner_eq_coeff_of_image_eq g hE (D.π * D.b ρ') _ β hy
    rw [basedRing_inner_zsmul_right] at h2
    obtain ⟨-, hπ, -⟩ := g.sh
    have h3 : g.k (D.π * D.b ρ') = (e' : ℤ) • ∑ j, g.Φ (β + (er j - er r)) := by
      rw [map_mul, hπ, h', mul_smul_comm, hFa.2.2.2.2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      abel
    rw [h3, hFa.2.1, co_sum g hFa] at h2
    rw [h1, ← h2]
    push_cast
    ring

theorem sign_clause (hn : 2 ≤ n) (hFi : D.ScalarProductProperties) (hE : g.E) (hFa : g.CoefficientLinearity) (hFj : g.CoefficientOrbitExpansion) :
    ∃ C : ℤ, ∀ β r e e', Gap C β → β ∈ g.Y e → β - er r ∈ g.Y e' → e = e' := by
  obtain ⟨-, -, -, -, hO⟩ := hFj
  have hn0 : (0 : ℝ) < n := by positivity
  have hex : ∀ p : Fin n × Fin n, ∃ C : ℤ, ∀ β, Gap C β →
      ‖g.co (g.Φ (β + (er p.2 - er p.1))) β - (if er p.2 - er p.1 = (0 : W n) then 1 else 0)‖
        ≤ 1 / (2 * n) := fun p => by
    obtain ⟨C, hC⟩ := hO (1 / (2 * n)) (by positivity) (er p.2 - er p.1) 0
    exact ⟨C, fun β hg => by simpa using hC β hg⟩
  choose Cf hCf using hex
  obtain ⟨C, hC⟩ := (Finset.univ.image Cf).exists_le
  refine ⟨C, ?_⟩
  rintro β r e e' hg ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩
  obtain ⟨m, hm0, hm⟩ := pairing g hFi hE hFa hρ hρ'
  set S := ∑ j, g.co (g.Φ (β + (er j - er r))) β with hS
  have hS1 : ‖S - 1‖ ≤ 1 / 2 := by
    have hone : ∑ j : Fin n, (if er j - er r = (0 : W n) then (1 : ℂ) else 0) = 1 := by
      simp [sub_eq_zero, basisWeight_injective.eq_iff]
    rw [hS, ← hone, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ‖g.co (g.Φ (β + (er j - er r))) β - (if er j - er r = (0 : W n) then 1 else 0)‖
          ≤ 1 / (2 * (n : ℝ)) := fun j _ =>
      hCf (r, j) β (gap_mono (hC _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hg)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmis : (m : ℂ) = -S → False := fun h => by
    have h1 : ‖((-m : ℤ) : ℂ) - 1‖ ≤ 1 / 2 := by
      push_cast; rw [h, neg_neg]; exact hS1
    have := int_near_one h1
    omega
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  · rfl
  · simp at hm
    exact (hmis (by linear_combination hm)).elim
  · simp at hm
    exact (hmis (by linear_combination -hm)).elim
  · rfl

theorem start (C : ℤ) : ∃ β : W n, InChamberAtDepth 1 C β ∧ Cube (g.Y 1) C β := by
  have h1 := deep_cube g.vΦ C.toNat
  obtain ⟨M, hM, hM'⟩ := (h1.and (deep_gap C)).exists
  refine ⟨M, fun i j hij => hM' i j hij, fun w hw => ⟨g.v (M + w), ?_⟩⟩
  rw [hM w fun i => (hw i).trans (Int.self_le_toNat C)]
  simp

end CrossingLemmaHypotheses
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace CrossingLemmaHypotheses
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

def bt (t : ℕ) : W n := fun i => (t : ℤ) * ((i : ℕ) : ℤ)

theorem fin_abs {a b : Fin n} (h : a ≠ b) : 1 ≤ |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| := by
  have h1 : ((a : ℕ) : ℤ) ≠ ((b : ℕ) : ℤ) := fun h' => h (Fin.ext (by exact_mod_cast h'))
  exact Int.one_le_abs (sub_ne_zero.2 h1)

theorem gap_bt' (s : Perm (Fin n)) (γ : W n) {C : ℤ} {t : ℕ} (h : C + 2 * ∑ i, |γ i| ≤ t) :
    Gap C (pw s (bt t) + γ) := by
  intro i j hij
  have hi : |γ i| ≤ ∑ k, |γ k| :=
    Finset.single_le_sum (f := fun k => |γ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hj : |γ j| ≤ ∑ k, |γ k| :=
    Finset.single_le_sum (f := fun k => |γ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hne : s.symm i ≠ s.symm j := fun h => hij (s.symm.injective h)
  have h1 := fin_abs hne
  have ht : (0 : ℤ) ≤ t := by positivity
  set x : ℤ := ((s.symm i : ℕ) : ℤ) - ((s.symm j : ℕ) : ℤ) with hx
  have e : (pw s (bt t) + γ) i - (pw s (bt t) + γ) j = t * x + (γ i - γ j) := by
    show (t : ℤ) * ((s.symm i : ℕ) : ℤ) + γ i - ((t : ℤ) * ((s.symm j : ℕ) : ℤ) + γ j) = _
    rw [hx]; ring
  rw [e]
  have h2 : |(t : ℤ) * x| = t * |x| := by rw [abs_mul, abs_of_nonneg ht]
  have h3 := abs_sub_abs_le_abs_sub ((t : ℤ) * x) (-(γ i - γ j))
  rw [abs_neg, sub_neg_eq_add] at h3
  have h4 : (t : ℤ) ≤ t * |x| := le_mul_of_one_le_right ht h1
  have h5 := abs_sub (γ i) (γ j)
  linarith

theorem gap_auxWeight_of_le {C : ℤ} {t : ℕ} (h : C ≤ t) : Gap C (bt t : W n) := by
  have h1 := gap_bt' (1 : Perm (Fin n)) (0 : W n) (C := C) (t := t) (by simpa using h)
  have e : pw (1 : Perm (Fin n)) (bt t) + 0 = bt t := by
    ext i
    exact add_zero (bt t ((1 : Perm (Fin n)).symm i))
  rwa [e] at h1

theorem far {s s' : Perm (Fin n)} (hs : s ≠ s') (γ : W n) :
    Tendsto (fun t : ℕ => pw s (bt t) + γ - pw s' (bt t)) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  refine Function.Injective.tendsto_cofinite ?_
  have hex : ∃ i, s.symm i ≠ s'.symm i := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hs (by simpa using congrArg Equiv.symm (Equiv.ext hc : s.symm = s'.symm))
  obtain ⟨i, hi⟩ := hex
  intro t t' h
  have h2 : (t : ℤ) * ((s.symm i : ℕ) : ℤ) + γ i - (t : ℤ) * ((s'.symm i : ℕ) : ℤ) =
      (t' : ℤ) * ((s.symm i : ℕ) : ℤ) + γ i - (t' : ℤ) * ((s'.symm i : ℕ) : ℤ) := congrFun h i
  have h3 : ((t : ℤ) - t') * (((s.symm i : ℕ) : ℤ) - ((s'.symm i : ℕ) : ℤ)) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · omega
  · exact (hi (Fin.ext (by omega))).elim

theorem vertex (hE : g.E) {C : ℤ} (hC : ∀ β, Gap C β → ∃ e, β ∈ g.Y e) {β β' : W n}
    (hβ : Gap C β) (hβ' : Gap C β') : ∃ z : ℤ, g.co (g.Φ β) β' = z := by
  obtain ⟨e, he⟩ := hC β hβ
  obtain ⟨e', he'⟩ := hC β' hβ'
  obtain ⟨y, hy⟩ := Y_sub g e he
  obtain ⟨y', hy'⟩ := Y_sub g e' he'
  exact ⟨D.ip y y', by rw [inner_eq_coeff_of_image_eq g hE y y' β' hy', hy]⟩

theorem int_J (hE : g.E) (hFj : g.CoefficientOrbitExpansion) {C : ℤ} (hC : ∀ β, Gap C β → ∃ e, β ∈ g.Y e)
    {s : Perm (Fin n)} (hs : s ∈ g.G) (γ : W n) : ∃ z : ℤ, g.J s γ = z := by
  obtain ⟨hsum, hlim, -, -, -⟩ := hFj
  have hf : Tendsto (fun t : ℕ => g.co (g.Φ (bt t)) (pw s (bt t) + γ)) atTop (𝓝 (g.J s γ)) := by
    have h0 : g.J s γ = ∑ s' : g.G, if s' = ⟨s, hs⟩ then g.J s γ else 0 := by simp
    rw [h0]
    simp only [hsum]
    refine tendsto_finsetSum _ fun s' _ => ?_
    by_cases h : s' = ⟨s, hs⟩
    · subst h
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr fun t => ?_
      congr 1
      abel
    · rw [if_neg h]
      have hne : s ≠ s'.1 := fun e => h (Subtype.ext e.symm)
      exact (hlim s'.1 s'.2).comp (far hne γ)
  have hev : ∀ᶠ t : ℕ in atTop,
      g.co (g.Φ (bt t)) (pw s (bt t) + γ) ∈ Set.range ((↑) : ℤ → ℂ) := by
    set G0 := ∑ i, |γ i| with hG0
    filter_upwards [eventually_ge_atTop ((C + 2 * G0).toNat + C.toNat)] with t ht
    have h1 := Int.self_le_toNat (C + 2 * G0)
    have h2 := Int.self_le_toNat C
    obtain ⟨z, hz⟩ := vertex g hE hC (gap_auxWeight_of_le (t := t) (by omega))
      (gap_bt' s γ (t := t) (by rw [← hG0]; omega))
    exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := Complex.isClosed_range_intCast.mem_of_tendsto hf hev
  exact ⟨z, hz.symm⟩

end CrossingLemmaHypotheses
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem CrossingLemmaHypotheses.gal_U (hCR : WallCrossingStatement) {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (hn : 2 ≤ n)
    (g : Gal D n) (hFi : D.ScalarProductProperties) (hE : g.E) (hFa : g.CoefficientLinearity) (hFj : g.CoefficientOrbitExpansion)
    (hFill : ∀ e, Fill (g.Y e)) : g.U := by
  obtain ⟨C1, h1⟩ := CrossingLemmaHypotheses.gap_clause g hFi hE hFj
  obtain ⟨C2, h2⟩ := CrossingLemmaHypotheses.sign_clause g hn hFi hE hFa hFj
  obtain ⟨C, hC⟩ := hCR n (CrossingLemmaHypotheses.ImageWeightSet g) g.Y (max C1 C2) hn (CrossingLemmaHypotheses.Y_sub g) (CrossingLemmaHypotheses.closed g hFa)
    (fun β hβ hg => h1 β hβ (CrossingLemmaHypotheses.gap_mono (le_max_left _ _) hg))
    (fun β r e e' hg => h2 β r e e' (CrossingLemmaHypotheses.gap_mono (le_max_right _ _) hg)) hFill
    (CrossingLemmaHypotheses.start g)
  refine ⟨⟨C, fun β hβ => ?_⟩, fun s hs => hFj.2.2.2.1 s hs fun γ => CrossingLemmaHypotheses.int_J g hE hFj hC hs γ⟩
  obtain ⟨e, ρ, hρ⟩ := hC β hβ
  refine ⟨ρ, ?_⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · left; simpa using hρ
  · right; simpa using hρ

theorem eN : WallCrossingConclusion := fun hCR _ _ _ _ _ hn g hFi hE hFa hFj hFill =>
  CrossingLemmaHypotheses.gal_U hCR hn g hFi hE hFa hFj hFill

end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace ChamberSortingFill
variable {n : ℕ}

theorem basisWeight_self (i : Fin n) : er i i = 1 := by simp [er]
theorem basisWeight_of_ne {i j : Fin n} (h : j ≠ i) : er i j = 0 := by simp [er, h]
theorem basisWeight_nonneg (i j : Fin n) : 0 ≤ er i j := by
  by_cases h : j = i
  · subst h; simp [basisWeight_self]
  · simp [basisWeight_of_ne h]

theorem chamber_of_le_of_chamber {s : Perm (Fin n)} {C C' : ℤ} {β : W n} (h : C ≤ C') (hb : InChamberAtDepth s C' β) :
    InChamberAtDepth s C β := fun i j hij => h.trans (hb i j hij)

theorem cube_mono {Y : Set (W n)} {C C' : ℤ} {β : W n} (h : C ≤ C') (hb : Cube Y C' β) :
    Cube Y C β := fun w hw => hb w fun i => (hw i).trans h

theorem gap_of_chamber₂ {s : Perm (Fin n)} {C : ℤ} {β : W n} (hb : InChamberAtDepth s C β) : Gap C β := by
  intro i j hij
  have hne : s.symm i ≠ s.symm j := fun h => hij (s.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · have := hb _ _ h
    simp only [Equiv.apply_symm_apply] at this
    exact this.trans (le_abs_self _)
  · have := hb _ _ h
    simp only [Equiv.apply_symm_apply] at this
    rw [abs_sub_comm]
    exact this.trans (le_abs_self _)

def pt (x : W n) (t : ℕ) (g : W n) : W n := fun i => (t : ℤ) * x i + g i

theorem pt_add (x : W n) (t : ℕ) (g w : W n) : pt x t g + w = pt x t (g + w) := by
  funext i; simp [pt, add_assoc]

theorem pt_sub (x : W n) (t : ℕ) (g w : W n) : pt x t g - w = pt x t (g - w) := by
  funext i; simp [pt, add_sub_assoc]

theorem ev_ge (c : ℤ) : ∀ᶠ t : ℕ in atTop, c ≤ (t : ℤ) :=
  (eventually_ge_atTop c.toNat).mono fun t ht => by omega

theorem eventually_mem_chamber_of_wall_point {s : Perm (Fin n)} {φ : Fin n → ℤ} {p q : Fin n} {x g : W n} {C : ℤ}
    (hx : ∀ k, x (s k) = φ k) (hφ : ∀ k l, k < l → ¬ (k = p ∧ l = q) → 1 ≤ φ k - φ l)
    (hpq : φ p = φ q) (hg : C ≤ g (s p) - g (s q)) :
    ∀ᶠ t : ℕ in atTop, InChamberAtDepth s C (pt x t g) := by
  have key : ∀ k l : Fin n, ∀ᶠ t : ℕ in atTop, k < l → C ≤ pt x t g (s k) - pt x t g (s l) := by
    intro k l
    by_cases hkl : k = p ∧ l = q
    · obtain ⟨rfl, rfl⟩ := hkl
      refine Eventually.of_forall fun t _ => ?_
      simp only [pt, hx, hpq]; linarith
    · filter_upwards [ev_ge (C - (g (s k) - g (s l)))] with t ht hlt
      have h1 := hφ k l hlt hkl
      simp only [pt, hx]
      have h2 : (t : ℤ) * 1 ≤ (t : ℤ) * (φ k - φ l) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (t : ℤ) * (φ k - φ l) = (t : ℤ) * φ k - (t : ℤ) * φ l := by ring
      linarith
  have h2 := eventually_all.2 fun k => eventually_all.2 (key k)
  exact h2.mono fun t ht k l hkl => ht k l hkl

theorem all_ev {A : Set (W n)} {s : Perm (Fin n)} {φ : Fin n → ℤ} {p q : Fin n} {x : W n} {Cs : ℤ}
    (hx : ∀ k, x (s k) = φ k) (hφ : ∀ k l, k < l → ¬ (k = p ∧ l = q) → 1 ≤ φ k - φ l)
    (hpq : φ p = φ q) (hne : p ≠ q)
    (hcl : ∀ β a, β + er a ∈ A → (∀ r, r ≠ a → β + er a - er r ∈ A) → β ∈ A)
    (hA : ∀ β, InChamberAtDepth s Cs β → β ∈ A) (g : W n) : ∀ᶠ t : ℕ in atTop, pt x t g ∈ A := by
  have hab : s p ≠ s q := fun h => hne (s.injective h)
  have key : ∀ d : ℕ, ∀ g : W n, Cs - d ≤ g (s p) - g (s q) →
      ∀ᶠ t : ℕ in atTop, pt x t g ∈ A := by
    intro d
    induction d with
    | zero =>
      intro g hg
      exact (eventually_mem_chamber_of_wall_point hx hφ hpq (by simpa using hg)).mono fun t ht => hA _ ht
    | succ d ih =>
      intro g hg
      push_cast at hg
      have e1 := basisWeight_self (s p)
      have e2 := basisWeight_of_ne hab.symm
      have h1 := ih (g + er (s p)) (by
        simp only [Pi.add_apply, e1, e2]; linarith)
      have h2 : ∀ r, ∀ᶠ t : ℕ in atTop, r ≠ s p → pt x t (g + er (s p) - er r) ∈ A := by
        intro r
        by_cases hr : r = s p
        · exact Eventually.of_forall fun t h => absurd hr h
        · have e3 := basisWeight_of_ne (Ne.symm hr)
          have e4 := basisWeight_nonneg r (s q)
          have := ih (g + er (s p) - er r) (by
            simp only [Pi.add_apply, Pi.sub_apply, e1, e2, e3]; linarith)
          exact this.mono fun t ht _ => ht
      filter_upwards [h1, eventually_all.2 h2] with t t1 t2
      refine hcl _ (s p) ?_ ?_
      · rw [pt_add]; exact t1
      · intro r hr; rw [pt_add, pt_sub]; exact t2 r hr
  exact key (Cs - (g (s p) - g (s q))).toNat g (by omega)

theorem nat_add (w : W n) (i j : Fin n) (h : w i < 0) :
    ((w + er i) j).natAbs ≤ (w j).natAbs := by
  by_cases hj : j = i
  · subst hj; simp only [Pi.add_apply, basisWeight_self]; omega
  · simp [basisWeight_of_ne hj]

theorem nat_sub (w : W n) (i j : Fin n) (h : 0 < w i) :
    ((w - er i) j).natAbs ≤ (w j).natAbs := by
  by_cases hj : j = i
  · subst hj; simp only [Pi.sub_apply, basisWeight_self]; omega
  · simp [basisWeight_of_ne hj]

theorem sum_add (w : W n) (i : Fin n) (h : w i < 0) :
    ∑ j, ((w + er i) j).natAbs < ∑ j, (w j).natAbs :=
  Finset.sum_lt_sum (fun j _ => nat_add w i j h) ⟨i, Finset.mem_univ _, by
    simp only [Pi.add_apply, basisWeight_self]; omega⟩

theorem sum_sub (w : W n) (i : Fin n) (h : 0 < w i) :
    ∑ j, ((w - er i) j).natAbs < ∑ j, (w j).natAbs :=
  Finset.sum_lt_sum (fun j _ => nat_sub w i j h) ⟨i, Finset.mem_univ _, by
    simp only [Pi.sub_apply, basisWeight_self]; omega⟩

theorem abs_of_nat {a b : ℤ} {C : ℤ} (h : a.natAbs ≤ b.natAbs) (hb : |b| ≤ C) : |a| ≤ C := by
  rw [Int.abs_eq_natAbs] at hb ⊢
  omega

theorem cube_const {Y : ℤˣ → Set (W n)} {C₁ C : ℤ} {β₀ : W n} (hC : 0 ≤ C)
    (hs : ∀ β r e e', Gap C₁ β → β ∈ Y e → β - er r ∈ Y e' → e = e')
    (hg : ∀ w : W n, (∀ i, |w i| ≤ C) → Gap C₁ (β₀ + w))
    (hy : ∀ w : W n, (∀ i, |w i| ≤ C) → ∃ e, β₀ + w ∈ Y e) :
    ∃ e, Cube (Y e) C β₀ := by
  obtain ⟨e₀, h₀⟩ := hy 0 (fun _ => by simpa using hC)
  refine ⟨e₀, ?_⟩
  have key : ∀ N : ℕ, ∀ w : W n, (∀ i, |w i| ≤ C) → ∑ i, (w i).natAbs = N → β₀ + w ∈ Y e₀ := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w hw hN
      by_cases hz : w = 0
      · subst hz; exact h₀
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra h
        exact hz (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
      obtain ⟨e, he⟩ := hy w hw
      rcases lt_or_gt_of_ne hi with h | h
      · have hc : ∀ j, |(w + er i) j| ≤ C := fun j => abs_of_nat (nat_add w i j h) (hw j)
        have h1 := ih _ (hN ▸ sum_add w i h) (w + er i) hc rfl
        have h2 : β₀ + (w + er i) - er i = β₀ + w := by abel
        have h3 := hs _ i e₀ e (hg _ hc) h1 (by rw [h2]; exact he)
        rw [h3]; exact he
      · have hc : ∀ j, |(w - er i) j| ≤ C := fun j => abs_of_nat (nat_sub w i j h) (hw j)
        have h1 := ih _ (hN ▸ sum_sub w i h) (w - er i) hc rfl
        have h2 : β₀ + w - er i = β₀ + (w - er i) := by abel
        have h3 := hs _ i e e₀ (hg _ hw) he (by rw [h2]; exact h1)
        rw [← h3]; exact he
  exact fun w hw => key _ w hw rfl

theorem step {A : Set (W n)} {Y : ℤˣ → Set (W n)} {C₁ F : ℤ} {s s' : Perm (Fin n)}
    {φ : Fin n → ℤ} {p q : Fin n} (hs' : s' = s * swap p q)
    (hφ : ∀ k l, k < l → ¬ (k = p ∧ l = q) → 1 ≤ φ k - φ l) (hpq : φ p = φ q) (hne : p ≠ q)
    (hYA : ∀ e, Y e ⊆ A)
    (hcl : ∀ β a, β + er a ∈ A → (∀ r, r ≠ a → β + er a - er r ∈ A) → β ∈ A)
    (hAY : ∀ β ∈ A, Gap C₁ β → ∃ e, β ∈ Y e)
    (hs : ∀ β r e e', Gap C₁ β → β ∈ Y e → β - er r ∈ Y e' → e = e')
    (hF0 : 0 ≤ F)
    (hF : ∀ e s β₀, InChamberAtDepth s F β₀ → Cube (Y e) F β₀ → ∀ β, InChamberAtDepth s F β → β ∈ Y e)
    (h : ∃ e Cs, ∀ β, InChamberAtDepth s Cs β → β ∈ Y e) : ∃ e Cs, ∀ β, InChamberAtDepth s' Cs β → β ∈ Y e := by
  obtain ⟨e, Cs, hY⟩ := h
  obtain ⟨x, hxd⟩ : ∃ x : W n, x = fun i => φ (s.symm i) := ⟨_, rfl⟩
  have hx : ∀ k, x (s k) = φ k := by intro k; simp [hxd]
  have hs'p : s' p = s q := by simp [hs']
  have hs'q : s' q = s p := by simp [hs']
  have hx' : ∀ k, x (s' k) = φ k := by
    intro k
    by_cases h1 : k = p
    · subst h1; rw [hs'p, hx, hpq]
    by_cases h2 : k = q
    · subst h2; rw [hs'q, hx, hpq]
    rw [hs', Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, hx]
  have hall := all_ev hx hφ hpq hne hcl (fun β hb => hYA e (hY β hb))
  have hab : s p ≠ s q := fun h => hne (s.injective h)
  obtain ⟨C₂, hC₁, hCF⟩ : ∃ C₂, C₁ ≤ C₂ ∧ F ≤ C₂ := ⟨max C₁ F, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : W n, g₀ = fun i => (C₂ + 2 * F) * er (s q) i := ⟨_, rfl⟩
  have hlevel : ∀ w : W n, (∀ i, |w i| ≤ F) → C₂ ≤ (g₀ + w) (s' p) - (g₀ + w) (s' q) := by
    intro w hw
    have h1 := abs_le.1 (hw (s p))
    have h2 := abs_le.1 (hw (s q))
    simp only [hs'p, hs'q, Pi.add_apply, hg₀, basisWeight_self, basisWeight_of_ne hab]
    linarith [h1.1, h1.2, h2.1, h2.2]
  have hw : ∀ w ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (-F) F), ∀ᶠ t : ℕ in atTop,
      pt x t (g₀ + w) ∈ A ∧ InChamberAtDepth s' C₂ (pt x t (g₀ + w)) := by
    intro w hwm
    have hwF : ∀ i, |w i| ≤ F := fun i =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hwm i))
    exact (hall _).and (eventually_mem_chamber_of_wall_point hx' hφ hpq (hlevel w hwF))
  obtain ⟨t, ht⟩ := ((eventually_all_finset _).2 hw).exists
  have ht' : ∀ w : W n, (∀ i, |w i| ≤ F) →
      pt x t (g₀ + w) ∈ A ∧ InChamberAtDepth s' C₂ (pt x t (g₀ + w)) := fun w hwF =>
    ht w (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hwF i)))
  have hgap : ∀ w : W n, (∀ i, |w i| ≤ F) → Gap C₁ (pt x t g₀ + w) := fun w hwF => by
    rw [pt_add]; exact gap_of_chamber₂ (chamber_of_le_of_chamber hC₁ (ht' w hwF).2)
  obtain ⟨e', he'⟩ := cube_const (Y := Y) (β₀ := pt x t g₀) hF0 hs hgap (fun w hwF => by
    have := hgap w hwF
    rw [pt_add] at this ⊢
    exact hAY _ (ht' w hwF).1 this)
  refine ⟨e', F, hF e' s' (pt x t g₀) ?_ he'⟩
  have h0 := (ht' 0 (fun _ => by simpa using hF0)).2
  rw [add_zero] at h0
  exact chamber_of_le_of_chamber hCF h0

theorem fill_const {Y : ℤˣ → Set (W n)} (h : ∀ e, Fill (Y e)) : ∃ F : ℤ, 0 ≤ F ∧
    ∀ e s β₀, InChamberAtDepth s F β₀ → Cube (Y e) F β₀ → ∀ β, InChamberAtDepth s F β → β ∈ Y e := by
  have h' : ∀ e, ∃ C : ℤ, ∀ s β₀, InChamberAtDepth s C β₀ → Cube (Y e) C β₀ → ∀ β, InChamberAtDepth s C β → β ∈ Y e := h
  choose c hc using h'
  obtain ⟨F, hF⟩ := Finite.exists_le (fun e => |c e|)
  refine ⟨F, (abs_nonneg _).trans (hF 1), fun e s β₀ h1 h2 β h3 => ?_⟩
  have hle : c e ≤ F := (le_abs_self _).trans (hF e)
  exact hc e s β₀ (chamber_of_le_of_chamber hle h1) (cube_mono hle h2) β (chamber_of_le_of_chamber hle h3)

theorem exists_chamber_of_gap {C : ℤ} {β : W n} (h : Gap C β) : ∃ s, InChamberAtDepth s C β := by
  refine ⟨Tuple.sort (-β), fun i j hij => ?_⟩
  have h1 := Tuple.monotone_sort (-β) hij.le
  simp only [Function.comp, Pi.neg_apply] at h1
  have h2 := h (Tuple.sort (-β) i) (Tuple.sort (-β) j)
    (fun e => hij.ne ((Tuple.sort (-β)).injective e))
  rwa [abs_of_nonneg (by linarith)] at h2

end ChamberSortingFill
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open ChamberSortingFill

theorem cr : WallCrossingStatement := by
  intro n A Y C₁ hn hYA hcl hAY hs hFill hstart
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F, hF0, hF⟩ := fill_const hFill
  have good : ∀ s : Perm (Fin (m + 1)), ∃ e Cs, ∀ β, InChamberAtDepth s Cs β → β ∈ Y e := by
    intro s
    refine Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ m)
      s ?_ ?_
    · obtain ⟨β, h1, h2⟩ := hstart F
      exact ⟨1, F, hF 1 1 β h1 h2⟩
    · rintro x y ⟨i, rfl⟩ hx
      refine step (φ := fun k => -((k : ℕ) : ℤ) + if (i : ℕ) < (k : ℕ) then 1 else 0)
        rfl ?_ ?_ ?_ hYA hcl hAY hs hF0 hF hx
      · intro k l hkl hn
        have h1 : (k : ℕ) < (l : ℕ) := hkl
        have h2 : ¬ ((k : ℕ) = i ∧ (l : ℕ) = i + 1) := fun h =>
          hn ⟨Fin.ext (by simpa using h.1), Fin.ext (by simpa using h.2)⟩
        split_ifs <;> omega
      · simp
      · intro h
        have := congrArg Fin.val h
        simp at this
  choose e Cs hY using good
  obtain ⟨C, hC⟩ := Finite.exists_le Cs
  refine ⟨C, fun β hβ => ?_⟩
  obtain ⟨s, hs'⟩ := exists_chamber_of_gap hβ
  exact ⟨e s, hY s β (chamber_of_le_of_chamber (hC s) hs')⟩

end SchurFunctorLifts
end
end
