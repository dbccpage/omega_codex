import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Plane.Polynomials

open Function ParabolicBundle ParabolicStructure ValuedModule RankModule RealFiltration Filter
  Topology EuclideanCone Fintype MetricLattice Matrix OnePoint

namespace ModP.Plane

variable {K : Type} [Field K] {M : RankModule K} {ι Λ X Y Y' : Type} [Fintype ι] [Fintype Λ]
  [Fintype X] [Fintype Y] [Fintype Y'] {n q R : ℕ} {p : ℕ} [Fact p.Prime] [IsPrimeFieldClosure K p]

variable (n R) in
noncomputable def conditionCount (z : M.Filtration) : ℝ :=
  ∑ j ∈ .range (n + 1), (n + 1 - j : ℕ) * (1 - dim (z.step (R - j)))

theorem eventually_two_mul_conditionCount {z : M.Filtration} (hz : z.HasIntegerJumps R) :
    ∀ᶠ n in atTop, 2 * conditionCount n R z =
      (2 * n + 3) * (R - z.mean) - (‖z‖ ^ 2 + R * (R - 2 * z.mean)) := by
  filter_upwards [eventually_ge_atTop (2 * R)] with n large
  let d (j : ℕ) := dim (z.step (R - j))
  have count : conditionCount n R z = ∑ j ∈ .range (2 * R), (n + 1 - j) * (1 - d j) := calc
    _ = ∑ j ∈ .range (2 * R), (n + 1 - j : ℕ) * (1 - d j) := by
        refine Finset.eventually_constant_sum (fun j late => ?_) (by omega)
        simp [hz.isBounded.top (R - j) (by rify at late; linarith), dim_top]
    _ = _ := Finset.sum_congr rfl fun j early => by simp [show j ≤ n + 1 by grind]
  have split (j : ℕ) : 2 * ((n + 1 - j) * (1 - d j)) =
      (2 * n + 3 - 2 * R) * (1 - d j) + (2 * (R - j) - 1) - (2 * (R - j) - 1) * d j := by ring
  rw [count, Finset.mul_sum, hz.mean_eq_sum, hz.norm_sq_eq_sum]
  simp only [split, Finset.sum_sub_distrib _ (_ * d ·), Finset.sum_add_distrib,
    Finset.sum_range_two_mul_sub_sub_one, ← Finset.mul_sum]
  simp [d, val_eq_dim]
  ring

theorem eventually_two_mul_conditionCount_sub {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) {h : M.Filtration} (hh : h.HasIntegerJumps (∑ _ : ι, R))
    (mean : h.mean = ∑ v, (z v).mean) : ∀ᶠ n in atTop,
    2 * (∑ v, conditionCount n R (z v) - conditionCount n (∑ _ : ι, R) h) =
      ‖h‖ ^ 2 - ∑ v, ‖z v‖ ^ 2 + (card ι - 1) * ∑ v, R * (R - 2 * (z v).mean) := by
  filter_upwards [eventually_all.2 fun v => eventually_two_mul_conditionCount (hz v),
    eventually_two_mul_conditionCount hh] with n members total
  rw [mul_sub, Finset.mul_sum, total, mean]
  simp [members, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sum_codim_eq_conditionCount (ν : ι ↪ OnePoint K) (s : OnePoint K) {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) :
    ∑ d ∈ .range (q + 1), (d + 1 - dim (parabolicSections ν z (fun _ => R) (d + 1))) =
      conditionCount q (∑ _ : ι, R) (harderNarasimhanFibre ν z s) := by
  let D : ParabolicStructure M ι := ⟨ν, z, _, hz⟩
  let a (j : ℕ) := dim ((harderNarasimhanFibre ν z s).step ((∑ _ : ι, R : ℕ) - j))
  have sections (e) : dim (parabolicSections ν z (fun _ => R) e) = ∑ j ∈ .range e, a j := by
    simpa only [← harderNarasimhanFibre_eq_harderNarasimhanAt (p := p)] using! D.dim_sections_eq_sum s e
  calc _ = ∑ d ∈ .range (q + 1), ∑ j ∈ .range (d + 1), (1 - a j) := by simp [sections]
    _ = _ := by
        rw [Finset.sum_range_diag_flip _ fun j _ => 1 - a j]
        simp only [conditionCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul, a]

theorem relVal_sub_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R)
    (c : ℕ) :
    relVal x y - c ≤ ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
  have le : y ≤ y.translate c := le_translate_of_nonneg y c.cast_nonneg
  have meet : (x ⊓ y.translate c).HasIntegerJumps R :=
    ⟨fun a => by simp [step_inf, step_translate, hx.step_ceil, ← hy.step_ceil (a - c)],
      le_inf hx.isBounded.1 (hy.isBounded.1.trans le), inf_le_of_left_le hx.isBounded.2⟩
  have raised : relVal (y.translate c) y = c := by simp [relVal, le, val_eq_mean, mean_translate]
  have sum_eq : relVal x (y.translate c) =
      ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
    simpa [step_inf, step_translate, relVal, sub_right_comm] using hx.relVal_eq_sum meet
  linarith [relVal_triangle x (y.translate c) y]

theorem eventually_relVal_sq_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R)
    (hy : y.HasIntegerJumps R) (N : ℕ) : ∀ᶠ n in atTop, relVal x y ^ 2 / (N + 1) / 4 ≤
      ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d),
        relVal (x.step (R - d)) (y.step (R - i * N - d)) := by
  let gap (d i : ℕ) := relVal (x.step (R - d)) (y.step (R - i * N - d))
  set r := relVal x y
  let m := ⌈r / 2 / (N + 1)⌉₊
  have half (i) (mem : i ∈ Finset.range m) : r / 2 ≤ ∑ d ∈ .range (2 * R), gap d i := calc
    _ ≤ r - i * N := by
        linarith [(lt_div_iff₀ (by positivity)).1 (Nat.lt_ceil.1 (Finset.mem_range.1 mem)),
          i.cast_nonneg (α := ℝ)]
    _ ≤ _ := by simpa only [Nat.cast_mul] using relVal_sub_le_sum hx hy (i * N)
  filter_upwards [eventually_ge_atTop (2 * R + m)] with n large
  calc _ = r / 2 / (N + 1) * (r / 2) := by ring
    _ ≤ m * (r / 2) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (div_nonneg (relVal_nonneg ..) zero_le_two)
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range m, gap d i := by
        simpa [Finset.sum_comm (t := .range m)] using Finset.sum_le_sum half
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range (n + 1 - d), gap d i := by
        gcongr <;> grind [relVal_nonneg]
    _ ≤ _ := by gcongr <;> grind [Finset.sum_nonneg, relVal_nonneg]

variable (n R) in
noncomputable def Line.sections (ℓ : Line K) (z : M.Filtration) : M.Sub (Exponent n) :=
  ⨅ j : Fin (n + 1), ((z.step (R - j)).pow _).comap (ℓ.frame.slice n (n - j))

theorem Line.relVal_sections_le_conditionCount_sub {ℓ : Line K} {P : ι → Point K}
    {t : ι → OnePoint K} (distinct : Injective fun v => (P v, t v))
    (through : ∀ v, (P v).through (t v) = ℓ) (large : card ι * (q + 1) + q ≤ n)
    {z : M.Filtration} {C : M.Sub (Exponent n)} (parts : ∀ v, ∀ d ≤ q,
      C ≤ (parabolicSectionsAt (t v) z R (d + 1)).comap ((P v).frame.slice n d)) :
    relVal C (ℓ.sections n R z) ≤ conditionCount n R z - card ι * conditionCount q R z := by
  let ν : ι ↪ OnePoint K := ⟨fun v => (P v).position (t v), fun v w eq =>
    distinct (injective_position_through (Prod.ext eq (by simp only [through])))⟩
  let S (j : ℕ) := z.step (R - j)
  let A (j : ℕ) := ((S j).pow _).comap (jointJetMatrix ν (fun _ => q + 1 - j) (n - j + 1))
  have slice (j : Fin (n + 1)) : C.map (ℓ.frame.slice n (n - j)) ≤ A j := by
    refine Sub.map_le_iff_forall_onTuples_mem.2 fun G hG => Sub.mem_comap.2
      (Sub.mem_box.2 fun ⟨v, i⟩ => ?_)
    have part : moduleJet (t v) (((P v).frame.slice n (i + j)).onTuples _ G) j ∈
        (S j).toSubmodule :=
      jet_mem_of_mem_parabolicSectionsAt (Sub.mem_comap.1 (parts v (i + j) (by omega) hG)) j
    rwa [jet_slice_point_eq_jet_slice_line _ G _ _ (n - j) i j, through] at part
  have codim (j : Fin (n + 1)) : dim (A j) - dim ((S j).pow (Fin (n - j + 1))) =
      (n + 1 - j : ℕ) * (1 - dim (S j)) - card ι * ((q + 1 - j : ℕ) * (1 - dim (S j))) := by
    have few : ∑ _ : ι, (q + 1 - j) ≤ n - j + 1 := by
      obtain late | early := lt_or_ge q j
      · simp [Nat.sub_eq_zero_of_le late]
      · grw [Nat.sub_le (q + 1)]
        simp
        omega
    simp [A, dim_comap_jointJetMatrix ν few, dim_pow, Nat.sub_add_comm j.is_le]
    ring
  calc _ ≤ ∑ j : Fin (n + 1), (dim (A j) - dim ((S j).pow (Fin (n - j + 1)))) :=
        relVal_iInf_comap_le slice fun j => Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..)
    _ = conditionCount n R z -
        card ι * ∑ j ∈ .range (n + 1), (q + 1 - j : ℕ) * (1 - dim (S j)) := by
        simp only [codim, conditionCount, Finset.sum_range, Finset.sum_sub_distrib,
          Finset.mul_sum, S]
    _ = _ := by
        congr 2
        exact Finset.eventually_constant_sum (fun j late => by simp [Nat.sub_eq_zero_of_le late])
          (by omega)

variable {s t : OnePoint K}

theorem eq_zero_of_raySlice_eq_zero {G : Exponent n → M.Carrier}
    (zero : ∀ e ≤ n, raySlice t G e = 0) : G = 0 := by
  ext1 ⟨d, i⟩
  have part : ((Point.frame (K := K) ∞).slice n d).onTuples _ G = 0 :=
    eq_zero_of_moduleJet_eq_zero t fun j _ => by
      rw [jet_slice_point_eq_jet_slice_line t G ∞ d (n - j) (d - j) j (by omega)]
      simp [Point.through, moduleJet, zero]
  simpa [slice_origin] using congrFun part i

theorem sum_sub_dim_le_relVal_of_leading_mem {A : M.Sub (Exponent n)} {V : ℕ → ℕ → M.Sub Unit}
    (leading : ∀ G ∈ A, ∀ d i, d + i ≤ n → (∀ e ≤ n, d + i < e → raySlice t G e = 0) →
      (∀ i' < i, moduleJet s (raySlice t G (d + i)) i' = 0) →
      moduleJet s (raySlice t G (d + i)) i ∈ (V d i).toSubmodule) :
    ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (V d i)) ≤ relVal ⊤ A := by
  let row (c : Exponent n) := jetRow s (c.1 + 1) c.2 * (Line.frame (.inl t)).slice n c.1
  have reads (G) (c) : (row c).onTuples M.Carrier G () = moduleJet s (raySlice t G c.1) c.2 := by
    simp [row, onTuples_mul]
  have dim_le : dim A ≤ ∑ c : Exponent n, dim (V (c.1 - c.2) c.2) := by
    refine dim_le_sum_of_last_nonzero_mem (fun c => toLex (c.1.1, OrderDual.toDual c.2.1)) row ?_ ?_
    · rintro G hG ⟨⟨e, _⟩, ⟨i, lt⟩⟩ earlier
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt_succ lt : i ≤ e)
      have zero (e i') (le : i' ≤ e ∧ e ≤ n) (lex : d + i < e ∨ d + i = e ∧ i' < i) :
          moduleJet s (raySlice t G e) i' = 0 :=
        (reads ..).symm.trans
          (earlier ⟨⟨e, by omega⟩, ⟨i', by grind⟩⟩ (Prod.Lex.toLex_lt_toLex.2 lex))
      have across (e) (le : e ≤ n) (lt : d + i < e) : raySlice t G e = 0 :=
        eq_zero_of_moduleJet_eq_zero s fun i' _ => zero e i' (by omega) (.inl lt)
      have along (i') (lt : i' < i) : moduleJet s (raySlice t G (d + i)) i' = 0 :=
        zero _ i' (by omega) (.inr ⟨rfl, lt⟩)
      simpa [reads] using leading G hG d i (by omega) across along
    · refine fun G _ zero => eq_zero_of_raySlice_eq_zero (t := t) fun e le => ?_
      exact eq_zero_of_moduleJet_eq_zero s fun i lt =>
        (reads ..).symm.trans (zero ⟨⟨e, by omega⟩, ⟨i, lt⟩⟩)
  calc _ = ∑ e ∈ .range (n + 1), ∑ i ∈ .range (e + 1), (1 - dim (V (e - i) i)) := by
        rw [Finset.sum_range_diag_flip _ fun i d => 1 - dim (V d i)]
        exact Finset.sum_comm' (by grind)
    _ = dim (⊤ : M.Sub (Exponent n)) - ∑ c : Exponent n, dim (V (c.1 - c.2) c.2) := by
        simp [dim_top, sum_sigma, Finset.sum_range]
    _ ≤ relVal ⊤ A := by grw [← dim_le, relVal_of_ge le_top, val_eq_dim, val_eq_dim]

structure Pencil (ℓ : Λ → Line K) where
  centre : Point K
  {ι : Type}
  [fintype : Fintype ι]
  line : ι → Λ
  direction : ι ↪ OnePoint K
  through_eq (v) : centre.through (direction v) = ℓ (line v)

attribute [instance] Pencil.fintype

variable {ℓ : Λ → Line K} {z : Λ → M.Filtration} (hz : ∀ l, (z l).HasIntegerJumps R)

local notation "𝓔" n:max => ⨅ l, Line.sections n R (ℓ l) (z l)

omit [Fintype Λ] in
theorem Pencil.injective_line (P : Pencil ℓ) : Injective P.line := fun v w eq =>
  P.direction.injective (P.centre.injective_through (by rw [P.through_eq, P.through_eq, eq]))

local notation "Γ[" P "]" =>
  parabolicSections (Pencil.direction P) (z ∘ Pencil.line P) fun _ => (R : ℝ)

theorem Pencil.slice_mem_parabolicSections (P : Pencil ℓ) {G} (hG : G ∈ 𝓔 n) {d : ℕ} (le : d ≤ n) :
    (P.centre.frame.slice n d).onTuples M.Carrier G ∈ Γ[P] (d + 1) := by
  refine mem_parabolicSections.2 fun v j _ => ?_
  have values : ((ℓ (P.line v)).frame.slice n (n - j)).onTuples M.Carrier G ∈
      ((z (P.line v)).step (R - j)).pow _ :=
    Sub.mem_comap.1 (mem_iInf.1 (mem_iInf.1 hG _) ⟨j, by omega⟩)
  rw [jet_slice_point_eq_jet_slice_line _ G _ d (n - j) (d - j) j, P.through_eq]
  exact onTuples_apply_mem fun k _ => Sub.mem_box.1 values k

variable (ℓ X) in
structure Crossings where
  pencil : X → Pencil ℓ
  injective_centre : Injective fun x => (pencil x).centre
  meets : Pairwise fun l l' => ∃ x v v', (pencil x).line v = l ∧ (pencil x).line v' = l'

variable (C : Crossings X ℓ)

local notation "P" => C.pencil

theorem Crossings.sum_card_sub_one_mul_sum (f : Λ → ℝ) :
    ∑ x, (card (P x).ι - 1) * ∑ v, f ((P x).line v) = (card Λ - 1) * ∑ l, f l := by
  classical
  have pairs {ι : Type} [Fintype ι] (g : ι → ℝ) :
      (card ι - 1) * ∑ v, g v = ∑ w : ι × ι with w.1 ≠ w.2, g w.1 := by
    rw [Finset.sum_filter, sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Finset.sum_ite, Finset.filter_ne, Nat.cast_pred (card_pos_iff.2 ⟨v⟩)]
  simp only [pairs, Finset.sum_sigma']
  refine Finset.sum_bij (fun φ _ => φ.2.map (P φ.1).line (P φ.1).line) ?_ ?_ ?_ fun _ _ => rfl
  · simp [(Pencil.injective_line _).eq_iff]
  · rintro ⟨x, v, w⟩ ne ⟨x', v', w'⟩ - eq
    obtain ⟨first, second⟩ := Prod.mk.inj eq
    obtain rfl : x = x' := C.injective_centre <| Point.eq_of_through_eq
      ((P x).direction.injective.ne (by simpa using ne))
      (by rw [Pencil.through_eq, first, Pencil.through_eq])
      (by rw [Pencil.through_eq, second, Pencil.through_eq])
    rw [(P x).injective_line first, (P x).injective_line second]
  · rintro ⟨l, l'⟩ ne
    obtain ⟨x, v, v', rfl, rfl⟩ := C.meets (by simpa using ne)
    exact ⟨⟨x, v, v'⟩, by simpa [(P x).injective_line.eq_iff] using ne, rfl⟩

variable (q R z) in
theorem Crossings.eventually_relVal_le_conditionCount : ∀ᶠ n in atTop,
    relVal ⊤ (𝓔 n) ≤ ∑ l, conditionCount n R (z l) -
      ∑ x, (∑ v, conditionCount q R (z ((P x).line v)) -
        ∑ d ∈ .range (q + 1), (d + 1 - dim (Γ[P x] (d + 1)))) := by
  classical
  let On (l) := {φ : Σ x, (P x).ι // (P φ.1).line φ.2 = l}
  filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (card (On l) * (q + 1) + q)]
    with n large
  let A := ⨅ c : X × Fin (q + 1), (Γ[P c.1] (c.2 + 1)).comap ((P c.1).centre.frame.slice n c.2)
  have points : relVal ⊤ A ≤ ∑ x, ∑ d ∈ .range (q + 1), (d + 1 - dim (Γ[P x] (d + 1))) := by
    grw [relVal_iInf_comap_le (fun _ => le_top) fun _ => le_top]
    simp [Finset.sum_range, sum_prod_type, dim_top, -Finset.sum_const]
  have lines (l) : relVal A ((ℓ l).sections n R (z l)) ≤
      conditionCount n R (z l) - card (On l) * conditionCount q R (z l) := by
    have injective : Injective fun φ : On l => ((P φ.1.1).centre, (P φ.1.1).direction φ.1.2) := by
      rintro ⟨⟨x, v⟩, _⟩ ⟨⟨x', v'⟩, _⟩ eq
      obtain rfl : x = x' := C.injective_centre (congrArg Prod.fst eq)
      obtain rfl : v = v' := by simpa using eq
      rfl
    refine Line.relVal_sections_le_conditionCount_sub injective
      (fun φ => by rw [Pencil.through_eq, φ.2]) (large l) ?_
    rintro ⟨φ, rfl⟩ d le
    exact iInf_le_of_le (φ.1, ⟨d, by omega⟩) (Sub.comap_mono _ (iInf_le _ φ.2))
  have flags : ∑ l, card (On l) * conditionCount q R (z l) =
      ∑ x, ∑ v, conditionCount q R (z ((P x).line v)) := by
    simpa [sum_sigma] using
      sum_fiberwise' (fun φ : Σ x, (P x).ι => (P φ.1).line φ.2) (conditionCount q R <| z ·)
  calc _ ≤ relVal ⊤ A + ∑ l, relVal A ((ℓ l).sections n R (z l)) := by
        grw [relVal_triangle _ A, ← Finset.inf_univ_eq_iInf, relVal_finset_inf_le_sum]
    _ ≤ _ := by
        grw [points, lines, Finset.sum_sub_distrib, Finset.sum_sub_distrib, flags]
        linarith

variable (ℓ) in
structure Transversal (t : OnePoint K) (μ : Y ↪ OnePoint K) where
  pencil : Y → Pencil ℓ
  notMem_range : .inl t ∉ Set.range ℓ
  centre_eq (y) : (pencil y).centre = (μ y).map (t, ·)
  cover (l) : ∃ y v, (pencil y).line v = l

variable {t' : OnePoint K} {μ : Y ↪ OnePoint K} {μ' : Y' ↪ OnePoint K} (L : Transversal ℓ t μ)
  (L' : Transversal ℓ t' μ')

local notation "Q" => L.pencil

local notation "τ" y:max => OnePoint.elim (μ y) t fun _ => ∞

namespace Transversal

omit [Fintype Λ] [Fintype Y] in
theorem through_eq (y) :
    (Q y).centre.through (τ y) = .inl t ∧ (Q y).centre.position (τ y) = μ y := by
  rw [L.centre_eq]
  exact (μ y).rec ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩

omit [Fintype Λ] [Fintype Y] in
theorem notMem_range_direction (y) : τ y ∉ Set.range (Q y).direction := fun ⟨v, eq⟩ =>
  L.notMem_range ⟨_, by rw [← (Q y).through_eq v, eq, (L.through_eq y).1]⟩

theorem sum_sum_line_eq {A : Type} [AddCommMonoid A] (f : Λ → A) :
    ∑ y, ∑ v, f ((Q y).line v) = ∑ l, f l := by
  rw [← sum_sigma']
  refine Bijective.sum_comp (e := fun φ : Σ y, (Q y).ι => (Q φ.1).line φ.2) ⟨?_, ?_⟩ f
  · rintro ⟨y, v⟩ ⟨y', v'⟩ (eq : (Q y).line v = (Q y').line v')
    have centre : (Q y).centre = (Q y').centre := Point.eq_of_through_eq
      (fun eq => L.notMem_range_direction y ⟨v, eq⟩)
      (by rw [Pencil.through_eq, eq, Pencil.through_eq])
      ((L.through_eq y).1.trans (L.through_eq y').1.symm)
    rw [L.centre_eq, L.centre_eq] at centre
    obtain rfl : y = y' := μ.injective (Option.map_injective (Prod.mk_right_injective t) centre)
    rw [(Q y).injective_line eq]
  · simpa [Surjective] using L.cover

end Transversal

variable (z) in
noncomputable def Transversal.weight (y : Y) : M.Filtration :=
  harderNarasimhanFibre (Q y).direction (z ∘ (Q y).line) (τ y)

local notation "ρ" => (∑ _ : Λ, R : ℕ)
local notation "h" z:max => harderNarasimhanFibre μ (L.weight z) s
local notation "h'" z:max => harderNarasimhanFibre μ' (L'.weight z) s

namespace Transversal

include hz in
theorem hasIntegerJumps : (h z).HasIntegerJumps (ρ) := by
  rw [← L.sum_sum_line_eq]
  exact hasIntegerJumps_harderNarasimhanFibre _ _ fun _ =>
    hasIntegerJumps_harderNarasimhanFibre _ _ fun _ => hz _

variable {G : Exponent n → M.Carrier} {d e i k : ℕ}

theorem raySlice_mem_parabolicSections (hG : G ∈ 𝓔 n) (le : e + k ≤ n)
    (across : ∀ e' ≤ n, e + k < e' → raySlice t G e' = 0) :
    raySlice t G e ∈
      parabolicSections μ (L.weight z) (fun y => (R - k) * card (Q y).ι) (e + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine mem_parabolicSections.2 fun y a _ => ?_
  let g := ((Q y).centre.frame.slice _ (a + k + j)).onTuples _ G
  have g_mem : g ∈ Γ[Q y] (a + k + j + 1) := (Q y).slice_mem_parabolicSections hG (by omega)
  have jet_eq (b e' a') (orders : a' + b = a + k + j ∧ e' + b = e + k + j) :
      moduleJet (τ y) g b = moduleJet (μ y) (raySlice t G e') a' := by
    simpa only [L.through_eq] using
      jet_slice_point_eq_jet_slice_line (τ y) G (Q y).centre _ e' a' b (by omega)
  have lower (b) (lt : b < j) : moduleJet (τ y) g b = 0 := by
    rw [jet_eq b (e + k + j - b) (a + k + j - b) (by omega), across _ (by omega) (by omega)]
    simp [moduleJet]
  rw [← jet_eq (k + j) e a (by omega)]
  simpa [sub_mul, mul_comm] using! jet_mem_step_harderNarasimhanFibre (L.notMem_range_direction y)
    (I := .univ) (by simp) g_mem lower

variable (off : s ∉ Set.range μ)
include off

theorem jet_raySlice_mem_step (hG : G ∈ 𝓔 n) (k : ℕ) (le : d + i + k ≤ n)
    (across : ∀ e ≤ n, d + i + k < e → raySlice t G e = 0)
    (along : ∀ i' < i, moduleJet s (raySlice t G (d + i)) i' = 0) :
    moduleJet s (raySlice t G (d + i)) i ∈ ((h z).step (ρ - k * card Λ - d)).toSubmodule := by
  have levels : ∑ y, (R - k : ℝ) * card (Q y).ι = ρ - k * card Λ := by
    simpa [mul_comm, sub_mul] using L.sum_sum_line_eq fun _ => (R - k : ℝ)
  simpa [levels] using! jet_mem_step_harderNarasimhanFibre off (I := .univ) (k := 0) (by simp)
    (L.raySlice_mem_parabolicSections hG le across) along

end Transversal

variable (eq_or_axes : t = t' ∨ s = ∞ ∧ s(t, t') = s(.some 0, ∞)) (off : s ∉ Set.range μ)
  (off' : s ∉ Set.range μ')

include eq_or_axes off off' in
theorem leading_jet_mem_inf {G : Exponent n → M.Carrier} (hG : G ∈ 𝓔 n) (d i : ℕ) (le : d + i ≤ n)
    (across : ∀ e ≤ n, d + i < e → raySlice t G e = 0)
    (along : ∀ i' < i, moduleJet s (raySlice t G (d + i)) i' = 0) :
    moduleJet s (raySlice t G (d + i)) i ∈
      ((h z).step (ρ - d) ⊓ (h' z).step (ρ - i * card Λ - d)).toSubmodule := by
  refine Sub.mem_inf.2
    ⟨by simpa using! L.jet_raySlice_mem_step off hG (k := 0) le across along, ?_⟩
  change moduleJet s (raySlice t G (d + i)) i ∈ ((h' z).step (ρ - i * card Λ - d)).toSubmodule
  obtain rfl | ⟨rfl, axes⟩ := eq_or_axes
  ·
    exact (harderNarasimhanFibre μ' (L'.weight z) s).antitone_step (by grw [← i.zero_le])
      (L'.jet_raySlice_mem_step off' hG (k := 0) le across along)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [jet_raySlice_eq_of_axes G axes (d + i) (d + j) i j]
  have lower (j') (lt : j' < j) : moduleJet (∞ : OnePoint K) (raySlice t' G (d + j)) j' = 0 := by
    rw [← jet_raySlice_eq_of_axes G axes (d + i + j - j') (d + j) i j',
      across _ (by omega) (by omega)]
    simp [moduleJet]
  exact L'.jet_raySlice_mem_step off' hG (k := i) (by omega) (fun _ _ _ => by omega) lower

include hz eq_or_axes off off' in
theorem eventually_conditionCount_add_le_relVal : ∀ᶠ n in atTop,
    conditionCount n (ρ) (h z) + relVal (h z) (h' z) ^ 2 / (card Λ + 1) / 4 ≤ relVal ⊤ (𝓔 n) := by
  let S (d : ℕ) := (h z).step (ρ - d)
  let S' (d i : ℕ) := (h' z).step (ρ - i * card Λ - d)
  filter_upwards [eventually_relVal_sq_le_sum (L.hasIntegerJumps hz) (L'.hasIntegerJumps hz)
    (card Λ)] with n gaps
  calc _ ≤ ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (S d ⊓ S' d i)) := by
        grw [gaps]
        simp [conditionCount, relVal, val_eq_dim, S, S', mul_sub]
    _ ≤ relVal ⊤ (𝓔 n) := sum_sub_dim_le_relVal_of_leading_mem fun _ =>
        leading_jet_mem_inf L L' eq_or_axes off off'

variable (z)

noncomputable def Pencil.excess (A : Pencil ℓ) : ℝ :=
  ‖harderNarasimhanFiltration₂ A.direction (z ∘ A.line)‖ ^ 2 - ∑ v, ‖z (A.line v)‖ ^ 2

noncomputable def Crossings.chernNumber : ℝ := ∑ l, ‖z l‖ ^ 2 + ∑ x, (P x).excess z

theorem Transversal.mean_harderNarasimhanFibre : (h z).mean = ∑ l, (z l).mean := by
  simpa only [weight, ParabolicBundle.mean_harderNarasimhanFibre] using! L.sum_sum_line_eq (z · |>.mean)

omit [Fintype Λ] in
variable (M s) in
theorem Transversal.eventually_inv_smul : ∀ᶠ k : ℕ in atTop, ∀ z : Λ → M.Filtration,
    letI c := (p ^ k.factorial : NNReal)⁻¹
    h (c • z ·) = c • h z := by
  filter_upwards [eventually_harderNarasimhanFibre_inv_smul μ s,
    eventually_all.2 fun y => eventually_harderNarasimhanFibre_inv_smul (Q y).direction (τ y)]
    with k along across z
  rw [← along]
  exact congrArg (harderNarasimhanFibre μ · s) (funext fun y => across y _)

namespace Crossings

include eq_or_axes off off'

variable {z} in
include hz in
theorem relVal_sq_le_mul_sub_chernNumber_of_hasIntegerJumps :
    relVal (h z) (h' z) ^ 2 / (card Λ + 1) ≤ 2 * (‖h z‖ ^ 2 - C.chernNumber z) := by
  let b (l) := R * (R - 2 * (z l).mean)
  let saving (q x) := ∑ v, conditionCount q R (z ((P x).line v)) -
    ∑ d ∈ .range (q + 1), (d + 1 - dim (Γ[P x] (d + 1)))
  have point (x) : ∀ᶠ q in atTop,
      2 * saving q x = (P x).excess z + (card (P x).ι - 1) * ∑ v, b ((P x).line v) := by
    have jumps (v) : ((z ∘ (P x).line) v).HasIntegerJumps R := hz _
    simp only [saving, sum_codim_eq_conditionCount _ s jumps, Pencil.excess,
      ← norm_harderNarasimhanFibre _ _ s]
    exact eventually_two_mul_conditionCount_sub jumps (hasIntegerJumps_harderNarasimhanFibre _ _ jumps)
      (mean_harderNarasimhanFibre ..)
  obtain ⟨q, point⟩ := (eventually_all.2 point).exists
  have points : 2 * ∑ x, saving q x = ∑ x, (P x).excess z + (card Λ - 1) * ∑ l, b l := by
    simp only [← C.sum_card_sub_one_mul_sum, Finset.mul_sum _ _ (2 : ℝ), point,
      Finset.sum_add_distrib]
  have lines : ∀ᶠ n in atTop, 2 * (∑ l, conditionCount n R (z l) - conditionCount n (ρ) (h z)) =
      ‖h z‖ ^ 2 - ∑ l, ‖z l‖ ^ 2 + (card Λ - 1) * ∑ l, b l :=
    eventually_two_mul_conditionCount_sub hz (L.hasIntegerJumps hz) (L.mean_harderNarasimhanFibre z)
  have counts : ∀ᶠ n in atTop,
      conditionCount n (ρ) (h z) + relVal (h z) (h' z) ^ 2 / (card Λ + 1) / 4 ≤
        ∑ l, conditionCount n R (z l) - ∑ x, saving q x :=
    EventuallyLE.trans (eventually_conditionCount_add_le_relVal hz L L' eq_or_axes off off')
      (C.eventually_relVal_le_conditionCount q R z)
  obtain ⟨n, lines, counts⟩ := (lines.and counts).exists
  rw [chernNumber]
  linarith only [counts, points, lines]

theorem relVal_sq_le_mul_sub_chernNumber :
    relVal (h z) (h' z) ^ 2 / (card Λ + 1) ≤ 2 * (‖h z‖ ^ 2 - C.chernNumber z) := by
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    exact C.relVal_sq_le_mul_sub_chernNumber_of_hasIntegerJumps jumps L L' eq_or_axes off off'
  | scale =>
    filter_upwards [L.eventually_inv_smul M s, L'.eventually_inv_smul M s,
      eventually_all.2 fun x => eventually_harderNarasimhanFibre_inv_smul (M := M) (P x).direction s]
      with k ray ray' points w le
    set c := (p ^ k.factorial : NNReal)⁻¹
    have chern : C.chernNumber (c • w ·) = c ^ 2 * C.chernNumber w := by
      simp only [chernNumber, Pencil.excess, ← norm_harderNarasimhanFibre _ _ s, comp_def, points,
        EuclideanCone.norm_smul, mul_pow, ← Finset.mul_sum, ← mul_sub, ← mul_add]
    rw [ray, ray', chern, relVal_smul, EuclideanCone.norm_smul]
    linear_combination (c : ℝ) ^ 2 * le
  | closed =>
    unfold chernNumber Pencil.excess Transversal.weight
    simp only [relVal, val_eq_mean, ← inner_indicator_top, EuclideanCone.norm_def]
    exact isClosed_le (by fun_prop) (by fun_prop)

omit eq_or_axes off off'

theorem chernNumber_le : C.chernNumber z ≤ ‖harderNarasimhanFiltration₂ μ (L.weight z)‖ ^ 2 := by
  obtain ⟨s, off⟩ := (Set.finite_range μ).exists_notMem
  have slack := C.relVal_sq_le_mul_sub_chernNumber z L L (.inl rfl) off off
  simpa [relVal_eq_zero_iff.2, norm_harderNarasimhanFibre] using slack

theorem harderNarasimhanFibre_eq_of_norm_sq_le_chernNumber (axes : s(t, t') = s(.some 0, ∞))
    (off : ∞ ∉ Set.range μ)
    (off' : ∞ ∉ Set.range μ') (tight : ‖harderNarasimhanFiltration₂ μ (L.weight z)‖ ^ 2 ≤ C.chernNumber z) :
    harderNarasimhanFibre μ (L.weight z) ∞ = harderNarasimhanFibre μ' (L'.weight z) ∞ := by
  refine eq_of_le_of_mean_le (relVal_eq_zero_iff.1 ((sq_nonpos_iff _).1 ?_))
    (by simp [Transversal.mean_harderNarasimhanFibre])
  have slack := C.relVal_sq_le_mul_sub_chernNumber z L L' (.inr ⟨rfl, axes⟩) off off'
  grw [norm_harderNarasimhanFibre, tight, div_le_iff₀ (by positivity)] at slack
  simpa using slack

end Crossings

end ModP.Plane
