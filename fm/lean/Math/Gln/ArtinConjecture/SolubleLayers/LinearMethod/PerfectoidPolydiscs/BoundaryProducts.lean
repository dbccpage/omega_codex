import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Wall
variable {p : ℕ} [Fact p.Prime] {R S ι : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {Z C : Set (Pt p R)} {x : Pt p R} {φ ψ κ : AlexanderSpanierDeRhamCochain p R} {k l : ℤ} {g g' : Pt p R → ℂ_[p]}

def con (x : Pt p R) : RingCon (AlexanderSpanierDeRhamCochain p R) :=
  (TwoSidedIdeal.mk' (deRhamComplex.null x : Set (AlexanderSpanierDeRhamCochain p R)) (zero_mem _) add_mem neg_mem (AlexanderSpanierDeRhamCochain.mul_null _) (AlexanderSpanierDeRhamCochain.null_mul · _)).ringCon
def Stalk (x : Pt p R) : Type := (con x).Quotient
instance : Ring (Stalk x) := inferInstanceAs (Ring (con x).Quotient)
instance : Algebra ℂ_[p] (Stalk x) := inferInstanceAs (Algebra ℂ_[p] (con x).Quotient)
def germ (x : Pt p R) : AlexanderSpanierDeRhamCochain p R →ₐ[ℂ_[p]] Stalk x := (con x).mkₐ ℂ_[p]
theorem germ_eq : germ x φ = germ x ψ ↔ φ - ψ ∈ deRhamComplex.null x := (con x).eq
theorem germ_eq_zero : germ x φ = 0 ↔ φ ∈ deRhamComplex.null x := by simpa using germ_eq (x := x) (φ := φ) (ψ := 0)
theorem germ_D (h : germ x φ = germ x ψ) : germ x (AlexanderSpanierDeRhamCochain.D φ) = germ x (AlexanderSpanierDeRhamCochain.D ψ) := by
  rw [germ_eq, ← map_sub]; exact isSoft_deRham.d_null _ _ (germ_eq.1 h)

theorem germ_step (h : g =ᶠ[𝓝 x] g') : germ x (AlexanderSpanierDeRhamCochain.step g) = germ x (AlexanderSpanierDeRhamCochain.step g') :=
  germ_eq.2 ⟨_, h, fun y hy l _ => by
    have : (AlexanderSpanierDeRhamCochain.step g).val y l = (AlexanderSpanierDeRhamCochain.step g').val y l := by
      cases l
      exacts [congrArg (algebraMap ℂ_[p] _) hy, rfl]
    rw [AlexanderSpanierCochain₃.val_sub, this, sub_self]; exact zero_mem _⟩
theorem germ_const {c : ℂ_[p]} (h : ∀ᶠ y in 𝓝 x, g y = c) : germ x (AlexanderSpanierDeRhamCochain.step g) = c • 1 := by
  rw [germ_step (g' := c • 1) (h.mono fun y hy => by simpa using hy), map_smul, map_smul, map_one, map_one]

theorem step_deg (h : (Set.range g).Finite) : AlexanderSpanierDeRhamCochain.step g ∈ deRhamComplex.deg 0 := by
  refine ⟨⟨_, (h.image (algebraMap ℂ_[p] _)).insert 0, fun y l => ?_⟩, fun y l => ?_⟩ <;> cases l
  · exact .inr ⟨_, ⟨y, rfl⟩, rfl⟩
  · exact .inl rfl
  · show algebraMap ℂ_[p] _ (g y) ∈ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, [], by simp, by simp⟩)
  · exact zero_mem _
theorem step_reg (g : Pt p R → ℂ_[p]) : AlexanderSpanierDeRhamCochain.step g ∈ deRhamComplex.reg x := ⟨_, univ_mem, fun y _ l _ => by
  cases l
  · refine fun L => ⟨_, univ_mem, fun ε hε => ⟨MvPolynomial.C (L 1 * g y), 1, fun u _ => ?_⟩⟩
    have : Form.coeff L ((AlexanderSpanierDeRhamCochain.step g).val y []) u = L 1 * g y := rfl
    rw [this]; simp [hε.le]
  · exact zero_mem _⟩
theorem one_cocycle : deRhamComplex.Cocycle Z 0 (1 : AlexanderSpanierDeRhamCochain p R) ∧ AlexanderSpanierDeRhamCochain.D (1 : AlexanderSpanierDeRhamCochain p R) = 0 := by
  have d : (1 : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg 0 := by simpa using step_deg (g := (1 : Pt p R → ℂ_[p])) Set.finite_range_const
  have e : AlexanderSpanierDeRhamCochain.D (1 : AlexanderSpanierDeRhamCochain p R) = 0 := by
    have := AlexanderSpanierDeRhamCochain.D_mul d 1
    rwa [mul_one, mul_one, one_mul, zpow_zero, one_smul, left_eq_add] at this
  exact ⟨⟨d, fun x _ => by simpa using step_reg (x := x) 1, fun x _ => (show deRhamComplex.d (1 : AlexanderSpanierDeRhamCochain p R) = 0 from e) ▸ zero_mem _⟩, e⟩
theorem D_step_null {c : ℂ_[p]} (h : ∀ᶠ y in 𝓝 x, g y = c) : AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step g) ∈ deRhamComplex.null x := by
  rw [← germ_eq_zero, germ_D (ψ := c • 1) (by rw [germ_const h, map_smul, map_one]), map_smul, (one_cocycle (Z := ∅)).2, smul_zero, map_zero]
theorem step_cocycle (h : (Set.range g).Finite) (hc : ∀ x ∈ Z, ∃ c, ∀ᶠ y in 𝓝 x, g y = c) : deRhamComplex.Cocycle Z 0 (AlexanderSpanierDeRhamCochain.step g) :=
  ⟨step_deg h, fun _ _ => step_reg g, fun x hx => (hc x hx).elim fun _ => D_step_null⟩
theorem ind_deg (A : Set (Pt p R)) : AlexanderSpanierDeRhamCochain.ind A ∈ deRhamComplex.deg 0 :=
  mul_one (AlexanderSpanierDeRhamCochain.ind A) ▸ isSoft_deRham.cut_deg A 0 _ (one_cocycle (Z := ∅)).1.deg
theorem smul_deg (h : φ ∈ deRhamComplex.deg k) (c : ℂ_[p]) : c • φ ∈ deRhamComplex.deg k := Submodule.smul_mem (AlexanderSpanierCochain₃.deg Form.deg k) c h

theorem exact_of_germ (h : φ ∈ deRhamComplex.deg k) (h' : ψ ∈ deRhamComplex.deg k) (e : ∀ x ∈ Z, germ x φ = germ x ψ) : deRhamComplex.Exact Z k (φ - ψ) :=
  ⟨sub_mem h h', 0, Cx.Closed.zero.toChain, fun x hx => by rw [map_zero, sub_zero]; exact germ_eq.1 (e x hx)⟩
theorem exact_trans (h : deRhamComplex.Exact Z k (φ - ψ)) (h' : deRhamComplex.Exact Z k (ψ - κ)) : deRhamComplex.Exact Z k (φ - κ) := by simpa using h.add h'
theorem exact_symm (h : deRhamComplex.Exact Z k (φ - ψ)) : deRhamComplex.Exact Z k (ψ - φ) := by simpa using h.neg

theorem chain_mul (d : φ ∈ deRhamComplex.deg k) (r : ∀ x ∈ C, φ ∈ deRhamComplex.reg x) (n : deRhamComplex.NullOn (Z \ C) φ) (hC : C ⊆ Z) (h : deRhamComplex.Closed C l κ) :
    deRhamComplex.Chain Z (k + l) (φ * κ) ∧ ∀ x ∈ Z, germ x (AlexanderSpanierDeRhamCochain.D (φ * κ)) = germ x (AlexanderSpanierDeRhamCochain.D φ * κ) := by
  obtain ⟨K, hK, c, h0⟩ := h.supp
  refine ⟨⟨AlexanderSpanierDeRhamCochain.deg_mul d h.deg, fun x hx => ?_, K, hK.trans hC, c, fun x hx => ?_⟩, fun x hx => ?_⟩ <;> by_cases m : x ∈ C
  · exact AlexanderSpanierDeRhamCochain.reg_mul (r x m) (h.reg x m)
  · exact isSoft_deRham.le _ (AlexanderSpanierDeRhamCochain.null_mul (n x ⟨hx, m⟩) _)
  · exact AlexanderSpanierDeRhamCochain.mul_null _ (h0 x ⟨m, hx.2⟩)
  · exact AlexanderSpanierDeRhamCochain.null_mul (n x ⟨hx.1, m⟩) _
  · simp [AlexanderSpanierDeRhamCochain.D_mul d, (germ_eq_zero (φ := AlexanderSpanierDeRhamCochain.D κ)).2 (h.closed x m)]
  · simp [AlexanderSpanierDeRhamCochain.D_mul d, germ_eq_zero.2 (n x ⟨hx, m⟩)]

def wall (A : Set (Pt p R)) : AlexanderSpanierDeRhamCochain p R := AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.ind A)
def Side (A B : Set (Pt p R)) (x : Pt p R) : Prop := ∃ P : Prop, ∀ᶠ y in 𝓝 x, (y ∈ A ↔ P) ∧ (y ∈ B ↔ P)

theorem germ_ind {A B : Set (Pt p R)} (h : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) : germ x (AlexanderSpanierDeRhamCochain.ind A) = germ x (AlexanderSpanierDeRhamCochain.ind B) :=
  germ_step (h.mono fun _ hy => Set.indicator_eq_indicator hy rfl)
theorem Side.germ {A B : Set (Pt p R)} (h : Side A B x) : germ x (AlexanderSpanierDeRhamCochain.ind A) = germ x (AlexanderSpanierDeRhamCochain.ind B) ∧ germ x (wall A) = 0 ∧ germ x (wall B) = 0 := by
  classical
  obtain ⟨P, h⟩ := h
  refine ⟨germ_ind (h.mono fun _ h => h.1.trans h.2.symm), ?_, ?_⟩ <;>
    exact germ_eq_zero.2 (D_step_null (c := if P then 1 else 0) (h.mono fun y h => by simp [Set.indicator, h.1, h.2]))

theorem side_of {f f' : Pt p R → ℝ} {r r' : ℝ} (hf : Continuous f) (hf' : Continuous f') (h : f x < r ∧ f' x < r' ∨ r < f x ∧ r' < f' x) :
    Side {y | f y ≤ r} {y | f' y ≤ r'} x := by
  rcases h with h | h
  · refine ⟨True, ?_⟩
    filter_upwards [(hf.tendsto x).eventually_lt_const h.1, (hf'.tendsto x).eventually_lt_const h.2] with y a b
    simp [a.le, b.le]
  · refine ⟨False, ?_⟩
    filter_upwards [(hf.tendsto x).eventually_const_lt h.1, (hf'.tendsto x).eventually_const_lt h.2] with y a b
    simp [a, b]

variable {A B : ι → Set (Pt p R)}
theorem list_cocycle (A : ι → Set (Pt p R)) (L : List ι) :
    deRhamComplex.Cocycle .univ L.length (L.map fun j => wall (A j)).prod ∧ AlexanderSpanierDeRhamCochain.D (L.map fun j => wall (A j)).prod = 0 := by
  induction L with
  | nil => exact one_cocycle
  | cons j L ih =>
    have c : deRhamComplex.Cocycle .univ 1 (wall (A j)) := ⟨isSoft_deRham.d_deg 0 _ (ind_deg _), fun x _ => isSoft_deRham.d_reg x _ (step_reg _),
      fun x _ => (show deRhamComplex.d (wall (A j)) = 0 from AlexanderSpanierDeRhamCochain.D_D _) ▸ zero_mem _⟩
    refine ⟨by simpa [add_comm] using c.mul ih.1, ?_⟩
    rw [List.map_cons, List.prod_cons, AlexanderSpanierDeRhamCochain.D_mul c.deg, ih.2, wall, AlexanderSpanierDeRhamCochain.D_D]; simp
theorem list_zero {φ : ι → AlexanderSpanierDeRhamCochain p R} {L : List ι} {j} (hj : j ∈ L) (h : germ x (φ j) = 0) : germ x (L.map φ).prod = 0 := by
  rw [map_list_prod, List.map_map]; exact List.prod_eq_zero (List.mem_map.2 ⟨j, hj, h⟩)

theorem list_prim (A B : ι → Set (Pt p R)) (L : List ι) : ∃ b ∈ deRhamComplex.deg (L.length - 1), (∀ x, b ∈ deRhamComplex.reg x) ∧
    AlexanderSpanierDeRhamCochain.D b = (L.map fun j => wall (A j)).prod - (L.map fun j => wall (B j)).prod ∧ ∀ x, ∀ j ∈ L, Side (A j) (B j) x → germ x b = 0 := by
  induction L with
  | nil => exact ⟨0, zero_mem _, fun _ => zero_mem _, by simp, by simp⟩
  | cons j L ih =>
    obtain ⟨b, d, r, e, n⟩ := ih
    obtain ⟨c, c0⟩ := list_cocycle A L
    have d0 := sub_mem (ind_deg (A j)) (ind_deg (B j))
    have d1 : wall (B j) ∈ deRhamComplex.deg 1 := isSoft_deRham.d_deg 0 _ (ind_deg _)
    refine ⟨(AlexanderSpanierDeRhamCochain.ind (A j) - AlexanderSpanierDeRhamCochain.ind (B j)) * (L.map fun j => wall (A j)).prod - wall (B j) * b,
      sub_mem (by simpa using AlexanderSpanierDeRhamCochain.deg_mul d0 c.deg) (by simpa using AlexanderSpanierDeRhamCochain.deg_mul d1 d),
      fun x => sub_mem (AlexanderSpanierDeRhamCochain.reg_mul (sub_mem (step_reg _) (step_reg _)) (c.reg x trivial)) (AlexanderSpanierDeRhamCochain.reg_mul (isSoft_deRham.d_reg x _ (step_reg _)) (r x)), ?_, fun x i hi h => ?_⟩
    · rw [map_sub, AlexanderSpanierDeRhamCochain.D_mul d0, AlexanderSpanierDeRhamCochain.D_mul d1, c0, e]
      simp [wall, AlexanderSpanierDeRhamCochain.D_D, sub_mul, mul_sub]
    · rcases List.mem_cons.1 hi with rfl | hi
      · simp [h.germ.1, h.germ.2.2]
      · simp [n x i hi h, list_zero (φ := fun j => wall (A j)) hi h.germ.2.1]

variable [Fintype ι]
theorem exact_move (hC : C ⊆ Z) (hκ : deRhamComplex.Closed C l κ) (h : ∀ x ∈ Z \ C, ∃ j, Side (A j) (B j) x) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (AlexanderSpanierDeRhamCochain.prod (fun j => wall (A j)) * κ - AlexanderSpanierDeRhamCochain.prod (fun j => wall (B j)) * κ) := by
  obtain ⟨b, d, r, e, n⟩ := list_prim A B Finset.univ.toList
  rw [Finset.length_toList, Finset.card_univ] at d
  obtain ⟨c, g⟩ := chain_mul d (fun x _ => r x) (fun x hx => (h x hx).elim fun j hj => germ_eq_zero.1 (n x j (by simp) hj)) hC hκ
  rw [← sub_mul, AlexanderSpanierDeRhamCochain.prod, AlexanderSpanierDeRhamCochain.prod, ← e]
  exact ⟨AlexanderSpanierDeRhamCochain.deg_mul (sub_add_cancel (Fintype.card ι : ℤ) 1 ▸ isSoft_deRham.d_deg _ _ d) hκ.deg, b * κ, by rwa [add_sub_right_comm], fun x hx => germ_eq.1 (g x hx).symm⟩

def walls (f : ι → Pt p R → ℝ) (r : ι → ℝ) : AlexanderSpanierDeRhamCochain p R := AlexanderSpanierDeRhamCochain.prod fun j => wall {x | f j x ≤ r j}
variable {f f' : ι → Pt p R → ℝ} {r r' : ι → ℝ}
theorem prod_rim_eq_walls (r : ι → ℝ) (a : ι → R) : AlexanderSpanierDeRhamCochain.prod (fun j => AlexanderSpanierDeRhamCochain.radialCocycle (r j) (a j)) = walls (fun j (x : Pt p R) => x (a j)) r := rfl
theorem map_walls (F : R →ₐ[ℂ_[p]] S) : AlexanderSpanierDeRhamCochain.map F (walls f r) = walls (fun j x => f j (x.comap F)) r := by
  simp only [walls, AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map, Function.comp_def, wall, ← AlexanderSpanierDeRhamCochain.D_map, AlexanderSpanierDeRhamCochain.ind, AlexanderSpanierDeRhamCochain.map_step]
  rfl
theorem walls_cocycle (Z : Set (Pt p R)) (f : ι → Pt p R → ℝ) (r : ι → ℝ) : deRhamComplex.Cocycle Z (Fintype.card ι) (walls f r) := by
  have := (list_cocycle (fun j => {x | f j x ≤ r j}) Finset.univ.toList).1
  rw [Finset.length_toList] at this
  exact ⟨this.deg, fun x _ => this.reg x trivial, fun x _ => this.closed x trivial⟩
theorem walls_zero (hf : ∀ j, Continuous (f j)) (j) (h : f j x ≠ r j) : germ x (walls f r) = 0 :=
  list_zero (j := j) (by simp) (side_of (r' := r j) (hf j) (hf j) (by simpa using h)).germ.2.1
theorem germ_walls (h : ∀ j, f j =ᶠ[𝓝 x] f' j) : germ x (walls f r) = germ x (walls f' r) := by
  simp only [walls, AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun j _ => germ_D (germ_ind ((h j).mono fun y hy => by simp [hy])))

variable (hC : C ⊆ Z) (hκ : deRhamComplex.Closed C l κ) (hf : ∀ j, Continuous (f j))
include hC hκ hf
theorem walls_closed (h : ∀ x ∈ Z, (∀ j, f j x = r j) → x ∈ C) : deRhamComplex.Closed Z (Fintype.card ι + l) (walls f r * κ) := by
  have w := walls_cocycle Z f r
  obtain ⟨c, g⟩ := chain_mul w.deg (fun x hx => w.reg x (hC hx))
    (fun x hx => (not_forall.1 (mt (h x hx.1) hx.2)).elim fun j hj => germ_eq_zero.1 (walls_zero hf j hj)) hC hκ
  exact ⟨c, fun x hx => germ_eq_zero.1 ((g x hx).trans (germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.null_mul (w.closed x hx) _)))⟩

theorem walls_move (hf' : ∀ j, Continuous (f' j))
    (h : ∀ x ∈ Z, (∀ j, (r j ≤ f j x ∨ r' j ≤ f' j x) ∧ (f j x ≤ r j ∨ f' j x ≤ r' j)) → x ∈ C) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (walls f r * κ - walls f' r' * κ) :=
  exact_move hC hκ fun x hx => (not_forall.1 (mt (h x hx.1) hx.2)).imp fun j hj => side_of (hf j) (hf' j) (by
    simpa only [not_and_or, not_or, not_le] using hj)

variable {a b : ℝ} (h : ∀ x ∈ Z, (∀ j, f j x ∈ Set.Icc a b) → x ∈ C)
include h
theorem walls_radii (hr : ∀ j, r j ∈ Set.Icc a b) (hr' : ∀ j, r' j ∈ Set.Icc a b) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (walls f r * κ - walls f r' * κ) :=
  walls_move hC hκ hf hf fun x hx k => h x hx fun j =>
    ⟨(k j).1.elim (hr j).1.trans (hr' j).1.trans, (k j).2.elim (·.trans (hr j).2) (·.trans (hr' j).2)⟩

theorem walls_le (hab : a < b) (hr : ∀ j, r j ∈ Set.Icc a b) {i j} (ne : i ≠ j) (le : ∀ x ∈ C, germ x κ ≠ 0 → f i x ≤ f j x) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (walls f r * κ) := by
  classical
  rw [← sub_zero (_ * κ)]
  refine exact_trans (walls_radii hC hκ hf h hr (r' := fun k => if k = i then b else a) fun k => by split_ifs <;> simp [hab.le])
    (exact_of_germ (AlexanderSpanierDeRhamCochain.deg_mul (walls_cocycle Z _ _).deg hκ.deg) (zero_mem _) fun x hx => ?_)
  rw [map_mul, map_zero]
  by_contra n
  have e := fun k => not_imp_comm.1 (walls_zero hf k) (left_ne_zero_of_mul n)
  have := le x (h x hx fun k => by rw [e]; split_ifs <;> simp [hab.le]) (right_ne_zero_of_mul n)
  rw [e, e, if_pos rfl, if_neg ne.symm] at this
  exact this.not_gt hab

theorem walls_swap [DecidableEq ι] (hab : a < b) (hr : ∀ j, r j ∈ Set.Icc a b) {i j} (ne : i ≠ j) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (walls (f ∘ Equiv.swap i j) r * κ + walls f r * κ) := by
  let m : ι → Pt p R → ℝ := fun k x => if k = i then min (f i x) (f j x) else if k = j then max (f i x) (f j x) else f k x
  let s : ι → ℝ := fun k => if k = i then a else b
  have hs : ∀ k, s k ∈ Set.Icc a b := fun k => by dsimp only [s]; split_ifs <;> simp [hab.le]
  have hm : ∀ k, Continuous (m k) := fun k => by dsimp only [m]; split_ifs <;> fun_prop
  have hf' : ∀ k, Continuous ((f ∘ Equiv.swap i j) k) := fun k => hf _
  have e1 := walls_le hC hκ hm (fun x hx H => h x hx fun k => by
    have h1 := H i; have h2 := H j; have h3 := H k
    simp only [m, Set.mem_Icc, if_true, if_neg ne.symm, le_min_iff, max_le_iff] at h1 h2 h3 ⊢
    split_ifs at h3 with e e
    exacts [e ▸ ⟨h1.1.1, h2.2.1⟩, e ▸ ⟨h1.1.2, h2.2.2⟩, h3]) hab hs ne (fun x _ _ => by simp [m, ne.symm])
  have e2 := walls_radii hC hκ hf h hr hs
  have e3 := walls_radii hC hκ hf' (fun x hx H => h x hx fun k => by simpa using H (Equiv.swap i j k)) hr hs
  have d := fun f => AlexanderSpanierDeRhamCochain.deg_mul (walls_cocycle Z f s).deg hκ.deg
  have e4 := exact_of_germ (Z := Z) (add_mem (d (f ∘ Equiv.swap i j)) (d f)) (d m) fun x _ => by
    rw [← add_mul, map_mul, map_mul, map_add]
    congr 1
    have z : ∀ {f : ι → Pt p R → ℝ}, (∀ k, Continuous (f k)) → f j x ≤ f i x → germ x (walls f s) = 0 := fun hf le => by
      by_contra n
      have e := fun k => not_imp_comm.1 (walls_zero hf k) n
      exact hab.not_ge (by simpa [e, s, ne.symm] using le)
    rcases lt_trichotomy (f i x) (f j x) with c | c | c
    · rw [z hf' (by simpa using c.le), zero_add]
      refine germ_walls fun k => (((hf i).tendsto x).eventually_lt ((hf j).tendsto x) c).mono fun y hy => ?_
      dsimp only [m]; split_ifs with e e <;> simp [e, hy.le]
    · rw [z hf' (by simpa using c.le), z hf c.ge, z hm (by simp [m, c]), zero_add]
    · rw [z hf c.le, add_zero]
      refine germ_walls fun k => (((hf j).tendsto x).eventually_lt ((hf i).tendsto x) c).mono fun y hy => ?_
      simp only [m, Function.comp, Equiv.swap_apply_def]; split_ifs <;> simp [hy.le]
  convert ((e1.add e2).add e3).add e4 using 1
  abel

theorem walls_perm [DecidableEq ι] (hab : a < b) (hr : ∀ j, r j ∈ Set.Icc a b) (w : Equiv.Perm ι) :
    deRhamComplex.Exact Z (Fintype.card ι + l) (walls (f ∘ w) r * κ - ((w.sign : ℤ) : ℂ_[p]) • (walls f r * κ)) := by
  induction w using Equiv.Perm.swap_induction_on' with
  | one => simpa using Cx.Exact.zero
  | mul_swap w i j ne ih =>
    convert (walls_swap (f := f ∘ w) hC hκ (fun _ => hf _) (fun x hx H => h x hx (w.surjective.forall.2 H)) hab hr ne).sub ih using 1
    simp [ne, Function.comp_assoc]
    abel
end ArtinSoluble.L.BerkovichSpaces.Wall
