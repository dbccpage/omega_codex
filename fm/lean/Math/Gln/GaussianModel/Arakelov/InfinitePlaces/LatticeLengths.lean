import Gln.GaussianModel.Arakelov.InfinitePlaces.LatticeLengthInvariance

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Matrix Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField v 𝒪 Len Rk mulϖ)
open Arakelov.Transfer (Spare spread toeplitz)
open Arakelov.Current (Grid Lat half)
open Arakelov.Eigen (wide)
open Fintype (card)
open scoped GaussianCohomology Nat
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ O : Type} [VField E] [Fintype J] [Fintype κ] [DecidableEq κ] [Fintype O] [DecidableEq O] {S : Blocks} [Nonempty S.ι]
  {𝔓 : Current.Infinite τ germs E} {𝕊 : PlaceSymmetryFamily 𝔓 J} [𝕊.Even] {Q : Grid T S.locus τ} [fits : Q.Fits] {X : RamanujanBound.Variety Qbar} [e : Embedded X S] {a d : ℚ} {c ε : ℝ} (C : Chart Q.Λ X)
  {M : Set (J → S.Mark)} {A : Set GaussianFoundations.Site} {g : κ → X.A} {m : κ → ℕ}

theorem marked_nil : Current.marked (τ := τ) (S := S) (fun _ => []) = ⊤ := funext fun _ => (Ideal.eq_top_iff_one _).2 <| Ideal.subset_span ⟨1, ⟨⟨0, MvPolynomial.isWeightedHomogeneous_one ..⟩,
  Ideal.mem_map_of_mem _ (Ideal.mem_iSup_of_mem (Classical.arbitrary _) (Set.mem_of_eq_of_mem (map_one _).symm (Ideal.mem_map_of_mem _ (by simp [Factor.Mark.mem_ideal, Factor.Mark.product]))))⟩, map_one _⟩

theorem mulϖ_sections (p : 0 ≤ ε) : mulϖ ε (sections 𝔓 Q a c) = sections 𝔓 Q a (c + ε) :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨_, k, _, m, e⟩ => e ▸ ⟨Submodule.smul_mem _ _ m.1, fun x t => le_v_times (m.2 x t) k⟩) fun w m =>
    QuaternionForms.mem_mulϖ.2 ⟨.mk _ ((EReal.coe_le_coe p).trans (𝔓.within ε).le), (𝔓.within ε).le, (𝔓.within ε).unit, (w · * Ring.inverse (𝔓.power ε)),
      ⟨𝔓.mul_mem_mark m.1 _, fun x t => le_v_times (m.2 x t) (𝔓.within ε).inv⟩, funext fun _ => Ring.inverse_mul_cancel_right _ _ (𝔓.within ε).unit⟩

theorem sections_eq : sections 𝔓 Q a 0 = 𝔓.mark Q ⊤ (fun _ => a) ⊓ 𝔓.integral Q.sample (fun _ => a, 0) := by
  rw [sections, Current.Infinite.integral_degree]; congr 1; ext; simp [ball, Current.Infinite.whole]

variable (𝔓 Q O) in
abbrev lattice (a : ℚ) := Submodule.pi .univ fun _ : O => sections 𝔓 Q a 0

theorem embeds_lattice : Locus.Embeds E (lattice O 𝔓 Q a) := by
  have := 𝔓.embeds_sol (α := O) (I := Empty.elim) (c := Empty.elim) fits.sees _ (Locus.degree_mem fun _ => a)
  rwa [Current.Infinite.sol, iInf_of_empty, inf_top_eq, ← sections_eq] at this

theorem of_mulϖ {U w} (p : 0 ≤ ε) (h : mulϖ ε U ≤ lattice O 𝔓 Q a) (m : w ∈ U) (o) : w o ∈ sections 𝔓 Q a (-ε) := by
  have := h (QuaternionForms.smul_mem_mulϖ (c := .mk _ ((EReal.coe_le_coe p).trans (𝔓.within ε).le)) (𝔓.within ε).le m) o trivial
  rw [← funext fun x => Ring.mul_inverse_cancel_right _ (w o x) (𝔓.within ε).unit]
  exact ⟨𝔓.mul_mem_mark this.1 _, fun x t => le_v_times (this.2 x t) (𝔓.within ε).inv⟩

theorem exists_mulϖ_le {U V W Z : Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)} {r s t} (a : mulϖ r U ≤ V) (b : mulϖ s V ≤ W) (c : mulϖ t W ≤ Z) : ∀ᶠ u in atTop, mulϖ u U ≤ Z :=
  have k {U V W : Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)} {r s} (a : mulϖ r U ≤ V) (b : mulϖ s V ≤ W) : ∀ᶠ u in atTop, mulϖ u U ≤ W :=
    (eventually_gt_atTop _).mono fun _ l => (QuaternionForms.le_mulϖ_mulϖ (le_max_right s 0) (le_max_right r 0) l).trans (by grw [QuaternionForms.Levels.mulϖ_max, QuaternionForms.Levels.mulϖ_max, a, b])
  k (k a b).exists.choose_spec c

variable (marks : ∀ k ∈ insert (fun _ _ => []) M, ∃ m, C.Sees m ∧ ∀ j, Carries (X := X) (𝕊.gal j) (𝕊.q j) m (k j)) (off : A ⊆ (Set.range (half 0))ᶜ)
  (forms : ∀ k, g k ∈ X.deg (deg X (m k)) ∧ IsUnit (C.hom (g k)))

set_option maxHeartbeats 800000 in
include marks off forms in
theorem exists_scope (fin : M.Finite) {t : κ → _} {K n : ℕ} (ports : ∀ j {U b} (ι : Transfer.Link τ U b), ∃ P, ∀ a > (0 : ℚ), K * a ≤ b → IsCoordinateMap 𝔓 Q C (𝕊.gal j) ι K P a) (pos : 0 < n)
    (tower : Towers A fun k => ((t k : _ →* Rˣ) (.ofAdd (n : ℚ≥0)⁻¹)).1) (D : Finset ℚ) :
    ∃ (β : ℕ+) (𝔉 : Fall 𝕊.emb C.ν fun j => Spare ⊕ Q.Λ → Fin (β * 𝕊.q j)) (𝔖 : Scope Q (Gen 𝕊 Q g m t (A ∪ .range (half 0))ᶜ {(n : ℚ≥0)⁻¹}) M 𝔉 D),
      (∀ y, Lies (A ∪ .range (half 0))ᶜ y → 𝔉.Acts fun j => (LinearMap.mulRight _ (𝔓.real.coef (𝕊.act j y))).compLeft _) ∧ ∀ a ∈ D, 0 < a →
        (∀ j c, ∀ w ∈ sections 𝔓 Q (𝕊.q j * a) c, 𝔖.P j a w ∈ ball .univ (c - 𝕊.q j * (K * a))) ∧
          ∃ L, 𝔖.Has a L ∧ ∀ j, sections 𝔓 Q (𝕊.q j * a) (𝕊.q j * (K * a)) ≤ L j ∧ L j ≤ sections 𝔓 Q (𝕊.q j * a) (-(𝕊.q j * (K * a))) := by
  choose! mark sees carry using marks
  obtain ⟨β, h⟩ := (D.eventually_all.2 fun a _ => ((tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).eventually_ge_atTop (K * a)).and
    ((fin.insert _).eventually_all.2 fun k i => eventually_imp_distrib_left.2 (sees k i a))).exists
  obtain ⟨s, fresh⟩ := exists_fresh_legs Spare (Set.countable_range Q.legs)
  let 𝔖 : Eigen.Scene J (Spare ⊕ Q.Λ) (ruler β) :=
    { b j := β * 𝕊.q j, link j := ⟨(𝕊.q j * τ.N ·), τ.tendsto_N.const_mul_atTop' (𝕊.q j).pos, fun _ => (mul_assoc ..).symm⟩, z j := Places.time (Real.log (𝕊.q j))
      scale := ⟨β, by simp [modulus, Real.exp_log]⟩, legs := ⟨_, s.2.sumElim Q.legs.2 fun a b k => fresh a ⟨b, k.symm⟩⟩, plain := id }
  obtain ⟨𝒟⟩ := 𝕊.nonempty_base (ν := C.ν) (𝔖 := 𝔖) (β := β) fun _ => rfl
  obtain ⟨𝔉, scalars, roots, subs⟩ := 𝒟.exists_fall C.𝔣 (C.regular <| g ·) (forms · |>.2) (β * n) tower off
  choose P port using fun j => ports j (𝔖.link j)
  replace port (j) {a : ℚ} (p : 0 < a) (l : K * a ≤ β) := port j (𝕊.q j * a) (by positivity) (by grw [mul_left_comm, l]; simp [𝔖, mul_comm])
  have down {k a} (i : k ∈ insert _ M) (m : a ∈ D) (p : 0 < a) := Fall.down_of (𝔉 := 𝔉) (Y := fun j => (𝔓.space' Q (Current.marked (k j)) fun _ => 𝕊.q j * a).map (P j (𝕊.q j * a))) <|
    (subs (fun u : ℕ => (X.deg (deg X ⌈u * a⌉₊) ⊓ Transfer.mark X (mark k) u).map (C.co _)) fun z r u => ((h a m).2 k i p (β * n) _ C.t_mem C.unit.1 z r u).of_eq fun _ =>
      .trans (congrArg (Submodule.map · _) (LinearMap.ext fun _ => (C.co_basis ..).symm)) (Submodule.map_comp ..)).of_eq fun j => by
        rw [𝕊.sub_widen, (port j p (h a m).1).mark (carry k i j)]; simp only [𝔖, Nat.cast_mul, mul_assoc, mul_left_comm (τ.N _ : ℚ)]; rfl
  have coef (y l) : 𝔉.Acts fun j => (LinearMap.mulRight _ (𝔓.real.coef (𝕊.act j y))).compLeft _ := ⟨_, scalars y l, fun _ _ _ => funext fun _ => vecMul_diagonal ..⟩
  refine ⟨β, 𝔉, ⟨fun j a => (P j (𝕊.q j * a)).restrictScalars _, fun {j a} p l w m z => funext fun x => QuaternionForms.eq_zero_of_rks fun s => QuaternionForms.rks_eq_zero_of_le
    (((port j p (h a l).1).ge (c := s + 1 + K * (𝕊.q j * a : ℚ)) w m (Set.mem_of_eq_of_mem z (zero_mem _))).2 x trivial) (by linarith), fun {d u} k => ?_,
    fun k i a p m => (down (.inr i) m p False).of_eq fun _ => congrArg _ (inf_eq_left.2 fun _ _ => nofun)⟩, coef, fun a m p => ⟨fun j c w i => by simpa [mul_left_comm] using! (port j p (h a m).1).le w i,
    fun j => 𝔓.mark Q ⊤ (fun _ => 𝕊.q j * a) ⊓ (ball .univ 0).comap ((P j (𝕊.q j * a)).restrictScalars _), ⟨fun _ => inf_le_left, (down (.inl rfl) m p True).of_eq fun _ => by
      rw [marked_nil]; exact congrArg _ (SetLike.coe_injective (Set.image_inter_preimage ..).symm)⟩, fun j =>
    ⟨fun w i => ⟨i.1, by simpa [mul_left_comm] using! (port j p (h a m).1).le w i⟩, fun w i => by simpa [mul_left_comm] using! (port j p (h a m).1).ge w i.1 i.2⟩⟩⟩
  suffices 0 ≤ d ∧ ∃ x, 𝔉.Acts x ∧ ∀ j, ∀ a > (0 : ℚ), K * (a + d) ≤ β → ∀ w ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * a,
      (u j * w ∈ 𝔓.mark Q ⊤ fun _ => 𝕊.q j * (a + d)) ∧ P j (𝕊.q j * (a + d)) (u j * w) = x j (P j (𝕊.q j * a) w) from
    this.imp_right (.imp fun _ => .imp_right fun k j a p l => k j a p (h _ l).1)
  induction k with
  | coef l => exact ⟨le_rfl, _, coef _ l, fun j a p => by rw [add_zero]; exact fun l w m => ⟨𝔓.coef_mem_mark _ m, (port j p l).coef _ w m⟩⟩
  | add _ _ a b =>
    obtain ⟨⟨z, _, x, a⟩, -, _, y, b⟩ := And.intro a b
    exact ⟨z, _, x.add y, fun j r p l w m => by simp [add_mul, add_mem, a j r p l w m, b j r p l w m]⟩
  | mul _ _ a b =>
    obtain ⟨⟨z, _, x, a⟩, z', _, y, b⟩ := And.intro a b
    refine ⟨add_nonneg z' z, _, x.mul y, fun j r p l w m => ?_⟩
    specialize b j r p (l.trans' (by gcongr; linarith)) w m
    simpa [add_assoc, mul_assoc, b.2] using a j _ (by linarith) (by rwa [add_assoc]) _ b.1
  | @root k μ e =>
    let x : Eigen.Mats Q.Λ C.ν (ruler β) := fun u => C.times _ (g k ^ ((ruler β).w u / (β * n)))
    have adm : wide x ∈ 𝔖.adm C.ν := by simpa only [← map_mul, x, Chart.times, map_pow] using! mul_mem (basis_mem C.𝔣 (C.regular (g k)) (β * n)) (Eigen.toeplitz_mem 𝔖 C.inv_tame)
    refine ⟨by positivity, fun j => (LinearMap.mulRight _ (𝔓.real.coef (germs.const (t k (.ofAdd μ))))).compLeft _ ∘ₗ
      ((twist 𝔓.real.legs (𝕊.gal j)).mat Q.legs ((𝔖.link j).place _ _) ((𝔖.link j).place _ _) (x <| 𝔖.link j ·)).vecMulLinear.restrictScalars _,
      ⟨_, roots k x adm fun _ _ => by rw [C.times_basis, map_pow], fun j v c => ?_⟩, fun j a p l w i => ?_⟩
    · rw [Pi.mul_apply, ← vecMul_vecMul, 𝕊.mat_wide, PlaceSymmetryFamily.scalar_apply, 𝕊.const, show μ = _ from e]
      exact funext fun _ => (vecMul_diagonal ..).trans (congrArg (· * _) (congrFun (Transfer.sliced_spread _ v c) _))
    have eq : ∀ᶠ i in τ.𝒰, (β * (𝕊.q j * τ.N i) / (β * n) : ℕ) = τ.N i * ((𝕊.q j * μ : ℚ≥0) : ℚ) := (Current.Divisible.out n pos).mono fun i d => by
      rw [Nat.mul_div_mul_left _ _ β.pos, Nat.cast_div_charZero (d.mul_left _), show μ = _ from e]; push_cast; ring
    have mem : ∀ᶠ i in τ.𝒰, g k ^ (β * (𝕊.q j * τ.N i) / (β * n)) ∈ X.deg (deg X ⌈τ.N i * (𝕊.q j * (μ * m k) : ℚ)⌉₊) := eq.mono fun i e => by
      convert SetLike.pow_mem_graded _ (forms k).1; rw [smul_deg, ← Nat.ceil_natCast (R := ℚ) (_ * m k), Nat.cast_mul, e]; simp [mul_assoc]
    have := (port j p (l.trans' (by gcongr; simp; positivity)))
    rw [monomial, power, mul_assoc, (Germ.coe_eq (f := root (conjugate X (𝕊.gal j) (g k)) (𝕊.q j * μ)) (g := fun i => conjugate X (𝕊.gal j) (g k ^ (β * (𝕊.q j * τ.N i) / (β * n))))).2
      (eq.mono fun i e => by rw [root, ← e, Nat.ceil_natCast]; exact (map_pow ..).symm), mul_add]
    refine ⟨act_conjugate (by positivity) ((Digits.power _ ((Short.times (β * 𝕊.q j)).mono fun _ => (Nat.div_le_self ..).trans (mul_assoc ..).ge)).admissible .refl) mem _ _ (𝔓.coef_mem_mark _ i),
      (this.mul (by positivity) ((Digits.power _ ((Short.times (β * 𝕊.q j)).mono fun _ => (Nat.div_le_self ..).trans (mul_assoc ..).ge)).admissible .refl) mem (adm_narrow (𝔖.link j) (adm j)) _ (𝔓.coef_mem_mark _ i)).trans ?_⟩
    erw [this.coef _ w i]; ext1; simp [vecMul, dotProduct, Finset.sum_mul, mul_assoc, Action.mat, commute_twist]; rfl

theorem Gen.eventually {ι : Type} [Fintype ι] [DecidableEq ι] {t : κ ⊕ ι → _} {B u} (h : Gen 𝕊 Q g m (t <| .inl ·) B .univ d u) (g' m') :
    ∀ᶠ n : ℕ in atTop, Gen 𝕊 Q (Sum.elim g g') (Sum.elim m m') t B {(n ! : ℚ≥0)⁻¹} d u := by
  induction h with
  | coef l => exact .of_forall fun _ => .coef l
  | add _ _ a b => exact (a.and b).mono fun _ h => h.1.add h.2
  | mul _ _ a b => exact (a.and b).mono fun _ h => h.1.mul h.2
  | @root k μ =>
    filter_upwards [eventually_ge_atTop μ.den] with n l
    obtain ⟨c, rfl⟩ : ∃ c : ℕ, μ = c * (n ! : ℚ≥0)⁻¹ := (Nat.dvd_factorial μ.den_pos l).elim fun c e => ⟨μ.num * c, (eq_div_iff (by positivity)).2 (by simp [e, ← mul_assoc])⟩
    change Gen _ _ _ _ _ _ _ _ (monomial 𝕊 Q (Sum.elim g g') t (.inl k) _); clear * -
    induction c with
    | zero => rw [Nat.cast_zero, zero_mul, monomial_zero, NNRat.cast_zero, zero_mul, show (1 : J → T → E) = fun j _ => 𝔓.coef (op (𝕊.act j 1)) by ext; simp]; exact .coef (.of_fixed (by simp))
    | succ c h => simpa [add_mul, monomial_add] using (Gen.root (.inl k) (Set.mem_singleton _)).mul h

variable {t : κ ⊕ Fin (card S.Var + 1) → Multiplicative ℚ≥0 →* Rˣ} (towers : ∀ᶠ n : ℕ in atTop, Towers A fun k => (t k (.ofAdd (n ! : ℚ≥0)⁻¹)).1) (fin : M.Finite) (free : A ⊆ (Set.range (half 1))ᶜ) (pos : 0 < d)

set_option maxHeartbeats 800000 in
include marks off forms towers fin free pos in
theorem pieces_le {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Piece E T J O (Gen 𝕊 Q g m (t <| .inl ·) (A ∪ .range (half 0))ᶜ .univ) M d) {s} :
    letI U (j) := ⨆ a, (p (.inl a)).obj 𝕊 Q j; letI V (j) := ⨆ b, (p (.inr b)).obj 𝕊 Q j
    (∀ j, (∀ a, (p a).obj 𝕊 Q j ≤ lattice O 𝔓 Q (𝕊.q j * d)) ∧ mulϖ s (U j) ≤ V j) → ∀ j k, 𝕊.q k ^ (card Q.Λ + 1) * Len (U j) (V j) ≤ 𝕊.q j ^ (card Q.Λ + 1) * Len (U k) (V k) := by
  classical
  intro h j k
  obtain ⟨K, ports⟩ := (eventually_all.2 fun j => eventually_exists_isCoordinateMap 𝔓 Q C (𝕊.gal j)).exists
  let D := insert d (Finset.univ.biUnion fun a => .image (p a).src .univ ∪ .image (p a).tgt .univ)
  obtain ⟨top, le⟩ := (D.eventually_all.2 fun a _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop a).exists
  let c : ℝ := K + (card S.Var + 4) * top
  let err (j) := ENNReal.ofReal (𝕊.q j * c) * (2 * Rk (lattice O 𝔓 Q (𝕊.q j * d)) ⊥)
  have ne (j) : err j ≠ ⊤ := by have := (embeds_lattice (O := O) (𝔓 := 𝔓) (Q := Q) (a := 𝕊.q j * d)).rk_ne_top ⊤ ⊥; rw [Rk.top_bot_subtype] at this; unfold err; finiteness
  refine le_of_small (c := 𝕊.q k ^ (card Q.Λ + 1) * err j + 𝕊.q j ^ (card Q.Λ + 1) * err k) (by have := ne j; have := ne k; finiteness) fun ε ε0 => ?_
  obtain ⟨m', n, g', ⟨m0, eq⟩, forms', base⟩ := C.exists_base Locus.Positive.unit rfl one_pos ε0
  obtain rfl : n = m' := by simpa using eq
  replace base (j) : S.locus.IsBase (n • .unit) (n * ε) (conjugate X (𝕊.gal j) <| g' ·) := (𝕊.exists_bar j).elim fun _ h => isBase_conjugate h.1 h.2 base (forms' · |>.1) (by ext; simp)
  have fine {d u} (h : u = 0 ∨ Gen 𝕊 Q g m (t <| .inl ·) (A ∪ .range (half 0))ᶜ .univ d u) := eventually_or_distrib_left.2 (h.imp_right (·.eventually g' fun _ => n))
  obtain ⟨N, tower, gen, tiny⟩ := (towers.and <| (eventually_all.2 fun a => eventually_all.2 fun i => (eventually_all.2 (fine <| ((p a).gen i).1 ·)).and (eventually_all.2 (fine <| ((p a).gen i).2 ·))).and
    (((tendsto_const_div_atTop_nhds_zero_nat ((card S.Var + 2) * n : ℝ)).comp factorial_tendsto_atTop).eventually_le_const ε0)).exists
  obtain ⟨η, step⟩ : ∃ η : ℚ, ((N ! : ℚ≥0)⁻¹ : ℚ≥0) * n = η := exists_eq'
  have η0 : 0 < η := step ▸ by positivity
  replace tiny : (card S.Var + 2) * η ≤ ε := tiny.trans_eq' (by simp [← step]; ring)
  obtain ⟨H, steps⟩ := exists_nat_ge (top / η)
  obtain ⟨w, 𝔉, 𝔖, coef, thin⟩ := exists_scope C marks off (g := Sum.elim g g') (m := Sum.elim m fun _ => n) (Sum.forall.2 ⟨forms, forms'⟩) fin ports N.factorial_pos tower
    (.image₂ (fun a (i : ℕ) => a - i * η) D (.Iic H))
  have mem {a} (m : a ∈ D) : a ∈ Finset.image₂ (fun a (i : ℕ) => a - i * η) D (.Iic H) := Finset.mem_image₂.2 ⟨a, m, 0, by simp⟩
  have ex (a) (m : a ∈ D) (i) (l : i ≤ H) : ∀ b, a - i * η = b → 0 < b → ∃ L, 𝔖.Has b L ∧ ∀ j,
      sections 𝔓 Q (𝕊.q j * b) (𝕊.q j * ((K + (card S.Var + 4) * b) * ε)) ≤ L j ∧ L j ≤ sections 𝔓 Q (𝕊.q j * b) (-(𝕊.q j * (K * ε))) := by
    induction l using Nat.decreasingInduction with intro b e p
    | self => linarith [(div_le_iff₀ η0).1 steps, le a m]
    | of_succ i l ih =>
      have here := e ▸ Finset.mem_image₂_of_mem (f := fun a (i : ℕ) => a - i * η) m (Finset.mem_Iic.2 l.le)
      obtain small | big := le_total (b : ℝ) ε
      · exact (thin b here p).2.imp fun _ => .imp_right fun h j => ⟨(sections_anti (by gcongr; exact le_add_of_nonneg_right (by positivity))).trans (h j).1, (h j).2.trans (sections_anti (by gcongr))⟩
      replace big : (card S.Var + 1) * η ≤ b - η := by rify; linarith
      have q := big.trans_lt' (by positivity)
      obtain ⟨L, has, near⟩ := ih (b - η) (by push_cast; linarith) q
      have sum := 𝔖.has_sum has q (d := ((N ! : ℚ≥0)⁻¹ : ℚ≥0) * n) (by rwa [step, sub_add_cancel]) fun x : Fin _ => Gen.root (κ := κ ⊕ _) (Sum.inr x) rfl
      rw [step, sub_add_cancel] at sum
      have eq (j) : 𝕊.q j * b = 𝕊.q j * (b - η) + (𝕊.q j * (N ! : ℚ≥0)⁻¹ : ℚ≥0) * n := by rw [NNRat.cast_mul, mul_assoc, step]; push_cast; ring
      refine ⟨_, sum, fun j => eq j ▸ ⟨le_trans (sections_anti (le_of_eq ?_)) ((sections_step (base j) ε0 m0 (by positivity) (by grw [← big, ← step]; push_cast; linarith)).trans
        (iSup_mono fun x _ ⟨w, m, e⟩ => ⟨_, (near j).1 (coef_sections (t (.inr x) (.ofAdd (N ! : ℚ≥0)⁻¹))⁻¹.1 w m), .trans (funext fun _ => ?_) e⟩)),
        iSup_le fun x => Submodule.map_le_iff_le_comap.2 fun w m => ?_⟩⟩
      · rw [← step]; push_cast; ring
      · simp [monomial, power, mul_assoc, ← mul_assoc (𝔓.coef _), ← map_mul, ← op_mul, -map_units_inv]
      · simpa [monomial, power, mul_assoc] using! act_sections (s := 0) (b := (𝕊.q j * (N ! : ℚ≥0)⁻¹ : ℚ≥0) * n) (by convert small_root ((base j).sec x) (𝕊.q j * (N ! : ℚ≥0)⁻¹); ext <;> simp) _
          (coef_sections (t (.inr x) (.ofAdd (N ! : ℚ≥0)⁻¹)).1 w ((near j).2 m))
  choose! L has near using fun a m => ex a m 0 H.zero_le a (by simp)
  have src (a i) : (p a).src i ∈ D := by simp [D]; grind
  have down (a) := 𝔖.down { p a with gen := gen a } (L := L) pos ⟨mem (by simp [D]), fun c => mem (by simp [D]; grind)⟩ fun i => has _ (src a i)
  have close (a j) := And.intro ((p a).mono (𝕊 := 𝕊) (Q := Q) (j := j) (ε := ε * (𝕊.q j * c)) (L := fun a => sections 𝔓 Q (𝕊.q j * a) 0) (L' := (L · j)) fun i q =>
    (mulϖ_sections (by positivity)).trans_le ((sections_anti (by grw [le _ (src a i)]; simp [c]; linarith)).trans (near _ (src a i) q j).1))
    ((p a).mono (𝕊 := 𝕊) (Q := Q) (j := j) (ε := ε * (𝕊.q j * c)) (L := (L · j)) (L' := fun a => sections 𝔓 Q (𝕊.q j * a) 0) fun i q => by
      grw [(near _ (src a i) q j).2, mulϖ_sections (by positivity)]; exact sections_anti (by simp only [c]; ring_nf; positivity))
  have sum {γ : Type} (f : γ → _) (j) := And.intro ((QuaternionForms.mulϖ_iSup _).trans_le (iSup_mono fun a => (close (f a) j).1)) ((QuaternionForms.mulϖ_iSup _).trans_le (iSup_mono fun a => (close (f a) j).2))
  have le {γ : Type} (f : γ → _) (j) := iSup_le fun a => (h j).1 (f a)
  have sat : QuaternionForms.Saturated (⊥ : Submodule (𝒪 E)ᵐᵒᵖ (O → T → E)) := QuaternionForms.saturated_restrictScalars Current.Infinite.saturated_zero
  have eq := 𝔖.len_eq (fun _ => rfl) pos (mem (by simp [D])) (fun l => coef _ (l.mono (by simp [Set.subset_compl_comm.1 free, Current.disjoint_half.subset_compl_left]))) (c := ε * c + K * d)
    (X := fun a j => (p a).obj 𝕊 Q j (L · j)) down (fun a j w m o => by
      convert (thin d (mem (by simp [D])) pos).1 j _ _ (of_mulϖ (by positivity) ((close a j).2.trans ((h j).1 a)) m o) using 2; ring)
    (fun j => exists_mulϖ_le (sum .inl j).2 (h j).2 (sum .inr j).1) j k
  grw [len_close sat (sum .inl j).1 (sum .inr j).2 ((le _ j).trans (Rk.le_closure _)) (le_closure ((sum _ j).2.trans (le _ j))), mul_add, eq,
    len_close sat (sum .inl k).2 (sum .inr k).1 (le_closure ((sum _ k).2.trans (le _ k))) ((le _ k).trans (Rk.le_closure _))]
  simp only [ENNReal.ofReal_mul ε0.le, err]; exact le_of_eq (by ring)

end Arakelov.Arch
