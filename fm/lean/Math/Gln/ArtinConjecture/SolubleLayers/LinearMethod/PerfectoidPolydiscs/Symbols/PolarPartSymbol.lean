import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbols.TransformationLaw
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PolarParts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology Set
open scoped Matrix
namespace ArtinSoluble.L.BerkovichSpaces.CochainSymbols
open C.Rec
attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc
variable {p : ℕ} [Fact p.Prime] {R ι X Y : Type} [CommRing R] [Algebra ℂ_[p] R] [Fintype ι] [DecidableEq ι] {r : ℝ}

section
variable {x : Pt p R} {Z : Set (Pt p R)} {φ ψ : AlexanderSpanierDeRhamCochain p R} {k : ℤ}

theorem exact_null (m : φ ∈ deRhamComplex.deg k) (h : ∀ x ∈ Z, φ ∈ (small r).null x) : (small r).Exact Z k φ :=
  ⟨m, 0, Cx.Closed.zero.1, by rwa [AddMonoidHom.map_zero, sub_zero]⟩

theorem Rep.exact {a b} (h : Rep k φ a) (h' : Rep k ψ b) (r0 : 0 < r) : a - b ∈ CompactSupportCoboundaries Z k → (small r).Exact Z k (φ - ψ) := fun ⟨_, ⟨β, m⟩, K, s, c, n⟩ =>
  ⟨(deRhamComplex.deg k).sub_mem h.1 h'.1, β, ⟨m.1, fun _ _ => m.reg, K, s, c, fun x z => AlexanderSpanierDeRhamCochain.small_of_bdd (m.bdd ((n x z.1).1 z.2)) le_rfl r0⟩, fun x z => by
    rw [sub_sub]; exact AlexanderSpanierDeRhamCochain.small_of_bdd (h.sub_bdd (h'.add (sub_add_cancel k 1 ▸ m.D)) (by rw [← sub_sub]; exact (n x z).2)) le_rfl r0⟩

theorem bdd_mul {A B C : ℝ} (h : φ ∈ AlexanderSpanierDeRhamCochain.bdd x A) (h' : ψ ∈ AlexanderSpanierDeRhamCochain.bdd x B) (l : A * B ≤ C) (a : 0 ≤ A := by positivity) (b : 0 ≤ B := by positivity) :
    φ * ψ ∈ AlexanderSpanierDeRhamCochain.bdd x C := AlexanderSpanierDeRhamCochain.bdd_mono (AlexanderSpanierDeRhamCochain.bdd_mul h h' a b) l

variable (p) in
def fac (u : R) : AlexanderSpanierDeRhamCochain p R := AlexanderSpanierDeRhamCochain.inv (1 / 2 / 2) u * AlexanderSpanierDeRhamCochain.radialCocycle (1 / 2) u

theorem bdd_fac (x : Pt p R) (u : R) : fac p u ∈ AlexanderSpanierDeRhamCochain.bdd x 2 := by
  by_cases e : x u = 1 / 2
  · exact bdd_mul (AlexanderSpanierDeRhamCochain.bdd_inv (by simp) (by linarith)) (AlexanderSpanierDeRhamCochain.bdd_D (AlexanderSpanierDeRhamCochain.bdd_ind _)) (by simp [e])
  · exact bdd_null (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne e))

theorem fac_sub {u v : R} (h : x (v - u) < 1 / 2) : fac p u - fac p v ∈ AlexanderSpanierDeRhamCochain.bdd x (4 * x (v - u)) := by
  have ul (y : Pt p R) : y v ≤ max (y (v - u)) (y u) ∧ y u ≤ max (y (v - u)) (y v) :=
    ⟨by simpa using y.add_le (v - u) u, by simpa [map_sub_rev y u] using y.add_le (u - v) v⟩
  have q : x u = 1 / 2 ↔ x v = 1 / 2 := by have := ul x; grind
  by_cases e : x u = 1 / 2
  swap; · exact bdd_null (sub_mem (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne e)) (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne (q.not.1 e))))
  have e' := q.1 e
  have l : 1 / 2 / 2 < x u := by linarith
  have l' : 1 / 2 / 2 < x v := by linarith
  rw [fac, fac, ← sub_add_sub_cancel _ (AlexanderSpanierDeRhamCochain.inv (1 / 2 / 2) v * AlexanderSpanierDeRhamCochain.radialCocycle (1 / 2) u : AlexanderSpanierDeRhamCochain p R), ← sub_mul, ← mul_sub]
  refine add_mem (bdd_mul (A := x (v - u) / (x u * x v)) ?_ (AlexanderSpanierDeRhamCochain.bdd_D (AlexanderSpanierDeRhamCochain.bdd_ind _)) (le_of_eq (by rw [e, e']; ring))) (bdd_null (AlexanderSpanierDeRhamCochain.mul_null _ ?_))
  · rw [AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.inv, ← map_sub AlexanderSpanierDeRhamCochain.fn]
    have t : Tendsto (fun w : R → ℂ_[p] => ‖w v - w u‖) x.near (𝓝 (x (v - u))) := by simpa using x.tendsto_eval (.X v - .X u)
    refine AlexanderSpanierDeRhamCochain.bdd_fn ((Calc.analyticCylSubalgebra x).sub_mem (Pt.isAnalytic_cylinderInv l) (Pt.isAnalytic_cylinderInv l'))
      ((t.div ((x.tendsto_coord u).mul (x.tendsto_coord v)) (by simp [e, e'])).congr' ?_)
    filter_upwards [(x.tendsto_coord u).eventually_const_lt l, (x.tendsto_coord v).eventually_const_lt l'] with w a b
    rw [CylinderFunction.sub_apply, CylinderFunction.inv_apply, CylinderFunction.inv_apply, if_pos ⟨by simp, a⟩, if_pos ⟨by simp, b⟩,
      inv_sub_inv (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))]; simp
  · rw [AlexanderSpanierDeRhamCochain.radialCocycle, AlexanderSpanierDeRhamCochain.radialCocycle, ← AlexanderSpanierDeRhamCochain.D.map_sub, AlexanderSpanierDeRhamCochain.ind, AlexanderSpanierDeRhamCochain.ind, ← map_sub AlexanderSpanierDeRhamCochain.step]
    refine AlexanderSpanierDeRhamCochain.null_D (AlexanderSpanierDeRhamCochain.null_step ((((Pt.continuous_val _).tendsto x).eventually_lt_const h).mono fun y h => ?_))
    have : y u ≤ 1 / 2 ↔ y v ≤ 1 / 2 := ⟨fun a => (ul y).1.trans (max_le h.le a), fun a => (ul y).2.trans (max_le h.le a)⟩
    simp only [Pi.sub_apply, indicator_apply, mem_setOf_eq, this, sub_self]

theorem symbol_sub {u v : ι → R} (r0 : 0 ≤ r) (r1 : r < 1 / 2) (h : ∀ i, x (v i - u i) ≤ r) :
    AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) u ∈ AlexanderSpanierDeRhamCochain.bdd x (4 ^ Fintype.card ι) ∧
      AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) u - AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) v ∈ AlexanderSpanierDeRhamCochain.bdd x (4 ^ Fintype.card ι * r) := by
  simp only [← Finset.card_univ, ← Finset.length_toList, AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, ← fac.eq_1]
  induction (Finset.univ : Finset ι).toList with
  | nil =>
    simp only [List.map_nil, List.prod_nil, sub_self]
    exact ⟨by rw [← map_one AlexanderSpanierDeRhamCochain.step]; exact AlexanderSpanierDeRhamCochain.bdd_step (by simp), zero_mem _⟩
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have e (a b c d : AlexanderSpanierDeRhamCochain p R) : a * b - c * d = (a - c) * b + c * (b - d) := by rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [e]
    exact ⟨bdd_mul (bdd_fac x _) ih.1 (by gcongr; norm_num), add_mem (bdd_mul (fac_sub ((h i).trans_lt r1)) ih.1 (by rw [mul_right_comm]; grw [h i]))
      (bdd_mul (bdd_fac x _) ih.2 (by rw [mul_assoc]; gcongr; norm_num))⟩
end

variable {D : Disc p ι X} {ω ω' : AlexanderSpanierDeRhamCochain p (Hol D)} {α β : M p ι}

theorem norm_ap (α : M p ι) (a) : ‖α a‖ ≤ ‖α‖ := M.norm_le_iff.1 le_rfl a

theorem hasPolar_pole (r0 : 0 < r) (c : ℂ_[p]) (a) : HasPolar D r (c • AlexanderSpanierDeRhamCochain.pole D a) (c • M.single a) :=
  ⟨{a}, by simp +contextual [M.single_apply, r0], by
    rw [Finset.sum_singleton, show (c • M.single a) a = c by simp [M.single_apply], sub_self]; exact .zero⟩

theorem hasPolar_iff (r0 : 0 < r) : HasPolar D r ω α ↔ ∃ c : Pole p ι →₀ ℂ_[p], (∀ a, ‖α a - c a‖ < r) ∧
    (small r).Exact (spec D) (Fintype.card ι) (ω - c.linearCombination _ (AlexanderSpanierDeRhamCochain.pole D)) := by
  classical
  refine ⟨fun ⟨s, l, e⟩ => ⟨∑ a ∈ s, .single a (α a), fun a => by by_cases m : a ∈ s <;> simp [Finsupp.single_apply, m, r0, l],
    by simpa only [map_sum, Finsupp.linearCombination_single] using e⟩, fun ⟨c, l, e⟩ =>
      ⟨c.support, fun a m => by simpa [Finsupp.notMem_support_iff.1 m] using l a, ?_⟩⟩
  have := e.sub (c.support.sum_induction (fun a => (α a - c a) • AlexanderSpanierDeRhamCochain.pole D a) _ (fun _ _ => .add) .zero fun a _ =>
    ((hasPolar_pole r0 _ a).exact_iff r0).2 ((norm_smul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (Symb.norm_single a)).trans_lt (l a))))
  simpa only [sub_smul, Finset.sum_sub_distrib, Finsupp.linearCombination_apply, Finsupp.sum, sub_sub_sub_cancel_right] using this

theorem add_lt {a b c : ℂ_[p]} (h : ‖a‖ < r) (k : ‖b‖ < r) (e : c = a + b) : ‖c‖ < r := e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

def Pol (ω : AlexanderSpanierDeRhamCochain p (Hol D)) (α : M p ι) : Prop := ∀ r > 0, HasPolar D r ω α

theorem Pol.limit (h : ∀ r > 0, ∃ ω' β, Pol ω' β ∧ (small r).Exact (spec D) (Fintype.card ι) (ω - ω') ∧ ‖α - β‖ < r) : Pol ω α := fun r r0 => by
  obtain ⟨ω', β, h, e, l⟩ := h r r0
  obtain ⟨c, l', e'⟩ := (hasPolar_iff r0).1 (h r r0)
  exact (hasPolar_iff r0).2 ⟨c, fun a => add_lt ((norm_ap _ a).trans_lt l) (l' a) (by simp), by simpa only [sub_add_sub_cancel] using e.add e'⟩

theorem Pol.add (h : Pol ω α) (h' : Pol ω' β) : Pol (ω + ω') (α + β) := fun r r0 => by
  obtain ⟨c, l, e⟩ := (hasPolar_iff r0).1 (h r r0)
  obtain ⟨c', l', e'⟩ := (hasPolar_iff r0).1 (h' r r0)
  exact (hasPolar_iff r0).2 ⟨c + c', fun a => add_lt (l a) (l' a) (add_sub_add_comm ..), by rw [LinearMap.map_add, add_sub_add_comm]; exact e.add e'⟩

theorem Pol.zero : Pol (D := D) 0 0 := fun r r0 => ⟨∅, by simp [r0], by rw [Finset.sum_empty, sub_self]; exact .zero⟩

theorem Pol.smul (h : Pol ω α) (c : ℂ_[p]) : Pol (c • ω) (c • α) := by
  obtain rfl | c0 := eq_or_ne c 0
  · rw [zero_smul, zero_smul]; exact .zero
  intro r r0
  have n := norm_pos_iff.2 c0
  obtain ⟨s, l, e⟩ := h _ (div_pos r0 n)
  refine ⟨s, fun a m => by simpa [lt_div_iff₀' n] using l a m, ?_⟩
  simpa only [smul_sub, s.smul_sum, ZeroAtInftyContinuousMap.smul_apply, smul_assoc] using
    e.weighted_smul (s := fun _ => r) c0 fun _ _ => ⟨by positivity, (mul_div_cancel₀ _ n.ne').le⟩

def Has (a : 𝔸 p (Hol D)) (α : M p ι) : Prop := ∃ ω, Rep (Fintype.card ι) ω a ∧ Pol ω α

theorem Has.pol {a b} (h : Has a α) (m : Rep (Fintype.card ι) ω b) (e : b - a ∈ CompactSupportCoboundaries (spec D) (Fintype.card ι) := by simp) : Pol ω α :=
  let ⟨_, m', h⟩ := h; .limit fun _ r0 => ⟨_, _, h, m.exact m' r0 e, by simpa⟩

variable (p) in
abbrev half (u : ι → R) : 𝔸 p R := symb p (fun _ => 1 / 2) u

theorem rep_half (g : Hol D) (u : ι → Hol D) : Rep (Fintype.card ι) (AlexanderSpanierDeRhamCochain.var g * AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) u) (g • half p u) :=
  (rep_symb p (fun _ => one_half_pos) u).smul g

def val : Hol D →ₐ[ℂ_[p]] X → ℂ_[p] := (holAlg D).val
theorem val_inj : Function.Injective (val (D := D)) := Subtype.val_injective
theorem val_mem (f : Hol D) : val f ∈ D.hol := Hol.mem D f
theorem lift {f} (h : f ∈ D.hol) : ∃ F : Hol D, val F = f := ⟨(⟨f, h⟩ : holAlg D), rfl⟩
theorem lifts {f : ι → _} (h : ∀ i, f i ∈ D.hol) : ∃ F : ι → Hol D, val ∘ F = f := ⟨fun i => (⟨f i, h i⟩ : holAlg D), rfl⟩
theorem liftM {A : Matrix ι ι _} (h : ∀ i j, A i j ∈ D.hol) :
    ∃ B : Matrix ι ι (Hol D), A.det = val B.det ∧ ∀ u, A *ᵥ (val ∘ u) = val ∘ (B *ᵥ u) := by
  obtain ⟨B, rfl⟩ : ∃ B : Matrix ι ι (Hol D), val.mapMatrix B = A := ⟨fun i j => (⟨_, h i j⟩ : holAlg D), rfl⟩
  exact ⟨B, (val.map_det B).symm, fun u => funext fun i => (val.toRingHom.map_mulVec B u i).symm⟩
theorem mk_val (f : Hol D) : Hol.mk D (val f) = f := Hol.ext (Hol.ev_mk (val_mem f))

variable (D) in
def pows (a : ι → PInvertedNaturals p) (i : ι) : Hol D := Hol.coord D i (a i)
theorem val_pows (a i x) : val (pows D a i) x = D.T x i (a i) := Hol.ev_mk (Disc.T_mem i _) x
theorem comp_pows (a) : val ∘ pows D a = D.pows a := funext₂ (val_pows a)
variable (D) in
theorem sys_pows (a : Pole p ι) : D.IsSys (val ∘ pows D a.e) := by rw [comp_pows]; exact Disc.isSys_pows a

theorem le_of_spec {x} (h : x ∈ spec D) {f : Hol D} (l : ∀ y, ‖val f y‖ ≤ r) : x f ≤ r :=
  let ⟨_, _, h⟩ := mem_iUnion₂.1 h; h f r fun y _ => l y

variable {P Q : ι → Hol D}

theorem spec_closure {x} (h : x ∈ spec D) : x ∈ closure (range (cpt D)) := by
  obtain ⟨ρ, m, h⟩ := mem_iUnion₂.1 h
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Disc.ReciprocityFractions.p_ne (p := p))) m.2
  have l' := Disc.ReciprocityFractions.p_lt (p := p)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (n := n) (Nat.pos_of_ne_zero (by rintro rfl; simpa using l.trans l'))
  rw [← e, norm_pow] at l l'
  have l := lt_of_pow_lt_pow_left₀ n (norm_nonneg _) l
  exact closure_mono (image_subset_range _ _) ((ball_eq_closure D ⟨m.1.trans l, lt_of_pow_lt_pow_left₀ n zero_le_one (by rwa [one_pow])⟩ ⟨c, rfl⟩).le
    fun f B H => h f B fun y hy => H y (hy.trans l.le))

theorem tube_ball (h : D.IsSys (val ∘ P)) (r1 : r < 1) : ∃ ρ ∈ Ioo 0 1, ∀ x ∈ spec D, x ∈ tube (fun _ => r) P → x ∈ ball D ρ := by
  obtain ⟨s, l, s1⟩ := exists_between (max_lt one_pos r1)
  obtain ⟨s0, l⟩ := max_lt_iff.1 l
  obtain ⟨a, A, -, hA, n⟩ := h.exists_near s0
  obtain ⟨ρ, ρ1, ρ0, H⟩ := ((lt_mem_nhds one_pos).and (eventually_all.2 fun i =>
    (Real.continuousAt_rpow_const 1 (a.e i : ℚ) (by simp)).eventually_const_lt (u := s) (by simpa))).exists_lt
  refine ⟨ρ, ⟨ρ0, ρ1⟩, fun x hx t => ?_⟩
  refine fun f B hf => Frequently.mem_of_closed (x := x) (s := {x | x f ≤ B}) ?_ (isClosed_le (Pt.continuous_val f) continuous_const)
  refine (mem_closure_iff_frequently.1 (spec_closure hx)).mp ((eventually_all.2 fun i => ((Pt.continuous_val _).tendsto x).eventually_le_const ((t i).trans_lt l)).mono ?_)
  rintro _ t ⟨y, rfl⟩
  refine hf y ((pi_norm_le_iff_of_nonneg ρ0.le).2 fun i => le_of_not_ge fun c => (H i).not_ge ?_)
  refine (Real.rpow_le_rpow ρ0.le c (Rat.cast_nonneg.2 (PInvertedNaturals.nonneg _))).trans ((norm_addChar _ _).ge.trans (AnalyticGerms₂.add_le (n i y) ?_ (sub_add_cancel _ _).symm))
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg s0.le fun j _ => (norm_mul_le_of_le ((Disc.mem_int.1 (hA i j)).2 y) (t j)).trans (one_mul _).le

theorem tube_compact (h : D.IsSys (val ∘ P)) (r1 : r < 1) : ∃ K ⊆ spec D, IsCompact K ∧ ∀ x ∈ spec D, x ∈ tube (fun _ => r) P → x ∈ K :=
  let ⟨_, m, h⟩ := tube_ball h r1; ⟨_, subset_biUnion_of_mem m, isCompact_ball D m.2, h⟩

theorem ok_tube_of_isSys (h : D.IsSys (val ∘ P)) (r1 : r < 1) : IsCompactlySupportedNear (spec D) (tube (fun _ => r) P) 1 :=
  let ⟨K, s, c, h⟩ := tube_compact h r1; ⟨rep_one.deg, K, s, c, fun x a b => by simp [h x a b]⟩

theorem law_sys (h : D.IsSys (val ∘ P)) (h' : D.IsSys (val ∘ Q)) (A : Matrix ι ι _) (e : A *ᵥ P = Q) :
    half p P - A.det • half p Q ∈ CompactSupportCoboundaries (spec D) (Fintype.card ι) := by
  simpa only [one_mul] using law (fun _ => one_half_pos) (fun _ => one_half_pos) A e (ok_tube_of_isSys h one_half_lt_one) (ok_tube_of_isSys h' one_half_lt_one)

theorem has_mon (a : Pole p ι) (b) : Has ((∏ i, pows D b i) • half p (pows D a.e)) (D.mul (D.mon b) (.single a)) := by
  rw [show D.mul (D.mon b) (.single a) = Symb.shift b (.single a) by ext; rw [Div.mul_mon, Symb.shift_apply]]
  refine ⟨_, rep_half _ _, ?_⟩
  by_cases! h : ∃ i, a.e i ≤ b i
  · obtain ⟨i, h⟩ := h
    obtain ⟨c, e⟩ := Div.exists_add h
    rw [Symb.shift_single_zero h]
    refine Has.pol ⟨_, rep_zero, .zero⟩ (rep_half _ _) ?_
    simpa only [one_mul, sub_zero] using kill (fun _ => one_half_pos) (ok_tube_of_isSys (sys_pows D a) one_half_lt_one)
      (Ideal.prod_mem _ (f := pows D b) (Finset.mem_univ i) (Ideal.mem_of_dvd _ (a := pows D a.e i)
        ⟨pows D (fun _ => c) i, val_inj (by ext; simp [val_pows, e, AddChar.map_add_eq_mul, mul_comm])⟩ (Ideal.subset_span ⟨i, rfl⟩)))
  · obtain ⟨a, rfl⟩ : ∃ c : Pole p ι, a = c.add b := by
      choose c e using fun i => Div.exists_add (h i).le
      exact ⟨⟨c, fun i => by simpa [e] using h i⟩, Pole.ext (funext e)⟩
    rw [Symb.shift_single]
    refine Has.pol ⟨AlexanderSpanierDeRhamCochain.pole D a, rep_symb p (fun _ => one_half_pos) (pows D a.e), fun r r0 => by simpa only [one_smul] using hasPolar_pole (D := D) r0 1 a⟩
      (rep_half _ _) (sub_mem_comm_iff.1 ?_)
    rw [← Matrix.det_diagonal]
    exact law_sys (sys_pows D _) (sys_pows D _) _ (funext fun i => val_inj (by ext; simp [Matrix.mulVec_diagonal, val_pows, Pole.add, AddChar.map_add_eq_mul, mul_comm]))

theorem pol_pole (g : Hol D) (a : Pole p ι) : Pol (AlexanderSpanierDeRhamCochain.var g * AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) (pows D a.e)) (D.mul (val g) (.single a)) := by
  have fin : D.IsFin (.single a) := Disc.inv_pows (D := D) a ▸ (Disc.isSys_pows a).isFin
  have H {f} (h : f ∈ D.poly ⊤) : ∃ F : Hol D, val F = f ∧ Has (F • half p (pows D a.e)) (D.mul f (.single a)) := by
    let S : Submonoid (X → ℂ_[p]) := ⟨⟨range D.mon, by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, Div.mon_add a b⟩⟩, 0, by ext; simp [Disc.mon]⟩
    replace h := (Algebra.adjoin_eq_span ℂ_[p] (S : Set (X → ℂ_[p]))).le ((Subring.closure_le (t := (Algebra.adjoin ℂ_[p] (S : Set (X → ℂ_[p]))).toSubring)).2
      (union_subset (image_subset_iff.2 fun c _ => Subalgebra.algebraMap_mem _ c) Algebra.subset_adjoin) h)
    rw [S.closure_eq] at h
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨b, rfl⟩ := h; exact ⟨_, by ext; simp [val_pows, Disc.mon], has_mon a b⟩
    | zero => exact ⟨0, map_zero _, by rw [zero_smul, Pi.zero_def, Disc.mul_const, zero_smul]; exact ⟨_, rep_zero, .zero⟩⟩
    | add _ _ _ _ h k =>
      obtain ⟨F, rfl, _, m, h⟩ := h; obtain ⟨G, rfl, _, m', h'⟩ := k
      exact ⟨_, map_add _ F G, by rw [add_smul, fin.add_mul (val_mem _) (val_mem _)]; exact ⟨_, m.add m', h.add h'⟩⟩
    | smul c _ _ h =>
      obtain ⟨F, rfl, _, m, h⟩ := h
      refine ⟨_, map_smul _ c F, ?_⟩
      rw [Algebra.smul_def c F, mul_smul, show c • val F = (fun _ => c) * val F from rfl, fin.mul_mul (Disc.ReciprocityFractions.cmem c) (val_mem _), Disc.mul_const]
      exact ⟨_, m.const c, h.smul c⟩
  obtain ⟨ρ, l, B, hB⟩ := fin.norm_mul_le
  obtain ⟨ρ', l', hT⟩ := tube_ball (sys_pows D a) one_half_lt_one
  refine .limit fun r r0 => ?_
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt r0 (max B (4 ^ Fintype.card ι))
  rw [max_mul_of_nonneg _ _ e0.le, max_lt_iff] at e1
  obtain ⟨f, hf, n⟩ := Disc.mem_holIn.1 (val_mem g) _ (max_lt l l'.2) ε e0
  obtain ⟨F, rfl, h⟩ := H hf
  refine ⟨_, _, h.pol (rep_half F (pows D a.e)), exact_null (sub_mem (rep_half _ _).1 (rep_half _ _).1) fun x hx => ?_, ?_⟩
  · by_cases t : x ∈ tube (fun _ => 1 / 2) (pows D a.e)
    · have := AlexanderSpanierDeRhamCochain.bdd_poly (x := x) id (.X g - .X F)
      simp only [map_sub, poly_X, MvPolynomial.aeval_X, id] at this
      rw [← sub_mul]
      exact AlexanderSpanierDeRhamCochain.small_of_bdd (bdd_mul (AlexanderSpanierDeRhamCochain.bdd_mono this (hT x hx t (g - F) ε fun y h => n y (le_max_of_le_right h)))
        (symbol_sub (v := pows D a.e) le_rfl one_half_pos (by simp)).1 (mul_comm _ _).le) (by positivity) e1.2
    · have := symbol_mem_nullNear (fun _ => one_half_pos) t
      exact AlexanderSpanierDeRhamCochain.small_of_bdd ((rep_half _ _).sub_bdd (rep_half _ _) (sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ this))) le_rfl r0
  · rw [← sub_add_cancel g F, map_add, fin.add_mul (val_mem _) (val_mem _), add_sub_cancel_right]
    exact (hB _ (val_mem (g - F)) ε fun y h => n y (le_max_of_le_left h)).trans_lt e1.1

theorem pol_int (h : D.IsSys (val ∘ P)) {g : Hol D} (hg : val g ∈ D.int) :
    Pol (AlexanderSpanierDeRhamCochain.var g * AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) P) (D.mul (val g) (D.inv (val ∘ P))) := .limit fun r r0 => by
  obtain ⟨ε, e0, e1, e2, e3⟩ := ((gt_mem_nhds one_half_pos).and ((gt_mem_nhds r0).and
    (((continuous_const_mul ((4 : ℝ) ^ Fintype.card ι)).tendsto' 0 0 (mul_zero _)).eventually_lt_const r0))).exists_gt
  obtain ⟨a, A, n⟩ := h.exists_near e0
  obtain ⟨B, b1, b2⟩ := liftM (D := D) (A := A) fun i j => Disc.mem_hol (n.2.1 i j)
  have hd : A.det ∈ D.int := Div.det_mem n.2.1
  have s : D.IsSys (A *ᵥ (val ∘ P)) := ⟨fun i => Subring.sum_mem _ fun j _ => mul_mem (n.2.1 i j) (h.1 j), ε, by linarith, a, 1, e0.le,
    fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, by simpa using n.2.2⟩
  have near := n.2.2
  rw [b2] at s near; rw [← comp_pows] at near
  refine ⟨_, _, pol_pole (g * B.det) a, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ (AlexanderSpanierDeRhamCochain.var (g * B.det) * AlexanderSpanierDeRhamCochain.symbol (fun _ => 1 / 2) (B *ᵥ P))]
    refine ((rep_half _ _).exact (rep_half _ _) r0 ?_).add (exact_null (sub_mem (rep_half _ _).1 (rep_half _ _).1) fun x hx => ?_)
    · rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (law_sys h s B rfl)
    · rw [← mul_sub]
      exact AlexanderSpanierDeRhamCochain.small_of_bdd (bdd_mul (AlexanderSpanierDeRhamCochain.bdd_mono (AlexanderSpanierDeRhamCochain.bdd_var _) (le_of_spec hx (f := g * B.det) (Disc.mem_int.1 (mul_mem hg (b1 ▸ hd :))).2))
        (symbol_sub e0.le e1 fun i => le_of_spec hx (near i)).2 (one_mul _).le) (by positivity) e3
  · obtain ⟨L, hL⟩ := D.exists_mulHom
    have := Disc.norm_mul_le (val_mem g) (Disc.mem_int.1 hg).2 (D.inv (val ∘ P) - D.mul A.det (.single a))
    rw [← hL ⟨_, hg⟩, map_sub, hL, hL, one_mul] at this
    have fin : D.IsFin (.single a) := Disc.inv_pows (D := D) a ▸ (Disc.isSys_pows a).isFin
    rw [map_mul, fin.mul_mul (val_mem _) (val_mem _), ← b1]
    exact (this.trans (h.norm_inv_sub n)).trans_lt e2

theorem mem_span {g : Hol D} {f} (h : f ∈ D.ideal (val ∘ P)) (e : val g = f := by rfl) : g ∈ Ideal.span (range P) := by
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  choose C hC using fun i => lift (c i).2
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨C, val_inj (by simp [e, ← h, hC, Subring.smul_def])⟩

theorem has_sys (h : D.IsSys (val ∘ P)) (g : Hol D) : Has (g • half p P) (D.mul (val g) (D.inv (val ∘ P))) := by
  obtain ⟨n, f, hf, e⟩ := h.exists_rem h.1 (val_mem g) fun a => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Disc.ReciprocityFractions.p_lt (p := p))).mul_const
    (D.coeff (val g) a)).norm.eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨c, e⟩ : ∃ c, val g - (fun _ => c) * f ∈ D.ideal (val ∘ P) := ⟨((p : ℂ_[p]) ^ n)⁻¹,
    Disc.ReciprocityFractions.ofEq (Disc.ReciprocityFractions.lmul (Disc.ReciprocityFractions.cmem ((p : ℂ_[p]) ^ n)⁻¹) e) (by ext; simp [mul_sub, NeZero.ne p])⟩
  obtain ⟨f, rfl⟩ := lift (Disc.mem_hol hf)
  rw [Div.inv_congr h (mul_mem (Disc.ReciprocityFractions.cmem c) (val_mem f)) e, h.isFin.mul_mul (Disc.ReciprocityFractions.cmem c) (val_mem f), Disc.mul_const]
  refine ⟨_, rep_half _ _, Has.pol ⟨_, (rep_half f P).const c, (pol_int h hf).smul c⟩ (rep_half _ _) ?_⟩
  rw [smul_smul, ← sub_smul g _ (half p P)]
  simpa only [one_mul] using kill (fun _ => one_half_pos) (ok_tube_of_isSys h one_half_lt_one) (mem_span (g := g - algebraMap _ _ c * f) e)

variable [Nonempty Y] {E : Disc p ι Y} {φ : X → Y}

theorem pull_pows (h : D.IsAdic E φ) (a) : val ∘ Hol.pull D E φ ∘ pows E a = (E.pows a · ∘ φ) :=
  funext₂ fun i x => (Hol.ev_pull h.1 x _).trans (val_pows a i _)

theorem isProper (h : D.IsAdic E φ) : IsProper (Hol.pull D E φ) (spec D) (spec E) := by
  refine ⟨Hol.mapsTo_pull h.1, fun V s c => ?_⟩
  obtain ⟨r, r1, H⟩ := (c.eventually_forall_of_forall_eventually (x₀ := (1 : ℝ)) (P := fun r x => ∀ i, x (pows E 1 i) < r) fun x hx => by
    obtain ⟨ρ, m, hx⟩ := mem_iUnion₂.1 (s hx)
    exact eventually_all.2 fun i => (isOpen_lt (Pt.continuous_val _).snd' continuous_fst).mem_nhds ((((mem_ball_iff E m).1 hx).2 i).trans_lt m.2)).exists_lt
  obtain ⟨K, s', c', T⟩ := tube_compact (P := Hol.pull D E φ ∘ pows E 1) (pull_pows h 1 ▸ h.2) r1
  convert c'.inter_right (c.isClosed.preimage (Pt.continuous_comap (Hol.pull D E φ))) using 1
  exact ext fun x => and_congr_left fun m => ⟨fun a => T x a fun i => (H _ m i).le, @s' x⟩

theorem Pol.map (h : D.IsAdic E φ) {ω : AlexanderSpanierDeRhamCochain p (Hol E)} (H : Pol ω α) : Pol (AlexanderSpanierDeRhamCochain.map (Hol.pull D E φ) ω) (D.pull E φ α) := .limit fun r r0 => by
  have one (a) : Pol (AlexanderSpanierDeRhamCochain.map (Hol.pull D E φ) (AlexanderSpanierDeRhamCochain.pole E a)) (D.pull E φ (.single a)) := by
    have := (has_sys (P := Hol.pull D E φ ∘ pows E a.e) (pull_pows h a.e ▸ h.isSys (Disc.isSys_pows a)) 1).pol
      (rep_symb p (fun _ => one_half_pos) (Hol.pull D E φ ∘ pows E a.e)) (by simp [half])
    rw [map_one, Pi.one_def, Disc.mul_const, one_smul, pull_pows h, ← Symb.pull_single h] at this
    simpa only [AlexanderSpanierDeRhamCochain.pole, AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, map_list_prod, List.map_map, Function.comp_def, map_mul, AlexanderSpanierDeRhamCochain.map_inv, AlexanderSpanierDeRhamCochain.map_radialCocycle, pows] using this
  have r2 := half_pos r0
  obtain ⟨s, l, e⟩ := H _ r2
  have e := (e.exact_weighted_map (isProper h)).exact_weighted_mono (s := fun _ => r) fun _ _ => ⟨r2.le, half_le_self r0.le⟩
  rw [map_sub] at e
  refine ⟨_, D.pull E φ (∑ a ∈ s, α a • .single a), ?_, e, ?_⟩
  · simp only [map_sum, map_smul]; exact Finset.sum_hom_rel .zero fun a _ _ => ((one a).smul _).add
  · classical
    rw [← map_sub]
    refine ((h.norm_pull_le _).trans (M.norm_le_iff.2 fun b => ?_)).trans_lt (half_lt_self r0)
    have : (∑ a ∈ s, α a • M.single a) b = ∑ a ∈ s, α a * M.single a b := map_sum (AddMonoidHom.mk' (fun α : M p ι => α b) fun _ _ => rfl) _ _
    by_cases m : b ∈ s <;> simp [this, M.single_apply, m, r2.le, fun m => (l b m).le]

end ArtinSoluble.L.BerkovichSpaces.CochainSymbols
