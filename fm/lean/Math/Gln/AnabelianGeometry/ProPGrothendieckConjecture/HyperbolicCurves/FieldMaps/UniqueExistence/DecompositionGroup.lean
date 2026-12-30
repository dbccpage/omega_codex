import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TranscendenceInduction.OuterImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
section
variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ] {v : Valuation Ω Γ}
variable (v) in
def SameLeadingTerm (a b : Ω) : Prop := v (a - b) < v b
theorem nr_eq {a b} (h : SameLeadingTerm v a b) : v a = v b := v.map_eq_of_sub_lt h
theorem nr_rfl {a} (h : a ≠ 0) : SameLeadingTerm v a a := by simpa [SameLeadingTerm, pos_iff_ne_zero] using h
theorem nr_symm {a b} (h : SameLeadingTerm v a b) : SameLeadingTerm v b a := by rwa [SameLeadingTerm, nr_eq h, v.map_sub_swap]
theorem nr_trans {a b c} (h : SameLeadingTerm v a b) (k : SameLeadingTerm v b c) : SameLeadingTerm v a c := by
  have := v.map_add_lt (h.trans_eq (nr_eq k)) k
  rwa [sub_add_sub_cancel] at this
theorem nr_ne {a b} (h : SameLeadingTerm v a b) : b ≠ 0 := by
  rintro rfl
  simp [SameLeadingTerm] at h
theorem nr_mul {a b c d} (h : SameLeadingTerm v a b) (k : SameLeadingTerm v c d) : SameLeadingTerm v (a * c) (b * d) := by
  have l : ∀ {a b c}, SameLeadingTerm v a b → c ≠ 0 → SameLeadingTerm v (c * a) (c * b) := fun h o => by
    rw [SameLeadingTerm, ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 ((map_ne_zero v).2 o))
  refine nr_trans (l k (nr_ne (nr_symm h))) ?_
  rw [mul_comm a, mul_comm b]
  exact l h (nr_ne k)
theorem nr_pow {a b} (h : SameLeadingTerm v a b) (n : ℕ) : SameLeadingTerm v (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact nr_rfl one_ne_zero
  | succ n ih => rw [pow_succ, pow_succ]; exact nr_mul ih h
variable {L : Type} [Field L] [Algebra L Ω]
theorem nr_map {s : Ω ≃ₐ[L] Ω} (hs : ∀ x, v (s x) = v x) {a b} (h : SameLeadingTerm v a b) : SameLeadingTerm v (s a) (s b) := by rwa [SameLeadingTerm, ← map_sub, hs, hs]
variable (v L) in
def valuationPreservingSubgroup : Subgroup (Ω ≃ₐ[L] Ω) where
  carrier := {s | ∀ x, v (s x) = v x}
  one_mem' := fun _ => rfl
  mul_mem' := fun a b x => (a _).trans (b x)
  inv_mem' := fun {s} a x => (a _).symm.trans (congrArg v (s.apply_symm_apply x))
theorem nr_wild {F : IntermediateField L Ω} (hF : ∀ s : Ω ≃ₐ[L] Ω, ∀ x ∈ F, s x ∈ F) {n : ℕ} (vn : v n = 1) {s : Ω ≃ₐ[L] Ω} (hn : ∀ x ∈ F, (s ^ n) x = x)
    (h : ∀ x ∈ F, x ≠ 0 → SameLeadingTerm v (s x) x) : ∀ y ∈ F, s y = y := fun y hy => by
  by_contra o
  have x0 := sub_ne_zero.2 o
  have m := sub_mem (hF s y hy) hy
  have a : ∀ i : ℕ, SameLeadingTerm v ((s ^ i) (s y - y)) (s y - y) := fun i => by
    induction i with
    | zero => exact nr_rfl x0
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply]; exact nr_trans (h _ (hF _ _ m) (nr_ne (nr_symm ih))) ih
  have b := v.map_sum_lt (s := Finset.range n) ((map_ne_zero v).2 x0) fun i _ => a i
  have c : ∑ i ∈ Finset.range n, (s ^ i) (s y - y) = 0 := by
    simp only [map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub fun i => (s ^ i) y, hn y hy]; simp
  rw [Finset.sum_sub_distrib, c, zero_sub, v.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, vn, one_mul] at b
  exact b.false
theorem nr_tame {F : IntermediateField L Ω} (hF : ∀ s : Ω ≃ₐ[L] Ω, ∀ x ∈ F, s x ∈ F) {n : ℕ} (n0 : 0 < n) (vn : v n = 1) (hn : ∀ s : Ω ≃ₐ[L] Ω, ∀ x ∈ F, (s ^ n) x = x)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) {d u : Ω ≃ₐ[L] Ω} (hd : d ∈ valuationPreservingSubgroup v L) (u1 : u ∈ valuationPreservingSubgroup v L) (hu : ∀ x, v x ≤ 1 → v (u x - x) < 1) :
    ∃ a : ℕ, ∀ x ∈ F, ((u ^ a)⁻¹ * (d * u * d⁻¹)) x = x := by
  have : NeZero n := ⟨n0.ne'⟩
  have un : ∀ c, v c = 1 → SameLeadingTerm v (u c) c := fun c h => (hu c h.le).trans_eq h.symm
  have it : ∀ {x c}, x ≠ 0 → v c = 1 → SameLeadingTerm v (u x) (c * x) → ∀ m : ℕ, SameLeadingTerm v ((u ^ m) x) (c ^ m * x) := fun {x c} x0 h k m => by
    induction m with
    | zero => simpa using nr_rfl x0
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ, mul_assoc]
      refine nr_trans (nr_map u1 ih) ?_
      rw [map_mul, map_pow]
      exact nr_mul (nr_pow (un c h) m) k
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (ξ := d ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨a, nr_wild hF vn (hn _) fun x m x0 => ?_⟩
  have v0 := (map_ne_zero v).2 x0
  have vc : v (u x / x) = 1 := by rw [map_div₀, u1, div_self v0]
  have b := it x0 vc (by rw [div_mul_cancel₀ _ x0]; exact nr_rfl ((map_ne_zero u).2 x0)) n
  rw [hn u x m] at b
  have c := nr_mul (nr_symm b) (nr_rfl (inv_ne_zero x0))
  rw [mul_inv_cancel_right₀ x0, mul_inv_cancel₀ x0, SameLeadingTerm, map_one, ← one_pow (M := Ω) n, hζ.pow_sub_pow_eq_prod_sub_mul _ _ n0, map_prod] at c
  obtain ⟨η, h1, h2⟩ : ∃ η ∈ Polynomial.nthRootsFinset n (1 : Ω), v (u x / x - η * 1) < 1 := by
    by_contra! o
    exact c.not_ge (Finset.one_le_prod' o)
  rw [Polynomial.mem_nthRootsFinset n0] at h1
  have vη : v η = 1 := by
    rw [← vc, mul_one, v.map_sub_swap] at h2
    exact (v.map_eq_of_sub_lt h2).trans vc
  have e : SameLeadingTerm v (u x) (η * x) := by
    have := nr_mul (show SameLeadingTerm v (u x / x) η by rw [SameLeadingTerm, vη]; simpa using h2) (nr_rfl x0)
    rwa [div_mul_cancel₀ _ x0] at this
  have f := nr_map hd (nr_mul e (un (d⁻¹ x / x) (by rw [map_div₀, inv_mem hd, div_self v0])))
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one h1
  rw [← map_mul, mul_assoc, mul_div_cancel₀ _ x0, map_mul d, map_pow, ← ha, ← pow_mul, mul_comm a, pow_mul, ← AlgEquiv.mul_apply d d⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at f
  have g := nr_map (inv_mem (pow_mem u1 a)) (nr_trans f (nr_symm (it x0 vη e a)))
  rwa [← AlgEquiv.mul_apply _ (u ^ a), inv_mul_cancel] at g
end
section
variable {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} {V : ValuationSubring Ω}
theorem nr_cyc (cv : ProPGrothendieck.Cv L ∅) (v : ProPGrothendieck.IsPlaceTrivialOnConstants K V) {d : Ω ≃ₐ[L] Ω} {u : ProPGrothendieck.Ge L} (hd : d ∈ valuationPreservingSubgroup V.valuation L) (hu : ∀ x ∈ V, V.valuation (u.1 x - x) < 1) :
    d * u * d⁻¹ ∈ (Subgroup.zpowers u.1).topologicalClosure := by
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨-, -, -, hin, -⟩ := geometricGroup_comparison 2 K Ω L ∅ cv
  have u1 : u.1 ∈ valuationPreservingSubgroup V.valuation L := FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V _ fun x => ((hin V v u).2 hu x).symm
  refine mem_closure_iff_nhds.2 fun t ht => ?_
  have h1 : (fun s => d * u * d⁻¹ * s⁻¹) ⁻¹' t ∈ nhds (1 : Ω ≃ₐ[L] Ω) := ContinuousAt.preimage_mem_nhds (continuous_const.mul continuous_inv).continuousAt (by rwa [inv_one, mul_one])
  obtain ⟨F, _, _, hF⟩ := (krullTopology_mem_nhds_one_iff_of_normal L Ω _).1 h1
  have n0 : 0 < Nat.card (F ≃ₐ[L] F) := Nat.card_pos
  have : NeZero (Nat.card (F ≃ₐ[L] F) : Ω) := ⟨Nat.cast_ne_zero.2 n0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (Nat.card (F ≃ₐ[L] F))
  obtain ⟨a, ha⟩ := nr_tame (F := F) (fun s x m => AlgEquiv.restrictNormal_commutes s F ⟨x, m⟩ ▸ (s.restrictNormal F ⟨x, m⟩).2) n0
    ((n1_val V this.1).2 ⟨natCast_mem V _, v.2 _ (isAlgebraic_natCast _).inv⟩) (fun s x m => by
      have := AlgEquiv.restrictNormal_commutes (s ^ Nat.card (F ≃ₐ[L] F)) F ⟨x, m⟩
      change algebraMap F Ω (AlgEquiv.restrictNormalHom F _ _) = _ at this
      rw [map_pow, pow_card_eq_one'] at this
      exact this.symm) hζ hd u1 fun x m => hu x ((V.valuation_le_one_iff x).1 m)
  refine ⟨u.1 ^ a, ?_, pow_mem (Subgroup.mem_zpowers _) a⟩
  have := hF ((mem_fixingSubgroup_iff _ _).2 ha)
  rwa [Set.mem_preimage, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
omit [CharZero K] [IsAlgClosed Ω] in
theorem nr_cl [Algebra.IsAlgebraic L Ω] : IsClosed (valuationPreservingSubgroup V.valuation L : Set (Ω ≃ₐ[L] Ω)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
  obtain ⟨x, hx⟩ := not_forall.1 hs
  refine Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := L) x).preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp)) fun t ht o => hx ?_
  exact (congrArg _ (s.symm_apply_eq.1 ht).symm).trans (o x)
theorem finiteIndex_sup_valuationPreservingSubgroup (cv : ProPGrothendieck.Cv L ∅) (v : ProPGrothendieck.IsPlaceTrivialOnConstants K V) : (ProPGrothendieck.Ge L ⊔ valuationPreservingSubgroup V.valuation L).FiniteIndex := by
  have := cv.2.2.2.1
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨-, hb, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison 2 K Ω L {V.comap (algebraMap L Ω)} ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, Set.finite_singleton _⟩
  have : CharZero (CurvesBelowTowersStatements.GeometricFunctionField L) := algebraRat.charZero _
  have := (isGalois_and_compactSpace_of_isAlgClosed (CurvesBelowTowersStatements.GeometricFunctionField L) Ω).1
  let f : (Ω ≃ₐ[L] Ω) → S := fun s => ⟨⟨(V.comap (s.symm : Ω →+* Ω)).comap (algebraMap (CurvesBelowTowersStatements.GeometricFunctionField L) Ω), fun c => v.2 _ (isAlgebraic_algEquiv_apply₂ s.symm (mem_algebraicClosure_iff.1 c.2)),
    fun e => v.1 (valuationSubring_eq_top_of_isAlgebraic (A := L) V fun a => s.symm.commutes a ▸ e.ge (ValuationSubring.mem_top (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L a)))⟩,
    (hS _).2 (ValuationSubring.ext _ _ fun a => iff_of_eq (congrArg (· ∈ V) (s.symm.commutes a)))⟩
  have : Finite ((Ω ≃ₐ[L] Ω) ⧸ (ProPGrothendieck.Ge L ⊔ valuationPreservingSubgroup V.valuation L)) := Finite.of_injective (fun q => f q.out) fun q r h => by
    rw [← q.out_eq, ← r.out_eq]
    obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := CurvesBelowTowersStatements.GeometricFunctionField L) (Ω := Ω) _ _ (congrArg (fun P : S => P.1.1) h)
    have a : r.out⁻¹ * (geometricGroupEquiv L g).1 * q.out ∈ valuationPreservingSubgroup V.valuation L := FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V _ fun x => (hg _).trans (iff_of_eq (congrArg (· ∈ V) (q.out.symm_apply_apply x)))
    have b := (Ge_normal₃ L).conj_mem _ (geometricGroupEquiv L g).2 r.out⁻¹
    refine (QuotientGroup.eq.2 ?_).symm
    convert mul_mem (Subgroup.mem_sup_left (inv_mem b)) (Subgroup.mem_sup_right a) using 1
    group
  exact Subgroup.finiteIndex_of_finite_quotient
end
end ProPGrothendieck.HyperbolicCurves
