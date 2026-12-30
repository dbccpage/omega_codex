import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.GenusFormulas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
def cncFd (M : CoordinatisedFunctionField k) (a : k) : Dv k M.F :=
  Finsupp.ofSupportFinite (fun P => if CoordinatisedFunctionField.xp P = some a then CoordinatisedFunctionField.e P else 0)
    ((finite_places_over_point (M := M) (some a)).subset fun P h => by
      by_contra hn
      exact h (if_neg hn))
theorem fibreDivisor_apply₂ (M : CoordinatisedFunctionField k) (a : k) (P : M.FunctionFieldPlace) : cncFd M a P = if CoordinatisedFunctionField.xp P = some a then CoordinatisedFunctionField.e P else 0 := rfl
theorem deg_fibreDivisor (hN : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) (a : k) : deg (cncFd M a) = M.deg := by
  rw [deg_eq_finsum, ← ((hN k M).2 (some a)).2.1]
  exact finsum_congr fun P => by rw [fibreDivisor_apply₂, finsum_eq_if]
theorem deg_finset_sum_divisor {M : CoordinatisedFunctionField k} {I : Type} (s : Finset I) (D : I → Dv k M.F) : deg (∑ i ∈ s, D i) = ∑ i ∈ s, deg (D i) := by
  induction s using Finset.induction_on with
  | empty => simp [deg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, deg_add, ih]
theorem ord_x_sub_const_eq_fibreDivisor {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} {z : k} (h : CoordinatisedFunctionField.xp P = some z) (y : k) : ord P (M.x - M.κ y) = cncFd M y P := by
  rw [fibreDivisor_apply₂]
  split_ifs with e
  · exact (e_some e).symm
  · obtain ⟨h1, h2⟩ := (xp_eq_some_iff_mem_and_ev_eq P z).1 h
    refine ((place_ev_ne_zero_iff P _).1 ?_).2
    rw [place_ev_sub₂ P h1 (const_mem_place₂ P y), place_ev_const, h2, sub_ne_zero]
    rintro rfl
    exact e h
theorem mul_x_sub_const_pow_mem_iff {M : CoordinatisedFunctionField k} {P : M.FunctionFieldPlace} {z : k} (h : CoordinatisedFunctionField.xp P = some z) (y : k) (m : ℕ) {f : M.F} (hf : f ≠ 0) :
    f * (M.x - M.κ y) ^ m ∈ P.1 ↔ -(m * cncFd M y P) ≤ ord P f := by
  rw [mem_iff_ord, ord_mul P hf (pow_ne_zero _ (x_sub_const_ne_zero y)), ord_pow, ord_x_sub_const_eq_fibreDivisor h]
  constructor <;> intro <;> linarith
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)
theorem lattice_exists_linearIndependent_reductions_riemannRoch (hL : LatticesReduceFullDimension) (hπ : IsResidueMap₂ O π) (hρ : ∀ j, T.ρ j ≠ 0) (D : Dv K M.F) : ∃ (n : ℕ) (f : Fin n → M.F), deg D + 1 - gen K M.F ≤ n ∧
    (∀ l, f l ∈ LL D) ∧ (∀ l v, f l ∈ Φ.R v) ∧ LinearIndependent k fun l v => Φ.r v (f l) := by
  haveI := (rr D).1
  haveI : Nonempty T.I := ⟨T.o⟩
  let b := Module.finBasis K (Submodule.span K (LL D))
  have hb : LinearIndependent K fun l (_ : Unit) => (b l : M.F) := by
    have := b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    exact LinearIndependent.of_comp (LinearMap.proj (R := K) (φ := fun _ : Unit => M.F) ()) this
  obtain ⟨w, -, h2, h3, h4⟩ := hL K k O π hπ Unit T.I (fun _ => M) T.c T.ρ (fun _ => 1) (fun _ => Φ) _ _
    (fun j => ⟨hρ j, one_ne_zero⟩) hb
  simp only [map_one, one_mul] at h3 h4
  refine ⟨_, fun l => w l (), ?_, fun l => ?_, fun l v => h3 l () v, ?_⟩
  · have := riemann_roch₂ D
    unfold dm at this
    omega
  · have h5 : Submodule.span K (Set.range w) ≤ (RiemannRochSubspace₄ D).comap (LinearMap.proj (R := K) (φ := fun _ : Unit => M.F) ()) := by
      rw [h2, Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact (b l).2
    exact (mem_riemannRochSpace_iff₆ D _).1 (h5 (Submodule.subset_span ⟨l, rfl⟩))
  · rw [Fintype.linearIndependent_iff] at h4 ⊢
    intro g hg
    refine h4 g (funext fun v => ?_)
    have := congrFun hg v.2
    simpa [Finset.sum_apply] using this
omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem exists_residue_eq_of_mem_direction {j : T.I} {ξ : k} {x : Option K} (h : In O π T (some (j, ξ)) x) :
    ∃ y, x = some y ∧ (y - T.c j) / T.ρ j ∈ O ∧ π ((y - T.c j) / T.ρ j) = ξ := by
  have h1 := h.1
  cases x with
  | none => simp [cl] at h1
  | some y =>
    simp only [cl] at h1
    split_ifs at h1 with e
    exact ⟨y, rfl, e, Option.some.inj h1⟩
omit [CharZero k] [IsAlgClosed k] [CharZero K] [IsAlgClosed K] in
theorem direction_eq_of_not_isAnnulusDirection {j l : T.I} {ξ : k} {η : Option k} (hA : ¬ IsAnnulusDirection π T (some (j, ξ))) (h : rd π T l η = some (j, ξ)) : l = j ∧ η = some ξ := by
  cases η with
  | some η => simpa [rd] using h
  | none =>
    by_cases ho : l = T.o
    · simp [rd, ho] at h
    · exact absurd ⟨l, ho, h.symm⟩ hA
variable (hu : ∀ x, ∃! w, In O π T w x) {ξ : k} {y : T.I → K} (hy : ∀ j, In O π T (some (j, ξ)) (some (y j))) {m : ℕ} {f : M.F}
  (hf : f ∈ LL ((m : ℤ) • ∑ j, cncFd M (y j))) (hR : ∀ v, f ∈ Φ.R v)
include hu hy hf hR
omit [CharZero k] [IsAlgClosed k] in
theorem mem_regionRing_of_ne {w : Option (T.I × k)} (hw : ∀ j, w ≠ some (j, ξ)) : f ∈ Φ.B w := by
  refine ⟨fun P hP => ?_, fun δ _ => hR _⟩
  rcases hf with rfl | hf
  · exact zero_mem _
  have h := hf P
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero] at h
  · rw [mem_iff_ord]; simpa using h
  intro j _
  rw [fibreDivisor_apply₂, if_neg]
  intro e
  exact hw j ((hu _).unique hP (e ▸ hy j))
theorem reduction_mem_riemannRoch_fibreDivisor (hρ : ∀ j, T.ρ j ≠ 0) (hA : ∀ j, ¬ IsAnnulusDirection π T (some (j, ξ))) (hC : ∀ w, ∀ f ∈ Φ.B w, ∀ δ, Φ.dw δ = w → Φ.r δ.1 f ∈ δ.2.1) (v : Φ.V) :
    Φ.r v f ∈ LL ((m : ℤ) • cncFd (Φ.F v) ξ) := by
  by_cases h0 : Φ.r v f = 0
  · exact .inl h0
  have f0 : f ≠ 0 := fun e => h0 (e ▸ (Φ.rs v).zero)
  refine .inr fun Q => ?_
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hQ : CoordinatisedFunctionField.xp Q = some ξ
  swap
  · rw [fibreDivisor_apply₂, if_neg hQ, mul_zero, neg_zero, ← mem_iff_ord]
    exact hC _ f (mem_regionRing_of_ne Φ hu hy hf hR fun j e => hQ (direction_eq_of_not_isAnnulusDirection (hA j) e).2) ⟨v, Q⟩ rfl
  obtain ⟨_, ⟨⟩, ha, hπ⟩ := exists_residue_eq_of_mem_direction (hy (Φ.i v))
  have ht : ∀ u, Φ.i u = Φ.i v → (M.x - M.κ (y (Φ.i v))) * M.κ (T.ρ (Φ.i v))⁻¹ ∈ Φ.R u ∧
      Φ.r u ((M.x - M.κ (y (Φ.i v))) * M.κ (T.ρ (Φ.i v))⁻¹) = (Φ.F u).x - (Φ.F u).κ ξ := by
    intro u e
    rw [← e] at ha hπ ⊢
    have e1 : (M.x - M.κ (y (Φ.i u))) * M.κ (T.ρ (Φ.i u))⁻¹ =
        (M.x - M.κ (T.c (Φ.i u))) / M.κ (T.ρ (Φ.i u)) - M.κ ((y (Φ.i u) - T.c (Φ.i u)) / T.ρ (Φ.i u)) := by
      rw [map_div₀, map_sub, map_inv₀]; ring
    have m1 : (M.x - M.κ (T.c (Φ.i u))) / M.κ (T.ρ (Φ.i u)) ∈ Φ.R u := by
      have := (Φ.ga u).2 0 O.zero_mem
      rw [map_zero, sub_zero] at this
      exact ((Φ.R u).valuation_le_one_iff _).1 this.le
    have m2 := ((Φ.ga u).1 _).2 ha
    rw [e1, (Φ.rs u).sub m1 m2, Φ.tx, Φ.cs u _ ha, hπ]
    exact ⟨sub_mem m1 m2, rfl⟩
  have hB : f * ((M.x - M.κ (y (Φ.i v))) * M.κ (T.ρ (Φ.i v))⁻¹) ^ m ∈ Φ.B (some (Φ.i v, ξ)) := by
    refine ⟨fun P hP => ?_, fun δ hδ => mul_mem (hR _) (pow_mem (ht _ (direction_eq_of_not_isAnnulusDirection (hA _) hδ).1).1 _)⟩
    obtain ⟨z, hz, -⟩ := exists_residue_eq_of_mem_direction hP
    rw [mul_pow, ← mul_assoc]
    refine mul_mem ?_ (pow_mem (const_mem_place₂ P _) _)
    rw [mul_x_sub_const_pow_mem_iff hz _ _ f0]
    have h := hf.resolve_left f0 P
    rwa [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single (Φ.i v) _ (by simp), smul_eq_mul] at h
    intro j _ hj
    rw [fibreDivisor_apply₂, if_neg]
    intro e
    exact hj (Prod.mk.inj (Option.some.inj ((hu _).unique hP (e ▸ hy j)))).1.symm
  have h := hC _ _ hB ⟨v, Q⟩ (by unfold Fa.dw; rw [hQ]; rfl)
  dsimp only at h
  rw [(Φ.rs v).mul _ (hR v) _ (pow_mem (ht v rfl).1 _), (Φ.rs v).pow (ht v rfl).1, (ht v rfl).2] at h
  exact (mul_x_sub_const_pow_mem_iff hQ _ _ h0).1 h
end
theorem cnc_of_lat_reg_chr_cnb : FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → LatticesReduceFullDimension → RegionValuesAndResidues → CharacterMultisetStatement → CNb → CNc := by
  intro hN _ h2 hL hR hC hb K _ _ _ k _ _ _ O π hπ T B M Φ hT hE Z hZ
  have hρ : ∀ j, T.ρ j ≠ 0 := fun j => (hT.ne j).1
  obtain ⟨hu, hx⟩ := hR K k O π hπ T B hT
  have hC1 := fun w f hf => ((hC K k O π hπ T B M Φ hT hE).1 w f hf).2
  have hfin : ((fun δ : Φ.GaussFamilyDirection => CoordinatisedFunctionField.xp δ.2) '' Z ∪ Option.map Prod.snd '' {w | IsAnnulusDirection π T w}).Finite :=
    (hZ.image _).union (finite_setOf_An.image _)
  obtain ⟨ξ, hξ⟩ := (hfin.preimage (Option.some_injective k).injOn).exists_notMem
  have hA : ∀ j, ¬ IsAnnulusDirection π T (some (j, ξ)) := fun j h => hξ (.inr ⟨_, h, rfl⟩)
  have hZξ : ∀ δ ∈ Z, CoordinatisedFunctionField.xp δ.2 ≠ some ξ := fun δ h e => hξ (.inl ⟨δ, h, e⟩)
  have hy : ∀ j, ∃ y, In O π T (some (j, ξ)) (some y) := fun j => by
    obtain ⟨x, h⟩ := (hx (some (j, ξ))).1
    obtain ⟨y, rfl, -⟩ := exists_residue_eq_of_mem_direction h
    exact ⟨y, h⟩
  choose y hy using hy
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ v, 2 * gen k (Φ.F v).F + Z.ncard ≤ m :=
    ⟨∑ v, (2 * gen k (Φ.F v).F + Z.ncard), fun v => Finset.single_le_sum (f := fun v => 2 * gen k (Φ.F v).F + Z.ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)⟩
  obtain ⟨n, f, hn, hf, hfR, hi⟩ := lattice_exists_linearIndependent_reductions_riemannRoch Φ hL hπ hρ ((m : ℤ) • ∑ j, cncFd M (y j))
  have h := hb k Φ.V Φ.F Z _ (fun δ => {ε | Φ.AreEdgeDirections ε δ}) (fun v => (m : ℤ) • cncFd (Φ.F v) ξ) n _ hZ
    (fun z hz => by rw [Finsupp.smul_apply, fibreDivisor_apply₂, if_neg (hZξ z hz), smul_zero])
    (fun v => by
      rw [deg_smul, deg_fibreDivisor hN]
      have h1 : (1 : ℤ) ≤ (Φ.F v).deg := by exact_mod_cast functionField_deg_pos _
      have h3 : (2 * gen k (Φ.F v).F + Z.ncard : ℤ) ≤ m := by exact_mod_cast hm v
      nlinarith [Int.natCast_nonneg m])
    hi (fun l v => reduction_mem_riemannRoch_fibreDivisor Φ hu hy (hf l) (hfR l) hρ hA hC1 v)
    (fun l z hz w _ e => (ed_class_eq_iff.1 e).2 _ (mem_regionRing_of_ne Φ hu hy (hf l) (hfR l) fun j e => hZξ z hz (direction_eq_of_not_isAnnulusDirection (hA j) e).2))
  have hs : ∑ v, ((Φ.F v).deg : ℤ) = ∑ _j : T.I, (M.deg : ℤ) := by
    rw [← Finset.sum_fiberwise Finset.univ Φ.i]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast (h2 K k O π hπ M T.I T.c T.ρ Φ hρ j).1
  simp only [deg_smul, deg_finset_sum_divisor, deg_fibreDivisor hN, add_sub_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hs] at h hn
  linarith
end ProPGrothendieck.NodalCurveReduction
