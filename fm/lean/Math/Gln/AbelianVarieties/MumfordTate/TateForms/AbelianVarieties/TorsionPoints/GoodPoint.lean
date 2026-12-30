import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.GenericFixedRing
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.SignCharacters
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {Z : Set Φ.T} (G : Gens Φ K Z)
def Gd (τ : Fin n → ℂ) (x : Fl g) : Prop := Φ.Ψ Φ.o x τ 0 ≠ 0 ∧ ∀ k, G.fn k x τ ≠ 0

theorem analyticAt_theta_zero_jointly (h : Φ.Fam l) (i : Φ.ι) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T) (x : Fl g) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × Fl g => Φ.Ψ i q.2 q.1 0) (τ, x) := by
  have hin : AnalyticAt ℂ (fun q : (Fin n → ℂ) × Fl g =>
      ((q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (τ, x) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  exact AnalyticAt.comp (f := fun q : (Fin n → ℂ) × Fl g =>
    ((q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (analyticOnNhd_theta_jointly h i _ ⟨hτ, trivial⟩) hin

theorem analyticAt_partialDeriv_theta_zero_jointly (h : Φ.Fam l) (i : Φ.ι) (k : Fin g) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T) (x : Fl g) :
    AnalyticAt ℂ (fun q : (Fin n → ℂ) × Fl g => pd k (Φ.Ψ i q.2 q.1) 0) (τ, x) := by
  have han := analyticOnNhd_theta_jointly h i
  have hin : AnalyticAt ℂ (fun q : (Fin n → ℂ) × Fl g =>
      ((q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (τ, x) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  have hD := AnalyticAt.comp (f := fun q : (Fin n → ℂ) × Fl g =>
    ((q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) (x := (τ, x))
    (AnalyticOnNhd.fderiv han _ ⟨hτ, trivial⟩) hin
  have hE := AnalyticAt.comp (ContinuousLinearMap.analyticAt (ContinuousLinearMap.apply ℂ ℂ
    (((0 : Fin n → ℂ), (0 : Fl g), (Pi.single k 1 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) _) hD
  refine AnalyticAt.congr hE ?_
  filter_upwards [(h.dom.1.preimage continuous_fst).mem_nhds (show (τ, x).1 ∈ Φ.T from hτ)] with q hq
  have hG := AnalyticAt.differentiableAt (han ((q.1, q.2, (0 : Fin g → ℂ)) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))
    ⟨hq, trivial⟩)
  have hc : HasFDerivAt (fun b : Fin g → ℂ => ((q.1, q.2, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ)))
      ((0 : (Fin g → ℂ) →L[ℂ] (Fin n → ℂ)).prod
        ((0 : (Fin g → ℂ) →L[ℂ] Fl g).prod (ContinuousLinearMap.id ℂ _))) 0 :=
    HasFDerivAt.prodMk (hasFDerivAt_const _ _) (HasFDerivAt.prodMk (hasFDerivAt_const _ _) (hasFDerivAt_id _))
  have hcomp := HasFDerivAt.fderiv (HasFDerivAt.comp (0 : Fin g → ℂ) (DifferentiableAt.hasFDerivAt hG) hc)
  simp only [pd]
  rw [show Φ.Ψ i q.2 q.1 = (fun w : (Fin n → ℂ) × Fl g × (Fin g → ℂ) => Φ.Ψ i w.2.1 w.1 w.2.2) ∘
    (fun b : Fin g → ℂ => ((q.1, q.2, b) : (Fin n → ℂ) × Fl g × (Fin g → ℂ))) from rfl, hcomp]
  simp

theorem analyticOnNhd_thetaForm_jointly (h : Φ.Fam l) (A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ) :
    AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × Fl g => form Φ A q.2 q.1) (Φ.T ×ˢ Set.univ) := by
  unfold form
  refine analyticOnNhd_aeval_int_mvPolynomial _ (fun j => ?_) A
  rintro ⟨τ, x⟩ ⟨hτ, -⟩
  cases j with
  | inl i => exact analyticAt_theta_zero_jointly h i hτ x
  | inr k => exact analyticAt_partialDeriv_theta_zero_jointly h Φ.o k hτ x

theorem analyticAt_thetaForm_characteristic (h : Φ.Fam l) (A : MvPolynomial (Φ.ι ⊕ Fin g) ℤ) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T) (x : Fl g) :
    AnalyticAt ℂ (fun x => form Φ A x τ) x :=
  (analyticOnNhd_thetaForm_jointly h A (τ, x) ⟨hτ, trivial⟩).comp (analyticAt_const.prod analyticAt_id)

theorem analyticAt_base_theta_characteristic (h : Φ.Fam l) {τ : Fin n → ℂ} (hτ : τ ∈ Φ.T) (x : Fl g) :
    AnalyticAt ℂ (fun x : Fl g => Φ.Ψ Φ.o x τ 0) x :=
  (analyticAt_theta_zero_jointly h Φ.o hτ x).comp (analyticAt_const.prod analyticAt_id)

theorem thetaForm_none_eq_theta_pow (x : Fl g) (τ : Fin n → ℂ) : form Φ (G.A none) x τ = Φ.Ψ Φ.o x τ 0 ^ G.e := by
  rw [G.hom.2]; simp [form]

theorem analyticAt_generators_and_good_periodic (h : Φ.Fam l) (τ : Φ.T) (x : Fl g) : AnalyticAt ℂ (fun x => Φ.Ψ Φ.o x τ 0) x ∧
    (Φ.Ψ Φ.o x τ 0 ≠ 0 → ∀ k, AnalyticAt ℂ (fun x => G.fn k x τ) x) ∧ ∀ a, Gd G τ (x + zc a) ↔ Gd G τ x := by
  obtain ⟨χ, -, hs⟩ := h.signs
  refine ⟨analyticAt_base_theta_characteristic h τ.2 x, fun hne k => ?_, fun a => ?_⟩
  · have he : (fun x => G.fn k x τ) = fun x => form Φ (G.A (some k)) x τ / form Φ (G.A none) x τ :=
      funext fun x => G.fn_eq k x τ
    rw [he]
    refine (analyticAt_thetaForm_characteristic h _ τ.2 x).div (analyticAt_thetaForm_characteristic h _ τ.2 x) ?_
    rw [thetaForm_none_eq_theta_pow]; exact pow_ne_zero _ hne
  · have h1 := ((hs τ τ.2).2 x a).1
    have hp : ∀ k, G.fn k (x + zc a) τ = G.fn k x τ := fun k => G.per k x a τ τ.2
    simp only [Gd, ne_eq, h1, hp]

theorem countable_base_field (h : Std Φ K l) : Countable K := by
  haveI : FiniteDimensional ℚ K := h.fin
  exact Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm

theorem countable_regular_subring (h : Std Φ K l) : Countable (RegK Φ K) := by
  haveI := levelRing_countable (N := 0) h
  exact (Subring.inclusion_injective (regularRing_le_levelRing Φ K 0)).countable

theorem countable_towerRing (h : Std Φ K l) {N : ℕ} (X : Tow Φ K N) : ((X.S : Set (BaseFunction Φ))).Countable := by
  classical
  haveI := countable_regular_subring h
  haveI : Countable (Polynomial (RegK Φ K)) := Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  haveI : IsDomain X.S := isDomain_of_le_analyticSubring h.fam (fun f hf => X.an f hf)
  let ι : RegK Φ K →+* X.S := Subring.inclusion X.le
  have hfin : ∀ p : Polynomial (RegK Φ K), p.Monic →
      {f : BaseFunction Φ | f ∈ X.S ∧ p.eval₂ (algebraMap (RegK Φ K) (BaseFunction Φ)) f = 0}.Finite := by
    intro p hm
    have hq : p.map ι ≠ 0 := (hm.map ι).ne_zero
    refine ((Polynomial.finite_setOfPred_isRoot hq).image Subtype.val).subset ?_
    rintro f ⟨hf, hp⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    show Polynomial.IsRoot _ _
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    apply Subtype.ext
    rw [show ((Polynomial.eval₂ ι ⟨f, hf⟩ p : X.S) : BaseFunction Φ) = X.S.subtype (Polynomial.eval₂ ι ⟨f, hf⟩ p) from rfl,
      Polynomial.hom_eval₂]
    exact hp
  refine (Set.countable_iUnion fun p : {p : Polynomial (RegK Φ K) // p.Monic} =>
    (hfin p.1 p.2).countable).mono ?_
  intro f hf
  obtain ⟨p, hm, hp⟩ := X.int f hf
  exact Set.mem_iUnion.2 ⟨⟨p, hm⟩, hf, hp⟩

theorem ncard_iUnion_le_sum_ncard {α ι : Type} [Fintype ι] (C : ι → Set α) : (⋃ k, C k).ncard ≤ ∑ k, (C k).ncard := by
  classical
  have key : ∀ s : Finset ι, (⋃ k ∈ s, C k).ncard ≤ ∑ k ∈ s, (C k).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  simpa using key Finset.univ

theorem rationalPoint_eight_smul_eq_add_int (M : ℕ) [NeZero M] (x : Fin (g + g) → ZMod M) :
    rq M (8 • fun i => ((x i).val : ℤ)) = rc (pt M (8 • x)) + zc (fun i => ((8 * (x i).val / M : ℕ) : ℤ)) := by
  funext i
  have hv : ((8 • x) i).val = 8 * (x i).val % M := by
    rw [Pi.smul_apply, ← ZMod.val_natCast (n := M) (8 * (x i).val)]
    congr 1
    rw [nsmul_eq_mul]; push_cast; rw [ZMod.natCast_zmod_val]
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hd : ((8 * (x i).val : ℕ) : ℂ) = ((8 * (x i).val % M : ℕ) : ℂ) + M * ((8 * (x i).val / M : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div (8 * (x i).val) M).symm
  simp only [rq, rc, pt, zc, Pi.add_apply, hv]
  rw [show ((8 • fun i => ((x i).val : ℤ)) i : ℂ) = ((8 * (x i).val : ℕ) : ℂ) by simp]
  rw [hd]
  simp only [Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

theorem exists_good_point (h : Std Φ K l) (hZ : Z.Nonempty) {N : ℕ → ℕ} (X : ∀ j, Tow Φ K (N j)) : ∃ τ : Φ.T,
    (∀ j, ∀ f ∈ Subring.closure (((X j).S : Set (BaseFunction Φ)) ∪ Set.range fun (r : K) _ => (r : ℂ)), f τ = 0 → f = 0) ∧ ∀ ε > (0 : ℝ), ∀ᶠ M : ℕ in Filter.atTop, Odd M →
      (Set.ncard {x : Fin (g + g) → ZMod M | ¬Gd G τ (rq M (8 • fun i => ((x i).val : ℤ)))} : ℝ) ≤ ε * M ^ (g + g) := by
  classical
  obtain ⟨z, hz⟩ := hZ
  choose xk hxk using fun k => G.ne k z hz
  let fk : Option (Fin G.κ) → BaseFunction Φ := fun k τ => form Φ (G.A k) (xk k) τ
  let s : Set (BaseFunction Φ) := (⋃ j, ((X j).S : Set (BaseFunction Φ))) ∪ Set.range (fun (r : K) (_ : Φ.T) => (r : ℂ)) ∪ Set.range fk
  have hsA : Subring.closure s ≤ AnalyticFunctionRing h.fam := by
    refine Subring.closure_le.2 ?_
    rintro f ((hf | ⟨r, rfl⟩) | ⟨k, rfl⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hf
      exact (X j).an f hj
    · exact const_mem_analyticSubring h.fam r
    · exact isAnalytic_restrict h.fam (F := fun τ => form Φ (G.A k) (xk k) τ) (fun τ hτ =>
        AnalyticAt.comp (f := fun τ' : Fin n → ℂ => (τ', xk k)) (x := τ)
          (analyticOnNhd_thetaForm_jointly h.fam (G.A k) (τ, xk k) ⟨hτ, trivial⟩) (analyticAt_id.prod analyticAt_const))
  haveI := countable_base_field h
  have hsC : s.Countable :=
    ((Set.countable_iUnion fun j => countable_towerRing h (X j)).union (Set.countable_range _)).union
      (Set.countable_range _)
  haveI : Countable (Subring.closure s) := (countable_subring_closure hsC).to_subtype
  obtain ⟨τ, hτ⟩ := gen_pt h.fam (Subring.closure s) hsA
  refine ⟨τ, fun j f hf h0 => hτ f (Subring.closure_mono ?_ hf) h0, fun ε hε => ?_⟩
  · rintro f (hf | hf)
    · exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨j, hf⟩))
    · exact Or.inl (Or.inr hf)
  obtain ⟨χ, -, hs⟩ := h.fam.signs
  let F : Option (Fin G.κ) → Fl g → ℂ := fun k => Option.elim k (fun x => Φ.Ψ Φ.o x τ 0)
    (fun k x => form Φ (G.A (some k)) x τ)
  have hFan : ∀ k, AnalyticOnNhd ℂ (F k) Set.univ := by
    rintro (_ | k) x -
    · exact analyticAt_base_theta_characteristic h.fam τ.2 x
    · exact analyticAt_thetaForm_characteristic h.fam _ τ.2 x
  have hFne : ∀ k, F k ≠ 0 := by
    rintro (_ | k) h0
    · obtain ⟨x, hx⟩ := (hs τ τ.2).1
      exact hx (congrFun h0 x)
    · have h1 : fk (some k) τ ≠ 0 := fun h2 => by
        have := congrFun (hτ (fk (some k)) (Subring.subset_closure (Or.inr ⟨some k, rfl⟩)) h2) z
        exact hxk (some k) this
      exact h1 (congrFun h0 (xk (some k)))
  have hε' : 0 < ε / (G.κ + 1) := div_pos hε (by positivity)
  choose η hη hev using fun k => mostTorsionFarFromZeros_holds (g + g) (F k) (hFan k) (hFne k) _ hε'
  filter_upwards [Filter.eventually_all.2 hev, Filter.eventually_gt_atTop 0] with M hM hM0 hodd
  haveI : NeZero M := ⟨by omega⟩
  have hcop : Nat.Coprime 8 M := by
    have : Nat.Coprime 2 M := Nat.coprime_two_left.2 hodd
    simpa using Nat.Coprime.pow_left 3 this
  have hinj : Function.Injective (fun x : Fin (g + g) → ZMod M => 8 • x) := by
    intro x y hxy
    funext i
    have := congrFun hxy i
    simp only [Pi.smul_apply, nsmul_eq_mul] at this
    exact (ZMod.unitOfCoprime 8 hcop).isUnit.mul_left_cancel this
  have hsurj : ∀ m : Fin (g + g) → ZMod M, m ∈ Set.range (fun x : Fin (g + g) → ZMod M => 8 • x) := fun m =>
    ⟨fun i => ((8 : ℕ) : ZMod M)⁻¹ * m i, funext fun i => by
      simp only [Pi.smul_apply, nsmul_eq_mul]
      rw [← mul_assoc, ZMod.coe_mul_inv_eq_one 8 hcop, one_mul]⟩
  let B : Option (Fin G.κ) → Set (Fin (g + g) → ZMod M) := fun k => {m | ‖F k (rc (pt M m))‖ < η k}
  have hsub : {x : Fin (g + g) → ZMod M | ¬Gd G τ (rq M (8 • fun i => ((x i).val : ℤ)))} ⊆
      ⋃ k, (fun x : Fin (g + g) → ZMod M => 8 • x) ⁻¹' B k := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    rw [rationalPoint_eight_smul_eq_add_int M x, ((analyticAt_generators_and_good_periodic G h.fam τ _).2.2 _)] at hx
    simp only [Set.mem_iUnion, Set.mem_preimage]
    by_cases h0 : Φ.Ψ Φ.o (rc (pt M (8 • x))) τ 0 = 0
    · refine ⟨none, ?_⟩
      show ‖Φ.Ψ Φ.o (rc (pt M (8 • x))) τ 0‖ < η none
      rw [h0, norm_zero]; exact hη none
    · have : ∃ k, G.fn k (rc (pt M (8 • x))) τ = 0 := by
        by_contra hk
        push_neg at hk
        exact hx ⟨h0, hk⟩
      obtain ⟨k, hk⟩ := this
      rw [G.fn_eq, thetaForm_none_eq_theta_pow, div_eq_zero_iff] at hk
      have hk' : form Φ (G.A (some k)) (rc (pt M (8 • x))) τ = 0 := hk.resolve_right (pow_ne_zero _ h0)
      refine ⟨some k, ?_⟩
      show ‖form Φ (G.A (some k)) (rc (pt M (8 • x))) τ‖ < η (some k)
      rw [hk', norm_zero]; exact hη (some k)
  have hC : ∀ k, ((fun x : Fin (g + g) → ZMod M => 8 • x) ⁻¹' B k).ncard = (B k).ncard := fun k =>
    Set.ncard_preimage_of_injective_subset_range hinj (fun m _ => hsurj m)
  have h1 := (Set.ncard_le_ncard hsub).trans (ncard_iUnion_le_sum_ncard _)
  simp only [hC] at h1
  calc (Set.ncard {x : Fin (g + g) → ZMod M | ¬Gd G τ (rq M (8 • fun i => ((x i).val : ℤ)))} : ℝ)
      ≤ ∑ k, ((B k).ncard : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _k : Option (Fin G.κ), ε / (G.κ + 1) * M ^ (g + g) := Finset.sum_le_sum fun k _ => hM k
    _ = ε * M ^ (g + g) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp

end MumfordTateTateForms.LU
