import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.LatticeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientLattice

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_lattice_basis_of_forms_atEveryPrime (M : DatAtEveryPrime p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
    (w : Fin m → ℤ) (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH : H ≤ M.act.G)
    (K L : Submodule ℤ_[p] (Fin M.h → ℤ_[p]))
    (sat : ∀ t : ℤ_[p], t ≠ 0 → ∀ a, t • a ∈ K → a ∈ K)
    (hK : ∀ σ ∈ H, ∀ a ∈ K, acZ p M.act σ a ∈ K) (hL : ∀ σ ∈ H, ∀ a ∈ L, acZ p M.act σ a ∈ L)
    (t : ℤ_[p]) (ht : t ≠ 0) (htL : ∀ a, t • a ∈ L) (hc0 : c ≠ 0)
    (hcw : ∀ k, ex_Wt M.act H 1 (c k)) (hbw : ∀ i, ex_Wt M.act H (w i) (b i))
    (hcK : ∀ k, c k ∈ ex_ann K) (hbK : ∀ i, b i ∈ ex_ann K)
    (li : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b))
    (sp : ex_ann K ≤ Submodule.span ℂ_[p] (Set.range c ∪ Set.range b))
    (sep : ∀ a, (∀ k, form (c k) a = 0) → (∀ i, w i ≠ 0 → form (b i) a = 0) → a ∈ K) :
    ∃ B : LatticeWithFormBasis G m, B.w = w ∧ B.H0 = H ∧ (∀ x, ∃ a ∈ L, ∀ i, B.β i x = M.bt G c b i a) ∧
      ∀ a ∈ L, ∃ x, ∀ i, B.β i x = M.bt G c b i a := by
  obtain ⟨n, ρ, Ψ, h1, h2, h3, h4, h5, h6⟩ := ex_lat_atEveryPrime M H hH K L sat hK hL t ht htL
  let T : (Fin M.h → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p]) :=
    LinearMap.funLeft ℂ_[p] ℂ_[p] (fun l => Ψ (Pi.single l 1)) ∘ₗ formLinearMap₂ p M.h
  have hT : ∀ d x, form (T d) x = form d (Ψ x) := fun d x => ex_form_map d Ψ x
  have hcong : ∀ d ∈ ex_ann K, ∀ a a', a - a' ∈ K → form d a = form d a' := fun d hd a a' ha => by
    rw [← sub_eq_zero, ← ex_form_sub]; exact hd _ ha
  have hinj : ∀ d ∈ ex_ann K, T d = 0 → d = 0 := fun d hd h0 => funext fun l => by
    obtain ⟨x, hx⟩ := h4 _ (htL (Pi.single l 1))
    have := hcong d hd _ _ hx
    rw [← hT, h0, ex_form_smul, form_pi_single_one₂] at this
    simpa [form, padicInt_coe_padicComplex_ne_zero ht] using this
  have hwt : ∀ (k : ℤ), ∀ d ∈ ex_ann K, ex_Wt M.act H k d → ∀ (σ : H) x, form (T d) (ρ σ x) =
      chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ^ k * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (T d) x :=
    fun k d hd hw σ x => by rw [hT, hT, hcong d hd _ _ (h2 σ x), hw σ σ.2]
  have hne : ∀ k, T (c k) ≠ 0 → c k ≠ 0 := fun k hk h0 => hk (by rw [h0, map_zero])
  let B : LatticeWithFormBasis G m :=
    { H0 := H, H0_open := hHo, h := n, ρ := ρ, ρ_cont := h1, c := fun k => T (c k), b := fun i => T (b i), w := w
      c_ne := fun h0 => hc0 (funext fun k => hinj _ (hcK k) (congrFun h0 k))
      c_wt := fun σ k a => by simpa using hwt 1 _ (hcK k) (hcw k) σ a
      b_wt := fun σ i a => hwt _ _ (hbK i) (hbw i) σ a
      ind := by
        have l1 := li.map (f := T) (by
          rw [Submodule.disjoint_def]
          intro d hd h0
          refine hinj d (Submodule.span_le.2 ?_ hd) h0
          rintro _ ⟨i | i, rfl⟩
          · exact hcK _
          · exact hbK _)
        have l2 := l1.comp (Sum.map (fun k : {k : Fin g // T (c k) ≠ 0} => ⟨k.1, hne _ k.2⟩) id)
          (Sum.map_injective.2 ⟨fun i j hij => Subtype.ext (Subtype.mk.inj hij), Function.injective_id⟩)
        refine (congrArg (fun z => LinearIndependent ℂ_[p] z) (funext fun x => ?_)).mp l2
        rcases x with i | i <;> rfl
      span := by
        refine eq_top_iff.2 fun d _ => ?_
        obtain ⟨e, he, hed⟩ := h6 d
        have h7 := Submodule.mem_map_of_mem (f := T) (sp he)
        rw [Submodule.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp,
          show T e = d from funext hed] at h7
        exact h7
      sep := fun a ha hb => h5 a (sep _ (fun k => by rw [← hT]; exact ha k) fun i hi => by
        rw [← hT]; exact hb i hi) }
  have hβ : ∀ x a, a - Ψ x ∈ K → ∀ i, B.β i x = M.bt G c b i a := fun x a ha i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show ∑ k, G.θ k * G.io (form (T (c k)) x) = ∑ k, G.θ k * G.io (form (c k) a)
      exact Finset.sum_congr rfl fun k _ => by rw [hT, hcong _ (hcK k) _ _ ha]
    · show G.io (form (T (b i)) x) = G.io (form (b i) a)
      rw [hT, hcong _ (hbK i) _ _ ha]
  refine ⟨B, rfl, rfl, fun x => ⟨Ψ x, h3 x, hβ x _ (by simp)⟩, fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := h4 a ha
  exact ⟨x, hβ x a hx⟩
variable {m : ℕ} (M : DatAtEveryPrime p) {g : ℕ} {G : GaussField₂ p g} {c : Fin g → Fin M.h → ℂ_[p]} {b : Fin m → Fin M.h → ℂ_[p]}
  {w : Fin m → ℤ}

theorem linearIndependent_lattice_forms_atEveryPrime (hc0 : c ≠ 0)
    (li : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b)) :
    LinearIndependent G.CC (M.bt G c b) := by
  classical
  refine linearIndependent_of_single_values ?_
  have hl := Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := G.CC)).2 li)
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h0 := hl (Sum.elim (fun k => x 0 * G.θ k) fun i => x i.succ) (by
    funext l
    have h1 := congrFun hx l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Pi.add_apply,
      pointForm_zero_single_atEveryPrime, pointForm_succ_single_atEveryPrime, Pi.zero_apply] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Pi.add_apply, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Pi.zero_apply]
    rw [← h1, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => c k ≠ 0) (by simp)
      fun k => x 0 * G.θ k * algebraMap ℂ_[p] G.CC (c k l), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · exact mul_assoc _ _ _
    · simp [not_not.1 hk])
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc0
  refine Fin.cases ?_ fun i => h0 (Sum.inr i)
  exact (mul_eq_zero.1 (h0 (Sum.inl ⟨k, hk⟩))).resolve_right (leafTheta_ne_zero G k)

theorem ex_tan_atEveryPrime (li : LinearIndependent G.CC (M.bt G c b)) (hc : ∀ k, WtF p M.act 1 (c k))
    (hb : ∀ i, WtF p M.act (w i) (b i)) : M.Tan G.io (M.bt G c b) (Fin.cons 1 w) := by
  refine ⟨G.io_norm, rfl, fun i => ⟨li.ne_zero i, ?_⟩⟩
  refine Fin.cases ⟨fun a => ?_, fun l => ?_⟩ (fun i => ⟨fun a => ?_, fun l => ?_⟩) i
  · simp only [pointForm_zero_single_atEveryPrime]
    simp only [pointForm_zero_atEveryPrime, form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_zero_single_atEveryPrime, Finset.mul_sum, Fin.cons_zero, Int.cast_one, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrArg G.io (congrFun (M.sen 1 (c k) (hc k)) l)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Int.cast_one, one_smul] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_succ_single_atEveryPrime]
    simp only [pointForm_succ_atEveryPrime, form, map_sum, map_mul]
  · have h1 := congrArg G.io (congrFun (M.sen (w i) (b i) (hb i)) l)
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast,
      pointForm_succ_single_atEveryPrime, Fin.cons_succ] using h1

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
