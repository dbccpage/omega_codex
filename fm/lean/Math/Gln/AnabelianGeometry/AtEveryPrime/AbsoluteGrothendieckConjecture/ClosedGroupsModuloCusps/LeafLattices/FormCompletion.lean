import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.LeafLattices.FormCompletion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.LatticeBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.PointForms

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_linearIndependent_append_forms_atEveryPrime (M : DatAtEveryPrime p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p])
    (b : Fin m → Fin M.h → ℂ_[p]) (w : Fin m → ℤ) (hc0 : c ≠ 0) (hcF : ∀ k, WtF p M.act 1 (c k))
    (hbF : ∀ i, WtF p M.act (w i) (b i))
    (hli : LinearIndependent ℂ_[p] (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) b))
    (hsep : ∀ a : Fin M.h → ℤ_[p], (∀ k, form (c k) a = 0) → ∀ i, form (b i) a = 0)
    (H' : Subgroup (padicInertiaSubgroup p)) (hH' : IsOpen (H' : Set (padicInertiaSubgroup p))) :
    ∃ (m2 : ℕ) (b2 : Fin m2 → Fin M.h → ℂ_[p]) (w2 : Fin m2 → ℤ),
      M.Tan G.io (M.bt G c (Fin.append b b2)) (Fin.cons 1 (Fin.append w w2)) ∧
      LinearIndependent G.CC (M.bt G c (Fin.append b b2)) ∧ ∀ j : ℕ, ∃ B : LatticeWithFormBasis G (m + m2),
        B.w = Fin.append w w2 ∧ B.H0 ≤ M.act.G ∧ B.H0 ≤ H' ∧
        (∀ (Y : Gal G B.H0) (σ : Y.Γ) i a, M.bt G c (Fin.append b b2) i (acZ p M.act (Y.res σ) a) =
          Y.ch σ (B.wt i) * σ • M.bt G c (Fin.append b b2) i a) ∧
        (∀ x, ∃ a ∈ PowerDivisibleExponents j (M.bt G c (Fin.append b b2)), ∀ i, B.β i x = M.bt G c (Fin.append b b2) i a) ∧
        ∀ a ∈ PowerDivisibleExponents j (M.bt G c (Fin.append b b2)), ∃ x, ∀ i, B.β i x = M.bt G c (Fin.append b b2) i a := by
  obtain ⟨c', w', hc', hw'⟩ := M.ht
  obtain ⟨H1, hHo1, hH1, hW1⟩ := ex_common M.act (Sum.elim (Sum.elim c b) c') (Sum.elim (Sum.elim (fun _ => 1) w) w')
    (by rintro ((i | i) | i); exacts [hcF i, hbF i, hw' i])
  obtain ⟨H, hHo, hH, hHH, hW⟩ : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ M.act.G ∧ H ≤ H' ∧
      ∀ i, ex_Wt M.act H (Sum.elim (Sum.elim (fun _ => 1) w) w' i) (Sum.elim (Sum.elim c b) c' i) :=
    ⟨H1 ⊓ H', by rw [Subgroup.coe_inf]; exact hHo1.inter hH', inf_le_left.trans hH1, inf_le_right,
      fun i σ hσ => hW1 i σ hσ.1⟩
  have hcw : ∀ k, ex_Wt M.act H 1 (c k) := fun k => hW (Sum.inl (Sum.inl k))
  have hK := ex_ker_st (u := Sum.elim c b) fun i => hW (Sum.inl i)
  obtain ⟨N, v, k, hv, hsp⟩ := ex_basis M.act H c' w' hc' (fun i => hW (Sum.inr i)) _ hK
  obtain ⟨m2, e, l2, s2⟩ := ex_compl _ v hli
  have hbw : ∀ i, ex_Wt M.act H (Fin.append w (fun i => k (e i)) i) (Fin.append b (fun i => v (e i)) i) := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact hW (Sum.inl (Sum.inr i))
    · rw [Fin.append_right, Fin.append_right]; exact hv _
  have l3 : LinearIndependent ℂ_[p]
      (Sum.elim (fun k : {k : Fin g // c k ≠ 0} => c k) (Fin.append b fun i => v (e i))) := by
    have := l2.comp _ ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
      (Equiv.sumAssoc _ _ _).symm).injective
    refine (congrArg (fun z => LinearIndependent ℂ_[p] z) (funext fun x => ?_)).mp this
    rcases x with i | i
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have li := linearIndependent_lattice_forms_atEveryPrime M (G := G) hc0 l3
  have hT := ex_tan_atEveryPrime M li hcF fun i => ⟨H, hHo, hH, hbw i⟩
  refine ⟨m2, fun i => v (e i), fun i => k (e i), hT, li, fun j => ?_⟩
  have hβ := (hT.2.2 0).2.1
  have hl := ex_lin hβ
  have hKc := ex_ker_st (u := c) (w := fun _ => 1) hcw
  have hz : ∀ a, M.bt G c (Fin.append b fun i => v (e i)) 0 a = 0 ↔ a ∈ formsCommonKernel c := fun a => by
    refine ⟨fun h0 l => ?_, fun h0 => ?_⟩
    · have := W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun l => form (c l) a) l
      rw [pointForm_zero_atEveryPrime] at h0
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    · rw [pointForm_zero_atEveryPrime]
      exact Finset.sum_eq_zero fun l _ => by rw [h0 l, map_zero, mul_zero]
  have hA : ∀ a a', M.bt G c (Fin.append b fun i => v (e i)) 0 a =
      (p : G.CC) ^ j * M.bt G c (Fin.append b fun i => v (e i)) 0 a' ↔ a - (p : ℤ_[p]) ^ j • a' ∈ formsCommonKernel c :=
    fun a a' => by
      rw [← hz, sub_eq_add_neg, hl.2.1, hl.2.2.1, exponent_zero_prime_pow_smul j _ hβ, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_lattice_basis_of_forms_atEveryPrime M G c (Fin.append b fun i => v (e i)) (Fin.append w fun i => k (e i)) H hHo hH
    (formsCommonKernel (Sum.elim c b)) (powerDivisibleExponentsSubmodule j _ hβ) (ex_ker_sat _) hK
    (by
      rintro σ hσ a ⟨a', ha⟩
      refine ⟨acZ p M.act σ a', (hA _ _).2 ?_⟩
      have := hKc σ hσ _ ((hA _ _).1 ha)
      rwa [← ex_ac_apply, map_sub, map_smul] at this)
    ((p : ℤ_[p]) ^ j) (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    (fun a => ⟨a, exponent_zero_prime_pow_smul j _ hβ a⟩) hc0 hcw hbw (fun l a ha => ha (Sum.inl l))
    (fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact fun a ha => ha (Sum.inr i)
      · rw [Fin.append_right, ← hsp]; exact Submodule.subset_span ⟨_, rfl⟩)
    l3
    (by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.span_mono ?_ (s2 i)
      rintro _ (⟨i | i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨Fin.castAdd m2 i, by simp⟩
      · exact Or.inr ⟨Fin.natAdd m i, by simp⟩)
    (fun a ha _ => by
      rintro (i | i)
      · exact ha i
      · exact hsep a ha i)
  refine ⟨B, h1, h2 ▸ hH, h2 ▸ hHH, fun Y σ i a => ?_, h3, h4⟩
  rw [LatticeWithFormBasis.wt, h1]
  exact ex_eqv_atEveryPrime M G c _ _ B.H0 (h2 ▸ hcw) (h2 ▸ hbw) Y σ i a

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.LeafLattices
