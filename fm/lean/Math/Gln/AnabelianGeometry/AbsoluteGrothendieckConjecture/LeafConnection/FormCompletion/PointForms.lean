import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.LatticeBasis

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_lin {CC : Type} [Field CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) :
    β 0 = 0 ∧ (∀ a b, β (a + b) = β a + β b) ∧ (∀ a, β (-a) = -β a) ∧
      ∀ (t : ℤ_[p]) a, β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := by
  refine ⟨by rw [hβ]; simp, fun a b => ?_, fun a => ?_, fun t a => ?_⟩
  · rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
  · rw [hβ (-a), hβ a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp
  · rw [hβ (t • a), hβ a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

def powerDivisibleExponentsSubmodule {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} {io : ℂ_[p] →+* CC} (j : ℕ)
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ a, β 0 a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β 0 (Pi.single i 1)) : Submodule ℤ_[p] (Fin h → ℤ_[p]) where
  carrier := PowerDivisibleExponents j β
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [(ex_lin hβ).2.1, (ex_lin hβ).2.1, ha, hb, mul_add]⟩
  zero_mem' := ⟨0, by rw [(ex_lin hβ).1, mul_zero]⟩
  smul_mem' := by
    rintro t a ⟨a', ha⟩
    exact ⟨t • a', by rw [(ex_lin hβ).2.2.2, (ex_lin hβ).2.2.2, ha, mul_left_comm]⟩

theorem exponent_zero_prime_pow_smul {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} {io : ℂ_[p] →+* CC} (j : ℕ)
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ a, β 0 a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β 0 (Pi.single i 1)) (a : Fin h → ℤ_[p]) :
    β 0 ((p : ℤ_[p]) ^ j • a) = (p : CC) ^ j * β 0 a := by
  rw [(ex_lin hβ).2.2.2]
  simp

theorem ex_common {h : ℕ} (act : OpenInertiaAction p h) {ι : Type} [Finite ι] (u : ι → Fin h → ℂ_[p]) (w : ι → ℤ)
    (hu : ∀ i, WtF p act (w i) (u i)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ i, ex_Wt act H (w i) (u i) := by
  choose H h1 h2 h3 using hu
  refine ⟨act.G ⊓ ⨅ i, H i, ?_, inf_le_left, fun i σ hσ => h3 i σ (Subgroup.mem_iInf.1 hσ.2 i)⟩
  rw [Subgroup.coe_inf, Subgroup.coe_iInf]
  exact act.G_open.inter (isOpen_iInter_of_finite h1)

theorem ex_ker_st {h : ℕ} {act : OpenInertiaAction p h} {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} {u : ι → Fin h → ℂ_[p]}
    {w : ι → ℤ} (hu : ∀ i, ex_Wt act H (w i) (u i)) : ∀ σ ∈ H, ∀ a ∈ formsCommonKernel u, acZ p act σ a ∈ formsCommonKernel u :=
  fun σ hσ a ha i => by
    rw [hu i σ hσ, ha i]
    exact mul_eq_zero_of_right _ (smul_zero (σ : padicAbsGaloisGroup p))

theorem ex_eqv (M : Dat p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
    (w : Fin m → ℤ) (H : Subgroup (padicInertiaSubgroup p)) (hcw : ∀ k, ex_Wt M.act H 1 (c k))
    (hbw : ∀ i, ex_Wt M.act H (w i) (b i)) (Y : Gal G H) (σ : Y.Γ) (i : Fin (m + 1)) (a : Fin M.h → ℤ_[p]) :
    M.bt G c b i (acZ p M.act (Y.res σ) a) =
      Y.ch σ ((Fin.cons 1 w : Fin (m + 1) → ℤ) i) * σ • M.bt G c b i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [pointForm_zero, Fin.cons_zero, Finset.smul_sum, Finset.mul_sum, smul_mul', Y.θ_fix, Y.galoisEmbeddingEquivariant, Gal.ch]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcw k _ (Y.res_mem σ), map_mul, map_zpow₀, mul_left_comm]
  · simp only [pointForm_succ, Fin.cons_succ, Y.galoisEmbeddingEquivariant, Gal.ch]
    rw [hbw i _ (Y.res_mem σ), map_mul, map_zpow₀]

theorem ex_main (p : ℕ) [Fact p.Prime] : ExtensionStatement p := by
  intro M g m G c b w hP
  obtain ⟨hc0, hcF, hbF, hli⟩ := hP
  obtain ⟨c', w', hc', hw'⟩ := M.ht
  obtain ⟨H, hHo, hH, hW⟩ := ex_common M.act (Sum.elim (Sum.elim c b) c') (Sum.elim (Sum.elim (fun _ => 1) w) w')
    (by rintro ((i | i) | i); exacts [hcF i, (hbF i).2, hw' i])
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
  have li := linearIndependent_lattice_forms M (G := G) hc0 l3
  have hT := ex_tan M li hcF fun i => ⟨H, hHo, hH, hbw i⟩
  refine ⟨m2, fun i => v (e i), fun i => k (e i), hT, li, fun j => ?_⟩
  have hβ := (hT.2.2 0).2.1
  have hl := ex_lin hβ
  have hKc := ex_ker_st (u := c) (w := fun _ => 1) hcw
  have hz : ∀ a, M.bt G c (Fin.append b fun i => v (e i)) 0 a = 0 ↔ a ∈ formsCommonKernel c := fun a => by
    refine ⟨fun h0 l => ?_, fun h0 => ?_⟩
    · have := W71.Ch.norm_le_norm_sum_gaussVariable_mul G (fun l => form (c l) a) l
      rw [pointForm_zero] at h0
      rw [h0, norm_zero] at this
      exact norm_le_zero_iff.1 this
    · rw [pointForm_zero]
      exact Finset.sum_eq_zero fun l _ => by rw [h0 l, map_zero, mul_zero]
  have hA : ∀ a a', M.bt G c (Fin.append b fun i => v (e i)) 0 a =
      (p : G.CC) ^ j * M.bt G c (Fin.append b fun i => v (e i)) 0 a' ↔ a - (p : ℤ_[p]) ^ j • a' ∈ formsCommonKernel c :=
    fun a a' => by
      rw [← hz, sub_eq_add_neg, hl.2.1, hl.2.2.1, exponent_zero_prime_pow_smul j _ hβ, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_lattice_basis_of_forms M G c (Fin.append b fun i => v (e i)) (Fin.append w fun i => k (e i)) H hHo hH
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
    (fun a ha hb => by
      rintro (i | i)
      · exact ha i
      · have := hb (Fin.castAdd m2 i) (by rw [Fin.append_left]; exact (hbF i).1)
        rwa [Fin.append_left] at this)
  refine ⟨B, h1, h2 ▸ hH, fun Y σ i a => ?_, h3, h4⟩
  rw [LatticeWithFormBasis.wt, h1]
  exact ex_eqv M G c _ _ B.H0 (h2 ▸ hcw) (h2 ▸ hbw) Y σ i a

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
