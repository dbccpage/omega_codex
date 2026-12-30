import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ReadingAtLargePrimes
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Products

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open U
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {ι κ : ExponentialSizeIndexSets c.b} {σ : Type} [Fintype σ]
theorem eventually_reduction_boxSum {u : ℕ → c.K.S.X ι} (h : ∀ i, u i ∈ LargePrimeAuxType ι) (N) : ∀ᶠ P in c.mostP, c.red P (boxSum u N) = boxSum (fun i => c.red P (u i)) N := by
  induction N with
  | zero => exact .of_forall fun P => nrm_eq_zero.1 (((redS P).2.1 _).trans nrm_zero)
  | succ N ih => exact ((eventually_reduction_box_add ((c.isCone_boundCone _ _).boxSum fun i _ => h i) (h N)).and ih).mono fun _ a => a.1.trans (congrArg (· ⊞₂ _) a.2)
theorem eventually_pow_five_le_scalePower (c : Rc A 𝕂 k ℛ 𝒞) : ∀ᶠ j in c.UU, 0 < c.lg j ∧ c.lg j ^ 5 ≤ c.LP 1 j ∧ 2 ≤ c.LP 1 j := by
  filter_upwards [c.tendsto_logScale_atTop₃.eventually_gt_atTop 0, c.eventually_logScale_le₂, (c.τ_Q 5).le 32, c.Q_top.eventually_ge_atTop 2] with j p l q q2
  have QL : c.Q j ≤ c.LP 1 j := Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _
  refine ⟨p, (pow_le_pow_left₀ p.le l 5).trans (le_trans (le_of_eq ?_) (Nat.cast_le.2 (q.trans QL))), q2.trans QL⟩
  push_cast; ring
theorem scalePower_eq_pow (i j) : c.LP i j = c.LP 1 j ^ i := by rw [LP, LP, ← pow_mul, one_mul, mul_comm]
theorem fits {p : ℕ → ℕ} (h : ∀ᶠ j in c.UU, p j ≤ 2 * c.LP 1 j) : ∀ᶠ j in c.UU, p j * c.lg j ^ 5 ≤ c.LP 10 j := by
  filter_upwards [h, c.eventually_pow_five_le_scalePower] with j h l
  refine (mul_le_mul_of_nonneg_left l.2.1 (Nat.cast_nonneg _)).trans ?_
  rw [scalePower_eq_pow 10, ← Nat.cast_mul]
  exact Nat.cast_le.2 ((Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ l.2.2))).trans ((pow_three' _).ge.trans (Nat.pow_le_pow_right (by first | omega | (have := c.lam_ge; omega)) (by first | omega | (have := c.lam_ge; omega)))))
theorem bdP : ∀ᶠ P in c.mostP, ∀ᶠ j in c.UU, (pp P j).1 ^ 1 ≤ 2 * c.LP 1 j ∧ c.LP 1 j ≤ (pp P j).1 :=
  inP.mono fun _ h => h.mono fun _ h => by rw [pow_one]; exact h.symm
theorem WindowInRange.prime_pow_le_scalePower {v} (h : c.WindowInRange v) : ∀ᶠ j in c.UU, (pp v j).1 ^ (2 * k) ≤ c.LP 1 j := ((h.eventually_windowPower_bounds₂ (2 * k)).and (c.Q_top.eventually_gt_atTop 0)).mono fun _ a =>
  a.1.2.2.trans (Nat.pow_le_pow_right a.2 (by first | omega | (have := c.lam_ge; omega)))
variable {V : U.IndexedVariables ι} {𝓘 : ℕ → Finset Name}
theorem adm_star (b : Bdd 𝓘 V) {G : ℕ → ℕ} (f : ∀ j, nm (c.LP 10 j) (G j) ∉ 𝓘 j) : AdmI c.lg (c.LP 10) fun j s => c.star G j + V j s := by
  filter_upwards [b, c.eventually_pow_five_le_scalePower] with j b l s
  have e := scalePower_eq_pow (c := c) 10 j
  have b2 : 2 ≤ c.LP 10 j := e ▸ l.2.2.trans (Nat.le_self_pow (by first | omega | (have := c.lam_ge; omega)) _)
  have : NeZero (c.LP 10 j) := ⟨by omega⟩
  have u := JetTheory.Vars.unif_coord_one b2 (G j)
  have i := JetTheory.indep_of_disjoint (JetTheory.Vars.dependsOn_coord _ _) (b s).1 (Finset.disjoint_singleton_left.2 (f j))
  refine adm_of_near b2 (X := JetTheory.sh (coord _ (G j)) (V j s)) (JetTheory.ShiftOrder.shift u i fun v : ℤ => (v : ZMod _)).1
    (JetTheory.Vars.loc₂ (loc_iv _ _) i.2.1 (· + ·)) ((JetTheory.prob_wrap_le u i (m := c.LP 9 j) fun ω => by exact_mod_cast (b s).2 ω).trans ?_)
  have p : (0 : ℝ) < c.LP 1 j := Nat.cast_pos.2 (by first | omega | (have := c.lam_ge; omega))
  rw [e, scalePower_eq_pow 9, Nat.cast_pow _ 9, Nat.cast_pow _ 10, pow_succ _ 9, div_mul_cancel_left₀ (by positivity), inv_pow]
  exact inv_anti₀ (pow_pos l.1 5) l.2.1
theorem adm_star₀ (G : ℕ → ℕ) : AdmI (ι := ι) c.lg (c.LP 10) fun j _ => c.star G j := by
  simpa using adm_star (V := fun _ (_ : ι.ι _) => 0) (𝓘 := fun _ => ∅) (.of_forall fun _ _ => ⟨fun _ _ _ => rfl, fun _ => by simp⟩) (G := G) fun _ => Finset.notMem_empty _
theorem ex_stars (c : Rc A 𝕂 k ℛ 𝒞) (𝓘 : ℕ → Finset Name) : ∃ G : ℕ → ℕ → ℕ, ∀ j, (∀ i, nm (c.LP 10 j) (G i j) ∉ 𝓘 j) ∧ Function.Injective (G · j) :=
  ⟨fun i j => (𝓘 j).sup (·.2) + 1 + i, fun j => ⟨fun i h => by
    have : (𝓘 j).sup (·.2) + 1 + i ≤ _ := Finset.le_sup (f := fun n : Name => n.2) h; omega, fun _ _ => Nat.add_left_cancel⟩⟩
theorem bdd_of (h : ∀ᶠ j in c.UU, ∀ s, Loc (V j s) ∧ ∀ ω, |V j s ω| ≤ c.LP 9 j) : ∃ 𝓘, Bdd 𝓘 V := (h.mono fun j h => show ∃ I : Finset Name, ∀ s,
    DependsOn (V j s) (I : Set Name) ∧ ∀ ω, |V j s ω| ≤ c.LP 9 j from
  (Loc.pi fun s => (h s).1).imp fun _ d s => ⟨fun _ _ e => congrFun (d e) s, (h s).2⟩).choice
theorem starWeight_le_one (r P j) : U.Wt 1 (c.bw r P j) := sum_jetCoeff_le_one _
abbrev IsReadAsWeightedJetSum (y : c.K.S.X ι) (a : ∀ (P : Win c.F) j, JetWeights₂ σ (P j).p.1 1) (V : IntegerVariableFamily ι σ) : Prop := Rd y fun P j s => zk c.𝒮₁ _ (c.lg j) (a P j) (V j s)
theorem IsReadAsWeightedJetSum.red {y a} {V : IntegerVariableFamily ι σ} (h : IsReadAsWeightedJetSum y a V) : ∀ᶠ P in c.mostP, c.red P y = pz c.𝒮₁ c.lg (c.g.toGlobalLocalConeSystem.Z P) (a P) V := h.2.mono fun _ => And.right
theorem IsReadAsWeightedJetSum.nn {σ' : Type} [Fintype σ'] {y y' a a'} {V : IntegerVariableFamily ι σ} {V' : IntegerVariableFamily ι σ'} (h : IsReadAsWeightedJetSum y a V) (h' : IsReadAsWeightedJetSum y' a' V') : 0 ≤ ip y y' :=
  Rd.le_inner_of_readings h h' (.of_forall fun _ => .of_forall fun _ => inner_intJetSum_nonneg _ _ _ _)
theorem IsReadAsWeightedJetSum.bS {V : IntegerVariableFamily ι σ} (N) {y : ℕ → c.K.S.X ι} {a : ℕ → _} (h : ∀ i < N, IsReadAsWeightedJetSum (y i) (a i) V) : IsReadAsWeightedJetSum (boxSum y N) (fun P j => ∑ i ∈ Finset.range N, a i P j) V := by
  have := Rd.bS N h
  simp only [boxSum_intJetSum] at this
  exact this
theorem IsReadAsWeightedJetSum.isReadAsWeightedJetSum_finset_box {V : IntegerVariableFamily ι σ} {B : Type} (s : Finset B) {y : B → c.K.S.X ι} {a : B → _} (h : ∀ i, IsReadAsWeightedJetSum (y i) (a i) V) : IsReadAsWeightedJetSum (finsetBoxSum s y) (fun P j => ∑ i ∈ s, a i P j) V := by
  have := Rd.reading_finset_box s h
  simp only [finsetBoxSum_intJetSum] at this
  exact this
theorem IsReadAsWeightedJetSum.on {V : IntegerVariableFamily ι σ} {y a α} {ϱ} (h : IsReadAsWeightedJetSum y a fun j s (_ : Unit) => V j s α) (w : ∀ P j, U.Wt ϱ (a P j)) (e : ∀ᶠ P in c.mostP, Hh (pp P) 1 c.lg V) :
    IsReadAsWeightedJetSum y (fun P j => onR α (a P j)) V := Rd.congr h ((e.and scP).mono fun P s => ⟨tight_intJetSum s.2 (fun j => (w P j).on α) V, productJetSum_single s.2 _ (w P) s.1 α⟩)
theorem starS (κ : c.Kit) : StarS κ := fun r l ι V 𝓘 G h b f => by
  have a := fun i => at_iff.1 (κ.at l (adm_star b fun j => (f j).1 i))
  have a' := fun i => at_iff.1 (κ.at l (adm_star₀ (ι := ι) (G i)))
  have cn := c.g.toGlobalLocalConeSystem.cn _ ι (κ.bud r)
  have m : ∀ N, sN (fun i => κ.st r (fun j s => c.star (G i) j + V j s) ⊞₂ κ.st r fun j _ => c.star (G i) j) N ∈ c.g.toGlobalLocalConeSystem.K (κ.H r) ι := fun N => by
    rw [sN, bS_eq]; exact cn.smul _ (cn.boxSum fun i _ => cn.box ((κ.y r).mem ι _) ((κ.y r).mem ι _))
  obtain ⟨y, t, e⟩ := Rd.lim (z := fun P j s => zk c.𝒮₁ _ (c.lg j) (c.bw r P j) fun _ => V j s) (fun N => κ.kb l (m (N + 1)))
    (ε := fun N => √(nrm (κ.st (ι := ι) r fun j _ => c.star (G 0) j) ^ 2 / (N + 1 : ℕ)))
    (by simpa using ((tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat _)).sqrt) fun N => by
      filter_upwards [scP, bdP, has_iff.1 h, eventually_reduction_boxSum (fun i => (Rd.box (a i) (a' i)).1) (N + 1), eventually_countable_forall.2 fun i => eventually_reduction_box_add (a i).1 (a' i).1,
        eventually_countable_forall.2 fun i => IsReadAsWeightedJetSum.red (a i), eventually_countable_forall.2 fun i => IsReadAsWeightedJetSum.red (a' i)] with P s p h e₁ e₂ e₃ e₄
      have p := fits (p.mono fun _ => And.left)
      refine ⟨tight_intJetSum s (starWeight_le_one r P) _, Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).2 (le_of_eq ?_))⟩
      rw [sN, bS_eq, (redS P).2.2, e₁, ← (redS P).2.1, ← bS_eq, e₄, ← coneInner_self, ← inner_limitJetSum_eq s _ (starWeight_le_one r P) (starWeight_le_one r P) h (hasHat_of_admissible s p (adm_star₀ _)), coneInner_self]
      simp only [e₂, e₃, e₄]
      exact (star_lim s _ (starWeight_le_one r P) p f (b.mono fun _ b s => (b s).1) h (fun i => adm_star b fun j => (f j).1 i) (fun i => adm_star₀ _) _).2 N.succ_pos
  have t := (tendsto_add_atTop_iff_nat 1).1 t
  exact ⟨y, (c.g.toGlobalLocalConeSystem.closed _ _).mem_of_tendsto t (.of_forall m), at_iff.2 e, t⟩
theorem Kit.ex (κ : c.Kit) {r} (l : r < 2 * k) (h : Has V) (b : Bdd 𝓘 V) : ∃ y ∈ c.g.toGlobalLocalConeSystem.K (κ.H r) ι, At r V y :=
  let ⟨G, f⟩ := c.ex_stars 𝓘; (starS κ r l ι V 𝓘 G h b f).imp fun _ a => ⟨a.1, a.2.1⟩
abbrev rw' (c : Rc A 𝕂 k ℛ 𝒞) (o d : ℕ) (P : Win c.F) (j : ℕ) := ∑ r ∈ Finset.range d, c.bw (o + r) P j
abbrev qw (c : Rc A 𝕂 k ℛ 𝒞) (v : Win c.F) (d : σ → ℕ) (j : ℕ) : JetWeights₂ σ (v j).p.1 (2 * k) := U.cf _ _ (c.a₀ j) (c.sc 4 j) d
theorem rw_le (o d P j) : U.Wt ((Finset.range d).card • 1) (c.rw' o d P j) := .sum _ fun _ => starWeight_le_one _ _ _
def Kit.Run (κ : c.Kit) (v : Win c.F) : Prop := c.WindowInRange v ∧ ∀ o d, o + d ≤ 2 * k → ∀ ι (V : U.IndexedVariables ι), AdmI c.lg (c.LP 10) V →
  c.red v (boxSum (fun r => κ.st (o + r) V) d) = pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) fun j s _ => V j s
theorem Kit.run (κ : c.Kit) : ∀ᶠ v in c.most, κ.Run v := most_in.and (eventually_countable_forall.2 fun o => eventually_countable_forall.2 fun d =>
  eventually_imp_distrib_left.2 fun l => (κ.atQ o d l).mono fun v h ι V a => by
    have := h ι V a
    simp only [bS_eq, singleJetSum_eq_integerJetSum] at this
    exact (congrArg _ (limit_boxSum_of_tight _ d fun r _ => (κ.y (o + r)).tight ι V).2).symm.trans this)
theorem Kit.Run.one {κ : c.Kit} {v} (hv : κ.Run v) {o d} (l : o + d ≤ 2 * k) (h : Has V) (b : Bdd 𝓘 V) (hq : Hh (pp v) (2 * k) c.lg fun j s (_ : Unit) => V j s)
    {y} (e : IsReadAsWeightedJetSum y (c.rw' o d) fun j s _ => V j s) : c.red v y = pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) fun j s _ => V j s := by
  obtain ⟨G, f⟩ := c.ex_stars 𝓘
  have x := fun i => adm_star b fun j => (f j).1 i
  have x' := fun i => adm_star₀ (ι := ι) (G i)
  have a := fun V : U.IndexedVariables ι => fun x : AdmI c.lg (c.LP 10) V => IsReadAsWeightedJetSum.bS d fun r p => at_iff.1 (κ.at (r := o + r) (by first | omega | (have := c.lam_ge; omega)) x)
  have d' := b.mono fun _ b s => (b s).1
  have s := hv.1.scale_at_large_prime
  have p := fits (hv.1.prime_pow_le_scalePower.mono fun _ h => h.trans (Nat.le_mul_of_pos_left _ two_pos))
  have w : ∀ j, U.Wt 1 (c.qw v (fun _ : Unit => d) j) := fun _ => sum_jetCoeff_le_one _
  have sl := star_lim (𝒮 := c.𝒮) s (c.g.toGlobalLocalConeSystem.Z v) w p f d' hq x x'
  have n₀ : ∀ i, nrm (boxSum (fun r => κ.st (ι := ι) (o + r) fun j _ => c.star (G i) j) d) ^ 2 = nrm y ^ 2 ∧ nrm y ^ 2 ≤
      ip y (boxSum (fun r => κ.st (o + r) fun j s => c.star (G i) j + V j s) d ⊞₂ boxSum (fun r => κ.st (o + r) fun j _ => c.star (G i) j) d) := fun i => by
    obtain ⟨P, s, p, h, e₀, e₁, e₂, e₃, e₄⟩ := (scP.and (bdP.and ((has_iff.1 h).and (e.red.and ((a _ (x i)).red.and ((a _ (x' i)).red.and
      ((eventually_reduction_box_add (a _ (x i)).1 (a _ (x' i)).1).and (eventually_inner_reduction_eq e.1 (Rd.box (a _ (x i)) (a _ (x' i))).1)))))))).exists
    have p := fits (p.mono fun _ => And.left)
    rw [← e₄, e₃, ← (redS P).2.1, ← (redS P).2.1 y, e₀, e₁, e₂]
    refine ⟨by rw [← coneInner_self, ← coneInner_self, inner_limitJetSum_eq s _ (rw_le o d P) (rw_le o d P) h (hasHat_of_admissible s p (x' i))], le_of_le_of_eq ?_
      (congrArg _ ((star_lim s _ (rw_le o d P) p f d' h x x' (i + 1)).1 i i.lt_succ_self).symm)⟩
    rw [inner_boxAdd_self]
    exact le_add_of_nonneg_right (inner_limitJetSum_nonneg s _ (rw_le o d P) (rw_le o d P) _ _)
  have n₁ : ∀ V' : U.IndexedVariables ι, (Hh (pp v) (2 * k) c.lg fun j s (_ : Unit) => V' j s) →
      nrm (pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) fun j s _ => V' j s) ^ 2 = nrm y ^ 2 := fun V' h' => by
    rw [← (n₀ 0).1, ← (redS v).2.1, hv.2 o d l ι _ (x' 0), ← coneInner_self, ← coneInner_self, inner_limitJetSum_eq s _ w w h' (hasHat_of_admissible s p (x' 0))]
  generalize hz : pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) (fun j s _ => V j s) = z
  have n₂ := hz ▸ n₁ V hq
  have n₃ : ∀ i, nrm y ^ 2 ≤ ip (c.red v y) (pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) (fun j s _ => c.star (G i) j + V j s) ⊞₂
      pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) fun j _ _ => c.star (G i) j) := fun i => by
    refine ((n₀ i).2.trans ((redS v).ip _ _)).trans_eq (congrArg _ (((redS v).box (le_trans ?_ ((a _ (x i)).nn (a _ (x' i))))).trans
      (congrArg₂ _ (hv.2 o d l ι _ (x i)) (hv.2 o d l ι _ (x' i)))))
    rw [hv.2 o d l ι _ (x i), hv.2 o d l ι _ (x' i)]
    have q := congrArg (nrm · ^ 2) ((sl (i + 1)).1 i i.lt_succ_self)
    simp only [nrm_box_sq] at q
    have q₁ := star_perp (𝒮 := c.𝒮) s (c.g.toGlobalLocalConeSystem.Z v) w p f d' hq x' i
    have q₂ := n₁ V hq
    have q₃ := n₁ _ (hasHat_of_admissible s p (x i))
    unfold star at q₃ ⊢
    linarith
  refine eq_of_nrm_le (le_of_eq_of_le (congrArg (· ^ 2) ((redS v).2.1 y)) (ge_of_tendsto' (f := fun N => ip (c.red v y) (sN (fun i =>
    pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) (fun j s _ => c.star (G i) j + V j s) ⊞₂
      pz c.𝒮 c.lg (c.g.toGlobalLocalConeSystem.Z v) (c.qw v fun _ : Unit => d) fun j _ _ => c.star (G i) j) (N + 1))) (x := atTop)
    (((continuous_coneInner.comp (.prodMk_right _)).tendsto z).comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (g := fun N => √(nrm z ^ 2 / (N + 1 : ℕ))) (fun N => Real.le_sqrt_of_sq_le ((le_div_iff₀' (by positivity)).2 (hz ▸ ((sl _).2 N.succ_pos).le)))
      (by simpa using ((tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat _)).sqrt)))) fun N => ?_))
    (((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 n₂).trans ((redS v).2.1 y).symm).le
  rw [sN, coneInner_smul_right, NNReal.coe_inv, NNReal.coe_natCast, le_inv_mul_iff₀ (by positivity), ← nsmul_eq_mul]
  exact le_trans (by simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => n₃ i) (JetTheory.sum_inner_le_inner_boxSum _ _ _)
end Rc
theorem rStar : PartsDef32 := fun _ => Rc.starS

end TranscendenceDegreeOne.E
