import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermProperties
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n i l : ℕ}

theorem cont_uni : Continuous (uni : (Blk n i → Ad k) → G k n) := by
  have : Continuous (blk : (Blk n i → Ad k) → _) := continuous_matrix fun a b => by
    simp only [blk, Matrix.of_apply]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨continuous_const.add this, continuous_const.sub this⟩

theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : Blk n i → R) :
    GeneralLinearGroup.map f (uni x) = uni (f ∘ x) := Units.ext (Matrix.ext fun a b => by
  simp only [uni, blk, GeneralLinearGroup.map_apply, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]; split_ifs <;> simp)

theorem orb_fin (hc : SymmetricFunctions.St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, -, hU⟩ := hc k v n i ϖ hϖ hi
  rw [← hU.image_eq]
  refine Set.Finite.image _ (Set.Finite.subset (Set.finite_iUnion fun I => ((U I).finite_toSet.image (Prod.mk I))) fun x hx => ?_)
  exact Set.mem_iUnion.2 ⟨x.1, x.2, hx.2, rfl⟩

theorem cF {Φ : G k n → ℂ} (h : Continuous Φ) (g : G k n) : Continuous fun x : Blk n i → Ad k => Φ (uni x * g) :=
  h.comp (cont_uni.mul continuous_const)

theorem mem_fullRank_subgroup {R : Type} [CommRing R] (γ : GL (Fin n) R) : IsUnipotentFromRow n γ := fun a _ h => absurd a.2 (not_lt.2 h)

theorem per (B : BlockMatrixIdentities (Ad k) i l) {Φ : G k (i + l) → ℂ} (hq : IsInvariantRationalUnipotentFromRow (i + l) Φ) (g : G k (i + l)) :
    Per fun x : Blk (i + l) i → Ad k => Φ (uni x * g) := by
  intro ξ x
  have h : (uni (ra ξ) : G k (i + l)) = rat (uni ξ) := (uni_map _ ξ).symm
  show Φ (uni (ra ξ + x) * g) = _
  rw [B.add, h, mul_assoc, hq _ _ (mem_fullRank_subgroup _)]

theorem exists_height_unipotent_le (hb : ConverseTheoremPreliminaries.St_base) (H : AdelicHeightRules k n) :
    ∃ B, ∀ x : Blk n i → Ad k, (∀ p, x p ∈ D0 k) → hh (uni x : G k n) ≤ B := by
  obtain ⟨R, hR⟩ := (hb.sa k).2.2.1
  have hK : IsCompact (Set.univ.pi fun _ : Blk n i => box (k := k) R) := isCompact_univ_pi fun _ => hb.box k R
  obtain ⟨B, hB⟩ := (hK.image (H.cont.comp cont_uni)).bddAbove
  exact ⟨B, fun x hx => hB ⟨x, fun p _ => hR (hx p), rfl⟩⟩

theorem avg_le [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (hb : ConverseTheoremPreliminaries.St_base) (F : (ι → Ad k) → ℂ) (C : ℝ) (hp : Per F)
    (h : ∀ x, (∀ p, x p ∈ D0 k) → ‖F x‖ ≤ C) : ‖avg F‖ ≤ C := by
  refine (hb.avg k ι).le F C fun x => ?_
  choose ξ hξ using fun p => ((hb.sa k).1 (x p)).exists
  rw [← hp ξ x]
  exact h _ hξ

theorem mg [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (H : AdelicHeightRules k (i + l)) (B : BlockMatrixIdentities (Ad k) i l) {r : ℕ} {Φ : G k (i + l) → ℂ}
    (hΦ : HasModerateGrowthOfOrder r Φ) (hq : IsInvariantRationalUnipotentFromRow (i + l) Φ) : HasModerateGrowthOfOrder r (ct i Φ) := by
  obtain ⟨hc, C, hC⟩ := hΦ
  refine ⟨?_, ?_⟩
  · refine (hb.avg k (Blk (i + l) i)).cont (G k (i + l)) (fun g x => Φ (uni x * g)) ?_
    exact hc.comp ((cont_uni.comp continuous_snd).mul continuous_fst)
  · obtain ⟨b, hB⟩ := exists_height_unipotent_le (i := i) hb H
    have h1 : ∀ g : G k (i + l), 0 < hh g := fun g => lt_of_lt_of_le one_pos (H.one g).1
    have hC0 : 0 ≤ C := (mul_nonneg_iff_of_pos_right (pow_pos (h1 1) r)).1 ((norm_nonneg _).trans (hC 1))
    refine ⟨C * b ^ r, fun g => avg_le hb _ _ (per B hq g) fun x hx => ?_⟩
    refine (hC _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h1 _).le ?_ r) hC0
    exact ((H.one (uni x)).2.2.2 g).trans (mul_le_mul_of_nonneg_right (hB x hx) (h1 g).le)

theorem lin' [AdeleTopologyProperties k] {ι : Type} [Fintype ι] [d : DecidableEq ι] (A : AdelicAverageProperties k ι) (F : (ι → Ad k) → ℂ) (γ : GL ι k)
    (hc : Continuous F) (hp : Per F) : avg (fun x => F (γ.val.map (algebraMap k _) *ᵥ x)) = avg F := by
  have : d = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  subst this
  exact A.lin F γ hc hp

theorem pp [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) (hl : AllBlockMatrixIdentities) {Φ : G k (i + l) → ℂ} (hc : Continuous Φ) (hq : IsInvariantRationalUnipotentFromRow (i + l) Φ) :
    PP 1 1 (ct i Φ) := by
  have A := hb.avg k (Blk (i + l) i)
  have B := hl (Ad k) i l
  refine ⟨fun x g => ?_, fun γ γ' g => ?_, fun g => ?_⟩
  · have := A.shift _ x (cF hc g) (per B hq g)
    simp only [B.add, mul_assoc] at this
    exact this
  · obtain ⟨γ₀, h₀⟩ := ((hl k i l).val γ γ').2.2.2
    have hm : bl (rat γ) (rat γ') = (rat (bl γ γ') : G k (i + l)) := (((hl k i l).map (Ad k) γ γ').1 _).symm
    have := lin' A _ γ₀ (cF hc (rat (bl γ γ') * g)) (per B hq _)
    rw [hm]
    refine Eq.trans this.symm ?_
    show avg _ = avg _
    congr 1
    funext x
    have e : rat (bl γ γ') * uni x = uni (γ₀.val.map (algebraMap k (Ad k)) *ᵥ x) * rat (bl γ γ') :=
      h₀ (Ad k) (algebraMap k (Ad k)) x
    rw [← mul_assoc, ← e, mul_assoc]
    exact hq _ _ (mem_fullRank_subgroup _)
  · have : (blockScalarDiagonal i (1 : (Ad k)ˣ) : G k (i + l)) = 1 := Units.ext (by simp [blockScalarDiagonal])
    rw [this, one_mul, one_mul]

theorem sat [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) {Φ : G k n → ℂ} (hc : Continuous Φ) (v : Pl k) (a : Multiset ℂ)
    (hs : Sat v Φ a) : Sat v (ct i Φ) a := by
  have A := hb.avg k (Blk n i)
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨h1, fun x hx g => ?_, fun ϖ hϖ j hj g => ?_⟩
  · simp only [ct, ← mul_assoc, h2 x hx]
  · have hf := orb_fin hb.cos v j ϖ hϖ hj
    have key : ∀ x : Blk n i → Ad k, ∑ h ∈ hf.toFinset, Φ (uni x * (g * finitePlaceEmbedding v h.out)) =
        √(q v) ^ (j * (n - j)) * a.esymm j * Φ (uni x * g) := by
      intro x
      have := h3 ϖ hϖ j hj (uni x * g)
      rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at this
      simpa only [mul_assoc] using this
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp only [ct, avg]
    rw [← integral_finsetSum _ fun h _ => A.int _ (cF hc _)]
    simp only [key]
    exact integral_const_mul _ _

theorem add [AdeleTopologyProperties k] (hb : ConverseTheoremPreliminaries.St_base) {Φ Φ' : G k n → ℂ} (hc : Continuous Φ) (hc' : Continuous Φ') (c : ℂ) :
    ct i (c • Φ + Φ') = c • ct i Φ + ct i Φ' := by
  have A := hb.avg k (Blk n i)
  funext g
  simp only [ct, avg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((A.int _ (cF hc g)).const_mul c) (A.int _ (cF hc' g)), integral_const_mul]

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → AllBlockMatrixIdentities → ConstantTermModerateGrowth := by
  intro hb hh hl k _ _ _ i l r Φ hΦ hq
  exact ⟨mg hb (hh k _) (hl _ i l) hΦ hq, pp hb hl hΦ.1 hq, fun v a => sat hb hΦ.1 v a,
    fun Φ' c hc' => add hb hΦ.1 hc' c⟩

end GeneralLinearForms.GodementJacquet.ConstantTermProperties
