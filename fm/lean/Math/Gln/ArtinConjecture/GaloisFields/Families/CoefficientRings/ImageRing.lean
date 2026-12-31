import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.IntegralModel
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientImageRing
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section pure
variable {p : ℕ} [Fact p.Prime]

lemma closed_of_stable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (A : AddSubgroup V) (hA : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → ∀ a ∈ A, z • a ∈ A) : IsClosed (A : Set V) := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℚ_[p] (A : Set V)
  have := (hl.setFinite).fintype
  let g : (b → ℚ_[p]) →ₗ[ℚ_[p]] V := Fintype.linearCombination ℚ_[p] (Subtype.val : b → V)
  have hg : LinearMap.ker g = ⊥ :=
    LinearMap.ker_eq_bot.2 (hl.fintypeLinearCombination_injective)
  have hr : (A : Set V) ⊆ Set.range g := fun a ha => by
    have h : a ∈ LinearMap.range g := by
      rw [Fintype.range_linearCombination, Subtype.range_coe, hs]
      exact Submodule.subset_span ha
    exact h
  have ho : IsOpen (A.comap g.toAddMonoidHom : Set (b → ℚ_[p])) := by
    refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) ?_)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    show g x ∈ A
    rw [Fintype.linearCombination_apply]
    exact sum_mem fun i _ => hA _ ((norm_le_pi_norm x i).trans hx) _ (hb i.2)
  have e : (A : Set V) = g '' (A.comap g.toAddMonoidHom : Set (b → ℚ_[p])) := by
    ext a
    refine ⟨fun ha => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hr ha
      exact ⟨x, ha, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  rw [e]
  exact ((LinearMap.isClosedEmbedding_of_injective hg).isClosedMap) _ (AddSubgroup.isClosed_of_isOpen _ ho)

lemma compact_ring (A : Subring (PadicAlgCl p)) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E]
    (hE : ∀ a ∈ A, a ∈ E) (h1 : ∀ a ∈ A, ‖a‖ ≤ 1) (hz : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → algebraMap ℚ_[p] _ z ∈ A) :
    IsCompact (A : Set (PadicAlgCl p)) := by
  let W : Submodule ℚ_[p] (PadicAlgCl p) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] W := inferInstanceAs (FiniteDimensional ℚ_[p] E)
  have : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
  let A' : AddSubgroup W := A.toAddSubgroup.comap W.subtype.toAddMonoidHom
  have hc : IsClosed (A' : Set W) := closed_of_stable (p := p) A' fun z hz' a ha => by
    show z • (a : PadicAlgCl p) ∈ A
    rw [Algebra.smul_def]
    exact mul_mem (hz z hz') ha
  have hA : IsCompact (A' : Set W) := (isCompact_closedBall (0 : W) 1).of_isClosed_subset hc fun a ha =>
    mem_closedBall_zero_iff.2 (h1 _ ha)
  convert hA.image continuous_subtype_val using 1
  ext a
  exact ⟨fun ha => ⟨⟨a, hE a ha⟩, ha, rfl⟩, fun ⟨x, hx, e⟩ => e ▸ hx⟩

lemma unit_of_norm_one (A : Subring (PadicAlgCl p)) (hA : IsCompact (A : Set (PadicAlgCl p))) (a : A)
    (ha : ‖(a : PadicAlgCl p)‖ = 1) : IsUnit a := by
  obtain ⟨x, -, φ, hφ, hx⟩ := hA.tendsto_subseq (x := fun k => (a : PadicAlgCl p) ^ k) fun k => pow_mem a.2 k
  have h0 : (a : PadicAlgCl p) ≠ 0 := fun h => by simp [h] at ha
  have hcl : (a : PadicAlgCl p)⁻¹ ∈ closure (A : Set (PadicAlgCl p)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq ε hε
    have h1 : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
    refine ⟨(a : PadicAlgCl p) ^ (φ (N + 1) - φ N - 1), pow_mem a.2 _, ?_⟩
    have h := hN (N + 1) (Nat.le_succ N) N le_rfl
    simp only [Function.comp_apply, dist_eq_norm] at h
    have e1 : φ (N + 1) = φ N + ((φ (N + 1) - φ N - 1) + 1) := by omega
    have e : (a : PadicAlgCl p) ^ φ (N + 1) - (a : PadicAlgCl p) ^ φ N =
        (a : PadicAlgCl p) ^ φ N * (a : PadicAlgCl p) *
          ((a : PadicAlgCl p) ^ (φ (N + 1) - φ N - 1) - (a : PadicAlgCl p)⁻¹) := by
      conv_lhs => rw [e1]
      rw [pow_add, pow_succ]
      field_simp
    rw [e, norm_mul, norm_mul, norm_pow, ha, one_pow, one_mul, one_mul] at h
    rwa [dist_eq_norm, norm_sub_rev]
  rw [hA.isClosed.closure_eq] at hcl
  exact IsUnit.of_mul_eq_one ⟨_, hcl⟩ (Subtype.ext (mul_inv_cancel₀ h0))

lemma filt (A : Subring (PadicAlgCl p)) (hA : IsCompact (A : Set (PadicAlgCl p)))
    (h1 : ∀ a : A, ‖(a : PadicAlgCl p)‖ ≤ 1) (r : ℝ) (hr0 : 0 < r) (hr : r < 1) :
    ∃ I : ℕ → Ideal A, (∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : PadicAlgCl p)‖ ≤ r ^ m) ∧ (∀ m, Finite (A ⧸ I m)) ∧
      (∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) := by
  let I : ℕ → Ideal A := fun m =>
    { carrier := {a | ‖(a : PadicAlgCl p)‖ ≤ r ^ m}
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by simpa using (pow_pos hr0 m).le
      smul_mem' := fun a b hb => by
        show ‖(a : PadicAlgCl p) * (b : PadicAlgCl p)‖ ≤ r ^ m
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h1 a)).trans hb }
  have hI : ∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : PadicAlgCl p)‖ ≤ r ^ m := fun m a => Iff.rfl
  refine ⟨I, hI, fun m => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hsub⟩ := Metric.totallyBounded_iff.1 hA.totallyBounded (r ^ m) (pow_pos hr0 m)
    have := ht.to_subtype
    have hq : ∀ q : A ⧸ I m, ∃ c : t, ∃ a : A, Ideal.Quotient.mk (I m) a = q ∧ dist (a : PadicAlgCl p) c < r ^ m := by
      intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, hc, hd⟩ := Set.mem_iUnion₂.1 (hsub a.2)
      exact ⟨⟨c, hc⟩, a, rfl, hd⟩
    choose c a ha hd using hq
    refine Finite.of_injective c fun x y hxy => ?_
    rw [← ha x, ← ha y, Ideal.Quotient.eq, hI]
    show ‖(a x : PadicAlgCl p) - (a y : PadicAlgCl p)‖ ≤ r ^ m
    rw [← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ (c x : PadicAlgCl p) _).trans
      (max_le (hd x).le (by rw [dist_comm, hxy]; exact (hd y).le))
  · have hd : ∀ m, dist (s m : PadicAlgCl p) (s (m + 1)) ≤ 1 * r ^ m := fun m => by
      rw [one_mul, dist_comm, dist_eq_norm]
      exact hs m
    obtain ⟨L, hL, hlim⟩ := cauchySeq_tendsto_of_isComplete hA.isComplete (fun k => (s k).2)
      (cauchySeq_of_le_geometric r 1 hr hd)
    refine ⟨⟨L, hL⟩, fun m => (hI m _).2 ?_⟩
    refine le_of_tendsto ((hlim.sub_const (s m : PadicAlgCl p)).norm) (eventually_atTop.2 ⟨m, fun k hk => ?_⟩)
    induction k, hk using Nat.le_induction with
    | base => simpa using (pow_pos hr0 m).le
    | succ k hk ih =>
      rw [← sub_add_sub_cancel (s (k + 1) : PadicAlgCl p) (s k : PadicAlgCl p) (s m : PadicAlgCl p)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le ((hs k).trans (pow_le_pow_of_le_one hr0.le hr.le hk)) ih)
end pure

variable {B : Base} {D : Datum B} {c : Coef B}

lemma extension_mem_of_isClosed {χ : Arith D} {g : WeightIwasawaAlgebra D c →+* Ql B.p} (hg : IsIwasawaCharacterExtension χ g) (E : IntermediateField ℚ_[B.p] (Ql B.p))
    (hEc : IsClosed (E : Set (Ql B.p))) (hO : ∀ o : c.O, (o : Ql B.p) ∈ E)
    (hμ : ∀ d : WeightGroup D, ((χ.μ d : (Ql B.p)ˣ) : Ql B.p) ∈ E) (s : WeightIwasawaAlgebra D c) : g s ∈ E := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine hEc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt) : (B.p : ℝ)⁻¹ < 1)
  obtain ⟨U, hU⟩ := h3 k
  obtain ⟨y, hy, hyE⟩ : ∃ y : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U y = ArtinSoluble.Iwasawa.proj U s ∧ g y ∈ E := by
    induction ArtinSoluble.Iwasawa.proj U s using ArtinSoluble.Iwasawa.Level.induction with
    | single d a =>
      refine ⟨algebraMap c.O _ a * gl d, ?_, ?_⟩
      · rw [map_mul, AlgHom.commutes, ArtinSoluble.Iwasawa.proj_of]; simp
      · rw [map_mul, h1, h2]; exact mul_mem (hO a) (hμ d)
    | add a b ha hb =>
      obtain ⟨y, hy, hn⟩ := ha
      obtain ⟨z, hz, hm⟩ := hb
      exact ⟨y + z, by rw [map_add, hy, hz], by rw [map_add]; exact add_mem hn hm⟩
  refine ⟨g y, hyE, lt_of_le_of_lt ?_ hk⟩
  have h4 := hU (s - y) (by rw [map_sub, hy, sub_self])
  rw [map_sub, ← dist_eq_norm] at h4
  exact h4

lemma in_ext {χ : Arith D} {n : ℕ} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p} (hf : EvS χ n f) (hμ : IsOfFinOrder χ.μ) :
    ∃ E : IntermediateField ℚ_[B.p] (Ql B.p), FiniteDimensional ℚ_[B.p] E ∧ ∀ x, f x ∈ E := by
  obtain ⟨N, hN, eN⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  have := Fintype.ofFinite (DiamondGroupModPow D n)
  have hM : 0 < N * Fintype.card (DiamondGroupModPow D n) := Nat.mul_pos hN Fintype.card_pos
  let R : Set (Ql B.p) := {x | x ^ (N * Fintype.card (DiamondGroupModPow D n)) = 1}
  have hR : R.Finite := by
    refine Set.Finite.subset (Polynomial.nthRoots (N * Fintype.card (DiamondGroupModPow D n)) (1 : Ql B.p)).toFinset.finite_toSet ?_
    intro x hx
    exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hM).2 hx)
  have := hR.to_subtype
  have := c.fin
  have : FiniteDimensional ℚ_[B.p] (IntermediateField.adjoin ℚ_[B.p] R) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] R, inferInstance, ?_⟩
  set E := c.Ep ⊔ IntermediateField.adjoin ℚ_[B.p] R with hE
  have hFD : FiniteDimensional ℚ_[B.p] E := by rw [hE]; infer_instance
  have hRE : ∀ x ∈ R, x ∈ E := fun x hx =>
    (le_sup_right : IntermediateField.adjoin ℚ_[B.p] R ≤ E) (IntermediateField.subset_adjoin _ _ hx)
  have : FiniteDimensional ℚ_[B.p] E.toSubalgebra.toSubmodule := hFD
  have hEc : IsClosed (E : Set (Ql B.p)) := Submodule.closed_of_finiteDimensional E.toSubalgebra.toSubmodule
  have hW : ∀ s : WeightIwasawaAlgebra D c, f (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s) ∈ E :=
    extension_mem_of_isClosed hf.1 E hEc (fun o => (le_sup_left : c.Ep ≤ E) o.2.1) fun d => hRE _ (by
      show _ ^ (N * Fintype.card (DiamondGroupModPow D n)) = 1
      rw [pow_mul, ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, eN]; simp)
  have : ∀ y : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n), f (y : LevelWeightDiamondAlgebra D c n) ∈ E := fun y => by
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact (map_zero f).symm ▸ E.zero_mem
    | add a b ha hb => exact (f.map_add a b).symm ▸ E.add_mem ha hb
    | single d s =>
      have e : (MonoidAlgebra.single d s : LevelWeightDiamondAlgebra D c n) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) s * LevelWeightDiamondAlgebra.of D c d := by
        show MonoidAlgebra.single d s = algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) s *
          MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
        simp
      rw [e, map_mul]
      refine mul_mem (hW s) (hRE _ ?_)
      show _ ^ (N * Fintype.card (DiamondGroupModPow D n)) = 1
      rw [mul_comm, pow_mul, show f (LevelWeightDiamondAlgebra.of D c d) ^ Fintype.card (DiamondGroupModPow D n) = 1 from ?_, one_pow]
      show (f.toMonoidHom.comp (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) d ^ Fintype.card (DiamondGroupModPow D n) = 1
      rw [← map_pow, pow_card_eq_one, map_one]
  exact this

theorem _root_.ArtinGalois.Fam.aInt_holds : ArtinGalois.Fam.ImageRingIsIntegral := by
  unfold ArtinGalois.Fam.ImageRingIsIntegral
  intro B D c n χ f φ hμ _ _ _ _ hev
  obtain ⟨E, hE, hin⟩ := in_ext hev.1 hμ
  have h1 : ∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1 := by
    rintro ⟨_, x, rfl⟩
    exact ArtinGaloisProofs.F8E_7a.norm_levelEvaluation_le_one hev.1 hμ x
  have hz : ∀ z : ℚ_[B.p], ‖z‖ ≤ 1 → algebraMap ℚ_[B.p] (Ql B.p) z ∈ (chS f).range := by
    intro z hz
    have hv : (Valued.v : Valuation (Ql B.p) NNReal) (algebraMap ℚ_[B.p] (Ql B.p) z) ≤ 1 := by
      rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, PadicAlgCl.norm_extends]
      exact hz
    exact ⟨algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) ⟨_, c.Ep.algebraMap_mem z, hv⟩),
      hev.1.1.1 _⟩
  have hA : IsCompact ((chS f).range : Set (Ql B.p)) :=
    compact_ring _ E (fun a ⟨x, hx⟩ => hx ▸ hin x) (fun a ha => h1 ⟨a, ha⟩) hz
  have hp0 : (0 : ℝ) < ‖((B.p : ℕ) : Ql B.p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : B.p.Prime).ne_zero)
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)
  exact ⟨h1, unit_of_norm_one _ hA, filt _ hA h1 _ hp0 hp1⟩

end ArtinGaloisProofs.CoefficientImageRing
