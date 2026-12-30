import Gln.ForMathlib.Probability.SitePartition

open Finset
open scoped NNReal

noncomputable section

namespace Discrete

variable {I J : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}

def siteVariance (ξ : Site →₀ ℝ) : ℝ := ξ.sum fun n t => t ^ 2 * Real.log n.1

theorem siteVariance_nonneg : 0 ≤ siteVariance ξ := sum_nonneg fun _ _ => by positivity

@[simp] theorem siteVariance_smul (c : ℝ) : siteVariance (c • ξ) = c ^ 2 * siteVariance ξ := by
  simp [siteVariance, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_pow, mul_assoc]

@[simp] theorem siteVariance_neg : siteVariance (-ξ) = siteVariance ξ := by
  simpa using siteVariance_smul (ξ := ξ) (-1)

@[ext] structure PartitionProfile where
  partitionAt : ℝ → Setoid SampleSpace
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ), partitionAt = (g • sitePartition {n | · ≤ ξ n})

instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩

namespace PartitionProfile

variable {x : PartitionProfile}

def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩

theorem ofCoeffs_iff : ofCoeffs ξ t ω ω' ↔ ∀ n, t ≤ ξ n → ω n = ω' n := sitePartition_iff

instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨(g • x ·), x.exists_coeffs.imp' (g * ·) fun _ => .imp fun _ => congrArg (g • ·)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem exists_eq (x : PartitionProfile) : ∃ (g : LocalPerm) (ξ : _), g • ofCoeffs ξ = x :=
  x.exists_coeffs.imp fun _ => .imp fun _ known => .symm (PartitionProfile.ext known)

theorem eq_of_forall (x : PartitionProfile) (h : ∀ t, x t ω ω') : ω = ω' := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  exact g.1.symm.injective (funext fun n => ofCoeffs_iff.1 (h (ξ n)) n le_rfl)

theorem smul_apply (g : LocalPerm) (x : PartitionProfile) (t : ℝ) : (g • x) t = g • x t := rfl

theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by
  ext ω ω'
  simp only [Setoid.iInf_iff, sitePartition_iff]
  exact ⟨fun h n le => h (ξ n) le n (le_refl (ξ n)),
    fun h s le n later => h n (le.trans (mul_le_mul_of_nonneg_left later c.2))⟩

instance instZero : Zero PartitionProfile := ⟨ofCoeffs 0⟩

instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, smul_iInf]⟩⟩

theorem nnreal_smul_apply (c : ℝ≥0) (x : PartitionProfile) (t : ℝ) :
    (c • x) t = ⨅ (s) (_ : t ≤ c * s), x s := rfl

theorem ofCoeffs_zero : ofCoeffs 0 = 0 := rfl

theorem zero_iff : (0 : PartitionProfile) t ω ω' ↔ (t ≤ 0 → ω = ω') :=
  ofCoeffs_iff.trans (by simp [funext_iff, forall_comm (α := Site), -Prod.forall])

theorem ofCoeffs_smul (c : ℝ≥0) (ξ) : ofCoeffs (c • ξ) = c • ofCoeffs ξ :=
  PartitionProfile.ext (funext fun t => (iInf_dilate c ξ t).symm)

protected theorem smul_zero (g : LocalPerm) : g • (0 : PartitionProfile) = 0 :=
  PartitionProfile.ext
    (funext fun _ => Setoid.ext fun _ _ => zero_iff.trans (by simp [zero_iff]))

theorem localPerm_nnreal_smul_comm (g : LocalPerm) (c : ℝ≥0) (x : PartitionProfile) :
    g • c • x = c • g • x :=
  PartitionProfile.ext
    (funext fun _ => by simp only [smul_apply, nnreal_smul_apply, smul_iInf])

instance : MulActionWithZero ℝ≥0 PartitionProfile where
  one_smul x :=
    x.exists_eq.elim fun g
      ⟨_, eq⟩ => by rw [← eq, ← localPerm_nnreal_smul_comm, ← ofCoeffs_smul, one_smul]
  mul_smul _ _ x :=
    x.exists_eq.elim fun g
      ⟨_, eq⟩ => by simp only [← eq, ← localPerm_nnreal_smul_comm, ← ofCoeffs_smul, mul_smul]
  smul_zero c := (ofCoeffs_smul c 0).symm.trans (congrArg _ (smul_zero c))
  zero_smul x := x.exists_eq.elim fun g ⟨_, eq⟩ => by
    rw [← eq, ← localPerm_nnreal_smul_comm, ← ofCoeffs_smul, zero_smul, ofCoeffs_zero,
      PartitionProfile.smul_zero]

theorem eventually_exists_eq (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∃ g ∈ localPermsOn I, ∃ ξ, ξ.support ⊆ I ∧ g • ofCoeffs ξ = x := by
  obtain ⟨g, ξ, eq⟩ := x.exists_eq
  filter_upwards [g.eventually_mem_localPermsOn,
    Filter.eventually_ge_atTop ξ.support] with I hg le using ⟨g, hg, ξ, le, eq⟩

abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)

theorem block_neg (I : Finset Site) : block (-1) I = ofCoeffs (-.indicator I fun _ _ => 1) :=
  congrArg ofCoeffs (by ext; grind [Finsupp.neg_apply, Finsupp.indicator_apply])

theorem smul_block (hg : g ∈ localPermsOn I) (c : ℝ) : g • block c I = block c I := by
  have keeps {g : LocalPerm} (hg : g ∈ localPermsOn I) {t ω ω'} (h : block c I t ω ω') :
      block c I t (g.1 ω) (g.1 ω') := by
    refine ofCoeffs_iff.2 fun n le => ?_
    by_cases hn : n ∈ I
    · exact congrFun (hg.dependsOn fun m hm => ofCoeffs_iff.1 h m (by simp_all)) ⟨n, hn⟩
    · simpa only [hg.apply_of_notMem _ n hn] using ofCoeffs_iff.1 h n le
  exact PartitionProfile.ext
    (funext fun _ => Setoid.ext fun _ _ =>
      ⟨fun h => by simpa using keeps hg h, keeps (inv_mem hg)⟩)

theorem smul_ofCoeffs_of_smul_pattern_eq (hg : g • pattern I = pattern I) (inside : ξ.support ⊆ I)
    (nonneg : 0 ≤ ξ) :
    g • ofCoeffs ξ = ofCoeffs ξ := by
  refine PartitionProfile.ext (funext fun t => Setoid.ext fun ω ω' => ofCoeffs_iff.trans ?_)
  obtain early | late := le_or_gt t 0
  · simp [ofCoeffs_iff, early.trans (nonneg _), ← funext_iff, -Prod.forall]
  have fixed (ω n) (le : t ≤ ξ n) : g.1.symm ω n = ω n :=
    congr($hg ω ⟨n, inside (Finsupp.mem_support_iff.2 (late.trans_le le).ne')⟩)
  simp +contextual only [ofCoeffs_iff, fixed]

end PartitionProfile

end Discrete
