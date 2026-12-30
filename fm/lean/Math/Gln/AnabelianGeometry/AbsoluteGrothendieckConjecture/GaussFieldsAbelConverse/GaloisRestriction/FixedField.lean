import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.GaloisRestriction.IsometricAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicReduction.IrreducibleReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.ClosedFiniteExtensions

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.PadicGaloisTowers.Gal AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime]

theorem re_fix_le (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) :
    ∃ M : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) M ∧
      fixSet U ⊆ (M : Set ℂ_[p]) := by
  obtain ⟨M, hfd, -, hMU⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p U hU
  refine ⟨M, hfd, fun z hz => ?_⟩
  have hKM : ∀ c ∈ completedMaxUnramified p, c ∈ M := fun c hc => M.algebraMap_mem (⟨c, hc⟩ : completedMaxUnramified p)
  have hcl : IsClosed (M.toSubfield : Set ℂ_[p]) :=
    AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.isClosed_finite_intermediateField p (completedMaxUnramified p) (completedMaxUnramified_closed p) M
  have hdense : Dense {s : ℂ_[p] | IsAlgebraic M.toSubfield s} := by
    refine Dense.mono ?_ UniformSpace.Completion.denseRange_coe
    rintro _ ⟨a, rfl⟩
    show IsAlgebraic M.toSubfield (a : ℂ_[p])
    obtain ⟨f, hf0, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
    let q : ℚ_[p] →+* M.toSubfield := (algebraMap ℚ_[p] ℂ_[p]).codRestrict M.toSubfield
      (fun c => hKM _ (algebraMap_mem_completedMaxUnramified c))
    refine ⟨f.map q, (Polynomial.map_ne_zero_iff q.injective).2 hf0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap M.toSubfield ℂ_[p]).comp q = algebraMap ℚ_[p] ℂ_[p] := by
      ext c; rfl
    rw [hc, ← Polynomial.aeval_def, PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, hf,
      map_zero]
  obtain ⟨y, hy, hzy⟩ := ax_lemma_of_dense_algebraic M.toSubfield hcl padicComplex_norm_prime₄ hdense z 0 (by
    intro τ hτ hτM
    obtain ⟨σ, hσ⟩ := re_act τ hτ (fun c hc => hτM c (hKM c hc))
    have hσU : σ ∈ U := hMU σ (fun y hy => by rw [hσ]; exact hτM y hy)
    rw [← hσ, hz σ hσU, sub_self, norm_zero])
  have hzy' : z = y := by
    rw [mul_zero] at hzy
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hzy)
  rw [hzy']; exact hy

theorem re_disc (U : Subgroup (padicInertiaSubgroup p)) (hU : IsOpen (U : Set (padicInertiaSubgroup p))) (K : Type)
    [NontriviallyNormedField K] (iK : K →+* ℂ_[p]) (hK : IsFixedFieldOf U iK) : isDiscretelyValuedNorm K := by
  obtain ⟨M, hfd, hsub⟩ := re_fix_le U hU
  obtain ⟨π, hπK, hπ0, hπ1, hdisc⟩ :=
    discrete_of (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p))
  obtain ⟨vp, -, hv0, hv1, G, -⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂.valueGroup_cyclic_of_finite_extension M hπK hπ0 hπ1 hdisc
  have hG : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = ‖vp‖ ^ j := by
    intro x hx
    have hm : iK x ∈ fixSet U := (hK.2 _).2 ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := G (iK x) (hsub hm) ((map_ne_zero iK).2 hx)
    exact ⟨j, by rw [← hK.1, hj]⟩
  let Γ : AddSubgroup ℤ :=
    { carrier := {j | ∃ x : K, x ≠ 0 ∧ ‖x‖ = ‖vp‖ ^ j}
      add_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ =>
        ⟨x * y, mul_ne_zero hx hy, by rw [norm_mul, hxa, hyb, zpow_add₀ hv0.ne']⟩
      zero_mem' := ⟨1, one_ne_zero, by rw [norm_one, zpow_zero]⟩
      neg_mem' := fun {a} ⟨x, hx, hxa⟩ =>
        ⟨x⁻¹, inv_ne_zero hx, by rw [norm_inv, hxa, zpow_neg]⟩ }
  have hΓ : ∀ j : ℤ, j ∈ Γ ↔ ∃ x : K, x ≠ 0 ∧ ‖x‖ = ‖vp‖ ^ j := fun j => Iff.rfl
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic Γ
  have hmemΓ : ∀ j, j ∈ Γ ↔ ∃ n : ℤ, n • a = j := by
    intro j; rw [ha, AddSubgroup.mem_closure_singleton]
  have hp0 : (p : K) ≠ 0 := by
    intro h0
    have h1 := congrArg iK h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h1
  obtain ⟨j0, hj0⟩ := hG _ hp0
  have hyp427 : j0 ≠ 0 := by
    rintro rfl
    have hpn : ‖(p : K)‖ = ‖(p : ℂ_[p])‖ := by rw [← hK.1, map_natCast]
    rw [zpow_zero, hpn, padicComplex_norm_prime₄] at hj0
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  obtain ⟨n0, hn0⟩ := (hmemΓ j0).1 ((hΓ j0).2 ⟨_, hp0, hj0⟩)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero] at hn0
    exact hyp427 hn0.symm
  obtain ⟨x, hx0, hxa⟩ := (hΓ a).1 ((hmemΓ a).2 ⟨1, one_smul _ _⟩)
  have key : ∀ (ϖ : K) (b : ℤ), ‖ϖ‖ = ‖vp‖ ^ b → 0 < b →
      (∀ j ∈ Γ, ∃ n : ℤ, j = n * b) → isDiscretelyValuedNorm K := by
    intro ϖ b hϖ hb hdiv
    refine ⟨ϖ, ?_, ?_, ?_⟩
    · rw [hϖ]; exact zpow_pos hv0 b
    · rw [hϖ]; exact (zpow_lt_one_iff_right_of_lt_one₀ hv0 hv1).2 hb
    · intro y hy
      obtain ⟨j, hj⟩ := hG y hy
      obtain ⟨n, rfl⟩ := hdiv j ((hΓ j).2 ⟨y, hy, hj⟩)
      exact ⟨n, by rw [hj, hϖ, ← zpow_mul, mul_comm]⟩
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · refine key x⁻¹ (-a) (by rw [norm_inv, hxa, zpow_neg]) (by omega) ?_
    intro j hj
    obtain ⟨n, rfl⟩ := (hmemΓ j).1 hj
    exact ⟨-n, by rw [smul_eq_mul]; ring⟩
  · refine key x a hxa hpos ?_
    intro j hj
    obtain ⟨n, rfl⟩ := (hmemΓ j).1 hj
    exact ⟨n, by rw [smul_eq_mul]⟩

def re_fixField (U : Subgroup (padicInertiaSubgroup p)) : Subfield ℂ_[p] where
  carrier := fixSet U
  mul_mem' := fun {a b} ha hb u hu => by
    have h1 : u • a = a := ha u hu
    have h2 : u • b = b := hb u hu
    rw [re_smul_coe, padicAbsGalois_smul_def] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  one_mem' := fun u _ => by rw [re_smul_coe, padicAbsGalois_smul_def, map_one]
  add_mem' := fun {a b} ha hb u hu => by
    have h1 : u • a = a := ha u hu
    have h2 : u • b = b := hb u hu
    rw [re_smul_coe, padicAbsGalois_smul_def] at h1 h2 ⊢
    rw [map_add, h1, h2]
  zero_mem' := fun u _ => by rw [re_smul_coe, padicAbsGalois_smul_def, map_zero]
  neg_mem' := fun {a} ha u hu => by
    have h1 : u • a = a := ha u hu
    rw [re_smul_coe, padicAbsGalois_smul_def] at h1 ⊢
    rw [map_neg, h1]
  inv_mem' := fun a ha u hu => by
    have h1 : u • a = a := ha u hu
    rw [re_smul_coe, padicAbsGalois_smul_def] at h1 ⊢
    rw [map_inv₀, h1]

theorem re_fixSet_closed (U : Subgroup (padicInertiaSubgroup p)) : IsClosed (fixSet U) := by
  have e : fixSet U = ⋂ u ∈ U, {z : ℂ_[p] | u • z = z} := by
    ext z; simp [fixSet]
  rw [e]
  exact isClosed_biInter fun u _ =>
    isClosed_eq (galoisExtendCompletion_continuous (u : padicAbsGaloisGroup p)) continuous_id

theorem open_fixed_field_exists : OpenFixedFieldExists := by
  intro p _ U hU
  refine ⟨fun K _ iK hK => re_disc U hU K iK hK, ?_⟩
  let F := re_fixField U
  have hpF : ((((p : F)⁻¹ : F)) : ℂ_[p]) = (p : ℂ_[p])⁻¹ := by simp
  let inst : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := ⟨(p : F)⁻¹, by
        show 1 < ‖((((p : F)⁻¹ : F)) : ℂ_[p])‖
        rw [hpF, norm_inv, padicComplex_norm_prime₄, inv_inv]
        exact_mod_cast (Fact.out : p.Prime).one_lt⟩ }
  refine ⟨F, inst, ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : ℂ_[p]) y z⟩,
    (re_fixSet_closed U).completeSpace_coe, ⟨fun a b h => ?_⟩, F.subtype,
    fun c => rfl, fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨c, hc⟩ => hc ▸ c.2⟩⟩
  have h1 := congrArg (fun x : F => (x : ℂ_[p])) h
  simpa using h1

end AbsoluteGrothendieck.GaussFieldAbelConverse.GaloisRestriction

end
