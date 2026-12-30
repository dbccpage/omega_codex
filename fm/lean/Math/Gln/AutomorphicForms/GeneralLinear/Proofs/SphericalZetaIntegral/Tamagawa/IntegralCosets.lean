import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.TamagawaSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Tamagawa.AveragedSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.TamagawaSumProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals GeneralLinearForms.Proofs₂.TamagawaUnramifiedSum

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def IntegralCosetsOfDetOrder (v : Pl k) (n : ℕ) (j : ℤ) : Set (GL (Fin n) (kv v) ⧸ KO v n) := {x | MatrixZetaIntegrals.Inv x.out ∧ od (GeneralLinearGroup.det x.out).val = j}

theorem dec (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ϖ : (kv v)ˣ} (hU : Unif v ϖ)
    (U : (Fin n → ℕ) → Finset (GL (Fin n) (kv v) ⧸ KO v n))
    (hUm : ∀ (l : Fin n → ℕ) (x : GL (Fin n) (kv v)), (x : _ ⧸ KO v n) ∈ U l ↔ MatrixZetaIntegrals.Inv x ∧ ∃ y, ∃ κ ∈ KO v n, Uni y ∧ x = y * dg (fun i => ϖ ^ l i) * κ)
    (x : GL (Fin n) (kv v) ⧸ KO v n) (hx : MatrixZetaIntegrals.Inv x.out) : ∃ l : Fin n → ℕ, x ∈ U l ∧ od (GeneralLinearGroup.det x.out).val = ∑ i, (l i : ℤ) := by
  obtain ⟨m, ⟨y, κ, hy, hκ, e⟩, -⟩ := hiwa k v n ϖ hU x.out
  have hm0 := type_nonneg h1 hc hm hU hx hy hκ m e
  have e' : x.out = y * dg (fun i => ϖ ^ (m i).toNat) * κ := by
    rw [e]
    congr 3
    funext j
    rw [← zpow_natCast, Int.toNat_of_nonneg (hm0 j)]
  refine ⟨fun j => (m j).toNat, ?_, ?_⟩
  · rw [← QuotientGroup.out_eq' x]
    exact (hUm _ x.out).2 ⟨hx, y, κ, hκ, hy, e'⟩
  · have := od_det_unipotent_mul_dg_mul_eq_sum hm hU hy hκ (fun j => (m j).toNat)
    rwa [← e'] at this

theorem fin (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) (j : ℤ) :
    (IntegralCosetsOfDetOrder v n j).Finite := by
  choose U _ hUm using fun l : Fin n → ℕ => hherm k v n ϖ l hU
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Icc (0 : Fin n → ℕ) (fun _ => j.toNat)) fun l _ => (U l).finite_toSet) fun x hx => ?_
  obtain ⟨l, hl, e⟩ := dec h1 hc hiwa hm hU U hUm x hx.1
  refine Set.mem_biUnion (x := l) ⟨fun _ => Nat.zero_le _, fun i => ?_⟩ hl
  have h2 : (l i : ℤ) ≤ ∑ i, (l i : ℤ) := Finset.single_le_sum (f := fun i => (l i : ℤ)) (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  have h3 := hx.2
  show l i ≤ j.toNat
  omega

theorem neg (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm) {ϖ : (kv v)ˣ} (hU : Unif v ϖ) (j : ℤ) (hj : j < 0) :
    IntegralCosetsOfDetOrder v n j = ∅ := by
  choose U _ hUm using fun l : Fin n → ℕ => hherm k v n ϖ l hU
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨l, -, e⟩ := dec h1 hc hiwa hm hU U hUm x hx.1
  have h2 : 0 ≤ ∑ i, (l i : ℤ) := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have h3 := hx.2
  omega

theorem smul_out {g : GL (Fin n) (kv v)} (x : GL (Fin n) (kv v) ⧸ KO v n) : ∃ h ∈ KO v n, (g • x).out = g * x.out * h := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (KO v n) (g * x.out)
  refine ⟨h.1, h.2, ?_⟩
  have : g • x = (QuotientGroup.mk (g * x.out) : GL (Fin n) (kv v) ⧸ KO v n) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [this, hh]

theorem smul_mem (hc : AdelicAnalysis.St_cmp) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {g : GL (Fin n) (kv v)} (hg : g ∈ KO v n) (j : ℤ) (x : GL (Fin n) (kv v) ⧸ KO v n) :
    g • x ∈ IntegralCosetsOfDetOrder v n j ↔ x ∈ IntegralCosetsOfDetOrder v n j := by
  obtain ⟨h, hh, e⟩ := smul_out (g := g) x
  have hI : MatrixZetaIntegrals.Inv (g * x.out * h) ↔ MatrixZetaIntegrals.Inv x.out := (inv_mul_right hc hh).trans (inv_mul_left hc hg)
  have hod : od (GeneralLinearGroup.det (g * x.out * h)).val = od (GeneralLinearGroup.det x.out).val := by
    rw [map_mul, map_mul, od_units_mul_eq_add hm, od_units_mul_eq_add hm, GindikinKarpelevichZonalFunction.order_det_of_mem_integralGL _ hh, GindikinKarpelevichZonalFunction.order_det_of_mem_integralGL _ hg]
    ring
  unfold IntegralCosetsOfDetOrder
  simp only [Set.mem_ofPred_eq, e, hI, hod]

theorem sum_perm (hc : AdelicAnalysis.St_cmp) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) {ω : GL (Fin n) (kv v) → ℂ} (hR : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g)
    {g : GL (Fin n) (kv v)} (hg : g ∈ KO v n) (j : ℤ) (hf : (IntegralCosetsOfDetOrder v n j).Finite) :
    ∑ x ∈ hf.toFinset, ω (g * x.out) = ∑ x ∈ hf.toFinset, ω x.out := by
  refine Finset.sum_equiv (MulAction.toPerm g) (fun x => ?_) (fun x _ => ?_)
  · simp only [Set.Finite.mem_toFinset]
    exact (smul_mem hc hm hg j x).symm
  · obtain ⟨h, hh, e⟩ := smul_out (g := g) x
    show _ = ω (g • x).out
    rw [e, hR h hh]

theorem avg (hc : AdelicAnalysis.St_cmp) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) [MeasurableSpace (KO v n)] [BorelSpace (KO v n)] [CompactSpace (KO v n)]
    (ν : Measure (KO v n)) [IsProbabilityMeasure ν] (ω : GL (Fin n) (kv v) → ℂ) (hcont : Continuous ω)
    (hR : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g) (j : ℤ) (hf : (IntegralCosetsOfDetOrder v n j).Finite) :
    ∑ x ∈ hf.toFinset, ∫ κ : KO v n, ω (κ.1 * x.out) ∂ν = ∑ x ∈ hf.toFinset, ω x.out := by
  have hi : ∀ x : GL (Fin n) (kv v) ⧸ KO v n, Integrable (fun κ : KO v n => ω (κ.1 * x.out)) ν := fun x =>
    (hcont.comp (continuous_subtype_val.mul continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun x _ => hi x]
  simp_rw [fun κ : KO v n => sum_perm hc hm hR κ.2 j hf]
  simp

noncomputable def gd (x : GL (Fin n) (kv v) ⧸ KO v n) : ℤ := od (GeneralLinearGroup.det x.out).val

theorem mem_preimage_iff_order_det_eq (x : GL (Fin n) (kv v) ⧸ KO v n) (c : ℤ) : x ∈ (gd ⁻¹' {c} : Set (GL (Fin n) (kv v) ⧸ KO v n)) ↔ od (GeneralLinearGroup.det x.out).val = c := by
  simp [gd]

theorem regroup (h1 : NumberFieldPlaces.St_q1) (hc : AdelicAnalysis.St_cmp) (hiwa : SymmetricFunctions.LocalIwasawaDecomposition₃) (hm : LocalSphericalIntegrals.LocalHaarMeasureProperties) (hherm : MatrixZetaIntegrals.St_herm) {ϖ : (kv v)ˣ} (hU : Unif v ϖ)
    (Ω : GL (Fin n) (kv v) → ℂ) (X s : ℂ) (h : HasSum (BorelCosetSummand X Ω) s) :
    HasSum (fun j : ℕ => (∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU (j : ℤ)).toFinset, Ω x.out) * X ^ j) s := by
  have H := h.tsum_fiberwise (gd (v := v) (n := n))
  have e : ∀ c : ℤ, ∑' b : (gd ⁻¹' {c} : Set (GL (Fin n) (kv v) ⧸ KO v n)), BorelCosetSummand X Ω b.1 =
      (∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU c).toFinset, Ω x.out) * X ^ c := by
    intro c
    rw [tsum_subtype _ (BorelCosetSummand X Ω), tsum_eq_sum (s := (fin (n := n) h1 hc hiwa hm hherm hU c).toFinset), Finset.sum_mul]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := (Set.Finite.mem_toFinset _).1 hx
      rw [Set.indicator_of_mem ((mem_preimage_iff_order_det_eq x c).2 hx'.2)]
      unfold BorelCosetSummand
      rw [if_pos hx'.1, hx'.2]
    · intro x hx
      by_cases h2 : od (GeneralLinearGroup.det x.out).val = c
      · rw [Set.indicator_of_mem ((mem_preimage_iff_order_det_eq x c).2 h2)]
        unfold BorelCosetSummand
        rw [if_neg fun h3 => hx ((Set.Finite.mem_toFinset _).2 ⟨h3, h2⟩)]
      · exact Set.indicator_of_notMem (fun h3 => h2 ((mem_preimage_iff_order_det_eq x c).1 h3)) _
  simp_rw [e] at H
  have := (Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun c : ℤ => (∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU c).toFinset, Ω x.out) * X ^ c) (a := s)
    (fun c hcn => by
      have hneg : c < 0 := by
        by_contra h4
        exact hcn ⟨c.toNat, by simp [Int.toNat_of_nonneg (not_lt.1 h4)]⟩
      have : (fin (n := n) h1 hc hiwa hm hherm hU c).toFinset = ∅ := by
        rw [Set.Finite.toFinset_eq_empty]; exact neg h1 hc hiwa hm hherm hU c hneg
      show (∑ x ∈ (fin (n := n) h1 hc hiwa hm hherm hU c).toFinset, Ω x.out) * X ^ c = 0
      rw [this]; simp)
  have H2 := this.2 H
  simpa [Function.comp_def, zpow_natCast] using H2

end GeneralLinearForms.Proofs₂.TamagawaSumProof
