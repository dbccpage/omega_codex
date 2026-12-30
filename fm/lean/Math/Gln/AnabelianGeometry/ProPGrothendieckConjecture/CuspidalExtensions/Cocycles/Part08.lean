import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology
section
variable (p : ℕ) [Fact p.Prime]
def binomialSemidirectProduct : Type := PowerSeries ℤ_[p] × ℤ_[p]
variable {p}
instance instTopologicalSpaceBinomialSemidirect : TopologicalSpace (binomialSemidirectProduct p) := inferInstanceAs (TopologicalSpace (PowerSeries ℤ_[p] × ℤ_[p]))
instance kp_mul : Mul (binomialSemidirectProduct p) := ⟨fun a b => (a.1 + binomialSeries ℤ_[p] a.2 * b.1, a.2 + b.2)⟩
instance kp_one : One (binomialSemidirectProduct p) := ⟨(0, 0)⟩
instance kp_inv : Inv (binomialSemidirectProduct p) := ⟨fun a => (-(binomialSeries ℤ_[p] (-a.2) * a.1), -a.2)⟩
theorem binomialSemidirect_mul_def (a b : binomialSemidirectProduct p) : a * b = (a.1 + binomialSeries ℤ_[p] a.2 * b.1, a.2 + b.2) := rfl
theorem binomialSemidirect_one_def : (1 : binomialSemidirectProduct p) = (0, 0) := rfl
theorem binomialSemidirect_inv_def (a : binomialSemidirectProduct p) : a⁻¹ = (-(binomialSeries ℤ_[p] (-a.2) * a.1), -a.2) := rfl
theorem add_binomialSeries_zero_mul (a b : PowerSeries ℤ_[p]) : a + binomialSeries ℤ_[p] (0 : ℤ_[p]) * b = a + b := by simp
theorem zero_add_binomialSeries_zero_mul (a : PowerSeries ℤ_[p]) : 0 + binomialSeries ℤ_[p] (0 : ℤ_[p]) * a = a := by simp
instance group_property_aux : Group (binomialSemidirectProduct p) := Group.ofLeftAxioms (fun a b c => Prod.ext (by
    change a.1 + binomialSeries ℤ_[p] a.2 * b.1 + binomialSeries ℤ_[p] (a.2 + b.2) * c.1 = a.1 + binomialSeries ℤ_[p] a.2 * (b.1 + binomialSeries ℤ_[p] b.2 * c.1)
    rw [binomialSeries_add, mul_add, mul_assoc, add_assoc]) (add_assoc _ _ _))
  (fun a => Prod.ext (zero_add_binomialSeries_zero_mul a.1) (zero_add _)) (fun a => Prod.ext (neg_add_cancel _) (neg_add_cancel _))
theorem continuous_padic_binomialSeries : Continuous fun t : ℤ_[p] => binomialSeries ℤ_[p] t := by
  refine continuous_iff_continuousAt.2 fun t => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun j => ?_
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  exact (PadicInt.continuous_choose j).continuousAt
instance binomialSemidirectProfinite : Pf (binomialSemidirectProduct p) :=
  have hb := continuous_padic_binomialSeries (p := p)
  have : CompactSpace (binomialSemidirectProduct p) := inferInstanceAs (CompactSpace (((Unit →₀ ℕ) → ℤ_[p]) × ℤ_[p]))
  have : TotallyDisconnectedSpace (binomialSemidirectProduct p) := inferInstanceAs (TotallyDisconnectedSpace (((Unit →₀ ℕ) → ℤ_[p]) × ℤ_[p]))
  have : ContinuousMul (binomialSemidirectProduct p) := ⟨show Continuous fun z : (PowerSeries ℤ_[p] × ℤ_[p]) × (PowerSeries ℤ_[p] × ℤ_[p]) =>
    (z.1.1 + binomialSeries ℤ_[p] z.1.2 * z.2.1, z.1.2 + z.2.2) from
      (continuous_fst.fst.add ((hb.comp continuous_fst.snd).mul continuous_snd.fst)).prodMk (by fun_prop)⟩
  have : ContinuousInv (binomialSemidirectProduct p) := ⟨show Continuous fun a : PowerSeries ℤ_[p] × ℤ_[p] => (-(binomialSeries ℤ_[p] (-a.2) * a.1), -a.2) from
      ((hb.comp continuous_snd.neg).mul continuous_fst).neg.prodMk (by fun_prop)⟩
  have : IsTopologicalGroup (binomialSemidirectProduct p) := {}
  {}
def binomialSemidirectRight : binomialSemidirectProduct p →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun a => ofAdd a.2) fun _ _ => rfl
def binomialSemidirectInl : Multiplicative (PowerSeries ℤ_[p]) →* binomialSemidirectProduct p := MonoidHom.mk' (fun a => (toAdd a, 0)) fun _ _ => Prod.ext (add_binomialSeries_zero_mul _ _).symm (add_zero _).symm
theorem isProPGroup_binomialSemidirectProduct : IsProPGroup₃ p (binomialSemidirectProduct p) := by
  intro U
  have : U.toSubgroup.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  have ho : IsOpen (U.toSubgroup.normalCore : Set (binomialSemidirectProduct p)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ U.isClosed)
  have tp : Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have ev (f : ℤ_[p] → PowerSeries ℤ_[p] × ℤ_[p]) (hf : Continuous f) (h0 : f 0 = (0, 0)) : ∃ k : ℕ, (show binomialSemidirectProduct p from f (p ^ k)) ∈ U.toSubgroup.normalCore :=
    (((hf.tendsto' 0 _ h0).comp tp).eventually (ho.mem_nhds (one_mem _))).exists
  have hp : IsPGroup p (binomialSemidirectProduct p ⧸ U.toSubgroup.normalCore) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := ev (fun s => (0, s * x.2)) (by fun_prop) (by simp)
    obtain ⟨j, hj⟩ := ev (fun s => (C s * (x ^ p ^ k).1, 0)) ((WithPiTopology.continuous_C.mul continuous_const).prodMk continuous_const) (by simp)
    have e1 : x ^ p ^ k = binomialSemidirectInl (ofAdd (x ^ p ^ k).1) * (show binomialSemidirectProduct p from (0, (p : ℤ_[p]) ^ k * x.2)) := by
      refine Prod.ext ((add_binomialSeries_zero_mul _ _).trans (add_zero _)).symm ?_
      have := congrArg toAdd (map_pow binomialSemidirectRight x (p ^ k))
      rw [toAdd_pow, nsmul_eq_mul, Nat.cast_pow] at this
      exact this.trans (zero_add _).symm
    refine ⟨k + j, ?_⟩
    rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, e1, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hk, mul_one,
      ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← map_pow]
    convert hj using 1
    refine Prod.ext ?_ rfl
    change (p ^ j) • (x ^ p ^ k).1 = C _ * _
    simp
  obtain ⟨m, hn⟩ := hp.exists_card_eq
  have := Subgroup.index_dvd_of_le U.toSubgroup.normalCore_le
  rw [Subgroup.index_eq_card U.toSubgroup.normalCore, hn, Nat.dvd_prime_pow Fact.out] at this
  obtain ⟨e, -, he⟩ := this
  exact ⟨e, he⟩
end
theorem cuspidal_cocycle_lemma_eight : SurfaceGroupBasicProperties → PowerSeriesCocycleLemma := by
  rintro ⟨-, hU, -⟩ p _ g Q _ _ _ S e u v ha hb h0
  obtain ⟨t, ⟨t1, t2, -⟩, -⟩ := hU p _ _ Q S (binomialSemidirectProduct p) isProPGroup_binomialSemidirectProduct (fun i => (u i, 0)) (fun i => (v i, toAdd (e (S.b i)))) ![] (by
    unfold rel
    rw [List.ofFn_zero, List.prod_nil, mul_one]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    refine mul_inv_eq_one.2 (mul_inv_eq_iff_eq_mul.2 ?_)
    refine Prod.ext ?_ (add_comm _ _)
    change u i + binomialSeries ℤ_[p] (0 : ℤ_[p]) * v i = v i + binomialSeries ℤ_[p] (toAdd (e (S.b i))) * u i
    by_cases hi : i = 0
    · subst hi; simp [h0]
    · simp [hb i hi, add_comm])
  have E := continuous_hom_ext_of_topological_generators S.dense (binomialSemidirectRight.comp t.toMonoidHom) e.toMonoidHom (continuous_ofAdd.comp (continuous_snd.comp t.continuous_toFun)) e.continuous_toFun (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (congrArg binomialSemidirectRight (t1 i)).trans (ha i).symm
    · exact congrArg binomialSemidirectRight (t2 i)
    · exact i.elim0)
  refine ⟨fun x => (t x).1, fun j => (WithPiTopology.continuous_coeff _ j).comp (continuous_fst.comp t.continuous_toFun), fun x y => ?_,
    fun i => congrArg Prod.fst (t1 i), fun i => congrArg Prod.fst (t2 i)⟩
  have : toAdd (e x) = (t x).2 := congrArg toAdd (DFunLike.congr_fun E x).symm
  rw [this]; exact congrArg Prod.fst (map_mul t x y)
end ProPGrothendieck.CuspidalExtension
