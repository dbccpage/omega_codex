import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Divisibility
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YRes1
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial Filter Topology ArtinAllFields ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

section power
variable {A : Type} [CommRing A] [IsLocalRing A]

omit [Fact p.Prime] in
theorem pow_sub_one_mem (hp : (p : A) ∈ maximalIdeal A) (y : A) (hy : y - 1 ∈ maximalIdeal A) (m : ℕ) :
    y ^ p ^ m - 1 ∈ maximalIdeal A ^ (m + 1) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ p m, pow_mul, ← mul_geom_sum, pow_succ _ (m + 1)]
    refine Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    have h1 : Ideal.Quotient.mk (maximalIdeal A) (y ^ p ^ m) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (maximalIdeal A)), Ideal.Quotient.eq]
      exact Ideal.pow_le_self (Nat.succ_ne_zero m) ih
    simp [map_sum, map_pow, h1, ← map_natCast (Ideal.Quotient.mk (maximalIdeal A)), Ideal.Quotient.eq_zero_iff_mem.2 hp]

theorem isCont_addChar (hp : (p : A) ∈ maximalIdeal A) (f : AddChar ℤ_[p] A) (hf : ∀ a, f a - 1 ∈ maximalIdeal A)
    {T : Type} [TopologicalSpace T] {g : T → ℤ_[p]} (hg : Continuous g) : IsCont A fun t => f (g t) := by
  refine isCont_self_iff.2 fun n t => ?_
  have h0 : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.tendsto_nhds.1 (hg.tendsto t) _ h0] with s b
  rw [dist_eq_norm] at b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 b.le)
  have : g s = g t + (p ^ n : ℕ) • c := by rw [nsmul_eq_mul]; push_cast; rw [← hc]; ring
  rw [this, f.map_add_eq_mul, f.map_nsmul_eq_pow, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ n) (pow_sub_one_mem hp _ (hf c) n))

end power

section ring
variable {R : Type} [CommRing R] {n : ℕ} {c : R[X]}

theorem natDegree_eq [IsLocalRing R] (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1)) :
    c.natDegree = n + 1 := by
  rw [← hc.natDegree_map (residue R), hc1, ← C_1, (monic_X_sub_C (1 : ResidueField R)).natDegree_pow, natDegree_X_sub_C, mul_one]

theorem isLocalRing_adjoinRoot [IsLocalRing R] (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1)) :
    IsLocalRing (AdjoinRoot c) ∧ AdjoinRoot.root c - 1 ∈ nonunits (AdjoinRoot c) := by
  have fin := hc.finite_adjoinRoot
  have deg := natDegree_eq hc hc1
  have : Nontrivial (AdjoinRoot c) := nontrivial_of_ne _ _ ((AdjoinRoot.powerBasis' hc).basis.ne_zero ⟨0, by simp [deg]⟩)
  have hint : (algebraMap R (AdjoinRoot c)).IsIntegral := (RingHom.finite_algebraMap.2 fin).to_isIntegral
  have key : ∀ (M : Ideal (AdjoinRoot c)), M.IsMaximal →
      (maximalIdeal R).map (algebraMap R (AdjoinRoot c)) ≤ M ∧ AdjoinRoot.root c - 1 ∈ M := fun M hM => by
    have hle : (maximalIdeal R).map (algebraMap R (AdjoinRoot c)) ≤ M :=
      Ideal.map_le_iff_le_comap.2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hint M)).ge
    refine ⟨hle, hM.isPrime.mem_of_pow_mem (n + 1) ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, map_one]
    let g : R[X] →+* AdjoinRoot c ⧸ M := (Ideal.Quotient.mk M).comp (AdjoinRoot.mk c)
    have h0 : g ((X - 1) ^ (n + 1) - c) = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 (hle ?_)
      have : (X - 1) ^ (n + 1) - c ∈ RingHom.ker (mapRingHom (residue R)) := by simp [RingHom.mem_ker, hc1]
      rw [Polynomial.ker_mapRingHom, ker_residue] at this
      have h' := Ideal.mem_map_of_mem (AdjoinRoot.mk c) this
      rw [Ideal.map_map] at h'
      exact h'
    simpa [g] using h0
  have unit : ∀ q : R[X], IsUnit (q.eval 1) → IsUnit (AdjoinRoot.mk c q) := fun q hq => by
    by_contra hu
    obtain ⟨M, hM, hq'⟩ := exists_max_ideal_of_mem_nonunits hu
    obtain ⟨hle, hroot⟩ := key M hM
    obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := 1)
    have : algebraMap R (AdjoinRoot c) (q.eval 1) ∈ M := by
      have e : AdjoinRoot.mk c q - algebraMap R (AdjoinRoot c) (q.eval 1) = (AdjoinRoot.root c - 1) * AdjoinRoot.mk c s := by
        simpa [AdjoinRoot.algebraMap_eq] using congrArg (AdjoinRoot.mk c) hs
      simpa [← e] using sub_mem hq' (M.mul_mem_right (AdjoinRoot.mk c s) hroot)
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ this (hq.map _))
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_, fun hu => ?_⟩
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (q.eval 1)).imp (unit q) fun h => ?_
    simpa using unit (1 - q) (by simpa using h)
  · obtain ⟨M, hM⟩ := Ideal.exists_maximal (AdjoinRoot c)
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (key M hM).2 hu)

theorem isCont_down {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing R] [IsNoetherianRing R] [Algebra R A] [Module.Finite R A]
    {T : Type} [TopologicalSpace T] {h : T → A} (a : IsCont A h) : IsCont R h := by
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (radical_map_maximalIdeal (RingHom.finite_algebraMap.2 ‹Module.Finite R A›).to_isIntegral).ge (IsNoetherian.noetherian _)
  refine (isCont_iff_of_finite (A := R)).2 fun m t => ?_
  filter_upwards [isCont_self_iff.1 a (N * m) t] with s hs
  rw [ringJacobson_eq_maximalIdeal, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
  rw [pow_mul] at hs
  exact Ideal.pow_right_mono hN m hs

end ring

section local_group
variable {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R] [IsCNL R] {c : R[X]} {η : Fin (n + 1) → R}

theorem exists_eigenHom (hp : (p : R) ∈ maximalIdeal R) (hc : c.Monic) (hc1 : c.map (residue R) = (X - 1) ^ (n + 1))
    (hη : ∀ i, η i ∈ maximalIdeal R) (d : ℕ) {v : F.Prime} (hv : Deep v) :
    ∃ U : Dec v →* AdjoinRoot c, IsCont R (fun g => U g) ∧ U ⟨frob v, frob_mem v⟩ = AdjoinRoot.root c ∧
      U ⟨tau v, tau_mem hv.not_wild⟩ = AdjoinRoot.mk c (1 + ∑ i, C (η i) * (X ^ d - 1) ^ i.1) := by
  obtain ⟨hl, hroot⟩ := isLocalRing_adjoinRoot hc hc1
  have fin := hc.finite_adjoinRoot
  have hA : IsCNL (AdjoinRoot c) := isCNL_of_finite_of_isLocalRing _ (RingHom.finite_algebraMap.2 fin)
  have hle : (maximalIdeal R).map (algebraMap R (AdjoinRoot c)) ≤ maximalIdeal (AdjoinRoot c) :=
    Ideal.le_radical.trans (radical_map_maximalIdeal (RingHom.finite_algebraMap.2 fin).to_isIntegral).le
  have hpA : (p : AdjoinRoot c) ∈ maximalIdeal (AdjoinRoot c) := by
    simpa using hle (Ideal.mem_map_of_mem (algebraMap R (AdjoinRoot c)) hp)
  have : PComplete p (AdjoinRoot c) := PComplete.of_mem (maximalIdeal (AdjoinRoot c)) hpA
  obtain ⟨fY, hY, hY'⟩ := L.Fam.NormRelations.exists_power p (d := AdjoinRoot.root c) hroot
  obtain ⟨fT, hT, hT'⟩ := L.Fam.NormRelations.exists_power p (d := AdjoinRoot.mk c (1 + ∑ i, C (η i) * (X ^ d - 1) ^ i.1)) (by
    rw [map_add, map_one, add_sub_cancel_left, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul, AdjoinRoot.mk_C]
    exact Ideal.mul_mem_right _ _ (hle (Ideal.mem_map_of_mem (algebraMap R (AdjoinRoot c)) (hη i))))
  obtain ⟨f, f1, f2, -⟩ := hv.marked.exists_coords
  let j : Dec v →ₜ* ↥(v.place.D ⊓ F.G) :=
    ⟨⟨⟨fun g => ⟨g.1.1, g.2, g.1.2⟩, rfl⟩, fun _ _ => rfl⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨⟨fun g => fT (f (j g)).toAdd.1 * fY (f (j g)).toAdd.2, by simp⟩, fun g h => ?_⟩, ?_, ?_, ?_⟩
  · simp only [map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring
  · have hc : Continuous fun g : Dec v => (f (j g)).toAdd :=
      continuous_toAdd.comp ((map_continuous f).comp (map_continuous j))
    exact isCont_down ((isCont_addChar hpA fT hT' hc.fst).mul (isCont_addChar hpA fY hY' hc.snd))
  · show fT (f (j _)).toAdd.1 * fY (f (j _)).toAdd.2 = _
    rw [f2 _ rfl]; simp [hY]
  · show fT (f (j _)).toAdd.1 * fY (f (j _)).toAdd.2 = _
    rw [f1 _ rfl]; simp [hT]

end local_group
end ArtinAllFieldsProofs.YRes1
