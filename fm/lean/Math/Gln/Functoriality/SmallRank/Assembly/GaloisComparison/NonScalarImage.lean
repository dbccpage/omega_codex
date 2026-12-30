import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes

open scoped Matrix Topology

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData Module

theorem eps_cont (l : ℕ) [Fact l.Prime] : Continuous (AutomorphyLiftingStatement.eps l) := by
  have h := cyclotomicCharacter.continuous l ℚ CharactersWithLocalConditions.Qb
  have h2 := Units.continuous_val.comp h
  exact (continuous_algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l)).comp (continuous_subtype_val.comp h2)

theorem eps_conj (l : ℕ) [Fact l.Prime] (g s : CharactersWithLocalConditions.G) : AutomorphyLiftingStatement.eps l (g⁻¹ * s * g) = AutomorphyLiftingStatement.eps l s := by
  rw [eps_mul, eps_mul, mul_right_comm, ← eps_mul, inv_mul_cancel, eps_one, one_mul]

theorem exists_open_normal {K : TotallyRealSubfield} {S : Set (GG K)} (h : S ∈ 𝓝 1) :
    ∃ N : Subgroup (GG K), N.Normal ∧ IsOpen (N : Set (GG K)) ∧ (N : Set (GG K)) ⊆ S := by
  obtain ⟨T, hT, hs⟩ := (mem_nhds_subtype _ _ _).1 h
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Om T).1 hT
  obtain ⟨E', a, b, c⟩ := CharactersWithLocalConditions.exists_normal E
  exact ⟨(CharactersWithLocalConditions.Gal E').subgroupOf _, ⟨fun x hx g => c g x hx⟩,
    (CharactersWithLocalConditions.isOpen_Gal E').preimage continuous_subtype_val,
    fun x hx => hs (hsub (CharactersWithLocalConditions.Gal_anti b hx))⟩

theorem not_scalar {W : SymmetricPowerDeduction.AutomorphicData} (gf : GalFacts W) {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {r : MatrixGaloisRep ι K} (v : TotallyRealFieldInfinitePlace K)
    (hc : r.IsContinuousRep) (ht : W.IsHT r) (hn : (W.HT r v).Nodup) (h2 : 2 ≤ r.n) (U : Subgroup (GG K))
    (hU : IsOpen (U : Set (GG K))) : ¬ ∀ u ∈ U, ∃ c : ι.k, ∀ w, r.ρ u *ᵥ w = c • w := by
  intro h
  obtain ⟨g, g', ⟨A, B, a, hAB, ha, hg⟩, -, z⟩ := gf.sen r r v hc hc ht ht
  have hs : ∀ u ∈ U, ∃ c : ι.k, r.ρ u = c • 1 := fun u hu => by
    obtain ⟨c, hc⟩ := h u hu
    exact ⟨c, Matrix.toLin'.injective (LinearMap.ext fun w => by simpa using hc w)⟩
  let i₀ : Fin r.n := ⟨0, by omega⟩
  let i₁ : Fin r.n := ⟨1, by omega⟩
  have e : g = g i₀ i₀ • 1 := by
    ext i j
    have := z U hU (MvPolynomial.X (.inl (i, j)) -
      MvPolynomial.C ((1 : Matrix _ _ ι.k) i j) * MvPolynomial.X (.inl (i₀, i₀))) fun u hu => by
        obtain ⟨c, hc⟩ := hs u hu
        simp [hc, mul_comm]
    simpa [sub_eq_zero, mul_comm] using this
  have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
  have d : Matrix.diagonal (fun i => (ι.l : ι.k) ^ a i) = g i₀ i₀ • 1 := by
    have : B * g * A = g i₀ i₀ • 1 := by
      conv_lhs => rw [e]
      simp [hBA]
    rw [← this, hg]
    calc _ = (B * A) * Matrix.diagonal (fun i => (ι.l : ι.k) ^ a i) * (B * A) := by simp [hBA]
      _ = _ := by simp only [Matrix.mul_assoc]
  have d0 := congrFun (congrFun d i₀) i₀
  have d1 := congrFun (congrFun d i₁) i₁
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq] at d0 d1
  have d2 : ((ι.l : ℚ) ^ a i₀) = (ι.l : ℚ) ^ a i₁ := by
    refine Rat.cast_injective (α := ι.k) ?_
    simpa using d0.trans d1.symm
  have hl : (1 : ℚ) < ι.l := by exact_mod_cast ι.pr.out.one_lt
  have d3 := zpow_right_injective₀ (by linarith) hl.ne' d2
  rw [← ha] at hn
  have := Multiset.inj_on_of_nodup_map hn i₀ (by simp) i₁ (by simp) d3
  simp [i₀, i₁] at this

theorem galoisComparisonOfSerre_holds : AuxiliaryPropertyOfSerre := by
  intro W gf hS K τ ι hm ho ra sd hi U hU
  obtain ⟨-, -, l⟩ := gf.auxiliaryCompatibilityDatum τ ho ra sd
  obtain ⟨hn, hc, -, ht, hw, -⟩ := l ι
  generalize W.gal ι τ = r at *
  obtain ⟨v₀⟩ : Nonempty (TotallyRealFieldInfinitePlace K) := inferInstance
  have nd : (W.HT r v₀).Nodup := by
    obtain ⟨M, hM, e⟩ := ra v₀
    rwa [Multiset.map_injective Int.cast_injective ((hw v₀).trans e)]
  have hno := not_scalar gf v₀ hc ht nd (hn ▸ hm.two_le)
  rw [← hn] at hm ho
  let ρ : Representation ι.k (GG K) (Fin r.n → ι.k) :=
    (Matrix.toLinAlgEquiv' (R := ι.k) (n := Fin r.n)).toMonoidHom.comp r.ρ
  have hρ : ∀ g v, ρ g v = r.ρ g *ᵥ v := fun g v => by simp [ρ]
  have hirr : ρ.IsIrreducible := (LiftingRingComputation.irr_iff ρ).2
    ⟨⟨1, fun e => one_ne_zero (congrFun e ⟨0, hi.1⟩)⟩, fun V hV => hi.2 V fun g w hw =>
      hρ g w ▸ hV g w hw⟩
  have hV : finrank ι.k (Fin r.n → ι.k) = r.n := by simp
  obtain ⟨N, hN, oN, hNU⟩ := exists_open_normal (hU.mem_nhds U.one_mem)
  rcases LiftingRingComputation.cliff_line N hm hV hirr with h | ⟨v, hv, he⟩
  · exact fun V hV => ((LiftingRingComputation.irr_iff _).1 h).2 V fun g w hw =>
      (hρ g w).symm ▸ hV g (hNU g.2) w hw
  exfalso
  rcases LiftingRingComputation.cliff_eig N hm hV hirr hv he with h | ⟨H, χ, h1, h2, h3, -⟩
  · exact hno N oN (by simpa only [hρ] using h)
  have hop : IsOpen (H : Set (GG K)) := Subgroup.isOpen_mono h1 oN
  have := K.fd
  have hop' : IsOpen ((H.map (GG K).subtype : Subgroup CharactersWithLocalConditions.G) : Set CharactersWithLocalConditions.G) :=
    (CharactersWithLocalConditions.isOpen_Gal K.K).isOpenMap_subtype_val _ hop
  obtain ⟨M, hMH⟩ : ∃ M : IntermediateField ℚ Om, M.fixingSubgroup = H.map (GG K).subtype :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ hop'⟩⟩
  have hM : FiniteDimensional ℚ M := (InfiniteGalois.isOpen_iff_finite M).1 (hMH ▸ hop')
  have hle : M.fixingSubgroup ≤ GG K := hMH ▸ Subgroup.map_subtype_le H
  have hKM : K.K ≤ M := fun x hx => CharactersWithLocalConditions.mem_of_fixed fun g hg => CharactersWithLocalConditions.mem_Gal.1 (hle hg) x hx
  have mem : ∀ s : GG K, s.1 ∈ M.fixingSubgroup ↔ s ∈ H := fun s => by
    rw [hMH]; exact Subgroup.mem_map_iff_mem Subtype.val_injective
  have hcm : ∀ (M₀ : Subfield M) [CharZero M₀], ¬ NumberField.IsCMField M₀ := by
    intro M₀ _
    let _ : Algebra K.K M := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
    have : IsScalarTower ℚ K.K M := IsScalarTower.of_algebraMap_eq fun x => by simp
    have : FiniteDimensional K.K M := Module.Finite.of_restrictScalars_finite ℚ _ _
    have := K.tr
    refine LiftingRingComputation.no_cm K.K M ?_ M₀
    have a := finrank_mul_finrank ℚ K.K M
    rw [IntermediateField.finrank_eq_fixingSubgroup_index _ M, hMH, Subgroup.index_map_subtype, h2,
      ← IntermediateField.finrank_eq_fixingSubgroup_index _ K.K, mul_comm] at a
    rwa [Nat.eq_of_mul_eq_mul_right finrank_pos a]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi
  let f : GG K → ι.k := fun s => (r.ρ s *ᵥ v) i / v i
  have hf : Continuous f := by
    simp only [f, div_eq_mul_inv]
    exact ((continuous_apply i).comp (Continuous.matrix_mulVec hc continuous_const)).mul
      continuous_const
  have hfχ : ∀ s : H, f s = χ s := fun s => by simp [f, ← hρ, h3, hi]
  let j : M.fixingSubgroup →* H :=
    (Subgroup.inclusion hle).codRestrict H fun s => (mem _).1 s.2
  obtain ⟨k, n, hn0, hk⟩ := hS ι K r M hKM (χ.comp j) v hc ht hM hcm
    (by
      simp only [MonoidHom.comp_apply, ← hfχ]
      exact hf.comp (Continuous.subtype_mk continuous_subtype_val _)) hv
    fun s => (hρ _ _).symm.trans (h3 (j s))
  let f' : GG K → ι.k := fun s => f s * AutomorphyLiftingStatement.eps ι.l s ^ (-k)
  have hf' : Continuous f' := hf.mul (((eps_cont ι.l).comp continuous_subtype_val).zpow₀ _
    fun s => Or.inl (AutomorphyLiftingStatement.eps_ne _))
  have hpow : ∀ s : H, f' s ^ n = 1 := fun s => by
    have := hk ⟨s.1.1, (mem _).2 s.2⟩
    simp only [f', hfχ]
    exact this
  have hfin : {c : ι.k | c ^ n = 1 ∧ c ≠ 1}.Finite := by
    classical
    refine (Polynomial.nthRoots n (1 : ι.k)).toFinset.finite_toSet.subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hn0] using hc.1
  have hnb : (H : Set _) ∩ f' ⁻¹' {c : ι.k | c ^ n = 1 ∧ c ≠ 1}ᶜ ∈ 𝓝 1 := by
    refine (hop.inter (hfin.isClosed.isOpen_compl.preimage hf')).mem_nhds ⟨one_mem _, ?_⟩
    simp [f', f, hi, eps_one]
  obtain ⟨E, hEn, hE, hsub⟩ := exists_open_normal hnb
  have heE : ∀ s ∈ E, ρ s v = (fun s : GG K => AutomorphyLiftingStatement.eps ι.l s ^ k) s • v := by
    intro s hs
    obtain ⟨h4, h5⟩ := hsub hs
    have h6 : f' s = 1 := by
      by_contra h
      exact h5 ⟨hpow ⟨s, h4⟩, h⟩
    have h7 : f s = AutomorphyLiftingStatement.eps ι.l s ^ k := by
      simp only [f', zpow_neg] at h6
      exact (mul_inv_eq_one₀ (zpow_ne_zero _ (AutomorphyLiftingStatement.eps_ne _))).1 h6
    exact (h3 ⟨s, h4⟩).trans (by rw [← hfχ, h7])
  refine hno E hE fun s hs => ⟨AutomorphyLiftingStatement.eps ι.l s ^ k, fun w => ?_⟩
  have := LiftingRingComputation.span_tr hirr hv (Module.End.eigenspace (ρ s) (AutomorphyLiftingStatement.eps ι.l s ^ k)) fun g => by
    rw [Module.End.mem_eigenspace_iff, LiftingRingComputation.eig_tr heE g ⟨s, hs⟩]
    simp [eps_conj]
  rw [← hρ]
  exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)

end GaloisComparison
