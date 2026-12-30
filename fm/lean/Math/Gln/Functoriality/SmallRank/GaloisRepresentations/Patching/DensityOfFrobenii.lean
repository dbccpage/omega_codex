import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.HarrisTrick
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.StatementComparison
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.LocalComponents
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
section

open scoped Matrix Classical NumberField Topology
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems WeilDeligneTheory

noncomputable section
namespace RankTwoModularityLifting
namespace NonsplitFrobeniusTraces

theorem closed_of {X : Type} [TopologicalSpace X] {k : Fld} (hk : IsOpen (Gal k : Set G)) {d : G → X}
    (hd : ContinuousOn d (Gal k)) {C : Set X} (hC : IsClosed C) : IsClosed {g | g ∈ Gal k → d g ∈ C} := by
  have e : {g | g ∈ Gal k → d g ∈ C} = ((Gal k : Set G) ∩ d ⁻¹' Cᶜ)ᶜ := by
    ext g; simp [imp_iff_not_or]
  rw [e, isClosed_compl_iff]
  exact hd.isOpen_inter_preimage hk hC.isOpen_compl

theorem open_Gal {k : Fld} (hk : FiniteDimensional ℚ k) : IsOpen (Gal k : Set G) :=
  IntermediateField.fixingSubgroup_isOpen k

theorem closed_res {k : Fld} (hk : FiniteDimensional ℚ k) {l : ℕ} [Fact l.Prime] {d : G → Ql l}
    (hd : ContinuousOn d (Gal k)) : IsClosed {g | g ∈ Gal k → d g ∈ Metric.ball (0 : Ql l) 1} :=
  closed_of (open_Gal hk) hd (IsUltrametricDist.isClosed_ball _ _)

theorem cont_tr {k : Fld} {a l : ℕ} [Fact l.Prime] {r : Rep a (Ol l)} (hr : IsRep (Gal k) r) :
    ContinuousOn (fun g => (gen r g).val.trace) (Gal k) :=
  continuous_id.matrix_trace.comp_continuousOn hr.2

theorem red_tr_eq {a l : ℕ} [Fact l.Prime] (r s : Rep a (Ol l)) (g : G) :
    (red r g).val.trace = (red s g).val.trace ↔
      (gen r g).val.trace - (gen s g).val.trace ∈ Metric.ball (0 : Ql l) 1 := by
  rw [ReducedTraces.trace_red, ReducedTraces.trace_red, ReducedTraces.res_eq_iff, Metric.mem_ball, dist_zero_right,
    ReducedTraces.trace_gen, ReducedTraces.trace_gen]

theorem denseF {F L : Fld} (hCM : PolarisedDeformation.CM F L) (B : Finset ℕ) {Z : Set G} (hZ : IsClosed Z)
    (h : ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B P → ¬ loc F P ≤ Gal L → IsFrob F P φ → φ⁻¹ ∈ Z) :
    ∀ g ∈ Gal F, g ∉ Gal L → g ∈ Z := by
  intro g hg hgL
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have fdL : FiniteDimensional ℚ L := hCM.fd
  by_contra ne
  have o : Zᶜ ∈ 𝓝 g := hZ.isOpen_compl.mem_nhds ne
  have c : ContinuousAt (fun x : G => x * g) 1 := by fun_prop
  obtain ⟨N, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (c.tendsto (by rwa [one_mul]))
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' (fd_sup fdL hN)
  obtain ⟨P, p1, p2, -, φ, p4, p5⟩ := hc F M c1 (c3.over (hCM.le.trans (le_sup_left.trans c2))) g⁻¹
    (inv_mem hg) (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  have : P.IsMaximal := p1
  have : FiniteDimensional ℚ F := hCM.tr.1
  have : NumberField F := nf F
  have hML : Gal M ≤ Gal L := Gal_anti (le_sup_left.trans c2)
  have hMN : Gal M ≤ Gal N := Gal_anti (le_sup_right.trans c2)
  have φL : φ ∉ Gal L := fun hφ => hgL (by
    have := mul_mem hφ (hML p5)
    simpa using inv_mem this)
  have hZφ := h P φ p1 (fun p hp hpr => p2 p (Finset.mem_filter.2 ⟨hp, hpr⟩))
    (fun hle => φL (hle ⟨BaseChangeAndInduction.Ch.frob_dec p4, p4.1⟩)) p4
  have := hs (hMN p5)
  simp only [Set.mem_preimage, inv_mul_cancel_right] at this
  exact this hZφ

theorem exists_conj_F {F L : Fld} (hCM : PolarisedDeformation.CM F L) : ∃ c ∈ Gal F, c ∉ Gal L := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨c, hc⟩ := PolarisedDeformation.mh1.exists_conj_of φ
  refine ⟨c, mem_Gal.2 fun x hx => φ.injective ?_, hCM.cx c ⟨φ, hc⟩⟩
  have := hCM.tr.2
  have := hCM.tr.1
  rw [hc]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal
    (φ.comp F.val.toRingHom)) ⟨x, hx⟩
end NonsplitFrobeniusTraces

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace RankTwoModularityLifting
namespace NonsplitFrobeniusTraces
variable {k : Type} [Field k]

theorem comm2 (N M : Matrix (Fin 2) (Fin 2) k) (h1 : N.trace = 0) (h2 : (N * M).trace = 0) :
    M * N = N * (M.trace • 1 - M) := by
  rw [Matrix.trace_fin_two] at h1
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.one_apply]
  · linear_combination h2 - M 1 1 * h1
  · linear_combination M 0 1 * h1
  · linear_combination M 1 0 * h1
  · linear_combination h2 - M 0 0 * h1

theorem sq2 (N : Matrix (Fin 2) (Fin 2) k) (h1 : N.trace = 0) (h2 : N.det = 0) : N * N = 0 := by
  rw [Matrix.trace_fin_two] at h1
  rw [Matrix.det_fin_two] at h2
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination N 0 0 * h1 - h2
  · linear_combination N 0 1 * h1
  · linear_combination N 1 0 * h1
  · linear_combination N 1 1 * h1 - h2

theorem notIrr {H : Subgroup G} {ρ : Rep 2 k} (N : Matrix (Fin 2) (Fin 2) k) (hN : N ≠ 0)
    (h1 : N.trace = 0) (h2 : N.det = 0) (h : ∀ g ∈ H, (N * (ρ g).val).trace = 0) : ¬ Irr H ρ := by
  intro hI
  have hz : ∀ v, N *ᵥ (N *ᵥ v) = 0 := fun v => by rw [Matrix.mulVec_mulVec, sq2 N h1 h2, Matrix.zero_mulVec]
  obtain ⟨v0, hv0⟩ : ∃ v, N *ᵥ v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hN (Matrix.toLin'.injective (LinearMap.ext fun v => by simp [Matrix.toLin'_apply, hc v]))
  have hinv : ∀ g ∈ H, ∀ v ∈ LinearMap.range (Matrix.mulVecLin N), (ρ g).val *ᵥ v ∈
      LinearMap.range (Matrix.mulVecLin N) := by
    rintro g hg _ ⟨w, rfl⟩
    refine ⟨(ρ g).val.trace • w - (ρ g).val *ᵥ w, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, comm2 N _ h1 (h g hg),
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rcases hI _ hinv with hb | ht
  · exact hv0 ((Submodule.eq_bot_iff _).1 hb _ ⟨v0, rfl⟩)
  · obtain ⟨w, hw⟩ : v0 ∈ LinearMap.range (Matrix.mulVecLin N) := ht ▸ Submodule.mem_top
    exact hv0 (by rw [← hw, Matrix.mulVecLin_apply, hz])

theorem inv_val {H : Subgroup G} {ρ : Rep 2 k} (hH : IsHom H ρ) {g : G} (hg : g ∈ H) (hd : (ρ g).val.det = 1) :
    (ρ g⁻¹).val = (ρ g).val.adjugate := by
  have e1 : ρ 1 = 1 := by
    have := hH 1 H.one_mem 1 H.one_mem
    rw [one_mul] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have e2 : ρ g⁻¹ = (ρ g)⁻¹ := by
    have := hH g⁻¹ (H.inv_mem hg) g hg
    rw [inv_mul_cancel, e1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [e2, Matrix.coe_units_inv, Matrix.inv_def, hd, Ring.inverse_one, one_smul]

theorem adj_tr (A B : Matrix (Fin 2) (Fin 2) k) :
    (A.adjugate * B).trace = A.trace * B.trace - (A * B).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  simp
  ring

theorem alg {a t s : k} (h2 : (2 : k) ≠ 0) (ha : a ^ 2 = 4) (hb : (2 * s * t - a) ^ 2 = 4) (ht : t ^ 2 = 4)
    (hs : s ^ 2 = 1) : a - s * t = 0 := by
  have key : (2 : k) ^ 4 * (a - s * t) = 0 := by
    linear_combination a * hb - (a - 4 * s * t) * ha - 4 * a * s ^ 2 * ht - 16 * a * hs
  exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ h2)

theorem sl2 {H : Subgroup G} {ρ : Rep 2 k} (h2 : (2 : k) ≠ 0) (hH : IsHom H ρ)
    (hd : ∀ g ∈ H, (ρ g).val.det = 1) (ht : ∀ g ∈ H, (ρ g).val.trace ^ 2 = 4) : ¬ Irr H ρ := by
  by_cases hs : ∃ g ∈ H, (ρ g).val - ((ρ g).val.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) k) ≠ 0
  · obtain ⟨g, hg, hN⟩ := hs
    obtain ⟨s, hsd⟩ : ∃ s, s = (ρ g).val.trace / 2 := ⟨_, rfl⟩
    rw [← hsd] at hN
    have hts : (ρ g).val.trace = 2 * s := by rw [hsd]; field_simp
    have hs2 : s ^ 2 = 1 := by
      have h4 : (2 : k) ^ 2 * (s ^ 2 - 1) = 0 := by
        have := ht g hg
        rw [hts] at this
        linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ h2))
    have hd1 := hd g hg
    have ht1 := hts
    rw [Matrix.det_fin_two] at hd1
    rw [Matrix.trace_fin_two] at ht1
    refine notIrr _ hN ?_ ?_ fun h hh => ?_
    · simp [Matrix.trace_fin_two]
      linear_combination ht1
    · simp [Matrix.det_fin_two]
      linear_combination hd1 - s * ht1 - hs2
    · have e1 := hH g hg h hh
      have e2 := hH g⁻¹ (H.inv_mem hg) h hh
      have a1 := ht _ (H.mul_mem hg hh)
      have a2 := ht _ (H.mul_mem (H.inv_mem hg) hh)
      rw [e1, Units.val_mul] at a1
      rw [e2, Units.val_mul, inv_val hH hg (hd g hg), adj_tr, hts] at a2
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.one_mul, smul_eq_mul]
      exact alg h2 a1 a2 (ht h hh) hs2
  · push Not at hs
    refine notIrr !![0, 1; 0, 0] (fun h => ?_) (by simp [Matrix.trace_fin_two])
      (by simp [Matrix.det_fin_two]) fun g hg => ?_
    · simpa using congrFun (congrFun h 0) 1
    · rw [sub_eq_zero.1 (hs g hg)]
      simp [Matrix.trace_fin_two]
end NonsplitFrobeniusTraces
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace NonsplitFrobeniusTraces
variable {l : ℕ} [Fact l.Prime]

theorem hom_red {m : ℕ} {H : Subgroup G} {R : Rep m (Ol l)} (hR : IsHom H R) : IsHom H (red R) :=
  fun a ha b hb => by
    show Matrix.GeneralLinearGroup.map _ (R (a * b)) = _
    rw [hR a ha b hb, map_mul]
    rfl

theorem det_gen {m : ℕ} (r : Rep m (Ol l)) (g : G) : (gen r g).val.det = ((r g).val.det : Ql l) :=
  (RingHom.map_det (algebraMap (Ol l) (Ql l)) (r g).val).symm

theorem det_red {m : ℕ} (r : Rep m (Ol l)) (g : G) :
    (red r g).val.det = IsLocalRing.residue (Ol l) (r g).val.det :=
  (RingHom.map_det (IsLocalRing.residue (Ol l)) (r g).val).symm

theorem tr0 {m : ℕ} (r : Rep m (Ol l)) (g : G) :
    (red r g).val.trace = 0 ↔ (gen r g).val.trace ∈ Metric.ball (0 : Ql l) 1 := by
  have := ReducedTraces.res_eq_iff (r g).val.trace 0
  rw [map_zero] at this
  rw [ReducedTraces.trace_red, this, Metric.mem_ball, dist_zero_right, ReducedTraces.trace_gen]
  simp

theorem on_H (R : Rep 2 (Ol l)) {g : G} (hg : g ∈ Gal (cyc l)) (hd : eps l g * (gen R g).val.det = 1)
    (ht : (eps l g * (gen R g).val.trace) ^ 2 = (1 + eps l g) ^ 2) :
    (red R g).val.det = 1 ∧ (red R g).val.trace ^ 2 = 4 := by
  obtain ⟨e, he, he'⟩ := eps_res (l := l) g
  have e1 : IsLocalRing.residue (Ol l) e = 1 := by rw [he', modCyclotomicCharacter_one hg]; simp
  rw [← he, det_gen] at hd
  rw [← he, ReducedTraces.trace_gen] at ht
  have d1 : e * (R g).val.det = 1 := Subtype.ext hd
  have t1 : (e * (R g).val.trace) ^ 2 = (1 + e) ^ 2 := Subtype.ext ht
  have d2 := congrArg (IsLocalRing.residue (Ol l)) d1
  have t2 := congrArg (IsLocalRing.residue (Ol l)) t1
  simp only [map_mul, map_pow, map_add, map_one, e1, one_mul] at d2 t2
  rw [det_red, ReducedTraces.trace_red]
  exact ⟨d2, by rw [t2]; norm_num⟩

theorem two_ne (hl : l ≠ 2) : (2 : kl l) ≠ 0 := fun h => by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h2 : ((2 : ℕ) : kl l) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (kl l) l] at h2
  exact hl ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h2)

theorem sqL {F L : Fld} [NumberField L] {R : Rep 2 (Ol l)} {B : Finset ℕ} (hCM : PolarisedDeformation.CM F L) (hR : IsRep (Gal F) R)
    (hA : ∀ (w : TameTaylorWilesSystems.Pl L) P φ, Gd F ∅ w → Ov w P → Off B P → IsFrob L P φ →
      (gen R φ⁻¹).val.trace ^ 2 = ((GaloisComparison.qq L P : Ql l) + 1) ^ 2) (g : G) (hg : g ∈ Gal L) :
    (eps l g * (gen R g).val.trace) ^ 2 = (1 + eps l g) ^ 2 := by
  have fdL : FiniteDimensional ℚ L := hCM.fd
  have hd : ContinuousOn (fun g => (eps l g * (gen R g).val.trace) ^ 2 - (1 + eps l g) ^ 2) (Gal L) := by
    have he := (LocalLiftingRing.B.eps_cont (l := l)).continuousOn (s := (Gal L : Set G))
    have ht := (cont_tr hR).mono (SetLike.coe_subset_coe.2 (Gal_anti hCM.le))
    exact ((he.mul ht).pow 2).sub ((continuousOn_const.add he).pow 2)
  have := TaylorWilesLevels.splitDense F L ∅ (insert l B) _ hCM (closed_of (open_Gal fdL) hd (isClosed_singleton (x := (0 : Ql l))))
    (fun w P φ hw hP hB hφ _ => by
      have hlP : (l : Zb) ∉ P := hB l (Finset.mem_insert_self _ _) Fact.out
      have ht := hA w P φ hw hP (fun p hp hpr => hB p (Finset.mem_insert_of_mem hp) hpr) hφ
      have hq : eps l φ⁻¹ * (GaloisComparison.qq L P : Ql l) = 1 := by
        rw [← LocalLiftingRing.B.eps_frob hP.1 hlP hφ, ← LocalLiftingRing.B.eps_mul, inv_mul_cancel]
        exact LocalLiftingRing.B.eps_one
      show _ - _ = (0 : Ql l)
      linear_combination (eps l φ⁻¹) ^ 2 * ht +
        (eps l φ⁻¹ * (GaloisComparison.qq L P : Ql l) + 2 * eps l φ⁻¹ + 1) * hq) hg hg
  exact sub_eq_zero.1 this
end NonsplitFrobeniusTraces

end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
theorem pick : T.Pick := by
  intro a l _ K _ ι 𝒰 r S b χ hA
  refine ⟨fun w hw => NonsplitFrobeniusTraces.sph 𝒰 hA hw, fun hG hl Φ hΦ h0 => ?_⟩
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (𝒰.span S b χ hA hΦ)
  have eig : ∀ y w P ϖ φ, Fr S w → Ov w P → (l : Zb) ∉ P → Unif ϖ → IsFrob K P φ →
      hkR (tr 𝒰.D w) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) (f y) = ι (gen (r y) φ⁻¹).val.trace • f y := by
    intro y w P ϖ φ hw hP hlP hϖ hφ
    by_cases hy : f y = 0
    · simp [hy]
    have hI := NonsplitFrobeniusTraces.sph 𝒰 hA hw (hf y).2
    have hL : 𝒰.OccursAtTameParahoricLevel l y := ⟨S, b, χ, hA, hl, (Submodule.ne_bot_iff _).2 ⟨f y, hf y, hy⟩⟩
    exact (hG.sph y w P hL hw.1 hP hlP ((Submodule.ne_bot_iff _).2 ⟨f y, ⟨(hf y).1, hI⟩, hy⟩)).2
      ϖ φ hϖ hφ _ ⟨(hf y).1, hI⟩
  by_contra hno
  push Not at hno
  apply h0
  rw [← hsum]
  refine NonsplitFrobeniusTraces.kill f.support (fun y => f y) fun x _ hx => ?_
  obtain ⟨w, P, φ, t, hw, hP, hlP, hφ, hT, hne⟩ := hno x ((Submodule.ne_bot_iff _).2 ⟨f x, hf x, hx⟩)
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w
  have eΦ : ∑ y ∈ f.support, f y = Φ := hsum
  refine ⟨hkR (tr 𝒰.D w) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) - ι (gen (r x) φ⁻¹).val.trace • 1,
    t - ι (gen (r x) φ⁻¹).val.trace, sub_ne_zero.2 (Ne.symm hne), ?_, ?_, fun y _ =>
    ⟨ι (gen (r y) φ⁻¹).val.trace - ι (gen (r x) φ⁻¹).val.trace, ?_⟩⟩
  · rw [eΦ, LinearMap.sub_apply, hT ϖ hϖ, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
  · rw [LinearMap.sub_apply, eig x w P ϖ φ hw hP hlP hϖ hφ, LinearMap.smul_apply, Module.End.one_apply, sub_self]
  · rw [LinearMap.sub_apply, eig y w P ϖ φ hw hP hlP hϖ hφ, LinearMap.smul_apply, Module.End.one_apply, ← sub_smul]

theorem cgOf : T.CgOf := by
  intro a l _ F L _ r s B hCM hr hs h g hg
  have fdL : FiniteDimensional ℚ L := hCM.fd
  refine (NonsplitFrobeniusTraces.red_tr_eq r s g).2 (TaylorWilesLevels.splitDense F L ∅ B _ hCM
    (NonsplitFrobeniusTraces.closed_res fdL ((NonsplitFrobeniusTraces.cont_tr hr).sub (NonsplitFrobeniusTraces.cont_tr hs)))
    (fun w P φ hw hP hB hφ _ => (NonsplitFrobeniusTraces.red_tr_eq r s _).1 (h w P φ hw hP hB hφ)) hg hg)

theorem notE : T.BigNotEisensteinNotInduced := by
  intro l _ F L _ _ R B hCM hl hR hdet hI
  have hHF : Gal L ⊓ Gal (cyc l) ≤ Gal F := inf_le_left.trans (Gal_anti hCM.le)
  have hhom : IsHom (Gal L ⊓ Gal (cyc l)) (red R) :=
    NonsplitFrobeniusTraces.hom_red fun a ha b hb => hR.1 a (hHF ha) b (hHF hb)
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · have hh := fun g (hg : g ∈ Gal L ⊓ Gal (cyc l)) =>
      NonsplitFrobeniusTraces.on_H R hg.2 (hdet g (hHF hg)) (NonsplitFrobeniusTraces.sqL hCM hR hA g hg.1)
    exact NonsplitFrobeniusTraces.sl2 (NonsplitFrobeniusTraces.two_ne hl) hhom (fun g hg => (hh g hg).1) (fun g hg => (hh g hg).2) hI
  · have fdF : FiniteDimensional ℚ F := hCM.tr.1
    have hZ := NonsplitFrobeniusTraces.denseF hCM B (NonsplitFrobeniusTraces.closed_res fdF (NonsplitFrobeniusTraces.cont_tr hR))
      fun P φ hP hO hn hφ _ => (NonsplitFrobeniusTraces.tr0 R _).1 (hB P φ hP hO hn hφ)
    obtain ⟨s, hs, hsL⟩ := NonsplitFrobeniusTraces.exists_conj_F hCM
    have hall : ∀ X : Matrix (Fin 2) (Fin 2) (kl l), ((red R s).val * X).trace = 0 := by
      intro X
      have hX : X ∈ Submodule.span (kl l) ((fun g => (red R g).val) '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) :=
        (burnside (by norm_num) hhom hI) ▸ Submodule.mem_top
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, hh, rfl⟩ := hx
        have e := NonsplitFrobeniusTraces.hom_red hR.1 s hs h (hHF hh)
        have h0 := (NonsplitFrobeniusTraces.tr0 R _).2 (hZ (s * h) (mul_mem hs (hHF hh)) (fun hm => hsL (by
          simpa using mul_mem hm (inv_mem hh.1))) (mul_mem hs (hHF hh)))
        rw [e, Units.val_mul] at h0
        exact h0
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
      | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
    exact Units.ne_zero (red R s) (Matrix.ext fun i j => by
      simpa [Matrix.trace_mul_single] using hall (Matrix.single j i 1))
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace LocalEmbeddingTranslation
variable {K : Fld} [NumberField K]

def eu (v : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) : (FiniteAdeles₄ K)ˣ := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v z).2

theorem component_local_idele_eq_dite (v w : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) :
    AutomorphicRepresentationsGL.ev w (eu v z).val = if h : w = v then h ▸ z.val else 1 := by
  by_cases h : w = v
  · subst h; simp [eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
  · rw [dif_neg h]; simp [eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h]

theorem component_local_idele_inv_eq_dite (v w : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) :
    AutomorphicRepresentationsGL.ev w (eu v z)⁻¹.val = if h : w = v then h ▸ (z⁻¹).val else 1 := by
  by_cases h : w = v
  · subst h; simp [eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
  · rw [dif_neg h]; simp [eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h]

theorem jf_scalar (v : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) :
    localToFiniteAdelicGL2 v (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = sc (eu v z) := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  by_cases h : w = v
  · subst h; by_cases hab : a = b
    · subst hab; simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
    · simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self, hab]
  · by_cases hab : a = b
    · subst hab; simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h]
    · simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h, hab]

theorem sc_par (v : TameTaylorWilesSystems.Pl K) (b : Fin 2 → ℕ) (u : (TameTaylorWilesSystems.Fv v)ˣ) (h1 : Valued.v u.val ≤ 1)
    (h2 : Valued.v (u⁻¹).val ≤ 1) : Matrix.GeneralLinearGroup.scalar (Fin 2) u ∈ Par v b := by
  have hv : ∀ (w : (TameTaylorWilesSystems.Fv v)ˣ) i j, (Matrix.GeneralLinearGroup.scalar (Fin 2) w).val i j =
      if i = j then w.val else 0 := fun w i j => by by_cases h : i = j <;> simp [h]
  refine ((TameTaylorWilesSystems.finIdx K v 2 b b 1).2.1 _).2 ⟨fun i j => ?_, fun i j hb => ?_⟩
  · rw [(map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) u).symm, hv, hv]
    split_ifs
    exacts [⟨h1, h2⟩, by simp]
  · have h : i ≠ j := fun e => by subst e; exact lt_irrefl _ hb
    rw [hv, if_neg h]; simp

theorem sc_mem (V : Set (TameTaylorWilesSystems.Pl K)) (t : (FiniteAdeles₄ K)ˣ)
    (ht : ∀ v, Valued.v (AutomorphicRepresentationsGL.ev v t.val) ≤ 1 ∧ Valued.v (AutomorphicRepresentationsGL.ev v t⁻¹.val) ≤ 1) : sc t ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) := by
  refine Subgroup.mem_iInf.2 fun v => ?_
  have e : SimpleTraceFormula.cp v (sc t) = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom t) :=
    Units.ext (by ext a b; by_cases h : a = b <;> simp [SimpleTraceFormula.cp, h])
  have hp : ∀ b, SimpleTraceFormula.cp v (sc t) ∈ Par v b := fun b => e ▸ sc_par v b _ (by simpa using (ht v).1)
    (by simpa using (ht v).2)
  refine Subgroup.mem_comap.2 ⟨?_, by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hp _⟩
  unfold IwahoriOrMaximalLevel; split_ifs <;> exact hp _

theorem cc_loc (v : TameTaylorWilesSystems.Pl K) (σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)) (ρ : AutomorphicComparison.Rp (TameTaylorWilesSystems.Gv v 2)) (hI : IsIsotypic₂ (localToFiniteAdelicGL2 v) σ ρ)
    (hc : ∀ z, ρ.π (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1) {f} (hf : f ∈ σ) (z : (TameTaylorWilesSystems.Fv v)ˣ)
    (x : FiniteAdelicGL2 K) : f (x * sc (eu v z)) = f x := by
  have key : σ ≤ LinearMap.eqLocus (jr v (Matrix.GeneralLinearGroup.scalar (Fin 2) z)) LinearMap.id :=
    hI.trans (Submodule.span_le.2 fun g ⟨j, _, hj, y, e⟩ => by
      subst e; show SymplecticTransfer.rt _ (j y) = j y; rw [← hj, hc]; rfl)
  have := congrFun (LinearMap.mem_eqLocus.1 (key hf)) x
  rwa [← jf_scalar]

theorem cc_triv (V : Set (TameTaylorWilesSystems.Pl K)) {f : FiniteAdelicGL2 K → ℂ} (hK : ∀ k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V), ∀ x, f (x * k) = f x)
    (hloc : ∀ v (z : (TameTaylorWilesSystems.Fv v)ˣ) x, f (x * sc (eu v z)) = f x) (t : (FiniteAdeles₄ K)ˣ) (x : FiniteAdelicGL2 K) :
    f (x * sc t) = f x := by
  have fin : {v : TameTaylorWilesSystems.Pl K | ¬ (Valued.v (AutomorphicRepresentationsGL.ev v t.val) ≤ 1 ∧ Valued.v (AutomorphicRepresentationsGL.ev v t⁻¹.val) ≤ 1)}.Finite :=
    (Filter.eventually_cofinite.1 (t.val.2.and (t⁻¹).val.2)).subset fun v hv h => hv
      ⟨(HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h.1,
        (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 h.2⟩
  suffices H : ∀ (S : Finset (TameTaylorWilesSystems.Pl K)) (t : (FiniteAdeles₄ K)ˣ), (∀ v ∉ S, Valued.v (AutomorphicRepresentationsGL.ev v t.val) ≤ 1 ∧
      Valued.v (AutomorphicRepresentationsGL.ev v t⁻¹.val) ≤ 1) → ∀ x, f (x * sc t) = f x from
    H fin.toFinset t (fun v hv => by simpa using hv) x
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun t ht x => hK _ (sc_mem V t fun v => ht v (Finset.notMem_empty v)) x
  | insert v S hv ih =>
    intro t ht x
    have e : t = (t * (eu v (Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom t))⁻¹) * eu v (Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom t) := by
      group
    rw [e, map_mul, ← mul_assoc, hloc, ih]
    intro w hw
    by_cases h : w = v
    · subst h
      have h0 : AutomorphicRepresentationsGL.ev w t.val ≠ 0 := (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom t).ne_zero
      simp [component_local_idele_eq_dite, h0]
    · have := ht w (by simp [h, hw])
      simpa [component_local_idele_inv_eq_dite, component_local_idele_eq_dite, h, mul_inv_rev] using this

end LocalEmbeddingTranslation
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace LocalEmbeddingTranslation
variable {K : Fld} [NumberField K]

def ri {H Γ : Type} [Group H] [Group Γ] (i : H →* Γ) : Representation ℂ H (Γ → ℂ) where
  toFun h := { toFun := SymplecticTransfer.rt (i h), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp [SymplecticTransfer.rt]
  map_mul' g h := by ext f x; exact congrArg f (by rw [map_mul, mul_assoc])

theorem jr_eq_ri_jf (v : TameTaylorWilesSystems.Pl K) : jr v = ri (localToFiniteAdelicGL2 v) := rfl

theorem loc_dec {Γ : Type} [Group Γ] (v : TameTaylorWilesSystems.Pl K) (i : TameTaylorWilesSystems.Gv v 2 →* Γ) (σ : Submodule ℂ (Γ → ℂ))
    (ρ : AutomorphicComparison.Rp (TameTaylorWilesSystems.Gv v 2)) (hρ : ρ.Good) (hI : IsIsotypic₂ i σ ρ) (J : Subgroup (TameTaylorWilesSystems.Gv v 2)) (hJ : J ≤ Kx v 2)
    (hJc : PrincipalCongruenceSubgroup₅ v 2 1 ≤ J) {f} (hf : f ∈ σ) (hfJ : ∀ k ∈ J, SymplecticTransfer.rt (i k) f = f) :
    ∃ (n : ℕ) (j : Fin n → (ρ.Y →ₗ[ℂ] (Γ → ℂ))) (y : Fin n → ρ.Y),
      (∀ m, (∀ y, j m y ∈ σ) ∧ ∀ g y, j m (ρ.π g y) = SymplecticTransfer.rt (i g) (j m y)) ∧
      (∀ m, ∀ k ∈ J, ρ.π k (y m) = y m) ∧ f = ∑ m, j m (y m) := by
  obtain ⟨n, φ, y, h1, h2, h3⟩ := TameTaylorWilesSystems.S1.loc_vec (RingEquiv.refl ℂ) ρ hρ (ri i) J hJ hJc 1 rfl
    (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) σ (hI.trans (Submodule.span_mono fun g ⟨j, a, b, c⟩ =>
      ⟨{ toFun := j, map_add' := j.map_add, map_smul' := j.map_smul }, a, b, c⟩)) hf
    (TameTaylorWilesSystems.S1.mem_Iso.2 fun u hu => by rw [Pi.one_apply, one_smul]; exact hfJ u hu)
  refine ⟨n, fun m => { toFun := φ m, map_add' := (φ m).map_add, map_smul' := (φ m).map_smulₛₗ }, y, h1,
    fun m k hk => ?_, h3⟩
  have := TameTaylorWilesSystems.S1.mem_Iso.1 (h2 m) k hk
  simpa using this

theorem spherical_hecke_eq_satake_sum_smul (hG : BaseChangeAndInduction.Glob) (π : Cusp K (Fin 2)) (v : TameTaylorWilesSystems.Pl K) (σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ))
    (hI : IsIsotypic₂ (localToFiniteAdelicGL2 v) σ (π.loc v)) (hs : (π.loc v).Sph) {f} (hf : f ∈ σ)
    (hfK : ∀ k ∈ Kx v 2, SymplecticTransfer.rt (localToFiniteAdelicGL2 v k) f = f) (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (hϖ : Unif ϖ) :
    hkR (jr v) (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.loc v)).sum) • f := by
  have hgood := (hG K 2 π v two_pos).1
  obtain ⟨y0, hy0, hy0K⟩ := hs
  have hIso : Iso (π.loc v).π (Kx v 2) 1 ≠ ⊥ := fun e => hy0 (by
    have : y0 ∈ Iso (π.loc v).π (Kx v 2) 1 := TameTaylorWilesSystems.S1.mem_Iso.2 fun k hk => by
      rw [Pi.one_apply, one_smul]; exact hy0K k (by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk)
    rw [e] at this; exact (Submodule.mem_bot _).1 this)
  obtain ⟨z, hz, hk⟩ := TameTaylorWilesSystems.sphT (WeilDeligneTheory.ptV K v) 2 (π.loc v) ϖ hgood hϖ two_pos hIso
  rw [← TameTaylorWilesSystems.S1.sat_sum hG K two_pos π v ⟨y0, hy0, hy0K⟩ z hz hϖ]
  obtain ⟨n, j, y, hj, hy, rfl⟩ := loc_dec v (localToFiniteAdelicGL2 v) σ _ hgood hI (Kx v 2) le_rfl TameTaylorWilesSystems.S1.principalCongruenceSubgroup_le_maximalCompact hf hfK
  set c : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) * ∑ i, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K v) (z i) ϖ : ℂ)
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := (TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS 2 1))).1
  have hk' : hkR (π.loc v).π (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) (y m) = c • y m :=
    hk (y m) (TameTaylorWilesSystems.S1.mem_Iso.2 fun k hk => by rw [Pi.one_apply, one_smul]; exact hy m k hk)
  rw [← map_smul, ← hk']
  exact (TameTaylorWilesSystems.S1.map_doubleCoset_hecke (RingEquiv.refl ℂ) (π.loc v).π (jr v)
    { toFun := j m, map_add' := (j m).map_add, map_smul' := (j m).map_smul } (hj m).2 _ _ 1 1
    (fun _ => rfl) _ _).symm

theorem hp2_coeff (hG : BaseChangeAndInduction.Glob) (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal)
    (hs : (π.loc (TotallyRealModularity.pl K P hP)).Sph) : -(TotallyRealModularity.hp2 π P hP).coeff 1 =
      (Ideal.absNorm (TotallyRealModularity.pl K P hP).asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) * (AutomorphicTensorProduct.sat (π.loc (TotallyRealModularity.pl K P hP))).sum := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsph2, -⟩ := hG K 2 π (TotallyRealModularity.pl K P hP) two_pos
  obtain ⟨⟨α, -, hα⟩, -⟩ := hsph2 hs
  have hq : GaloisComparison.qq K P = Ideal.absNorm (TotallyRealModularity.pl K P hP).asIdeal := TameTaylorWilesSystems.S1.residueCard_eq_absNorm₁₀ ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ P).2 ⟨hP, rfl⟩)
  have hc : (((√(GaloisComparison.qq K P) : ℝ) : ℂ)) = (Ideal.absNorm (TotallyRealModularity.pl K P hP).asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) := by
    rw [hq, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; norm_num
  set s := AutomorphicTensorProduct.sat (π.loc (TotallyRealModularity.pl K P hP))
  have hcard : (s.map fun a => ((√(GaloisComparison.qq K P) : ℝ) : ℂ) * a).card = 2 := by
    rw [Multiset.card_map, hα]; simp [AutomorphicRepresentationsGL.ms]
  have e := Polynomial.multiset_prod_X_sub_C_coeff_card_pred (s.map fun a => ((√(GaloisComparison.qq K P) : ℝ) : ℂ) * a)
    (by rw [hcard]; norm_num)
  rw [hcard, Multiset.map_map] at e
  simp only [Function.comp_def] at e
  have e2 : TotallyRealModularity.hp2 π P hP = (s.map fun a => X - C (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * a)).prod := rfl
  have e' : (s.map fun a => X - C (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * a)).prod.coeff 1 = _ := e
  rw [e2, e', neg_neg, Multiset.sum_map_mul_left, Multiset.map_id', hc]

end LocalEmbeddingTranslation
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false

noncomputable section
namespace RankTwoModularityLifting
namespace LocalEmbeddingTranslation
variable {K : Fld} [NumberField K]

theorem par_le (v : TameTaylorWilesSystems.Pl K) (b : Fin 2 → ℕ) : Par v b ≤ Kx v 2 := fun x hx =>
  ((TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) b 1).2.1 x).2
    ⟨(((TameTaylorWilesSystems.finIdx K v 2 b b 1).2.1 x).1 hx).1, fun _ _ h => absurd h (lt_irrefl _)⟩

theorem level_iwahoriOrMaximalLevel {V : Set (TameTaylorWilesSystems.Pl K)} (hV : V.Finite) : QuaternionJacquetLanglands.Lev (IwahoriOrMaximalLevel V) := by
  refine ⟨fun v => ⟨?_, ?_⟩, Filter.eventually_cofinite.2 (hV.subset fun v hv => ?_)⟩
  · unfold IwahoriOrMaximalLevel; split_ifs <;> exact TameTaylorWilesSystems.A2.par_open _
  · rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; unfold IwahoriOrMaximalLevel; split_ifs <;> exact par_le v _
  · by_contra h
    exact hv (by simp only [IwahoriOrMaximalLevel, if_neg h]; exact TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃)

theorem fixes_iwahoriOrMaximalLevel (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)) (hL : TotallyRealModularity.Lev U π) (v : TameTaylorWilesSystems.Pl K) :
    AutomorphicRepresentationsGL.Fixes (π.loc v) (IwahoriOrMaximalLevel (PlacesUnder K U) v) := by
  unfold IwahoriOrMaximalLevel; split_ifs with h
  · obtain ⟨P, hPU, hov⟩ := h
    obtain ⟨hP, hF⟩ := hL.2.2 P hPU
    rw [TameTaylorWilesSystems.S1.place_eq_of_over hov hP] at hF
    obtain ⟨y, y0, hy⟩ := hF
    exact ⟨y, y0, fun k hk => hy k (TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup hk)⟩
  · obtain ⟨P, hov⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ v
    obtain ⟨hP, hs⟩ := hL.2.1 P hov.1 fun hU => h ⟨P, hU, hov⟩
    rw [TameTaylorWilesSystems.S1.place_eq_of_over hov hP] at hs
    obtain ⟨y, y0, hy⟩ := hs
    exact ⟨y, y0, fun k hk => hy k (by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk)⟩

theorem pl_notMem_VU_of_notMem {U : Set (Ideal Zb)} (hU : ∀ P ∈ U, ∀ g ∈ Gal K, g • P ∈ U) {P : Ideal Zb}
    (hP : P.IsMaximal) (hPU : P ∉ U) : TotallyRealModularity.pl K P hP ∉ PlacesUnder K U := by
  rintro ⟨P', hP', ho⟩
  obtain ⟨s, hs, e⟩ := (TameTaylorWilesSystems.TaylorWilesLevels.galConj K).1 _ P' P ho ((TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_iff_exists _ P).2 ⟨hP, rfl⟩)
  exact hPU (e ▸ hU P' hP' s hs)

theorem component_jf_self (v : TameTaylorWilesSystems.Pl K) (k : TameTaylorWilesSystems.Gv v 2) : SimpleTraceFormula.cp v (localToFiniteAdelicGL2 v k) = k :=
  Units.ext (by ext a b; simp [SimpleTraceFormula.cp, QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_self])

theorem component_jf_of_ne {v w : TameTaylorWilesSystems.Pl K} (h : w ≠ v) (k : TameTaylorWilesSystems.Gv v 2) : SimpleTraceFormula.cp w (localToFiniteAdelicGL2 v k) = 1 :=
  Units.ext (by ext a b; simp [SimpleTraceFormula.cp, QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, AutomorphicRepresentationsGL.ev_update_ne h, Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w)])

theorem jf_mem_productLevelSubgroup_of_notMem {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} (hv : v ∉ V) {k : TameTaylorWilesSystems.Gv v 2} (hk : k ∈ Kx v 2) :
    localToFiniteAdelicGL2 v k ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) := by
  refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  by_cases h : w = v
  · subst h; rw [component_jf_self]
    exact Subgroup.mem_inf.2 ⟨by rw [IwahoriOrMaximalLevel, if_neg hv]; exact hk, by rw [← TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact hk⟩
  · rw [component_jf_of_ne h]; exact one_mem _

end LocalEmbeddingTranslation

theorem d1 : T.D1 := by
  intro hG hJI K _ Q U π hTR h1 hS hVf hU hL
  have : NumberField.IsTotallyReal K := hTR.2
  obtain ⟨σ, hσ, -, -, hloc⟩ := hJI K Q h1 π hL.1.1
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (hS.glob σ (fun v => π.loc v) (IwahoriOrMaximalLevel (PlacesUnder K U)) hσ hloc (LocalEmbeddingTranslation.level_iwahoriOrMaximalLevel hVf) (LocalEmbeddingTranslation.fixes_iwahoriOrMaximalLevel U π hL))
  obtain ⟨hfσ, hfK⟩ := Submodule.mem_inf.1 hf
  have hI : ∀ v, IsIsotypic₂ (localToFiniteAdelicGL2 v) σ (π.loc v) := fun v => hS.isotypic₂ σ v _ hσ (hloc v)
  have hc : ∀ (v : TameTaylorWilesSystems.Pl K) z, (π.loc v).π (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 := fun v z => by
    rw [(LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.2.2.2.1 _ hL.1.2 z, TotallyRealModularity.ModularityStatementComparison.hecke_one_loc_eq_one]; simp
  refine ⟨f, hf0, ⟨hfK, LocalEmbeddingTranslation.cc_triv _ hfK.2 fun v z x => LocalEmbeddingTranslation.cc_loc v σ _ (hI v) (hc v) hfσ z x⟩,
    fun P hP hPU ϖ hϖ => ?_⟩
  have hs : (π.loc (TotallyRealModularity.pl K P hP)).Sph := (hL.2.1 P hP hPU).2
  rw [LocalEmbeddingTranslation.hp2_coeff hG π P hP hs]
  exact LocalEmbeddingTranslation.spherical_hecke_eq_satake_sum_smul hG π _ σ (hI _) hs hfσ
    (fun k hk => funext fun x => hfK.2 _ (LocalEmbeddingTranslation.jf_mem_productLevelSubgroup_of_notMem (LocalEmbeddingTranslation.pl_notMem_VU_of_notMem hU hP hPU) hk) x) ϖ hϖ

end RankTwoModularityLifting
end
end
