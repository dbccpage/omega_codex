import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.ZeroOrOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneDimension.HalfDimension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.PreimageMarking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂ AbsoluteGrothendieck.CurveSurfaceGroup Module
open AbsoluteGrothendieck.L0 (chi HasHodgeTateHomology)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
theorem openSubgroupTypeWithCusps_holds : OpenSubgroupTypeWithCusps p := OpenSubgroupMarkedType.openSubgroupTypeWithCusps_of_singleRelation p (CuspClassBasis.alpha_main p) (BetaCaseModular.cuspidalFormNondegenerate_holds p) (RelatorNormalForm.a3_main p)
omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] hp in
theorem st_k {V : Subgroup F} (o : IsOpen (V : Set F)) {α β : Fin g → V} {y : Fin 1 → V} (h : MarkSys p α β y) {A : Type} [CommGroup A] (t : V →* A) (c : IsClosed (t.ker : Set V)) (u : V)
    (m : u.1 ∈ Cyc (y 0).1) : t u = 1 := (Subgroup.mem_map_iff_mem (K := t.ker) V.subtype_injective).1 (Subgroup.topologicalClosure_minimal _ (t := t.ker.map V.subtype) (Subgroup.zpowers_le.2 ⟨y 0, by
      simpa [CuspedSurfaceGroupWeights.rel] using (map_cuspedSurfaceRel t α β y).symm.trans ((congrArg t h.2.2.1).trans (map_one t)), rfl⟩) ((V.isClosed_of_isOpen o).isClosedEmbedding_subtypeVal.isClosedMap _ c) m)
theorem st_n (p2 : p ≠ 2) (P : ProP p F) (h : MarkSys p α β x) : ∃ N : Subgroup F, IsOpen (N : Set F) ∧ ∀ V ≤ N, IsOpen (V : Set F) → ∃ (g' m : ℕ) (α' β' : Fin g' → V) (y : Fin (m + 1 + 1) → V),
    MarkSys p α' β' y ∧ CuspsOf x V y := by
  classical
  let c : Fin n := ⟨0, h.1⟩
  have s : ∀ a : F, Subgroup.zpowers a ≤ Cyc a := fun _ => Subgroup.le_topologicalClosure _
  obtain ⟨χ, c1, u, c2⟩ := exists_locallyConstant_zmod_character_ne_one P (Subgroup.zpowers_ne_bot.2 (CuspGroups₂.grp_cusp_max p p2 P h c).1)
  obtain ⟨N, κ, o, le, k1, k2⟩ := exists_open_extension_of_locallyConstant_hom₂ _ χ c1
  obtain ⟨g', _ | m, a, b, y, hy, -, e⟩ := openSubgroupTypeWithCusps_holds F g n α β x P h N o c
  · exact (c2 ((k2 u (le u.2)).symm.trans (st_k o hy κ (k1.isClosed_fiber 1) _ (e.ge ⟨s _ u.2, le u.2⟩)))).elim
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen o).isCompact
  obtain ⟨π, p1, p2, -⟩ := MM.exists_dual_homs p (iso0_mmgen p hy)
  let l : N →* Multiplicative ℤ_[p] := .mk' (π (.inr (.last m))) fun a b => (p1 _).2 a trivial b trivial
  refine ⟨N, o, fun V v w => ?_⟩
  obtain ⟨g', _ | m', a, b, z, hz, q, f⟩ := openSubgroupTypeWithCusps_holds F g n α β x P h V w c
  swap; exact ⟨_, _, a, b, z, hz, q⟩
  have := V.quotient_finite_of_isOpen w
  obtain ⟨k, k0, -, r⟩ := V.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (y (.last _))
  have := (map_pow l (y (.last _)) k).symm.trans (st_k w hz (l.comp (Subgroup.inclusion v)) (isClosed_singleton.preimage ((continuousOn_univ.1 (p1 _).1).comp (continuous_inclusion v))) ⟨_, r⟩
    (f.ge ⟨(e.le (s _ (Subgroup.npow_mem_zpowers ..))).1, r⟩))
  rw [show l (y (.last _)) = .ofAdd 1 from (p2 _ (.inr (.last m))).trans (if_pos rfl)] at this
  simp [← ofAdd_nsmul, k0.ne'] at this
omit hp in
theorem st_l {K X : Type} [Field K] (W : Submodule K (X → K)) (S : Set W) (a b : Fin g → X) (y : Fin n → X) (c : ∀ ψ ∈ S, ∀ c, ψ.1 (y c) = 0)
    (o : ∀ φ ∈ S, ∀ ψ ∈ S, ∑ i, (φ.1 (a i) * ψ.1 (b i) - φ.1 (b i) * ψ.1 (a i)) = 0) (z : ∀ φ : W, (∀ i, φ.1 (a i) = 0) → (∀ i, φ.1 (b i) = 0) → (∀ i, φ.1 (y i) = 0) → ∀ u, φ.1 u = 0) :
    finrank K (Submodule.span K S) ≤ g := by
  let L : W →ₗ[K] (Fin g → K) × (Fin g → K) := ((LinearMap.funLeft _ _ a).prod (.funLeft _ _ b)).comp W.subtype
  have i := ClosedSurfaceTowers.WeightOneDimension.two_mul_finrank_isotropic_le (LinearMap.mk₂ K (fun u v : (Fin g → K) × (Fin g → K) => u.1 ⬝ᵥ v.2 - u.2 ⬝ᵥ v.1) (by intros; simp; ring) (by simp [mul_sub]) (by intros; simp; ring)
    (by simp [mul_sub])) (fun u z => Prod.ext (dotProduct_eq_zero _ fun v => by simpa using z (0, v)) (dotProduct_eq_zero _ fun v => by simpa using z (v, 0))) (L '' S) (by
      rintro _ ⟨φ, u, rfl⟩ _ ⟨ψ, v, rfl⟩
      exact (Finset.sum_sub_distrib ..).symm.trans (o φ u ψ v))
  rw [Submodule.span_image, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun φ e => Subtype.ext (Subtype.ext (funext (z φ
    (fun j => congrArg (·.1 j) e) (fun j => congrArg (·.2 j) e) fun j => (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj (y j)).comp W.subtype))).2 (fun ψ v => c ψ v j) φ.2)))),
    finrank_prod, finrank_fin_fun] at i
  omega
theorem st_w {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} (h : MarkedGaloisHypotheses p H0 F ρ α β x) (A : Act p ρ1 ρ) (ht : HasHodgeTateHomology ρ1) (w : OnlyWeightsZeroOne p ρ) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ ∀ V ≤ N, IsOpen (V : Set F) → ∃ (d : ℕ) (f : Fin d → ContinuousPadicComplexHoms p V), finrank ℂ_[p] (ContinuousPadicComplexHoms p V) < 2 * d ∧ LinearIndependent ℂ_[p] f ∧ ∀ i,
      ∃ H : Subgroup (padicAbsGaloisGroup p), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, σ.1 ∈ H → ∀ u : V, ∃ hu, (f i).1 ⟨ρ1 σ u, hu⟩ = chi p σ ^ (1 : ℤ) * σ.1 • (f i).1 u := by
  refine (st_n h.1.1 h.1.2.2.1 h.2.1).imp fun N => .imp_right fun s V l o => ?_
  obtain ⟨g, m, a, b, y, hM, hC⟩ := s V l o
  obtain ⟨H1, h1, r, e, h', -⟩ := OpenSubgroupRestriction₂.restrictionToOpenSubgroup_holds₃ p H0 F ρ _ n α β x h V g _ a b y o hM hC
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen o).isCompact
  have d := RankFormulas.finrank_hc_eq_of_freeSys p V o _ (ClosedSurfaceGroupGalois.CuspSections.freeSys_of_freeSys_top (iso0_free p hM))
  have := Module.finite_of_finrank_pos ((Nat.succ_pos _).trans_eq d.symm)
  obtain ⟨S, hS⟩ : ∃ S : ℤ → Set (ContinuousPadicComplexHoms p V), ∀ k ψ, ψ ∈ S k ↔ ∃ H : Subgroup (padicAbsGaloisGroup p), IsOpen (H : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, σ.1 ∈ H → ∀ u : V, ∃ hu, ψ.1 ⟨ρ1 σ u, hu⟩ = chi p σ ^ k * σ.1 • ψ.1 u :=
    ⟨fun _ => setOf _, fun _ _ => .rfl⟩
  have E : ∀ k, ∀ ψ ∈ S k, ∃ H ≤ H1, IsOpen (H : Set (padicInertiaSubgroup p)) ∧ isCyclotomicEigenHom p ρ V H k ψ ∧ isCyclotomicEigenHom p r ⊤ H k fun u => ψ.1 u := fun k ψ v => by
    obtain ⟨U, u1, u2⟩ := (hS ..).1 v
    have q : isCyclotomicEigenHom p ρ V (U.comap (padicInertiaSubgroup p).subtype ⊓ H1) k ψ := ⟨ψ.2, fun σ m u hu => by
      obtain ⟨_, v⟩ := u2 ⟨_, (A.2.2.1 σ).1 σ.2⟩ m.1 u
      simp only [A.2.2.2 σ ⟨_, (A.2.2.1 σ).1 σ.2⟩ rfl] at v
      rw [v, ← PuncturedLineInertia.HodgeTateDescent.zc_padicCyclotomicChar_zpow]
      rfl⟩
    exact ⟨_, inf_le_right, (u1.preimage continuous_subtype_val).inter h'.1.2.1, q, ⟨ψ.2.1.comp continuous_subtype_val, fun u v => ψ.2.2 u v⟩, fun σ m u _ =>
      (congrArg ψ.1 (Subtype.ext (e σ u))).trans (q.2 ⟨σ, h1 σ.2⟩ m u (e σ u ▸ (r σ u).2))⟩
  have t : Submodule.span ℂ_[p] (S 0) ⊔ Submodule.span ℂ_[p] (S 1) = ⊤ := top_unique fun φ _ => (Submodule.comap_map_eq_of_injective (ContinuousPadicComplexHoms p V).subtype_injective _).le (by
    refine Submodule.mem_comap.2 (Submodule.span_le.2 ?_ (ht V o φ φ.2))
    rintro ψ ⟨q, k, v⟩
    replace v := (hS k ⟨ψ, q⟩).2 v
    obtain rfl | z := eq_or_ne ψ 0
    · exact zero_mem _
    obtain ⟨H, a1, a2, a3, -⟩ := E k ⟨ψ, q⟩ v
    obtain rfl | rfl := w V H k ψ o a2 (a1.trans h1) z a3
    exacts [⟨⟨ψ, q⟩, Submodule.mem_sup_left (Submodule.subset_span v), rfl⟩, ⟨⟨ψ, q⟩, Submodule.mem_sup_right (Submodule.subset_span v), rfl⟩])
  have c : ∀ ψ ∈ S 0, ∀ c, ψ.1 (y c) = 0 := fun ψ v c => by
    obtain ⟨H, a1, a2, -, a3⟩ := E 0 ψ v
    refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two h.1.1) _ a2 1 one_ne_zero _ fun σ m => ?_
    have := congrArg (cyclotomicCharPow p σ 1 * ·) (wt_w_val h'.2.2 a1 a3 σ m c)
    simp only [← mul_assoc, chiPow_add, zero_sub, add_neg_cancel, chiPow_zero, one_mul] at this
    exact this.symm
  have i : finrank ℂ_[p] (Submodule.span ℂ_[p] (S 0)) ≤ g := st_l (ContinuousPadicComplexHoms p V) (S 0) a b y c (fun φ u ψ v => by
    obtain ⟨⟨H, a1, a2, -, a3⟩, H', -, b2, -, b3⟩ := And.intro (E 0 φ u) (E 0 ψ v)
    simpa only [UniformWeights₂.intersectionFormCp, iso0_t] using form_eq_zero_of_eigen_weights_sum_ne_one p h' (H := H ⊓ H') (a2.inter b2) (inf_le_left.trans a1) (wt_w_mono inf_le_left a3) (wt_w_mono inf_le_right b3)
      (fun k => c φ u k.succ) (fun k => c ψ v k.succ) (by simp))
    fun φ z1 z2 z3 u => congrFun (markSys_hom_eq_zero_of_generators p hM (φ := fun u => φ.1 u) ⟨φ.2.1.comp continuous_subtype_val, fun u v => φ.2.2 u v⟩ (by
      rintro ((k | k) | k); exacts [z1 k, z2 k, z3 k.succ])) ⟨u, trivial⟩
  have j := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℂ_[p] (S 0)) (Submodule.span ℂ_[p] (S 1))
  rw [t, finrank_top] at j
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] (S 1)
  exact ⟨_, f, by omega, f2, fun i => (hS ..).1 (f1 i)⟩
end ProPGrothendieck.FreeGroupTowers
