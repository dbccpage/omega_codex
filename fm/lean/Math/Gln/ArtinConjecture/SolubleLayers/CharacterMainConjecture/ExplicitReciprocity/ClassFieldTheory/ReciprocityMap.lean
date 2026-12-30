import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
noncomputable section
open Filter Topology WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.LT ClassFieldsTheory.LA WithZero
open PadicHodge (Γ Qp)
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

variable (K) in
structure Model where
  x : WeilDeligneTheory.Pt
  j : CharactersWithLocalConditions.Qb →+* Qp p
  e : x.K →+* Qp p
  emb : ClassFieldsTheory.T.Emb x j e
  eq : PadicHodge.localGaloisComap j x.k x.P = K.fixingSubgroup

instance [FiniteDimensional ℚ_[p] K] : Nonempty (Model K) :=
  let ⟨x, j, e, h, eq⟩ := PeriodModule.OpenSubgroupDecompositionGroup.setup _ K.fixingSubgroup_isOpen; ⟨x, j, e, h, eq⟩

theorem ClassFieldTheory₂.mem_of_fix {a : Qp p} (h : ∀ g ∈ K.fixingSubgroup, g a = a) : a ∈ K :=
  (InfiniteGalois.fixedField_fixingSubgroup K).le fun g => h g g.2

theorem ClassFieldTheory₂.norm_gal (g : Γ p) (z : Qp p) : ‖g z‖ = ‖z‖ := (spectralNorm_eq_of_equiv g z).symm

namespace Model
variable (X : Model K) {g : K.fixingSubgroup} {a : Kˣ}

def E : X.x.K ≃+* K := .ofBijective (X.e.codRestrict K fun a => ClassFieldTheory₂.mem_of_fix fun _ hg => (mem_decompositionSubgroup_iff_fixes X.emb).1 (X.eq.ge hg) a)
  ⟨RingHom.injective _, fun a => (mem_of_fix X.emb.2.1 X.e.fieldRange (fun a => ⟨a, rfl⟩) (s := a) fun _ h =>
    X.eq.le ((mem_decompositionSubgroup_iff_fixes X.emb).2 fun a => h _ ⟨a, rfl⟩) a).imp fun _ h => Subtype.ext h⟩
@[simp] theorem e_symm (a : K) : X.e (X.E.symm a) = a := congrArg Subtype.val (X.E.apply_symm_apply a)

def toD : K.fixingSubgroup ≃* X.x.D := .ofBijective (((PadicHodge.res X.j).comp K.fixingSubgroup.subtype).codRestrict X.x.D fun g => X.eq.ge g.2)
  ⟨fun _ _ h => Subtype.ext (((PadicHodge.trans p).inj X.j).1 (congrArg Subtype.val h)), fun d =>
    let ⟨g, h⟩ := LarsenPink.res_surj X.x.max X.emb.1 d.2.1; ⟨⟨g, X.eq.le (show PadicHodge.res X.j g ∈ X.x.D from h ▸ d.2)⟩, Subtype.ext h⟩⟩
theorem res_symm (d : X.x.D) : PadicHodge.res X.j (X.toD.symm d) = d := congrArg Subtype.val (X.toD.apply_symm_apply d)
theorem continuous_symm : Continuous X.toD.symm := continuous_induced_rng.2 <|
  (((PadicHodge.trans p).inj X.j).2.1.isClosedEmbedding ((PadicHodge.trans p).inj X.j).1).continuous_iff.2
    (continuous_subtype_val.congr fun d => (X.res_symm d).symm)

def wG : X.x.W →* K.fixingSubgroup := X.toD.symm.toMonoidHom.comp (weilGroupInclusion X.x)
def wK : X.x.W →* Kˣ := (Units.map X.E.toRingHom.toMonoidHom).comp (weilReciprocityMap X.x)
def R : Subgroup (K.fixingSubgroup × Kˣ) := (X.wG.prod X.wK).range

theorem mem_R : (g, a) ∈ X.R ↔ ∃ w : X.x.W, w.1 = PadicHodge.res X.j g ∧ X.e (weilReciprocityMap X.x w) = (a : K) := exists_congr fun _ =>
  Prod.ext_iff.trans (and_congr (X.toD.symm_apply_eq.trans Subtype.ext_iff) (Units.ext_iff.trans Subtype.ext_iff))

theorem surj (a : Kˣ) : ∃ g, (g, a) ∈ X.R :=
  let ⟨w, h⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity X.x (Units.map X.E.symm.toRingHom.toMonoidHom a)
  ⟨X.wG w, X.mem_R.2 ⟨w, (X.res_symm (weilGroupInclusion X.x w)).symm, by simp [h]⟩⟩

theorem dense : Dense {g | ∃ a, (g, a) ∈ X.R} := by
  refine Dense.mono ?_ (X.toD.symm.surjective.denseRange.comp (f := weilGroupInclusion X.x) (fun d => ?_) X.continuous_symm)
  · rintro _ ⟨w, rfl⟩; exact ⟨_, w, rfl⟩
  refine closure_subtype.2 (mem_closure_iff_nhds.2 fun s hs => ?_)
  rw [← map_mul_left_nhds_one] at hs
  obtain ⟨N, fd, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (mem_map.1 hs)
  obtain ⟨w, hw, e⟩ := weil.dense X.x N fd d d.2
  exact ⟨w, by simpa using h ((CharactersWithLocalConditions.Gal N).inv_mem e), _, ⟨⟨w, hw⟩, rfl⟩, rfl⟩

theorem norm_le_iff (a b : X.x.K) : ‖X.e a‖ ≤ ‖X.e b‖ ↔ Valued.v a ≤ Valued.v b := by
  rcases eq_or_ne b 0 with rfl | h
  · simp
  rw [← div_le_one (by simpa), ← div_le_one₀ (b := Valued.v b) (by simpa [zero_lt_iff]), ← norm_div, ← map_div₀, ← map_div₀]
  exact ⟨le_of X.emb.2.1, fun h => by obtain ⟨r, e⟩ := exO h; rw [← e, ← norm_integerEmbedding_eq]; exact norm_integerEmbedding_le_one X.emb.2.1 r⟩
theorem norm_eq_iff (a b : X.x.K) : ‖X.e a‖ = ‖X.e b‖ ↔ Valued.v a = Valued.v b := by simp only [le_antisymm_iff, X.norm_le_iff]
theorem norm_eq_one (a : X.x.K) : ‖X.e a‖ = 1 ↔ Valued.v a = 1 := by simpa using X.norm_eq_iff a 1

theorem norm_rec (w : X.x.W) : ‖X.e (weilReciprocityMap X.x w)‖ = 1 ↔ w.1 ∈ LocalInertiaGroup X.x.k X.x.P := by
  rw [norm_eq_one, rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity, exp_eq_one, (weil.ker X.x w w.2).1]

theorem deg_iff : PadicHodge.Deg g.1 0 0 ↔ ∃ a : Kˣ, ‖(a : K)‖ = 1 ∧ (g, a) ∈ X.R := by
  refine ⟨fun h => ?_, fun ⟨a, n, h⟩ => ?_⟩
  · obtain ⟨w, h1, h2⟩ := ine X.emb (X.eq.ge g.2) h
    exact ⟨X.wK w, (X.norm_rec w).2 h2, X.mem_R.2 ⟨w, h1, rfl⟩⟩
  · obtain ⟨w, h1, h2⟩ := X.mem_R.1 h
    exact ((PadicHodge.trans p).ine _ _ _ X.emb.1).1 (h1 ▸ ((X.norm_rec w).1 (h2 ▸ n)).1)

theorem exists_lt : ∃ (f : Γ p → K) (ψ : K.fixingSubgroup →ₜ* Kˣ), (∀ g : K.fixingSubgroup, f g = ψ g) ∧ (∀ g, ‖(ψ g : K)‖ = 1) ∧
    (∀ g (a : Kˣ), (g, a) ∈ X.R → ‖(a : K)‖ = 1 → ψ g = a) ∧
    ∀ s, P.HasWt (fun g => P.padicLogarithm (f g : Qp p)) s (open Classical in if s ∈ K.fixingSubgroup then 1 else 0) := by
  obtain ⟨ψ, p0, p1, p2, -⟩ := ex_psi ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb
  have c := p1 _ X.emb.2.1
  have o := opH X.emb
  let F : K.fixingSubgroup →* K := ⟨⟨fun g => X.E (ψ g), Subtype.ext c.one⟩, fun a b => Subtype.ext (c.mul a (X.eq.ge a.2) b (X.eq.ge b.2))⟩
  refine ⟨fun g => X.E (ψ g), ⟨F.toHomUnits, .of_coeHom_comp (f := F.toHomUnits) (continuous_induced_rng.2 (c.cont.mono X.eq.ge).restrict)⟩,
    fun _ => rfl, fun g => (X.norm_eq_one _).2 (p0 g (X.eq.ge g.2)), fun g a h n => ?_, fun s => P.PadicPeriodWeights.hasWt_iff.2 ?_⟩
  · obtain ⟨w, h1, h2⟩ := X.mem_R.1 h
    exact Units.ext (Subtype.ext ((congrArg X.e (p2 g w h1 ((X.norm_rec w).1 (h2 ▸ n)))).trans h2))
  have cob {φ : Γ p → Qp p} (h : Per φ) (t : Tendsto φ (𝓝 1) (𝓝 1)) : Cob fun g => algebraMap (Qp p) ℂ_[p] (P.padicLogarithm (φ g)) :=
    h.cob.congr ((tend_nr t (P.Log.norm_p_pos (p := p))).mono fun g nr => (P.toCp_padicLog_eq_lg (P.nr_iff.2 nr)).symm)
  split_ifs with hs
  · refine ((cob (per_eps ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb c p2) (by simpa using ((Ch_holds_ep.mul' c.inv).tend o).pow 2)).smul (-1 / 2)).congr
      ((ev_open o).mono fun g hg => (map_mul (algebraMap (Qp p) ℂ_[p]) _ _).symm.trans (congrArg _ ?_))
    have n := (X.norm_eq_one _).2 (p0 g hg)
    have n' : ‖ep g‖ = 1 := P.PadicPeriodWeights.norm_eq P.PadicPeriodWeights.isChar_eps o hg
    change _ = s⁻¹ (P.padicLogarithm (X.e (ψ g))) - P.padicLogarithm (ep g) * _
    rw [← P.padicLogarithm_galois n, (mem_decompositionSubgroup_iff_fixes X.emb).1 (X.eq.ge (inv_mem hs)), ← div_eq_mul_inv, P.plog_pow (by simp [n, n']), P.padicLogarithm_div n' n, map_one]
    ring
  · refine (cob (per_tau ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb c p2 s⁻¹ fun h => hs (inv_mem_iff.1 (X.eq.le ((mem_decompositionSubgroup_iff_fixes X.emb).2 h)))) ((c.gal _).tend o)).congr
      ((ev_open o).mono fun g hg => congrArg _ ?_)
    rw [P.padicLogarithm_galois ((X.norm_eq_one _).2 (p0 g hg)), map_zero, mul_zero, sub_zero]; rfl

theorem exists_hom {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (f : K.fixingSubgroup →ₜ* G) :
    ∃ r : Kˣ →ₜ* G, ∀ g a, (g, a) ∈ X.R → r a = f g := by
  obtain ⟨F, -, hF⟩ := ab_lift (f.toMonoidHom.comp X.toD.symm.toMonoidHom) (f.continuous.comp X.continuous_symm)
  let r : Kˣ →* G := (F.comp (localArtinMap₂ X.x))⁻¹.comp (Units.map X.E.symm.toRingHom.toMonoidHom)
  have hr (w : X.x.W) : r (X.wK w) = f (X.wG w) := by
    rw [MonoidHom.comp_apply, show Units.map X.E.symm.toRingHom.toMonoidHom (X.wK w) = weilReciprocityMap X.x w from Units.ext (X.E.symm_apply_apply _),
      MonoidHom.inv_apply, MonoidHom.comp_apply, localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity, hF, map_inv, inv_inv]; rfl
  replace hr : ∀ g a, (g, a) ∈ X.R → r a = f g := fun g a ⟨w, h⟩ => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hr w
  refine ⟨⟨r, continuous_of_continuousAt_one r (tendsto_nhds.2 fun s o m => ?_)⟩, hr⟩
  obtain ⟨_, ψ, -, -, hψ, -⟩ := X.exists_lt
  have : CompactSpace K.fixingSubgroup := P.PadicPeriodWeights.compactSpace (X.eq ▸ opH X.emb)
  have cl : IsClosed {g : K.fixingSubgroup | PadicHodge.Deg g.1 0 0} := by
    convert (isCompact_localInertiaGroup X.x.k X.x.P).isClosed.preimage (((PadicHodge.trans p).inj X.j).2.1.comp (continuous_subtype_val (p := (· ∈ K.fixingSubgroup))))
    exact Set.ext fun g => (((PadicHodge.trans p).ine _ _ _ X.emb.1).symm.trans (and_iff_left (X.eq.ge g.2).2).symm)
  filter_upwards [((cl.sdiff (o.preimage f.continuous)).isCompact.image (map_continuous ψ)).isClosed.compl_mem_nhds (x := 1) (by
      rintro ⟨g, ⟨d, hg⟩, e⟩
      obtain ⟨a, n, h⟩ := X.deg_iff.1 d
      rw [← e, hψ g a h n, hr g a h] at m; exact hg m),
    ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with a h n
  obtain ⟨g, hg⟩ := X.surj a
  have n : ‖(a : K)‖ = 1 := mem_sphere_zero_iff_norm.1 n
  rw [Set.mem_preimage, hr g a hg]
  exact by_contra fun c => h ⟨g, ⟨X.deg_iff.2 ⟨a, n, hg⟩, c⟩, hψ g a hg n⟩

variable (U : Unif p K)

theorem exists_pi : ∃ π : O X.x, X.x.Unif (inO X.x π) ∧ X.e (inO X.x π) = U.π := by
  obtain ⟨ϖ, h⟩ := ex_unif X.x
  have l := (X.norm_le_iff (inO X.x ϖ) (X.E.symm U.π)).1 (by rw [e_symm]; exact U.max (X.E _) ((norm_integerEmbedding_eq _).ge.trans_lt (norm_io_lt_one_of_unif X.emb.2.1 h)))
  have l' : Valued.v (X.E.symm U.π) < 1 := not_le.1 fun h => U.lt.not_ge (by simpa using (X.norm_le_iff 1 (X.E.symm U.π)).2 (by simpa))
  refine ⟨⟨_, l'.le⟩, show Valued.v (X.E.symm U.π) = _ from ?_, X.e_symm _⟩
  rw [h] at l
  have n := (exp_pos.trans_le l).ne'
  rw [← exp_log n] at l l' ⊢
  rw [exp_le_exp] at l; rw [← exp_zero, exp_lt_exp] at l'
  exact congrArg _ (by omega)

theorem exists_unr {c : (Qp p)ˣ} (hc : ‖(c : Qp p)‖ = 1) : ∃ χ : K.fixingSubgroup →ₜ* (Qp p)ˣ,
    ∀ g (a : Kˣ) (n : ℤ), (g, a) ∈ X.R → ‖(a : K)‖ = ‖U.π‖ ^ n → χ g = c ^ n := by
  obtain ⟨π, hπ, eπ⟩ := X.exists_pi U
  obtain ⟨φ, hφ⟩ := toAb_surj (localArtinMap₂ X.x (.mk0 _ (p_ne hπ)))
  replace hφ := (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x).1 (.mk0 _ (p_ne hπ)) _ hπ hφ
  have m := IntermediateField.mem_adjoin_simple_self ℚ_[p] (c : Qp p)
  obtain ⟨u, h1, h2, h3, h4⟩ := LocalGlobalTorsion.T.GaloisCharacterChoice.ex_unr (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (c : Qp p)))
    X.x.fd X.x.max hφ (.mkOfMulEqOne ⟨(c : Qp p)⁻¹, IntermediateField.inv_mem _ m, show ‖(c : Qp p)⁻¹‖ ≤ 1 by simp [hc]⟩ ⟨c, m, hc.le⟩ (Subtype.ext (inv_mul_cancel₀ c.ne_zero)))
  let χ : X.x.D →* (Qp p)ˣ := (Units.map (PadicHodge.OE _).val.toRingHom.toMonoidHom).comp (.mk' (fun g => u g) fun a b => h1 a a.2 b b.2)
  have cχ : Continuous χ := .of_coeHom_comp (continuous_of_continuousAt_one _ (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε h => by
    obtain ⟨N, _, h⟩ := h4 ε h
    filter_upwards [(N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (x := (1 : X.x.D)) N.fixingSubgroup.one_mem] with g hg
    rw [map_one, mem_closedBall_iff_norm]; exact h g g.2 hg))
  refine ⟨⟨χ.comp X.toD.toMonoidHom, cχ.comp (continuous_induced_rng.2 (((PadicHodge.trans p).inj X.j).2.1.comp continuous_subtype_val))⟩, fun g a n h e => ?_⟩
  obtain ⟨w, w1, w2⟩ := X.mem_R.1 h
  have d := (X.norm_eq_iff (weilReciprocityMap X.x w) (inO X.x π ^ n)).1 (by rw [w2, map_zpow₀, eπ, norm_zpow]; exact e)
  rw [rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity, map_zpow₀, hπ, ← exp_zsmul, WithZero.exp_inj] at d
  have : χ ((φ ^ WeilDeligneTheory.deg X.x.k X.x.P w)⁻¹ * weilGroupInclusion X.x w) = 1 := (congrArg _ (h3 _ (frob_dec hφ w.2))).trans (map_one (Units.map _))
  rw [map_mul, map_inv, inv_mul_eq_one, map_zpow, show weilGroupInclusion X.x w = X.toD g from Subtype.ext w1, d,
    show χ φ = c⁻¹ from Units.ext ((congrArg (·.1.1) h2).trans (by simp))] at this
  exact this.symm.trans (by simp)

variable [FiniteDimensional ℚ_[p] K]

omit [FiniteDimensional ℚ_[p] K] in
theorem isFrob_iff : CharactersWithLocalConditions.IsFrob X.x.k X.x.P (PadicHodge.res X.j g) ↔ ∀ z : Qp p, ‖z‖ ≤ 1 → ‖g.1 z - z ^ X.x.q‖ < 1 := by
  refine ⟨fun h z hz => ?_, fun h => ⟨(X.eq.ge g.2).2, fun z => (X.emb.1 _).2 ?_⟩⟩
  · obtain ⟨ϖ, hϖ⟩ := ex_unif X.x
    rw [← cC_norm, map_sub, map_pow]
    exact (congrArg (‖· - _‖) (PadicHodge.σC_coe g.1 z).symm).trans_lt ((ClassFieldsTheory.LocalFieldAnalysis.st X.emb hϖ h).fr _ ((cC_norm z).trans_le hz))
  · have := h (X.j z) ((Valuation.integer.integers (Valued.v (R := Qp p))).mem_of_integral (z.2.map X.j.toIntAlgHom).tower_top)
    rwa [← PadicHodge.res_spec, ← map_pow, ← map_sub] at this

theorem q_eq : X.x.q = p ^ U.f := by
  obtain ⟨π, hπ, eπ⟩ := X.exists_pi U
  have := Nat.finite_of_card_ne_zero (U.card_digits.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  rw [← U.card_digits]
  apply le_antisymm
  · obtain ⟨r, hr⟩ := reps hπ
    choose t ht using fun i => (U.existsUnique_digit (a := X.E (inO X.x (r i))) ((norm_integerEmbedding_eq _).ge.trans (norm_integerEmbedding_le_one X.emb.2.1 _))).exists
    refine (Nat.card_fin _).ge.trans (Nat.card_le_card_of_injective (fun i => ⟨t i, (ht i).1⟩) fun i k e =>
      hr i k (dvd_iff.2 ((X.norm_le_iff _ _).1 (eπ ▸ U.max (X.E _) ?_))))
    rw [map_sub, map_sub, ← sub_add_sub_cancel _ (t i)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (ht i).2 (by rw [Subtype.mk.inj e, norm_sub_rev]; exact (ht k).2))
  obtain ⟨φ, hφ⟩ := toAb_surj (localArtinMap₂ X.x (.mk0 _ (p_ne hπ)))
  obtain ⟨g, rfl⟩ := X.toD.surjective φ
  have fr := (X.isFrob_iff (g := g)).1 ((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x).1 (.mk0 _ (p_ne hπ)) _ hπ hφ)
  have q1 : 1 < X.x.q := two_le X.x
  refine (Set.ncard_le_ncard (s := {t : K | t ^ p ^ U.f = t}) (fun t (ht : t ^ _ = t) => ?_) (Polynomial.rootSet_finite _ K)).trans
    ((Polynomial.ncard_rootSet_le _ K).trans (FiniteField.X_pow_card_sub_X_natDegree_eq K q1).le)
  have n : ‖t‖ ≤ 1 := not_lt.1 fun h => (lt_self_pow₀ h (Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt)).ne (by rw [← norm_pow, ht])
  have : t ^ X.x.q = t := (U.existsUnique_digit n).unique ⟨by rw [pow_right_comm, ht], by
    have := fr t n; rwa [show g.1 t = t from g.2 t] at this⟩ ⟨ht, by simp⟩
  exact Polynomial.mem_rootSet.2 ⟨FiniteField.X_pow_card_sub_X_ne_zero K q1, by simp [this]⟩

theorem frob_iff : CharactersWithLocalConditions.IsFrob X.x.k X.x.P (PadicHodge.res X.j g.1⁻¹) ↔ ∀ z : Qp p, ‖z‖ ≤ 1 → ‖g.1 (z ^ p ^ U.f) - z‖ < 1 :=
  (X.isFrob_iff (g := g⁻¹)).trans (forall₂_congr fun z _ => by
    rw [← ClassFieldTheory₂.norm_gal g.1, X.q_eq U]; simp [norm_sub_rev])

theorem isSymbol (h : (g, .mk0 U.π U.ne) ∈ X.R) : IsSymbol U g := by
  obtain ⟨π, hπ, eπ⟩ := X.exists_pi U
  obtain ⟨w, w1, w2⟩ := X.mem_R.1 h
  rw [X.e.injective (eπ.trans w2.symm)] at hπ
  have r : ((weilGroupInclusion X.x w)⁻¹).1 = PadicHodge.res X.j g.1⁻¹ := by rw [map_inv, ← w1]; rfl
  refine ⟨(X.frob_iff U).1 (r ▸ (phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr X.x).1 _ _ hπ (localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity X.x w)), ?_⟩
  rw [← X.q_eq U, ← show X.e (weilReciprocityMap X.x w) = U.π from w2]
  set f := fun y => X.e (weilReciprocityMap X.x w) * y + y ^ X.x.q
  have : Function.Surjective f := by
    have q1 : 1 < X.x.q := two_le X.x
    have := IsAlgClosed.eval_surjective (p := .C (X.e (weilReciprocityMap X.x w)) * .X + .X ^ X.x.q) (by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa), Polynomial.natDegree_X_pow]; omega)
    simpa using this
  choose s hs using this
  intro n z hz
  induction n with
  | zero => rw [show z = 0 from hz, map_zero]
  | succ n ih =>
    by_cases h0 : f^[n] z = 0
    · exact ih h0
    have := ClassFieldsTheory.LocalFieldAnalysis.fixes ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb hπ (t := fun k => f^[n + 1] (s^[k] z)) ⟨hz, by simpa [hs], fun k =>
      show f (f^[n + 1] _) = _ by rw [← Function.iterate_succ_apply' f, Function.iterate_succ_apply f, Function.iterate_succ_apply' s, hs]⟩
      r (localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity X.x w) (n + 1)
    simp only [Function.LeftInverse.iterate hs (n + 1) z] at this
    exact (g.1.symm_apply_eq.1 this).symm

theorem mem_of_isSymbol (h : IsSymbol U g) : (g, .mk0 U.π U.ne) ∈ X.R := by
  obtain ⟨π, hπ, eπ⟩ := X.exists_pi U
  obtain ⟨k, hk⟩ := X.surj (.mk0 U.π U.ne)
  have h' := X.isSymbol U hk
  obtain ⟨w, w1, w2⟩ := ine X.emb (X.eq.ge (k⁻¹ * g).2) fun z hz => by
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (pow_pos hp.out.pos U.f)
    rw [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at hz
    rw [← ClassFieldTheory₂.norm_gal k.1]
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h.frob y hz) ((norm_sub_rev _ _).trans_lt (h'.frob y hz)))
  obtain ⟨t, ht⟩ := ex_tow (e := X.e) hπ
  have z (n : ℕ) : (fun y : Qp p => (U.π : Qp p) * y + y ^ p ^ U.f)^[n] (t n) = 0 := by
    rw [← X.q_eq U, ← eπ]
    induction n with
    | zero => exact ht.1
    | succ n ih => rwa [Function.iterate_succ_apply, ht.2.2]
  have := lubinTateAction_eq_reciprocity ClassFieldsTheory.classFieldTheory_of_reciprocity X.emb hπ ht ((tow ht).lt (norm_io_lt_one_of_unif X.emb.2.1 hπ) (two_le X.x)) w1 w2 (isLubinTateEndomorphism_one_X (two_le X.x)) fun n => by
    rw [E_X]; exact (PadicHodge.σC_coe _ _).trans (congrArg _ (k.1.symm_apply_eq.2 ((h.tower n _ (z n)).trans (h'.tower n _ (z n)).symm)))
  simpa using mul_mem hk ((X.mem_R (a := 1)).2 ⟨w, w1, by simp [← this]⟩)

end Model
end ArtinSoluble.C.Rec
