import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.CuspClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.Cl
set_option linter.unusedSectionVars false
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {v w : RamanujanSelberg.Pl K}
  {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} [Algebra k K] {P : Type} [Fintype P] [DecidableEq P]
  {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (X : Frame Q K 𝒦) (𝒱 : Weight N) {U U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U}
  {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)} {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {f : Z.Form}

theorem ι_emb (σ x) : Q.ι (X.emb σ x) = embIn ℂ_[p] σ.2 (X.π σ.1 (algebraMap K _ x)) := congrArg (algebraMap _ ℂ_[p]) (X.j_emb σ x)

theorem pl_notMem_tame (v) : X.pl v ∉ tame p K := X.range_place.subset ⟨v, rfl⟩
theorem pl_ne_of_mem_tame (h : w ∈ tame p K) (v) : X.pl v ≠ w := fun e => pl_notMem_tame X v (e ▸ h)

include X in
theorem eventually_tame : tame p K ∈ cofinite := mem_cofinite.2 (X.range_place ▸ Set.finite_range _)

def algebraicIdeleCharacter (m : AllEmbeddings 𝒦 → ℤ) : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ :=
  ⟨.mk' (fun y => ∏ v, algHom (m ⟨v, ·⟩) (y.map (X.π v).toMonoidHom)) fun _ _ => by simp only [map_mul, Finset.prod_mul_distrib],
    continuous_finset_prod _ fun v _ => (algHom _).continuous.comp (Continuous.units_map _ (X.cont v))⟩

theorem algebraicIdeleCharacter_apply (m y) : (algebraicIdeleCharacter X m y : ℂ_[p]) = ∏ σ : AllEmbeddings 𝒦, embIn ℂ_[p] σ.2 (X.π σ.1 y) ^ m σ :=
  (Units.coe_prod _ _).trans (by simp only [algHom_apply, Fintype.prod_sigma]; rfl)

theorem algebraicIdeleCharacter_idele_eq_one (h : w ∈ tame p K) (m x) : (algebraicIdeleCharacter X m (idele w x) : ℂ_[p]) = 1 := by
  simp [algebraicIdeleCharacter_apply, X.π_eq, ← AdelicRules.ev_apply, AdelicRules.ev_idele_ne (pl_ne_of_mem_tame X h _)]

theorem repTw_eq (m) (a : FiniteAdelicGeneralLinear₂ K N) : X.repTw 𝒱 m a = (algebraicIdeleCharacter X m a.det : ℂ_[p]) • X.rep 𝒱 a := by rw [algebraicIdeleCharacter_apply]; rfl

theorem repTw_iK_eq_map_complexTwistedRep (m γ) : X.repTw 𝒱 m (iK K N γ) = (complexTwistedRep X.emb 𝒱 m γ).map Q.ι := by
  have e (σ) : Q.ι.comp (X.emb σ) = ((embIn ℂ_[p] σ.2).comp (X.π σ.1)).comp (algebraMap K _) := RingHom.ext (ι_emb X σ)
  simp only [complexTwistedRep, 𝒱.map_twist, e]
  refine congrArg₂ (fun (c : ℂ_[p]) (A : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]) => c • A) ?_ (one_smul ℂ_[p] _)
  simp [ι_emb, show (iK K N γ).val.det = _ from ThetaComparison.det_map' _ _]

theorem rep_tame {a : FiniteAdelicGeneralLinear₂ K N} (h : ∀ v, cpt (X.pl v) a = 1) : X.rep 𝒱 a = 1 := by
  have e (v) : a.map (X.π v) = (cpt (X.pl v) a).map (X.iso v).toRingHom := Units.ext (Matrix.ext fun _ _ => X.π_eq v _)
  simp [Frame.rep, Weight.twist, e, h, ← Pi.one_def]

theorem rep_jF_inv_eq_one (h : w ∈ tame p K) (g) : X.rep 𝒱 (finitePlaceInclusion₂ w g)⁻¹ = 1 := rep_tame X 𝒱 fun v => by simp [AdelicRules.cpt_jF_of_ne (pl_ne_of_mem_tame X h v)]

theorem rep_scalar (y) : X.rep 𝒱 (GeneralLinearGroup.scalar _ y) = (algebraicIdeleCharacter X (fun _ => ThetaComparison.deg 𝒱 0) y : ℂ_[p]) • 1 := by
  rw [algebraicIdeleCharacter_apply, ← 𝒱.tens.map_one, ← ThetaComparison.tens_smul]
  have this (f : FiniteAdeles₈ K →+* ℂ_[p]) : 𝒱.rep ((GeneralLinearGroup.scalar (Fin N) y).map f) = f y ^ ThetaComparison.deg 𝒱 0 • 1 := by
    have e : ((GeneralLinearGroup.scalar (Fin N) y).map f).val = f y • 1 := (diagonal_map f.map_zero).trans (smul_one_eq_diagonal (f y)).symm
    generalize (GeneralLinearGroup.scalar (Fin N) y).map f = g at e
    simp [Weight.rep, e, 𝒱.ρ_smul, smul_smul, ThetaComparison.deg, zpow_add₀ (y.isUnit.map f).ne_zero, _root_.zpow_mul, -Nat.cast_sum]
    rw [mul_comm]
  exact (one_smul ℂ_[p] _).trans (congrArg 𝒱.tens (funext fun σ => this _))

theorem fits_one (hU : IsNeat U) : Fits Q.ι (X.level 𝒱 hU 1) (complexTwistedRep X.emb 𝒱 0) (X.rep 𝒱) :=
  ⟨fun γ => by simp [← repTw_iK_eq_map_complexTwistedRep, Frame.repTw], fun _ => one_smul ℂ_[p] _⟩

theorem eigen_map (ι : ℂ →+* ℂ_[p]) (H : Polynomial ℂ) (j) : eigen w (H.map ι) j = ι (eigen w H j) := by simp [eigen]

theorem eigen_comp (c : ℂ_[p]) (H : Polynomial ℂ_[p]) (j) : eigen w (H.comp (.C c * .X)) j = c ^ j * eigen w H j := by
  simp only [eigen, Polynomial.comp_C_mul_X_coeff]; ring

theorem twists_one (H : RamanujanSelberg.Pl K → Polynomial ℂ) : Twists Q.ι (X.rep 𝒱) (fun w => (H w).map Q.ι) H :=
  eventually_of_mem (eventually_tame X) fun w h _ _ _ _ => ⟨1, by simp [rep_jF_inv_eq_one X 𝒱 h, eigen_map]⟩

theorem finer (h₁ : IsNeat U₁) (le : ∀ u ∈ U₁, ∃ h : u ∈ U, ϰ ⟨u, h⟩ = 1) : Finer (X.level 𝒱 h₁ 1) (X.level 𝒱 hU ϰ) := fun u =>
  (le u u.2).imp fun _ e => congrArg (fun c : ℂ_[p]ˣ => c.val • X.rep 𝒱 u) e

theorem exists_finer (hU : IsNeat U) (sm : IsLocallyConstant ϰ) : ∃ (U₁ : _) (h₁ : IsNeat U₁), Finer (X.level 𝒱 h₁ 1) (X.level 𝒱 hU ϰ) :=
  ⟨ϰ.ker.map U.subtype, isNeat_of_le_of_isOpen hU (Subgroup.map_subtype_le _) (hU.isOpen.isOpenMap_subtype_val _ (sm {1})),
    finer X 𝒱 _ (by rintro _ ⟨u, h, rfl⟩; exact ⟨u.2, h⟩)⟩

def twistedWeightRep₂ (χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ) : FiniteAdelicGeneralLinear₂ K N →* Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] :=
  ⟨⟨fun a => (Q.ι (χ₀ a.det))⁻¹ • X.rep 𝒱 a, by simp⟩, fun _ _ => by simp only [map_mul, mul_inv, smul_mul_smul_comm]⟩

theorem det_diagonalElement (ϖ) {j} (l : j ≤ N) : (finitePlaceInclusion₂ (N := N) w (RamanujanSelberg.blockScalarDiagonal j ϖ)).det = idele w ϖ ^ j := Units.ext <| AdelicRules.ev_ext fun v => by
  rw [AdelicRules.ev_det]
  obtain rfl | n := eq_or_ne v w
  · simp [RamanujanSelberg.blockScalarDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, l]
  · simp [AdelicRules.cpt_jF_of_ne n, AdelicRules.ev_idele_ne n]

theorem twists {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} (sm : IsLocallyConstant χ₀) {H : RamanujanSelberg.Pl K → Polynomial ℂ_[p]} {H' : RamanujanSelberg.Pl K → Polynomial ℂ}
    (h : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → (H' w).map Q.ι = (H w).comp (.C (Q.ι (χ₀ (idele w ϖ))) * .X)) : Twists Q.ι (twistedWeightRep₂ X 𝒱 χ₀) H H' := by
  filter_upwards [h, eventually_tame X, eventually_jF_mem (N := N) ((sm.comp_continuous GeneralLinearGroup.continuous_det).eventually_eq 1)]
    with w a b c ϖ u j l
  have c (g : RamanujanSelberg.KO w N) : χ₀ (finitePlaceInclusion₂ w g.1).det = 1 := by simpa using c g g.2
  refine ⟨χ₀ (idele w ϖ ^ j), ((Group.isUnit _).map χ₀).ne_zero, fun x m => ?_, by rw [← eigen_map, a ϖ u, eigen_comp, map_pow, map_pow]⟩
  obtain ⟨g, rfl : QuotientGroup.mk (g.1 * RamanujanSelberg.blockScalarDiagonal j ϖ) = x⟩ := (Set.Finite.mem_toFinset _).1 m
  obtain ⟨g', e⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (g.1 * RamanujanSelberg.blockScalarDiagonal j ϖ)
  simp only [twistedWeightRep₂, MonoidHom.coe_mk, OneHom.coe_mk, rep_jF_inv_eq_one X 𝒱 b]
  simp [e, AdelicRules.localEmbedding_mul₅, c, det_diagonalElement ϖ l]

theorem div_apply {G A : Type} [Monoid G] [TopologicalSpace G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] (f g : G →ₜ* A) (x) :
    (f / g) x = f x / g x := eq_div_of_mul_eq' (DFunLike.congr_fun (div_mul_cancel f g) x)

theorem tame_smooth {R : Type} [CommRing R] {χ : (FiniteAdeles₈ K)ˣ →* R} (h : IsTwist p S χ) : ∀ᶠ y in 𝓝 1, χ (part (tame p K) y) = 1 := by
  filter_upwards [isOpen_units.mem_nhds (units K).one_mem, ((AdelicRules.continuous_part (tame p K)).tendsto' 1 1 (map_one _)).eventually h.ray] with y a b
  have a := h.unr y fun w => le_antisymm (Valued.toNormedField.norm_le_one_iff.2 (mem_units.1 a w).le)
    (Valued.toNormedField.one_le_norm_iff.2 (mem_units.1 a w).ge)
  rwa [← b, AdelicRules.part_part, Set.inter_comm, ← AdelicRules.part_union Set.disjoint_sdiff_inter, Set.diff_union_inter] at a

theorem part_wild (y : (FiniteAdeles₈ K)ˣ) : part (tame p K)ᶜ y = ∏ v, X.inc v (y.map (X.π v).toMonoidHom) := by
  rw [show (tame p K)ᶜ = Finset.univ.map X.pl by simp [X.range_place], part_finset, Finset.prod_map]
  refine Fintype.prod_congr _ _ fun v => ?_
  rw [X.inc_eq]
  exact congrArg _ (Units.ext (by simp [X.π_eq, AdelicRules.ev_apply]))

theorem algebraicIdeleCharacter_eq_prod (m y) : algebraicIdeleCharacter X m y = ∏ v, algHom (m ⟨v, ·⟩) (y.map (X.π v).toMonoidHom) := rfl

theorem eventually_eq_algebraicIdeleCharacter {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (h : IsTwist p S (toChar χ)) (alg : ∀ v, IsAlg (χ.comp (X.inc v))) :
    ∀ᶠ y in 𝓝 1, χ y = algebraicIdeleCharacter X (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) y := by
  filter_upwards [tame_smooth h, eventually_all.2 fun v => ((Continuous.units_map (X.π v).toMonoidHom (X.cont v)).tendsto' 1 1
    (map_one _)).eventually ((alg v).smooth.eventually_eq 1)] with y a c
  conv_lhs => rw [← AdelicRules.part_mul_compl (tame p K) y, map_mul, show χ (part (tame p K) y) = 1 from Units.ext a, one_mul, part_wild X, map_prod]
  rw [algebraicIdeleCharacter_eq_prod]
  refine Fintype.prod_congr _ _ fun v => ?_
  have := c v
  rwa [map_one, sm, div_apply, div_eq_one] at this

theorem exists_isLocallyConstant_eq_div_algebraicIdeleCharacter {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} (h : IsTwist p S (toChar χ)) (alg : ∀ v, IsAlg (χ.comp (X.inc v))) :
    ∃ χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ, IsLocallyConstant χ₀ ∧ ∀ y, Q.ι (χ₀ y) = χ y / algebraicIdeleCharacter X (fun σ => integerWeights (χ.comp (X.inc σ.1)) σ.2) y := by
  have ev := eventually_eq_algebraicIdeleCharacter X h alg
  generalize (fun σ : AllEmbeddings 𝒦 => integerWeights (χ.comp (X.inc σ.1)) σ.2) = m at ev ⊢
  have ex {F : Type} [Field F] [TopologicalSpace F] (a b : (FiniteAdeles₈ K)ˣ →ₜ* Fˣ) : ∃ z : (FiniteAdeles₈ K)ˣ →* F, ∀ y, z y = a y / b y :=
    ⟨⟨⟨fun y => a y / b y, by simp⟩, by simp [mul_div_mul_comm]⟩, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := ex χ (algebraicIdeleCharacter X m)
  simp only [← hz]
  refine exists_complex Q.ι z (ev.mono fun y e => by rw [hz, e, div_self (Units.ne_zero _)]) fun x =>
    RingHom.mem_fieldRange.2 ⟨(∏ σ, X.emb σ x ^ m σ)⁻¹, ?_⟩
  rw [hz, algebraicIdeleCharacter_apply, show χ _ = 1 from Units.ext (h.global x)]
  simp [ι_emb]

variable {𝒱} (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt)
include wt

theorem nonempty_cuspClassData_zero : Nonempty (Cu (complexTwistedRep X.emb 𝒱 0) f) := have := X.totallyComplex; nonempty_cuspClassData_of_hasWts X.emb 0 (by simpa)

theorem exists_class (unr : ∀ v ∉ above p S, f.Unr v) : ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (η : _), (X.level 𝒱 hU 1).IsStd p S 1 ∧
    IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η ∧ ¬ Exact (X.level 𝒱 hU 1).IsCo η := by
  obtain ⟨C⟩ := nonempty_cuspClassData_zero X wt
  obtain ⟨x, x0, hx⟩ := exists_sph C.irr C.smooth
  obtain ⟨U, le, hU, J, m, l, full⟩ := exists_neat_product_subgroup (C.smooth x) (X.pl (X.emb.symm (Classical.arbitrary _)).1)
  obtain ⟨η, h⟩ := C.exists_class (fits_one X 𝒱 hU) (twists_one X 𝒱 _) x0 le
  have M {T : Set (RamanujanSelberg.Pl K)} {a} (h : ∀ w ∈ T, cpt w a ∈ J w) : part T a ∈ U := (m _).2 fun w => by
    rw [AdelicRules.cpt_part]; split_ifs with k; exacts [h w k, one_mem _]
  refine ⟨U, hU, η, ⟨fun u k w => l w ((m u).1 k w), fun T u k => M fun w _ => (m u).1 k w, fun a k => ⟨⟨_, M fun w t => ?_⟩, rfl, rfl⟩, .const 1,
    fun u e => congrArg ((1 : ℂ_[p]) • ·) (rep_tame X 𝒱 fun v => by rw [← e, AdelicRules.cpt_part, if_neg (pl_notMem_tame X v)])⟩, h⟩
  obtain ⟨v, u, e⟩ := C.unr w
  refine (full w (pl_ne_of_mem_tame X t.1 _).symm (hx w (e.1 (unr v ?_)))).ge (k w)
  rintro (c | ⟨w', s, u'⟩)
  · exact t.1 (by rw [u]; simpa [c] using v.char_mem)
  · exact t.2 (HeightOneSpectrum.ext (u'.trans u.symm) ▸ s)

theorem sph_class (std : (X.level 𝒱 hU ϰ).IsStd p S ϰ) (hη : IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η)
    (hw : w ∈ tame p K \ S) {ϖ} (hϖ : RamanujanSelberg.Unif w ϖ) {j} (hj : j ≤ N) :
    Exact (X.level 𝒱 hU ϰ).IsCo (sph w (RamanujanSelberg.blockScalarDiagonal j ϖ) η - Q.ι (eigen w (eulerAt K f w) j) • η) := by
  obtain ⟨C⟩ := nonempty_cuspClassData_zero X wt
  obtain ⟨_, h₁, fin⟩ := exists_finer X 𝒱 hU std.smooth
  have inv (g) (m : g ∈ RamanujanSelberg.KO w N) (t a) : η t (a * finitePlaceInclusion₂ w g) = η t a := by
    have E {T} (h : w ∈ T) : part (K := K) T (finitePlaceInclusion₂ w g) = finitePlaceInclusion₂ w g := by
      rw [← AdelicRules.component_localEmbedding₃ g, AdelicRules.localEmbedding_cpt_eq_part, AdelicRules.part_part, Set.inter_singleton_of_mem h]
    obtain ⟨u, e, k⟩ := std.full _ (localEmbedding_mem_KO_iff.2 m)
    rw [E hw] at e
    rw [← e, hη.mem.right, std.σ_eq u (e ▸ E hw.1), k]; simp
  rw [sph_eq]
  exact C.exact_heckeOperator₂ (fits_one X 𝒱 h₁) (twists_one X 𝒱 _) fin hη
    ⟨by ext1; simp [heckeOperator_apply₂, hη.mem.nil], by simp [heckeOperator_apply₂, mul_assoc, hη.mem.left], fun u => heckeOperator_mul_right₃ inv (std.le u u.2 w) (hη.mem.right u) _ _⟩
    one_ne_zero (by simp [rep_jF_inv_eq_one X 𝒱 hw.1]) (one_mul _).symm ((eventually_cofinite_ne w).mono fun v n _ => commute_localEmbedding₃ (AdelicRules.cpt_jF_of_ne n _))
    fun z h => C.sph w z (fun g m => h _ (rep_jF_inv_eq_one X 𝒱 hw.1 g) (inv g m)) ϖ hϖ j hj

omit wt in
theorem omega_unif {δ : Type} [Fintype δ] [DecidableEq δ] {V : GL (Fin N) K →* Matrix δ δ ℂ} (C : Cu V f) {ω : (FiniteAdeles₈ K)ˣ → ℂ}
    (hω : ∀ y x, C.ρ (GeneralLinearGroup.scalar _ y) x = ω y • x) : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → ω (idele w ϖ) = eigen w (eulerAt K f w) N := by
  obtain ⟨x, x0⟩ := exists_ne C.irr
  filter_upwards [eventually_jF_mem ((C.smooth x).mem_nhds (one_mem _))] with w b ϖ u
  have h := C.sph w x b ϖ u N le_rfl
  have e : finitePlaceInclusion₂ w (GeneralLinearGroup.scalar (Fin N) ϖ) = GeneralLinearGroup.scalar _ (idele w ϖ) := Units.ext <| Matrix.ext fun i j => by
    by_cases h : i = j <;> simp [AdelicRules.localEmbedding_apply, AdelicRules.val_idele, h, diagonal_apply]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO w N) (GeneralLinearGroup.scalar _ ϖ)
  have o {G : Type} [Group G] {H : Subgroup G} {z : G} (c : ∀ g, Commute z g) (f : (MulAction.orbit H (z : G ⧸ H)).Finite) : f.toFinset = {(z : G ⧸ H)} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simp, fun _ m => (f.mem_toFinset.1 m).elim fun g e =>
      e.symm.trans ((congrArg QuotientGroup.mk (c g).eq.symm).trans (QuotientGroup.mk_mul_of_mem _ g.2))⟩
  rw [show RamanujanSelberg.blockScalarDiagonal N ϖ = GeneralLinearGroup.scalar (Fin N) ϖ from Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal]), o (commute_scalar ϖ), Finset.sum_singleton,
    hg, AdelicRules.localEmbedding_mul₅, map_mul, Module.End.mul_apply, b g g.2, e, hω] at h
  exact smul_left_injective ℂ x0 h

omit wt in
theorem hop_singleton {F δ : Type} [Field F] [CharZero F] [Fintype δ] [DecidableEq δ] (x : FiniteAdelicGeneralLinear₂ K N) (e : F) (η : AdelicCochain K N F δ) :
    (fun t a => η t (a * x)) - e • η = hop {()} (fun _ => x) e η := by ext; simp [heckeOperator_apply₂]

omit wt in
theorem central_global {F δ : Type} [Field F] [CharZero F] [Fintype δ] [DecidableEq δ] {L : Level K N F δ} {η H} (h : IsClass L.IsCo H η)
    (n : ¬ Exact L.IsCo η) (y : Kˣ) {c : F}
    (k : Exact L.IsCo ((fun t a => η t (a * GeneralLinearGroup.scalar _ (y.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom))) - c • η)) : c = 1 := by
  have e : iK K N (GeneralLinearGroup.scalar _ y) = GeneralLinearGroup.scalar _ (y.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) :=
    Units.ext (diagonal_map (map_zero _))
  have := (exacts L).sub_mem (exact_central h.mem h.closed (commute_scalar y) (by rw [e]; exact commute_scalar _)) k
  rw [← hop_singleton, e, sub_sub_sub_cancel_left, ← sub_smul] at this
  exact by_contra fun e => n (((exacts L).smul_mem_iff (sub_ne_zero.2 e)).1 this)

theorem exists_central : ∃ z, IsCentral Q.ι f z ∧ ∀ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (ϰ : U →* ℂ_[p]ˣ), IsLocallyConstant ϰ →
    ∀ η, IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η →
    ∀ y, Exact (X.level 𝒱 hU ϰ).IsCo ((fun t a => η t (a * GeneralLinearGroup.scalar _ y)) - (z y : ℂ_[p]) • η) := by
  obtain ⟨C⟩ := nonempty_cuspClassData_zero X wt
  obtain ⟨v⟩ := nonempty_finitePlace K
  obtain ⟨ω, sm, hω⟩ := exists_omega C.irr C.smooth v C.adm
  have ex {F : Type} [NormedField F] (ι : ℂ →+* F) (a : (FiniteAdeles₈ K)ˣ →ₜ* Fˣ) : ∃ z : (FiniteAdeles₈ K)ˣ →ₜ* Fˣ, ∀ y, (z y : F) = a y * ι (ω y) :=
    ⟨a * ⟨_, continuous_of_continuousAt_one (ι.toMonoidHom.comp ω).toHomUnits
      (EventuallyEq.continuousAt (y := 1) (sm.mono fun y h => Units.ext (by simp [h])))⟩, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := ex Q.ι (algebraicIdeleCharacter X fun _ => ThetaComparison.deg 𝒱 0)
  refine ⟨z, (and_iff_right_of_imp fun H => ⟨fun y => ?_, ?_⟩).2 fun U hU ϰ sm η hη y => ?_⟩
  rotate_left
  · obtain ⟨x, x0⟩ := exists_ne C.irr
    obtain ⟨U, le, hU, -⟩ := exists_neat_product_subgroup (C.smooth x) v
    obtain ⟨η, h, n⟩ := C.exists_class (fits_one X 𝒱 hU) (twists_one X 𝒱 _) x0 le
    exact Units.ext (central_global h n y (H U hU 1 (.const 1) η h _))
  · filter_upwards [eventually_tame X, omega_unif C hω] with w a b ϖ u
    rw [hz, wt.2.1, b ϖ u, algebraicIdeleCharacter_idele_eq_one X a, one_mul]
  · obtain ⟨_, h₁, fin⟩ := exists_finer X 𝒱 hU sm
    have e := rep_scalar X 𝒱 y⁻¹
    rw [map_inv] at e
    rw [hop_singleton]
    exact C.exact_heckeOperator₂ (e' := ω y) (fits_one X 𝒱 h₁) (twists_one X 𝒱 _) fin hη (isCo_central hη.mem y _) (Units.ne_zero _)
      (fun _ _ => e) (by simp [hz]) (.of_forall fun _ _ _ => commute_scalar _ _) fun z _ => by simp [hω]

end ArtinSoluble.L.Op.Cl
