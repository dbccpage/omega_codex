import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.Commutation
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) [Algebra (Witt p) R] {L : Level K N R δ} {L' : Level K N R δ'} {A : Aux p K} {ϰ : L.U →* Rˣ} {ϰ' : L'.U →* Rˣ} {χ : (FiniteAdeles₈ K)ˣ →* R}

theorem Level.IsStd.isReg (h : L.IsStd p A.S ϰ) : IsReg A.cut A.S (A.fn ϰ) := StandardTests.isReg h

theorem Level.isStd_of_isLevelK {S : Set (RamanujanSelberg.Pl K)} (hS : S.Finite) (h : ArtinGalois.Z.IsLevelK S L.U ϰ)
    (hσ : ∀ u : L.U, part (tame p K) u.1 = u.1 → L.σ u = (ϰ u : R) • 1) : L.IsStd p (S ∩ tame p K) ϰ := by
  obtain ⟨J, J', o, f, -, m, t⟩ := h
  refine ⟨fun u h w => (o w).2.1 ((m u).1 h w), fun T u h => (m _).2 fun w => ?_, fun a h => ⟨⟨_, (m _).2 fun w => ?_⟩, rfl, t _ fun w s => ?_⟩,
    (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, hσ⟩
  · rw [AdelicRules.cpt_part]; split_ifs; exacts [(m u).1 h w, one_mem _]
  · rw [AdelicRules.cpt_part]; split_ifs with k; exacts [(f w fun s => k.2 ⟨s, k.1⟩).ge (h w), one_mem _]
  · rw [AdelicRules.cpt_part, if_neg fun k => k.2 ⟨s, k.1⟩]; exact one_mem _
  have c (w) : Tendsto (fun v : L.U => cpt w (u⁻¹ * v).1) (𝓝 u) (𝓝 1) :=
    have c : Continuous (cpt (N := N) w) := .units_map _ (continuous_id.matrix_map (AdelicRules.continuous_ev w))
    (c.comp (continuous_const_mul u⁻¹).subtype_val).tendsto' _ _ (by simp)
  filter_upwards [hS.eventually_all.2 fun w _ => (c w).eventually_mem ((o w).2.2.mem_nhds (J' w).one_mem)] with v h
  rw [← mul_inv_cancel_left u v, ϰ.map_mul, t _ h, mul_one]

theorem Aux.map_fn {R' : Type} [CommRing R'] (j : R →+* R') {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* Rˣ) :
    j ∘ A.fn ϰ = A.fn ((Units.map j.toMonoidHom).comp ϰ) := by
  have e (q : R) : IsUnit q → j (Ring.inverse q) = Ring.inverse (j q) := by
    rintro ⟨u, rfl⟩; rw [Ring.inverse_unit]; exact (Ring.inverse_unit (u.map j.toMonoidHom)).symm
  refine funext fun x => (j.map_mul _ _).trans (congrArg₂ _ ?_ ?_)
  · obtain ⟨u, e⟩ | n := em (∃ u : U, u.1.val = pr A.S x)
    · rw [← e, StandardTests.ext0_nebentypusIndicator_val, StandardTests.ext0_nebentypusIndicator_val]; rfl
    · rw [StandardTests.ext0_nebentypusIndicator_eq_zero _ n, StandardTests.ext0_nebentypusIndicator_eq_zero _ n, j.map_zero]
  · simp only [outside, apply_ite j, StandardTests.smoothing_eq, map_sum, j.map_mul, j.map_pow, j.map_neg, j.map_one, j.map_zero, e _ (StandardTests.isUnit_norm R A), map_natCast]

variable [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R]

theorem Frame.IsVec.isTest {t : Pole p (Idx F N) → Matrix δ' δ R} (ht : X.IsVec L L' χ t) (h : L.IsStd p A.S ϰ) (h' : L'.IsStd p A.S ϰ')
    (e : A.fn ϰ' = A.fn ϰ) (hχ : IsTwist p A.S χ) : X.IsTest L L' A.cut A.S χ (A.fn ϰ') t := by
  refine ⟨h'.isReg, hχ, ht.null, fun u u' x α => ?_⟩
  have z (a : FiniteAdelicGeneralLinear₂ K N) : part (tame p K) (part (tame p K)ᶜ a) = 1 := by rw [AdelicRules.part_part, Set.inter_compl_self, AdelicRules.part_empty]
  rw [StandardTests.fn_right h', e, StandardTests.fn_left h, StandardTests.σ_split h, StandardTests.σ_split h', ← ht.eqv (StandardTests.pt h (tame p K)ᶜ u) (StandardTests.pt h' (tame p K)ᶜ u') (z _) (z _) α]
  simp only [MonoidHom.map_mul, StandardTests.χ_split h hχ, StandardTests.χ_split h' hχ, StandardTests.coe_pt, Frame.act, X.mulMat_part, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have k (a b : Rˣ) (c f : R) : c * (b⁻¹.val * (a⁻¹.val * f)) * (a * b) = f * c := by linear_combination c * f * b⁻¹.val * b * a.inv_mul + c * f * b.inv_mul
  rw [k]

theorem Zeta.sph_std {t : Pole p (Idx F N) → Matrix δ δ R} (ht : X.IsVec L L χ t) (h : L.IsStd p A.S ϰ) (hχ : IsTwist p A.S χ)
    {w : RamanujanSelberg.Pl K} (hw : w ∈ tame p K \ A.S) (y) : NullHtpy L L fun η => sph w y (Z.std A ϰ χ t η) - Z.std A ϰ χ t (sph w y η) := by
  have T := ht.isTest h h rfl hχ
  obtain ⟨c, hc, e, j, a, b⟩ := StandardTests.exists_cor h hw y
  have k {g} (m : g ∈ RamanujanSelberg.KO w N) : χ (part A.Sᶜ (finitePlaceInclusion₂ w g).det) = 1 := by
    obtain ⟨u, e, -⟩ := StandardTests.exists_level_eq_localEmbedding h hw m
    rw [← e, StandardTests.χ_split h hχ, StandardTests.coe_pt, e, StandardTests.part_localEmbedding_of_notMem (Set.notMem_compl_iff.2 hw.1), MonoidHom.map_one, χ.map_one]
  have k {g} : StandardTests.MemDoubleCoset₃ (RamanujanSelberg.KO w N) g y⁻¹ → χ (part A.Sᶜ (finitePlaceInclusion₂ w g).det) = χ (part A.Sᶜ (finitePlaceInclusion₂ w y⁻¹).det) := by
    rintro ⟨_, u, _, v, rfl⟩; simp only [AdelicRules.localEmbedding_mul₅, MonoidHom.map_mul, k u, k v, one_mul, mul_one]
  obtain ⟨D, H⟩ := StandardTests.comm h Z T hc a b (fun _ => StandardTests.part_localEmbedding_of_notMem (Set.notMem_compl_iff.2 hw.1) _) (fun g => j g.out)
      (fun g => (congrArg c (StandardTests.localEmbedding_inv g.out).symm).trans (j _)) fun x => by
    have := congrArg (fun r => (χ (part A.Sᶜ (finitePlaceInclusion₂ w y⁻¹).det) * r) • (1 : Matrix δ δ R)) (StandardTests.gelfand h hw y x)
    simp only [Finset.mul_sum, Finset.sum_smul] at this
    refine (Finset.sum_congr rfl fun g m => ?_).trans (this.trans (Finset.sum_congr rfl fun g m => ?_)) <;> have d := StandardTests.memDoubleCoset_out_of_mem_orbit m
    · rw [← StandardTests.localEmbedding_inv, k d.inv, j, if_pos d, one_smul]
    · rw [← StandardTests.localEmbedding_inv, k d, j, if_pos (inv_inv y ▸ d.inv), one_smul]
  exact ⟨D, fun η m => by simpa only [Zeta.std, e η m, e _ (Z.isCo_op T η)] using H η m⟩

theorem Zeta.hecke_std {t : Pole p (Idx F N) → Matrix δ δ R} (ht : X.IsVec L L χ t) (h : L.IsStd p A.S ϰ) (hχ : IsTwist p A.S χ)
    {c} (hc : IsCor L L c) (supp : ∀ x, c x ≠ 0 → part A.Sᶜ x ∈ L.U) (scalar : ∀ x, ∃ r : R, c (part A.S x) = r • 1) :
    NullHtpy L L fun η => hecke L.U c (Z.std A ϰ χ t η) - Z.std A ϰ χ t (hecke L.U c η) := by
  have e (x : FiniteAdelicGeneralLinear₂ K N) : (part A.S x)⁻¹ * x = part A.Sᶜ x := inv_mul_eq_of_eq_mul (AdelicRules.part_mul_compl A.S x).symm
  obtain ⟨s, a⟩ := StandardTests.exists_reps L.neat.isOpen hc.compact (part A.S) fun x n => by rw [e]; exact supp x n
  obtain ⟨s', b⟩ := StandardTests.exists_reps (c := (c ·⁻¹)) L.neat.isOpen (hc.compact.comp_homeomorph (.inv _)) (part A.S) fun x n => by
    rw [e, ← L.U.inv_mem_iff, ← MonoidHom.map_inv]; exact supp _ n
  choose r hr using scalar
  refine StandardTests.comm h Z (ht.isTest h h rfl hχ) hc a b (fun x => by rw [AdelicRules.part_part, (Set.disjoint_compl_left_iff_subset.2 A.sub).inter_eq, AdelicRules.part_empty])
    hr (r' := (r ·⁻¹)) (fun x => by rw [← MonoidHom.map_inv, hr]) fun x => ?_
  have i (x : AdelicMatrix K N) : pr A.S (pr A.S x) = pr A.S x := by rw [AdelicRules.adelicProj_adelicProj, Set.inter_self]
  have σ (u : L.U) (e : part A.S u.1 = u.1) := h.σ_eq u (by rw [← e, AdelicRules.part_part, Set.inter_eq_right.2 A.sub])
  have E := StandardTests.sum_nebentypusIndicator_left_eq_right ϰ a b (pr A.S) (fun _ => Units.ext (i _)) (i x) fun u z e => by
    rw [(StandardTests.cor_mul hc u z).1, (StandardTests.cor_mul hc u z).2, σ u e, σ u⁻¹ (by rw [Subgroup.coe_inv, MonoidHom.map_inv, e])]; simp
  have o (x : AdelicMatrix K N) : (outside p A.S A.q' x : R) = outside p A.S A.q' (pr A.Sᶜ x) := by
    classical simp +contextual only [StandardTests.outside_eq, AdelicRules.map_pr, Set.mem_compl_iff, A.notMem, Set.mem_diff, Set.mem_insert_iff, not_or, not_false_eq_true, if_true]
  have f (x) : A.fn ϰ x = outside p A.S A.q' (pr A.Sᶜ x) * ext0 (nebentypusIndicator L.U ϰ) (pr A.S x) := by rw [Aux.fn, o, mul_comm]
  simp only [← MonoidHom.map_inv, Units.coe_map] at E ⊢
  simp only [AdelicRules.det_part, AdelicRules.part_part, Set.compl_inter_self, AdelicRules.part_empty, χ.map_one, one_mul, mul_one, f, MonoidHom.map_mul, AdelicRules.adelicProj_adelicProj, Set.inter_self,
    AdelicRules.adelicProj_empty, mul_smul, ← Finset.smul_sum, E]

end ArtinSoluble.L.Op
