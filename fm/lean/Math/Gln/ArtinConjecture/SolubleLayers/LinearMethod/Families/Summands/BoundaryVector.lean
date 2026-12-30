import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.NebentypusDependence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.BoundaryVector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.IntegralClass
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Op.OperatorSummands
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open Loc AdelicRules
open ZetaEigenvalues (bd)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {Γ : Type} [CommGroup Γ] [Fintype Γ] {S : Set (RamanujanSelberg.Pl K)}

theorem norm_le_of_map {E F : Type} [NormedField E] [NormedField F] (f : E →+* F) (c : Continuous f) {x} (h : ‖f x‖ ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! n
  have := (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := x⁻¹) (by simpa using inv_lt_one_of_one_lt₀ n))
  simp only [Function.comp_def, map_pow, map_zero, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, map_inv₀, norm_inv] at this
  exact h.not_gt ((inv_lt_one₀ (by simpa using one_pos.trans n)).1 this)

theorem cc_sum {G I : Type} [TopologicalSpace G] {Φ : I → G → ℂ_[p]} (h : ∀ i, IsCc (Φ i)) (c : I → ℂ_[p]) (s : Finset I) :
    IsCc fun g => ∑ i ∈ s, c i * Φ i g := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ IsCc (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨.const _, .zero⟩ fun i _ => ⟨(h i).1.comp (c i * ·), (h i).2.mul_left⟩

theorem cc_smul {G V : Type} [TopologicalSpace G] [AddCommGroup V] [Module ℂ_[p] V] {Φ : G → ℂ_[p]} {s} (h : IsCc Φ ∧ Φ.support ⊆ s) (v : V) :
    IsCc (Φ · • v) ∧ (Φ · • v).support ⊆ s :=
  ⟨⟨h.1.1.comp (· • v), h.1.2.comp_left (g := (· • v)) (zero_smul _ _)⟩, fun _ n => h.2 (left_ne_zero_of_smul n)⟩

theorem cc_spread {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {N} {Φ : GL (Fin N) 𝒦 → ℂ_[p]} (h : IsCc Φ) (w) : IsCc (spread w Φ) := 
  cc_sum (fun z => by simpa only [mul_one] using ZetaEigenvalues.cc_tr h (GeneralLinearGroup.scalar _ z⁻¹) 1) w w.support

theorem testVector_spread_single {𝔈 : Curve p} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {F : Model 𝔈 𝒦} {N} {𝒱 : Weight N} {s χ} (pos : F.PosOn s 𝒱 χ)
    {Φ : GL (Fin N) 𝒦 → ℂ_[p]} (h : IsCc Φ) (w u v α) :
    Vec.tf F 𝒱 s χ (spread w fun g => Φ g • Matrix.single v u 1) α = F.t s 𝒱 χ (spread w Φ) α u v := by
  have (M : 𝒱.End 𝒦 ℂ_[p]) (i j) : (fun k => spread w (Φ · • M) k i j) = M i j • spread w Φ := by
    ext; simp [spread, Finsupp.sum, Matrix.sum_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  simp only [Vec.tf, this, Vec.TwoAux.tM_smul_of_isCc pos (cc_spread h w)]
  simp [Matrix.single_apply, ite_and, Model.t]

section
variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {N : ℕ} (X : Frame Q K 𝒦) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {κ : U →* Γ} (𝒱 : Weight N)

def localToAdelicGL₃ (v : P) : GL (Fin N) (𝒦 v) →* FiniteAdelicGeneralLinear₂ K N := .comp (.mk' (finitePlaceInclusion₂ (X.pl v)) localEmbedding_mul₅) (GeneralLinearGroup.map (X.iso v).symm.toRingHom)

theorem continuous_symm (v) : Continuous (X.iso v).symm := (X.iso v).toEquiv.continuous_symm_iff.2 (X.homeo v).isOpenMap

theorem continuous_localToAdelicGL (v) : Continuous (localToAdelicGL₃ (N := N) X v) := (continuous_localEmbedding₅ _).comp (.units_map _ (continuous_id.matrix_map (continuous_symm X v)))

theorem jv_map_proj_eq_part (v) (a : FiniteAdelicGeneralLinear₂ K N) : localToAdelicGL₃ X v (a.map (X.π v)) = part {X.pl v} a := by
  rw [← localEmbedding_cpt_eq_part, ZetaEigenvalues.map_π]; exact congrArg (finitePlaceInclusion₂ _) (Units.ext (Matrix.ext fun _ _ => (X.iso v).symm_apply_apply _))

theorem rep_eq (a : FiniteAdelicGeneralLinear₂ K N) : X.rep 𝒱 a = ZetaOperatorExistence.sigmaTensorMatrix fun v => 𝒱.loc (1 : _ →ₜ* ℂ_[p]ˣ) (a.map (X.π v)) :=
  ((ZetaEigenvalues.tensor_local_eq_character_smul_rep X (χ := 1) a).trans (one_smul ℂ_[p] _)).symm

open Classical in
variable (κ) in
def one (v : P) (c : Γ) (g : GL (Fin N) (𝒦 v)) : ℂ_[p] := if ∃ h : localToAdelicGL₃ X v g ∈ U, (κ ⟨_, h⟩)⁻¹ = c then 1 else 0

theorem sum_one (γ : Γ →* ℂ_[p]ˣ) (v g) : nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g) = ∑ c, γ c * one X κ v c g := by
  classical
  by_cases m : localToAdelicGL₃ X v g ∈ U <;> simp [one, m, ZetaEigenvalues.nebentypusIndicator_of_mem₂, ZetaEigenvalues.nebentypusIndicator_of_not_mem]

theorem mem_of_one {v c g} (n : one X κ v c g ≠ 0) : localToAdelicGL₃ X v g ∈ U := by_contra fun m => n (by simp [one, m])

variable (h : IsNebentypus p S κ)
include h

theorem IsNebentypus.level (γ : Γ →* ℂ_[p]ˣ) : (X.level 𝒱 h.neat (γ.comp κ)).IsStd p S (γ.comp κ) := h.std γ _ fun u e =>
  congrArg ((γ (κ u) : ℂ_[p]) • ·) <| show X.rep 𝒱 u = 1 by
    rw [← (X.rep 𝒱).map_one, ← e, rep_eq, rep_eq]; simp only [ZetaEigenvalues.map_part, ZetaEigenvalues.pl_not_mem_tame, if_false, map_one]

theorem cc_one (v c) : IsCc (one X κ v c) ∧ (one X κ v c).support ⊆ Vec.cpt (𝒦 v) N := by
  have le {g} (m : localToAdelicGL₃ X v g ∈ U) (i j) : ‖g.val i j‖ ≤ 1 := norm_le_of_map (X.iso v).symm.toRingHom (continuous_symm X v)
    ((StandardTests.mem_maximalCompact_iff_val_and_inv_mem.1 (Set.mem_of_eq_of_mem (component_localEmbedding₃ (g.map (X.iso v).symm.toRingHom)).symm (h.le _ m _))).1 i j)
  have det {g} (m : localToAdelicGL₃ X v g ∈ U) : ‖g.det.val‖ ≤ 1 := by
    rw [GeneralLinearGroup.val_det_apply, det_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => by
      rw [norm_units_zsmul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => le m _ _
  have sub : (one X κ v c).support ⊆ Vec.cpt (𝒦 v) N := fun g n => by
    have m := mem_of_one X n
    have := det (g := g⁻¹) (by rwa [map_inv, inv_mem_iff])
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this
    exact ⟨le m, (det m).antisymm this⟩
  have : R1Space (GL (Fin N) (𝒦 v)) := T2Space.r1Space
  refine ⟨⟨?_, .of_support_subset_isCompact Vec.RationalInterpolation.isCompact_cpt sub⟩, sub⟩
  have o := h.smooth.inv.isClopen_fiber c
  have o : IsClopen _ := ⟨(U.isClosed_of_isOpen h.neat.isOpen).isClosedMap_subtype_val _ o.1, h.neat.isOpen.isOpenMap_subtype_val _ o.2⟩
  convert (LocallyConstant.charFn ℂ_[p] o).isLocallyConstant.comp_continuous (continuous_localToAdelicGL X v) using 1
  classical ext g; simp [one, LocallyConstant.coe_charFn, Set.indicator_apply]

theorem prod_nebentypusIndicator (ϰ : U →* ℂ_[p]ˣ) (a : FiniteAdelicGeneralLinear₂ K N) : ∏ v, nebentypusIndicator U ϰ (localToAdelicGL₃ X v (a.map (X.π v))) = nebentypusIndicator U ϰ (part (tame p K)ᶜ a) := by
  rw [← X.range_place, ← Set.image_univ, ← Finset.coe_univ]
  induction (Finset.univ : Finset P) using Finset.induction with
  | empty => simp
  | insert v T n ih =>
    have d : Disjoint {X.pl v} (X.pl '' T) := by simpa
    rw [Finset.prod_insert n, ih, jv_map_proj_eq_part, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, part_union d, BoundaryVectorOperator.nebentypusIndicator_mul]
    exact fun m => by simpa only [map_mul, part_part, Set.inter_self, d.inter_eq, part_empty, mul_one] using h.prod {X.pl v} _ m

theorem exists_open (v : P) : ∃ O : OpenSubgroup (𝒦 v)ˣ, ∀ u ∈ O, (∀ ω, mass N (.single u 1) ω = ω u) ∧
    ∀ γ : Γ →* ℂ_[p]ˣ, spread (.single u 1) (fun g => nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g)) = fun g => nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g) := by
  let O : OpenSubgroup (FiniteAdelicGeneralLinear₂ K N) := ⟨κ.ker.map U.subtype, h.neat.isOpen.isOpenMap_subtype_val _ (h.smooth.isOpen_fiber 1)⟩
  let b := Module.finBasis ℚ_[p] (𝒦 v)
  have c : Continuous (Algebra.norm ℚ_[p] (S := 𝒦 v)) :=
    (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional.matrix_det.congr fun x => (Algebra.norm_eq_matrix_det b x).symm
  refine ⟨(O.comap _ (continuous_localToAdelicGL X v)).comap (GeneralLinearGroup.scalar _) (.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal) ⊓
    ⟨(normHom.toMonoidHom.comp ((Algebra.norm ℚ_[p]).comp (Units.coeHom _))).ker, ?_⟩, fun u a => ⟨fun ω => ?_, fun γ => ?_⟩⟩
  · convert (IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage (c.comp Units.continuous_val); ext; simp
  · have b : ‖Algebra.norm ℚ_[p] u.val‖ = 1 := a.2
    rw [Padic.norm_eq_zpow_neg_valuation (by simp), zpow_eq_one_iff_right₀ (by simp) (mod_cast (Fact.out : p.Prime).ne_one)] at b
    simp [mass, neg_eq_zero.1 b]
  · obtain ⟨x, k, e⟩ : ∃ x : U, κ x = 1 ∧ x.1 = localToAdelicGL₃ X v (GeneralLinearGroup.scalar _ u) := a.1
    ext g
    rw [spread, Finsupp.sum_single_index (by simp), one_smul, map_mul, map_inv, map_inv, ← e, ← Subgroup.coe_inv, ZetaEigenvalues.nebentypusIndicator_mul₂ (.inl x⁻¹.2), BoundaryVectorOperator.nebentypusIndicator_coe]
    simp [k]

theorem t_spread {F : ∀ v, Model 𝔈 (𝒦 v)} {s χ} (pos : ∀ v, (F v).PosOn s 𝒱 (.comp χ (X.inc v))) (γ : Γ →* ℂ_[p]ˣ) (w : ∀ v, (𝒦 v)ˣ →₀ ℂ_[p]) (α) :
    X.t F s 𝒱 χ (fun v => spread (w v) fun g => nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g)) α =
      ∑ c : P → Γ, (γ (∏ v, c v) : ℂ_[p]) • X.t F s 𝒱 χ (fun v => spread (w v) (one X κ v (c v))) α := by
  have e (v) : (spread (w v) fun g => nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g)) = ∑ c, (γ c : ℂ_[p]) • spread (w v) (one X κ v c) := by
    ext; simp only [spread, sum_one, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_left_comm]
  have cc (v c) := cc_spread (cc_one X h v c).1 (w v)
  have (v : P) := ((pos v).t_sum .univ (Φ := fun c => (γ c : ℂ_[p]) • spread (w v) (one X κ v c)) fun c _ =>
    ⟨(cc v c).smooth.comp (_ * ·), (cc v c).compact.mul_left⟩).2
  ext
  simp only [Frame.t, Op.tprod, e, this, (pos _).t_smul (cc _ _), of_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib, map_prod, Units.coe_prod]

end

theorem exists_entry {P d δ : Type} [Fintype P] [DecidableEq P] {I : P → Type} [Fintype (∀ v, Γ × (I v → d) × (I v → d))] [Fintype ((Σ v, I v) → d)]
    (A : Matrix δ ((Σ v, I v) → d) ℂ_[p]) (A' : Matrix ((Σ v, I v) → d) δ ℂ_[p]) (j : (P → Γ) × δ × δ) :
    ∃ x : (∀ v, Γ × (I v → d) × (I v → d)) → ℂ_[p], ∀ M : ∀ v, Γ → Matrix (I v → d) (I v → d) ℂ_[p],
      ∑ i, x i * ∏ v, M v (i v).1 (i v).2.1 (i v).2.2 = (A * ZetaOperatorExistence.sigmaTensorMatrix (fun v => M v (j.1 v)) * A') j.2.1 j.2.2 := by
  classical
  refine ⟨fun i => ∑ u : (Sigma I → d) × (Sigma I → d), if i = fun v => (j.1 v, (u.2 ⟨v, ·⟩), (u.1 ⟨v, ·⟩)) then A j.2.1 u.2 * A' u.1 j.2.2 else 0, fun M => ?_⟩
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  simp [Fintype.sum_prod_type, mul_apply, ZetaOperatorExistence.sigmaTensorMatrix, Finset.sum_mul, mul_right_comm]

set_option maxHeartbeats 800000 in
open Fam Classical in
theorem exists_vec {B : Base p} [IsIso B] (𝔰 : Source B) {W : Basic} (hW : 0 < W.κ) {L : LimitField p} [B.Over L.toSubgroup] (S₀ : Set (Place p))
    [Fact (IsLevel L.toSubgroup S₀)] (s : Bool) {ν : Fam.Ch L} (fix : IsFix ν) (C : Coef p) (hν : ∀ g, (ν g : ℂ_[p]) ∈ C.Br) [Algebra B.F₀ K]
    (X : Op.Frame 𝔰.Q K fun v : B.PrimesAboveP L => v.K) {U : Subgroup (FiniteAdelicGeneralLinear₂ K W.N)} {κ : U →* Γ} (h : IsNebentypus p S κ) {δ : Type} [Fintype δ] [DecidableEq δ] {b}
    {V : FiniteAdelicGeneralLinear₂ K W.N → Matrix δ δ ℂ_[p]} (int : ∀ g ∈ U, ∀ i j, V g i j ∈ C.Br) (c : Conj b V (X.rep (𝔰.𝒱 W))) :
    ∃ (r : ℕ) (a : (B.PrimesAboveP L → Γ) × δ × δ → _ → (Fam.edge B L S₀).𝔸 C.Br), (∀ j, Bdry.Null r (a j)) ∧
      (Fam.edge B L S₀).Far fun n d => ∀ (z : Roots p ℂ_[p]) χ, χ = (Fam.edge B L S₀).θ z n * d → ∀ χ' : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ,
        (∀ v, χ'.comp (X.inc v) = B.comp v.emb (Fam.tw ν χ)) → (∀ v : B.PrimesAboveP L, (𝔰.F v.K).PosOn s (𝔰.𝒱 W) (χ'.comp (X.inc v))) → ∀ γ : Γ →* ℂ_[p]ˣ,
        letI Λ := X.level (𝔰.𝒱 W) h.neat (γ.comp κ)
        ∃ Φ, IsCor Λ Λ (X.cor (𝔰.𝒱 W) (γ.comp κ) Φ) ∧ (∀ v, IsCc (Φ v)) ∧
          (∀ α i j, (c.A * X.t (fun v : B.PrimesAboveP L => 𝔰.F v.K) s (𝔰.𝒱 W) χ' Φ α * c.A') i j =
            ∑ e : B.PrimesAboveP L → Γ, γ (∏ v, e v) * (Fam.edge B L S₀).val C.Br.subtype (a (e, i, j) α) χ) ∧
          (∀ j, Loc.Null fun α => (Fam.edge B L S₀).val C.Br.subtype (a j α) χ) ∧
          ∀ f z (ω : ∀ v : B.PrimesAboveP L, Chars v.Kˣ ℂ_[p]), ArtinGalois.Z.HasWeights₂ f K (fun _ => (𝔰.𝒱 W).wt) → IsCentral 𝔰.Q.ι f z →
            (∀ v u, (z (X.inc v u) : ℂ_[p]) = ω v u * ((∏ σ, embIn ℂ_[p] σ u.val) * (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u.val).valuation)) ^ W.N.choose 2) →
            ∀ η, IsClass Λ.IsCo (fun w => (eulerAt K f w).map 𝔰.Q.ι) η → hecke U (X.cor (𝔰.𝒱 W) (γ.comp κ) Φ) η -
              (∏ v : B.PrimesAboveP L, (𝔰.values W).u v.K s (ω v) n (B.comp v.emb (Fam.tw ν χ)))⁻¹ • η ∈ bd Λ := by
  have sum : ∑ i, (𝔰.𝒱 W).wt i = 0 := by
    rw [← CharZero.eq_neg_self_iff, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have : (i.rev.1 + i.1 : ℤ) = 2 * W.b := by (have : W.N = 2 * W.b + 1 := rfl); rw [Fin.val_rev]; omega
    simp only [𝔰.basic W hW _, Fin.revPerm_apply, Fin.rev_rev, Basic.wt, Basic.top, Nat.cast_mul]; linear_combination W.κ * this
  choose O hO using exists_open X h
  choose x hx using exists_entry (Γ := Γ) c.A c.A'
  have cc := cc_one X h
  obtain ⟨r, a, null, far⟩ := exists_boundary 𝔰 W hW S₀ s fix C hν O (I := fun v => Γ × (Emb p v.K → (𝔰.𝒱 W).d) × (Emb p v.K → (𝔰.𝒱 W).d))
    (fun v i g => one X κ v i.1 g • Matrix.single i.2.2 i.2.1 (1 : ℂ_[p])) (fun v i => cc_smul (cc v i.1) _) x fun j k => by
    have e := hx j fun v e => one X κ v e (k v) • (𝔰.𝒱 W).loc (1 : _ →ₜ* ℂ_[p]ˣ) (k v)⁻¹
    simp only [Vec.coef, Matrix.smul_mul, trace_smul, trace_single_mul, one_smul]
    obtain ⟨g, hg⟩ : ∃ g : FiniteAdelicGeneralLinear₂ K W.N, ∀ v, g.map (X.π v) = k v := let ⟨l, _, e⟩ := ZetaEigenvalues.exists_lift (N := W.N) X; ⟨_, (e k).2⟩
    rw [show ZetaOperatorExistence.sigmaTensorMatrix (fun v => one X κ v (j.1 v) (k v) • (𝔰.𝒱 W).loc (1 : _ →ₜ* ℂ_[p]ˣ) (k v)⁻¹) =
        (∏ v, one X κ v (j.1 v) (k v)) • X.rep (𝔰.𝒱 W) (part (tame p K)ᶜ g)⁻¹ by
      simp only [rep_eq, map_inv, ZetaEigenvalues.map_part, Set.mem_compl_iff, ZetaEigenvalues.pl_not_mem_tame, not_false_eq_true, if_true, hg]
      exact Matrix.ext fun _ _ => Finset.prod_mul_distrib, Matrix.mul_smul, Matrix.smul_mul] at e
    simp only [Matrix.smul_apply] at e
    rw [e]
    by_cases z : ∏ v, one X κ v (j.1 v) (k v) = 0
    · rw [z, zero_smul]; exact zero_mem _
    have m : part (tame p K)ᶜ g ∈ U := by_contra fun n => by
      obtain ⟨v, m, e⟩ := Finset.prod_eq_zero_iff.1 ((prod_nebentypusIndicator X h 1 g).trans (ZetaEigenvalues.nebentypusIndicator_of_not_mem n))
      rw [hg, ZetaEigenvalues.nebentypusIndicator_of_mem₂ (mem_of_one X (Finset.prod_ne_zero_iff.1 z v m))] at e
      exact Units.ne_zero _ e
    rw [c.eq _ (h.le _ (inv_mem m))]
    exact mul_mem (prod_mem fun v _ => by unfold one; split_ifs <;> simp) (mul_mem (witt_le C (c.witt _)) (int _ (inv_mem (inv_mem m)) _ _))
  refine ⟨r, a, null, far.mono fun n d _ far z χ hχ χ' loc pos γ => ?_⟩
  obtain ⟨w, ms, val⟩ := far z fun v => by rw [← hχ, ← loc]; exact pos v
  rw [← hχ] at ms val
  replace val (j α) : (Fam.edge B L S₀).val C.Br.subtype (a j α) χ =
      (c.A * X.t (fun v : B.PrimesAboveP L => 𝔰.F v.K) s (𝔰.𝒱 W) χ' (fun v => spread (w v) (one X κ v (j.1 v))) α * c.A') j.2.1 j.2.2 := by
    refine (val j α).trans (.trans (Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun v _ => ?_))
      (hx j fun v e => (𝔰.F v.K).t s (𝔰.𝒱 W) (χ'.comp (X.inc v)) (spread (w v) (one X κ v e))
        (subPole (fun i => (⟨v, i⟩ : Idx (fun v : B.PrimesAboveP L => 𝔰.F v.K) W.N)) α)))
    rw [← loc]; exact testVector_spread_single (pos v) (cc v _).1 _ _ _ _
  have cor := X.cor_spread (Φ := fun v g => nebentypusIndicator U (γ.comp κ) (localToAdelicGL₃ X v g)) sum (h.level X _ γ) (prod_nebentypusIndicator X h _)
  refine ⟨_, (cor w).1, fun v => cc_spread (by simp only [sum_one]; exact cc_sum (fun e => (cc v e).1) _ _) _, fun α i j => ?_, fun j => ?_,
    fun f z ω wt cen rel η cl => ?_⟩
  · simp only [t_spread X _ h pos, val, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · simp only [val]
    exact (Continuous.tendsto' (f := fun t : Matrix (AllEmbeddings (fun v : B.PrimesAboveP L => v.K) → (𝔰.𝒱 W).d) (AllEmbeddings (fun v : B.PrimesAboveP L => v.K) → (𝔰.𝒱 W).d) ℂ_[p] => (c.A * t * c.A') j.2.1 j.2.2)
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem _ _) 0 0 (by simp)).comp ZetaEigenvalues.null_t
  have key (w) := (Submodule.Quotient.eq (bd (X.level (𝔰.𝒱 W) h.neat (γ.comp κ)))).2 ((cor w).2 f z ω wt cen rel η cl)
  simp only [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul] at key ⊢
  rw [key]
  by_cases ne : Submodule.Quotient.mk (p := bd (X.level (𝔰.𝒱 W) h.neat (γ.comp κ))) η = 0
  · rw [ne, smul_zero, smul_zero]
  refine congrArg (· • _) (eq_inv_of_mul_eq_one_left (Finset.prod_mul_distrib.symm.trans (Finset.prod_eq_one fun v _ => ms v _ fun u m => ?_)))
  have e (u : ∀ v, O v) := key fun v => .single (u v) 1
  simp only [hO _ _ (SetLike.coe_mem _)] at e
  have := smul_left_injective ℂ_[p] ne ((e (Pi.mulSingle v ⟨u, m⟩)).symm.trans (e 1))
  rw [Fintype.prod_eq_single v fun _ n => by simp [n]] at this
  simpa using this

end ArtinSoluble.L.Op.OperatorSummands
