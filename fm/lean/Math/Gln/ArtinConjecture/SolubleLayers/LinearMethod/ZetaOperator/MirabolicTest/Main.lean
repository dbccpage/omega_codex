import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.TestFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.MirabolicTest.Conductor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ToralForms.BoundedLevel
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.MirabolicTest
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole)
open Loc AdelicRules
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {X : Frame Q K 𝒦} {𝒱 : Weight N} {A : Aux p K} {𝔫 : RamanujanSelberg.Pl K → ℕ}
  {U U' U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {hU' : IsNeat U'} {S T : Set (RamanujanSelberg.Pl K)} {w : RamanujanSelberg.Pl K} {a : FiniteAdelicGeneralLinear₂ K N}
  {f f' : Z.Form} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} {η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {ϖ : (w.adicCompletion K)ˣ} {j : ℕ}

theorem part_localEmbedding_of_mem (h : w ∈ T) (g : GL (Fin N) _) : part T (finitePlaceInclusion₂ w g) = finitePlaceInclusion₂ w g := by rw [← component_localEmbedding₃ g, localEmbedding_cpt_eq_part, part_part, Set.inter_singleton_of_mem h]

theorem isCo_heckeOperator_of_invariant {E δ : Type} [Field E] [CharZero E] [Fintype δ] [DecidableEq δ] {L : Level K N E δ} {η c} (h : L.IsCo η) (le : ∀ u ∈ L.U, cpt w u ∈ K1 w N c)
    (inv : ∀ g ∈ K1 w N c, ∀ t a, η t (a * finitePlaceInclusion₂ w g) = η t a) (y) (e : E) : L.IsCo (Cl.hop (reps c y) (finitePlaceInclusion₂ w) e η) := by
  refine ⟨by ext1; simp [Cl.heckeOperator_apply₂, h.nil], by simp [Cl.heckeOperator_apply₂, mul_assoc, h.left], fun u t a => ?_⟩
  simp only [Cl.heckeOperator_apply₂, sub_vecMul, smul_vecMul, h.right]
  have i (g k) (m : k ∈ K1 w N c) : η t (a * finitePlaceInclusion₂ w (g * k)) = η t (a * finitePlaceInclusion₂ w g) := by rw [localEmbedding_mul₅, ← mul_assoc, inv k m]
  rw [← sum_reps_mul (f := fun g => η t (a * finitePlaceInclusion₂ w g)) i (le u u.2), sum_vecMul]
  refine congrArg (· - _) (Finset.sum_congr rfl fun g _ => ?_)
  rw [mul_assoc, Cl.mul_localEmbedding, ← mul_assoc, h.right, i _ _ (inv_mem (le u u.2))]

theorem cl_exact {δ : Type} [Fintype δ] [DecidableEq δ] {V : GL (Fin N) K →* Matrix δ δ ℂ} (D : Cl.Cu V f) (hU : IsNeat U) {θ}
    (k : IsClass (IsComplexCochain V U) (eulerAt K f) θ) {I : Type} {s : Finset I} {x e} (h : IsComplexCochain V U (Cl.hop s x e θ) ∧ Exact (IsComplexCochain V U) (Cl.hop s x e θ)) :
    ∑ i ∈ s, D.ρ (x i) (D.cl θ) = e • D.cl θ := by
  simpa [Cl.hop, D.smul _ hU _ k, sub_eq_zero] using (D.ker _ hU _ ⟨h.1, fun t l => by ext1; simp [Cl.heckeOperator_apply₂, k.deg t l],
    by rw [Cl.coboundary_hop_comm, k.closed, map_zero], .of_forall fun _ _ _ _ _ => ⟨0, h.2⟩⟩).2 h.2

theorem rep_localEmbedding_inv_eq_pow_smul_one (h : X.IsSmoothHeckeCharacter χ χ₀) (tw : IsTwist p S (toChar χ)) (hw : w ∈ tame p K \ S) (u : RamanujanSelberg.Unif w ϖ) (l : j ≤ N) {y : GL (Fin N) _}
    (d : ZetaEulerProduct.dg y = ZetaEulerProduct.dg (RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) _)) : ZetaEigenvalues.T X 𝒱 χ₀ (finitePlaceInclusion₂ w y)⁻¹ = (χ (idele w ϖ) : ℂ_[p]) ^ j • 1 := by
  have e (g : GL (Fin N) _) : part (tame p K \ S) (finitePlaceInclusion₂ w g).det = (finitePlaceInclusion₂ w g).det := by rw [← det_part, part_localEmbedding_of_mem hw]
  obtain ⟨z, rfl⟩ : ∃ z, y = RamanujanSelberg.blockScalarDiagonal j ϖ * z := ⟨_, (mul_inv_cancel_left _ _).symm⟩
  rw [ZetaEulerProduct.detOrder_mul₂, add_eq_left] at d
  rw [ZetaEigenvalues.T_apply, Cl.rep_jF_inv_eq_one X 𝒱 hw.1, MonoidHom.map_inv GeneralLinearGroup.det (finitePlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal j ϖ * z)), map_inv, map_inv₀, inv_inv, ← e, ← ZetaEigenvalues.χ_tame h Set.diff_subset, e,
    localEmbedding_mul₅, MonoidHom.map_mul, MonoidHom.map_mul, Cl.det_diagonalElement ϖ l, ← e, tw.unr _ fun v => ?_, mul_one, MonoidHom.map_pow]
  · rfl
  rw [← ev_apply, ev_det]
  obtain rfl | n := eq_or_ne v w
  exacts [by rw [component_localEmbedding₃, ZetaEulerProduct.norm_det, d]; simp, by simp [cpt_jF_of_ne n]]

theorem exists_conductor [IsTotallyComplex K] (A : Aux p K) (std : (X.level 𝒱 hU 1).IsStd p S 1) (wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt) {e} (toral : ∀ v, Fam.ToralAt f v e)
    (cl : IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η) (ne : ¬ Exact (X.level 𝒱 hU 1).IsCo η) :
    ∃ (D : Cl.Cu (complexTwistedRep X.emb 𝒱 0) f) (𝔫 : RamanujanSelberg.Pl K → ℕ), (∀ w, 𝔫 w ≠ 0 → w ∈ tame p K \ A.S) ∧
      (∀ w ∈ tame p K \ A.S, IsCond w D.ρ (𝔫 w) (eulerAt K f w)) ∧ (∀ w ∉ S, 𝔫 w = 0) ∧ ∃ x ≠ 0, lev A 𝔫 U ≤ Cl.stab D.ρ x := by
  obtain ⟨D, cond⟩ := exists_cuspidal_conductor_of_toral (𝒱 := 𝒱) X.emb 0 (by simpa using wt) toral
  choose c cond using cond
  obtain ⟨y, y0, fix⟩ : ∃ y ≠ 0, ∀ u ∈ U, D.ρ u y = y := by
    obtain ⟨ℓ, n⟩ := not_forall.1 (mt (Cl.fits_one X 𝒱 hU).exact_iff.2 ne)
    have k := (Cl.fits_one X 𝒱 hU).isClass_dn ℓ (Cl.twists_one X 𝒱 _) cl
    exact ⟨_, mt (D.ker U hU _ k).1 n, (D.image U hU).le ⟨_, k, rfl⟩⟩
  obtain ⟨x, x0, h⟩ := Tor.exists_fixed D.irr D.smooth (fac A ((tame p K \ A.S).indicator c) U) (fun w => (fac_spec std w).2) fun w => (fac_spec std w).1
  refine ⟨D, (tame p K \ A.S).indicator c, fun _ => Set.mem_of_indicator_ne_zero, fun w m => by rw [Set.indicator_of_mem m]; exact cond w,
    fun w n => Set.indicator_apply_eq_zero.2 fun m => ((cond w).unr ⟨y, y0, fun g k => fix _ ?_⟩).1, x, x0,
    fun u m => Cl.mem_of_parts (K := K) (Subgroup.isClosed_of_isOpen _ (D.smooth x)) fun w => ?_⟩
  · obtain ⟨u, e, -⟩ := std.full _ (Cl.localEmbedding_mem_KO_iff.2 (K1_le k))
    rw [← part_localEmbedding_of_mem (T := tame p K \ S) ⟨m.1, n⟩, ← e]; exact u.2
  rw [← localEmbedding_cpt_eq_part]
  refine h w ?_ _ (mem_lev.1 m w)
  rw [fac]; split_ifs with t
  exacts [by rw [Set.indicator_of_mem t]; exact (cond w).vec, ⟨y, y0, fun g m => fix (finitePlaceInclusion₂ w g) m⟩]

variable {D : Cl.Cu (complexTwistedRep X.emb 𝒱 0) f} (new : IsNew A 𝔫 U) (cond : ∀ w ∈ tame p K \ A.S, IsCond w D.ρ (𝔫 w) (eulerAt K f w))
  (cl : IsClass (X.level 𝒱 hU 1).IsCo (fun w => (eulerAt K f w).map Q.ι) η)
include new cond cl

theorem exact_new (hw : w ∈ tame p K \ A.S) (u : RamanujanSelberg.Unif w ϖ) (l : j ≤ N) :
    (X.level 𝒱 hU 1).IsCo (Cl.hop (reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j ϖ)) (finitePlaceInclusion₂ w) (Q.ι (eigen w (eulerAt K f w) j)) η) ∧
      Exact (X.level 𝒱 hU 1).IsCo (Cl.hop (reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j ϖ)) (finitePlaceInclusion₂ w) (Q.ι (eigen w (eulerAt K f w) j)) η) := by
  have inv (g) (m : g ∈ K1 w N (𝔫 w)) (t a) : η t (a * finitePlaceInclusion₂ w g) = η t a := by
    have := new.full (finitePlaceInclusion₂ w g) fun v _ => by
      obtain rfl | n := eq_or_ne v w
      exacts [by rwa [component_localEmbedding₃], by rw [cpt_jF_of_ne n]; exact one_mem _]
    rw [part_localEmbedding_of_mem hw] at this
    refine (cl.mem.right ⟨_, this⟩ t a).trans ?_
    rw [(Cl.fits_one X 𝒱 hU).right, Cl.rep_tame X 𝒱 (a := finitePlaceInclusion₂ w g) fun v => cpt_jF_of_ne (Cl.pl_ne_of_mem_tame X hw.1 v) _, vecMul_one]
  have co := isCo_heckeOperator_of_invariant cl.mem (fun u m => new.le₁ u m w) inv (RamanujanSelberg.blockScalarDiagonal j ϖ) (Q.ι (eigen w (eulerAt K f w) j))
  exact ⟨co, D.exact_heckeOperator₂ (Cl.fits_one X 𝒱 hU) (Cl.twists_one X 𝒱 _) (fun u => ⟨u.2, rfl⟩) cl co one_ne_zero (by simp [Cl.rep_jF_inv_eq_one X 𝒱 hw.1]) (one_mul _).symm
    ((eventually_cofinite_ne w).mono fun v n _ => Cl.commute_localEmbedding₃ (cpt_jF_of_ne n _))
    fun z h => (cond w hw).eig z (fun g m => h _ (Cl.rep_jF_inv_eq_one X 𝒱 hw.1 g) (inv g m)) ϖ u j l⟩

variable (tw : IsTwist p A.S (toChar χ)) (eu : ∀ w ∈ tame p K \ A.S, ∀ ϖ, RamanujanSelberg.Unif w ϖ →
  (eulerAt K f' w).map Q.ι = ((eulerAt K f w).map Q.ι).comp (.C (χ (idele w ϖ) : ℂ_[p]) * .X))
include tw eu

theorem eig_twist (D' : Cl.Cu (complexTwistedRep X.emb 𝒱 (ZetaEigenvalues.ws X χ)) f') (h : X.IsSmoothHeckeCharacter χ χ₀) (m : ZetaEigenvalues.Small p (U := U) U₁ 1 A.S χ₀) (ℓ : Cl.ComplexLinearForm Q.ι)
    (k : IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 (ZetaEigenvalues.ws X χ)) U₁) (eulerAt K f') (X.toComplexCochain 𝒱 χ ℓ.1 η)) (hw : w ∈ tame p K \ A.S) (u : RamanujanSelberg.Unif w ϖ) (l : j ≤ N) :
    ∑ y ∈ reps (𝔫 w) (RamanujanSelberg.blockScalarDiagonal j ϖ), D'.ρ (finitePlaceInclusion₂ w y) (D'.cl (X.toComplexCochain 𝒱 χ ℓ.1 η)) = eigen w (eulerAt K f' w) j • D'.cl (X.toComplexCochain 𝒱 χ ℓ.1 η) := by
  obtain ⟨co, ex⟩ := exact_new new cond cl hw u l
  have fit : Cl.Fits Q.ι (X.level 𝒱 m.neat 1) (complexTwistedRep X.emb 𝒱 (ZetaEigenvalues.ws X χ)) (ZetaEigenvalues.T X 𝒱 χ₀) := ⟨ZetaEigenvalues.rep_rational_eq_map_complexTwistedRep h, ZetaEigenvalues.σ_eq fun u k => (m.le u k).2.2⟩
  have fin : Cl.Finer (X.level 𝒱 m.neat 1) (X.level 𝒱 hU 1) := Cl.finer X 𝒱 _ fun u k => ⟨(m.le u k).1, rfl⟩
  refine cl_exact D' m.neat k ?_
  rw [show X.toComplexCochain 𝒱 χ ℓ.1 η = Cl.dn (ZetaEigenvalues.T X 𝒱 χ₀) ℓ η from funext₂ (ZetaEigenvalues.toComplexCochain_eq_vecMul h _ _),
    Cl.hop_dn_eq_dn_smul_hop ℓ (e := Q.ι (eigen w (eulerAt K f w) j)) (fun y m => rep_localEmbedding_inv_eq_pow_smul_one h tw hw u l (of_mem_reps m).2) (by rw [← Cl.eigen_map, eu w hw ϖ u, Cl.eigen_comp, Cl.eigen_map])]
  exact ⟨fit.isComplexCochain_of_isCochain ℓ ((ZetaEigenvalues.co _).smul_mem _ (fin.isCo co)), fit.exact_iff.1 ((Cl.exacts _).smul_mem _ (fin.exact ex)) ℓ⟩

open ZetaEigenvalues in
theorem values [IsTotallyComplex K] {𝔭 : Periods Q} (Z : Zeta F N 𝔭 X) (std : (X.level 𝒱 hU 1).IsStd p S 1) (fin : S.Finite) (sub : A.S ⊆ S) (out : ∀ w ∉ S, 𝔫 w = 0)
    (big : IsBig X 𝒱 A U hU') {s} (crit : X.IsCrit s 𝒱 χ f f') {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (cc : ∀ v, IsCc (Φ v))
    (cor : IsCor (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) (X.cor 𝒱 (U := U) 1 Φ)) : Exact (X.level 𝒱 hU 1).IsCo
      (Z.op A.cut A.S (toChar χ) (test A 𝔫 U' ℂ_[p]) (X.t F s 𝒱 χ Φ) U η - ((Z.sign s : ℤ) * 𝔭.value s A f') • hecke U (X.cor 𝒱 (U := U) 1 Φ) η) := by
  have : NeZero N := ⟨Z.pos.ne'⟩
  refine IsSeries.eigen (φ := test A 𝔫 U' ℂ_[p]) (Z.isSeries s) std fin sub crit (big.isTest new fin out tw (isVec_t (posOn crit) cc cor))
    (fun u m _ x => ⟨by simpa using big.bi new m U.one_mem x, by simpa using big.bi new U.one_mem m x⟩) (fun x => ?_) cc cor cl A
    fun χ₀ U₁ h m ℓ hℓ k Φ Ψ c eΨ ec kc st => ?_
  · rw [test, Set.indicator]; split_ifs
    swap; · exact zero_mem _
    refine mul_mem ?_ ⟨_, map_outside ..⟩
    by_cases u : IsUnit (pr A.S x)
    · rw [← u.unit_spec, LocalModelProperties.extendByZeroFromUnits_val]; exact nebentypusIndicator_mem_fieldRange hU' big.std.smooth _
    · rw [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ u]; exact zero_mem _
  have full {u} (k : u ∈ U) : part (tame p K \ A.S) u ∈ U₁ := m.full u k fun T => by rw [nebentypusIndicator_of_mem₂ (new.prod T u k)]; simp
  obtain rfl : Ψ = fun a => c (part (tame p K \ A.S)ᶜ a) * (Δ 𝔫).indicator (outside p A.S A.q') a.val := funext fun a => Q.ι.injective <| by
    rw [eΨ, test, Set.indicator, Set.indicator]; split_ifs
    swap; · simp
    have : nebentypusIndicator U' (1 : _ →* ℂ_[p]ˣ) (part A.S a) = nebentypusIndicator U 1 (part A.S a) := by
      by_cases k : part A.S a ∈ U'
      · rw [nebentypusIndicator_of_mem₂ k, nebentypusIndicator_of_mem₂ (big.ge _ k (by simp [part_part]))]; rfl
      · rw [nebentypusIndicator_of_not_mem k, nebentypusIndicator_of_not_mem fun m => k (big.le m)]
    rw [map_mul, ec, map_outside, sc, fp_part X Φ (S := (tame p K \ A.S)ᶜ) fun v m => pl_not_mem_tame X v m.1, det_part, part_part, ← Set.diff_eq,
      Set.diff_diff_cancel_left A.sub, Aux.fn, ← Units.coe_map, LocalModelProperties.extendByZeroFromUnits_val, ← this]
    ring
  obtain ⟨D'⟩ := Cl.nonempty_cuspClassData_of_hasWts X.emb (ws X χ) crit.wt'
  have deg (w) (hw : w ∈ tame p K \ A.S) : (eulerAt K f' w).degree = (eulerAt K f w).degree := congrArg Finset.max <| Finset.ext fun j => by
    rw [← Polynomial.support_map_of_injective _ Q.ι.injective, eu w hw _ (ZetaEulerProduct.unif_spec w)]; simp
  have q : A.q' ∈ tame p K \ A.S := ⟨StandardTests.q_tame A, A.notMem⟩
  have new₁ : IsNew A 𝔫 U₁ := ⟨new.sub, new.aux, fun u k => new.le₁ u (m.le u k).1, m.prod, fun x k => by
    simpa only [part_part, Set.inter_self] using full (new.full x k)⟩
  refine hasZeta_of_tendsto m.neat new₁.le (D'.ker _ m.neat) k (D'.smul _ m.neat _ k) crit.wt'.1 (isBracket crit A.finite) kc st _
    (fun _ w hw => by rw [← Polynomial.degree_ne_bot, deg w hw, Polynomial.degree_ne_bot]; exact (cond w hw).ne) fun _ ξ _ _ =>
    tendsto_new D'.ρ A m.neat new₁ ((D'.image _ m.neat).le ⟨_, k, rfl⟩) (eulerAt K f')
      ((Polynomial.natDegree_eq_of_degree_eq (deg _ q)).trans ((cond _ q).unr (by simpa only [new.aux] using (cond _ q).vec)).2)
      (fun w hw => ⟨(Polynomial.natDegree_eq_of_degree_eq (deg w hw)).trans_le (cond w hw).deg, fun ϖ u j l => eig_twist new cond cl tw eu D' h m ⟨ℓ, hℓ⟩ k hw u l⟩)
      kc (fun _ m => st m) (fun x n => ?_) ξ
  have n := (map_ne_zero Q.ι).2 n
  rw [ec, div_ne_zero_iff, sc] at n
  simpa only [part_part, Set.inter_eq_left.2 Set.diff_subset] using full (mem_of_nebentypusIndicator_ne_zero (ϰ := 1) (left_ne_zero_of_mul n.1))

end ArtinSoluble.L.Op.MirabolicTest
