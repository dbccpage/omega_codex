import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.FourierTransform
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel.Value
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.ThetaConvergence
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsTame Kill IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx)
variable {E J J' : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {P : Set (Pl E)} {O U : Set (J → Af E)}

variable (J) in
theorem lat_box {m : E} (h : m ≠ 0) : ArtinSoluble.L.Op.IsLattice ((boxGrp J .univ m).comap dg) :=
  ⟨ArtinSoluble.L.Op.Tm.fg_iff.2 (isLattice (boxGrp J .univ m) (isCompact_box _ _) (isClopen_box _ _ h).2).fg, fun x =>
    (absorb (isCompact_singleton (x := dg x)) ((isClopen_box .univ 0 h).2.mem_nhds (mem_box_self _ _))).imp fun n k =>
      ⟨k.1, by rw [AddSubgroup.mem_comap, map_nsmul]; exact k.2 _ rfl⟩⟩

theorem tame_zero : IsTame 1 (0 : (J → E) → ℂ) := ⟨⟨_, lat_box J one_ne_zero, by simp⟩, _, lat_box J one_ne_zero, fun _ _ _ => rfl⟩

theorem four_tame (t : IsTest O U) : IsTame 1 (four P U) :=
  of_boxes four_dist t _ tame_zero (fun _ _ => ArtinSoluble.L.Op.Tm.tame_add) fun _ _ => .of_forall fun ⟨j, x⟩ => by
    rw [four_box x j.factorial_ne_zero]
    obtain ⟨a, a0, ha⟩ := exists_subset_box (isSchwartz_schwartz P x j.factorial_ne_zero).1
    obtain ⟨b, b0, hb⟩ := (hasBasis_box 0).mem_iff.1 ((isSchwartz_schwartz P (0 : J → Af E) j.factorial_ne_zero).2.1.mem_nhds ⟨mem_box_self _ _, by simp⟩)
    refine ⟨⟨_, lat_box J (m := (a : E)⁻¹) (by simpa), fun l h => ArtinSoluble.L.Op.Tm.le_away (ha (Set.mem_of_indicator_ne_zero h))⟩, ?_⟩
    have lc : IsLocallyConstant fun t => psi E (-(idem P * (x ⬝ᵥ t))) := psi_spec.1.comp_continuous (by fun_prop)
    obtain ⟨c, c0, hc⟩ := (hasBasis_box 0).mem_iff.1 (inter_mem ((hasBasis_box 0).mem_of_mem b0) ((lc {1}).mem_nhds (by simp)))
    refine ⟨_, lat_box J (m := (c : E)) (by simpa), fun l ⟨n, h⟩ y => ?_⟩
    rw [one_pow, one_smul] at h
    simp only [_root_.map_add]
    rw [ArtinSoluble.C.Zeta.Flip.ThetaClass.schwartz_add (hb (hc h).1), show psi E _ = 1 from (hc h).2, mul_one]

theorem exists_psi {z : Af E} (h : z ≠ 0) : ∃ a, psi E (a * z) ≠ 1 := by
  obtain ⟨N, N0, s⟩ := (hasBasis_box (0 : Unit → Af E)).mem_iff.1 (compl_singleton_mem_nhds (x := fun _ => z) fun e => h (congrFun e ()).symm)
  by_contra! n
  exact s ((perp (boxGrp Unit .univ (N : E)) (isCompact_box _ _) (test_box N0 s).2).2.2 (fun _ => z) fun u _ => by simp [dotProduct, n]) rfl

theorem four_kill (t : IsTest O U) {W : Submodule E (J → E)} (h : ∀ y ∈ U, ∃ f ∈ W, idem P * pair f y ≠ 0) : ∃ c ≠ 0, Kill c W (four P U) := by
  refine (of_boxes (four_dist (P := P)) t (fun φ => IsTame 1 φ ∧ ∃ c ≠ 0, Kill c W φ) ⟨tame_zero, 1, one_ne_zero, 0, 0, 0, by simp⟩
    (fun _ _ ⟨a, c, c0, k⟩ ⟨b, d, d0, l⟩ => ⟨ArtinSoluble.L.Op.Tm.tame_add a b, _, mul_ne_zero c0 d0,
      ArtinSoluble.L.Op.Tm.kill_add a b (k.mono a le_rfl (dvd_mul_right c d)) (l.mono b le_rfl (dvd_mul_left d c))⟩) fun y hy => ?_).2
  obtain ⟨f, hf, ne⟩ := h y hy
  obtain ⟨a, ha⟩ := exists_psi ne
  have lc : IsLocallyConstant fun x => psi E (idem P * (x ⬝ᵥ (idem P * a) • dg f)) := psi_spec.1.comp_continuous (by fun_prop)
  refine ((eventually_sub ((lc {1}).mem_nhds (x := 0) (by simp))).curry.prod_mk ((lc {1}ᶜ).eventually_mem (x := y) ?_)).mono
    fun ⟨j, x⟩ ⟨hj, hx⟩ => ⟨four_tame (isTest_box₂ le_rfl), ?_⟩
  · rwa [Set.mem_preimage, dotProduct_smul, smul_eq_mul, mul_assoc, idem_idem, mul_left_comm, ← pair_eq]
  rw [four_box x j.factorial_ne_zero]
  have lc : IsLocallyConstant fun t => psi E (-(idem P * (x ⬝ᵥ t))) := psi_spec.1.comp_continuous (by fun_prop)
  obtain ⟨b, hb⟩ := denseRange_algebraMap.exists_mem_open (((isSchwartz_schwartz P 0 j.factorial_ne_zero).2.1.inter (lc {1}ᶜ)).preimage
    (f := fun a : Af E => a • dg f) (by fun_prop)) ⟨idem P * a, ⟨(box_congr (by simp +contextual [ev_idem])).2 (mem_box_self 0 _), hj.self_of_nhds⟩,
      by rwa [Set.mem_preimage, AddChar.map_neg_eq_inv, Set.mem_compl_singleton_iff, inv_ne_one]⟩
  rw [Set.mem_preimage, show algebraMap E (Af E) b • dg f = dg (b • f) from funext fun i => (_root_.map_mul (algebraMap E (Af E)) b (f i)).symm] at hb
  replace hf := W.smul_mem b hf
  generalize b • f = g at hb hf
  obtain ⟨N, N0, one⟩ := absorb (isCompact_singleton (x := dg g)) ((lc {1}).mem_nhds (by simp))
  replace one := one _ rfl
  rw [Set.mem_preimage, dotProduct_smul, mul_smul_comm, ← smul_neg, AddChar.map_nsmul_eq_pow, Set.mem_singleton_iff] at one
  have k (y) (i : ℕ) : schwartz P x j ! (dg (y + i • g)) = schwartz P x j ! (dg y) * psi E (-(idem P * (x ⬝ᵥ dg g))) ^ i := by
    induction i with
    | zero => simp
    | succ i ih => rw [succ_nsmul, ← add_assoc, _root_.map_add, ArtinSoluble.C.Zeta.Flip.ThetaClass.schwartz_add hb.1, ih, pow_succ, mul_assoc]
  refine ⟨N, N0, ArtinSoluble.L.Op.Tm.kill_iff.2 ⟨Fin N, inferInstance, fun i => i.1 • g, 1, by simp,
    fun i => AddSubgroup.nsmul_mem _ ?_ _, fun y => ?_⟩⟩
  · exact ⟨hf, 1, fun y => by simp only [k, pow_one, one, mul_one]⟩
  simp only [k]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hb.2, one]; simp

theorem fair_four_of_subset_insert_bot {Ξ 𝒰} (t : IsTest (general P Ξ) U) (ne : ∀ y ∈ U, idem Pᶜ • y ≠ 0) (s : 𝒰 ⊆ insert ⊥ (kr '' Ξ)) : IsThetaAdmissible 1 𝒰 (four P U) := by
  have z : four P U 0 = 0 := four_zero (by simpa using ne)
  refine ⟨four_tame t, z, fun W m l hl => ?_, fun 𝒯 le nb => four_kill t fun y hy => ?_⟩
  · obtain rfl | ⟨ξ, n, rfl⟩ := s m
    · rwa [show l = 0 from hl]
    refine four_zero fun y hy e => (t.3 hy).1 ξ n ?_
    rw [pair_eq, ← smul_eq_mul, ← smul_dotProduct, e, smul_dotProduct, dotProduct_comm,
      show dg ξ ⬝ᵥ dg l = _ from ((algebraMap E (Af E)).map_dotProduct ξ l).symm, show ξ ⬝ᵥ l = 0 from hl]; simp
  obtain ⟨f, m, f0⟩ := (Submodule.ne_bot_iff _).1 nb
  refine ((t.3 hy).2 (Ξ ∩ kr ⁻¹' 𝒯) Set.inter_subset_left ⟨f, f0, fun ξ h => Submodule.mem_sInf.1 m _ h.2⟩).imp
    fun f h => ⟨Submodule.mem_sInf.2 fun W m => ?_, h.2⟩
  obtain rfl | ⟨ξ, n, rfl⟩ := s (le m)
  exacts [(nb (bot_unique (sInf_le m))).elim, h.1 ξ ⟨n, m⟩]

theorem fair_range_kr_four_of_general {I : Type} [n : Nonempty I] {ξ : I → J → E} (t : IsTest (general P (.range ξ)) U) : IsThetaAdmissible 1 (.range fun i => kr (ξ i)) (four P U) :=
  fair_four_of_subset_insert_bot t (fun y hy e => (t.3 hy).1 _ ⟨n.some, rfl⟩ (by rw [pair_eq, ← smul_eq_mul, ← smul_dotProduct, e, zero_dotProduct]))
    (Set.range_subset_iff.2 fun i => .inr ⟨_, ⟨i, rfl⟩, rfl⟩)

theorem gauss_smul (H : J → Matrix J J ℂ) (c : ℂ) (α) : gauss H (c • α) = c * gauss H α := by
  simp only [gauss, ArtinSoluble.Z.K.gaussAt, Pi.smul_apply, smul_eq_mul, mul_assoc c, tsum_mul_left, MeasureTheory.integral_const_mul]

open MeasureTheory in
theorem gauss_reindex (e : J' ≃ J) (H : J → Matrix J J ℂ) (α : ArtinSoluble.Z.K.Frac J') :
    gauss (fun a => (H (e a)).submatrix e e) α = gauss H fun l u => α (l ∘ e) (u ∘ e) := by
  rw [gauss, ← (volume_measurePreserving_piCongrLeft (fun _ : J => ℝ) e).symm.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  change ∫ t : J → ℝ in {t | ∀ i, 0 < t (e i)}, ArtinSoluble.Z.K.gaussAt _ α (t ∘ e) = _
  refine congrArg₂ (fun S f => integral (volume.restrict S) f) (Set.ext fun t => e.forall_congr_right (q := (0 < t ·))) (funext fun t => ?_)
  refine ((e.symm.arrowCongr (.refl ℂ)).tsum_eq _).symm.trans (tsum_congr fun l => ?_)
  have a : ∑ i, ((t ∘ e) i : ℂ) • (H (e i)).submatrix e e = (∑ i, (t i : ℂ) • H i).submatrix e e := by
    rw [← e.sum_comp]; ext; simp [Matrix.sum_apply]
  have b (A : Matrix J J ℂ) : A.submatrix e e *ᵥ star (l ∘ e) = (A *ᵥ star l) ∘ e := funext fun i => e.sum_comp fun j => A (e i) j * star (l j)
  rw [show e.symm.arrowCongr (.refl ℂ) l = l ∘ e from rfl]
  simp only [a, herm, b, comp_equiv_dotProduct_comp_equiv]
  exact congrArg _ (det_submatrix_equiv_self e (of fun i => H i *ᵥ star l))

variable {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData E p} {χ : Eˣ →* Witt p} {H H' : J → Matrix J J ℂ} {W : J → Submodule E (J → E)}

variable (X) in
def theta (H : J → Matrix J J ℂ) (Q R : MvPolynomial J ℂ) (U : Set (J → Af E)) : ℂ := gauss H (frac (sg X) (four X.conn U) Q R)

variable [Nonempty J] (q : IsQuad X χ)
include q

theorem gauss_add (hH : ∀ i, IsForm (sg X) (W i) (H i)) {φ ψ} (a : IsThetaAdmissible 1 (.range W) φ) (b : IsThetaAdmissible 1 (.range W) ψ) (Q Q' R) :
    gauss H (frac (sg X) φ Q R + frac (sg X) ψ Q' R) = gauss H (frac (sg X) φ Q R) + gauss H (frac (sg X) ψ Q' R) := by
  simpa using ArtinSoluble.L.Op.gauss_sum q.rank (not_isReal_sg X) hH (ϕ := ![φ, ψ]) (Fin.forall_fin_two.2 ⟨a, b⟩) 1 ![Q, Q'] fun _ => R

theorem theta_dist (hH : ∀ i, IsForm (sg X) (W i) (H i)) (f : ∀ U, IsTest O U → IsThetaAdmissible 1 (.range W) (four X.conn U)) (Q R) :
    IsDist O (theta X H Q R) := fun U V u v d => by
  refine (congrArg (gauss H) ?_).trans (gauss_add q hH (f U u) (f V v) Q Q R)
  rw [four_dist U V u v d]; funext l u
  simp only [frac, Pi.add_apply, Function.extend]; split_ifs <;> simp [add_mul]

theorem theta_add (hH : ∀ i, IsForm (sg X) (W i) (H i)) (f : IsThetaAdmissible 1 (.range W) (four X.conn U)) (Q Q' R) :
    theta X H (Q + Q') R U = theta X H Q R U + theta X H Q' R U :=
  (congrArg (gauss H) (by funext l u; simp [frac, mul_add, add_mul])).trans (gauss_add q hH f f Q Q' R)

omit q [Nonempty J] in
theorem theta_smul (c : ℂ) (Q R) : theta X H (.C c * Q) R U = c * theta X H Q R U :=
  (congrArg (gauss H) (by funext l u; simp [frac]; ring)).trans (gauss_smul H c _)

theorem theta_act (γ : GL J E) (h : ∀ i z w, herm (H' i) (γ.val.map (sg X) *ᵥ z) (γ.val.map (sg X) *ᵥ w) = herm (H i) z w)
    {Q Q' : MvPolynomial J ℂ} (e : ∀ u, Q.eval (u ᵥ* γ.val.map (sg X)) = Q'.eval u) (U) :
    X.ι (theta X H Q 1 U) = χ γ.det * X.ι (theta X H' Q' 1 (act X.conn γ '' U)) := by
  rw [eps_eq q, ← _root_.map_mul, theta, theta, ← gauss_smul, ← ArtinSoluble.L.Op.gauss_push (γ.map (sg X)) h]
  congr 2; funext l u
  change ((sg X).mapMatrix γ.val).det * frac _ _ _ _ (γ⁻¹.val.map (sg X) *ᵥ l) (u ᵥ* γ.val.map (sg X)) = _
  have inj : Function.Injective fun l : J → E => sg X ∘ l := (sg X).injective.comp_left
  have mv (A : Matrix J J E) (l) : A.map (sg X) *ᵥ (sg X ∘ l) = sg X ∘ (A *ᵥ l) := funext fun i => ((sg X).map_mulVec A l i).symm
  simp only [frac, _root_.map_one, e, Pi.smul_apply, smul_eq_mul, ← RingHom.map_det, GeneralLinearGroup.val_det_apply]
  by_cases n : ∃ a, sg X ∘ a = l
  · obtain ⟨a, rfl⟩ := n
    rw [mv, inj.extend_apply, inj.extend_apply, ← four_act q γ U, mulVec_mulVec, Units.mul_inv, one_mulVec]; ring
  · rw [Function.extend_apply' _ _ l n, Function.extend_apply' _ _ _ fun ⟨a, e⟩ => n ⟨γ.val *ᵥ a, by
      rw [← mv, e, mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv]; simp⟩]
    simp

end ArtinAllFields.Kron.KroneckerKatzMeasure
