import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.ZetaFormula
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.RelativeCycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.CyclotomicTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CubeLemmas
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.R1Cube
open Matrix Ch ArtinAllFields.Cx Lc ArtinAllFields.Zeta.RankOneMeasure ArtinAllFields.EF.Op NumberField IsLocalRing
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad)
variable {p : ℕ} [Fact p.Prime]

section
variable (k K : Type) [Field k] [Field K] [NumberField K] [Algebra k K]
def cb (T : Finset (Fin (Units.rank K + 1))) : MatrixSiteVertex k K 1 :=
  ((1, GeneralLinearGroup.scalar _ (∏ i, if i.succ ∈ T then fundUnit K i else 1)), if 0 ∈ T then ⊤ else ⊥)

theorem vx_corner_eq_cb (T) : vx k (corner K T) = (((cb k K T).1.2⁻¹, 1), (cb k K T).2) := by
  rw [vertex_eq_ite]
  refine Prod.ext (Prod.ext (Eq.trans (congrArg scale₃ ?_) (map_inv scale₃ _)) rfl) ?_
  · rw [ArtinAllFields.Zeta.RankOneMeasure.powers, MonoidHom.mk'_apply, map_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases m : i.succ ∈ T <;> simp [m, fundUnit]
  · by_cases m : 0 ∈ T <;> simp [cb, ArtinAllFields.Zeta.RankOneMeasure.corner, m]

variable {K} in
def sgn (X : Side p K) : ℤˣ := (zOne_formula X).choose
end

variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {𝔰 : EF.Op.Stage Q K F}
  [Fact (7 ≤ p)] {Λ A I : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] {τ : 𝔰.Twist Λ A} {c : List (MatrixSiteVertex k K 1) → Set (Mat K 1 1) → A} {S : Set (Pl K)}

theorem rho_swap (γ : GeneralLinearOver K 1) : 𝔰.ρ 1 (γ⁻¹, 1) = 𝔰.ρ 1 (1, γ) := Units.ext <| Matrix.mulVec_injective <| funext <| (𝔰.basis 1).equivFun.surjective.forall.2 fun l => by
  rw [𝔰.ρ_eq, 𝔰.ρ_eq]
  refine congrArg _ ?_
  simp only [inv_inv, inv_one, Units.val_one, one_mul, mul_one]
  exact Matrix.ext fun i j => by simp only [Matrix.mul_apply, Fin.sum_univ_one, Subsingleton.elim i 0, Subsingleton.elim j 0]; exact mul_comm _ _

theorem pre_swap (h : τ.IsPre c) (f g : I → MatrixSiteVertex k K 1) (t : List I) (e₁ : ∀ i, 𝔰.ρ 1 (f i).1 = 𝔰.ρ 1 (g i).1) (e₂ : ∀ i, (f i).2 = (g i).2)
    (pw : t.Pairwise fun i j => (g i).2 ≤ (g j).2) (bt : ∀ i, (g i).2 = ⊥ ∨ (g i).2 = ⊤) {Y} (test : IsTest (dom p 𝔰.j K 1) Y) : c (t.map f) Y = c (t.map g) Y := by
  refine EulerCycleRatio.KernelInterpolation.ext_box 𝔰 (h.dist _ trivial) (h.dist _ trivial) test fun Y U a b => EulerCycleRatio.KernelInterpolation.familySum_unique (h.box _ Y U a b) ?_
  suffices 𝔰.J 1 (t.map f) Y = 𝔰.J 1 (t.map g) Y by rw [this]; exact h.box _ Y U a b
  rw [(𝔰.isJ 1).eq (t.map g) Y a (List.pairwise_map.2 pw) (List.forall_mem_map.2 fun i _ => (bt i).imp id .inl),
    (𝔰.isJ 1).eq (t.map f) Y a (List.pairwise_map.2 (by simpa only [e₂] using pw)) (List.forall_mem_map.2 fun i _ => by rw [e₂]; exact (bt i).imp id .inl),
    EF.Op.Stage.flag, Tm.susp_map, Tm.susp_map]
  have s (t : List I) : ArtinSoluble.L.Op.subs Prod.snd (t.map f) = ArtinSoluble.L.Op.subs Prod.snd (t.map g) := Set.ext fun _ => by
    simp only [ArtinSoluble.L.Op.subs, Set.mem_image, Set.mem_setOf, List.mem_map, exists_exists_and_eq_and, e₂]
  unfold EF.Op.Stage.curveCocycle
  simp only [s, List.map_map, Function.comp_def, e₁, e₂]

theorem cube_swap (h : τ.IsPre c) {f : _ → A} (s : IsSch (dom p 𝔰.j K 1) f) :
    kuhn (fun t => integ (c (t.map (vx k))) f) (corner K) = kuhn (fun r => integ (c r) f) (cb k K) := by
  rw [Kron.kuhn_map _ (vx k) fun r => integ (c r) f, Kron.kuhn_eq, Kron.kuhn_eq]
  refine Finset.sum_congr rfl fun π _ => congrArg _ (integ_congr s fun U u _ => ?_)
  have := pre_swap h (fun T => vx k (corner K T)) (cb k K) (.ofFn fun i : Fin (Units.rank K + 1 + 1) => Finset.univ.filter fun j => (π j).1 < i.1)
    (fun T => by rw [vx_corner_eq_cb]; exact rho_swap _) (fun T => by rw [vx_corner_eq_cb]) (List.pairwise_ofFn.2 fun i j l => ?_) (fun T => (ite_eq_or_eq _ _ _).symm) u
  · rwa [List.map_ofFn, List.map_ofFn] at this
  · simp only [cb, Finset.mem_filter_univ]
    split_ifs; exacts [le_rfl, by omega, bot_le, le_rfl]

theorem zOne_ker (hS : 𝔰.IsModulus S) {X : Side p K} {la} (Z : IsZeta X S τ.χ (τ.ker X 1) la) [Fintype I] {a : I → (Af K)ˣ}
    (reps : ∀ x, ∃! i, ∃ γ, IsSUnit ∅ (x * princ γ / a i)) (one : ∀ i, part S (a i) = 1) : ∃ c, τ.IsPre c ∧
    Units.torsionOrder K * zOne X S (τ.ker X 1) la = (sgn X : ℤ) * ∑ i, kuhn (fun r => integ (c r) (testElement S la (a i))) (cb k K) := by
  have : NeZero 𝔰.j := ⟨𝔰.prime.ne_zero⟩
  have le := EulerCycleRatio.KernelInterpolation.le_dom (N := 1) hS
  obtain ⟨c, h, e⟩ : ∃ c, τ.IsLift c ∧ τ.ker X 1 = toKer X c := ⟨_, Classical.epsilon_spec (τ.exists_isLift X.mu 1), rfl⟩
  obtain ⟨c₀, h₀, ex⟩ := h.pre
  have E (t) : ee (τ.ker X 1) t = fun U => integ (c (t.map (vx k))) (KernelFaces.toKerIntegrand A X {y | y 0 0 ∈ U}) := funext fun U => by rw [e, ee, toKer, List.map_map]; rfl
  refine ⟨c₀, h₀, ((zOne_formula X).choose_spec A S _ _ la Z (fun t U b u => ?_) I a reps one).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))⟩
  · rw [E]; exact integ_bd 𝔰.prime h.1.1 b ((KernelFaces.isKer_nat X Z.nil).sch _ ((test_entry u).mono le))
  rw [← cube_swap h₀ ((isSch_tst_of_isLocallyConstant hS.1 Z.cls.smooth _).mono le),
    ← cube_exact 𝔰.prime hS.1 le Z.cls (fun r => (h.dist r trivial).empty) (fun r => (h₀.dist r trivial).empty) ex]
  refine Kron.kuhn_congr fun t _ _ => ?_
  rw [E, ← funext (shell_nat (la := la) X Z.lev (one i))]
  exact KernelFaces.integ_nat X Z.nil (h.dist _ trivial) (((isSch_indicator_shell_weight Z (a i)).precomp (entry K).isClosedEmbedding).mono (nz_inv.trans le))

end ArtinAllFields.EF.R1Cube
