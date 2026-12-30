import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernel
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
open MC (𝕆 Ints)
open scoped MC
variable [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [Algebra ℤ_[p] O] (X : Side p K) {T S : Set (Pl K)}
open Sh (Oper TruncatedStageRing)
open MC (LaurentRing₃)

omit [Fact (7 ≤ p)] [NeZero N] in
theorem EigenfunctionalSystem.exists_form {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {T} (C : X.Coef N R T) {n} (y : RankInduction₂.Vec (Sh.functionChainComplex X T C.π C.A) n) :
    ∃ ν : Oper N R X T →ₗ[R] R, (∀ Z : Oper N R X T, y.val (Z.on _ _) = ν Z) ∧ ∃ z ∈ DifferentialGrading.X (-n), d z = 0 ∧ ∀ (Z : Oper N R X T) x, d x = Z.ch C z → ν Z = 0 := by
  have D := Sh.ExactFreeChains.dg C
  refine ⟨⟨⟨fun Z => y.val (Z.1 C), fun _ _ => y.ℓ.map_add ..⟩, fun _ _ => y.ℓ.map_smul ..⟩, fun Z => congrArg y.val (dif_pos C.supp), D.val n y.v, D.val_mem _,
    (D.val_d rfl _).symm.trans ((congrArg _ y.cyc).trans (map_zero _)), fun Z x e => ?_⟩
  rw [Oper.chainMap_val] at e
  obtain ⟨x, m, e⟩ : ∃ x ∈ DifferentialGrading.X (-(n - 1)), d x = D.val n (((Z.1 C).f n).hom y.v) := by
    rw [neg_sub, sub_eq_neg_add]; exact D.exists_homog (D.val_mem _) ⟨x, e⟩
  exact (congrArg y.ℓ (D.val_injective ((D.val_d (sub_add_cancel n 1) ⟨x, m⟩).trans e))).symm.trans (LinearMap.congr_fun y.cocyc _)

variable (p O) in
theorem EigenfunctionalSystem.exists_laurent_lift (j) : ∃ φ : LaurentRing₃ (TruncatedStageRing O j) →+* LaurentQuotientRing O (j + 1), (∀ s : (Witt p)⟦X⟧, φ (algebraMap _ _ s) = algebraMap _ _ (s.map (algebraMap _ O))) ∧
    ∀ a, ∃ x, φ a = red O _ x ∧ ∀ n, algebraMap O (TruncatedStageRing O j) (x.coeff n) = LaurentRing₃.coeff n a := by
  obtain ⟨f, of, co⟩ := MC.BoundaryRing₂.exists_laurentSeries_quotient_hom (R := O) (e := j + 1) le_rfl
  have su : Surjective f := fun a => by
    have (n : ℤ) : ∃ c : O, Ideal.Quotient.mk _ c = a.coeff n ∧ (a.coeff n = 0 → c = 0) :=
      (eq_or_ne (a.coeff n) 0).elim (fun e => ⟨0, e.symm, fun _ => rfl⟩) fun e => (Ideal.Quotient.mk_surjective _).imp fun _ h => ⟨h, (absurd · e)⟩
    choose c hc z using this
    obtain ⟨x, e⟩ := (MC.𝕆.exists_iff (c := c)).2 fun _ => (eventually_lt_atBot a.order).mono fun n l => z n (HahnSeries.coeff_eq_zero_of_lt_order l) ▸ zero_mem _
    exact ⟨x, by ext n; rw [← co, e, hc]⟩
  obtain ⟨φ, e⟩ : ∃ φ : _ →+* LaurentQuotientRing O (j + 1), ∀ x, φ (f x) = red O _ x := ⟨_, f.liftOfSurjective_comp_apply su ⟨red O _, fun x m =>
    Ideal.Quotient.eq_zero_iff_mem.2 (MC.𝕆.mem_map_iff.2 fun n => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [co, RingHom.mem_ker.1 m]; rfl))⟩⟩
  exact ⟨φ, fun s => (congrArg φ (of (s.map (algebraMap _ O)))).symm.trans (e _), su.forall.2 fun x => ⟨x, e x, co x⟩⟩

theorem EigenfunctionalSystem.compare {j} {σ : 𝔰.Twist (Witt p)⟦X⟧ (LaurentRing₃ (TruncatedStageRing O j))} (hσ : ∀ a, (σ.ψ a).1 = algebraMap _ _ (cyclotomicTwistIdele p (Witt p) a).1) (gl : σ.IsGlobal S)
    {τ : 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O (j + 1))} (std : IsStd τ) {U : (Af K)ˣ → Prop} (cl : IsClassFn S U) {n} {ℓ : LaurentQuotientRing O (j + 1) →+ TruncatedStageRing O j}
    (hℓ : ∀ x, ℓ (red O _ x) = algebraMap O _ (x.coeff n)) {Ψ : OrdinaryCoefficientSystem N K (TruncatedStageRing O j) (TruncatedStageRing O j)} (o : X.IsOrd S Ψ) :
    IsZeta X S σ.χ (σ.ker X N) (fun a => if U a then σ.tame a else 0) ∧ Htpy (TruncatedStageRing O j) 0 (coeff X S (σ.ker X N) (fun a => if U a then σ.tame a else 0) (LaurentRing₃.coeff n) Ψ)
      (coeff X S (τ.ker X N) ((fun x => red O _ (algebraMap O _ (if U x then 1 else 0))) * τ.tame) ℓ Ψ) := by
  have c {Y : Type} (f : Prop → Y) : IsClassFn S fun x => f (U x) := ⟨cl.1.comp f, fun x u => congrArg f (cl.2 x u), fun x u h => congrArg f (cl.3 x u h)⟩
  have Z := σ.isZeta N X gl (c (if · then 1 else 0))
  simp only [Pi.mul_def, ite_mul, one_mul, zero_mul] at Z
  have Z' := τ.isZeta N X (std.isGlobal gl.1) (c fun u => red O _ (algebraMap O _ (if u then 1 else 0)))
  obtain ⟨φ, cm, su⟩ := exists_laurent_lift p O j
  have eψ a : φ (σ.ψ a) = τ.ψ a := by rw [hσ, std, cm]; refine congrArg _ ?_; simp only [cyclotomicTwistIdele, MonoidHom.comp_apply]; exact ArtinAllFields.EF.MC.Det.map_onePow _ _
  have : IsLocalHom (PowerSeries.mapAlgHom (Algebra.ofId (Witt p) O)) := ⟨(PowerSeries.map.isLocalHom (algebraMap (Witt p) O)).1⟩
  obtain ⟨eχ, ex⟩ := σ.ker_map N X (PowerSeries.mapAlgHom (Algebra.ofId (Witt p) O)) φ cm τ rfl (fun _ _ => eψ _) gl.1
  have e : (fun x => red O _ (algebraMap O _ (if U x then 1 else 0))) * τ.tame = φ ∘ fun a => if U a then σ.tame a else 0 :=
    funext fun a => by by_cases h : U a <;> simp [h, Stage.Twist.tame, eψ]
  rw [e, ← eχ] at Z'
  rw [e, ← show ℓ.comp φ.toAddMonoidHom = LaurentRing₃.coeff n from AddMonoidHom.ext fun a => (su a).elim fun x h => (congrArg ℓ h.1).trans ((hℓ x).trans (h.2 n)), ← Z.coeff_map o]
  exact ⟨Z, (Z.map φ).congr ℓ Z' (by rwa [← eχ] at ex) o⟩

set_option maxHeartbeats 800000 in
theorem occurs_of (lev : IsLev p T) (le : T ⊆ S) {δ : Fin N → (Af K)ˣ →* Oˣ} {a : Pl K → ℕ → O} {I : Type} {U : I → (Af K)ˣ → Prop} (cl : ∀ i, IsClassFn S (U i)) (t : I → 𝕆 O) (n : ℤ)
    (H : ∀ j, ∃ (σ : 𝔰.Twist (Witt p)⟦X⟧ (LaurentRing₃ (TruncatedStageRing O j))) (y : RankInduction₂.Vec (Sh.functionChainComplex X T (X.principalSeriesAt (TruncatedStageRing O j) T fun i => (Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp (δ i)) ∅) n),
      (∀ a, (σ.ψ a).1 = algebraMap _ _ (cyclotomicTwistIdele p (Witt p) a).1) ∧ σ.IsGlobal S ∧ ∀ (w : List ({v // v ∉ S} × ℕ)) (c : Option (I × ℤ)),
      y.val (((w.map fun b : Subtype _ × ℕ => Oper.hecke (N := N) (R := TruncatedStageRing O j) X T b.1.1 b.2).prod *
        c.elim 1 fun c => Oper.of X T fun _ => coeff X S (σ.ker X N) (fun a => if U c.1 a then σ.tame a else 0) (LaurentRing₃.coeff c.2) _).on _ _) =
        algebraMap O _ ((w.map fun b => a b.1.1 b.2).prod * c.elim 1 fun c => (t c.1).coeff c.2)) :
    Occurs 𝔰 X T S δ a fun la u => ∃ i, la = (if U i · then 1 else 0) ∧ u = t i := by
  choose τ std using exists_std 𝔰 O
  refine ⟨τ, -n, std, fun A m kill => IsHausdorff.haus' (I := maximalIdeal O) _ fun j => ?_⟩
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right j.le_succ (Ideal.Quotient.eq_zero_iff_mem.1 (show algebraMap O (TruncatedStageRing O j) _ = 0 from ?_))
  obtain ⟨σ, y, hσ, gl, H⟩ := H j
  let C : X.Coef N (TruncatedStageRing O j) T := ⟨TruncatedStageRing O j, X.principalSeriesAt (TruncatedStageRing O j) T fun i => (Units.map (algebraMap O (TruncatedStageRing O j)).toMonoidHom).comp (δ i), ∅, fun _ => False.elim⟩
  obtain ⟨ν, eν, z, mz, dz, bd⟩ := EigenfunctionalSystem.exists_form C y
  replace H w c := (eν _).symm.trans (H w c)
  let G (x : (C.sys (cong p K N)).Ch) (b : O) := ∃ (Z : Oper N (TruncatedStageRing O j) X T) (u : _), Z.ch C z = d u + x ∧ ∀ w : List ({v // v ∉ S} × ℕ),
    ν ((w.map fun b : Subtype _ × ℕ => Oper.hecke X T b.1.1 b.2).prod * Z) = algebraMap O _ ((w.map fun b => a b.1.1 b.2).prod * b)
  have fin x b : G x b → (∃ u, d u = x) → algebraMap O (TruncatedStageRing O j) b = 0 := fun ⟨Z, u, e, h⟩ ⟨u', e'⟩ => by
    simpa using (h []).symm.trans (bd _ (u + u') (by rw [map_add, e', ← e, List.map_nil, List.prod_nil, one_mul]))
  have add {x b x' b'} : G x b → G x' b' → G (x + x') (b + b') := fun ⟨Z, u, e, h⟩ ⟨Z', u', e', h'⟩ =>
    ⟨Z + Z', u + u', by rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, e, e', add_add_add_comm], fun w => by simp only [mul_add, map_add, h, h']⟩
  have smul {x b} c : G x b → G (algebraMap O (TruncatedStageRing O j) c • x) (c * b) := fun ⟨Z, u, e, h⟩ => ⟨algebraMap O (TruncatedStageRing O j) c • Z, algebraMap O (TruncatedStageRing O j) c • u,
    by rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, e, smul_add, (Sh.ExactFreeChains.dg C).d_smul], fun w => by rw [mul_smul_comm, map_smul, h, mul_left_comm, map_mul _ c]; rfl⟩
  have hk {x b v} i (hv : v ∉ S) : G x b → G (Cx.hecke v i _ x) (a v i * b) := fun ⟨Z, u, e, h⟩ => ⟨Oper.hecke X T v i * Z, (Oper.hecke X T v i).ch C u,
    by rw [map_mul, Pi.mul_apply, Module.End.mul_apply, e, map_add, (Oper.isHom_zero_operator_ch _ C).2, Oper.ch_hecke_eq_hecke_sy lev (mt (le ·) hv)],
    fun w => by simpa only [List.map_concat, List.prod_concat, mul_assoc] using h (w.concat (⟨v, hv⟩, i))⟩
  have zero : G 0 0 := ⟨0, 0, by simp, by simp⟩
  have one : G z 1 := ⟨1, 0, by simp, (H · none)⟩
  have th i n (ℓ : LaurentQuotientRing O (j + 1) →+ TruncatedStageRing O j) (hℓ : ∀ x, ℓ (red O _ x) = algebraMap O _ (x.coeff n)) :
      G (coeff X S ((τ (j + 1)).ker X N) ((fun x => red O _ (algebraMap O _ (if U i x then 1 else 0))) * (τ (j + 1)).tame) ℓ _ z) ((t i).coeff n) := by
    have o (C : X.Coef N (TruncatedStageRing O j) T) := Sh.ExactFreeChains.isOrd le ⟨gl.finite, lev.2.trans le⟩ C
    obtain ⟨Z, h, -, e⟩ := EigenfunctionalSystem.compare 𝔰 X hσ gl (std _) (cl i) hℓ (o C)
    refine ⟨_, h z, ?_, (H · (some (i, n)))⟩
    rw [Option.elim_some, Oper.chainMap_of (fun C => Z.isHom _ (o C)) fun C C' _ _ => Z.natural _ (o C) (o C') le]
    exact eq_add_of_sub_eq ((e z).trans (add_eq_left.2 ((congrArg h dz).trans h.map_zero)))
  clear_value G
  refine fin (A.1 (j + 1) z) _ ?_ (kill (j + 1) z mz dz)
  clear kill
  induction m using AddSubmonoid.closure_induction with
  | zero => exact zero
  | add _ _ _ _ a b => exact add a b
  | mem A m =>
    induction m with
    | one => exact one
    | smul c _ ih => exact smul c ih
    | hecke v i hv _ ih => exact hk i hv ih
    | theta la u n ℓ _ e hℓ => obtain ⟨i, rfl, rfl⟩ := e; exact th i n (ℓ (j + 1)) (hℓ (j + 1))

end ArtinAllFields.EF.Op.EulerCycleRatio
