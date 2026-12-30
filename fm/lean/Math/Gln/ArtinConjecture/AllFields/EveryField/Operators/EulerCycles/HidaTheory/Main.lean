import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.OrdinaryReduction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.ExtremeWeight
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.MatrixCoefficient
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Zeta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Matrix Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
open ArtinSoluble.L.Loc (Curve Model Weight)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open MC (𝕆 Ints)
open scoped MC PowerSeries
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra ℤ_[p] O] [ι : Ints p O] (X : Side p K) {T S : Set (Pl K)} {𝒱 : Weight N}
  {δ : Fin N → (Af K)ˣ →* Oˣ}
  [NeZero N] [IsDomain O] [IsDiscreteValuationRing O]

theorem exists_dat {w} (lev : IsLev p T) (cls : IsClassical 𝔰 X T δ 𝒱 w) :
    ∃ D : Dat p N O ℂ_[p] T, D.For X δ ∧ D.e = ι.e ∧ ∀ α ∈ D.𝔄, α ∘ X.nat ∈ coefficientSpan 𝔰 𝒱 (w ·.1) := by
  obtain ⟨ψ, near, α, mα, mul, one⟩ : ∃ ψ : _ → ℂ_[p], (∀ᶠ t in 𝓝 1, eu (X.wt T δ t) = ψ t) ∧ ∃ α ∈ auxiliaryInstance 𝔰 𝒱 (w ·.1),
    (∀ a b t, X.IsTri (part T b) t → α (X.nat (a * b)).val = ψ t * α (X.nat a).val) ∧ ∀ l, Low l → α (X.nat l).val = 1 := ⟨_, wt_near 𝔰 X lev cls, exists_top 𝔰 X 𝒱 w lev⟩
  let t (b : standardFlagStabilizer p N T) := tor X ⟨part T b.1, b.2.1⟩
  let 𝔄 : Submodule ℂ_[p] (GA K N → ℂ_[p]) :=
    { carrier := {α | α ∘ X.nat ∈ coefficientSpan 𝔰 𝒱 (w ·.1) ∧ ∀ a (b : standardFlagStabilizer p N T), α (a * b) = ψ (t b) * α a}
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      add_mem' x y := ⟨Submodule.add_mem _ x.1 y.1, fun _ _ => by simp only [Pi.add_apply, x.2, y.2, mul_add]⟩
      smul_mem' r _ x := ⟨Submodule.smul_mem _ r x.1, fun _ _ => by simp only [Pi.smul_apply, x.2, mul_smul_comm]⟩ }
  refine ⟨⟨ι.e, ι.inj, 𝔄, ((coefficientSpan_fg 𝔰).map (LinearMap.funLeft _ _ X.nat)).of_le fun α m => ⟨_, m.1, funext fun a => congrArg α (X.nat_nat a)⟩,
    fun α m g => ⟨?_, fun _ _ => by simp only [← mul_assoc, m.2]⟩, ψ ∘ t, fun _ m => m.2, chi X T δ, ?_, fun a => α (X.nat a).val,
    ⟨⟨α, Submodule.subset_span mα, by ext; simp [X.nat_nat]⟩, fun a b => mul a b _ (isTri_tor X ⟨part T b.1, b.2.1⟩)⟩, one⟩, ⟨lev, rfl, fun I ne f m => ?_⟩, rfl, fun _ m => m.1⟩
  · convert Submodule.mem_comap.1 (coefficientSpan_le_comap_translate 𝔰 (X.nat g) 1 m.1) using 1; ext; simp [X.nat_nat]
  · obtain ⟨V, n, h⟩ := (mem_nhds_subtype ..).1 (((continuous_tor X).tendsto' 1 1 (map_one _)).eventually near)
    exact ⟨V, n, fun b m => Eq.symm (@h ⟨part T b.1, b.2.1⟩ m)⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  obtain ⟨α, h, e⟩ := (m.2.1 a).al .id
  obtain ⟨c, mc, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have ct : ContinuousAt (fun x => ι.e (f x)) a := (Continuous.comp (coefficientSpan_le_continuousSubmodule 𝔰 h.1) (continuous_nat X)).continuousAt.congr
    (e.mono fun x e => (congrArg α (X.nat_nat x)).trans e.symm)
  refine (Metric.tendsto_nhds.1 ct _ (norm_pos_iff.2 ((map_ne_zero_iff _ ι.inj).2 z))).mono fun x l => Ideal.Quotient.eq.2
    (I.mem_of_dvd ((ValuationRing.dvd_total ..).resolve_right fun ⟨u, e⟩ => l.not_ge ?_) mc)
  rw [dist_eq_norm, e, map_mul, norm_mul, map_sub]; exact mul_le_of_le_one_right (norm_nonneg _) (MC.Val.norm_le p u)

variable {X} {D : Dat p N O ℂ_[p] T} (h : D.For X δ) (le : T ⊆ S) {w : AllEmbeddings 𝒦 → ℤ} (hD : D.e = ι.e ∧ ∀ α ∈ D.𝔄, α ∘ X.nat ∈ coefficientSpan 𝔰 𝒱 w)

include h le in
theorem Dat.For.isCoefs : IsCoefs p S D.ps := ⟨fun _ m _ u => h.inv le m (part_mem_cong _ u), fun _ => D.compact le, fun _ => h.carry le⟩

include h le hD in
theorem loc_alg (η : (X.sys D.ps ∅).Ch →ₗ[O] O) (f) (m : f ∈ D.ps) (t x a) :
    ∃ α ∈ Submodule.span ℂ_[p] (auxiliaryInstance 𝔰 𝒱 w), ∀ᶠ g : GA K N in 𝓝 1, ι.e (η (Sys.of _ t (Tr.carry S (cong p K N) f (X.nat g * x) a))) = α g.val := by
  obtain ⟨V, n, k⟩ := D.radius m
  obtain ⟨_, ⟨α, o, rfl⟩, e⟩ := coeff_mem ι.inj ((coefficientSpan_fg 𝔰 (𝒱 := 𝒱) (w := w)).map (LinearMap.funLeft _ _ (Subtype.val : X.nat ⁻¹' V → _))) (𝒮 := D.ps)
      (fun g => ⟨_, h.carry le m (X.nat g * x) a⟩) (η ∘ₗ ((X.sys D.ps ∅).isCo_of.lin t).lm) fun z => by
    simp only [Tr.carry]; split_ifs
    · obtain ⟨α, o, e⟩ := k (x * part S (a⁻¹ * z))
      exact ⟨_, coefficientSpan_le_comap_translate 𝔰 1 (X.nat (x * part S (a⁻¹ * z))) (hD.2 α o), funext fun g => by rw [mul_assoc, ← hD.1, e _ g.2]; simp [X.nat_nat]⟩
    · simp only [map_zero]; exact Submodule.zero_mem _
  exact ⟨α, o, mem_of_superset ((continuous_nat X).tendsto' 1 1 (map_one _) n) fun g m => (congrFun e ⟨g, m⟩).symm⟩

theorem pow_ne (e : ℕ) : maximalIdeal O ^ e ≠ ⊥ := pow_ne_zero e (IsDiscreteValuationRing.not_a_field O)

variable (X D δ) in
abbrev rd (e : ℕ) := change (Ideal.Quotient.mk (maximalIdeal O ^ e)).toSemilinearMap (X.sys D.ps ∅) (ordAt X T δ e)

include h
theorem Dat.For.rd (e) : IsRed (rd X δ D e) := h.isRed (pow_ne e)

include le
theorem rd_hecke_comm (lev : IsLev p S) {v} (hv : v ∉ S) (i e x) : rd X δ D e (hecke v i _ x) = hecke v i _ (rd X δ D e x) := by
  have a := (h.isCoefs le).isMap_hecke X lev hv i
  have c := h.isChange (pow_ne e)
  refine Sys.Ch.ind (fun s f m => ?_) (fun _ _ a b => by simp only [map_add, a, b]) x
  rw [hecke, hecke, a.map_of m, c.of m, c.of (by exact a.sub [default] (by simp) f m),
    (X.isMap_hecke h.lev (mt (le ·) hv) (A := ∅) (fun _ => False.elim) i).map_of (c.sub s f m), Sh.ExactFreeChains.map_heckeP]

variable [Fact (7 ≤ p)] [Algebra (Witt p) O] {𝔰} (hS : 𝔰.IsModulus S) {τ : ∀ e, 𝔰.Twist O⟦X⟧ (LaurentQuotientRing O e)} (std : ∀ e, IsStd (τ e))
include hS std

omit h le in
theorem isZeta_std {la : (Af K)ˣ → O} (c : IsClassFn S la) (e) : IsZeta X S (τ e).χ ((τ e).ker X N) ((fun x => red O e (algebraMap O _ (la x))) * (τ e).tame) :=
  (τ e).isZeta N X ((std e).isGlobal hS) ⟨c.smooth.comp (red O e ∘ algebraMap O _), fun _ _ => by rw [c.princ], fun _ _ u => by rw [c.unram _ _ u]⟩

include hD
theorem euler {B J : Type} [Fintype B] [Fintype J] (η : B → (X.sys D.ps ∅).Ch →ₗ[O] O) (closed : ∀ b y, η b (d y) = 0) {dg : IsDifferentialGraded O (X.sys D.ps ∅).Ch} {n : ℤ}
    (z : J → B → cyc dg n) {a : Pl K → ℕ → Matrix J J O} (eig : ∀ v ∉ S, ∀ n j b, ∃ y, d y = hecke v n _ (z j b).1 - ∑ j', a v n j j' • (z j' b).1) :
    ∃ (I : Type) (_ : Fintype I) (s : J → Finset I) (x : _) (r : _) (f : I → Mat K N N → O), IsEuler S (alg 𝔰 S 𝒱 w) (fun v n => (a v n).map ι.e) s x r (ι.e ∘ f ·) ∧
      ∀ j la i e (ℓ : LaurentQuotientRing O e →+ O ⧸ maximalIdeal O ^ e), IsClassFn S la → (∀ x, ℓ (red O e x) = Ideal.Quotient.mk _ (x.coeff i)) →
        ∑ b, (h.rd e).bar (η b) (coeff X S ((τ e).ker X N) ((fun x => red O e (algebraMap O _ (la x))) * (τ e).tame) ℓ _ (rd X δ D e (z j b))) =
          Ideal.Quotient.mk _ ((∑ i ∈ s j, theta 𝔰 S la (x i) (r i) (f i)).coeff i) := by
  obtain ⟨I, _, s, x, r, f, cp, E⟩ := (h.isCoefs le).exists_euler 𝔰 X hS ι.e (fun _ => translate_mem_matrixCoeffs 𝔰) η closed (fun b => loc_alg 𝔰 h le hD (η b))
    (z := fun j b => z j b) (fun j b => (z j b).2.1) (fun j b => (z j b).2.2) eig
  refine ⟨I, inferInstance, s, x, r, f, E, fun j la i e ℓ c hℓ => ?_⟩
  let := (Ideal.Quotient.lift (maximalIdeal O ^ e) ((red O e).comp (algebraMap O _)) fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)).toAlgebra
  have sm (t : O) (x) : Ideal.Quotient.mk (maximalIdeal O ^ e) t • red O e x = red O e (t • x) := by rw [Algebra.smul_def t, map_mul]; rfl
  let l : LaurentQuotientRing O e →ₗ[O ⧸ maximalIdeal O ^ e] O ⧸ maximalIdeal O ^ e := ⟨ℓ.toAddHom, Ideal.Quotient.mk_surjective.forall.2 fun t =>
    (show Surjective (red O e) from Ideal.Quotient.mk_surjective).forall.2 fun x => show ℓ _ = _ * ℓ _ by rw [sm, hℓ, hℓ, (MC.𝕆.isLinear_coeff i).map_smul]; rfl⟩
  obtain ⟨π, hπ⟩ := exists_coef (π := X.principalSeriesAt (O ⧸ maximalIdeal O ^ e) T (characterModIdeal δ (maximalIdeal O ^ e))) le hS.finite (isLv_congruence_group (p := p))
  have L := Classical.epsilon_spec ((τ e).exists_isLift X.mu N)
  obtain ⟨c₀, pre, ex⟩ := L.pre
  have k := cp j _ (LaurentQuotientRing O e) _ _ (Ideal.Quotient.mk (maximalIdeal O ^ e)).toSemilinearMap π
  rw [← hπ] at k
  refine (k (h.isChange (pow_ne e)) (fun b => (h.rd e).bar (η b)) (fun b => (h.rd e).bar_eq _) _ _ _ _ l L.1 ex (isZeta_std hS std c e)).trans ?_
  rw [← hℓ, map_sum (red O e)]
  refine congrArg ℓ (Finset.sum_congr rfl fun i _ => ?_)
  rw [theta, (isCts_theta hS (E.mem i) (fun _ => c.smooth.comp _) _).red_pre _ (std e) pre]
  refine congrArg _ (funext fun y => ?_)
  rw [Function.comp_apply, mul_comm (la _), mul_smul, ← sm, Algebra.smul_def (la _), map_mul, Pi.mul_apply, Stage.Twist.tame, std e]; rfl

variable {a : Pl K → ℕ → O} {θ : ((Af K)ˣ → O) → 𝕆 O → Prop}

theorem letters (dg : IsDifferentialGraded O (X.sys D.ps ∅).Ch) (n) {A} (m : A ∈ AddSubmonoid.closure {A | Letter 𝔰 X T S δ a θ τ A}) : (∀ e, IsHom 0 (A.1 e)) ∧
    (∀ η : _ →ₗ[O] O, (∀ y, η (d y) = 0) → ∀ z : cyc dg n, ∃ v, ∀ e, (h.rd e).bar η (A.1 e (rd X δ D e z)) = Ideal.Quotient.mk _ v) ∧
    ∀ v ∉ S, ∀ i e x, d x = 0 → A.1 e (hecke v i _ x) - hecke v i _ (A.1 e x) ∈ (ordAt X T δ e).D.range := by
  have lev : IsLev p S := ⟨hS.finite, h.lev.wild.trans le⟩
  have su : X.IsSupp T ∅ := fun _ => False.elim
  have hT {v} (hv : v ∉ S) (i) : IsHom 0 (hecke v i (X.sys D.ps ∅)) := ((h.isCoefs le).isMap_hecke X lev hv i).isHom (D.left_I.valid X) (D.left_I.valid X)
  induction m using AddSubmonoid.closure_induction with
  | zero => exact ⟨fun _ => .zero, fun _ _ _ => ⟨0, by simp⟩, by simp⟩
  | add A B _ _ x y =>
    refine ⟨fun e => (x.1 e).add (y.1 e), fun η c z => ?_, fun v m i e z c => ?_⟩
    · obtain ⟨u, x⟩ := x.2.1 η c z; obtain ⟨v, y⟩ := y.2.1 η c z
      exact ⟨u + v, fun e => (map_add ..).trans (congrArg₂ (· + ·) (x e) (y e))⟩
    · simpa only [Prod.fst_add, Pi.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm] using add_mem (x.2.2 v m i e z c) (y.2.2 v m i e z c)
  | mem A m =>
  induction m with
  | one => exact ⟨fun _ => ⟨fun _ _ m => by simpa, fun _ => rfl⟩, fun η _ z => ⟨η z, fun e => (h.rd e).bar_eq ..⟩, by simp⟩
  | smul t _ x =>
    refine ⟨fun e => (x.1 e).smul (h.rd e).dg _, fun η c z => (x.2.1 η c z).elim fun u x => ⟨t * u, fun e => ?_⟩, fun v m i e z c => ?_⟩
    · simp only [LinearMap.smul_apply, map_smul, x]; rfl
    · simp only [LinearMap.smul_apply, map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (x.2.2 v m i e z c)
  | hecke u j hu _ x =>
    have M (e) {v} (hv : v ∉ S) (i) : (ordAt X T δ e).IsMap (ordAt X T δ e) id id (heckeP v i) := X.isMap_hecke h.lev (mt (le ·) hv) su i
    have H (e) : IsHom 0 (hecke u j (ordAt X T δ e)) := (M e hu j).isHom X.valid_sys X.valid_sys
    refine ⟨fun e => (H e).comp (x.1 e), fun η c z => (x.2.1 (η ∘ₗ hecke u j _) (fun y => by rw [LinearMap.comp_apply, ← (hT hu j).comm, c]) z).imp fun t k e => ?_,
      fun v hv i e z c => ?_⟩
    · have : ∀ y, (h.rd e).bar η (hecke u j _ y) = (h.rd e).bar (η ∘ₗ hecke u j _) y := (h.rd e).onto.forall.2 fun y => by
        rw [← rd_hecke_comm h le lev hu, IsRed.bar_eq, IsRed.bar_eq]; rfl
      exact (this _).trans (k e)
    · have cm : hecke u j _ * hecke v i _ = hecke v i _ * hecke u j (ordAt X T δ e) := Sys.hom_ext fun s n f m => by
        simp only [Module.End.mul_apply, hecke]
        rw [(M e hu j).map_of m, (M e hv i).map_of m, (M e hu j).map_of ((M e hv i).sub s n f m), (M e hv i).map_of ((M e hu j).sub s n f m),
          (heckeP_comm h.lev (mt (le ·) hu) (mt (le ·) hv) j i m).1]
      obtain ⟨y, k : d y = _⟩ := x.2.2 v hv i e z c
      exact ⟨_, ((H e).comm y).trans (by rw [k, map_sub]; exact congrArg (_ - ·) (LinearMap.congr_fun cm _))⟩
  | theta la t i ℓ c _ hℓ =>
    have o (e) : X.IsOrd T (ordAt X T δ e) := .sys _ _ su
    refine ⟨fun e => (isZeta_std hS std c e).isHom _ (Side.IsPair.mono (o e) le hS.finite isLv_congruence_group), fun η cl z => ?_, fun v hv i e z dz => ?_⟩
    · obtain ⟨k, g, rfl, hg⟩ := (D.finite X h.lev n).exists_span dg z
      have this (v) (hv : v ∉ S) (i j) := hg (hecke v i _ (g j)) (by simpa using (hT hv i).deg (g j).2.1) (by rw [(hT hv i).comm, show d (g j).1 = 0 from (g j).2.2, map_zero])
      choose! b hb using this
      obtain ⟨I, _, s, x, r, f, -, k⟩ := euler h le hD hS std (fun _ : Unit => η) (fun _ => cl) (fun j _ => g j) (a := fun v i => .of (b v i)) fun v m i j _ => hb v m i j
      exact ⟨_, fun e => .trans (by rw [Fintype.sum_unique]) (k 0 la i e (ℓ e) c (hℓ e))⟩
    · obtain ⟨H, -, k⟩ := ((isZeta_std hS std c e).hecke_comm (ℓ e) h.lev le (o e) (mt (le ·) hv) i).symm
      exact ⟨H z, ((k z).trans (by rw [dz, map_zero, add_zero]; rfl)).symm⟩

omit std in
theorem main (occ : Occurs 𝔰 X T S δ a θ) : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (A : Pl K → ℕ → Matrix J J O) (m : J → O) (s : J → Finset I)
    (x : _) (r : _) (h : I → Mat K N N → O), m ≠ 0 ∧ (∀ v ∉ S, A v 0 = 1 ∧ ∀ n, A v n *ᵥ m = a v n • m) ∧
    IsEuler S (alg 𝔰 S 𝒱 w) (fun v n => (A v n).map ι.e) s x r (ι.e ∘ h ·) ∧
    ∀ j la t, IsClassFn S la → θ la t → m j • t = ∑ i ∈ s j, theta 𝔰 S la (x i) (r i) (h i) := by
  obtain ⟨τ, n, std, occ⟩ := occ
  have lev : IsLev p S := ⟨hS.finite, h.lev.wild.trans le⟩
  have V : (X.sys D.ps ∅).Valid := D.left_I.valid X
  have L (A) := letters h le hD hS std V.isDifferentialGraded₂ n (a := a) (θ := θ) (A := A)
  have tf (c) (z : c ≠ (0 : O)) (x : (X.sys D.ps ∅).Ch) (e : c • x = 0) : x = 0 := by
    have M : IsCoefficientMap D.ps D.ps (c • .id) := D.mp fun _ _ => rfl
    refine M.inj X (fun f _ e => (smul_eq_zero.1 (show c • f = 0 from e)).resolve_left z) ?_
    rwa [map_zero, show M.map X = c • .id from Sys.hom_ext fun s _ f m => (M.of X m).trans (((X.sys D.ps ∅).isCo_of.lin s).smul c f m)]
  have mul (B) (k : ∀ A, Letter 𝔰 X T S δ a θ τ A → Letter 𝔰 X T S δ a θ τ (B * A)) := AddSubmonoid.closure_le (s := {A | Letter 𝔰 X T S δ a θ τ A})
    (S := .comap (AddMonoidHom.mulLeft B) (.closure {A | Letter 𝔰 X T S δ a θ τ A})) |>.2 fun A m => AddSubmonoid.subset_closure (k A m)
  obtain ⟨k, l, η, z, m, m0, cl, val, eig⟩ := exists_module V.isDifferentialGraded₂ tf (D.finite X h.lev) h.rd (.closure {A | Letter 𝔰 X T S δ a θ τ A})
    (fun t A m => mul (fun e => Ideal.Quotient.mk (maximalIdeal O ^ e) t • 1, t) (fun _ => Letter.smul t) m) (fun A m => (L A m).1) (fun A m => (L A m).2.1) occ
    (fun i : ↥Sᶜ × ℕ => hecke i.1.1 i.2 _) (fun i => ((h.isCoefs le).isMap_hecke X lev i.1.2 i.2).isHom V V) (fun i => a i.1 i.2) fun i A m =>
      ⟨_, mul (fun _ => hecke i.1.1 i.2 _, a i.1 i.2) (fun _ => Letter.hecke _ _ i.1.2) m, rfl, fun e z c => by
        rw [rd_hecke_comm h le lev i.1.2]; exact (L A m).2.2 _ i.1.2 _ e _ (by rw [(h.rd e).hom.comm, c, map_zero])⟩
  have this (v) (hv : v ∉ S) (i) : ∃ A : Matrix (Fin l) (Fin l) O, (i = 0 → A = 1) ∧ A *ᵥ m = a v i • m ∧
      ∀ j b, ∃ y, d y = hecke v i _ (z j b).1 - ∑ j', A j j' • (z j' b).1 := by
    rcases eq_or_ne i 0 with rfl | ne
    · have o : hecke v 0 (X.sys D.ps ∅) = 1 := Sys.hom_ext fun s _ f m => (((h.isCoefs le).isMap_hecke X lev hv 0).map_of m).trans <|
        have k := HeckeOperators.sph_of lev hv ((h.isCoefs le).inv f m)
        congrArg₂ _ s.map_id ((k.heckeP O).trans k.zero)
      have : a v 0 * 1 + -1 * 1 = 0 := occ _ (add_mem (AddSubmonoid.subset_closure (Letter.hecke v 0 hv .one)) (AddSubmonoid.subset_closure (Letter.smul (-1) .one)))
        fun e => (h.rd e).onto.forall.2 fun x _ _ => ⟨0, by simp [← rd_hecke_comm h le lev hv, o]⟩
      exact ⟨1, fun _ => rfl, by simp [show a v 0 = 1 by linear_combination this], fun j b => ⟨0, by simp [o, one_apply]⟩⟩
    · choose c x y using eig (⟨v, hv⟩, i)
      exact ⟨.of c, fun e => (ne e).elim, (funext x).symm, y⟩
  choose! A A0 Am Az using this
  obtain ⟨I, _, s, x, r, f, E, eq⟩ := euler h le hD hS std η cl z Az
  refine ⟨I, _, inferInstance, _, A, m, s, x, r, f, m0, fun v hv => ⟨by convert A0 v hv 0 rfl, Am v hv⟩, E, fun j la t c ht => MC.𝕆.ext fun i => ?_⟩
  have this (e) : ∃ ℓ : LaurentQuotientRing O e →+ O ⧸ maximalIdeal O ^ e, ∀ x, ℓ (red O e x) = Ideal.Quotient.mk _ (x.coeff i) :=
    ⟨QuotientAddGroup.lift ((maximalIdeal O ^ e).map (algebraMap O (𝕆 O))).toAddSubgroup
      ((Ideal.Quotient.mk (maximalIdeal O ^ e)).toAddMonoidHom.comp (.mk' _ (MC.𝕆.isLinear_coeff i).map_add))
      fun _ m => Ideal.Quotient.eq_zero_iff_mem.2 (MC.𝕆.mem_map_iff.1 m i), fun _ => rfl⟩
  choose ℓ hℓ using this
  rw [(MC.𝕆.isLinear_coeff i).map_smul, IsHausdorff.eq_iff_smodEq (I := maximalIdeal O)]
  intro e
  rw [smul_eq_mul (maximalIdeal O ^ e), Ideal.mul_top]
  exact (val j _ (AddSubmonoid.subset_closure (Letter.theta la t i ℓ c ht hℓ)) e).symm.trans (eq j la i e (ℓ e) c (hℓ e))

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
