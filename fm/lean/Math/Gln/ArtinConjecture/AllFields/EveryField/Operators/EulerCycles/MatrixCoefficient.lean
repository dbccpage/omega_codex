import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ThetaDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ZetaCorrespondence.SmoothReduction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.EulerProduct
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {O C W B I J : Type} [Fintype B] [Fintype J] [CommRing O] [CommRing C] [AddCommGroup W] [Module O W] (X : Side p K) {S : Set (Pl K)} {𝒮 : Submodule O (GA K N → W)}

open ZetaCorrespondence₂ Lc

namespace ZetaCorrespondence₂
section
variable {K : Type} [Field K] [NumberField K] [Algebra k K] (X : Side p K) {S : Set (Pl K)} {𝒮 : Submodule O (GA K N → W)} (η : (X.sys 𝒮 ∅).Ch →ₗ[O] O)

variable (S) in
def coefs : Set (Mat K N N → O) :=
  {α | ∃ f ∈ 𝒮, ∃ t x x' a, ∀ y g, Tr.Rel S y g → α y = η (Sys.of _ t (Tr.carry S (cong p K N) f (x * part S (X.nat g) * x') a))}

theorem stable : Stable (coefs X S η) := fun b b' _ ⟨f, m, t, x, x', a, e⟩ =>
  ⟨f, m, t, x * part S (X.nat b), part S (X.nat b') * x', a, fun _ _ r => (e _ _ ((r.left b).mul b')).trans (by simp only [map_mul, mul_assoc])⟩

theorem exists_mu (h : IsCoefs p S 𝒮) (closed : ∀ y, η (d y) = 0) : ∃ μ, IsMu X S (coefs X S η) 𝒮 μ ∧ ∀ f t, (μ f).1 t = η (Sys.of _ t f) := by
  have v := h.valid X
  have c := Sys.isCo_of (X.sys 𝒮 ∅)
  refine ⟨fun f => ⟨fun t => η (Sys.of _ t f), fun t => ?_, fun t b => (congrArg η (Sys.of_eq_zero (b.imp_right fun ⟨F, a, b, s⟩ =>
    .inr fun _ al => (((al F s).resolve_left a).resolve_left b).elim))).trans η.map_zero⟩,
    ⟨⟨fun f m f' m' => Subtype.ext (funext fun t => (congrArg η ((c.lin t).add f m f' m')).trans (η.map_add ..)),
      fun r f m => Subtype.ext (funext fun t => (congrArg η ((c.lin t).smul r f m)).trans (η.map_smul ..))⟩,
    fun γ f m => Subtype.ext (funext fun t => congrArg η ?_), fun f m t a o => ⟨f, m, t, o, part S a, a, fun y g r => by simp only [pt_eq X r, map_mul, mul_assoc]⟩⟩, fun _ _ => rfl⟩
  · by_cases m : f ∈ 𝒮
    · rw [← ArtinSoluble.Z.K.map_cob η, ← v.d_of (s := t) m, closed]
    · simp only [fun t => Sys.of_eq_zero (Φ := X.sys 𝒮 ∅) (s := t) (.inr (.inl m)), map_zero]; exact (relativeCocycles₂ N K O).zero_mem.1 t
  · refine (c.inv γ (t.map (γ⁻¹ • ·)) f m (v.sub_act γ t f m)).symm.trans (congrArg (Sys.of _ · _) ?_)
    rw [List.map_map]; exact List.map_id'' (smul_inv_smul γ) t

theorem near_rel (fin : S.Finite) {y : Mat K N N} (m : y ∈ invOn N S) : ∃ g, ∀ V ∈ 𝓝 g, ∀ᶠ y in 𝓝 y, ∃ g ∈ V, Tr.Rel S y g := by
  obtain ⟨L, c, r⟩ := Tr.exists_lift (N := N) fin
  exact ⟨L ⟨y, m⟩, fun V h => mem_of_superset ((Tr.isOpen_invOn fin).isOpenMap_subtype_val.image_mem_nhds (c.tendsto _ h)) fun _ ⟨z, k, e⟩ => ⟨_, k, e ▸ r z⟩⟩

theorem comp_mem_locs (fin : S.Finite) (e : O →+* C) {𝒜 : Set (Mat K N N → C)} (st : Stable 𝒜)
    (loc : ∀ f ∈ 𝒮, ∀ t x a, ∃ α ∈ Submodule.span C 𝒜, ∀ᶠ g : GA K N in 𝓝 1, ∀ y, Tr.Rel S y g → e (η (Sys.of _ t (Tr.carry S (cong p K N) f (X.nat g * x) a))) = α y)
    (h) (m : h ∈ locs S (coefs X S η)) : e ∘ h ∈ locs S 𝒜 := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b => exact (congrArg (· ∈ locs S 𝒜) (funext fun _ => e.map_add ..)).mpr (add_mem a b)
  | smul c f _ a => exact (congrArg (· ∈ locs S 𝒜) (funext fun y => e.map_mul c (f y))).mpr (Submodule.smul_mem _ (e c) a)
  | mem _ m =>
    obtain ⟨U, u, α, ⟨f, m, t, x, x', a, k⟩, rfl⟩ := m
    rw [← Set.indicator_comp_of_zero e.map_zero]
    refine (mem_locs_iff_compact_support_locally_span fin).2 ⟨⟨U, u.3, u.1, Set.support_indicator_subset⟩, fun y inv => ?_⟩
    by_cases c : y ∈ U
    swap; · exact ⟨0, zero_mem _, (u.isClopen.compl.2.eventually_mem c).mono fun _ c => Set.indicator_of_notMem c _⟩
    obtain ⟨g₀, near⟩ := near_rel fin inv
    obtain ⟨β, mβ, l⟩ := loc f m t (x * part S (X.nat g₀) * x') a
    refine ⟨_, (Submodule.span_le (p := (Submodule.span C 𝒜).comap (LinearMap.funLeft C C (mulHomeo (X.nat x) (g₀⁻¹ * (X.nat x)⁻¹))))).2
      (fun α m => Submodule.subset_span (st _ _ α m)) mβ, ?_⟩
    filter_upwards [u.2.eventually_mem c, near _ (Continuous.tendsto' (f := fun g => X.nat x * part S (g * g₀⁻¹) * (X.nat x)⁻¹)
      ((((continuous_part (T := S)).comp (continuous_mul_const g₀⁻¹)).const_mul _).mul_const _) g₀ 1 (by simp) l)] with z mz ⟨g, l, r⟩
    rw [Set.indicator_of_mem mz, Function.comp, k z g r]
    refine .trans ?_ (l _ (((r.left _).mul _).congr (by simp [part_part, mul_assoc])))
    simp [X.nat_nat, X.nat_part, mul_assoc]

theorem isSch_of_mem_locs_one {h : Mat K N N → C} (m : h ∈ locs S {1}) : IsSch (invOn N S) h := by
  induction m using Submodule.span_induction with
  | zero => exact .zero
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c
  | mem _ m => obtain ⟨U, u, _, rfl, rfl⟩ := m; exact .ite u 1

variable [Algebra O C] {𝒜₀ : Set (Mat K N N → O)} {𝒜 : Set (Mat K N N → C)} {G : (Af K)ˣ → List (MatrixSiteVertex k K N) → (Mat K N N → C) →ₗ[C] C} (c : IsCo S (locs S 𝒜) G)
include c

theorem co_rep (x r) {h} (m : h ∈ locs S 𝒜) : G (dv S x).rep r h = G x r h := by
  obtain ⟨u, hu, e⟩ := exists_unit (divisor_rep (dv S x))
  rw [e, c.unram x u hu r h m]

theorem co_mul (D : IdealsPrimeTo S) (x r) {h} (m : h ∈ locs S 𝒜) : G (D * dv S x).rep r h = G (D.rep * x) r h := by rw [← co_rep c (_ * x) r m, map_mul, divisor_rep]

theorem isModuleValuedCorrespondence_algebraMap_comp (mem : ∀ h ∈ locs S 𝒜₀, algebraMap O C ∘ h ∈ locs S 𝒜) : IsModuleValuedCorrespondence 𝒜₀ fun (D : IdealsPrimeTo S) r h => G D.rep r (algebraMap O C ∘ h) where
  lin D r :=
    let L := (G D.rep r).restrictScalars O ∘ₗ (Algebra.linearMap O C).compLeft _
    ⟨fun a _ b _ => L.map_add a b, fun c a _ => L.map_smul c a⟩
  dead _ r d h m := c.dead _ r d _ (mem h m)
  inv D γ r h m := (co_mul c D _ _ (mem h m)).trans (c.inv _ γ r _ (mem h m))

theorem isModuleValuedCorrespondence_indicator (fin : S.Finite) (mem : ∀ h ∈ locs S 𝒜₀, algebraMap O C ∘ h ∈ locs S 𝒜) {v} (hv : v ∉ S) :
    IsModuleValuedCorrespondence 𝒜₀ fun (D : IdealsPrimeTo S) r h => G D.rep r (algebraMap O C ∘ {y | ArtinSoluble.Z.K.Ad.val v (D.rep.val * y.det) = 1}.indicator h) := by
  have k : IsCut (S := S) fun e => e ⟨v, hv⟩ = 1 := isClopen_val v 0
  refine (congrArg (IsModuleValuedCorrespondence 𝒜₀) (funext₃ fun D r h => ?_)).mp (isModuleValuedCorrespondence_algebraMap_comp (c.mul (EulerCycleRatio.cut (S := S) C fun e => e ⟨v, hv⟩ = 1) (fun x h => mul_mem_locs_of_locally_constant fin (k.isOff le_rfl x).1)
    (fun x u hu => funext fun y => by simp only [EulerCycleRatio.cut, Units.val_mul, map_mul, hu v hv, mul_one]) fun x γ y _ => by simp only [EulerCycleRatio.cut, det_move]; split_ifs <;> rfl) mem)
  exact congrArg (G _ r) (funext fun y => by simp [EulerCycleRatio.cut, Set.indicator_apply, apply_ite (algebraMap O C)])
end
end ZetaCorrespondence₂

theorem matrixCoeffs_eq_of_rel {𝒱 : Weight N} {w} : ∀ α ∈ auxiliaryInstance 𝔰 𝒱 w, ∀ y g, Tr.Rel (wild p K) y g → α y = α g.val :=
  fun _ ⟨_, e⟩ _ _ r => e ▸ (LocallyAlgebraicSpan.wildPlacesProduct_eq_prod 𝔰 le_rfl r _).trans (LocallyAlgebraicSpan.wildPlacesProduct_eq_prod 𝔰 le_rfl rfl _).symm

variable (S) in
def Computes (η : B → (X.sys 𝒮 ∅).Ch →ₗ[O] O) (z : B → (X.sys 𝒮 ∅).Ch) (s : Finset I) (x : I → (Af K)ˣ) (r : I → List (MatrixSiteVertex k K N)) (h : I → Mat K N N → O) : Prop :=
  ∀ (R A W' : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra ℤ_[p] A] [AddCommGroup W'] [Module R W'] (φ : O →+* R) (u : W →ₛₗ[φ] W') π,
    IsChange u (X.sys 𝒮 ∅) (X.sys (coef S (cong p K N) π) ∅) →
    ∀ η' : B → (X.sys (coef S (cong p K N) π) ∅).Ch →ₗ[R] R, (∀ b y, η' b (change u _ _ y) = φ (η b y)) →
    ∀ (χ : Kˣ →* A) c c₀ la (ℓ : A →ₗ[R] R), (site p 𝔰.j k N χ (wild p K)).IsCocycle (dimX K N) c → (site p 𝔰.j k N χ ∅).IsExact (c - c₀) →
      IsZeta X S χ (toKer X c) la →
      ∑ b, η' b (coeff X S (toKer X c) la ℓ.toAddMonoidHom _ (change u _ _ (z b))) = ℓ (∑ i ∈ s, integ (c₀ (r i)) fun y => φ (h i y) • la (cl S (x i) y))

set_option maxHeartbeats 800000 in
theorem IsCoefs.exists_euler (h𝒮 : IsCoefs p S 𝒮) (hS : 𝔰.IsModulus S) (e : O →+* C) {𝒜 : Set (Mat K N N → C)}
    (st : ∀ α ∈ 𝒜, ∀ g g' : GA K N, (fun y => α (g.val * y * g'.val)) ∈ 𝒜) (η : B → (X.sys 𝒮 ∅).Ch →ₗ[O] O) (closed : ∀ b y, η b (d y) = 0)
    (loc : ∀ b, ∀ f ∈ 𝒮, ∀ t x a, ∃ α ∈ Submodule.span C 𝒜, ∀ᶠ g : GA K N in 𝓝 1, e (η b (Sys.of _ t (Tr.carry S (cong p K N) f (X.nat g * x) a))) = α g.val)
    {n : ℤ} {z : J → B → (X.sys 𝒮 ∅).Ch} (deg : ∀ j b, z j b ∈ DifferentialGrading.X n) (cyc : ∀ j b, d (z j b) = 0) {a : Pl K → ℕ → Matrix J J O}
    (eig : ∀ v ∉ S, ∀ n j b, ∃ y, d y = hecke v n _ (z j b) - ∑ j', a v n j j' • z j' b) [Algebra ℤ_[p] O]
    (dep : ∀ α ∈ 𝒜, ∀ y g, Tr.Rel (wild p K) y g → α y = α g.val := by exact matrixCoeffs_eq_of_rel _) :
    ∃ (I : Type) (_ : Fintype I) (s : J → Finset I) (x : _) (r : _) (h : _), (∀ j, Computes 𝔰 X S η (z j) (s j) x r h) ∧
      IsEuler S (locs S 𝒜) (fun v n => (a v n).map e) s x r (e ∘ h ·) := by
  have lev : IsLev p S := ⟨hS.finite, (Set.subset_union_left.trans MayerVietoris₅.wild_mul.ge).trans hS.lt.le⟩
  choose μ hμ eμ using fun b => exists_mu X (η b) h𝒮 (closed b)
  have sb b := stable (S := S) X (η b)
  choose I _ c mc ec using fun j b => exists_cycle k X h𝒮 lev (hμ b) (sb b) (deg j b) (cyc j b)
  have mem b := comp_mem_locs X (η b) lev.1 e (fun g g' α m => st α m g g') fun f m t x a => (loc b f m t x a).imp fun α h => ⟨h.1, h.2.mono fun g k y r =>
    k.trans (LinearMap.eqOn_span (f := LinearMap.proj y) (g := LinearMap.proj (R := C) (φ := fun _ : Mat K N N => C) g.val) (fun α m => dep α m y g (rel_mono r lev.2)) h.1).symm⟩
  let _ := e.toAlgebra
  refine ⟨Σ j b, I j b, inferInstance, fun j => .sigma {j} fun _ => .univ, fun i => (c _ _ i.2.2).1.rep, fun i => (c _ _ i.2.2).2.1, fun i => (c _ _ i.2.2).2.2,
    fun j R A W' _ _ _ _ _ _ φ u π ch η' hη χ κ κ₀ la ℓ hκ ⟨β, hβ, eβ⟩ Z => ?_, fun i => mem _ _ (mc _ _ _).1,
    fun i y n => (mc _ _ _).2 y (ne_zero_of_map n), fun G co j => ?_, fun G co cl v hv j => ?_⟩
  all_goals simp only [Finset.sum_sigma, Finset.sum_singleton, Fintype.sum_sigma]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := Fact.mk 𝔰.prime
    let _ : Module O A := .compHom A φ
    have hL t g (m : g ∈ 𝒮) : η' b (Sys.of _ t (u ∘ g)) = φ (η b (Sys.of _ t g)) := by rw [← hη, ch.of (s := t) m]
    have sch h m := isSch_of_mem_locs_one <| comp_mem_locs X (η b) lev.1 φ (𝒜 := {1}) (by rintro _ _ _ rfl; rfl) (fun f m t x a =>
      ⟨φ (η b (Sys.of _ t (Tr.carry S (cong p K N) f (X.nat 1 * x) a))) • 1, Submodule.smul_mem _ _ (Submodule.subset_span rfl), by
        have k x : u ∘ Tr.carry S (cong p K N) f x a = Tr.carry S (cong p K N) (u ∘ f) x a := funext fun _ => by simp only [Function.comp, Tr.carry, apply_ite u, map_zero]
        filter_upwards [((Tr.carry_smooth (U₁ := cong p K N) (ch.sub t f m) a).comp_continuous (f := fun g => X.nat g * x) ((continuous_nat X).mul_const x)).eventually_eq 1] with g e y _
        rw [← hL _ _ (h𝒮.carry f m _ _), ← hL _ _ (h𝒮.carry f m _ _), k, k]
        exact (congrArg (fun f => η' b (Sys.of _ t f)) e).trans (mul_one _).symm⟩) h m
    have hb {T κ} (h : (site p 𝔰.j k N χ T).IsCochain κ) := isModuleValuedCorrespondence_ofKer φ (fun _ _ => rfl) lev.1 hS.lt Z.cls sch h
    refine .trans (b := ℓ (value X S 𝒮 (μ b) (ofKer S φ la κ) (z j b))) ?_ (congrArg ℓ ?_)
    · induction z j b using Sys.Ch.ind with
      | add x y a b => simp only [map_add, a, b]
      | of s f m =>
        have k : X.IsPair' S S (cong p K N) (cong p K N) _ _ := .sys π ∅ (by simp [Side.IsSupp])
        rw [ch.of m, ZetaCoefficients.coeff_eq, ZetaCoefficients.coeffGen_of (h := Z.toZ') (k := k) (m := ch.sub s f m)]
        have l := (Sys.isCo_of (X.sys (coef S (cong p K N) π) ∅)).lin
        exact (ZetaCoefficients.map_coeffCo Z.toZ' k (ch.sub s f m) _ (η' b).toAddMonoidHom (η := fun t g => η' b (Sys.of _ t g)) fun _ _ _ => rfl).trans
          (coeffCo_eq X φ h𝒮 lev (hμ b) u m (sb b) hS.lt sch (hb hκ.1) (hκ.dist · trivial) Z ℓ (π := π)
            (fun t => ⟨fun f m f' m' => by rw [(l t).add f m f' m', map_add], fun r f m => by rw [(l t).smul r f m, map_smul]⟩)
            (fun t g m => ⟨ch.sub t g m, eμ b g t ▸ hL t g m⟩) s)
    rw [(ec j b A _ (hb hκ.1)).1]
    refine .trans (sub_eq_self.2 (ec j b A _ (hb hβ)).2).symm ((Finset.sum_sub_distrib ..).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    have s := (isSch_smul_twFn_cl φ lev.1 Z.cls (sch _ (mc j b i).1) (c j b i).1.rep).mono (KernelFaces.invOn_le hS.lt)
    simp only [ofKer]
    rw [← integ_cob (fun t _ => hβ.dist t trivial) s, ← integ_sub_left (hκ.dist _ trivial).empty (Kron.IsDist.cob fun t _ => hβ.dist t trivial).empty s]
    exact integ_congr s fun U t _ => (congrArg _ (eβ _ U trivial t).symm).trans (sub_sub_cancel ..)
  · exact Finset.sum_eq_zero fun b _ => (ec j b C _ (isModuleValuedCorrespondence_algebraMap_comp co (mem b))).2
  simp only [Finset.mul_sum (Finset.univ (α := B)), Finset.sum_comm (t := Finset.univ (α := B))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := isModuleValuedCorrespondence_algebraMap_comp co (mem b)
  have hc := isModuleValuedCorrespondence_indicator co lev.1 (mem b) hv
  simp only [Set.indicator_comp_of_zero e.map_zero]
  refine (ec j b C _ hc).1.symm.trans ((value_hecke X h𝒮 lev (hμ b) (sb b) hb hv hc _).trans (Finset.sum_congr rfl fun n _ => ?_))
  obtain ⟨y, hy⟩ := eig v hv n j b
  rw [← eq_sub_iff_add_eq.1 hy, map_add, value_d X h𝒮 lev (hμ b) (sb b) (hb.shift _) fun D r h m => cl _ r _ (mem b h m), zero_add, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_smul, (ec j' b C _ (hb.shift _)).1]
  exact congrArg (e (a v n j j') * ·) (Finset.sum_congr rfl fun i _ => co_mul co _ _ _ (mem b _ (mc j' b i).1))

end ArtinAllFields.EF.Op.EulerCycleRatio
