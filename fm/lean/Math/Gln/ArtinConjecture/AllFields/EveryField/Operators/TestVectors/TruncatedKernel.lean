import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.BoundedChains
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.ThetaTestVector
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PoleBound
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B 𝒟 : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] [AddCommGroup 𝒟] {u : P} {τ : 𝔰.Twist Λ A} {S : Set (Pl K)} {M : ℕ}
  {C : Submodule Λ A} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ H : GL (Fin N) (𝒦 u) → B} {t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B}
open PartialKernel Filter
open Finsupp (liftAddHom)

variable (X : Side p K) {L : At N (GL (Fin N) (𝒦 u)) {𝔰.X.pl u}} {S₀ : Set (Pl K)} {U : Subgroup (GA K N)} {la : (Af K)ˣ → A}

theorem nat_cong {a : GA K N} (h : a ∈ cong M K N) : X.nat a ∈ cong M K N := mix_mem_cong X.P (contra_mem_cong h) h

theorem Piece.hasCond {i : 𝒟 →+ bdd Λ A (Pole p ((F u).Idx N))} (e : Piece τ i) {w : (Af K)ˣ → 𝒟 →+ B} (h : Cond N 𝔰 u M w) :
    HasCond N X {𝔰.X.pl u} (spread (dt N 𝔰 u) e.r) (liftAddHom w) M e.ι := fun a m k x g D => by
  have : (X.cls a)⁻¹ = part (wild p K \ {𝔰.X.pl u}) (X.cls a⁻¹) := by rw [← cls_part, map_inv, k, map_inv]
  simp only [ι_apply, spread_single, Finsupp.liftAddHom_apply_single]
  rw [div_eq_mul_inv, this, mul_right_comm, Side.cls, MonoidHom.comp_apply, h _ (nat_cong X (inv_mem m)), e.s_congr (y := x)]
  simp [Stage.Twist.tame, part_part, Set.diff_eq, ← Set.inter_assoc]

variable [Algebra ℤ_[p] A]

variable (τ u) in
def offOf : Off Λ 𝔰 A u := ⟨nil_of τ, τ.ψ, fun v _ => ⟨τ.𝔟 v, τ.unit v⟩⟩

variable {X} (hL : L.loc = GeneralLinearGroup.map (𝔰.X.π u)) (gl : τ.IsGlobal S) (ty : IsType J σ) {c : Ker N N K (bdd Λ A (Pole p ((F u).Idx N)))}
  {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) (bdd Λ A (Pole p ((F u).Idx N)))} (hc : ∀ s, IsPartialKernelDistribution S (offOf u τ) (s.map (filteredMapsVertex k)) (c s))
  (pa : IsPart S L (rep N Λ (F u) (psi 𝔰 τ.ψ u)) c τ.χ ρ) [TopologicalSpace B] [DiscreteTopology B]
include hL gl ty hc pa

theorem coeff_htpy {𝒜} (h : Setup X S₀ (L.nat X) J 𝒜 c ρ U S) (e : Piece τ (.id (bdd Λ A (Pole p ((F u).Idx N))))) (cls : IsClassFn S la) (cond : Cond N 𝔰 u M la)
    {ℓ : A →+ R} (cts : ContinuousOnFG Λ ℓ) : ∃ w : _ → bdd Λ A (Pole p ((F u).Idx N)) →+ B, IsClassFn S w ∧ Cond N 𝔰 u M w ∧ IsForm (spread (dt N 𝔰 u) e.r) J σ (liftAddHom w) ∧
      (∀ x D, HasSum (fun α => muTest τ J σ la ℓ x (Subtype.val (α := Pole p ((F u).Idx N) → A) D α) α) (w x D)) ∧
      IndOp.Htpy (fun _ => coeff X S (τ.ker X N) (la * τ.tame) ℓ _) (vecOp R X S₀ (L.nat X) J σ (spread (dt N 𝔰 u) e.r) (liftAddHom w) 𝒜 c e.ι U S) := by
  obtain ⟨c₀, pre, H⟩ := exists_plain_le N τ X
  obtain ⟨m, sp, hm⟩ := isSplit gl.1 hL hc τ (fun _ => rfl) pre
  have dm (D) : Kron.IsDist .univ fun U => (m U).toAddMonoidHom D := fun U V a b d => LinearMap.congr_fun (sp.dist U V a b d) D
  obtain ⟨m', int, eq⟩ := exists_int (r₀ := e.r) ℓ dm (fun g U D t => (congrArg (m U) (e.hr g D)).trans (sp.act g U D t)) ty.isSchwartz_indicator₂ (isLocallyConstant_div_det (𝔰 := 𝔰) cls)
  have cl := classFn_translates X cls fun f => against (fun U => (m U).toAddMonoidHom) (thetaVectorIntegrand J σ ℓ fun g => f (dt N 𝔰 u g))
  have t := isTw_tame gl
  have tw : IsTwFn S τ.χ (la * τ.tame) := ⟨cls.1.mul t.1, fun _ _ => by simp only [Pi.mul_apply, cls.princ, t.princ, mul_left_comm],
    fun _ _ k => by simp only [Pi.mul_apply, cls.unram _ _ k, t.unram _ _ k]⟩
  have E (x g) : (la * τ.tame) (x / (L.inc g).det) = la (x / dt N 𝔰 u g) * τ.tame x := by
    rw [det_inc X hL, Pi.mul_apply, ← L.loc_inc g, dt_loc_eq_part_det hL, div_eq_mul_inv, ← map_inv, tame_mul, tame_part, mul_one]
  refine ⟨_, cl, fun g k x => by simp only [mul_div_right_comm, cond g k], int.isForm ty.mul, fun x D => ?_,
    .trans ?_ (h.coeff ⟨int.isForm ty.mul, e.isCl X hL gl pa.act cl⟩ tw ?_ (isCoc_plain gl.1 pre.1) (ℓ := ℓ) ⟨dm, sp.box, int, fun x _ D U t => ?_⟩)⟩
  · rw [against_apply dm (isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det cls x))]
    exact hasSum_mu ty cls cts (dm D).empty (hm · D) x
  · obtain ⟨H, k⟩ := H S₀ S h.sub gl.1 _ tw R ℓ 𝒜 h.supp
    exact ⟨fun I => H I.V _, fun I I' φ _ => (k I.V _).2.2 I'.V _ φ.hom.toLinearMap fun _ => map_mem (Sh.isMap_sysOf X S₀ (Sh.idRel N R S₀) φ (subset_refl 𝒜)),
      fun I => ⟨(k I.V _).1, (k I.V _).2.1⟩⟩
  · simp only [E]; simp only [div_eq_mul_inv]
    have c : Continuous (dt N 𝔰 u) := (𝔰.X.inc u).continuous.comp GeneralLinearGroup.continuous_det
    exact ((uniform X cls).comp_continuous c.inv).comp fun f x => f x * τ.tame x
  · obtain ⟨s, k⟩ := eq x (e.s x D) U t
    rw [e.ι_apply, k, show e.s x D = _ • D from e.hs x D]
    simp only [E]
    rw [funext (Set.indicator_mul_const U _ (τ.tame x))]
    refine congrArg ℓ (.trans ?_ (integ_map (dm D) s (.mulRight A (τ.tame x))).symm)
    rw [s.integ_eq (dm _).empty, s.integ_eq (dm _).empty, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.map_smul, smul_eq_mul, LinearMap.mulRight_apply]; ring

set_option maxHeartbeats 800000 in
theorem exists_laws (h : Setup X S₀ (L.nat X) J ∅ c ρ U S) (fg : C.FG) (int : ∀ x, ∀ a ∈ C, τ.ψ x * a ∈ C) {c' ρ'} (cut : Cut.IsCoc M X S {𝔰.X.pl u} ρ' c')
    (eρ : ∀ γ D, incl C _ (ρ' γ D) = ρ γ (incl C _ D)) (ec : ∀ r Y, Kron.IsTest (invOn N S) Y → Cut.Fix M X {𝔰.X.pl u} (· ∈ Y) → incl C _ (c' r Y) = c r Y) :
    ∃ Z : _ → IndOp R X S₀ (L.nat X) J σ ∅, IsVecOp τ S M C j Z := by
  obtain ⟨e⟩ := piece_incl (N := N) (u := u) fg int
  have h' : Setup X S₀ (L.nat X) J ∅ c' ρ' U S := { h with ker := cut.1 }
  have cl {w : _ → _ →+ B} := e.isCl (ρ := ρ') (w := w) X hL gl fun γ D => by rw [eρ, pa.act]
  have hv {t} (ht : IsVec τ S M C j J σ t) := And.intro (ht.isForm fg int e) (cl ht.classFn)
  have lc {t} (ht : IsVec τ S M C j J σ t) := e.hasCond (M := M) (w := forms C t) X fun g m x => congrArg sumForm (ht.cond g m x)
  refine ⟨fun t => vecOp R X S₀ (L.nat X) J σ (spread (dt N 𝔰 u) e.r) (liftAddHom (forms C t)) ∅ c' e.ι U S, fun t t' k => ?_, fun t ht => h'.deg (hv ht) cut,
    fun t ht => h'.nat (hv ht), fun t t' ht ht' a I => ?_, fun t ht => h'.comm (hv ht) (lc ht) cut,
    fun t ht H k => h'.hecke (hv ht) (lc ht) cut ty.one k.1 k.2 (ht.forms_conv fg int e ty.test.2 k.1), fun la cls cond ℓ cts => ?_⟩
  · rw [show forms C t = forms C t' from funext fun x => congrArg sumForm (funext fun a => k x _ a.2)]
  · have k (x) : forms C (a • t + t') x = a • forms C t x + forms C t' x := sumForm_eq _ fun D => ((ht.sums x D).const_smul a).add (ht'.sums x D)
    rw [← h'.linear (hv ht) (hv ht'), show liftAddHom (forms C (a • t + t')) = a • liftAddHom (forms C t) + liftAddHom (forms C t') from
      Finsupp.addHom_ext fun x D => by simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, Finsupp.liftAddHom_apply_single, k]]
  obtain ⟨e₁⟩ := nonempty_piece (τ := τ) (i := .id (bdd Λ A (Pole p ((F u).Idx N)))) injective_id (fun _ _ => ⟨_, rfl⟩) fun _ _ _ => ⟨_, rfl⟩
  obtain ⟨w, cw, dw, fw, sum, H, nat, k⟩ := coeff_htpy hL gl ty hc pa h e₁ cls cond cts
  have er (g D) : incl C _ (e.r g D) = e₁.r g (incl C _ D) := (e.hr g D).trans (e₁.hr g _).symm
  have es (x D) : incl C _ (e.s x D) = e₁.s x (incl C _ D) := (e.hs x D).trans (e₁.hs x _).symm
  have : forms C (muTest τ J σ la ℓ) = fun x => (w x).comp (incl C _) :=
    funext fun x => sumForm_eq _ fun D => by simpa only [incl_apply fg, AddMonoidHom.comp_apply] using sum x (incl C _ D)
  refine ⟨H, nat, fun I => ⟨(k I).1, fun x m => ?_⟩⟩
  rw [this, h.cut_eq ⟨fw, e₁.isCl X hL gl pa.act cw⟩ (e₁.hasCond X dw) h' ⟨?_, cl ?_⟩ _ ec ?_ I x m]
  · exact (k I).2 x
  · rw [isForm_spread] at fw ⊢
    simp only [AddMonoidHom.comp_apply, er]; exact fun g a h b x _ => fw g a h b x _
  · exact ⟨cw.1.comp (·.comp (incl C _)), fun _ _ => by simp only [cw.princ], fun _ _ k => by simp only [cw.unram _ _ k]⟩
  · intro x g D; simp only [Piece.ι_apply, spread_single, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply, er, es]

end ArtinAllFields.EF.Op.TestVectors₂
