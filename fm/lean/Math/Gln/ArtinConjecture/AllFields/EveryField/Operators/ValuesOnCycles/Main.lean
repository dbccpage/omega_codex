import Gln.ArtinConjecture.AllFields.EveryField.Operators.ValuesOnCycles.TermOnBoxes
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.Assembly
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelCycles.CoboundaryCycles
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernel.Basic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ValuesOnCycles
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist)
open Lc (IsSch)
open ArtinAllFieldsProofs.FiniteSubmoduleSum (formalSum_congr₂ formalSum_finset_sum₃ formalSum_map_linear formalSum_mul formalSum_unique₃)
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.L.Op (Quad)
open EulerCycleRatio.KernelInterpolation (mk sl wildComponentIdele)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b n : ℕ}
  {A : Type} [CommRing A] {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  {𝔰 : Stage Q K F}

theorem fine_box {I : Type} {e : Module.Basis I k (SquareMatrix₁₃ N K)} {Y} {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (t : IsTest (Tm.fine p 𝔰.j e) Y)
    (u : ∀ v, IsTest .univ (U v)) : IsTest (Tm.fine p 𝔰.j e) (𝔰.box Y U) := by
  have h := EulerCycleRatio.KernelInterpolation.isTest_box 𝔰 ⟨t.1, t.2, fun _ m => (t.3 m).1⟩ u
  refine ⟨h.1, h.2, fun y m => ⟨h.3 m, fun T => ?_⟩⟩
  have e : idem (wild p K)ᶜ • y = idem (wild p K)ᶜ • sl p y := by rw [sl, smul_add, smul_smul, Lc.idem_sq, ← smul_add, sub_add_cancel]
  rw [ArtinAllFieldsProofs.BoxDecompositionLift.has_congr e, ArtinAllFieldsProofs.BoxDecompositionLift.kills_congr 𝔰.prime 𝔰.coprime e]
  exact (t.3 m.1).2 T

theorem ind_box (Y U) (x : Mat K N N) (g) : ind A (𝔰.box Y U) (mk 𝔰 x g) = ind A Y (sl p x) * ∏ v, ind A (U v) (g v) := by
  simp only [ind_eq, EulerCycleRatio.KernelInterpolation.mk_box, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]

theorem ind_pi {Z : Type} (W : P → Set Z) (z) : ind A (Set.univ.pi W) z = ∏ v, ind A (W v) (z v) := by simp [ind_eq, Fintype.prod_boole]

theorem map_ind {X B : Type} [CommRing B] (φ : B →+* A) (U : Set X) (x) : φ (ind B U x) = ind A U x := by simp [ind_eq]

theorem dist_ind {X : Type} [TopologicalSpace X] {O} (x : X) : IsDist O (ind A · x) := fun _ _ _ _ d => congrFun (Set.indicator_union_of_disjoint d _) x

theorem integ_ind {X : Type} (x : X) (f : X → A) : integ (ind A · x) f = f x :=
  (finsum_eq_single _ (f x) fun _ n => by simp [ind_eq, n.symm]).trans (by simp [ind_eq])

variable [Algebra ℤ_[p] A]

theorem isSchwartz_loc_central_mul (F : Model 𝔈 L) (φ : Z2 p →+* A) (nil : IsNilpotent (p : A)) {f : GL (Fin (a + b)) L → A} (h : IsCc f) :
    IsSch .univ fun y : (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) L) × GL (Fin b) L => loc f (ArtinSoluble.L.Vec.cen a F y.1.1.1 * y.1.2, ArtinSoluble.L.Vec.cen b F y.1.1.2 * y.2) := by
  obtain ⟨e, z⟩ := nil
  let _ := φ.toAlgebra
  have : loc f = cterm f := funext fun l => by
    rw [loc, cterm, Algebra.smul_def, Algebra.smul_def, ArtinAllFieldsProofs.WildPlaceContraction.ringHom_eq_of_nil z (algebraMap _ A) (φ.comp ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers)]; rfl
  rw [this]
  exact ArtinAllFieldsProofs.WildPlaceContraction.isSch_comp (ArtinAllFieldsProofs.WildPlaceContraction.isCont_cterm F (Ideal.mem_span_singleton_self _) h.1 h.2) (.id A) (e := e)
    (by simp [Ideal.span_singleton_pow, z])

theorem fullTerm_not {Y : Set (Mat K (a + b) (a + b))} (t : Y ⊆ dom p 𝔰.j K _) {x : Mat K a a} {y : Mat K b b} {v}
    (h : ¬ IsUnit (x.map (𝔰.X.π v)) ∨ ¬ IsUnit (y.map (𝔰.X.π v))) : fullTerm p A n Y (x, y) = 0 := by
  have this (w) : tri (x, y) w ∉ Y := fun m => (t m).1 _ (MayerVietoris₅.wild_mul.ge (.inl (EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v))) <| by
    simpa only [Tm.det_tri, map_mul, mul_eq_zero, EulerCycleRatio.KernelInterpolation.isUnit_π, not_not] using h
  simp [fullTerm, tameTerm, cosetSum, tri_mul, this]

variable [hp : Fact (7 ≤ p)] [NeZero N] [NeZero a] [NeZero b]

theorem nontrivial_dim {K : Type} [Field K] [NumberField K] (root : ∃ ζ : K, IsPrimitiveRoot ζ p) : Nontrivial (Fin (dimX K N)) := by
  obtain ⟨ζ, h⟩ := root
  have := minpoly.natDegree_le (A := ℚ) ζ
  rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos p), Polynomial.natDegree_cyclotomic, Nat.totient_prime Fact.out,
    ← NumberField.InfinitePlace.card_add_two_mul_card_eq_rank] at this
  refine Fin.nontrivial_iff_two_le.2 (le_trans (le_trans ?_ (Nat.le_mul_of_pos_right _ (NeZero.pos N))) (Nat.le_mul_of_pos_right _ (NeZero.pos N)))
  have := hp.1
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; omega

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ] [Algebra Λ A]

theorem lin_mu (𝔟 : Bd Λ A L) (F : Model 𝔈 L) (s) {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u) (α) :
    Lin (X := GL (Fin N) L) .univ (𝔟.mu F s χ · α) fun U => 𝔟.mu F s χ (ind A U) α := fun _ _ _ t r => by
  have h (i) := ArtinAllFieldsProofs.FiniteSubmoduleSum.isSchwartz_twist 𝔟 hχ (ArtinAllFieldsProofs.BoxDecompositionLift.isCc_indicator (t i))
  have d := ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s α
  refine .trans (congrArg (integ _) (funext fun x => ?_)) ((Lc.integ_sum d fun i _ => (h i).const_smul (r i)).trans
    (Fintype.sum_congr _ _ fun i => (Lc.integ_smul d (h i) _).trans (mul_comm _ _)))
  exact (Finset.mul_sum ..).trans (Fintype.sum_congr _ _ fun i => mul_left_comm ..)

variable (τ : 𝔰.Twist Λ A)

def ms (v) (U : Set (GL (Fin N) (𝒦 v))) (α : ArtinSoluble.C.Rec.Pole p (ArtinSoluble.L.Op.Idx F N)) : A :=
  (τ.𝔟 v).mu (F v) τ.s (τ.ψ.comp (𝔰.X.inc v).toMonoidHom) (ind A U) (poleAt v α)

variable {τ}

theorem fSum_cube_of_isPre {c} (h : τ.IsPre (N := N) c) {D : Type} [Fintype D] (w : Set D → MatrixSiteVertex k K N) {Y} {U : ∀ v, Set (GL (Fin N) (𝒦 v))}
    (t : IsTest (dom p 𝔰.j K N) Y) (u : ∀ v, IsTest .univ (U v)) :
    FSum Λ (fun α => algebraMap _ Λ (cube (𝔰.J N · Y) w α) • ∏ v, ms τ v (U v) α) (cube (c · (𝔰.box Y U)) w) := by
  simp only [cube, Kron.kuhn]
  refine formalSum_congr₂ (formalSum_finset_sum₃ Finset.univ fun π _ => ArtinAllFieldsProofs.BoxDecompositionLift.formalSum_zsmul (π.sign : ℤ) (h.box _ Y U t u)) fun α => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul, Finset.sum_smul, smul_assoc]
  rfl

variable {I I' : Type} [Fintype I] [Fintype I']

theorem fSum_apt_smul_prod_ms {c} (h : τ.IsPre c) {e : Module.Basis I k (SquareMatrix₁₃ N K)} {Y} {U : ∀ v, Set (GL (Fin N) (𝒦 v))} (t : IsTest (Tm.fine p 𝔰.j e) Y)
    (u : ∀ v, IsTest .univ (U v)) : FSum Λ (fun α => algebraMap _ Λ (apt (𝔰.J N) e Y α) • ∏ v, ms τ v (U v) α) (apt c e (𝔰.box Y U)) := by
  rw [apt, apt, Tm.cube_apply, Tm.cube_apply]; exact fSum_cube_of_isPre h _ ⟨t.1, t.2, fun _ m => (t.3 m).1⟩ u

theorem exists_isPre_lin_apt_of_isLift [Nontrivial I] (e : Module.Basis I k (SquareMatrix₁₃ N K)) {c} (h : τ.IsLift c) : ∃ c₀, τ.IsPre c₀ ∧ Lin (Tm.fine p 𝔰.j e) (integ (apt c e)) (apt c₀ e) :=
  h.pre.imp fun c₀ x => ⟨x.1, fun {_ _ U} t r => by
    have t' (i) : IsTest (dom p 𝔰.j K N) (U i) := ⟨(t i).1, (t i).2, fun _ m => ((t i).3 m).1⟩
    refine (lin_integ (KernelFaces.isDist_cube (h.dist · trivial) _) t' r).trans (Fintype.sum_congr _ _ fun i => congrArg (· * _) ?_)
    rw [apt, Tm.cube_apply, Tm.cube_apply, ← sub_eq_zero]
    exact (Kron.kuhn_sub ..).symm.trans (ThetaMeasures.PreCyc.apartment_coboundary_eq_zero e x.2 (t' i) fun y m => ((t i).3 m).2)⟩

theorem box_int (root : ∀ v, ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p) {c c₁ c₂} (h : τ.IsPre c) (h₁ : τ.IsPre c₁) (h₂ : τ.IsPre c₂) (e₁ : Module.Basis I k (SquareMatrix₁₃ a K))
    (e₂ : Module.Basis I' k (SquareMatrix₁₃ b K)) {Y} {U : ∀ v, Set (GL (Fin (a + b)) (𝒦 v))} (t : IsTest (dom p 𝔰.j K _) Y) (g : ∀ U ∈ inner k (e₁.prod e₂), GoodOn p 𝔰.j U Y)
    (u : ∀ v, IsTest .univ (U v)) (inv : ∀ v, RadInv (ind A (U v))) {w : Witt p} (C : Const 𝔰.s (cycle (𝔰.J _ · Y) n (e₁.prod e₂)) fun β =>
      w * integ (apt (𝔰.J a) e₁ · β.1) fun y₁ => integ (apt (𝔰.J b) e₂ · β.2) fun y₂ => (tameTerm p n Y (y₁, y₂) : Witt p)) :
    ∃ G, HasInt (Tm.fine p 𝔰.j e₁) (Tm.fine p 𝔰.j e₂) (algebraMap _ Λ w • kappaAll F a b τ.𝔟 τ.s ·) (apt c₁ e₁) (apt c₂ e₂) G
      (cycle (c · (𝔰.box Y U)) n (e₁.prod e₂)) ∧ ∀ z x y g h, G z (mk 𝔰 x g) (mk 𝔰 y h) =
        tameTerm p n Y (sl p x, sl p y) * ∏ v, loc (ind A (U v)) (ArtinSoluble.L.Vec.cen a (F v) (z v).1 * g v, ArtinSoluble.L.Vec.cen b (F v) (z v).2 * h v) := by
  let φ := (algebraMap Λ A).comp (algebraMap (Witt p) Λ)
  have cc (v) : IsCc (ind A (U v)) := ArtinAllFieldsProofs.BoxDecompositionLift.isCc_indicator (u v)
  obtain ⟨J, _, Y₁, Y₂, d, t₁, t₂, eY⟩ := Tm.exists_boxes n (Witt p) e₁ e₂ t g
  choose ι _ r W U₁ U₂ tW u₁ u₂ eU using fun v => steps₃ (isSchwartz_loc_central_mul (F v) (φ.comp (algebraMap _ _)) (ThetaMeasures.Stage.Twist.isNilpotent_p τ) (cc v))
  refine ⟨_, ⟨J × ∀ v, ι v, inferInstance, fun i => φ (d i.1) * ∏ v, r v (i.2 v), fun i => Set.univ.pi fun v => W v (i.2 v), _, _,
    fun i => ⟨isCompact_univ_pi fun v => (tW v _).1, isOpen_set_pi Set.finite_univ fun v _ => (tW v _).2, Set.subset_univ _⟩,
    fun i => fine_box (t₁ i.1) fun v => u₁ v (i.2 v), fun i => fine_box (t₂ i.1) fun v => u₂ v (i.2 v), fun _ _ _ => rfl, ?_⟩, fun z x y g h => ?_⟩
  swap
  · have := congrArg φ (eY _ _ (dist_ind (sl p x)) (dist_ind (sl p y)))
    simp only [integ_ind, map_intCast, map_sum, map_mul, map_ind] at this
    rw [this, Fintype.prod_congr _ _ fun v => eU v (z v) (g v) (h v), Fintype.prod_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => ?_
    simp only [ind_box, ind_pi, Finset.prod_mul_distrib]; ring
  obtain ⟨y, y₁, y₂⟩ := Const.fsum Q τ.𝔟 τ.s (χ := fun v => τ.ψ.comp (𝔰.X.inc v).toMonoidHom) τ.unit root C cc inv
  have dJ (N) [NeZero N] {I : Type} [Fintype I] (e : I → SquareMatrix₁₃ N K) (α) : IsDist (dom p 𝔰.j K N) (apt (𝔰.J N) e · α) := fun _ _ a b c => by
    simp only [apt, Tm.cube_apply, (𝔰.isJ N).dist _ _ _ a b c]; exact Kron.kuhn_add _ _ _
  refine (formalSum_unique₃ (fSum_cube_of_isPre h _ t u) y₁).trans (formalSum_unique₃ y₂ (formalSum_congr₂ (formalSum_finset_sum₃ .univ fun (i : J × ∀ v, ι v) _ =>
    formalSum_map_linear (formalSum_mul (fSum_apt_smul_prod_ms h₁ (t₁ i.1) fun v => u₁ v (i.2 v)) (fSum_apt_smul_prod_ms h₂ (t₂ i.1) fun v => u₂ v (i.2 v))) (.mulLeft Λ
      (φ (d i.1) * (∏ v, r v (i.2 v)) * algebraMap _ Λ w • kappaAll F a b τ.𝔟 τ.s (Set.univ.pi fun v => W v (i.2 v))))) fun β => ?_))
  have E (v) := HasInt.eq (μ := (ms τ v · β.1)) (ν := (ms τ v · β.2)) ⟨ι v, inferInstance, r v, W v, U₁ v, U₂ v, tW v, u₁ v, u₂ v, eU v, rfl⟩
    (lin_integ (ArtinAllFieldsProofs.KappaDistributionProduct.isUnitDist_fac F a b τ.𝔟 τ.s Q root v).dist) (lin_mu _ (F v) τ.s (χ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom) (τ.unit v) (poleAt v β.1))
    (lin_mu _ (F v) τ.s (χ := τ.ψ.comp (𝔰.X.inc v).toMonoidHom) (τ.unit v) (poleAt v β.2))
  refine (congrArg _ (Fintype.prod_congr _ _ E)).trans ?_
  rw [eY _ _ (dJ a e₁ _) (dJ b e₂ _), Fintype.prod_sum, Finset.mul_sum, map_sum, Finset.sum_smul_sum, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => ?_
  simp only [LinearMap.mulLeft_apply, (ArtinAllFieldsProofs.KappaDistributionProduct.kappaAll_spec F a b τ.𝔟 τ.s Q root).2 _ fun v => (tW v (i v)).isClopen, Algebra.smul_def, map_mul,
    Finset.prod_mul_distrib, φ, RingHom.comp_apply]
  ring

theorem onCycles (root : ∃ ζ : K, IsPrimitiveRoot ζ p) {w : Witt p}
    (C : ∀ (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) Y, IsTest (dom p 𝔰.j K (a + b)) Y →
      (∀ U ∈ inner k (e₁.prod e₂), GoodOn p 𝔰.j U Y) → ∀ᶠ n in big p, Const 𝔰.s (cycle (𝔰.J _ · Y) n (e₁.prod e₂)) fun β =>
        w * integ (apt (𝔰.J a) e₁ · β.1) fun y₁ => integ (apt (𝔰.J b) e₂ · β.2) fun y₂ => (tameTerm p n Y (y₁, y₂) : Witt p))
    {c c₁ c₂} (h : τ.IsLift c) (h₁ : τ.IsLift c₁) (h₂ : τ.IsLift c₂) : OnCycles (a := a) (b := b) p 𝔰.j (τ.κ a b w) c c₁ c₂ := by
  intro e₁ e₂ Y f
  have := nontrivial_dim (N := a) root
  have := nontrivial_dim (N := b) root
  have : Nontrivial (Fin (dimX K a) ⊕ Fin (dimX K b)) := Sum.inl_injective.nontrivial
  have rootv (v) : ∃ ζ : 𝒦 v, IsPrimitiveRoot ζ p := root.elim fun _ h => ⟨_, h.map_of_injective ((𝔰.X.π v).comp (algebraMap K (Af K))).injective⟩
  obtain ⟨c₀, p₀, x₀⟩ := h.pre
  obtain ⟨d₁, p₁, l₁⟩ := exists_isPre_lin_apt_of_isLift e₁ h₁
  obtain ⟨d₂, p₂, l₂⟩ := exists_isPre_lin_apt_of_isLift e₂ h₂
  obtain ⟨ι, _, Y, U, dis, rfl, H⟩ := ArtinAllFieldsProofs.BoxDecompositionLift.cutProp 𝔰 a b Y f.test f.inv
  choose t tb u inv tr using H
  have g (i) : ∀ V ∈ inner k (e₁.prod e₂), GoodOn p 𝔰.j V (Y i) := fun V m y h => by
    obtain ⟨z, h, e⟩ := tr i y h
    rw [ArtinAllFieldsProofs.BoxDecompositionLift.has_congr e, ArtinAllFieldsProofs.BoxDecompositionLift.kills_congr 𝔰.prime 𝔰.coprime e]
    exact f.good V m z (Set.mem_iUnion_of_mem i h)
  filter_upwards [ThetaMeasures.PreCyc.cycle_congr _ f x₀, eventually_all.2 fun i => C e₁ e₂ _ (t i) (g i), Tm.big_dvd 𝔰.coprime] with n e C np
  choose G hG eG using fun i => box_int rootv p₀ p₁ p₂ e₁ e₂ (t i) (g i) (u i) (inv i A) (C i)
  have s (r) : c₀ r (⋃ i, 𝔰.box (Y i) (U i)) = ∑ i, c₀ r (𝔰.box (Y i) (U i)) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using (ArtinAllFieldsProofs.BoxDecompositionLift.dist_biUnion (p₀.dist r trivial) .univ tb dis).1
  have H := HasInt.sum hG
  have key (z x y) : ∑ i, G i z x y = fullTerm p A n (⋃ i, 𝔰.box (Y i) (U i)) ((𝔰.cen (Prod.fst ∘ z)).val • x, (𝔰.cen (Prod.snd ∘ z)).val • y) := by
    obtain ⟨J, _, r, W, B₁, B₂, -, t₁, t₂, E, -⟩ := H
    have off {N I} {e : Module.Basis I k (SquareMatrix₁₃ N K)} {B} (t : IsTest (Tm.fine p 𝔰.j e) B) {x : Mat K N N} {v} (n : ¬ IsUnit (x.map (𝔰.X.π v))) : ind A B x = 0 :=
      if_neg fun m => n ((EulerCycleRatio.KernelInterpolation.isUnit_π 𝔰 v).2 ((t.3 m).1.1 _ (MayerVietoris₅.wild_mul.ge (.inl (EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v)))))
    obtain ⟨v, n⟩ | ⟨x, g, rfl⟩ := (EulerCycleRatio.KernelInterpolation.mk_or 𝔰 x).symm
    · rw [fullTerm_not f.test.3 (.inl (EulerCycleRatio.KernelInterpolation.smul_not 𝔰 n _))]; exact (E ..).trans (by simp [off (t₁ _) n])
    obtain ⟨v, n⟩ | ⟨y, h, rfl⟩ := (EulerCycleRatio.KernelInterpolation.mk_or 𝔰 y).symm
    · rw [fullTerm_not f.test.3 (.inr (EulerCycleRatio.KernelInterpolation.smul_not 𝔰 n _))]; exact (E ..).trans (by simp [off (t₂ _) n])
    have cen {N} (z) (x : Mat K N N) (g) : (𝔰.cen z).val • mk 𝔰 x g = mk 𝔰 x fun v => ArtinSoluble.L.Vec.cen N (F v) (z v) * g v := EulerCycleRatio.KernelInterpolation.wildComponentIdele_smul_mk 𝔰 g _
    rw [cen, cen, fullTerm_eq 𝔰 (fun z => np.2 (by simp [z])) dis (t · |>.1) (fun i v => ArtinAllFieldsProofs.BoxDecompositionLift.isCc_indicator (u i v)) (inv · A)]
    exact Fintype.sum_congr _ _ fun i => eG ..
  simp only [key] at H
  rw [e]
  simp only [s]
  exact (Tm.cube_sum ..).trans (H.eq (lin_integ ((ArtinAllFieldsProofs.KappaDistributionProduct.kappaAll_spec F a b τ.𝔟 τ.s Q rootv).1.map
    (DistribSMul.toAddMonoidHom A (algebraMap _ Λ w)))) l₁ l₂).symm

end ArtinAllFields.EF.Op.ValuesOnCycles
