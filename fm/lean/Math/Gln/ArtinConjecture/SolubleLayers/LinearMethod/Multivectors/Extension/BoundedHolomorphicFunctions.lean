import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.TwistApproximation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars
variable {p : ℕ} [Fact p.Prime] {k C A R G G' W V : Type} [NontriviallyNormedField k] [NormedField C] [NormedAlgebra k C]
  [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G'] [NormedAddCommGroup W]
  [Fintype V] [DecidableEq V] {E : V → Type} [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace k (E v)]

theorem unif_multi [NormedSpace k W] {X : Type} {M : Submonoid (X → k)} {Y : Set X} (hM : UnifLim.Bdd M Y) (σ : ContinuousMultilinearMap k E W)
    {a : ∀ i, X → E i} (h : ∀ i, UnifLim M Y (a i)) : UnifLim M Y fun χ => σ (a · χ) := by
  have key {U : Type} [NormedAddCommGroup U] [NormedSpace k U] {n : ℕ} {σ : X → U [×n]→L[k] W} (hσ : UnifLim M Y σ)
      {a : Fin n → X → U} (h : ∀ i, UnifLim M Y (a i)) : UnifLim M Y fun χ => σ χ (a · χ) := by
    induction n with
    | zero => exact (hσ.map (ContinuousMultilinearMap.apply k _ W 0)).congr fun χ _ => congrArg (σ χ) (Subsingleton.elim _ _)
    | succ n ih =>
      have := (hσ.map (continuousMultilinearCurryLeftEquiv k _ W).toLinearIsometry.toContinuousLinearMap).bilin hM
        (ContinuousLinearMap.coeLM k) (fun f x => f.le_opNorm x) (h 0)
      exact (ih this fun i => h i.succ).congr fun χ _ => congrArg (σ χ) (Fin.cons_self_tail (a · χ))
  let b (i : V) (χ) : ∀ i, E i := Pi.single i (a i χ)
  have := key (.const ((σ.compContinuousLinearMap fun i => .proj i).domDomCongr (Fintype.equivFin V)))
    (a := fun i => b ((Fintype.equivFin V).symm i)) fun i => (h _).map (.single k E _)
  simp only [ContinuousMultilinearMap.domDomCongr_apply, Equiv.symm_apply_apply] at this
  simpa [b] using this

section
variable [NormedSpace C W] {M M' : Submonoid (Chars G C → C)} {Y Y' : Set (Chars G C)} {f : Chars G C → W}

theorem unif_le (h : UnifLim M Y f) (le : M ≤ M') : UnifLim M' Y f := fun ε e => (h ε e).imp fun g => And.imp_left fun h => by
  induction h with
  | single h v => exact .single (le h) v
  | add _ _ a b => exact a.add b

variable (M Y f) in
def Tame : Prop := (∀ X, Affinoid X → UnifLim M (X ∩ Y) f) ∧ ∃ B, ∀ χ ∈ Y, ‖f χ‖ ≤ B

theorem Tame.mono (h : Tame M Y f) (le : M ≤ M') (sub : Y' ⊆ Y) : Tame M' Y' f :=
  ⟨fun X a => unif_le ((h.1 X a).mono (Set.inter_subset_inter_right _ sub)) le, h.2.imp fun _ h χ m => h χ (sub m)⟩

theorem Tame.of_approx (h : Approx Y f) (aff : Affinoid Y) {Z : Set (Chars G' C)} {ν : Chars G C} {φ : G →ₜ* G'} (m : ∀ χ ∈ Z, ν * χ.comp φ ∈ Y) :
    Tame (monomials G' C) Z fun χ => f (ν * χ.comp φ) :=
  ⟨fun _ a => (h.affine (a.mono Set.inter_subset_left) ν φ fun χ h => m χ h.2).unif, (h.unif.bdd aff.unif).imp fun _ h χ l => h _ (m χ l)⟩

theorem le_laurent (E : Edge p G) : monomials G C ≤ E.laurent C := by rintro _ ⟨g, rfl⟩; exact ⟨g, 0, by simp⟩

variable [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C]

theorem tame_of_over {E : Edge p G} (h : E.OverFun f) : ∃ c, Tame (E.laurent C) (E.nearSet C (c + 1)) f :=
  let ⟨B, b⟩ := h.2; (h.1.eventually.and (E.eventually_near'.1 b)).exists.imp fun _ h => ⟨fun _ => h.1.unif, B, h.2⟩

variable (C) in
theorem affinoid_loc [CompactSpace G] {K : PField p} [FiniteDimensional ℚ_[p] K] {φ : Kˣ →ₜ* G} {B : Set G} (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → φ u ∈ B)
    {r : ℝ} (hr : r < 1) : Affinoid ((·.comp φ) '' ball C B r) := by
  have := LocalCharacterWeights.ultra p K
  have := Vec.CoefficientExtension₂.zpFinite p K
  refine ⟨fun g => ⟨1, Set.forall_mem_image.2 fun χ _ => (Chars.norm_eq_one χ (φ g)).le⟩, fun ε hε => ?_⟩
  exact (Vec.CoefficientExtension₂.isOpen_U K).isOpenMap_subtype_val.nhds_le (1 : Vec.CoefficientExtension₂.U K) (((affinoid_ball (G := Vec.CoefficientExtension₂.U K) (C := C) hr).equi ε hε).mono fun d l =>
    Set.forall_mem_image.2 fun χ hχ => l (χ.comp (φ.comp (Vec.CoefficientExtension₂.incl K))) fun d _ => hχ _ (h d (Pow.norm_of_sub_one d.2)))

end

variable [IsFiniteZpModule p G] [IsUltrametricDist k] [IsUltrametricDist C] [NormedAlgebra ℚ_[p] k] [IsAlgClosed k] [CompleteSpace k]
  [NormedCommRing A] [NormedAlgebra k A] [CommRing R] [Algebra R A] {M : Submonoid (Chars G k → k)} {Y : Set (Chars G k)}

section
variable (σ : ContinuousMultilinearMap k E (C(G, k) →L[k] A)) {n : V → ℕ} (r : ∀ v, Fin (n v) → R)

def atChar (χ : Chars G k) : MultilinearMap k E A :=
  (LinearMap.applyₗ (toFn χ) ∘ₗ ContinuousLinearMap.coeLM k).compMultilinearMap σ.toMultilinearMap

def sumAt (t : ∀ v, Fin (n v) → Chars G k → E v) (χ : Chars G k) : A :=
  ∑ j : ∀ v, Fin (n v), (∏ v, r v (j v)) • atChar σ χ fun v => t v (j v) χ

include p

theorem unif_atChar (le : monomials G k ≤ M) (aff : Affinoid Y) (hM : UnifLim.Bdd M Y) {t : ∀ v, Chars G k → E v} (h : ∀ v, UnifLim M Y (t v)) :
    UnifLim M Y fun χ => atChar σ χ (t · χ) :=
  (unif_multi (W := C(G, k) →L[k] A) hM σ h).bilin hM (ContinuousLinearMap.coeLM k) (fun f x => f.le_opNorm x)
    (unif_le (hol_measure (p := p) (.id k C(G, k)) Y aff).unif le)

theorem tame_sumAt (le : monomials G k ≤ M) (hM : ∀ X, Affinoid X → UnifLim.Bdd M (X ∩ Y)) {t : ∀ v, Fin (n v) → Chars G k → E v}
    (h : ∀ v j, Tame M Y (t v j)) : Tame M Y (sumAt σ r t) := by
  choose hol B b using h
  unfold sumAt
  simp only [Algebra.smul_def]
  obtain ⟨c, c0, hc⟩ := ContinuousMultilinearMap.bound (G := C(G, k) →L[k] A) σ
  refine ⟨fun X a => .sum _ fun j _ => .mul (hM X a) (.const _) (unif_atChar (p := p) σ le (a.mono Set.inter_subset_left) (hM X a) fun v => hol v _ X a),
    ∑ j : ∀ v, Fin (n v), ‖algebraMap R A (∏ v, r v (j v))‖ * ((c * ∏ v, B v (j v)) * 1), fun χ m => ?_⟩
  refine norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le le_rfl ((σ _).le_of_opNorm_le_of_le ((hc _).trans ?_)
    ((ContinuousMap.norm_le _ zero_le_one).2 fun g => (Chars.norm_eq_one χ g).le))
  gcongr with v; exact b v _ χ m

end

variable (p k) in
def lift (χ : Chars G C) : Lift k χ := (nonempty_lift (p := p) k χ).some

theorem lift_map (χ : Chars G k) (ρ) : (lift p k (Chars.map (algebraMap k C) (norm_algebraMap' C) χ)).x ρ = χ :=
  ext_val fun g => Lift.same _ _ (Lift.mem _ ρ) g _ rfl

variable [NormedAlgebra C A] [IsUltrametricDist A] [IsScalarTower k C A] [CompleteSpace A] [(retr k C).NeBot] {f : Chars G k → A}

variable (p f) in
def ext (χ : Chars G C) : A := limit fun ρ => f ((lift p k χ).x ρ)

theorem ext_map (χ : Chars G k) : ext p f (Chars.map (algebraMap k C) (norm_algebraMap' C) χ) = f χ := by
  simp only [ext, lift_map]; exact (Lim.const _).limit_eq

theorem IsTwistLimit.exists_lim {x : (C → k) → Chars G k} {χ} (h : IsTwistLimit x χ) (a : UnifLim (monomials G k) Y f) (m : ∀ᶠ ρ in retr k C, x ρ ∈ Y) :
    ∃ a, Lim (fun ρ => f (x ρ)) a := by
  have : Above (monomials G k) ⊥ Y {()} fun _ y => x = y :=
    ⟨fun _ _ => ⟨x, rfl⟩, fun _ _ _ e => e ▸ m, by rintro _ ⟨g, rfl⟩; exact ⟨_, .const (χ g : C), fun _ _ _ e => e ▸ h g⟩⟩
  obtain ⟨_, -, l⟩ := this.extend a
  exact ⟨_, l () rfl x rfl⟩

theorem Tame.extend (h : Tame M Y f) {M' : Submonoid (Chars G' C → C)} {Z : Set (Chars G' C)} (κ : Chars G' C → Chars G C)
    (aff : ∀ X, Affinoid X → Affinoid (κ '' X)) (mem : ∀ ξ ∈ Z, ∀ᶠ ρ in retr k C, (lift p k (κ ξ)).x ρ ∈ Y)
    (mon : ∀ m ∈ M, ∀ X, Affinoid X → ∃ m', UnifLim M' (X ∩ Z) m' ∧ ∀ ξ ∈ Z, IsScalarLimit (fun ρ => m ((lift p k (κ ξ)).x ρ)) (m' ξ)) :
    Tame M' Z fun ξ => ext p f (κ ξ) := by
  have key (X) (a : Affinoid X) : ∃ F, UnifLim M' (X ∩ Z) F ∧ ∀ ξ ∈ X ∩ Z, ∀ x, (lift p k (κ ξ)).x = x → Lim (fun ρ => f (x ρ)) (F ξ) := by
    obtain ⟨r, r0, r1, sub⟩ := let _ := NormedAlgebra.restrictScalars ℚ_[p] k C; (aff X a).subset_ball (p := p)
    obtain ⟨s, lt, s1⟩ := exists_between r1
    refine Above.extend ⟨fun _ _ => ⟨_, rfl⟩, ?_, fun m l => (mon m l X a).imp fun _ h => ⟨h.1, fun ξ m _ e => e ▸ h.2 ξ m.2⟩⟩
      (h.1 _ (affinoid_ball (p := p) s1))
    rintro ξ m _ rfl
    exact ((lift p k _).lim.mem_ball (p := p) (sub ⟨ξ, m.1, rfl⟩) lt (r0.trans lt).le s1).and (mem ξ m.2)
  choose F hF l using key
  refine ⟨fun X a => (hF X a).congr fun ξ m => (l X a ξ m _ rfl).limit_eq.symm, h.2.imp fun B b ξ m => ?_⟩
  have := l _ (.singleton ξ) ξ ⟨rfl, m⟩ _ rfl
  exact (congrArg (‖·‖) this.limit_eq).trans_le (this.norm_le ((mem ξ m).mono fun _ => b _))

variable (p C) in
theorem Tame.ext_ball {B : Set G} {r s : ℝ} (h : Tame (monomials G k) (ball k B s) f) (lt : r < s) (s0 : 0 ≤ s) (s1 : s < 1) :
    Tame (monomials G C) (ball C B r) (ext p f) :=
  h.extend id (by simp) (fun ξ m => (lift p k ξ).lim.mem_ball (p := p) m lt s0 s1) (by
    rintro _ ⟨g, rfl⟩ X -
    exact ⟨_, (Approx.apply g).unif, fun ξ _ => (lift p k ξ).lim g⟩)

theorem Tame.overFun {E : Edge p G} {E' : Edge p G'} {π : G →ₜ* G'} {c : ℕ} {B : Set G} {r s : ℝ}
    (h : Tame (E.laurent k) (E.nearSet k (c + 1) ∩ ball k B s) f) (hπ : E.IsHom E' π) {χ : Chars G C}
    (m : ∀ ξ : Chars G' C, χ * ξ.comp π ∈ ball C B r) (lt : r < s) (s0 : 0 ≤ s) (s1 : s < 1) :
    E'.OverFun fun ξ : Chars G' C => ext p f (χ * ξ.comp π) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] k C
  obtain ⟨d, t, near⟩ := (((Edge.HolNear.t_inv (E := E)).affine χ hπ).eventually.and
    (E'.eventually_near'.1 ((hπ.tendsto_affine χ).eventually (E.eventually_nearSet C (c + 2))))).exists
  have := h.extend (p := p) (M' := E'.laurent C) (Z := E'.nearSet C (d + 1)) (fun ξ => χ * ξ.comp π) (fun _ a => a.affine χ π)
    (fun ξ l => ((lift p k _).lim.mem_near (near ξ l)).and ((lift p k _).lim.mem_ball (p := p) (m ξ) lt s0 s1)) (by
      rintro _ ⟨g, j, rfl⟩ X a
      refine ⟨_, ((t.pow j).mul (((Hol.apply g).affine χ π).holAt E' _)).unif a, fun ξ l => ?_⟩
      simp only [← inv_pow]
      exact ((((lift p k _).lim.t E).inv (E.t_ne_zero (near ξ l))).pow j).mul ((lift p k _).lim g))
  exact ⟨⟨d, E'.holAt_iff.2 this.1⟩, this.2.imp fun _ h => (E'.eventually_nearSet C _).mono h⟩

end ArtinSoluble.L.Multivectors.MultivectorExtension
