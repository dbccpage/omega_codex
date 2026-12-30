import Gln.Functoriality.SmallRank.AutomorphicForms.FiniteMultiplicity.MinimalInvariantSubspaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Mathlib.RepresentationTheory.Character
section
open MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula
namespace BoundedConductorFiniteness
open WeilDeligneTheory (Mat)
open Matrix
variable {Kw V : Type} [Group Kw] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (act : Representation ℂ Kw V) {r : Submodule ℂ V} [FiniteDimensional ℂ r] (hr : Inv act r)

def restrictedActionMatrix : Kw →* Mat (Module.finrank ℂ r) ℂ where
  toFun x := LinearMap.toMatrix (Module.finBasis ℂ r) (Module.finBasis ℂ r) ((act x).restrict (hr x))
  map_one' := by
    rw [show (act 1).restrict (hr 1) = LinearMap.id by ext; simp]; exact LinearMap.toMatrix_id _
  map_mul' x y := by
    rw [← LinearMap.toMatrix_mul]; congr 1; ext; simp

theorem restrictedActionMatrix_apply_basis (x : Kw) (j : Fin (Module.finrank ℂ r)) :
    act x (Module.finBasis ℂ r j) =
      ∑ i, (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j • ((Module.finBasis ℂ r i : r) : V) := by
  have := (Module.finBasis ℂ r).sum_repr ((act x).restrict (hr x) (Module.finBasis ℂ r j))
  have e := congrArg Subtype.val this
  rw [Submodule.coe_sum] at e
  simp only [Submodule.coe_smul] at e
  rw [show act x (Module.finBasis ℂ r j : V) = ((act x).restrict (hr x) (Module.finBasis ℂ r j) : V) from rfl, ← e]
  congr 1; ext i
  simp only [restrictedActionMatrix, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply]

theorem restrictedActionMatrix_eq_one_iff (x : Kw) : restrictedActionMatrix act hr x = 1 ↔ ∀ T ∈ r, act x T = T := by
  constructor
  · intro h T hT
    have : (act x).restrict (hr x) = LinearMap.id := by
      have := congrArg (Matrix.toLin (Module.finBasis ℂ r) (Module.finBasis ℂ r)) h
      simpa [restrictedActionMatrix, Matrix.toLin_one] using this
    exact congrArg Subtype.val (LinearMap.congr_fun this ⟨T, hT⟩)
  · intro h
    show LinearMap.toMatrix _ _ ((act x).restrict (hr x)) = 1
    rw [show (act x).restrict (hr x) = LinearMap.id from LinearMap.ext fun T => Subtype.ext (h T T.2)]
    exact LinearMap.toMatrix_id _

theorem matR_irred (hi : Irr act r) : WeilDeligneTheory.Irred (restrictedActionMatrix act hr) := by
  refine ⟨Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2 hi.2.1), fun W hW => ?_⟩
  set bas := Module.finBasis ℂ r
  let W' : Submodule ℂ V := (W.map bas.equivFun.symm.toLinearMap).map r.subtype
  have key : ∀ x y, act x ((bas.equivFun.symm y : r) : V) = (bas.equivFun.symm (restrictedActionMatrix act hr x *ᵥ y) : r) := by
    intro x y
    have h1 := LinearMap.toMatrix_mulVec_repr bas bas ((act x).restrict (hr x)) (bas.equivFun.symm y)
    have h2 : ⇑(bas.repr (bas.equivFun.symm y)) = y := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h2] at h1
    have h3 : restrictedActionMatrix act hr x *ᵥ y = bas.equivFun ((act x).restrict (hr x) (bas.equivFun.symm y)) := by
      rw [Module.Basis.equivFun_apply, ← h1]; rfl
    rw [h3, LinearEquiv.symm_apply_apply]; rfl
  have hW' : Inv act W' := by
    rintro x _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hW x y hy, rfl⟩, (key x y).symm⟩
  have hle : W' ≤ r := by rintro _ ⟨z, -, rfl⟩; exact z.2
  rcases hi.2.2 W' hle hW' with h | h
  · left
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have : ((bas.equivFun.symm y : r) : V) ∈ W' := ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [h, Submodule.mem_bot] at this
    have := bas.equivFun.symm.injective (Subtype.ext (this.trans (by simp)) : bas.equivFun.symm y = bas.equivFun.symm 0)
    exact this
  · right
    refine (Submodule.eq_top_iff'.2 fun y => ?_)
    have : ((bas.equivFun.symm y : r) : V) ∈ W' := by rw [h]; exact (bas.equivFun.symm y).2
    obtain ⟨_, ⟨y', hy', rfl⟩, e⟩ := this
    rwa [bas.equivFun.symm.injective (Subtype.ext e)] at hy'

section int
variable [TopologicalSpace Kw] [IsTopologicalGroup Kw] [MeasurableSpace Kw] [BorelSpace Kw] [SecondCountableTopology Kw]

theorem int_M {ν : Measure Kw} {φ : Kw → ℂ} (hφ : Integrable φ ν) (hiso : ∀ k T, ‖act k T‖ = ‖T‖)
    {Uo : Subgroup Kw} (ho : IsOpen (Uo : Set Kw)) (hU : ∀ x ∈ Uo, ∀ T ∈ r, act x T = T) (i j) :
    Integrable (fun x => φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j) ν := by
  set bas := Module.finBasis ℂ r
  let c : r →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (bas.coord i)
  have hg : Continuous fun x => (⟨act x (bas j), hr x _ (bas j).2⟩ : r) :=
    (loc_const act (MonoidHom.id Kw) ho fun x hx => hU x hx _ (bas j).2).subtype_mk _
  have e : ∀ x, (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j = c ⟨act x (bas j), hr x _ (bas j).2⟩ := fun x => by
    simp only [restrictedActionMatrix, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply, c,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]; rfl
  simp only [e]
  refine int_of hφ (c.continuous.comp hg) (C := ‖c‖ * ‖bas j‖) fun x => (c.le_opNorm _).trans ?_
  show ‖c‖ * ‖act x (bas j : V)‖ ≤ _
  rw [hiso]; rfl

theorem shellOperator_basis {ν : Measure Kw} {φ : Kw → ℂ}
    (hint : ∀ i j, Integrable (fun x => φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j) ν) (j) :
    ∫ x, φ x • act x (Module.finBasis ℂ r j) ∂ν =
      ∑ i, (∫ x, φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j ∂ν) • ((Module.finBasis ℂ r i : r) : V) := by
  simp only [restrictedActionMatrix_apply_basis act hr, Finset.smul_sum, smul_smul]
  rw [integral_finset_sum _ fun i _ => (hint i j).smul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_smul_const _ _

theorem shellOperator_basis_scalar {ν : Measure Kw} {φ : Kw → ℂ}
    (hint : ∀ i j, Integrable (fun x => φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j) ν) {b : ℂ}
    (hb : (fun i j => ∫ x, φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j ∂ν) = b • (1 : Matrix (Fin _) (Fin _) ℂ))
    (j) : ∫ x, φ x • act x (Module.finBasis ℂ r j) ∂ν = b • ((Module.finBasis ℂ r j : r) : V) := by
  rw [shellOperator_basis act hr hint j]
  have : ∀ i, (∫ x, φ x * (restrictedActionMatrix act hr x : Matrix (Fin _) (Fin _) ℂ) i j ∂ν) = if i = j then b else 0 := fun i => by
    have := congrFun (congrFun hb i) j
    rw [this, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
  simp only [this, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end int
end BoundedConductorFiniteness
end SimpleTraceFormula
end
end
section
open Matrix Representation Module
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.LocalJacquetLanglandsExistence
variable {G G' : Type} [Group G] [Group G']
structure Mean (N : Subgroup G) (Λ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop where
  one : Λ (fun _ => 1) = 1
  inv : ∀ F : G → ℂ, (∀ k ∈ N, ∀ x, F (k * x) = F x) → ∀ g, Λ (fun x => F (g * x)) = Λ F
variable {N : Subgroup G} {Λ : (G → ℂ) →ₗ[ℂ] ℂ} {N' : Subgroup G'} {Λ' : (G' → ℂ) →ₗ[ℂ] ℂ}
theorem Mean.const (h : Mean N Λ) (c : ℂ) : Λ (fun _ => c) = c := by
  have := Λ.map_smul c (fun _ => 1)
  rw [h.one] at this
  simpa [Pi.smul_def] using this
def pr (Λ : (G → ℂ) →ₗ[ℂ] ℂ) (Λ' : (G' → ℂ) →ₗ[ℂ] ℂ) : (G × G' → ℂ) →ₗ[ℂ] ℂ where
  toFun F := Λ fun a => Λ' fun b => F (a, b)
  map_add' F F' := by rw [← map_add]; congr 1; ext a; exact Λ'.map_add (fun b => F (a, b)) fun b => F' (a, b)
  map_smul' c F := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; ext a; exact Λ'.map_smul c fun b => F (a, b)
theorem Mean.prod (h : Mean N Λ) (h' : Mean N' Λ') : Mean (N.prod N') (pr Λ Λ') := ⟨by
    show Λ (fun _ => Λ' fun _ => 1) = 1
    rw [h'.one, h.one], fun F hF g => by
  show Λ (fun a => Λ' fun b => F (g.1 * a, g.2 * b)) = Λ fun a => Λ' fun b => F (a, b)
  have e : ∀ a, Λ' (fun b => F (a, g.2 * b)) = Λ' fun b => F (a, b) := fun a =>
    h'.inv (fun b => F (a, b)) (fun k hk x => by simpa using hF (1, k) ⟨N.one_mem, hk⟩ (a, x)) _
  simp only [e]
  exact h.inv (fun a => Λ' fun b => F (a, b)) (fun k hk x => by
    congr 1; ext b; simpa using hF (k, 1) ⟨hk, N'.one_mem⟩ (x, b)) _⟩
theorem prodFunctional_mul (a : G → ℂ) (b : G' → ℂ) : pr Λ Λ' (fun x => a x.1 * b x.2) = Λ a * Λ' b := by
  show Λ (fun x => Λ' fun y => a x * b y) = _
  have : ∀ x, Λ' (fun y => a x * b y) = Λ' b * a x := fun x => by
    rw [mul_comm]; exact Λ'.map_smul (a x) b
  simp only [this]
  rw [mul_comm]; exact Λ.map_smul (Λ' b) a
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]
theorem dual_ext {a b : V} (h : ∀ L : Dual ℂ V, L a = L b) : a = b :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun L => by rw [map_sub, h, sub_self])
theorem avg (h : Mean N Λ) (ρ : Representation ℂ G V) (hN : ∀ k ∈ N, ρ k = 1) : ∃ P : End ℂ V,
    (∀ L : Dual ℂ (End ℂ V), L P = Λ fun x => L (ρ x)) ∧ LinearMap.IsProj ρ.invariants P ∧
    Λ ρ.character = finrank ℂ ρ.invariants := by
  let Φ : Dual ℂ (Dual ℂ (End ℂ V)) := Λ ∘ₗ LinearMap.pi fun x => Dual.eval ℂ _ (ρ x)
  have k : ∀ L : Dual ℂ (End ℂ V), L ((evalEquiv ℂ _).symm Φ) = Λ fun x => L (ρ x) := fun L =>
    apply_evalEquiv_symm_apply _ _ L Φ
  have p : LinearMap.IsProj ρ.invariants ((evalEquiv ℂ _).symm Φ) := ⟨fun y g => dual_ext fun l => by
      have a := k (l ∘ₗ ρ g ∘ₗ LinearMap.applyₗ y)
      have b := k (l ∘ₗ LinearMap.applyₗ y)
      refine a.trans (Eq.trans ?_ b.symm)
      rw [← h.inv (fun x => (l ∘ₗ LinearMap.applyₗ y) (ρ x)) (fun k hk x => by rw [map_mul, hN k hk, one_mul]) g]
      simp, fun y hy => dual_ext fun l => by
      refine (k (l ∘ₗ LinearMap.applyₗ y)).trans (Eq.trans ?_ (h.const _))
      congr 1; ext x; simp [hy x]⟩
  exact ⟨_, k, p, (k (LinearMap.trace ℂ V)).symm.trans p.trace⟩
def ActsBySameScalars (N : Subgroup G) (ρ : Representation ℂ G V) (σ : Representation ℂ G W) : Prop :=
  ∀ k ∈ N, ∃ c : ℂ, ρ k = c • 1 ∧ σ k = c • 1
theorem ActsBySameScalars.lin {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (h : ActsBySameScalars N ρ σ) (k) (hk : k ∈ N) :
    linHom ρ σ k = 1 := by
  obtain ⟨c, a, b⟩ := h k hk
  ext f y
  have : c • ρ k⁻¹ y = y := by
    have := congrArg (fun T => T y) (show ρ k * ρ k⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
    simpa [a] using this
  simp only [linHom_apply, b, LinearMap.comp_apply, LinearMap.smul_apply, End.one_apply, ← map_smul, this]
theorem inv_iff {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {f : V →ₗ[ℂ] W} :
    f ∈ (linHom ρ σ).invariants ↔ ∀ g y, f (ρ g y) = σ g (f y) := by
  refine forall_congr' fun g => ⟨fun h y => ?_, fun h => ?_⟩
  · conv_lhs => rw [← h]
    simp
  · ext y; simp [← h]
theorem orth (h : Mean N Λ) {ρ : Representation ℂ G V} (s : ActsBySameScalars N ρ ρ) :
    Λ (fun x => ρ.character x⁻¹ * ρ.character x) = finrank ℂ (linHom ρ ρ).invariants := by
  obtain ⟨_, -, -, e⟩ := avg h _ s.lin
  rw [← e]; congr 1; ext x; rw [char_linHom]
theorem split (h : Mean N Λ) {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (s : ActsBySameScalars N ρ σ) (i : W →ₗ[ℂ] V)
    (hi : Function.Injective i) (e : ∀ g y, i (σ g y) = ρ g (i y)) :
    ∃ q : V →ₗ[ℂ] W, (∀ y, q (i y) = y) ∧ ∀ g y, q (ρ g y) = σ g (q y) := by
  obtain ⟨q, hq⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨P, k, p, -⟩ := avg h _ s.lin
  refine ⟨P q, fun y => dual_ext fun l => ?_, inv_iff.1 (p.map_mem q)⟩
  refine (k (l ∘ₗ LinearMap.applyₗ (i y) ∘ₗ LinearMap.applyₗ q)).trans (Eq.trans ?_ (h.const _))
  congr 1; ext x
  have : ∀ z, q (i z) = z := fun z => congrArg (fun T => T z) hq
  simp [← e, this]
def mR {d} (r : G →* Mat d ℂ) : Representation ℂ G (Fin d → ℂ) := (toLinAlgEquiv' (R := ℂ) (n := Fin d)).toMonoidHom.comp r
theorem matrixRep_apply {d} (r : G →* Mat d ℂ) (g y) : mR r g y = r g *ᵥ y := rfl
theorem character_mR_eq_trace {d} (r : G →* Mat d ℂ) (g) : (mR r).character g = (r g).trace := trace_toLin'_eq _
theorem schur {d} {r : G →* Mat d ℂ} (h : WeilDeligneTheory.Irred r) : finrank ℂ (linHom (mR r) (mR r)).invariants = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  refine (finrank_eq_one_iff_of_nonzero' (⟨LinearMap.id, inv_iff.2 fun _ _ => rfl⟩ : (linHom (mR r) (mR r)).invariants)
    (fun e => one_ne_zero (α := End ℂ (Fin d → ℂ)) (congrArg Subtype.val e))).2 fun f => ?_
  obtain ⟨a, ha⟩ := End.exists_eigenvalue f.1
  refine ⟨a, Subtype.ext (LinearMap.ext fun v => (End.mem_eigenspace_iff.1
    (((h.2 (End.eigenspace f.1 a) fun k v hv => ?_).resolve_left ha).ge Submodule.mem_top)).symm)⟩
  rw [End.mem_eigenspace_iff] at hv ⊢
  rw [← matrixRep_apply, inv_iff.1 f.2, hv, map_smul]
theorem ex_irr [Nontrivial V] (ρ : Representation ℂ G V) : ∃ (d : ℕ) (r : G →* Mat d ℂ) (i : (Fin d → ℂ) →ₗ[ℂ] V),
    WeilDeligneTheory.Irred r ∧ Function.Injective i ∧ ∀ g y, i (mR r g y) = ρ g (i y) := by
  obtain ⟨U, ⟨U0, hU⟩, m⟩ := (wellFounded_lt (α := Submodule ℂ V)).has_min
    {U | U ≠ ⊥ ∧ ∀ g, ∀ y ∈ U, ρ g y ∈ U} ⟨⊤, top_ne_bot, fun _ _ _ => trivial⟩
  let b := finBasis ℂ U
  let σ : Representation ℂ G U := ρ.subrepresentation U fun g => hU g
  let r : G →* Mat (finrank ℂ U) ℂ := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ
  let i := U.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hi : Function.Injective i := U.injective_subtype.comp b.equivFun.symm.injective
  have e : ∀ g y, i (mR r g y) = ρ g (i y) := fun g y => by
    obtain ⟨u, rfl⟩ := b.equivFun.surjective y
    have : mR r g (b.equivFun u) = b.equivFun (σ g u) := LinearMap.toMatrix_mulVec_repr b b (σ g) u
    rw [this]; simp only [i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 U0
  refine ⟨_, r, i, ⟨finrank_pos, fun Z hZ => or_iff_not_imp_left.2 fun Z0 => ?_⟩, hi, e⟩
  have le : Z.map i ≤ U := by rintro _ ⟨y, -, rfl⟩; exact (b.equivFun.symm y).2
  have := (le.lt_or_eq.resolve_left (m _ ⟨fun z => Z0 (Submodule.map_injective_of_injective hi (z.trans (Submodule.map_bot i).symm)), by
    rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, hZ g y hy, e g y⟩⟩))
  refine top_unique fun y _ => ?_
  obtain ⟨z, hz, ez⟩ := this.ge (b.equivFun.symm y).2
  exact hi ez ▸ hz
theorem alg (h : Mean N Λ) (h' : Mean N' Λ') (R : Representation ℂ (G × G') V) (s : ActsBySameScalars (N.prod N') R R)
    {θ : G → ℂ} {θ' : G' → ℂ} (T : ∀ x, R.character x = θ x.1 * θ' x.2)
    (n : Λ (fun x => θ x⁻¹ * θ x) = 1) (n' : Λ' (fun x => θ' x⁻¹ * θ' x) = 1) :
    ∃ (d : ℕ) (r : G →* Mat d ℂ) (a : ℂ), WeilDeligneTheory.Irred r ∧ (∀ x, R (x, 1) = 1 → r x = 1) ∧ ‖a‖ = 1 ∧
      ∀ x, θ x = a * (r x).trace := by
  have o := orth (h.prod h') s
  have e : (fun x => R.character x⁻¹ * R.character x) = fun x => (θ x.1⁻¹ * θ x.1) * (θ' x.2⁻¹ * θ' x.2) := by
    ext x; rw [T, T]; simp only [Prod.fst_inv, Prod.snd_inv]; ring
  rw [e, prodFunctional_mul (fun x => θ x⁻¹ * θ x) fun x => θ' x⁻¹ * θ' x, n, n', one_mul] at o
  have o1 : finrank ℂ (linHom R R).invariants = 1 := by exact_mod_cast o.symm
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ => by
    rw [finrank_zero_of_subsingleton] at o1; exact zero_ne_one o1
  obtain ⟨d, r, i, ir, hi, ei⟩ := ex_irr (R.comp (MonoidHom.inl G G'))
  have sc : ∀ x (c : ℂ), R (x, 1) = c • 1 → mR r x = c • 1 := fun x c e => LinearMap.ext fun y => hi (by
    rw [ei]; show R (x, 1) _ = _; simp [e])
  have s1 : ActsBySameScalars N (R.comp (MonoidHom.inl G G')) (mR r) := fun k hk =>
    let ⟨c, a, _⟩ := s (k, 1) ⟨hk, N'.one_mem⟩; ⟨c, a, sc k c a⟩
  obtain ⟨q, qi, hq⟩ := split h s1 i hi ei
  obtain ⟨P, k, p, -⟩ := avg (h.prod h') _ s.lin
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨LinearMap.id, inv_iff.2 fun _ _ => rfl⟩ : (linHom R R).invariants)
    (fun e => one_ne_zero (α := End ℂ V) (congrArg Subtype.val e))).1 o1 ⟨_, p.map_mem (i ∘ₗ q)⟩
  have hc' : c • (1 : End ℂ V) = P (i ∘ₗ q) := congrArg Subtype.val hc
  have key : ∀ x, (r x).trace = c * θ' 1 * θ x := fun x => by
    have := k (LinearMap.trace ℂ V ∘ₗ LinearMap.mulLeft ℂ (R (x, 1)) ∘ₗ LinearMap.applyₗ (i ∘ₗ q))
    simp only [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.mulLeft_apply, ← hc'] at this
    have u : ∀ y, LinearMap.trace ℂ V (R (x, 1) * linHom R R y (i ∘ₗ q)) = (r x).trace := fun y => by
      have c1 : R (y.1, 1) * (i ∘ₗ q) = (i ∘ₗ q) * R (y.1, 1) := LinearMap.ext fun z =>
        (ei y.1 _).symm.trans (congrArg i (hq y.1 z).symm)
      have : R (x, 1) * linHom R R y (i ∘ₗ q) = R (1, y.2) * (R (x, 1) * (i ∘ₗ q)) * R (1, y.2⁻¹) := by
        show R (x, 1) * (R y * ((i ∘ₗ q) * R y⁻¹)) = _
        have a1 : R y⁻¹ = R (y.1⁻¹, 1) * R (1, y.2⁻¹) := by rw [← map_mul]; congr 1; ext <;> simp
        have a2 : R (x, 1) * R y = R (1, y.2) * R (x, 1) * R (y.1, 1) := by
          simp only [← map_mul]; congr 1; ext <;> simp
        have a3 : R (y.1, 1) * R (y.1⁻¹, 1) = 1 := by rw [← map_mul, ← map_one R]; congr 1; ext <;> simp
        rw [← mul_assoc, a1, a2, mul_assoc _ (R (y.1, 1)), ← mul_assoc (R (y.1, 1)), c1, mul_assoc (i ∘ₗ q),
          ← mul_assoc (R (y.1, 1)), a3, one_mul]
        simp only [mul_assoc]
      rw [this, LinearMap.trace_mul_cycle, ← map_mul, show ((1, y.2⁻¹) * (1, y.2) : G × G') = 1 by ext <;> simp, map_one,
        one_mul, ← character_mR_eq_trace, show R (x, 1) * (i ∘ₗ q) = i ∘ₗ (mR r x ∘ₗ q) from LinearMap.ext fun z => (ei x _).symm,
        LinearMap.trace_comp_comm']
      congr 1; exact LinearMap.ext fun z => congrArg (mR r x) (qi z)
    simp only [u] at this
    rw [(h.prod h').const, mul_smul_comm, mul_one, map_smul] at this
    rw [← this]; show c * R.character _ = _; rw [T]; ring
  have o2 := orth h (ρ := mR r) fun k hk => let ⟨c, _, a⟩ := s1 k hk; ⟨c, a, a⟩
  rw [schur ir] at o2
  set b := c * θ' 1
  have : Λ (fun x => (mR r).character x⁻¹ * (mR r).character x) = b ^ 2 := by
    have := Λ.map_smul (b ^ 2) fun x => θ x⁻¹ * θ x
    rw [n, smul_eq_mul, mul_one] at this
    rw [← this]; congr 1; ext x; simp only [character_mR_eq_trace, key, Pi.smul_apply, smul_eq_mul]; ring
  have b1 : b ^ 2 = 1 := by rw [← this, o2, Nat.cast_one]
  refine ⟨d, r, b, ir, fun x e => ?_, ?_, fun x => by rw [key]; linear_combination -θ x * b1⟩
  · exact toLin'.injective ((sc x 1 (by rw [e, one_smul])).trans (by rw [one_smul, toLin'_one]; rfl))
  · have := congrArg Norm.norm b1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
end SimpleTraceFormula.LocalJacquetLanglandsExistence
end
end
section
open Module Representation Matrix Function
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open LocalJacquetLanglandsExistence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ k, Group (G k)] {N : ∀ k, Subgroup (G k)}
  {Λ : ∀ k, (G k → ℂ) →ₗ[ℂ] ℂ}
def CoordinateAverage (Λ : ∀ k, (G k → ℂ) →ₗ[ℂ] ℂ) (k : ι) : ((∀ k, G k) → ℂ) →ₗ[ℂ] ((∀ k, G k) → ℂ) :=
  LinearMap.pi fun x => Λ k ∘ₗ LinearMap.funLeft ℂ ℂ (update x k)
theorem Av_apply_eq_update (k) (F : (∀ k, G k) → ℂ) (x) : CoordinateAverage Λ k F x = Λ k fun g => F (update x k g) := rfl
def IteratedPartialFunctional (Λ : ∀ k, (G k → ℂ) →ₗ[ℂ] ℂ) : List ι → ((∀ k, G k) → ℂ) →ₗ[ℂ] ((∀ k, G k) → ℂ)
  | [] => LinearMap.id
  | k :: L => IteratedPartialFunctional Λ L ∘ₗ CoordinateAverage Λ k
def Inv (N : ∀ k, Subgroup (G k)) (F : (∀ k, G k) → ℂ) : Prop := ∀ k, ∀ a ∈ N k, ∀ x, F (Pi.mulSingle k a * x) = F x
theorem update_mulSingle_mul_of_ne {k k' : ι} (h : k ≠ k') (a : G k) (x : ∀ k, G k) (g) :
    update (Pi.mulSingle k a * x) k' g = Pi.mulSingle k a * update x k' g := funext fun u => by
  by_cases e : u = k'
  · subst e; simp [h.symm]
  · simp [e]
theorem mulSingle_mul_update_self (k : ι) (a : G k) (x : ∀ k, G k) (g) :
    Pi.mulSingle k a * update x k g = update x k (a * g) := funext fun u => by
  by_cases e : u = k
  · subst e; simp
  · simp [e]
theorem update_mulSingle_mul_self (k : ι) (a : G k) (x : ∀ k, G k) (g) : update (Pi.mulSingle k a * x) k g = update x k g :=
  funext fun u => by
    by_cases e : u = k
    · subst e; simp
    · simp [e]
theorem Inv.av {F} (h : Inv N F) (k) : Inv N (CoordinateAverage Λ k F) := fun k' a ha x => by
  by_cases e : k' = k
  · subst e; simp only [Av_apply_eq_update, update_mulSingle_mul_self]
  · simp only [Av_apply_eq_update, update_mulSingle_mul_of_ne e, h k' a ha]
theorem AL_mulSingle_mul_invariant (h : ∀ k, Mean (N k) (Λ k)) (k : ι) (a : G k) (L : List ι) (hk : k ∈ L) : ∀ F, Inv N F →
    IteratedPartialFunctional Λ L (fun x => F (Pi.mulSingle k a * x)) = IteratedPartialFunctional Λ L F := by
  induction L with
  | nil => simp at hk
  | cons k' L ih =>
    intro F hF
    simp only [IteratedPartialFunctional, LinearMap.comp_apply]
    by_cases e : k = k'
    · subst e
      congr 1; ext x
      simp only [Av_apply_eq_update, mulSingle_mul_update_self]
      exact (h k).inv (fun g => F (update x k g)) (fun b hb y => by rw [← mulSingle_mul_update_self, hF k b hb]) a
    · rw [← ih ((List.mem_cons.1 hk).resolve_left e) _ (hF.av k')]
      congr 1; ext x
      simp only [Av_apply_eq_update, update_mulSingle_mul_of_ne e]
theorem AL_prod_eq_prod_ite (L : List ι) (hL : L.Nodup) : ∀ (f : ∀ k, G k → ℂ) (x),
    IteratedPartialFunctional Λ L (fun x => ∏ k, f k (x k)) x = ∏ k, if k ∈ L then Λ k (f k) else f k (x k) := by
  induction L with
  | nil => intro f x; simp [IteratedPartialFunctional]
  | cons k L ih =>
    intro f x
    obtain ⟨a, b⟩ := List.nodup_cons.1 hL
    have : CoordinateAverage Λ k (fun x => ∏ k, f k (x k)) = fun x => ∏ u, update f k (fun _ => Λ k (f k)) u (x u) := by
      ext y
      have : ∀ g, ∏ u, f u (update y k g u) = (∏ u ∈ Finset.univ.erase k, f u (y u)) * f k g := fun g => by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self]
        exact congrArg (· * _) (Finset.prod_congr rfl fun u hu => by rw [update_of_ne (Finset.ne_of_mem_erase hu)])
      rw [Av_apply_eq_update, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k), update_self]
      simp only [this]
      refine ((Λ k).map_smul _ (f k)).trans (congrArg (· * _) (Finset.prod_congr rfl fun u hu => ?_))
      rw [update_of_ne (Finset.ne_of_mem_erase hu)]
    simp only [IteratedPartialFunctional, LinearMap.comp_apply, this, ih b]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases e : u = k
    · subst e; simp [a]
    · simp [e]
theorem pi_ind {P : (∀ k, G k) → Prop} (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b)) (x : ∀ k, G k)
    (h : ∀ k, P (Pi.mulSingle k (x k))) : P x := by
  rw [← Finset.noncommProd_mulSingle x]
  exact Submonoid.noncommProd_mem ⟨⟨{x | P x}, hm _ _⟩, h1⟩ _ _ _ fun k _ => h k
theorem mean_pi [hN : ∀ k, (N k).Normal] (h : ∀ k, Mean (N k) (Λ k)) : ∃ Λ' : ((∀ k, G k) → ℂ) →ₗ[ℂ] ℂ, Mean (Subgroup.pi Set.univ N) Λ' ∧
    ∀ f : ∀ k, G k → ℂ, Λ' (fun x => ∏ k, f k (x k)) = ∏ k, Λ k (f k) := by
  have p : ∀ f : ∀ k, G k → ℂ, IteratedPartialFunctional Λ Finset.univ.toList (fun x => ∏ k, f k (x k)) 1 = ∏ k, Λ k (f k) := fun f => by
    simpa using AL_prod_eq_prod_ite (Λ := Λ) _ (Finset.nodup_toList Finset.univ) f 1
  refine ⟨LinearMap.proj 1 ∘ₗ IteratedPartialFunctional Λ Finset.univ.toList, ⟨?_, fun F hF g => ?_⟩, p⟩
  · simpa [(h _).one] using p fun _ _ => 1
  · refine congrFun (pi_ind (P := fun g => ∀ F, Inv N F → IteratedPartialFunctional Λ Finset.univ.toList (fun x => F (g * x)) =
      IteratedPartialFunctional Λ Finset.univ.toList F) (by simp) (fun a b ha hb F hF => ?_) g (fun k => AL_mulSingle_mul_invariant h k _ _ (by simp)) F
      fun k a ha => hF _ fun u _ => ?_) 1
    · rw [← ha F hF, ← hb (fun x => F (a * x)) fun k c hc x => ?_]
      · simp only [mul_assoc]
      · beta_reduce
        rw [← hF k _ ((hN k).conj_mem c hc (a k)) (a * x)]
        congr 1; ext u
        by_cases e : u = k
        · subst e; simp [mul_assoc]
        · simp [e]
    · by_cases e : u = k
      · subst e; simpa using ha
      · simp [e]
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : Representation ℂ (∀ k, G k) V)
def FactorRepresentation₂ (k : ι) : Representation ℂ (G k) V := R.comp (MonoidHom.mulSingle G k)
def kl (k : ι) : (∀ k, G k) →* (∀ k, G k) := MonoidHom.mk' (fun b => update b k 1) fun a b => by
  rw [← update_mul, mul_one]
variable (k : ι) {d : ℕ} (r : G k →* Mat d ℂ)
abbrev W : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V) := (linHom (mR r) (FactorRepresentation₂ R k)).invariants
variable {R k r} in
theorem mem_W {φ} : φ ∈ W R k r ↔ ∀ g y, φ (r g *ᵥ y) = R (Pi.mulSingle k g) (φ y) := inv_iff
theorem kl_comm (b g) : kl k b * Pi.mulSingle k g = (Pi.mulSingle k g : ∀ k, G k) * kl k b := funext fun u => by
  by_cases e : u = k
  · subst e; simp [kl]
  · simp [kl, e]
def IntertwinerSpaceRepresentation : Representation ℂ (∀ k, G k) (W R k r) where
  toFun b := (LinearMap.llcomp ℂ _ _ _ (R (kl k b))).restrict fun φ h => mem_W.2 fun g y => by
    simp only [LinearMap.llcomp_apply, mem_W.1 h, ← End.mul_apply, ← map_mul, kl_comm]
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
theorem RW_ap (b φ y) : (IntertwinerSpaceRepresentation R k r b φ).1 y = R (kl k b) (φ.1 y) := rfl
variable {R k r}
theorem char_W (h : Mean (N k) (Λ k)) (s : ActsBySameScalars (N k) (mR r) (FactorRepresentation₂ R k)) (b) :
    (IntertwinerSpaceRepresentation R k r).character b = Λ k fun g => (r g⁻¹).trace * R.character (update b k g) := by
  obtain ⟨P, a, p, -⟩ := avg h _ s.lin
  let Q : End ℂ ((Fin d → ℂ) →ₗ[ℂ] V) := LinearMap.llcomp ℂ (Fin d → ℂ) V V (R (kl k b))
  have m : ∀ φ, (Q * P) φ ∈ W R k r := fun φ => (IntertwinerSpaceRepresentation R k r b ⟨_, p.map_mem φ⟩).2
  have := a (LinearMap.trace ℂ _ ∘ₗ LinearMap.mulLeft ℂ Q)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
  rw [← LinearMap.trace_restrict_eq_of_forall_mem (W R k r) _ m] at this
  refine (congrArg (LinearMap.trace ℂ _) ?_).trans (this.trans (congrArg (Λ k) (funext fun g => ?_)))
  · ext1 φ
    exact Subtype.ext (congrArg Q (p.map_id _ φ.2).symm)
  · have := char_linHom ((mR r).comp (Pi.evalMonoidHom G k)) R (update b k g)
    rw [← character_mR_eq_trace]
    refine .trans (congrArg (LinearMap.trace ℂ _) ?_) (this.trans ?_)
    · have : update b k g = kl k b * Pi.mulSingle k g := by rw [kl_comm]; exact ((mulSingle_mul_update_self k g b 1).trans (by rw [mul_one])).symm
      ext1 φ
      simp only [End.mul_apply, linHom_apply, Q, LinearMap.llcomp_apply']
      conv_rhs => rw [this, map_mul]
      rw [← this]
      simp [FactorRepresentation₂, End.mul_eq_comp, LinearMap.comp_assoc]
    · simp [character]
theorem W_ne (h : Mean (N k) (Λ k)) (s : ActsBySameScalars (N k) (mR r) (FactorRepresentation₂ R k)) :
    W R k r ≠ ⊥ ↔ (Λ k fun g => (r g⁻¹).trace * R.character (update 1 k g)) ≠ 0 := by
  rw [← char_W h s, char_one, Nat.cast_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]
theorem one_norm (h : Mean (N k) (Λ k)) (s : ActsBySameScalars (N k) (mR r) (mR r)) (i : WeilDeligneTheory.Irred r) :
    Λ k (fun g => (r g⁻¹).trace * (r g).trace) = 1 := by
  simpa only [character_mR_eq_trace, schur i, Nat.cast_one] using orth h s
theorem sc_r (s : ActsBySameScalars (N k) (mR r) (FactorRepresentation₂ R k)) : ActsBySameScalars (N k) (mR r) (mR r) := fun a ha => let ⟨c, x, _⟩ := s a ha; ⟨c, x, x⟩
theorem end_scal {G : Type} [Group G] (ρ : Representation ℂ G V) (h : ‖(finrank ℂ (linHom ρ ρ).invariants : ℂ)‖ = 1)
    (P : End ℂ V) (hP : ∀ g y, P (ρ g y) = ρ g (P y)) : ∃ c : ℂ, ∀ y, P y = c • y := by
  rw [Complex.norm_natCast, Nat.cast_eq_one] at h
  by_cases z : (1 : End ℂ V) = 0
  · exact ⟨0, fun φ => by rw [show φ = 0 from DFunLike.congr_fun z φ]; simp⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, inv_iff.2 fun _ _ => rfl⟩ : (linHom ρ ρ).invariants)
    (fun e => z (congrArg Subtype.val e))).1 h ⟨P, inv_iff.2 hP⟩
  exact ⟨c, fun φ => (DFunLike.congr_fun (congrArg Subtype.val hc) φ).symm⟩
section key
variable [∀ k, (N k).Normal] (h : ∀ k, Mean (N k) (Λ k)) {d : ι → ℕ} {r : ∀ k, G k →* Mat (d k) ℂ}
  (s : ∀ k, ActsBySameScalars (N k) (mR (r k)) (FactorRepresentation₂ R k)) (i : ∀ k, WeilDeligneTheory.Irred (r k)) {a : ℂ} (ha : ‖a‖ = 1) {k : ι}
  (e : ∀ b, (IntertwinerSpaceRepresentation R k (r k)).character b = a * ∏ u, if u = k then 1 else (r u (b u)).trace)
include h s i ha e
theorem key_scal {p : End ℂ V} (hp : ∀ b, p * R b = R b * p) : ∃ c : ℂ, ∀ φ ∈ W R k (r k), p ∘ₗ φ = c • φ := by
  obtain ⟨Λ', m, q⟩ := mean_pi h
  have sc : ActsBySameScalars (Subgroup.pi Set.univ N) (IntertwinerSpaceRepresentation R k (r k)) (IntertwinerSpaceRepresentation R k (r k)) := fun b hb => by
    obtain ⟨c, hc⟩ := pi_ind (P := fun b => ∃ c : ℂ, R b = c • 1) ⟨1, by simp⟩
      (fun a b ⟨c, x⟩ ⟨c', y⟩ => ⟨c * c', by simp [x, y, smul_smul, mul_comm]⟩) (kl k b) fun u => by
        by_cases z : u = k
        · subst z; exact ⟨1, by simp [kl]⟩
        · obtain ⟨c, -, y⟩ := s u _ (hb u trivial)
          exact ⟨c, by simpa [kl, z, FactorRepresentation₂] using y⟩
    have : IntertwinerSpaceRepresentation R k (r k) b = c • 1 := by ext φ y; simp [RW_ap, hc]
    exact ⟨c, this, this⟩
  have o := orth m sc
  have : (fun x => (IntertwinerSpaceRepresentation R k (r k)).character x⁻¹ * (IntertwinerSpaceRepresentation R k (r k)).character x) = (a * a) • fun x : ∀ k, G k =>
      ∏ u, (fun g => if u = k then 1 else (r u g⁻¹).trace * (r u g).trace) (x u) := by
    ext x
    rw [e, e, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    exact congrArg _ (Finset.prod_congr rfl fun u _ => by split_ifs <;> simp)
  rw [this, map_smul, q fun u g => if u = k then 1 else (r u g⁻¹).trace * (r u g).trace, Finset.prod_eq_one fun u _ => by
    split_ifs
    · exact (h u).one
    · exact one_norm (h u) (sc_r (s u)) (i u)] at o
  let P : End ℂ (W R k (r k)) := (LinearMap.llcomp ℂ _ _ _ p).restrict fun φ h => mem_W.2 fun g y => by
    simp only [LinearMap.llcomp_apply, mem_W.1 h, ← End.mul_apply, hp]
  obtain ⟨c, hc⟩ := end_scal (IntertwinerSpaceRepresentation R k (r k)) (by rw [← o]; simp [ha]) P fun g φ =>
    Subtype.ext (LinearMap.ext fun y => DFunLike.congr_fun (hp _) _)
  exact ⟨c, fun φ h => congrArg Subtype.val (hc ⟨φ, h⟩)⟩
theorem key_ne : W R k (r k) ≠ ⊥ := fun z => by
  have := e 1
  rw [char_one, z, finrank_bot, Nat.cast_zero] at this
  refine mul_ne_zero (fun e => by simp [e] at ha) (Finset.prod_ne_zero_iff.2 fun u _ => ?_) this.symm
  split_ifs
  · simp
  · simpa using (i u).1.ne'
theorem key_loc {u : ι} (hu : u ≠ k) : ∃ ψ ∈ W R u (r u), ψ ≠ 0 ∧ ∀ y, ∃ φ ∈ W R k (r k), ∃ y', ψ y = φ y' := by
  have ku : ∀ g, kl k (Pi.mulSingle u g) = (Pi.mulSingle u g : ∀ k, G k) := fun g => by simp [kl, hu.symm]
  have s' : ActsBySameScalars (N u) (mR (r u)) (FactorRepresentation₂ (IntertwinerSpaceRepresentation R k (r k)) u) := fun b hb => by
    obtain ⟨c, x, y⟩ := s u b hb
    refine ⟨c, x, ?_⟩
    ext φ z
    have y : R (Pi.mulSingle u b) = c • 1 := y
    simp [FactorRepresentation₂, RW_ap, ku, y]
  have : W (IntertwinerSpaceRepresentation R k (r k)) u (r u) ≠ ⊥ := (W_ne (h u) s').2 (by
    have : (fun g => (r u g⁻¹).trace * (IntertwinerSpaceRepresentation R k (r k)).character (update 1 u g)) =
        (a * ∏ v ∈ Finset.univ.erase u, if v = k then 1 else (d v : ℂ)) • fun g => (r u g⁻¹).trace * (r u g).trace := by
      ext g
      rw [e, ← Finset.prod_erase_mul _ _ (Finset.mem_univ u), if_neg hu, update_self, Finset.prod_congr rfl
        (g := fun v => if v = k then 1 else (d v : ℂ)) fun v hv => by simp [Finset.ne_of_mem_erase hv]]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, map_smul, one_norm (h u) (sc_r (s u)) (i u), smul_eq_mul, mul_one]
    refine mul_ne_zero (fun e => by simp [e] at ha) (Finset.prod_ne_zero_iff.2 fun u _ => ?_)
    split_ifs
    · simp
    · simpa using (i u).1.ne')
  obtain ⟨ψ, m, ψ0⟩ := (Submodule.ne_bot_iff _).1 this
  obtain ⟨y, y0⟩ := DFunLike.ne_iff.1 ψ0
  obtain ⟨y', y1⟩ := DFunLike.ne_iff.1 fun z : (ψ y).1 = 0 => y0 (Subtype.ext z)
  refine ⟨LinearMap.applyₗ y' ∘ₗ (W R k (r k)).subtype ∘ₗ ψ, mem_W.2 fun g z => ?_, fun z => y1 (DFunLike.congr_fun z y),
    fun z => ⟨_, (ψ z).2, y', rfl⟩⟩
  show (ψ _).1 y' = _
  rw [mem_W.1 m, RW_ap, ku]; rfl
end key
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
