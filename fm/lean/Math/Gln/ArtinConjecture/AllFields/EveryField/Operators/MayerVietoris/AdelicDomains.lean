import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
open scoped Classical RestrictedProduct
open Function Set Filter
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.MayerVietoris₅
open Ch ArtinAllFields.Cx
open ArtinSoluble.Z.K.Ad (ev_idem)
variable {p j N : ℕ} {k K : Type} [Field k] [Field K] [NumberField K] [Algebra k K] {T T' : Set (Pl K)} {y : Mat K N N} (γ δ : GeneralLinearOver K N × GeneralLinearOver K N)

theorem finite_wild [NeZero p] : (wild p K).Finite :=
  (Ideal.finite_factors (I := .span {(p : NumberField.RingOfIntegers K)}) (by simp [NeZero.ne p])).subset fun _ => Ideal.dvd_span_singleton.2

theorem wild_mul : wild (p * j) K = wild p K ∪ wild j K := by ext v; simp [wild, v.isPrime.mul_mem_iff_mem_or_mem]

theorem wild_coprime (h : p.Coprime j) : wild j K ⊆ (wild p K)ᶜ := fun v a b => by
  obtain ⟨x, z, e⟩ := h.cast (R := NumberField.RingOfIntegers K)
  exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ b) (Ideal.mul_mem_left _ _ a))

theorem idem_mul (h : T ⊆ T') : idem T * idem T' = idem T := ArtinSoluble.Z.K.Ad.ev_ext fun v => by
  by_cases m : v ∈ T; simp [ev_idem, m, h m]; simp [ev_idem, m]

theorem move_one : move T 1 y = y := by simp [move]
theorem move_mul : move T (γ * δ) y = move T γ (move T δ y) := by simp only [move, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, map_mul, Units.val_mul, mul_assoc]
theorem continuous_move : Continuous (move T γ) := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

theorem move_eq : move T γ y = idem T • ((rat γ.2).val * y * (rat γ.1⁻¹).val) + idem Tᶜ • y := by
  have e (g : GA K N) : (part T g).val = idem T • g.val + idem Tᶜ • 1 := rfl
  rw [move, e, e]; simp [add_mul, mul_add, smul_smul]

theorem smul_move (h : T ⊆ T') : idem T • move T' γ y = idem T • ((rat γ.2).val * y * (rat γ.1⁻¹).val) := by
  rw [← idem_mul h]; simp [move_eq, smul_smul, mul_assoc]

theorem smul_move_compl : idem T • move Tᶜ γ y = idem T • y := by simp [move_eq, smul_smul]

theorem move_mem_dom (h : y ∈ dom p j K N) : move T γ y ∈ dom p j K N := by
  have u (v) (g : GA K N) : ev v g.val.det ≠ 0 := (g.det.isUnit.map (ev v)).ne_zero
  simpa only [dom, mem_setOf, move, Matrix.det_mul, map_mul, ne_eq, mul_eq_zero, u, false_or, or_false] using h

theorem continuous_det (v) : Continuous fun y : Mat K N N => ev v y.det := (ArtinSoluble.Z.K.Ad.continuous_ev v).comp continuous_id.matrix_det

theorem isOpen_dom [NeZero p] [NeZero j] : IsOpen (dom p j K N) := isOpen_iff_eventually.2 fun _ ⟨a, v, m, b⟩ =>
  ((finite_wild (p := p * j) (K := K)).eventually_all.2 fun v m => (continuous_det v).continuousAt.eventually_ne (a v m)).and
    (((continuous_det v).continuousAt.eventually_ne b).mono fun _ b => ⟨v, m, b⟩)

section
variable {U U' : Set (SquareMatrix₁₃ N K)}

theorem near_mono (l : U ⊆ U') : Near T U y → Near T U' y := (closure_mono (image_mono l) ·)

theorem isClosed_near : IsClosed {y : Mat K N N | Near T U y} := isClosed_closure.preimage (continuous_const_smul (idem T))

theorem near_univ : Near T univ y := by
  have d : DenseRange fun l : SquareMatrix₁₃ N K => l.map (algebraMap K (Af K)) := .piMap fun _ => .piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap
  exact map_mem_closure (continuous_const_smul (idem T)) (d y) (by rintro _ ⟨l, rfl⟩; exact ⟨l, trivial, rfl⟩)

theorem near_move (s : T ⊆ T') (m : ∀ l ∈ U, γ.2.val * l * γ.1⁻¹.val ∈ U') (h : Near T U y) : Near T U' (move T' γ y) := by
  rw [Near, smul_move γ s, ← smul_mul_assoc, ← mul_smul_comm]
  refine map_mem_closure (f := fun y => (rat γ.2).val * y * (rat γ.1⁻¹).val) ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const) h ?_
  rintro _ ⟨l, a, rfl⟩
  exact ⟨_, m l a, by simp only [Matrix.map_mul, mul_smul_comm, smul_mul_assoc]; rfl⟩

end
variable {U U' : Submodule k (SquareMatrix₁₃ N K)}

theorem not_has_bot [NeZero N] (h : y ∈ dom p j K N) : ¬ Has p j (⊥ : Submodule k _) y := fun z => by
  obtain ⟨v, m, n⟩ := h.2
  replace z : idem (wild (p * j) K)ᶜ • y = 0 := by simpa [Has, Near] using z
  rw [RingHom.map_det] at n
  exact n (Matrix.det_eq_zero_of_row_eq_zero 0 fun c => by simpa [ev_idem, m] using congrArg (ev v) (congrFun₂ z 0 c))

theorem kills_bot : Kills j (⊥ : Submodule k _) y := near_mono (by simp) near_univ

theorem kills_anti (l : U ≤ U') : Kills j U' y → Kills j U y := near_mono fun _ h x m => h x (l m)

theorem has_move (s : (wild (p * j) K)ᶜ ⊆ T) : Has p j U y → Has p j (U.map (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val))) (move T γ y) :=
  near_move γ s fun l m => ⟨l, m, rfl⟩

theorem kills_move (s : wild j K ⊆ T) (h : Kills j U y) : Kills j (U.map (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val))) (move T γ y) := by
  have c (y : Mat K N N) : idem (wild j K) • (y - 1) + 1 = idem (wild j K) • y + idem (wild j K)ᶜ • 1 := by
    rw [eq_sub_of_add_eq' (Kron.idem_add_compl _)]; module
  have e : idem (wild j K) • (move T γ y - 1) + 1 = move (wild j K) γ (idem (wild j K) • (y - 1) + 1) := by
    rw [c, c, smul_move γ s, move_eq]; simp [add_mul, mul_add, smul_smul]
  have i (y : Mat K N N) : (move (wild j K) γ y)⁻¹ = move (wild j K) γ.swap y⁻¹ := by
    simp only [move, Matrix.mul_inv_rev, ← Matrix.coe_units_inv, map_inv, inv_inv, mul_assoc, Prod.swap]
  rw [Kills, e, i]
  refine near_move _ subset_rfl ?_ h
  rintro ξ z _ ⟨l, m, rfl⟩
  rw [← z l m, ← Matrix.trace_units_conj γ.1 (ξ * l)]
  simp only [LinearMap.mulLeftRight_apply, Prod.swap, mul_assoc, Units.inv_mul_cancel_left]

theorem continuousOn_xi [NeZero j] : ContinuousOn (fun y : Mat K N N => (idem (wild j K) • (y - 1) + 1)⁻¹) (dom p j K N) := by
  let g (y : dom p j K N) : Πʳ v : Pl K, [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 (wild j K)ᶜ] :=
    ⟨fun v => if v ∈ wild j K then (ev v y.1.det)⁻¹ else 1, fun v (m : v ∉ _) => by simp [m]⟩
  have c : Continuous g := RestrictedProduct.continuous_rng_of_principal.2 <| continuous_pi fun v =>
    continuous_if_const (v ∈ wild j K) (fun m => ((continuous_det v).comp continuous_subtype_val).inv₀ fun y => y.2.1 v (wild_mul.superset (.inr m)))
      fun _ => continuous_const
  obtain ⟨f, c, e⟩ : ∃ f : dom p j K N → Af K, Continuous f ∧ ∀ y v, ev v (f y) = if v ∈ wild j K then (ev v y.1.det)⁻¹ else 1 :=
    ⟨_, (RestrictedProduct.continuous_inclusion (le_principal_iff.2 (finite_wild (p := j) (K := K)).compl_mem_cofinite)).comp c, fun _ _ => rfl⟩
  have a : Continuous fun y : dom p j K N => idem (wild j K) • (y.1 - 1) + 1 := by fun_prop
  refine continuousOn_iff_continuous_restrict.2 ((c.smul a.matrix_adjugate).congr fun y => (Matrix.inv_eq_left_inv ?_).symm)
  suffices f y * (idem (wild j K) • (y.1 - 1) + 1).det = 1 by simp [Matrix.adjugate_mul, smul_smul, this]
  refine ArtinSoluble.Z.K.Ad.ev_ext fun v => ?_
  have : (ev v).mapMatrix (idem (wild j K) • (y.1 - 1)) = ev v (idem (wild j K)) • (ev v).mapMatrix (y.1 - 1) := Matrix.ext fun _ _ => map_mul (ev v) _ _
  rw [map_mul, RingHom.map_det, map_add, this, map_sub, map_one, map_one, e]
  by_cases m : v ∈ wild j K
  · simp only [ev_idem, m, if_true, one_smul, sub_add_cancel, ← RingHom.map_det]; exact inv_mul_cancel₀ (y.2.1 v (wild_mul.superset (.inr m)))
  · simp [ev_idem, m]

theorem isOpen_not_kills [NeZero p] [NeZero j] : IsOpen {y ∈ dom p j K N | ¬ Kills j U y} :=
  continuousOn_xi.isOpen_inter_preimage isOpen_dom isClosed_near.isOpen_compl

end ArtinAllFields.EF.Op.MayerVietoris₅
