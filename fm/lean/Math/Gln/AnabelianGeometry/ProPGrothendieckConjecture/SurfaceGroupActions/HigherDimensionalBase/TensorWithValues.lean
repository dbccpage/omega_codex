import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.RingAction

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial Classical
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω} {I n : Type}

def tensorWithValues (e : I → CoordinateIntegralClosure k t) (x : RationalPoints₂ k t) : (n → k) →ₗ[k] (I × n → k) where
  toFun w p := x (e p.1) * w p.2
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

def contractWithValues [Fintype I] (b : I → CoordinateIntegralClosure k t) (x : RationalPoints₂ k t) : (I × n → k) →ₗ[k] (n → k) where
  toFun M j := ∑ l, x (b l) * M (l, j)
  map_add' u w := funext fun j => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := funext fun j => by simp [Finset.mul_sum, mul_left_comm]

def fibreSumSubmodule (e : I → CoordinateIntegralClosure k t) (J : RationalPoints₂ k t → Submodule k (n → k)) (y : Fin d → k) : Submodule k (I × n → k) :=
  ⨆ x ∈ {x | tx x = y}, (J x).map (tensorWithValues e x)

theorem map_tensorWithValues_sp (e : I → CoordinateIntegralClosure k t) {m : ℕ} (v : Fin m → n → CoordinateIntegralClosure k t) (x : RationalPoints₂ k t) :
    (sp v x).map (tensorWithValues e x) = sp (fun a (p : I × n) => e p.1 * v a p.2) x := by
  unfold sp
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a p
  simp [tensorWithValues]

theorem point_aeval_coordinates_eq_eval (x : RationalPoints₂ k t) (f : MvPolynomial (Fin d) k) : x (aeval (tA k t) f) = eval (tx x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, hf, aeval_X, eval_X]; rfl

theorem map_contractWithValues_span_eq_sp [Fintype I] (b : I → CoordinateIntegralClosure k t) {m : ℕ} (v : Fin m → I × n → MvPolynomial (Fin d) k) (x : RationalPoints₂ k t) :
    (Submodule.span k (Set.range fun a p => eval (tx x) (v a p))).map (contractWithValues b x) =
      sp (fun a j => ∑ l, b l * aeval (tA k t) (v a (l, j))) x := by
  unfold sp
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a j
  simp only [map_sum, map_mul, point_aeval_coordinates_eq_eval]
  rfl

theorem exists_iSup_span_eq_span_glued {T α : Type} [Fintype T] (m : T → ℕ) (v : ∀ s, Fin (m s) → n → α) : ∃ (m' : ℕ) (v' : Fin m' → n → α), ∀ g : α → k,
    ⨆ s, Submodule.span k (Set.range fun b j => g (v s b j)) = Submodule.span k (Set.range fun b j => g (v' b j)) := by
  let q := (Fintype.equivFin (Σ s, Fin (m s))).symm
  refine ⟨_, fun b => v (q b).1 (q b).2, fun g => ?_⟩
  rw [← Submodule.span_iUnion]
  congr 1
  ext w
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨s, b, rfl⟩
    refine ⟨q.symm ⟨s, b⟩, ?_⟩
    rw [q.apply_symm_apply]
  · rintro ⟨b, rfl⟩
    exact ⟨_, _, rfl⟩

theorem out_in [Fintype I] (e b : I → CoordinateIntegralClosure k t) (x x' : RationalPoints₂ k t) (w : n → k) :
    contractWithValues b x (tensorWithValues e x' w) = (∑ l, x' (e l) * x (b l)) • w := by
  funext j
  simp only [contractWithValues, tensorWithValues, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eq_map_fibreSumSubmodule_contractWithValues [Fintype I] (e b : I → CoordinateIntegralClosure k t) (J : RationalPoints₂ k t → Submodule k (n → k)) (S : Finset Ω)
    (hJ : ∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → (∀ i, s (t i) = t i) → ∀ x y, MovesPointTo₃ s id x y → J x = J y)
    (h3 : ∀ x y : RationalPoints₂ k t, tx x = tx y → ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id x y)
    (h0 : ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → (∃ z ∈ S, s z ≠ z) → ∑ l, (e l).1 * s (b l) = 0)
    (x : RationalPoints₂ k t) (hx : x (∑ l, e l * b l) ≠ 0) : J x = (fibreSumSubmodule e J (tx x)).map (contractWithValues b x) := by
  apply le_antisymm
  · intro w hw
    refine ⟨tensorWithValues e x ((x (∑ l, e l * b l))⁻¹ • w), ?_, ?_⟩
    · exact le_iSup₂ (f := fun x' (_ : x' ∈ {x' | tx x' = tx x}) => (J x').map (tensorWithValues e x')) x rfl
        (Submodule.mem_map_of_mem ((J x).smul_mem _ hw))
    · rw [out_in, smul_smul]
      simp only [map_sum, map_mul] at hx ⊢
      rw [mul_inv_cancel₀ hx, one_smul]
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup₂_le fun x' hx' => ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, out_in]
    obtain ⟨s, hs, m⟩ := h3 x x' hx'.symm
    by_cases c : ∀ z ∈ S, s z = z
    · rw [hJ s c hs x x' m]; exact (J x').smul_mem _ hw
    · push Not at c
      have h1 : ∑ l, e l * coordinateClosureAction s hs (b l) = 0 := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]; exact h0 s hs c)
      have h2 := congrArg x' h1
      simp only [map_sum, map_mul, map_zero, (act_mv s hs).1 m] at h2
      rw [h2, zero_smul]; exact (J x).zero_mem

theorem coordinates_eq_update_on_line {P : Ideal (CoordinateIntegralClosure k t)} {i : Fin d} (l : LiesOverLine P i) {x0 x : RationalPoints₂ k t} (h0 : x0 ∈ IdealZeroLocus P) (hx : x ∈ IdealZeroLocus P) :
    tx x = Function.update (tx x0) i (tx x i) := by
  funext j
  by_cases c : j = i
  · subst c; simp
  · rw [Function.update_of_ne c]; exact act_on l hx h0 c

theorem fibreSumSubmodule_update_eq_iSup_lines (e : I → CoordinateIntegralClosure k t) (J : RationalPoints₂ k t → Submodule k (n → k)) (S : Finset Ω) (T : Finset (Ω ≃ₐ[k] Ω))
    (hJ : ∀ s : Ω ≃ₐ[k] Ω, (∀ z ∈ S, s z = z) → (∀ i, s (t i) = t i) → ∀ x y, MovesPointTo₃ s id x y → J x = J y)
    (h3 : ∀ x y : RationalPoints₂ k t, tx x = tx y → ∃ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) ∧ MovesPointTo₃ s id x y)
    (hT : ∀ s ∈ T, ∀ i, s (t i) = t i)
    (he : ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → (∀ z ∈ S, s z = z) → ∀ l, s (e l) = e l)
    (hc : ∀ s : Ω ≃ₐ[k] Ω, (∀ i, s (t i) = t i) → ∃ s' ∈ T, ∀ z ∈ S, s z = s' z)
    {P0 : Ideal (CoordinateIntegralClosure k t)} {i : Fin d} (l : LiesOverLine P0 i) (h7 : ∀ a, ∃ x ∈ IdealZeroLocus P0, tx x i = a) {x0 : RationalPoints₂ k t} (h0 : x0 ∈ IdealZeroLocus P0) :
    ∃ P : T → Ideal (CoordinateIntegralClosure k t), (∀ s, LiesOverLine (P s) i) ∧ ∀ a, fibreSumSubmodule e J (Function.update (tx x0) i a) =
      ⨆ s, ⨆ z ∈ {z ∈ IdealZeroLocus (P s) | tx z i = a}, (J z).map (tensorWithValues e z) := by
  have hT' : ∀ s : T, ∀ i, s.1.symm (t i) = t i := fun s i => act_symm _ (hT _ s.2 i)
  choose P hP hm using fun s : T => exists_liesOverLine_moved (hT' s) l
  refine ⟨P, hP, fun a => le_antisymm (iSup₂_le fun x hx => ?_) (iSup_le fun s => iSup₂_le fun z hz => ?_)⟩
  · obtain ⟨x1, o1, a1⟩ := h7 a
    have u := coordinates_eq_update_on_line l h0 o1
    rw [a1] at u
    obtain ⟨s, hs, m⟩ := h3 x1 x (u.trans hx.symm)
    obtain ⟨s', m', c⟩ := hc s.symm fun i => act_symm _ (hs i)
    obtain ⟨z, mz⟩ := act_ex' s' (hT s' m') x1
    have mh := act_trans (hT s' m') mz m
    have fS : ∀ w ∈ S, (s'.trans s) w = w := fun w hw => by
      rw [AlgEquiv.trans_apply, ← c w hw, AlgEquiv.apply_symm_apply]
    have ft : ∀ i, (s'.trans s) (t i) = t i := fun i => by rw [AlgEquiv.trans_apply, hT s' m', hs]
    have e1 : (tensorWithValues e x : (n → k) →ₗ[k] _) = tensorWithValues e z := by
      refine LinearMap.ext fun w => funext fun p => ?_
      have := mh (e p.1) (e p.1) (he _ ft fS p.1).symm
      exact congrArg (· * w p.2) this
    rw [e1, ← hJ _ fS ft z x mh]
    refine le_iSup_of_le ⟨s', m'⟩ (le_iSup₂_of_le z ⟨(hm ⟨s', m'⟩ x1 z (act_inv mz)).1 o1, ?_⟩ le_rfl)
    rw [coordinates_eq_of_moves_point (hT s' m') mz, a1]
  · obtain ⟨x, m⟩ := act_ex' _ (hT' s) z
    have o := (hm s x z m).2 hz.1
    have u := coordinates_eq_update_on_line l h0 o
    rw [coordinates_eq_of_moves_point (hT' s) m, hz.2] at u
    exact le_iSup₂_of_le (f := fun x' (_ : x' ∈ {x' | tx x' = Function.update (tx x0) i a}) => (J x').map (tensorWithValues e x')) z u le_rfl

theorem algebraicOfAlgebraicOnLines_of : SmallSetProperties → RationalPointProperties → RLD → SumsOverLinePoints → CosetSeparatingElements → AlgebraicOfAlgebraicOnLines := by
  intro hS hP hR hL h0 k _ _ _ _ d Ω _ _ _ t tb n _ J S hJ hl
  obtain ⟨-, s2, s3, s4, -⟩ := hS k d
  obtain ⟨p1, -, p3, p4, -, p6, p7⟩ := hP k d Ω t tb
  obtain ⟨I, _, e, b, T, ne, hT, hs⟩ := h0 k d Ω t tb S
  obtain ⟨m, v, hv⟩ := hR k d (I × n) (fibreSumSubmodule e J) fun i y => by
    obtain ⟨x0, rfl⟩ := p1 y
    obtain ⟨P0, l, o⟩ := p6 x0 i
    obtain ⟨P, lP, hP⟩ := fibreSumSubmodule_update_eq_iSup_lines e J S T hJ p3 hT (fun s h => (hs s h).1) (fun s h => (hs s h).2.2) l (p7 P0 i l) o
    choose m v hv using fun s => hl (P s) i (lP s)
    choose m' v' hv' using fun s => hL k d Ω t tb (P s) i (I × n) (m s) (fun a (p : I × n) => e p.1 * v s a p.2) (lP s)
    obtain ⟨M, V, hV⟩ := exists_iSup_span_eq_span_glued (k := k) m' v'
    refine ⟨M, V, ?_⟩
    filter_upwards [eventually_all.2 hv, eventually_all.2 hv'] with a h1 h2
    rw [hP a, ← hV (Polynomial.eval a)]
    refine iSup_congr fun s => ?_
    rw [← h2 s]
    refine iSup_congr fun z => iSup_congr fun hz => ?_
    rw [h1 s z hz.1 hz.2, map_tensorWithValues_sp]
  obtain ⟨f, f0, hf⟩ := p4 _ ne
  refine ⟨m, fun a j => ∑ l, b l * aeval (tA k t) (v a (l, j)), ?_⟩
  refine s2 _ _ ?_ (s3 Bool (fun c => cond c _ _) fun c => c.casesOn (s4 f f0) hv)
  rintro _ ⟨x, hx, rfl⟩
  by_cases c : x (∑ l, e l * b l) = 0
  · exact Set.mem_iUnion.2 ⟨false, hf x c⟩
  · refine Set.mem_iUnion.2 ⟨true, fun q => hx ?_⟩
    beta_reduce
    rw [eq_map_fibreSumSubmodule_contractWithValues e b J S hJ p3 (fun s h => (hs s h).2.1) x c, q, map_contractWithValues_span_eq_sp]
end ProPGrothendieck.SurfaceActionLimitTower.M
