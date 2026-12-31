import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.SupportDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section three
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def mb {v : Pl k} (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r

theorem mb_add_of_mb {v : Pl k} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) (h' : mb B r) :
    mb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))

theorem entryBound_mul₈ {v : Pl k} {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r s} (h : mb A r) (h' : mb B s) :
    mb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b))) fun c _ => norm_mul_le_of_le (h a c) (h' c b)

theorem near_mul_r (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M M' : (Ad k)ˣ} {ε : ℝ} {x y : G k n} (h : Near S ε M x)
    (h' : Near S 0 M' y) (hM : ∀ v, ‖pv v M'.val‖ ≤ ‖pv v M.val‖) : Near S ε M (x * y) := by
  refine ⟨by rw [map_mul, TestVectorSupport.near_inf h', mul_one]; exact h.1, fun v e => by
    rw [map_mul, h.2.1 v e, h'.2.1 v e, mul_one], fun v => ?_⟩
  rw [map_mul, Units.val_mul, show (gv v x).val * (gv v y).val - 1 =
    ((gv v x).val - 1) * (gv v y).val + ((gv v y).val - 1) by noncomm_ring]
  refine ⟨mul_mem (h.2.2 v).1 (h'.2.2 v).1, mb_add_of_mb (mul_one ‖pv v M.val‖ ▸ entryBound_mul₈ (h.2.2 v).2
    fun a b => ((C.ko v _).1 (h'.2.2 v).1 a b).1) fun a b => ((h'.2.2 v).2 a b).trans (hM v)⟩
end three

section four
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem t_triv (hup : NumberFieldPlaces.St_up) {X : Ext k k'} {h : m ≤ n} {S : Finset (Pl k)} {c : k'} {D' : (Ad k')ˣ}
    (t : Fin m → (Ad k)ˣ) (t' : Fin n → (Ad k')ˣ) (ht : ∀ i, t' (Fin.castLE h i) = X.ιu (t i))
    (hB : Base c D' (placesOver₉ k' (S : Set (Pl k))) t') (i : Fin m) :
    pinf (t i).val = 1 ∧ ∀ v ∈ (S : Set (Pl k)), pv v (t i).val = 1 := by
  have hi := hB (Fin.castLE h i)
  rw [ht i] at hi
  refine ⟨?_, fun v hv => ?_⟩
  · have hinj : Function.Injective X.ιE := fun x y hxy => by
      have : ‖X.ιE (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
      rw [X.iso] at this
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    apply hinj
    rw [← X.inf, map_one]
    exact hi.1
  · obtain ⟨w, hw⟩ := (hup k k').2.1 v
    have hw' : w ∈ placesOver₉ k' (S : Set (Pl k)) := by
      show w.under (𝓞 k) ∈ (S : Set (Pl k))
      rw [hw]; exact hv
    have e := hi.2.1 w hw'
    apply (X.loc w v hw).injective
    rw [← X.fin w v hw, map_one]
    exact e

theorem off_diagonalGL_of_base (hm : St_mat) {S : Set (Pl k)} {c : k'} {D' : (Ad k')ˣ} (t' : Fin n → (Ad k')ˣ)
    (hB : Base c D' (placesOver₉ k' S) t') : Off S (dg t' : G k' n) ∧ glInfiniteComponent (dg t' : G k' n) = 1 :=
  ⟨fun w hw => localComponent_diagonalGL_eq_one hm w t' fun i => (hB i).2.1 w hw, infiniteComponent_diagonalGL_eq_one hm t' fun i => (hB i).1⟩

theorem comm_off (hc : St_cmp) {S' : Set (Pl k')} {M' : (Ad k')ˣ} {y x : G k' n} (hy : Near S' 0 M' y)
    (hx : ∀ w ∈ S', gv w x = 1) (hx1 : glInfiniteComponent x = 1) : y * x = x * y := by
  apply (hc k' n).ext
  · rw [map_mul, map_mul, TestVectorSupport.near_inf hy, hx1]
  · intro w
    by_cases hw : w ∈ S'
    · rw [map_mul, map_mul, hx w hw, one_mul, mul_one]
    · rw [map_mul, map_mul, hy.2.1 w hw, one_mul, mul_one]

theorem co_lev (h1 : St_co1) [AdeleTopologyProperties k'] (c : k') (w : AdelicBoundedContinuous k' n) {S' : Set (Pl k')} {M' : (Ad k')ˣ} (hw : Lev S' M' w)
    {y : G k' n} (hy : Near S' 0 M' y) (a : G k' n) : co c 0 w (a * y) = co c 0 w a := by
  rw [← (h1 k' n c).rt 0 (w : G k' n → ℂ) y a]
  congr 1
  funext x
  exact hw y x hy

theorem testFamily_zero_diagonalGL_mul_eq_ite [AdeleTopologyProperties k'] (hc : St_cmp) (hm : St_mat) (X : Dat k k') (h : m ≤ n) (T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n)
    (v : (Fin m → EE k) → AdelicBoundedContinuous k' n) (P : (Fin m → Ad k) → Prop) (S : Set (Pl k)) (t : Fin m → (Ad k)ˣ)
    (t' : Fin n → (Ad k')ˣ) (ht : ∀ i, t' (Fin.castLE h i) = X.ιu (t i)) (h1 : ∀ i, pinf (t i).val = 1)
    (h2 : ∀ u ∈ S, ∀ i, pv u (t i).val = 1) {g : G k m} (hg : IsTrivialOff S g) :
    cutoffFirstFactor X h T v (tau m t') P 0 (dg t * g) =
      if P (lastRow₄ (dg t * g)) then co X.c 0 (T (v (lastRow₄ (glInfiniteComponent g)))) (X.j h g * dg t') else 0 := by
  unfold cutoffFirstFactor
  have e1 : pinf ∘ lastRow₄ (dg t * g) = lastRow₄ (glInfiniteComponent g) := by
    rw [← (((hm (Ad k) m).map (EE k) pinf).2.2.2 (dg t * g)).1]
    show lastRow₄ (glInfiniteComponent (dg t * g)) = _
    rw [map_mul, infiniteComponent_diagonalGL_eq_one hm t h1, one_mul]
  have e2 : X.j h (dg t * g) * tau m t' = X.j h g * dg t' := by
    rw [diagonalGL_mul_comm_of_at hc hm t h1 h2 hg, map_mul, mul_assoc, embed_diag_mul_tail_eq_diag hm X.toExt h t t' ht]
  rw [e1, e2]
end four

end GeneralLinearForms.Proofs₂.TestFunctionSupport
