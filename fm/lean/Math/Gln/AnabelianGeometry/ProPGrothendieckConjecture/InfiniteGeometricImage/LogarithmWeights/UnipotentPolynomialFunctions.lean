import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂ iteratedDifferenceLinearMap)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem exists_list_prod_eq_zero_of_nilpotent {K n : Type} [Field K] [Fintype n] [DecidableEq n] (J : Submodule K (Matrix n n K)) (h : ∀ a ∈ J, ∀ b ∈ J, a * b - b * a ∈ J) (z : ∀ a ∈ J, IsNilpotent a) :
    ∃ m, ∀ l : List (Matrix n n K), l.length = m → (∀ a ∈ l, a ∈ J) → l.prod = 0 := by
  let L : LieSubalgebra K (End K (n → K)) :=
    { J.map Matrix.toLinAlgEquiv'.toLinearMap with
      lie_mem' := by
        rintro _ _ ⟨a, m, rfl⟩ ⟨b, m', rfl⟩
        exact ⟨_, h a m b m', by simp [Ring.lie_def]⟩ }
  obtain ⟨m, e⟩ := (LieModule.isNilpotent_iff K L (n → K)).1 ((LieModule.isNilpotent_iff_forall' (R := K)).2 (by
    rintro ⟨_, a, m, rfl⟩
    exact (z a m).map Matrix.toLinAlgEquiv'))
  have : ∀ l : List (Matrix n n K), (∀ a ∈ l, a ∈ J) → ∀ v, l.prod.mulVec v ∈ LieModule.lowerCentralSeries K L (n → K) l.length := fun l => by
    induction l with
    | nil => exact fun _ _ => trivial
    | cons a l i =>
      intro o v
      rw [List.prod_cons, ← Matrix.mulVec_mulVec, List.length_cons, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (x := (⟨_, a, o a (by simp), rfl⟩ : L)) trivial (i (fun b m => o b (by simp [m])) v)
  exact ⟨m, fun l u o => Matrix.toLin'.injective (LinearMap.ext fun v => by simpa [u, e] using this l o v)⟩
section
variable {K X X' : Type} [CommRing K] [AddCommGroup X] [Module K X] [AddCommGroup X'] [Module K X']
theorem map_sub_one_pow_apply_of_semiconj (f : X →ₗ[K] X') {a : End K X} {b : End K X'} (h : ∀ x, f (a x) = b (f x)) (m : ℕ) (x) : f (((a - 1) ^ m) x) = ((b - 1) ^ m) (f x) := by
  induction m with
  | zero => rfl
  | succ m i => simp [pow_succ', h, i]
theorem mul_sub_one_pow_add_apply_mem {a b : End K X} (c : Commute a b) (Z : Submodule K X) (u : ∀ x ∈ Z, a x ∈ Z) (v : ∀ x ∈ Z, b x ∈ Z) {m n : ℕ} {x} (s : ((a - 1) ^ m) x ∈ Z) (t : ((b - 1) ^ n) x ∈ Z) : ((a * b - 1) ^ (m + n)) x ∈ Z := by
  have w : ∀ {e : End K X}, (∀ x ∈ Z, e x ∈ Z) → ∀ i : ℕ, ∀ x ∈ Z, (e ^ i) x ∈ Z := fun o i x => Module.End.pow_apply_mem_of_forall_mem i o x
  have u' : ∀ x ∈ Z, (a - 1) x ∈ Z := fun x m => sub_mem (u x m) m
  have v' : ∀ x ∈ Z, (b - 1) x ∈ Z := fun x m => sub_mem (v x m) m
  have c1 : Commute a (b - 1) := c.sub_right (.one_right _)
  have c2 : Commute (a * (b - 1)) (a - 1) := (((Commute.refl a).mul_left c1.symm).sub_right (.one_right _))
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by noncomm_ring, c2.add_pow', LinearMap.sum_apply]
  refine sum_mem fun i o => nsmul_mem (x := (_ * _ : End K X) x) ?_ _
  have : i.1 + i.2 = m + n := by simpa using o
  by_cases l : m ≤ i.2
  · rw [← pow_sub_mul_pow _ l]
    exact w (e := a * (b - 1)) (fun x m => u ((b - 1) x) (v' x m)) _ _ (w u' _ _ s)
  rw [(c2.pow_pow _ _).eq, c1.mul_pow, ← pow_sub_mul_pow (b - 1) (show n ≤ i.1 by omega)]
  exact w u' _ _ (w u _ _ (w v' _ _ t))
end
section
variable {p : ℕ} [Fact p.Prime] {M G : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] [Group G] (r : G →* M) {A B : M}
theorem logarithm_conj (y : G) {z : G} (b : laL p (r z) B) : laL p (r (y * z * y⁻¹)) (r y * B * r y⁻¹) := ((Tendsto.const_mul (r y) b).mul_const (r y⁻¹)).congr fun k => by
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, ← map_pow, ← map_pow, conj_pow, map_mul, map_mul]
variable [FiniteDimensional ℚ_[p] M]
theorem bracket_mem_of_conj_pow_mem (S : Submodule ℚ_[p] M) {x : G} (a : laL p (r x) A) (v : B ∈ S) (w : ∀ n : ℕ, r (x ^ p ^ n) * B * r (x ^ p ^ n)⁻¹ ∈ S) : A * B - B * A ∈ S := by
  have := FiniteDimensional.complete ℚ_[p] M
  have i : Tendsto (fun n : ℕ => r (x ^ p ^ n)⁻¹) atTop (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt (1 : Mˣ)).tendsto.comp (tendsto_pow_prime_pow_one_of_isLog a)
    rw [Units.val_one, Ring.inverse_one] at this
    exact this.congr fun n => by rw [Function.comp, ← map_pow]; exact Ring.inverse_unit (r.toHomUnits _)
  rw [← mul_one (_ - _)]
  refine S.closed_of_finiteDimensional.mem_of_tendsto (((Tendsto.mul_const B a).sub (Tendsto.const_mul B a)).mul i) (.of_forall fun n => ?_)
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_mul_assoc, ← map_pow]
  rw [show ∀ u v : M, ((u - 1) * B - B * (u - 1)) * v = u * B * v - B * (u * v) from fun u v => by noncomm_ring, ← map_mul, mul_inv_cancel, map_one, mul_one]
  exact S.smul_mem _ (sub_mem (w n) v)
theorem isNilpotent_smul_logarithm_of_pow_unipotent {u : M} (h : laL p u A) {n m : ℕ} (n0 : n ≠ 0) (b : (u ^ n - 1) ^ m = 0) (t : ℚ_[p]) : IsNilpotent (t • A) := by
  have a := isLog_pow h n
  generalize u ^ n = v at a b
  obtain ⟨w, w1, w2⟩ := log_mem_of_pow_sub_one_mem a ((Subalgebra.centralizer ℚ_[p] {v}).toSubmodule.map (LinearMap.mulLeft _ (v - 1))) fun j =>
    ⟨∑ i ∈ Finset.range j, v ^ i, by rintro _ rfl; exact Commute.sum_right _ _ _ fun i _ => Commute.self_pow _ i, mul_geom_sum v j⟩
  have : IsNilpotent (n • A) := w2 ▸ (Commute.sub_left (w1 v rfl) (.one_left w)).isNilpotent_mul_right ⟨m, b⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p]] at this
  simpa [smul_smul, n0] using this.smul (t / n)
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem unipotent_on_polynomialFunctions_of_homology {N : Subgroup Q} (o : IsOpen (N : Set Q)) {k : MulAut Q} (ck : Continuous k) (tr : ∀ y, k y * y⁻¹ ∈ N) {m : ℕ} (h : ∀ l : Q → ℂ_[p], IsZeroExtendedHom N l → ((LinearMap.funLeft ℂ_[p] ℂ_[p] k - 1) ^ m) l = 0) (c : ℕ) :
    ∃ M : ℕ, ∀ f : Q → ℂ_[p], lgP N (c + 1) f → ((LinearMap.funLeft ℂ_[p] ℂ_[p] k - 1) ^ M) f = 0 := by
  classical
  have st : ∀ y, k y ∈ N ↔ y ∈ N := fun y => by rw [← N.mul_mem_cancel_left (tr y) (y := y), inv_mul_cancel_right]
  induction c with
  | zero => exact ⟨1, fun f u => funext fun y => by simpa [IteratedDifference₂] using congrFun (u.2 [k y * y⁻¹] rfl (by simpa using tr y)) y⟩
  | succ c i =>
  obtain ⟨M, i⟩ := i
  refine ⟨M + (m + M), fun f u => ?_⟩
  let Φ : (Q → ℂ_[p]) →ₗ[ℂ_[p]] Q → Q → ℂ_[p] := .pi fun y => iteratedDifferenceLinearMap [y]
  let Z : Submodule ℂ_[p] (Q → Q → ℂ_[p]) := ⨅ (y ∈ N) (l : List Q) (_ : l.length = c) (_ : ∀ x ∈ l, x ∈ N), (iteratedDifferenceLinearMap l ∘ₗ .proj y).ker
  have z : ∀ g, g ∈ Z ↔ ∀ y ∈ N, ∀ l : List Q, l.length = c → (∀ x ∈ l, x ∈ N) → IteratedDifference₂ l (g y) = 0 := fun g => by simp only [Z, Submodule.mem_iInf]; rfl
  have ap : ∀ {l l' : List Q}, (∀ x ∈ l, x ∈ N) → (∀ x ∈ l', x ∈ N) → ∀ x ∈ l ++ l', x ∈ N := fun a b => List.forall_mem_append.2 ⟨a, b⟩
  have := mul_sub_one_pow_add_apply_mem (a := LinearMap.funLeft ℂ_[p] (Q → ℂ_[p]) k) (b := (LinearMap.funLeft ℂ_[p] ℂ_[p] k).compLeft Q) rfl Z (fun g a => (z _).2 fun y b => (z _).1 a _ ((st y).2 b))
    (fun g a => (z _).2 fun y b l d e => (SurfaceGroupOuterActions.A.a2_pre k.toMonoidHom l (g y)).trans (by rw [(z _).1 a y b _ (by simpa using d) (by simpa [st] using e)]; rfl)) (x := Φ f) (m := m) (n := M)
    ((z _).2 fun y b l d e => funext fun x => by
      obtain ⟨μ, m1, m2⟩ : ∃ μ : (Q → Q → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p], (∀ g, ∀ y ∈ N, μ g y = IteratedDifference₂ l (g y) x) ∧ ∀ g, ∀ y ∉ N, μ g y = 0 :=
        ⟨.pi fun y => if y ∈ N then .proj x ∘ₗ iteratedDifferenceLinearMap l ∘ₗ .proj y else 0, fun g y a => by simp only [LinearMap.pi_apply, if_pos a]; rfl, fun g y a => by simp [a]⟩
      obtain ⟨t, t1, t2⟩ := IR.exists_extension_of_continuous_additive₂ o (f := fun y => IteratedDifference₂ l (Φ f y) x) (by
        clear * - u
        induction l generalizing x with
        | nil => exact (u.1.comp (continuous_subtype_val.mul continuous_const)).sub continuous_const
        | cons a l j => exact (j _).sub (j _)) fun v w => by
        rw [show Φ f (v * w : N) = Φ f v + Φ f w + IteratedDifference₂ [w.1, v.1] f from funext fun x => by simp [Φ, iteratedDifferenceLinearMap, IteratedDifference₂, mul_assoc]; ring, SurfaceGroupOuterActions.A.a2_add, SurfaceGroupOuterActions.A.a2_add, ← SurfaceGroupOuterActions.A.iteratedDifference_append, u.2 _ (by simp [d]) (ap e (by simp)), add_zero]
        rfl
      rw [← m1 _ y b, map_sub_one_pow_apply_of_semiconj μ (b := LinearMap.funLeft ℂ_[p] ℂ_[p] k) fun g => funext fun y => if a : y ∈ N then (m1 _ y a).trans (m1 g _ ((st y).2 a)).symm else (m2 _ y a).trans (m2 g _ (mt (st y).1 a)).symm,
        show μ (Φ f) = t from funext fun y => if a : y ∈ N then (m1 _ y a).trans (t2 ⟨y, a⟩).symm else (m2 _ y a).trans (t1.2.1 y a).symm, h t t1]
      rfl)
    ((z _).2 fun y b l d e => by
      rw [show (((LinearMap.funLeft ℂ_[p] ℂ_[p] k).compLeft Q - 1) ^ M) (Φ f) y = ((LinearMap.funLeft ℂ_[p] ℂ_[p] k - 1) ^ M) (IteratedDifference₂ [y] f) from map_sub_one_pow_apply_of_semiconj (K := ℂ_[p]) (LinearMap.proj (φ := fun _ : Q => Q → ℂ_[p]) y) (b := LinearMap.funLeft ℂ_[p] ℂ_[p] k) (fun _ => rfl) M _,
        i (IteratedDifference₂ [y] f) ⟨(u.1.comp (continuous_const_mul y)).sub u.1, fun l d e => (SurfaceGroupOuterActions.A.iteratedDifference_append l [y] f).symm.trans (u.2 _ (by simp [d]) (ap e (by simpa using b)))⟩]
      exact (iteratedDifferenceLinearMap l).map_zero)
  rw [← map_sub_one_pow_apply_of_semiconj Φ (a := LinearMap.funLeft ℂ_[p] ℂ_[p] k) fun g => funext₂ fun y x => by simp [Φ, iteratedDifferenceLinearMap, IteratedDifference₂, LinearMap.funLeft], z] at this
  rw [pow_add, End.mul_apply]
  refine i _ ⟨?_, fun l d e => ?_⟩
  · generalize m + M = n
    induction n with
    | zero => exact u.1
    | succ n j => rw [pow_succ']; exact (j.comp ck).sub j
  obtain ⟨l, y, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at d)
  exact (SurfaceGroupOuterActions.A.iteratedDifference_append l [y] _).trans (this y (e y (by simp)) l (by simpa using d) fun x a => e x (by simp [a]))
end ProPGrothendieck.SO.P
