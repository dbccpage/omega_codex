import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.PushforwardMatrix

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR Submodule Module
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {R S : Type} [CommRing R] [IsDomain R]
theorem exists_linearIndependent_head_eq {M : Type} [AddCommGroup M] [Module R M] [IsTorsionFree R M] {x : M} (o : x ≠ 0) : ∀ n, n < finrank R M → ∃ z : Fin (n + 1) → M, LinearIndependent R z ∧ z 0 = x
  | 0, _ => ⟨fun _ => x, .of_subsingleton (ι := Fin 1) 0 o, rfl⟩
  | n + 1, l => by
    obtain ⟨z, i, e⟩ := exists_linearIndependent_head_eq o n (by omega)
    obtain ⟨y, k⟩ := exists_linearIndependent_snoc_of_lt_finrank i l
    exact ⟨_, k, (Fin.snoc_castSucc (α := fun _ => M) y z 0).trans e⟩
theorem exists_det_ne_zero_of_linearIndependent : ∀ (n : ℕ) (z : Fin n → S → R), LinearIndependent R z → ∃ y : Fin n → S, (Matrix.of fun i j => z i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | n + 1, z, l => by
    obtain ⟨y, o⟩ := exists_det_ne_zero_of_linearIndependent n (z ∘ Fin.succ) (l.comp _ (Fin.succ_injective _))
    by_contra! H
    have := Fintype.linearIndependent_iff.1 l (fun i => (-1) ^ (i : ℕ) * (Matrix.of fun a b => z (i.succAbove a) (y b)).det) (funext fun s => by
      have := H (Fin.cons s y)
      rw [Matrix.det_succ_column_zero] at this
      rw [Finset.sum_apply]
      refine .trans (Finset.sum_congr rfl fun i _ => ?_) this
      rw [mul_right_comm]; rfl) 0
    exact o (by simpa using this)
omit [IsDomain R] in
theorem exists_eq_mul_primitive [WfDvdMonoid R] (D : S → R) {y₀} (o : D y₀ ≠ 0) : ∃ (a : R) (δ : S → R), a ≠ 0 ∧ (∀ y, D y = a * δ y) ∧ ∀ P, (∀ y, P ∣ δ y) → IsUnit P := by
  obtain ⟨_, ⟨δ, ⟨a, e⟩, rfl⟩, m⟩ := (wellFounded_dvdNotUnit (α := R)).has_min ((· y₀) '' {δ : S → R | ∃ a, ∀ y, D y = a * δ y}) ⟨_, D, ⟨1, by simp⟩, rfl⟩
  refine ⟨a, δ, left_ne_zero_of_mul (e y₀ ▸ o), e, fun P d => by_contra fun u => ?_⟩
  choose ε q using d
  exact m _ ⟨ε, ⟨a * P, fun y => by rw [e, q, mul_assoc]⟩, rfl⟩ ⟨fun w => o (by rw [e, q, show ε y₀ = 0 from w]; simp), P, u, (q _).trans (mul_comm _ _)⟩
theorem exists_unit_mul_of_primitive [UniqueFactorizationMonoid R] {δ ε : S → R} (d : ∀ P, (∀ y, P ∣ δ y) → IsUnit P) (e : ∀ P, (∀ y, P ∣ ε y) → IsUnit P) {u v : R} (o : u ≠ 0) (k : ∀ y, u * ε y = v * δ y) : ∃ c, IsUnit c ∧ ∀ y, ε y = c * δ y := by
  obtain ⟨a, b, g, r, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors u o v
  replace k : ∀ y, a * ε y = b * δ y := fun y => mul_left_cancel₀ (left_ne_zero_of_mul o) (by rw [← mul_assoc, ← mul_assoc, k])
  obtain ⟨a, rfl⟩ := d a fun y => r.dvd_of_dvd_mul_left ⟨_, (k y).symm⟩
  exact ⟨a⁻¹ * b, (Units.isUnit _).mul (e b fun y => r.symm.dvd_of_dvd_mul_left ⟨_, k y⟩), fun y => by rw [mul_assoc, ← k, Units.inv_mul_cancel_left]⟩
theorem exists_det_proportional {W : Submodule R (S → R)} {n : ℕ} (r : finrank R W = n + 1) {z : Fin (n + 1) → W} (l : LinearIndependent R z) (w : Fin (n + 1) → W) : ∃ u ≠ 0, ∃ v, ∀ y : Fin (n + 1) → S,
    u * (Matrix.of fun i j => (w i).1 (y j)).det = v * (Matrix.of fun i j => (z i).1 (y j)).det := by
  have : ∀ x : W, ∃ b ≠ (0 : R), ∃ m : Fin (n + 1) → R, ∑ j, m j • z j = b • x := fun x => by
    by_contra! H
    have := (l.finCons' x z fun c y u e => by_contra fun o => by
      obtain ⟨m, q⟩ := (mem_span_range_iff_exists_fun R).1 (neg_mem u)
      exact H c o m (q.trans (neg_eq_of_add_eq_zero_left e))).cardinal_le_rank
    rw [(Cardinal.toNat_eq_iff n.succ_ne_zero).1 r, Cardinal.mk_fin, Nat.cast_le] at this
    omega
  choose b o m e using fun i => this (w i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => o i, (Matrix.of m).det, fun y => ?_⟩
  rw [← Matrix.det_mul, ← Matrix.det_diagonal, ← Matrix.det_mul]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  simpa [Matrix.mul_apply (M := Matrix.of m)] using congrArg (·.1 (y j)) (e i).symm
omit [IsDomain R] in
theorem det_update_mem_submodule {W : Submodule R (S → R)} {n : ℕ} (z : Fin (n + 1) → W) (y : Fin (n + 1) → S) (j : Fin (n + 1)) : (fun s => (Matrix.of fun a b => (z a).1 (Function.update y j s b)).det) ∈ W := by
  have := W.sum_mem (t := Finset.univ) fun (i : Fin (n + 1)) _ => W.smul_mem ((-1) ^ (i + j : ℕ) * (Matrix.of fun a b => (z (i.succAbove a)).1 (y (j.succAbove b))).det) (z i).2
  convert this using 2 with s
  rw [Matrix.det_succ_column _ j, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, Matrix.of_apply, Function.update_self]
  exact congrArg (fun A => _ * Matrix.det A * _) (Matrix.ext fun a b => by simp)
variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] [Group S] [TopologicalSpace S] {χ : S →* R}
theorem mem_Zc_of_mul_mem {a : R} (o : a ≠ 0) {f : S → R} (m : (fun s => a * f s) ∈ ContinuousTwistedCocycles χ) : f ∈ ContinuousTwistedCocycles χ :=
  subset_span ⟨((continuous_const_mul a).isClosedEmbedding (mul_right_injective₀ o)).continuous_iff.2 (continuous_and_cocycle_of_mem_Zc₂ m).1, fun u v => mul_left_cancel₀ o (((continuous_and_cocycle_of_mem_Zc₂ m).2 u v).trans (by ring))⟩
theorem exists_primitive_det_cocycles [UniqueFactorizationMonoid R] {n : ℕ} (r : finrank R (ContinuousTwistedCocycles χ) = n + 1) (k : Continuous χ) (o : ⇑χ - 1 ≠ 0) (t : MulAut S) (σ : R ≃+* R) (ct : Continuous t) (cs : Continuous σ) (e : ∀ y, χ (t y) = σ (χ y)) :
    ∃ (δ : (Fin (n + 1) → S) → R) (c : R), (∀ y j, (fun s => δ (Function.update y j s)) ∈ ContinuousTwistedCocycles χ) ∧ (∀ P, (∀ y, P ∣ δ y) → IsUnit P) ∧ IsUnit c ∧ (∀ y, δ (t ∘ y) = c * σ (δ y)) ∧
      ∃ (z : Fin (n + 1) → ContinuousTwistedCocycles χ) (a : _), a ≠ 0 ∧ (z 0).1 = ⇑χ - 1 ∧ ∀ y, (Matrix.of fun i j => (z i).1 (y j)).det = a * δ y := by
  obtain ⟨z, l, z0⟩ := exists_linearIndependent_head_eq (R := R) (x := (⟨⇑χ - 1, subset_span ⟨k.sub continuous_const, fun u v => by simp; ring⟩⟩ : ContinuousTwistedCocycles χ)) (fun w => o (congrArg (·.1) w)) n (by omega)
  obtain ⟨y₀, n₀⟩ := exists_det_ne_zero_of_linearIndependent _ _ (l.map' (ContinuousTwistedCocycles χ).subtype (ker_subtype _))
  obtain ⟨a, δ, a0, q, d⟩ := exists_eq_mul_primitive (fun y : Fin (n + 1) → S => (Matrix.of fun i j => (z i).1 (y j)).det) n₀
  have ci : Continuous σ.symm := cs.continuous_symm_of_equiv_compact_to_t2 (f := σ.toEquiv)
  obtain ⟨u, u0, v, w⟩ := exists_det_proportional r l fun i => ⟨σ.symm ∘ (z i).1 ∘ t, subset_span ⟨ci.comp ((continuous_and_cocycle_of_mem_Zc₂ (z i).2).1.comp ct), fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ (z i).2).2, e]⟩⟩
  obtain ⟨c, c1, s⟩ := exists_unit_mul_of_primitive (ε := fun y => σ.symm (δ (t ∘ y))) d (fun P m => by
      simpa using (d (σ P) fun y => by simpa [Function.comp_def] using map_dvd σ (m (t.symm ∘ y))).map σ.symm)
    (mul_ne_zero u0 ((map_ne_zero_iff _ σ.symm.injective).2 a0)) (v := v * a) fun y => by
      rw [mul_assoc, mul_assoc, ← q, ← w, ← map_mul, ← q, RingEquiv.map_det]; rfl
  exact ⟨δ, σ c, fun y j => mem_Zc_of_mul_mem a0 (by simpa only [← q] using det_update_mem_submodule z y j), d, c1.map σ, fun y => by rw [← map_mul, ← s, σ.apply_symm_apply], z, a, a0, congrArg (·.1) z0, q⟩
end
theorem primitiveVectorExists_of_floorBettiBounds (_ : IwasawaAlgebraBasics) (fl' : FloorBettiBounds) : PrimitiveVectorExists := by
  intro p hp G _ _ _ t₀ pp dn U X
  have : CompactSpace (padicIntMvPowerSeries p X.h) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have := uniqueFactorizationMonoid_series_ring (p := p) (h := X.h)
  have h0 : 0 < X.h := by
    obtain ⟨c, l⟩ := X.li
    have := l ⟨U, X.af.1.1⟩
    rw [← ((fl' p G t₀ pp dn).2 U X.af.1.1).2.1 _ _ X.af] at this
    have f := @Subgroup.index_ne_zero_of_finite _ _ U (Subgroup.quotient_finite_of_isOpen U X.af.1.1)
    exact Nat.pos_of_ne_zero fun e => f (by simpa [e] using this)
  obtain ⟨y, m, e⟩ := X.af.1.2.2 (Pi.single ⟨0, h0⟩ 1)
  exact exists_primitive_det_cocycles X.rk ((continuous_th.comp (X.af.1.2.1.1.comp continuous_subtype_val)).congr fun y => (X.eq y).1.symm) (fun w => by
    simpa [(X.eq _).1, e, groupElement_single_eq_one_add_X] using congrArg (coeff (.single ⟨0, h0⟩ 1)) (congrFun w ⟨y, m⟩)) X.t X.σ X.ct X.pg.1 fun y => by rw [(X.eq _).1, (X.eq _).1, (X.eq _).2, X.pg.2.1]
end ProPGrothendieck.CharacterVariety
