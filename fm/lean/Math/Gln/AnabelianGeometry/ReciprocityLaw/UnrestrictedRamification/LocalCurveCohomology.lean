import Gln.AnabelianGeometry.ReciprocityLaw.Complements.WeilPairingDuality
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Constants
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.BranchCycle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
open Module Matrix MulAction Reduction
open scoped Pointwise

variable {k : Type} [Field k] {C : FieldCurve k} {p N : ℕ} [Fact p.Prime]
  {s : C.Ω ≃ₐ[C.F] C.Ω} {V : ValuationSubring C.Ω}

variable (p) in
def cyclotomic {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] : (Ω ≃ₐ[F] Ω) →* ℚ_[p] :=
  PadicInt.Coe.ringHom.toMonoidHom.comp <| (Units.coeHom _).comp <|
    (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut _ _)

theorem cyclotomic_eq {F Ω F' Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field F'] [Field Ω']
    [Algebra F' Ω'] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed Ω'] (θ : Ω →+* Ω') {σ : Ω ≃ₐ[F] Ω}
    {s : Ω' ≃ₐ[F'] Ω'} (h : ∀ y, θ (σ y) = s (θ y)) : cyclotomic p s = cyclotomic p σ :=
  congrArg (·.1.1) (LObject.BranchCycle.cyclotomicCharacter_extension p θ
    (σ := σ.toRingEquiv) (s := s.toRingEquiv) h)

theorem exists_pullback {G : Type} {W : Submodule ℚ_[p] (G → ℚ_[p])} (b : Basis (Fin N) ℚ_[p] W)
    {c : G → G} {A : Matrix (Fin N) (Fin N) ℚ_[p]}
    (hA : ∀ x, (fun i => (b i).1 (c x)) = A *ᵥ fun i => (b i).1 x) :
    ∃ T : W →ₗ[ℚ_[p]] W, T.det = A.det ∧ ∀ f x, (T f).1 x = f.1 (c x) := by
  have : W.subtype ∘ₗ toLin b b Aᵀ = LinearMap.funLeft _ _ c ∘ₗ W.subtype :=
    b.ext fun i => funext fun x => by simpa [mulVec, dotProduct] using (congrFun (hA x) i).symm
  exact ⟨toLin b b Aᵀ, by rw [LinearMap.det_toLin, det_transpose],
    fun f => congrFun (LinearMap.congr_fun this f)⟩

theorem exists_det_eq_mul {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {i : U →ₗ[k] W} (hi : Function.Injective i) {T : W →ₗ[k] W} {c : k}
    (h : ∀ f, T f - c • f ∈ i.range) : ∃ T' : U →ₗ[k] U, (∀ f, i (T' f) = T (i f)) ∧
      T.det = T'.det * c ^ (finrank k W - finrank k U) := by
  let e := (LinearEquiv.ofInjective i hi).symm
  have stable : i.range ≤ i.range.comap T :=
    fun f hf => (i.range.sub_mem_iff_left (i.range.smul_mem _ hf)).1 (h f)
  have quotient : i.range.mapQ _ T stable = c • LinearMap.id :=
    i.range.linearMap_qext (LinearMap.ext fun f => (Submodule.Quotient.eq _).2 (h f))
  refine ⟨e.toLinearMap ∘ₗ T.restrict stable ∘ₗ e.symm.toLinearMap,
    fun f => LinearEquiv.ofInjective_symm_apply i (h := hi) _, ?_⟩
  rw [T.det_eq_det_mul_det _ stable, quotient, LinearMap.det_smul, LinearMap.det_id, mul_one,
    LinearMap.det_conj, Submodule.finrank_quotient, e.finrank_eq]

variable [CharZero k]

theorem det_complete {T : cohomology C p →ₗ[ℚ_[p]] cohomology C p}
    (hT : ∀ f x, (T f).1 x = f.1 (MulAut.conjNormal s x)) :
    T.det ^ 2 = cyclotomic p s ^ finrank ℚ_[p] (cohomology C p) := by
  obtain ⟨S⟩ := Complements.Duality.nonempty_symplecticBasis C p
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin S.g ⊕ Fin S.g) ℚ_[p] (cohomology C p),
      ∀ f i, b.repr f i = f.1 (S.x i) := by
    refine ⟨.ofEquivFun (.ofBijective (LinearMap.funLeft _ _ S.x ∘ₗ Submodule.subtype _)
      ⟨fun f g h => Subtype.ext (funext fun y => ?_), fun v => ⟨∑ i, v i • S.π i, ?_⟩⟩), fun _ _ => rfl⟩
    · rw [S.span f, S.span g]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (congrFun h i)
    · conv_rhs => rw [← vecMul_one v, ← S.dual]
      ext j
      simp [vecMul, dotProduct]
  have basis (i) : b i = S.π i := b.ext_elem fun j => by
    rw [b.repr_self_apply, hb]
    exact (congrFun₂ S.dual i j).symm
  rw [finrank_eq_card_basis b]
  have matrix : of (fun i j => (S.π i).1 (MulAut.conjNormal s (S.x j))) = (LinearMap.toMatrix b b T)ᵀ :=
    Matrix.ext fun i j => by rw [transpose_apply, LinearMap.toMatrix_apply, hb, hT, basis, of_apply]
  have h := congrArg det (S.similitude s)
  simp only [matrix, det_mul, det_transpose, det_smul, LinearMap.det_toMatrix] at h
  rw [mul_right_comm, ← sq] at h
  exact (isUnit_det_J _ _).mul_right_cancel h

variable (s) in
def KeepsCusps : Prop := ∀ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps →
  s ∈ C.geometric ⊔ stabilizer (C.Ω ≃ₐ[C.F] C.Ω) V

variable (C) in
open Layers.Constants in
theorem exists_finite_points : ∃ (P : Type) (S : Finset P) (point : ValuationSubring C.Ω → P),
    (∀ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps → point V ∈ S) ∧
    ∀ V W, point V = point W → ∃ t ∈ C.geometric, t • V = W := by
  let D := baseChange C (algebraicClosure k C.Ω)
  refine ⟨_, D.finite.toFinset, (·.comap (algebraMap D.F C.Ω)),
    fun V hV h => D.finite.mem_toFinset.2 ((mem_cusps_baseChange C _ hV).2 h), fun V W h => ?_⟩
  obtain ⟨t, ht⟩ := D.exists_smul_eq h
  exact ⟨restrict C _ t, (C.mem_geometric _).2 fun x hx =>
    t.commutes ⟨x, D.F.algebraMap_mem ⟨x, mem_algebraicClosure_iff.2 hx⟩⟩, ht⟩

variable (s) in
theorem exists_pow_keepsCusps : ∃ n ≠ 0, KeepsCusps (s ^ n) := by
  obtain ⟨P, S, point, mem, conj⟩ := exists_finite_points C
  refine ⟨_, S.card.factorial_ne_zero, fun V hV cusp => ?_⟩
  obtain ⟨i, hi, j, hj, ne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.card + 1)) (t := S) (f := fun i => point (s ^ i • V)) (by simp)
    fun i _ => mem _ (C.smul_mem_places hV _) (by rwa [C.comap_smul])
  have key {i j : ℕ} (lt : i < j) (hj : j ∈ Finset.range (S.card + 1))
      (h : point (s ^ j • V) = point (s ^ i • V)) :
      s ^ S.card.factorial ∈ C.geometric ⊔ stabilizer (C.Ω ≃ₐ[C.F] C.Ω) V := by
    obtain ⟨n, rfl⟩ := exists_add_of_le lt.le
    rw [Finset.mem_range] at hj
    obtain ⟨m, hm⟩ : n ∣ S.card.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨t, ht, h⟩ := conj _ _ h
    rw [hm, pow_mul]
    refine pow_mem ((mul_mem_cancel_left
      (Subgroup.mem_sup_left (C.normal_geometric.conj_mem' t ht (s ^ i)))).1
        (Subgroup.mem_sup_right ?_)) m
    rw [mem_stabilizer_iff, mul_assoc, ← pow_add, mul_smul, mul_smul, h, inv_smul_smul]
  exact ne.lt_or_gt.elim (key · hj h.symm) (key · hi h)

theorem apply_conj_inertia {f : C.geometric → ℚ_[p]} (hc : Continuous f)
    (ha : ∀ x y, f (x * y) = f x + f y) (hV : V ∈ C.places)
    (hs : s ∈ C.geometric ⊔ stabilizer (C.Ω ≃ₐ[C.F] C.Ω) V) {x : C.geometric}
    (hx : x.1 ∈ C.inertia V) : f (MulAut.conjNormal s x) = cyclotomic p s * f x := by
  obtain ⟨d, hd, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hs
  let g : C.geometric →* Multiplicative ℚ_[p] := .mk' (fun x => .ofAdd (f x)) ha
  have inner (y) : f (MulAut.conjNormal d y) = f y :=
    (isConj_iff_eq.1 (g.map_isConj (isConj_iff.2 ⟨⟨d, hd⟩, rfl⟩))).symm
  have : IsAlgClosed (algebraicClosure k C.Ω) := IsAlgClosure.isAlgClosed k
  rw [map_mul, map_mul, MulAut.mul_apply, inner,
    cyclotomic_eq (F := k) (algebraMap (algebraicClosure k C.Ω) C.Ω) (σ := 1) (s := d)
      fun y => ((C.mem_geometric d).1 hd _ (mem_algebraicClosure_iff.1 y.2)).symm, map_one, one_mul]
  have h : (MulAut.conjNormal t x, (cyclotomicCharacter C.Ω p t.toRingEquiv).val) ∈
      closure (Set.range fun n : ℤ => (x ^ n, (n : ℤ_[p]))) := by
    rw [(Topology.IsInducing.subtypeVal.prodMap .id).closure_eq_preimage_closure_image,
      ← Set.range_comp]
    exact LObject.BranchCycle.conj_mem_closure p C hV ht hx
  refine closure_minimal (t := {z : C.geometric × ℤ_[p] | f z.1 = z.2 * f x})
    (Set.range_subset_iff.2 fun n => ?_)
    (isClosed_eq hc.fst' (continuous_snd.subtype_val.mul continuous_const)) h
  exact (g.map_zpow x n).trans (zsmul_eq_mul (f x) n)

theorem det_open {W : Submodule ℚ_[p] (C.geometric → ℚ_[p])} [FiniteDimensional ℚ_[p] W]
    (le : cohomology C p ≤ W) (hW : ∀ f ∈ W, Continuous f ∧ (∀ x y, f (x * y) = f x + f y) ∧
      ∀ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∉ C.cusps → ∀ x, x.1 ∈ C.inertia V → f x = 0)
    (hs : KeepsCusps s) {T : W →ₗ[ℚ_[p]] W} (hT : ∀ f x, (T f).1 x = f.1 (MulAut.conjNormal s x)) :
    T.det ^ 2 = cyclotomic p s ^ (2 * finrank ℚ_[p] W - finrank ℚ_[p] (cohomology C p)) := by
  have key (f : W) : (T f - cyclotomic p s • f).1 ∈ cohomology C p := by
    obtain ⟨hc, ha, h0⟩ := hW _ (T f - cyclotomic p s • f).2
    refine ⟨hc, ha, fun V hV x hx => (em _).elim (fun cusp => ?_) (h0 V hV · x hx)⟩
    exact sub_eq_zero (G := ℚ_[p]) |>.2 <| (hT f x).trans
      (apply_conj_inertia (hW _ f.2).1 (hW _ f.2).2.1 hV (hs V hV cusp) hx)
  obtain ⟨T', restrict, det⟩ := exists_det_eq_mul (Submodule.inclusion_injective le) (T := T)
    (c := cyclotomic p s) fun f => ⟨⟨_, key f⟩, rfl⟩
  rw [det, mul_pow, det_complete (s := s) fun f x => (congrArg (·.1 x) (restrict f)).trans (hT _ x),
    ← pow_mul, ← pow_add]
  have := Submodule.finrank_mono le
  exact congrArg _ (by omega)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
