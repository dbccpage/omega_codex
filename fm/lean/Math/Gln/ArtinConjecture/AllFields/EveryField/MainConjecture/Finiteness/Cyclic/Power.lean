import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Congruence
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
open ArtinSoluble Gal ArtinSoluble.CA IsLocalRing Polynomial FlagPathCongruence
variable {p n : ℕ} [Fact p.Prime] {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def otMapRingHom {t : Fin n → B} {t'} (f : B →+* B') (e : f ∘ t = t') : Ot t →+* Ot t' :=
  .mk' ⟨⟨fun y => Ot.of _ (((Ot.of t).symm y).map f), f.mapMatrix.map_one⟩, by subst e; exact map_orderMul t f⟩ f.mapMatrix.map_add
def groupMap (t : Fin n → B) (f : B →+* B') : TriangularMonoid t →* TriangularMonoid (f ∘ t) := ⟨⟨El.map f, El.map_one f⟩, map_groupMul t f⟩
def gy (t : Fin n → B) : TriangularMonoid t →* Ot t := ⟨⟨El.y, rfl⟩, fun _ _ => rfl⟩
theorem one_of_dvd {R R' : Type} [Ring R] [Ring R'] (f : R →+* R') {x y} (d : x - 1 ∣ y - 1) (e : f x = 1) : f y = 1 := by simpa [e, sub_eq_zero] using _root_.map_dvd f d

theorem integral_charpoly [IsDomain B] [Algebra A B] {M : Mat n B} (h : IsIntegral A M) (i) : IsIntegral A (M.charpoly.coeff i) := by
  obtain ⟨k, _, _, f, inj⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (f : B →+* k), Function.Injective f :=
    ⟨AlgebraicClosure (FractionRing B), _, inferInstance, (algebraMap (FractionRing B) _).comp (algebraMap B _), (algebraMap (FractionRing B) _).injective.comp (IsFractionRing.injective B _)⟩
  let _ := (f.comp (algebraMap A B)).toAlgebra
  let g : B →ₐ[A] k := ⟨f, fun _ => rfl⟩
  refine (isIntegral_algHom_iff g inj).1 (show IsIntegral A (f _) from ?_)
  rw [← coeff_map, ← Matrix.charpoly_map]
  obtain ⟨q, m, e : aeval (M.map f) q = 0⟩ := h.map g.mapMatrix
  refine isIntegral_coeff_of_factors _ (by rw [Matrix.charpoly_monic]; exact isIntegral_one) (IsAlgClosed.splits _) (fun x r => ⟨q, m, ?_⟩) i
  have := spectrum.subset_polynomial_aeval (M.map f) (q.map (algebraMap A k)) ⟨x, Matrix.mem_spectrum_iff_isRoot_charpoly.2 r, rfl⟩
  rw [aeval_map_algebraMap, e, spectrum.zero_eq] at this
  exact (eval_map ..).symm.trans this

variable [IsCNL B] (hp : (p : B) ∈ maximalIdeal B)
theorem coeff_mem (t) {Z : Mat n B} (h : ∀ i k, Z i k ∈ maximalIdeal B) {i} (lt : i < n + 1) : (toMat t Z).charpoly.coeff i ∈ maximalIdeal B :=
  Ideal.pow_le_self (by simp; omega) (Matrix.coeff_charpoly_mem_ideal_pow (M := toMat t Z) (fun i k => Ideal.mul_mem_left _ _ (h i k)) i)
include hp

theorem exists_exp (t : Fin n → B) (k : ℕ) : ∃ a : ℕ, ∀ g : El n B, MatCongruent (maximalIdeal B) g.y 1 → (∀ j, g.e j ∈ maximalIdeal B) →
    groupMap t (Ideal.Quotient.mk (maximalIdeal B ^ k)) (TriangularMonoid.of t g) ^ p ^ a = 1 := by
  let f := Ideal.Quotient.mk (maximalIdeal B ^ k)
  refine (Pres.Nil.exists_pow_eq_one_of_residually_trivial (p := p) (𝔪 := (maximalIdeal B).map f) ⟨⟨k, by rw [← Ideal.map_pow, Ideal.map_quotient_self]⟩, map_natCast f p ▸ Ideal.mem_map_of_mem f hp⟩ (f ∘ t)).imp
    fun a h g x y => h (g.map f) ⟨?_, fun j => sub_mem (Ideal.mem_map_of_mem f (y j)) (zero_mem _)⟩
  exact cg_iff.1 (show MatCongruent _ (g.y.map f) 1 by simpa using x.map f Ideal.le_comap_map)

omit hp in
theorem near (z : ℤ_[p]) (a : ℕ) : ∀ᶠ x in nhds z, ∃ w, x = z + p ^ a • w := by
  filter_upwards [((IsFiniteZpModule.isClopen_dvd (p := p) a).2.preimage (continuous_sub_right z)).mem_nhds (x := z) (by simp)] with x ⟨w, e⟩
  exact ⟨w, by simp [← e]⟩

theorem exists_padic_power_addChar {u : B} (mu : u - 1 ∈ maximalIdeal B) : ∃ a : AddChar ℤ_[p] B, a 1 = u ∧ IsCont B a ∧ ∀ z w, z ∣ w → a z - 1 ∣ a w - 1 := by
  obtain ⟨φ⟩ := padicHom_nonempty hp
  let _ := φ.toAlgebra
  obtain ⟨a, a1, ma⟩ : ∃ a : AddChar ℤ_[p] B, a 1 = u ∧ ∀ z, a z - 1 ∈ maximalIdeal B := by
    obtain ⟨e, he⟩ : ∃ e : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] B, e .X = u - 1 := (exists_eval (σ := Unit) _ _ fun _ => mu).imp fun _ h => h ()
    refine ⟨⟨fun z => e (PowerSeries.binomialSeries _ z), by simp, by simp⟩, ?_, fun z => Ideal.mem_of_dvd _ ?_ mu⟩
    · simpa [he] using congrArg e (PowerSeries.binomialSeries_nat (R := ℤ_[p]) 1)
    · change _ ∣ e _ - 1
      rw [← he, ← map_one e, ← map_sub e]
      exact _root_.map_dvd e (PowerSeries.X_dvd_iff.2 (by simp))
  refine ⟨a, a1, isCont_self_iff.2 fun k z => (near z k).mono ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    rw [a.map_add_eq_mul, a.map_nsmul_eq_pow, ← mul_sub_one]
    exact Ideal.mul_mem_left _ _ (pow_near hp (ma w) k)
  rintro z _ ⟨w, rfl⟩
  refine Ideal.mem_span_singleton.1 (mem_of_mem_sup_pow fun k => ?_)
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (w.appr_spec k)
  rw [show z * w = w.appr k • z + p ^ k • (z * y) by simp only [nsmul_eq_mul]; push_cast; linear_combination z * e, a.map_add_eq_mul, a.map_nsmul_eq_pow, a.map_nsmul_eq_pow]
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton.2 (sub_one_dvd_pow_sub_one _ (w.appr k)), _, Ideal.mul_mem_left _ (a z ^ w.appr k) (pow_near hp (ma (z * y)) k), by ring⟩

theorem exists_root_padic_power_sub_one_eq_sum {χ : B[X]} (mo : χ.Monic) (dg : χ.natDegree = n + 1) (mem : ∀ i < n + 1, χ.coeff i ∈ maximalIdeal B) :
    ∃ a : AddChar ℤ_[p] (AdjoinRoot χ), a 1 = AdjoinRoot.mk χ (X + 1) ∧ (∀ z w, z ∣ w → a z - 1 ∣ a w - 1) ∧ ∀ u, IsUnit u → ∀ (N : ℕ) w, (N : ℤ_[p]) ∣ w →
      ∃ η : Fin (n + 1) → B, a w - 1 = ∑ i, η i • (a u - 1) ^ i.1 ∧ ∀ f : B →+* B', χ.map f ∣ (X + 1) ^ N - 1 → ∀ i, f (η i) = 0 := by
  have di : χ.IsDistinguishedAt (maximalIdeal B) := ⟨⟨fun h => mem _ (dg ▸ h)⟩, mo⟩
  have := mo.finite_adjoinRoot
  let ρ : AdjoinRoot χ →+* ResidueField B := AdjoinRoot.lift (residue B) 0 (by simpa using mem 0 n.succ_pos)
  have := ρ.domain_nontrivial
  have : IsLocalRing (AdjoinRoot χ) := .of_surjective' (S := AdjoinRoot χ) (di.algEquivQuotient.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _))
    (di.algEquivQuotient.symm.surjective.comp Ideal.Quotient.mk_surjective)
  have := isCNL_of_finite_of_isLocalRing (algebraMap B (AdjoinRoot χ)) (RingHom.finite_algebraMap.2 ‹_›)
  obtain ⟨a, a1, -, dv⟩ := exists_padic_power_addChar (p := p) (B := AdjoinRoot χ) (fun u => (u.map ρ).ne_zero (by rw [map_natCast, ← map_natCast (residue B)]; exact (residue_eq_zero_iff _).2 hp))
    (u := AdjoinRoot.mk χ (X + 1)) fun u => (u.map ρ).ne_zero (by simp [ρ])
  refine ⟨a, a1, dv, fun u hu N w d => ?_⟩
  have r : a 1 - 1 = AdjoinRoot.mk χ X := by simp [a1]
  have key {J : Ideal B} {q : B[X]} (h : ∀ i, q.coeff i ∈ J) {x} (d : AdjoinRoot.mk χ q ∣ x) : x ∈ J • (⊤ : Submodule B (AdjoinRoot χ)) := by
    rw [Ideal.smul_top_eq_map]
    exact (Ideal.map_map C (AdjoinRoot.mk χ)).le (Ideal.mem_of_dvd _ d (Ideal.mem_map_of_mem _ (Ideal.mem_map_C_iff.2 h)))
  have sp : Submodule.span B (.range fun i : Fin (n + 1) => (a u - 1) ^ i.1) = ⊤ := by
    refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun x _ => ?_)
    have (k) (le : k ≤ n + 1) : ∃ y ∈ Submodule.span B (.range fun i : Fin (n + 1) => (a u - 1) ^ i.1), (a u - 1) ^ k ∣ x - y := by
      induction k with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | succ k ih =>
        obtain ⟨y, m, c, e⟩ := ih (by omega)
        obtain ⟨c, rfl⟩ := AdjoinRoot.mk_surjective c
        refine ⟨y + c.coeff 0 • (a u - 1) ^ k, add_mem m (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, le⟩, rfl⟩)), ?_⟩
        rw [← sub_sub, e, Algebra.smul_def, mul_comm (algebraMap _ _ _), ← mul_sub, pow_succ]
        exact mul_dvd_mul_left _ ((dv u 1 hu.dvd).trans (by simpa [r] using _root_.map_dvd (AdjoinRoot.mk χ) (X_dvd_sub_C (p := c))))
    obtain ⟨y, m, d⟩ := this _ le_rfl
    refine Submodule.mem_sup.2 ⟨y, m, x - y, key (q := X ^ (n + 1) - χ) (fun i => ?_) (.trans ?_ d), by ring⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, Polynomial.map_sub, di.map_eq_X_pow, dg]; simp
    · simpa [r] using pow_dvd_pow_of_dvd (dv 1 u (one_dvd _)) (n + 1)
  have := key (J := ⨅ (f : B →+* B') (_ : χ.map f ∣ (X + 1) ^ N - 1), RingHom.ker f) (q := ((X + 1) ^ N - 1) %ₘ χ) (x := a w - 1) (fun i => by
    simp only [Ideal.mem_iInf, RingHom.mem_ker]
    intro f d
    rw [← coeff_map, map_modByMonic _ mo, (modByMonic_eq_zero_iff_dvd (mo.map f)).2 (by simpa), coeff_zero]) (by
    rw [← AdjoinRoot.modByMonicHom_mk mo, AdjoinRoot.mk_leftInverse mo, map_sub, map_one, map_pow, ← a1, ← a.map_nsmul_eq_pow]
    exact dv _ _ (by simpa))
  rw [← sp, Submodule.mem_ideal_smul_span_iff_exists_sum] at this
  obtain ⟨η, m, e⟩ := this
  exact ⟨η, e.symm.trans (η.sum_fintype _ (by simp)), fun f d i => Ideal.mem_iInf.1 (Ideal.mem_iInf.1 (m i) f) d⟩

variable (B') in
theorem exists_powers [IsDomain B] [IsCNL A] (ι : A →+* B) (t : Fin n → B) {Z : Mat n B} (mZ : ∀ i k, Z i k ∈ maximalIdeal B) (l : (toMat t Z).charpoly ∈ lifts ι) :
    ∃ y : AddChar ℤ_[p] (Ot t), y 1 = Ot.of t Z + 1 ∧ (∀ z w, z ∣ w → y z - 1 ∣ y w - 1) ∧ (∀ z, MatCongruent (maximalIdeal B) ((Ot.of t).symm (y z)) 1) ∧
      (∀ i k, IsCont B fun z => (Ot.of t).symm (y z) i k) ∧ (∀ z i, ι.IsIntegralElem ((Ot.mat t (y z - 1)).charpoly.coeff i)) ∧ ∀ u, IsUnit u → ∀ (N : ℕ) w, (N : ℤ_[p]) ∣ w →
      ∃ η : Fin (n + 1) → A, y w - 1 = ∑ i, ι (η i) • (y u - 1) ^ i.1 ∧ ∀ f : B →+* B', (toMat t Z).charpoly.map f ∣ (X + 1) ^ N - 1 → ∀ i, f (ι (η i)) = 0 := by
  obtain ⟨χ, e, dg, mo⟩ := lifts_and_natDegree_eq_and_monic l (Matrix.charpoly_monic _)
  obtain ⟨a, a1, dv, ch⟩ := exists_root_padic_power_sub_one_eq_sum (p := p) (B' := B') (n := n) (fun u => hp (by simpa using u.map ι)) mo (by simpa using dg)
    fun i lt u => coeff_mem t mZ lt (by rw [← e, coeff_map]; exact u.map ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : AdjoinRoot χ →+* Ot t, ∀ q, φ (AdjoinRoot.mk χ q) = aeval (Ot.of t Z) (q.map ι) :=
    ⟨Ideal.Quotient.lift (.span {χ}) ((aeval (Ot.of t Z)).toRingHom.comp (mapRingHom ι)) fun q m => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 m; simp [e, Ot.aeval_charpoly], fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : AddChar ℤ_[p] (Ot t), ∀ z, y z = φ (a z) := ⟨φ.toMonoidHom.compAddChar a, fun _ => rfl⟩
  have y1 : y 1 = Ot.of t Z + 1 := by rw [hy, a1, hφ]; simp
  replace dv (z w) (d : z ∣ w) : y z - 1 ∣ y w - 1 := by simpa [hy] using _root_.map_dvd φ (dv z w d)
  have res (z) : MatCongruent (maximalIdeal B) ((Ot.of t).symm (y z)) 1 := by
    let ρ := otMapRingHom (t := t) (Ideal.Quotient.mk (maximalIdeal B)) rfl
    refine (one_of_dvd ρ (dv 1 z (one_dvd _)) ?_).trans ρ.map_one.symm
    rw [y1, ← ρ.map_one]
    exact (cg_iff (I := maximalIdeal B) (x := Z + 1) (y := 1)).2 (by simpa using mZ)
  refine ⟨y, y1, dv, res, fun i k => isCont_self_iff.2 fun m z => ?_, fun z i => ?_, fun u hu N w d => (ch u hu N w d).imp fun η h => ⟨?_, fun f d => h.2 (f.comp ι) (by rwa [← map_map, e])⟩⟩
  · obtain ⟨b, h⟩ := exists_exp hp t m
    refine (near z b).mono fun x ⟨w, e⟩ => (cg_iff (x := (Ot.of t).symm (y x)) (y := (Ot.of t).symm (y z))).1 (show omap t (Ideal.Quotient.mk (maximalIdeal B ^ m)) (y x) = omap t _ (y z) from ?_) i k
    have : omap t (Ideal.Quotient.mk (maximalIdeal B ^ m)) (y w) ^ p ^ b = 1 := by
      have := congrArg (gy _) (h ⟨_, 0⟩ (res w) fun _ => zero_mem _)
      rw [map_pow] at this; exact this
    rw [e, y.map_add_eq_mul, y.map_nsmul_eq_pow, map_mul, map_pow, this, mul_one]
  · let _ := ι.toAlgebra
    refine integral_charpoly (A := A) ?_ i
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (a z - 1)
    rw [hy, ← φ.map_one, ← map_sub, ← hq, hφ, ← aeval_algHom_apply, Ot.mat_of, show aeval (toMat t Z) (q.map ι) = _ from aeval_map_algebraMap B _ q]
    have : IsIntegral A (toMat t Z) := ⟨χ, mo, (aeval_map_algebraMap B (toMat t Z) χ).symm.trans ((congrArg _ e).trans (Matrix.aeval_self_charpoly _))⟩
    exact .of_mem_of_fg _ this.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton _ _)
  · have (c : A) (x) : φ (c • x) = ι c • φ x := by rw [Algebra.smul_def, map_mul, show φ (algebraMap _ _ c) = _ from hφ (C c), map_C, aeval_C, Algebra.smul_def]
    simpa [hy, this] using congrArg φ h.1

end ArtinAllFields.EF.MC.TupleFiniteness.CyclicFiniteness
