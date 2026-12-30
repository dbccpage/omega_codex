import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerAdjustment.Lemmas

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem n0_main {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p (g + 2) 0 P F) (x : P) (hx : A.φ x ≠ 1)
    (h : ∀ y : F, ∃ r : ℕ, r ≠ 0 ∧ ∃ β : P →* P, A.MovesKernelCusps β 1 (· * y ^ r) ∧ (∀ q, A.φ (β q) = A.φ q) ∧ β x = x) : False := by
  classical
  obtain ⟨J, j1, j2, j3, j4⟩ := n0_int A
  obtain ⟨S, sa, sb, -⟩ := quotientRelation_QS_holds p _ _ P F A
  obtain ⟨O, L, l1, l2, l3, l4⟩ := x0_chr S A.hyp _ hx
  have hP : Pf O := ((finite_quotients_auxiliary_lemma_holds p F S.pro O.toSubgroup).2 O.isClosed).1
  obtain ⟨k, T, hT⟩ := finiteOrderExponent_OS_holds p g F S O
  choose a ha using fun i => A.onto (T.a i)
  choose b hb using fun i => A.onto (T.b i)
  have hr : A.φ (CuspidalExtension.rel a b Fin.elim0) = 1 := by
    refine (map_surface_rel A.φ.toMonoidHom ..).trans (Eq.trans ?_ ((map_surface_rel O.toSubgroup.subtype ..).symm.trans (congrArg Subtype.val T.one)))
    congr 1
    exacts [funext ha, funext hb, Subsingleton.elim _ _]
  have mk : ∀ m : F → ℤ_[p], Continuous m → (∀ s ∈ O, ∀ t ∈ O, m (s * t) = m s + m t) → ∃ e : O →ₜ* Multiplicative ℤ_[p], ∀ s, toAdd (e s) = m s := fun m m1 m2 =>
    ⟨⟨MonoidHom.mk' (fun s => ofAdd (m s)) fun s t => congrArg ofAdd (m2 _ s.2 _ t.2), continuous_ofAdd.comp (m1.comp continuous_subtype_val)⟩, fun _ => rfl⟩
  have : Finite (F ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have hM : J (CuspidalExtension.rel a b Fin.elim0) 1 ≠ 0 := by
    obtain ⟨l, e1, -⟩ := exists_padic_character_eq_on_generators surfaceGroupBasicProperties_holds S 1 0
    obtain ⟨r, r0, β, b1, b2, -⟩ := h (S.a 0)
    obtain ⟨m, m1, m2, -, m4⟩ := n0_core A J j1 j2 j3 β _ b1 b2 ⊤ 1 ⟨fun t => toAdd (l t), continuous_toAdd.comp l.continuous⟩ (fun t => toAdd (l t)) r
      (fun _ _ _ => rfl) (fun _ => rfl) (fun s _ t _ => by simp) (fun s _ t => by simp [add_comm]) (fun t => by simp [e1])
    let e : F →ₜ* Multiplicative ℤ_[p] := ⟨MonoidHom.mk' (fun s => ofAdd (m s)) fun s t => congrArg ofAdd (m2 _ trivial t), continuous_ofAdd.comp m1⟩
    have c1 : A.φ (A.c 1) = 1 := A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
    have c2 : CuspidalExtension.rel A.T.a A.T.b Fin.elim0 * A.c 1 = 1 := by
      rw [← A.T.one, relator_succ_cusps]
      congr 2
      exact Subsingleton.elim _ _
    have c3 : A.φ (CuspidalExtension.rel A.T.a A.T.b Fin.elim0) = 1 := by simpa [c1] using congrArg A.φ c2
    have c4 := j1 _ _ c3 c1 1
    have c5 : J 1 1 = 0 := by simpa using j1 1 1 (map_one _) (map_one _) 1
    rw [c2, c5, j4, ContinuousMap.one_apply, eq_comm, add_eq_zero_iff_eq_neg] at c4
    have e2 : S.om l e = r * -1 := by
      rw [← c4, ← m4 _ _ _ (fun _ => trivial) (fun _ => trivial) c3]
      simp only [CuspidalExtension.ProPSurfaceGroup.om, sa, sb]; rfl
    have e3 := m4 _ a b (fun _ => trivial) (fun _ => trivial) hr
    intro o
    simp only [ha, hb, o, mul_zero] at e3
    have e4 := e3.symm.trans (hT l e)
    rw [e2] at e4
    simp [r0, Subgroup.index_ne_zero_of_finite] at e4
  obtain ⟨e, he⟩ := exists_cupForm_eq_eval surfaceGroupBasicProperties_holds T ⟨_, l3⟩
  obtain ⟨z, hz⟩ : ∃ z, toAdd (e z) ≠ 0 := by
    by_contra! o
    obtain ⟨L', h'⟩ := mk L l1 l2
    exact l4 (by simpa [CuspidalExtension.ProPSurfaceGroup.om, o, h'] using (he L').symm)
  obtain ⟨E, E1, E2⟩ := n0_ext O (fun s => toAdd (e s)) (continuous_toAdd.comp e.continuous)
  obtain ⟨I, I1, I2⟩ := n0_ext O (fun _ => (1 : ℤ_[p])) continuous_const
  have Ea : ∀ s ∈ O, ∀ t ∈ O, E (s * t) = E s + E t := fun s hs t ht => by
    rw [E1 _ hs, E1 _ ht, E1 _ (O.mul_mem hs ht)]
    exact congrArg toAdd (map_mul e ⟨s, hs⟩ ⟨t, ht⟩)
  have cs : ∀ s ∈ O, ∀ t, I (s * t) = I t ∧ I (t * s) = I t ∧ E (s * t) = E t + E s * I t ∧ E (t * s) = E t + E s * I t := by
    intro s hs t
    by_cases ht : t ∈ O
    · rw [Ea _ hs _ ht, Ea _ ht _ hs, I1 _ ht, I1 _ (O.mul_mem hs ht), I1 _ (O.mul_mem ht hs)]
      simp [add_comm]
    · have h1 : s * t ∉ O := fun o => ht ((mul_mem_cancel_left hs).1 o)
      have h2 : t * s ∉ O := fun o => ht ((mul_mem_cancel_right hs).1 o)
      simp [I2 _ ht, I2 _ h1, I2 _ h2, E2 _ ht, E2 _ h1, E2 _ h2]
  have key : ∀ v : F, J (CuspidalExtension.rel a b Fin.elim0) (I.comp (ContinuousMap.mulRight v)) = 0 := by
    intro v
    obtain ⟨r, r0, β, b1, b2, b3⟩ := h (v * z * v⁻¹)
    have q : ∀ t : F, t * (v * z * v⁻¹) ^ r * v = t * v * (z ^ r : O) := fun t => by rw [conj_pow]; simp [mul_assoc]
    obtain ⟨m, m1, m2, m3, m4⟩ := n0_core A J j1 j2 j3 β _ b1 b2 O.toSubgroup (I.comp (ContinuousMap.mulRight v)) (E.comp (ContinuousMap.mulRight v)) E (E (z ^ r : O))
      (fun s hs t => (congrArg I (mul_assoc ..)).trans (cs s hs _).1) (fun t => (congrArg I (q t)).trans (cs _ (z ^ r).2 _).2.1) Ea
      (fun s hs t => (congrArg E (mul_assoc ..)).trans (cs s hs _).2.2.1) (fun t => (congrArg E (q t)).trans (cs _ (z ^ r).2 _).2.2.2)
    obtain ⟨m', h'⟩ := mk m m1 fun s hs t _ => m2 s hs t
    have e1 := m4 _ a b (fun i => ha i ▸ (T.a i).2) (fun i => hb i ▸ (T.b i).2) hr
    have e2 := he m'
    have E3 : ∀ s : O, E s = toAdd (e s) := fun s => E1 _ s.2
    simp only [CuspidalExtension.ProPSurfaceGroup.om, h', m3 x b3] at e2
    simp only [ha, hb, E3] at e1
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib] at e2
    have e3 := e1.symm.trans ((Finset.sum_congr rfl fun i _ => by ring).trans e2)
    simpa [r0, hz] using e3
  have := Fintype.ofFinite (F ⧸ O.toSubgroup)
  have e1 : (1 : C(F, ℤ_[p])) = ∑ c : F ⧸ O.toSubgroup, I.comp (ContinuousMap.mulRight c.out) := by
    ext1 t
    have q : ∀ c : F ⧸ O.toSubgroup, t * c.out ∈ O ↔ (t⁻¹ : F) = c := fun c => by
      rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, QuotientGroup.out_eq', inv_inv]; rfl
    rw [ContinuousMap.sum_apply]
    change 1 = ∑ c : F ⧸ O.toSubgroup, I (t * c.out)
    rw [Finset.sum_eq_single ((t⁻¹ : F) : F ⧸ O.toSubgroup) (fun c _ o => I2 _ fun o' => o ((q c).1 o').symm) fun o => absurd (Finset.mem_univ _) o]
    exact (I1 _ ((q _).2 rfl)).symm
  exact hM (by rw [e1, map_sum]; simp only [key, Finset.sum_const_zero])
theorem n0_grp (X : HyperbolicMarkedExtension p g n) (U : Up X) (x : U.P) (h : U.CentralizerMovesPointFiniteIndex x) (hx : U.A.φ x ≠ 1) (y : X.F) :
    ∃ r : ℕ, r ≠ 0 ∧ ∃ β : U.P →* U.P, (FilledGroupOfAddedCusp U.A X.hy).MovesKernelCusps β 1 (· * y ^ r) ∧ (∀ q, U.A.φ (β q) = U.A.φ q) ∧ β x = x := by
  obtain ⟨H, h0, h⟩ := h
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h0 y⁻¹
  obtain ⟨e, e1, e2⟩ := h _ hm
  obtain ⟨w, hw⟩ := (X.M.ex (U.A.f e)).1 ((U.A.base e).trans (by rw [e1]; exact Mx_proj_comp_j _ _))
  obtain ⟨c, -, c2, -⟩ := finiteOrderExponent_CZ_holds p g n X.F X.M.S _ X.hy hx
  obtain ⟨s, hs⟩ := (c2 _).1 (Commute.refl _)
  obtain ⟨t, rfl⟩ := (c2 w).1 (X.M.inj (by rw [map_mul, map_mul, hw, ← U.A.fj, ← map_mul, ← map_mul, e2.eq]))
  have s0 : toAdd s ≠ 0 := fun o => hx (hs.trans ((congrArg c o).trans (map_one c)))
  obtain ⟨d, d1, -⟩ := (padicPowersInProPGroups_holds p).2.2 U.P U.A.N.S.pro x
  obtain ⟨a, u, hu⟩ : ∃ (a : ℕ) (u : ℤ_[p]), ofAdd (toAdd s * u) = t ^ p ^ a := by
    refine ⟨(toAdd s).valuation, ((PadicInt.unitCoeff s0)⁻¹ : ℤ_[p]ˣ) * toAdd t, toAdd.injective ?_⟩
    rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [Units.mul_inv_eq_iff_eq_mul, mul_comm, Nat.cast_pow]
    exact PadicInt.unitCoeff_spec s0
  have d2 : U.A.φ (d (ofAdd u)) = c t ^ p ^ a := by
    rw [← map_pow, ← hu]
    exact map_ofAdd_eq_ofAdd_mul_of_map_one U.A.φ.toMonoidHom U.A.φ.continuous d c _ (by rw [d1]; exact hs) u
  obtain ⟨e', f1, f2, f3⟩ : ∃ e', U.A.N.π e' = X.M.j (y ^ (m * p ^ a))⁻¹ ∧ U.A.f e' = 1 ∧ Commute e' (U.A.N.j x) := by
    refine ⟨e ^ p ^ a * (U.A.N.j (d (ofAdd u)))⁻¹, ?_, ?_, (e2.pow_left _).mul_left (Commute.inv_left ?_)⟩
    · rw [map_mul, map_inv, Mx_proj_comp_j, map_pow, e1, ← inv_pow, pow_mul, inv_one, mul_one, ← map_pow]
    · rw [map_mul, map_inv, map_pow, U.A.fj, d2, ← hw, map_pow, mul_inv_cancel]
    · rw [← d1]
      exact ((Commute.all _ _).map d).map U.A.N.j
  have b2 : ∀ q, U.A.φ (KernelConj U.A.N e' q) = U.A.φ q := fun q => by rw [phi_kernelConj_eq_kernelConj_phi, f2, map_one]; rfl
  refine ⟨m * p ^ a, mul_ne_zero m0.ne' (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), (KernelConj U.A.N e').toMonoidHom,
    ⟨continuous_kernelConj_apply _ continuous_const continuous_id, fun q => ?_⟩, b2, U.A.N.inj ((j_kernelConj ..).trans f3.mul_inv_cancel)⟩
  obtain ⟨k, k1, k2, k3⟩ := U.A.pt (U.A.N.π e')
  obtain ⟨v, hv⟩ := (U.A.N.ex (e' * k⁻¹)).1 (by rw [map_mul, map_inv, k1, mul_inv_cancel])
  rw [MonoidHom.id_apply, f1] at k2 k3
  rw [Mx_proj_comp_j, X.χ.map_one, Units.val_one] at k3
  have v1 : U.A.φ v = y ^ (m * p ^ a) := X.M.inj (by rw [← U.A.fj, hv, map_mul, map_inv, f2, k2, one_mul, map_inv, inv_inv])
  refine ⟨KernelConj U.A.N e' q * v, (map_mul U.A.φ ..).trans (by rw [b2, v1]; rfl), U.A.N.inj ((j_kernelConj ..).trans ?_)⟩
  simp only [map_mul, map_inv, j_kernelConj, hv]
  change _ * (_ * U.A.N.j (U.A.N.S.c (Fin.last n) (ofAdd 1)) * _) * _ = _ * U.A.N.j (U.A.N.S.c (Fin.last n) (ofAdd 1)) * _
  conv_rhs => rw [← k3]
  group
theorem n0_holds : N0 := by
  intro p _ g X U x h
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by have := X.hy; omega⟩
  by_contra hx
  exact n0_main (FilledGroupOfAddedCusp U.A X.hy) x hx (n0_grp X U x h hx)
theorem n0_of (uf : MovingCuspBasicProperties) : N0 := (fun _ => n0_holds) uf
end ProPGrothendieck.MarkedExtensions₂
