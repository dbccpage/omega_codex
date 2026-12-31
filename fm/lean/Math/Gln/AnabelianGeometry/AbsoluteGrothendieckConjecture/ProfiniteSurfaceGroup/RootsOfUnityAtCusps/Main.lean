import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RootsOfUnityAtCusps.InertiaGenerators

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]

theorem nu_eq {n m : ℕ} (hm : 0 < m) {b : Fin n → Place k M} (hb : Function.Injective b) {γ : Fin n → (Ω ≃ₐ[M] Ω)}
    {ζ : Fin n → k} (hζ : ∀ c : Fin n, nu_A (b c) (γ c) m (ζ c)) {c c' : Fin n} (hc : c' ≠ c)
    (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod m)) (hχ : IsLocallyConstant χ)
    (h0 : ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), (∀ d : Fin n, b d ≠ V) → Ine V O δ → χ δ = 1)
    (h1 : ∀ d : Fin n, χ (γ d) = Multiplicative.ofAdd ((Pi.single c 1 - Pi.single c' 1 : Fin n → ZMod m) d)) :
    ζ c' = ζ c := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hε := (hζ c).1
  have hε0 := hε.ne_zero hm.ne'
  have hx : ζ c ^ m = 1 := hε.pow_eq_one
  obtain ⟨r, hr0, hr⟩ := exists_galois_eigenvector χ (hχ.isOpen_fiber 1)
    (fun a => algebraMap k M (ζ c ^ (Multiplicative.toAdd a).val))
    (fun a => (map_ne_zero_iff _ (algebraMap k M).injective).2 (pow_ne_zero _ hε0))
    (fun a d => by rw [toAdd_mul, ZMod.val_add, ← map_mul, ← pow_add, ← pow_eq_pow_mod _ hx])
  simp only [← IsScalarTower.algebraMap_apply k M Ω] at hr
  have hfix : ∀ δ : Ω ≃ₐ[M] Ω, δ (r ^ m) = r ^ m := fun δ => by
    rw [map_pow, hr δ, mul_pow, ← map_pow, ← pow_mul, pow_mul', hx, one_pow, map_one, one_mul]
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero] at hf; exact pow_ne_zero _ hr0 hf.symm
  have key : ∀ (V : Place k M) (δ : Ω ≃ₐ[M] Ω) (ξ : k), nu_A V δ m ξ →
      ζ c ^ (Multiplicative.toAdd (χ δ)).val = ξ ^ ord V f := fun V δ ξ h =>
    eq_of_algebraMap_mul_eq hr0 ((hr δ).symm.trans (h.2 f r hf0 hf.symm))
  have zero : ∀ (V : Place k M) (δ : Ω ≃ₐ[M] Ω) (ξ : k), nu_A V δ m ξ → χ δ = 1 → ((ord V f : ℤ) : ZMod m) = 0 :=
    fun V δ ξ h h' => by
      have h2 := key V δ ξ h
      rw [h', toAdd_one, ZMod.val_zero, pow_zero] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((h.1.zpow_eq_one_iff_dvd _).1 h2.symm)
  have h5 : ∀ V : Place k M, V ≠ b c → V ≠ b c' → ((ord V f : ℤ) : ZMod m) = 0 := fun V v1 v2 => by
    by_cases hV : ∃ d : Fin n, b d = V
    · obtain ⟨d, rfl⟩ := hV
      refine zero _ _ _ (hζ d) ?_
      have d1 : d ≠ c := fun e => v1 (by rw [e])
      have d2 : d ≠ c' := fun e => v2 (by rw [e])
      rw [h1]
      simp [d1, d2]
    · obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₂ (Ω := Ω) V.1
      obtain ⟨ν, ξ, n1, n2⟩ := nu_some hO hm
      exact zero _ _ _ n2 (h0 V O ν (fun d e => hV ⟨d, e⟩) n1)
  have h6 := (Int.castAddHom (ZMod m)).map_finsum (ord_finite (k := k) f)
  have h7 := deg_principal_divisor_eq_zero₂ (k := k) f
  rw [deg_eq_finsum] at h7
  simp only [principal_divisor_apply_eq_ord] at h7
  simp only [Int.coe_castAddHom] at h6
  rw [h7, Int.cast_zero, finsum_eq_sum_of_support_subset (s := {b c, b c'}) _ (fun V hV => by
    by_contra h8
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h8
    exact hV (h5 V h8.1 h8.2)), Finset.sum_pair fun e => hc (hb e).symm] at h6
  have pw : ∀ {ξ : k}, IsPrimitiveRoot ξ m → ∀ {u v : ℤ}, (ξ ^ u = ξ ^ v ↔ (u : ZMod m) = v) := fun {ξ} hξ u v => by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← hξ.zpow_eq_one_iff_dvd, zpow_sub₀ (hξ.ne_zero hm.ne'),
      div_eq_one_iff_eq (zpow_ne_zero _ (hξ.ne_zero hm.ne')), eq_comm]
  have k1 := key _ _ _ (hζ c)
  have k2 := key _ _ _ (hζ c')
  rw [h1, toAdd_ofAdd, ← zpow_natCast] at k1 k2
  rw [pw hε] at k1
  have k3 : ζ c ^ (-1 : ℤ) = ζ c' ^ (-1 : ℤ) := by
    refine ((pw hε).2 ?_).trans (k2.trans ((pw (hζ c').1).2 ?_))
    · simp [hc]
    · rw [← k1] at h6
      rw [eq_neg_of_add_eq_zero_right h6.symm]
      simp [hc.symm]
  simpa using k3.symm
end

theorem nu_main : Nu_Cut := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ g n α β x b S ρ h1 h3 hP hb hS hc hs hin hO
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  choose O hO1 hO2 using hO
  choose γ hγ1 hγ2 using fun c : Fin n => (hO2 c (x c)).2 (Malnormality.self_mem_procyclic _)
  have hA : ∀ (m : ℕ+) (c : Fin n), ∃ ζ : k, nu_A (b c) (γ c) m ζ := fun m c => by
    obtain ⟨P, _, _, t, t1, t2⟩ := nu_ord h1 h3 hP (m : ℕ) c
    refine nu_prim (hγ1 c) m.pos (t.comp ρ) (t1.comp_continuous hc) (by rw [MonoidHom.comp_apply, hγ2, t2])
      fun δ hδ => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hγ2]
    exact Malnormality.procyclic_le_of_isClosed₄ (W := (Subgroup.zpowers (t (x c))).comap t) (isOpen_compl_iff.1 (t1 ((Subgroup.zpowers (t (x c)) : Set P)ᶜ)))
      (Subgroup.mem_zpowers _) ((hO2 c _).1 ⟨δ, hδ, rfl⟩)
  choose ζ hζ using hA
  let c0 : Fin n := ⟨0, h1⟩
  have he : ∀ (m : ℕ+) (c : Fin n), ζ m c = ζ m c0 := fun m c => by
    classical
    by_cases hcc : c = c0
    · rw [hcc]
    obtain ⟨t, t1, t2⟩ := nu_char hP (m := m) (Pi.single c0 1 - Pi.single c 1) (by simp [Finset.sum_sub_distrib])
    refine nu_eq m.pos hb (hζ m) hcc (t.comp ρ) (t1.comp_continuous hc) (fun V O' δ hV hδ => ?_)
      fun d => by rw [MonoidHom.comp_apply, hγ2, t2]
    rw [MonoidHom.comp_apply, hin δ fun N _ _ hN => hN V O' δ (fun h => ?_) hδ, map_one]
    obtain ⟨d, hd⟩ := (hS V).1 h
    exact hV d hd
  have hu : ∀ (c : Fin n) (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t → γ c r = algebraMap k (AlgebraicClosure M) (ζ m c0) * r :=
    fun c t m r ht hr => by rw [(hζ m c).2 t r ht.1 hr, ord_unif _ ht, zpow_one, he]
  refine ⟨fun m => ζ m c0, ⟨fun m => (hζ m c0).1, fun m m' => ?_⟩, fun c => ⟨γ c, ⟨O c, hγ1 c, fun t m r ht hr => ?_⟩,
    by rw [hγ2]⟩⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_thm (b c0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) (m * m').pos
    have hr' : (r ^ (m' : ℕ)) ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t := by
      rw [← pow_mul, mul_comm, ← PNat.mul_coe, hr]
    refine eq_of_algebraMap_mul_eq (nu_ne m.pos ht.1 hr') ?_
    rw [← hu c0 t m _ ht hr', map_pow (γ c0), hu c0 t _ r ht hr, mul_pow, map_pow]
  · rw [hu c t m r ht hr, IsScalarTower.algebraMap_apply k M (AlgebraicClosure M)]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
