import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberTuples
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.ScalarExtension
open scoped TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.MC.Interpolation₂.PointDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Algebra.TensorProduct (productMap)
variable {p : ℕ} [Fact p.Prime] {σ V Λ L T A R B : Type} [CommRing V] [CommRing Λ] [CommRing L] [CommRing T] [CommRing A] [CommRing R] [CommRing B]

theorem eq_maximalIdeal_of_isPrime_of_mem_ne_zero [IsDomain V] [IsDiscreteValuationRing V] {P : Ideal V} [h : P.IsPrime] {a} (m : a ∈ P) (n : a ≠ 0) : P = maximalIdeal V :=
  eq_maximalIdeal (h.isMaximal fun e => n (e.le m))

theorem injective_of_dvr_of_natCast_ne_zero [IsDomain V] [IsDiscreteValuationRing V] [IsDomain T] (m : ¬ IsUnit (p : V)) (n : (p : T) ≠ 0) (f : V →+* T) : Injective f :=
  (injective_iff_map_eq_zero f).2 fun _ z => by_contra fun k => n ((map_natCast f p).symm.trans ((eq_maximalIdeal_of_isPrime_of_mem_ne_zero (h := RingHom.ker_isPrime f) z k).ge m))

theorem eq_zero [IsLocalRing T] [IsNoetherianRing T] {x : T} (h : ∀ n : ℕ, x ∈ maximalIdeal T ^ n) : x = 0 :=
  (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal T).ne_top).le (Ideal.mem_iInf.2 h)

theorem padicInt_ringHom_ext_of_mem_maximalIdeal₂ [IsLocalRing T] [IsNoetherianRing T] (m : (p : T) ∈ maximalIdeal T) (f g : ℤ_[p] →+* T) (x) : f x = g x :=
  sub_eq_zero.1 (eq_zero fun n => by
    obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
    rw [eq_add_of_sub_eq e]
    simpa [mul_sub] using Ideal.mul_mem_right (f y - g y) _ (Ideal.pow_mem_pow m n))

variable (p) in
theorem dvd_pow [IsLocalRing B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (f : B →+* T) {b} (m : b ∈ maximalIdeal B) : ∃ n, (p : T) ∣ f b ^ n := by
  obtain ⟨n, h⟩ := (radical_map_maximalIdeal (f := algebraMap ℤ_[p] B) Algebra.IsIntegral.isIntegral).ge m
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  exact ⟨n, by simpa using map_dvd f h⟩

theorem lift_domain {K : Type} [Field K] [IsAlgClosed K] [IsDomain R] (Φ : L →+* R) (int : Φ.IsIntegral) (i : Injective Φ) (F : L →+* K) (j : Injective F) :
    ∃ y : R →+* K, ∀ a, y (Φ a) = F a := by
  have := i.isDomain
  algebraize [Φ, F]
  have := (faithfulSMul_iff_algebraMap_injective L K).2 j
  have := (faithfulSMul_iff_algebraMap_injective L R).2 i
  have y : R →ₐ[L] K := IsAlgClosed.lift
  exact ⟨y.toRingHom, y.commutes⟩

theorem exists_finite [IsDomain T] {Φ : L →+* R} (fin : Φ.Finite) (F : L →+* T) (le : RingHom.ker Φ ≤ RingHom.ker F) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (u : T →+* O) (y : R →+* O), u.Finite ∧ Injective u ∧ ∀ a, y (Φ a) = u (F a) := by
  obtain ⟨K, _, _, j, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : T →+* K), Injective j :=
    ⟨AlgebraicClosure (FractionRing T), inferInstance, inferInstance, (algebraMap (FractionRing T) _).comp (algebraMap T _),
      (algebraMap (FractionRing T) _).injective.comp (IsFractionRing.injective T _)⟩
  rw [← RingHom.ker_comp_of_injective F inj] at le
  algebraize [Φ, F, j, j.comp F]
  obtain ⟨y⟩ : Nonempty (R →ₐ[L] K) := by
    have := RingHom.ker_isPrime (j.comp F)
    obtain ⟨P, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker (j.comp F)) (⊥ : Ideal R) le
    obtain ⟨y, h⟩ := lift_domain (Ideal.quotientMap P Φ le_rfl) (fin.to_isIntegral.quotient _) Ideal.quotientMap_injective
      (Ideal.Quotient.lift (P.comap Φ) (j.comp F) fun _ m => e.le m) (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
    exact ⟨y.comp (Ideal.Quotient.mk P), fun a => h (Ideal.Quotient.mk _ a)⟩
  let m := Algebra.TensorProduct.lift (Algebra.ofId T K) y fun _ _ => .all _ _
  exact ⟨m.range, inferInstance, inferInstance, algebraMap _ _, y.toRingHom.codRestrict m.range fun r => ⟨1 ⊗ₜ r, by simp [m]⟩,
    RingHom.finite_algebraMap.2 (.of_surjective m.rangeRestrict.toLinearMap m.rangeRestrict_surjective), fun _ _ e => inj (congrArg Subtype.val e),
    fun a => Subtype.ext (y.commutes a)⟩

theorem exists_cut [IsNoetherianRing L] [IsDomain R] {Φ : L →+* R} (fin : Φ.IsIntegral) {I} (le : I ≤ RingHom.ker Φ) {n : ℕ} (dR : ringKrullDim R = n)
    (dI : ringKrullDim (L ⧸ I) ≤ n) {r} (ne : r ≠ 0) : ∃ t, Φ t ≠ 0 ∧ r ∣ Φ t ∧ ∀ P : Ideal L, P.IsPrime → I ≤ P → t ∉ P → RingHom.ker Φ ≤ P := by
  have ex (P : I.minimalPrimes) : ∃ t, Φ t ≠ 0 ∧ (t ∉ P.1 → RingHom.ker Φ ≤ P) := by
    by_cases! l : ∃ t ∈ P.1, Φ t ≠ 0
    · exact l.imp fun _ h => ⟨h.2, absurd h.1⟩
    refine ⟨1, by simp, fun _ x z => by_contra fun k => ?_⟩
    have := P.2.1.1
    have := (ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor (T := RingHom.ker Φ) l) (Ideal.Quotient.factor_surjective _)
      (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 k)) (Ideal.Quotient.eq_zero_iff_mem.2 z)).trans
      ((dim_quot_anti (P.2.1.2.trans Ideal.le_radical)).trans dI)
    grw [← ringKrullDim_le_of_isIntegral Φ.kerLift (.tower_top (Ideal.Quotient.mk _) _ fin), dR] at this
    norm_cast at this; omega
  choose t t0 h using ex
  have := (I.finite_minimalPrimes_of_isNoetherianRing L).fintype
  algebraize [Φ]
  obtain ⟨s, m, s0⟩ := SetLike.exists_of_lt (Ideal.comap_lt_comap_of_integral_mem_sdiff (R := L) (bot_le (a := .span {r}))
    ⟨Ideal.mem_span_singleton_self r, ne⟩ (fin r))
  use s * ∏ P, t P
  rw [map_mul, map_prod]
  refine ⟨mul_ne_zero s0 (Finset.prod_ne_zero_iff.2 fun P _ => t0 P), (Ideal.mem_span_singleton.1 m).mul_right _, fun P _ l k => ?_⟩
  obtain ⟨Q, m, l⟩ := Ideal.exists_minimalPrimes_le l
  exact (h ⟨Q, m⟩ fun z => k (P.mul_mem_left _ (P.prod_mem (Finset.mem_univ _) (l z)))).trans l

variable [Algebra ℤ_[p] V]

open Polynomial in
theorem exists_emb [IsDomain B] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B] (flat : (p : B) ≠ 0) {q : B[X]} (hq : q.Monic) {w : V ⊗[ℤ_[p]] B} (ne : w ≠ 0) :
    ∃ Q : ℤ_[p][X], Q.Monic ∧ ∀ (O T : Type) [CommRing O] [IsDomain O] [Algebra ℤ_[p] O] [CommRing T] [IsDomain T] [Algebra ℤ_[p] T] (c : O →ₐ[ℤ_[p]] T)
      (g : V →ₐ[ℤ_[p]] T), (p : T) ≠ 0 → Injective c → Injective g → (Q.map (algebraMap _ O)).Splits →
      ∃ i : B →ₐ[ℤ_[p]] O, (q.map i.toRingHom).Splits ∧ productMap g (c.comp i) w ≠ 0 := by
  have := (faithfulSMul_iff_algebraMap_injective ℤ_[p] B).2 (injective_of_dvr_of_natCast_ne_zero PadicInt.p_nonunit flat _)
  obtain ⟨Q, m, sep⟩ := CoreGluing.MemberSystems.exists_poly ℤ_[p] B ℚ_[p]
  obtain ⟨Q', m', dv⟩ : ∃ Q : ℤ_[p][X], Q.Monic ∧ q ∣ Q.map (algebraMap _ B) := Exists.imp (fun Q h => ⟨h.1, by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_map_algebraMap]; exact h.2⟩) (isIntegral_trans (R := ℤ_[p]) _ (AdjoinRoot.isIntegral_root' hq))
  obtain ⟨s, gen⟩ := Algebra.FiniteType.out (R := ℤ_[p]) (A := B)
  have mm (a : B) := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a)
  have M := (m.mul m').mul (monic_prod_of_monic s _ fun a _ => mm a)
  refine ⟨_, M, fun O T _ _ _ _ _ _ c g p0 hc hg sp => ?_⟩
  replace sp {P} (h : P ∣ _) := sp.of_dvd (M.map _).ne_zero (Polynomial.map_dvd (algebraMap ℤ_[p] O) h)
  obtain ⟨μ, h⟩ := sep T (injective_of_dvr_of_natCast_ne_zero PadicInt.p_nonunit p0 _) (by simpa [Polynomial.map_map] using (sp ((dvd_mul_right Q _).mul_right _)).map c.toRingHom) _
    ((map_ne_zero_iff _ (Module.Flat.rTensor_preserves_injective_linearMap g.toLinearMap hg)).2 ne)
  obtain ⟨j, hj⟩ : ∃ j : B →ₐ[ℤ_[p]] T, ∀ b, j b = μ (1 ⊗ₜ b) := ⟨(μ.restrictScalars _).comp Algebra.TensorProduct.includeRight, fun _ => rfl⟩
  have le : ⊤ ≤ c.range.comap j := gen.ge.trans (Algebra.adjoin_le fun a m => by
    have : j a ∈ (((minpoly ℤ_[p] a).map (algebraMap _ O)).map c.toRingHom).roots :=
      (mem_roots (((mm a).map _).map _).ne_zero).2 (by simp [Polynomial.map_map])
    rw [(sp ((Finset.dvd_prod_of_mem _ m).mul_left _)).roots_map_of_injective hc] at this
    exact (Multiset.mem_map.1 this).imp fun _ => And.right)
  obtain ⟨i, rfl⟩ : ∃ i, c.comp i = j := ⟨(AlgEquiv.ofInjective c hc).symm.toAlgHom.comp (j.codRestrict _ fun _ => le trivial),
    AlgHom.ext fun b => congrArg Subtype.val ((AlgEquiv.ofInjective c hc).apply_symm_apply ⟨j b, le trivial⟩)⟩
  refine ⟨i, (sp ((dvd_mul_left Q' _).mul_right _)).of_dvd (m'.map _).ne_zero (by simpa [Polynomial.map_map] using Polynomial.map_dvd i.toRingHom dv),
    ne_of_eq_of_ne ?_ h⟩
  clear h ne
  induction w with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | tmul v b => rw [Algebra.TensorProduct.productMap_apply_tmul, hj, ← smul_eq_mul, ← map_smul]; simp [TensorProduct.smul_tmul']

variable [IsCNL Λ] [IsCNL L] [Algebra ℤ_[p] Λ] [Algebra ℤ_[p] L]

structure Big (κ : V →ₐ[ℤ_[p]] L) (ι : Λ →ₐ[ℤ_[p]] L) : Prop where
  loc : maximalIdeal Λ ≤ (maximalIdeal L).comap ι
  rad : ∀ P : Ideal L, P.IsPrime → maximalIdeal Λ ≤ P.comap ι → maximalIdeal L ≤ P
  lift : ∀ (T : Type) [CommRing T] [IsCNL T] (g : V →+* T) (h : Λ →+* T) [IsLocalHom h], ∃ F : L →+* T, (∀ v, F (κ v) = g v) ∧ ∀ x, F (ι x) = h x
  onto : ∀ J : Ideal Λ, Module.Finite ℤ_[p] (Λ ⧸ J) → ∀ t, ∃ w, t - productMap κ ι w ∈ J.map ι

scoped instance instIsCNLMvPowerSeriesOfFinite [IsCNL T] [Finite σ] : IsCNL (MvPowerSeries σ T) := {}
scoped instance instIsCNLPadicInt_artinConjecture : IsCNL ℤ_[p] := {}

open MvPowerSeries in
theorem mem_adjoin [IsCNL V] [Finite σ] [IsCNL T] [Algebra V T] (pV : (p : V) ∈ maximalIdeal V) (pT : ¬ IsUnit (p : T)) (π : MvPowerSeries σ V →ₐ[V] T)
    (int : ∀ i, IsIntegral V (π (X i))) (nil : ∀ i, ∃ n, (p : T) ∣ π (X i) ^ n) (su : Surjective π) (t) : t ∈ Algebra.adjoin V (.range fun i => π (X i)) := by
  have e : (Ideal.span {(p : V)}).map (algebraMap V T) = .span {(p : T)} := by simp [Ideal.map_span]
  have := isAdicComplete_of_le (M := V) ((Ideal.span_singleton_le_iff_mem _).2 pV) (Submodule.fg_span_singleton _)
  have : IsHausdorff (.span {(p : V)}) T := (IsHausdorff.map_algebraMap_iff (S := T)).1 (.of_isLocalRing _ _ (by simpa [e]))
  refine (eq_top_of_complete (.span {(p : V)}) (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 int))
    (Submodule.eq_top_iff'.2 (su.forall.2 fun t => ?_))).ge (x := t) trivial
  obtain ⟨n, le⟩ := (Ideal.span {(p : T)}).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  obtain ⟨g, h⟩ := exists_poly_near (T := T) t n
  rw [Ideal.smul_top_eq_map, e]
  refine Submodule.mem_sup.2 ⟨π g, ?_, _, le (h π _ fun i => (nil i).imp fun _ => Ideal.mem_span_singleton.2), add_sub_cancel ..⟩
  clear h
  rw [Subalgebra.mem_toSubmodule]
  induction g using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C, c_eq_algebraMap, π.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add _ _ a b => rw [MvPolynomial.coe_add, map_add]; exact add_mem a b
  | mul_X _ i a => rw [MvPolynomial.coe_mul, map_mul, MvPolynomial.coe_X]; exact mul_mem a (Algebra.subset_adjoin ⟨i, rfl⟩)

open MvPowerSeries in
variable (σ) in
set_option maxHeartbeats 400000 in
theorem exists_big [IsCNL V] [IsDomain V] [IsDiscreteValuationRing V] [Finite σ] (pV : (p : V) ∈ maximalIdeal V) (p0 : (p : V) ≠ 0) :
    ∃ (κ : V →ₐ[ℤ_[p]] MvPowerSeries σ V) (ι : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries σ V), Big κ ι := by
  obtain ⟨κ, hκ⟩ : ∃ κ : V →ₐ[ℤ_[p]] MvPowerSeries σ V, ∀ v, κ v = algebraMap _ _ v := ⟨IsScalarTower.toAlgHom _ _ _, fun _ => rfl⟩
  obtain ⟨ι, hX, h0⟩ : ∃ ι : MvPowerSeries σ ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries σ V, (∀ i, ι (X i) = X i) ∧ ∀ f, constantCoeff (ι f) = algebraMap _ V (constantCoeff f) :=
    ⟨mapAlgHom (Algebra.ofId _ V), fun i => map_X (algebraMap ℤ_[p] V) i, fun _ => rfl⟩
  have mX (i) : X i ∈ maximalIdeal (MvPowerSeries σ ℤ_[p]) := fun u => by simpa using u.map constantCoeff
  have mp : (p : MvPowerSeries σ ℤ_[p]) ∈ maximalIdeal _ := fun u => PadicInt.p_nonunit (by simpa only [map_natCast] using u.map constantCoeff)
  refine ⟨κ, ι, fun f m u => ?_, fun P _ l f m => ?_, fun T _ _ g h _ => ?_, fun J _ t => ?_⟩
  · obtain ⟨n, d⟩ := dvd_pow p (algebraMap ℤ_[p] V) (b := constantCoeff f) (mt isUnit_iff_constantCoeff.2 m)
    exact pV (isUnit_of_dvd_unit d ((h0 f ▸ u.map constantCoeff).pow n))
  · have := (eq_maximalIdeal_of_isPrime_of_mem_ne_zero (P := P.comap C) (by simpa only [Ideal.mem_comap, map_natCast] using l mp) p0).ge (x := constantCoeff f) (mt isUnit_iff_constantCoeff.2 m)
    have le : RingHom.ker (constantCoeff (σ := σ) (R := V)) ≤ P := by
      rw [ker_constantCoeff, span_range_le]
      intro i; rw [← hX]; exact Ideal.mem_comap.1 (l (mX i))
    rw [Ideal.mem_comap] at this
    exact (P.sub_mem_iff_left this).1 (le (by simp))
  · let := g.toAlgebra
    obtain ⟨F, hF⟩ := exists_eval (R := V) _ _ fun i => map_nonunit h _ (mX i)
    refine ⟨F, fun v => by rw [hκ]; exact F.commutes v, fun x => sub_eq_zero.1 (eq_zero fun n => ?_)⟩
    obtain ⟨P, k⟩ := exists_poly_near (T := T) x n
    have e : (F.toRingHom.comp ι.toRingHom).comp MvPolynomial.coeToMvPowerSeries.ringHom = h.comp MvPolynomial.coeToMvPowerSeries.ringHom :=
      MvPolynomial.ringHom_ext' (RingHom.ext (padicInt_ringHom_ext_of_mem_maximalIdeal₂ (by simpa only [map_natCast] using map_nonunit h _ mp) _ _)) (by simp [hX, hF])
    have := sub_mem (k (F.toRingHom.comp ι.toRingHom) (maximalIdeal T) fun i => by
      change F (ι _) ∈ _; rw [hX, hF]; exact map_nonunit h _ (mX i)) (k h _ fun i => map_nonunit h _ (mX i))
    rwa [show F.toRingHom.comp ι.toRingHom P = h P from RingHom.congr_fun e P, sub_sub_sub_cancel_right] at this
  obtain ⟨T, _, _, _, _, π, su, ker⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra V T) (_ : Algebra ℤ_[p] T) (_ : IsScalarTower ℤ_[p] V T)
      (π : MvPowerSeries σ V →ₐ[V] T), Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ J.map ι :=
    ⟨_ ⧸ J.map ι, inferInstance, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ V _, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  simp only [← ker, map_sub, sub_eq_zero]
  obtain _ | _ := subsingleton_or_nontrivial T
  · exact ⟨0, Subsingleton.elim ..⟩
  obtain ⟨β, hβ⟩ : ∃ β : _ ⧸ J →ₐ[ℤ_[p]] T, ∀ i, β (Ideal.Quotient.mk J (X i)) = π (X i) :=
    ⟨Ideal.Quotient.liftₐ J ((π.restrictScalars _).comp ι) fun a m => (ker _).2 (Ideal.mem_map_of_mem ι m), fun i => congrArg π (hX i)⟩
  have := β.toRingHom.domain_nontrivial
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := J))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))
  have := isCNL_of_surjective_of_nontrivial π.toRingHom su
  have := mem_adjoin pV (fun u => pV (by simpa only [map_natCast] using ((IsLocalHom.of_surjective π.toRingHom su).1 p (by rwa [map_natCast])).map constantCoeff)) π
    (fun i => hβ i ▸ ((Algebra.IsIntegral.isIntegral (R := ℤ_[p]) _).map β).tower_top)
    (fun i => hβ i ▸ dvd_pow p β.toRingHom (map_nonunit (Ideal.Quotient.mk J) _ (mX i))) su (π t)
  generalize π t = x at this
  induction this using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨1 ⊗ₜ X i, by simp [hX]⟩
  | algebraMap v => exact ⟨v ⊗ₜ 1, by simp [hκ]⟩
  | add _ _ _ _ h k => obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a + b, by simp only [map_add]⟩
  | mul _ _ _ _ h k => obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a * b, by simp only [map_mul]⟩

variable {κ : V →ₐ[ℤ_[p]] L} {ι : Λ →ₐ[ℤ_[p]] L} {I : Type} {O₀ : I → Type} [∀ a, CommRing (O₀ a)] [∀ a, Algebra ℤ_[p] (O₀ a)] [∀ a, Module.Finite ℤ_[p] (O₀ a)]

theorem finite_ker {Z A B : Type} [CommRing Z] [CommRing A] [CommRing B] [IsNoetherianRing Z] [Algebra Z A] [Algebra Z B] [Module.Finite Z B] (f : A →ₐ[Z] B) :
    Module.Finite Z (A ⧸ RingHom.ker f) := Module.Finite.of_injective (Ideal.kerLiftAlg f).toLinearMap (Ideal.kerLiftAlg_injective f)

theorem mem_ker {Z V A B : Type} [CommRing Z] [CommRing V] [CommRing A] [CommRing B] [Algebra Z V] [Algebra Z A] [Algebra Z B] [Module.Flat Z V] (f : A →ₐ[Z] B)
    (w) (h : f.toLinearMap.lTensor V w = 0) : w ∈ (RingHom.ker f).map (Algebra.TensorProduct.includeRight : A →ₐ[Z] V ⊗[Z] A) := by
  obtain ⟨y, e⟩ := (Module.Flat.lTensor_exact V (LinearMap.exact_subtype_ker_map f.toLinearMap) w).1 h
  rw [← e]; clear e
  induction y with
  | zero => simp
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | tmul c y => simpa using Ideal.mul_mem_left _ (c ⊗ₜ 1) (Ideal.mem_map_of_mem (I := RingHom.ker f) (Algebra.TensorProduct.includeRight : A →ₐ[Z] V ⊗[Z] A) y.2)

theorem Big.sep [Fintype I] [Module.Flat ℤ_[p] V] (h : Big κ ι) (z : ∀ a, Λ →ₐ[ℤ_[p]] O₀ a) {t} (n : t ∉ (⨅ a, RingHom.ker (z a)).map ι) :
    ∃ a w, t - productMap κ ι w ∈ (RingHom.ker (z a)).map ι ∧ (z a).toLinearMap.lTensor V w ≠ 0 := by
  classical
  obtain ⟨Z, e⟩ : ∃ Z : Λ →ₐ[ℤ_[p]] ∀ a, O₀ a, ⨅ a, RingHom.ker (z a) = RingHom.ker Z := ⟨Pi.algHom _ _ z, by ext; simp [funext_iff]⟩
  obtain ⟨w, m⟩ := h.onto (RingHom.ker Z) (finite_ker Z) t
  rw [← e] at m
  by_contra! k
  have all (s : Finset I) : w ∈ (s.inf fun a => RingHom.ker (z a)).map (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ_[p]] V ⊗[ℤ_[p]] Λ) := by
    induction s using Finset.induction with
    | empty => simp [Ideal.map_top]
    | insert a s _ ih =>
      rw [Finset.inf_insert]
      apply CoreGluing.MemberSystems.inf_le
      exact Ideal.mem_inf.2 ⟨mem_ker (z a) w (k a w (Ideal.map_mono (f := ι) (iInf_le (fun a => RingHom.ker (z a)) a) m)), ih⟩
  have := Ideal.mem_map_of_mem (productMap κ ι) (all .univ)
  rw [Ideal.map_mapₐ, Algebra.TensorProduct.productMap_right, Finset.inf_univ_eq_iInf] at this
  exact n ((Submodule.sub_mem_iff_left _ this).1 m)

variable [IsCNL A] [Algebra ℤ_[p] A]

variable (p) in
theorem exists_onto (res : ∀ x : A, ∃ c : ℤ, x - c ∈ maximalIdeal A) : ∃ (n : ℕ) (α : MvPowerSeries (Fin n) ℤ_[p] →ₐ[ℤ_[p]] A), Surjective α := by
  obtain ⟨n, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal A))
  obtain ⟨α, h⟩ := exists_eval (R := ℤ_[p]) _ x (span_range_le.1 e.le)
  replace e : (Ideal.span (.range MvPowerSeries.X)).map α.toRingHom = maximalIdeal A := by rw [map_span_range, ← e, ← funext h]; rfl
  exact ⟨n, α, surjective_of_mk_map_comp_surjective (I := .span (.range MvPowerSeries.X)) (f := α.toRingHom) (haus := e ▸ inferInstance)
    (Ideal.Quotient.mk_surjective.forall.2 fun x => (res x).elim fun c m => ⟨c, (Ideal.Quotient.eq.2 (by rwa [e, map_intCast])).symm⟩)⟩

theorem Big.point [Module.Flat ℤ_[p] V] (h : Big κ ι) {α : Λ →ₐ[ℤ_[p]] A} (su : Surjective α) [IsCNL R] [IsDomain R] (o : V →+* R) (φ : A →+* R) [IsLocalHom φ]
    (z : ∀ a, A →ₐ[ℤ_[p]] O₀ a) [∀ a, IsLocalHom (z a)] (res : ∀ r, ∃ c, r - o c ∈ maximalIdeal R) (rad : ((maximalIdeal A).map φ).radical = maximalIdeal R)
    (dim : ringKrullDim R = ringKrullDim A) (dense : ∀ x ≠ 0, ∃ a, z a x ≠ 0) {r : R} (ne : r ≠ 0) :
    ∃ a, ∃ w ≠ (0 : V ⊗[ℤ_[p]] O₀ a), ∀ (T : Type) [CommRing T] [IsCNL T] [IsDomain T] [Algebra ℤ_[p] T] (g : V →ₐ[ℤ_[p]] T) (j : O₀ a →ₐ[ℤ_[p]] T),
      IsLocalHom j.toRingHom → productMap g j w ≠ 0 → ∃ (O : Type) (_ : CommRing O) (_ : IsCNL O) (_ : IsDomain O) (u : T →+* O) (y : R →+* O),
        IsLocalHom u ∧ IsLocalHom y ∧ Injective u ∧ y r ≠ 0 ∧ (∀ x, y (φ x) = u (j (z a x))) ∧ ∀ c, y (o c) = u (g c) := by
  classical
  have := IsLocalHom.of_surjective α.toRingHom su
  obtain ⟨Φ, Φκ, (Φι : ∀ x, _ = φ (α x))⟩ := h.lift R o (φ.comp α.toRingHom)
  have fin : Φ.Finite := finite_of_radical (maximalIdeal L) Φ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.2
      (h.rad _ inferInstance fun x m => by simp only [Ideal.mem_comap, Φι]; exact map_nonunit (φ.comp α.toRingHom) x m)))
    (rad.ge.trans (Ideal.radical_mono (Ideal.map_le_iff_le_comap.2 (su.forall.2 fun x m => by
      rw [Ideal.mem_comap, ← Φι]; exact Ideal.mem_map_of_mem _ (h.loc fun u => m (u.map α)))))))
    (residue_surjective.forall.2 fun x => (res x).elim fun c m => ⟨κ c, (Ideal.Quotient.eq.2 (by rwa [Φκ])).symm⟩)
  obtain ⟨n, x, d, mem, sop⟩ := exists_system_of_parameters (le_maximalIdeal (RingHom.ker_ne_top α))
  obtain ⟨t, t0, rt, cut⟩ := exists_cut fin.to_isIntegral (I := (RingHom.ker α).map ι) (Ideal.map_le_iff_le_comap.2 fun x (m : α x = 0) => by simp [Φι, m])
    (dim.trans ((Ideal.quotientKerAlgEquivOfSurjective su).toRingEquiv.ringKrullDim.symm.trans d)) (by
      refine (dim_quot_le_card (y := fun i => ι (x i)) (fun i => h.loc (mem i)) ?_).trans (by simp)
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨l, _⟩ => h.rad P ‹_› (sop.trans ((Ideal.IsPrime.radical_le_iff inferInstance).2 ?_))
      simpa only [sup_le_iff, span_range_le, Ideal.map_le_iff_le_comap, Ideal.mem_comap] using l) ne
  obtain ⟨e, he⟩ := not_forall.1 (mt eq_zero t0)
  obtain ⟨s, hs⟩ := chevalley (fun s : Finset I => s.inf fun a => RingHom.ker (z a)) (Antitone.directed_ge fun _ _ => Finset.inf_mono)
    (bot_unique fun x m => by_contra fun n => (dense x n).elim fun a n => n (by simpa using Ideal.mem_iInf.1 m {a})) e
  obtain ⟨⟨a, _⟩, w, m, w0⟩ := h.sep (fun a : s => (z a).comp α) (t := t) fun m => he (Ideal.map_le_of_le_comap (K := (maximalIdeal R ^ e).comap Φ) (fun x m => by
    simp only [Ideal.mem_comap, Φι]
    exact (Ideal.map_pow φ _ e).trans_le (Ideal.pow_right_mono (Ideal.le_radical.trans rad.le) e) (Ideal.mem_map_of_mem φ (hs (by simpa using m)))) m)
  refine ⟨a, _, w0, fun T _ _ _ _ g j _ k => ?_⟩
  have : IsLocalHom (z a).toRingHom := ⟨fun _ => .of_map (z a) _⟩
  obtain ⟨F, (Fκ : ∀ v, _ = g v), (Fι : ∀ x, _ = j (z a (α x)))⟩ := h.lift T g ((j.toRingHom.comp (z a).toRingHom).comp α.toRingHom)
  have Ft : F t ≠ 0 := by
    rw [(RingHom.sub_mem_ker_iff F).1 (Ideal.map_le_of_le_comap (fun x (m : z a (α x) = 0) => by simp [Fι, m]) m)]
    refine ne_of_eq_of_ne ?_ k
    clear k w0 m
    induction w with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | tmul v b => simp [Fκ, Fι]
  obtain ⟨O, _, _, u, y, fu, inj, E⟩ := exists_finite fin F (cut _ (RingHom.ker_isPrime F) (Ideal.map_le_of_le_comap fun x (m : α x = 0) => by simp [Fι, m]) Ft)
  have c := isCNL_of_finite_of_isDomain u fu
  have l := fu.to_isIntegral.isLocalHom inj
  have E' : ∀ x, y (φ x) = u (j (z a x)) := su.forall.2 fun x => by rw [← Φι, E, Fι]
  refine ⟨O, _, c, ‹_›, u, y, l, ((local_hom_TFAE y).out 1 4).2 (rad.ge.trans ((Ideal.IsPrime.radical_le_iff inferInstance).2
    (Ideal.map_le_of_le_comap fun x m => ?_)) : _ ≤ (maximalIdeal O).comap y), inj,
    ne_zero_of_dvd_ne_zero (by rwa [E, map_ne_zero_iff u inj]) (map_dvd y rt), E', fun c => by rw [← Φκ, E, Fκ]⟩
  simp only [Ideal.mem_comap, E']
  exact map_nonunit (u.comp (j.toRingHom.comp (z a).toRingHom)) x m

end ArtinAllFields.EF.MC.Interpolation₂.PointDensity
