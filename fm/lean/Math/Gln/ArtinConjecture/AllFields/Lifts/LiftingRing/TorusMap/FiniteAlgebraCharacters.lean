import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p : ℕ} [hp : Fact p.Prime] (A : Type) {R Γ : Type} [CommRing A] [IsCNL A] [ResFin p A] [CommRing R] [Algebra A R]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
attribute [local instance] Ideal.Quotient.field

theorem char_one {k : Type} [Field k] [Finite k] (z : (p : k) = 0) (χ : Γ →* k) (g) : χ g = 1 := by
  have := (CharP.charP_iff_prime_eq_zero hp.out).2 z
  have := Fintype.ofFinite k
  obtain ⟨n, q, s, e, K⟩ := IsFiniteZpModule.exists_torus (p := p) Γ
  obtain ⟨a, h⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) (show IsOfFinOrder (g / s (q g)) by simp [K, e])
  have o : χ (g / s (q g)) = 1 := iterateFrobenius_inj k p a (by rw [iterateFrobenius_def, ← map_pow, h, map_one, map_one])
  have u : IsUnit ((Fintype.card k - 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 <| PadicInt.norm_natCast_eq_one_iff.2 <| hp.out.coprime_iff_not_dvd.2 <| by
    rw [← CharP.cast_eq_zero_iff k p, Nat.cast_sub Fintype.card_pos]; simp
  obtain ⟨c, u⟩ := u.exists_right_inv
  have d : q g = .ofAdd (c • (q g).toAdd) ^ (Fintype.card k - 1) := by rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, u, one_smul]; rfl
  rw [← div_mul_cancel g (s (q g)), map_mul, o, one_mul, d, map_pow, map_pow]
  exact FiniteField.pow_card_sub_one_eq_one _ ((Group.isUnit _).map χ).ne_zero

variable (p) in
include A in
theorem finite_res [Module.Finite A R] (P : Ideal R) [P.IsMaximal] : Finite (R ⧸ P) ∧ (p : R) ∈ P := by
  have e : P.comap (algebraMap A R) = maximalIdeal A := eq_maximalIdeal (P.isMaximal_under_of_isIntegral_of_isMaximal (R := A))
  have : Finite (A ⧸ P.under A) := by have := ResFin.finite p A; rwa [ringJacobson_eq_maximalIdeal, ← e] at this
  exact ⟨Module.finite_of_finite (A ⧸ P.under A), by simpa using e.ge (ResFin.p_mem p A)⟩

theorem adjoin_fg {s : Set R} {M : Submodule A R} (h : M.FG) (l : ∀ x ∈ s, x ∈ M ∧ IsIntegral A x) : (Algebra.adjoin A s).toSubmodule.FG := by
  obtain ⟨u, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1 (h.of_le (Submodule.span_le.2 fun x m => (l x m).1))
  rw [← Algebra.adjoin_span, e, Algebra.adjoin_span]
  exact fg_adjoin_of_finite u.finite_toSet fun x m => (l x (le m)).2

theorem adjoin_range {M : Type} [Monoid M] (f : M →* R) : (Algebra.adjoin A (.range f)).toSubmodule = .span A (.range f) := by
  rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem eq_of_chr_eq_of_sub_mem {x y : Pt ℤ_[p] Γ R} (J : Ideal R) [IsHausdorff J R] (z : (p : R) ∈ J) (h : ∀ μ, x μ - y μ ∈ J) (e : x.chr = y.chr) : x = y := by
  have key (B : Type) [CommRing B] (j : R →+* B) (m : ℕ) (N : J.map j ^ m = ⊥) : j.comp x = j.comp y := by
    have nil : (p : B) ^ m = 0 := by simpa using N.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem j z) m)
    refine (PEtale.iwasawa (p := p) (A := ℤ_[p]) Γ _ _ (Ideal.Quotient.mk (J.map j)) Ideal.Quotient.mk_surjective ⟨m, by rwa [Ideal.mk_ker]⟩ ⟨m, nil⟩
      ((j.comp y).comp _) ((Ideal.Quotient.mk _).comp (j.comp y)) (RingHom.comp_assoc ..)).unique
      ⟨?_, RingHom.ext fun μ => Ideal.Quotient.eq.2 (by simpa using Ideal.mem_map_of_mem j (h μ))⟩ ⟨rfl, rfl⟩
    have u (f g : ℤ_[p] →+* B) : f = g := RingHom.ext fun a => by
      obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec m)
      rw [sub_eq_iff_eq_add.1 e]; simp [nil]
    exact MonoidAlgebra.ringHom_ext' (u _ _) (MonoidHom.ext fun g => by simp [← Pt.coe_chr, e])
  exact DFunLike.ext' (IsHausdorff.funext' J fun m => RingHom.congr_fun (key _ (Ideal.Quotient.mk (J ^ m)) m (by rw [← Ideal.map_pow, Ideal.map_quotient_self])))

theorem ext_fin {x y : Pt ℤ_[p] Γ R} (a : (Submodule.span A (.range x)).FG) (b : (Submodule.span A (.range y)).FG) (e : x.chr = y.chr) : x = y := by
  have key (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] (x y : Pt ℤ_[p] Γ B) (e : x.chr = y.chr) : x = y := by
    have := IsNoetherianRing.of_finite A B
    have := IsHausdorff.of_le_jacobson (⊥ : Ideal B).jacobson B le_rfl
    refine eq_of_chr_eq_of_sub_mem (⊥ : Ideal B).jacobson (Ideal.mem_sInf.2 fun P ⟨_, _⟩ => (finite_res p A P).2) (fun μ => Ideal.mem_sInf.2 fun P ⟨_, _⟩ => ?_) e
    obtain ⟨_, m⟩ := finite_res p A P
    have : ResFin p (B ⧸ P) := ⟨Quotient.finite _, fun u => u.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 m)⟩
    obtain ⟨c, -, m⟩ := PadicInt.exists_mem_range (Iwasawa.aug ℤ_[p] Γ μ)
    have k (x : Pt ℤ_[p] Γ B) : x (μ - c) ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 <| by_contra fun ne => m <| by
      simpa only [map_sub, map_natCast] using ((isLocalHom_of_resFin p ((Ideal.Quotient.mk P).comp x)).1 (μ - c) (Ne.isUnit ne)).map (Iwasawa.aug ℤ_[p] Γ)
    simpa using P.sub_mem (k x) (k y)
  obtain ⟨B, _, l, l'⟩ : ∃ B : Subalgebra A R, Module.Finite A B ∧ (∀ μ, x μ ∈ B) ∧ ∀ μ, y μ ∈ B := by
    have : Module.Finite A (Algebra.adjoin A (.range x)) := Module.Finite.iff_fg.2 ((congrArg Submodule.FG (adjoin_range A x.toMonoidHom)).mpr a)
    have : Module.Finite A (Algebra.adjoin A (.range y)) := Module.Finite.iff_fg.2 ((congrArg Submodule.FG (adjoin_range A y.toMonoidHom)).mpr b)
    exact ⟨Algebra.adjoin A (.range x) ⊔ Algebra.adjoin A (.range y), Subalgebra.finite_sup _ _,
      fun μ => Algebra.mem_sup_left (Algebra.subset_adjoin ⟨μ, rfl⟩), fun μ => Algebra.mem_sup_right (Algebra.subset_adjoin ⟨μ, rfl⟩)⟩
  exact congrArg B.val.toRingHom.comp (key B (x.codRestrict B l) (y.codRestrict B l') (MonoidHom.ext fun g =>
    Units.ext (Subtype.ext (congrArg Units.val (DFunLike.congr_fun e g)))))

theorem exists_fin (δ : Γ →* Rˣ) (B : Subalgebra A R) (h : B.toSubmodule.FG) (m : ∀ g, (δ g).1 ∈ B) :
    ∃ x : Pt ℤ_[p] Γ R, x.chr = δ ∧ (Submodule.span A (.range x)).FG := by
  have key (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] (δ : Γ →* Bˣ) : Pt.Small p δ := by
    have := IsNoetherianRing.of_finite A B
    have : IsAdicComplete (maximalIdeal A) B := isAdicComplete_of_finite ..
    have : IsAdicComplete ((maximalIdeal A).map (algebraMap A B)) B := (IsAdicComplete.map_algebraMap_iff _ _).2 this
    have k x (h : ∀ P : Ideal B, P.IsMaximal → x ∈ P) : x ∈ ((maximalIdeal A).map (algebraMap A B)).radical := by
      rw [Ideal.radical_eq_sInf]
      exact Ideal.mem_sInf.2 fun P ⟨l, _⟩ => h P (P.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
        (show (P.comap (algebraMap A B)).IsMaximal from (maximalIdeal.isMaximal A).eq_of_le Ideal.IsPrime.ne_top' (Ideal.le_comap_of_map_le l) ▸ inferInstance))
    exact .of_radical _ (k _ fun P _ => (finite_res p A P).2) fun g => k _ fun P _ => have ⟨_, m⟩ := finite_res p A P
      Ideal.Quotient.eq.1 (char_one (p := p) (k := B ⧸ P) (Ideal.Quotient.eq_zero_iff_mem.2 m) ((Ideal.Quotient.mk P).toMonoidHom.comp ((Units.coeHom B).comp δ)) g)
  have : Module.Finite A B := Module.Finite.iff_fg.2 h
  let η : Γ →* Bˣ := MonoidHom.toHomUnits (((Units.coeHom R).comp δ).codRestrict B m)
  have s := key B η
  have := s.pComplete
  exact ⟨(Pt.ofChr (padicIntHom p B) η).map B.val.toRingHom, MonoidHom.ext fun g => Units.ext (congrArg Subtype.val (Pt.ofChr_of (padicIntHom p B) s g)),
    h.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun μ => (Pt.ofChr (padicIntHom p B) η μ).2))⟩

end ArtinAllFields.GaloisLifts.LiftingRing.Tor
