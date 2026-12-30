import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EnoughJets
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA LocalAtP IsLocalRing Function Filter
variable {O U B σ τ ι : Type} [CommRing O] [CommRing U] [CommRing B]

open SerAux in
theorem finite_vars [IsCNL O] [IsCNL B] (π : Ser O σ →+* B) (su : Surjective π) : ∃ s, (π.comp (inc O s).toRingHom).Finite := by
  have := su.isLocalHom
  have m {r} : π r ∈ maximalIdeal B ↔ r ∈ maximalIdeal _ := (isUnit_map_iff π r).not
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal B)
  choose l hl using id su
  obtain ⟨s, e⟩ := (T.eventually_all.2 fun x _ => inc_res (l x)).exists
  refine ⟨s, finite_of_radical (maximalIdeal _) _ ?_ fun y => ?_⟩
  · refine (congrArg _ (le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (hT.ge.trans (Submodule.span_le.2 fun x hx => ?_)))).trans
      (Ideal.IsPrime.radical inferInstance)
    · exact m.2 (Ser.inc_mem_max.2 hx)
    have := hT.le (Submodule.subset_span hx)
    rw [← hl x, ← e x hx] at this ⊢
    exact Ideal.mem_map_of_mem (π.comp (inc O s).toRingHom) (Ser.inc_mem_max.1 (m.1 this))
  · obtain ⟨r, rfl⟩ := residue_surjective.comp su y
    exact ⟨algebraMap O _ (Ser.const O r), (Ideal.Quotient.eq.2 (by simpa using m.2 (Ser.sub_const_mem_max r))).symm⟩

open SerAux in
theorem noeth_of [IsCNL O] [IsCNL B] (π : Ser O σ →+* B) (su : Surjective π) (h : Ser O σ →ₐ[O] Ser O τ) {K : Ideal (Ser O τ)} (ne : K ≠ ⊤)
    (le : RingHom.ker π ≤ K.comap h) (ζ) (H : ∀ i, Ser.X O i - ζ ∈ K ∨ ∃ r, Ser.X O i - h r ∈ K) : IsNoetherianRing (_ ⧸ K) := by
  obtain ⟨s, fin⟩ := finite_vars π su
  let := (π.comp (inc O s).toRingHom).toAlgebra
  obtain ⟨T, sp⟩ := fin
  choose l hl using su
  obtain ⟨t, a, b, c⟩ := ((inc_res ζ).and ((T.eventually_all.2 fun x _ => inc_res (h (l x))).and (eventually_all.2 fun i => inc_res (h (inc O s (.X i)))))).exists
  have := AnalyticLocalRing.sep (O := O) (B := Ser O τ)
  have c (x) : inc O t (SerAux.res O t (h (inc O s x))) = h (inc O s x) := (AlgHom.congr_fun (alg_ext (maximalIdeal _)
    (G := (inc O t).comp ((SerAux.res O t).comp (h.comp (inc O s)))) (Ser.inc_X_mem h s) fun i => (c i).symm) x).symm
  have this (i) : ∃ y, Ser.X O i - y ∈ K ∧ inc O t (SerAux.res O t y) = y := by
    obtain m | ⟨r, m⟩ := H i
    · exact ⟨ζ, m, a⟩
    obtain ⟨f, -, e⟩ := Submodule.mem_span_finset.1 (sp.ge (Submodule.mem_top (x := π r)))
    refine ⟨h (∑ x ∈ T, inc O s (f x) * l x), ?_, by simp +contextual only [map_sum, map_mul, c, b]⟩
    rw [← sub_add_sub_cancel _ (h r), ← map_sub]
    exact add_mem m (le ((RingHom.sub_mem_ker_iff π).2 (by simp only [map_sum, map_mul, hl]; exact e.symm)))
  choose y m e using this
  obtain ⟨g, hg⟩ := AnalyticLocalRing.ex (O := O) y fun i => (Submodule.sub_mem_iff_right _ (Ser.X_mem i)).1 (le_maximalIdeal ne (m i))
  have e (r) : g r = inc O t (SerAux.res O t (g r)) := AlgHom.congr_fun (Ser.hom_ext g ((inc O t).comp ((SerAux.res O t).comp g)) (by simp [hg, e])) r
  exact isNoetherianRing_of_surjective _ _ ((Ideal.Quotient.mk K).comp (inc O t).toRingHom) (Ideal.Quotient.mk_surjective.forall.2 fun r =>
    ⟨SerAux.res O t (g r), ((Ideal.Quotient.eq.2 (Ser.sub_mem (.id O _) g (by simpa [hg]) r)).trans (congrArg _ (e r))).symm⟩)

theorem dense {K 𝔷 : Ideal U} (_ : IsNoetherianRing (U ⧸ K)) (q : 𝔷.IsPrime) (pr : (sat K 𝔷).IsPrime) {l : Ultrafilter ι} {P : ι → Ideal U} {a : ι → U}
    (min : ∀ e, P e ∈ (K ⊔ .span {a e}).minimalPrimes) (na : ∀ e, a e ∉ 𝔷) (near : ∀ u ∉ 𝔷, ∀ᶠ e in l, u ∉ P e) {r} (h : ∀ᶠ e in l, r ∈ P e) : r ∈ sat K 𝔷 := by
  let J : Ideal U := ⟨⟨⟨{r | ∀ᶠ e in l, r ∈ P e}, fun a b => (Eventually.and a b).mono fun _ h => add_mem h.1 h.2⟩, Eventually.of_forall fun _ => zero_mem _⟩,
    fun c _ a => Eventually.mono a fun _ => Ideal.mul_mem_left _ c⟩
  have le : J ≤ 𝔷 := fun u m => by_contra fun n => Ultrafilter.eventually_not.1 (near u n) m
  have qJ : J.IsPrime := ⟨ne_top_of_le_ne_top q.ne_top le, fun m => Ultrafilter.eventually_or.1 (Eventually.mono m fun e => (min e).1.1.2)⟩
  have geP (e) : K ≤ P e := le_sup_left.trans (min e).1.2
  have ge : K ≤ J := fun _ m => Eventually.of_forall fun e => geP e m
  have mem {I} (l : K ≤ I) {x} := Ideal.mem_quotient_iff_mem (x := x) l
  have pm {I : Ideal U} (_ : I.IsPrime) (l : K ≤ I) := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le l)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (J.map (Ideal.Quotient.mk K))
  obtain ⟨e, m⟩ : ∃ e, ∀ x ∈ T, x ∈ (P e).map (Ideal.Quotient.mk K) := Eventually.exists (f := l) <| T.eventually_all.2 <| Ideal.Quotient.mk_surjective.forall.2 fun x m =>
    Eventually.mono ((mem ge).1 (hT.le (Submodule.subset_span m))) fun _ => Ideal.mem_map_of_mem _
  have := pm pr (le_sat q); have := pm qJ ge; have := pm (min e).1.1 (geP e)
  by_contra n
  have h₁ := Ideal.height_strict_mono_of_isPrime ((Ideal.map_mono (f := Ideal.Quotient.mk K) (sat_le qJ ge le)).lt_of_not_ge fun l => n ((mem (le_sat q)).1 (l ((mem ge).2 h))))
  have h₂ := Ideal.height_strict_mono_of_isPrime (J := (P e).map (Ideal.Quotient.mk K)) ((hT.ge.trans (Submodule.span_le.2 m)).lt_of_not_ge fun l =>
    na e (le ((mem ge).1 (l (Ideal.mem_map_of_mem _ ((min e).1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))))))
  have h₃ := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (.span {Ideal.Quotient.mk K (a e)}) ((P e).map (Ideal.Quotient.mk K)) <| by
    rw [← Set.image_singleton, ← Ideal.map_span, Ideal.minimalPrimes_map_of_surjective Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_comm]
    exact ⟨_, min e, rfl⟩
  exact (h₂.trans_le h₃).not_ge (Order.one_le_iff_pos.2 (pos_of_gt h₁))

theorem ribbon_of {w : U} {I : ℕ → Ideal U} (q : (I 1).IsPrime) {l : Filter ι} (f : ι → U →+* B) {G : ι → ℕ → Ideal B} {Y : ι → Ideal B} (ribbonData : ∀ e, IsRibbon (f e w) (G e) (Y e))
    [l.NeBot] (sub : ∀ m, ∀ r ∈ I m, ∀ᶠ e in l, f e r ∈ G e m) (dense : ∀ u ∉ I 1, ∀ᶠ e in l, f e u ∉ Y e) (pow : ∀ m, w ^ m ∈ I m)
    (flat : ∀ m, ∀ r ∈ I 1, ∃ u, (∀ m x, u * x ∈ I m → x ∈ I m) ∧ ∃ s, u * r - w * s ∈ I m) : IsRibbon w I (I 1) := by
  have key (m j) : ∀ k r, k + j = m → (∀ᶠ e in l, f e (w ^ k * r) ∈ G e m) → w ^ k * r ∈ I m := by
    induction j with
    | zero => rintro k r rfl -; exact Ideal.mul_mem_right _ _ (pow k)
    | succ j ih =>
      intro k r eq h
      obtain ⟨u, c, s, a⟩ := flat m r <| by_contra fun n => by
        obtain ⟨e, h, n⟩ := (h.and (dense r n)).exists
        rw [← eq, map_mul, map_pow, (ribbonData e).pow_mul] at h
        exact n ((ribbonData e).one.le ((ribbonData e).anti j.succ_pos h))
      have a : u * (w ^ k * r) - w ^ (k + 1) * s ∈ I m := by convert (I m).mul_mem_left (w ^ k) a using 1; ring
      refine c _ _ ((Submodule.sub_mem_iff_left _ (ih (k + 1) s (by omega) ?_)).1 a)
      filter_upwards [h, sub _ _ a] with e h a
      rwa [map_sub, map_mul, Submodule.sub_mem_iff_right _ (Ideal.mul_mem_left _ _ h)] at a
  have mem {m r} : r ∈ I m ↔ ∀ᶠ e in l, f e r ∈ G e m := ⟨sub m r, by simpa using key m m 0 r⟩
  exact ⟨q, (Ideal.eq_top_iff_one _).2 (by simpa using pow 0), rfl, fun _ _ le r h => mem.2 ((mem.1 h).mono fun e h => (ribbonData e).anti le h),
    fun m r => by simp only [mem, map_mul, (ribbonData _).mul],
    fun m r u n h => mem.2 (((mem.1 h).and (dense u n)).mono fun e h => (ribbonData e).cancel _ _ _ h.2 (map_mul (f e) u r ▸ h.1)),
    fun m r h => (flat m r h).imp fun u => And.imp_left fun c m => q.one_notMem (c 1 1 (by rwa [mul_one]))⟩

variable {E : Scal O} {R₁ R₂ T : ArtinLocalAlgebra E.κ}

open MvPolynomial in
theorem exists_gens (R : ArtinLocalAlgebra E.κ) : ∃ (n : ℕ) (v : Fin n → R), (∀ i, R.r (v i) = 0) ∧ ∀ a, ∃ c : Fin n → E.κ, ∑ i, c i • v i = a - algebraMap _ _ (R.r a) := by
  obtain ⟨n, v, h⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.ker R.r.toLinearMap))
  exact ⟨n, v, fun i => h.le (Submodule.subset_span ⟨i, rfl⟩), fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (h.ge (by simp))⟩

open MvPolynomial Ideal.Quotient in
theorem exists_trunc (κ : Type) [Field κ] (ι : Type) [Finite ι] (k : ℕ) : ∃ (T : ArtinLocalAlgebra κ) (π : MvPolynomial ι κ →ₐ[κ] T), Surjective π ∧ RingHom.ker π = idealOfVars ι κ ^ (k + 1) := by
  have le : idealOfVars ι κ ^ (k + 1) ≤ RingHom.ker (aeval (R := κ) (0 : ι → κ)) := (Ideal.pow_le_self k.succ_ne_zero).trans (Ideal.span_le.2 (Set.range_subset_iff.2 (by simp)))
  have nil : ∀ a : _ ⧸ idealOfVars ι κ ^ (k + 1), (a - algebraMap κ _ (liftₐ _ _ le a)) ^ (k + 1) = 0 := mk_surjective.forall.2 fun a =>
    eq_zero_iff_mem.2 (Ideal.pow_mem_pow (x := a - C (aeval 0 a)) (by
      rw [← pow_one (idealOfVars ι κ), mem_pow_idealOfVars_iff']; simp [Finsupp.degree_eq_zero_iff, constantCoeff_eq]) (k + 1))
  have : Algebra.IsIntegral κ (_ ⧸ idealOfVars ι κ ^ (k + 1)) := ⟨fun a => ⟨_, (Polynomial.monic_X_sub_C (liftₐ _ _ le a)).pow (k + 1), by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, nil]⟩⟩
  have := this.finite
  exact ⟨Form.artinianLocalOf _ (liftₐ _ _ le) fun a => ⟨_, nil a⟩, mkₐ κ _, mk_surjective, Ideal.mk_ker⟩

open MvPolynomial in
theorem exists_cover (R₁ R₂ : ArtinLocalAlgebra E.κ) : ∃ (T : ArtinLocalAlgebra E.κ) (f₁ : T →ₐ[E.κ] R₁) (f₂ : T →ₐ[E.κ] R₂),
    (∀ a b, R₁.r a = R₂.r b → ∃ t, f₁ t = a ∧ f₂ t = b) ∧ ∀ a b, a * b = 0 → f₁ a = 0 ∨ f₂ b = 0 := by
  obtain ⟨m, v, v0, sv⟩ := exists_gens R₁
  obtain ⟨n, w, w0, sw⟩ := exists_gens R₂
  have nil {R : ArtinLocalAlgebra E.κ} (v : Fin m ⊕ Fin n → R) (h : ∀ i, R.r (v i) = 0) : ∃ k : ℕ, idealOfVars _ E.κ ^ k ≤ RingHom.ker (aeval v) :=
    Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => (Form.nil_of_r (h i)).imp (by simp))) (IsNoetherian.noetherian _)
  obtain ⟨j, hj⟩ := nil (Sum.elim v 0) (by simp [v0])
  obtain ⟨k, hk⟩ := nil (Sum.elim 0 w) (by simp [w0])
  obtain ⟨T, π, su, ker⟩ := exists_trunc E.κ (Fin m ⊕ Fin n) (j + k)
  have fac {R : ArtinLocalAlgebra E.κ} {g : MvPolynomial (Fin m ⊕ Fin n) E.κ →ₐ[E.κ] R} {i} (h : idealOfVars _ E.κ ^ i ≤ RingHom.ker g) (l : i ≤ j + k + 1) :
      ∃ f : T →ₐ[E.κ] R, ∀ a, f (π a) = g a := ⟨π.liftOfSurjective su g (ker.le.trans ((Ideal.pow_le_pow_right l).trans h)), fun _ => AlgHom.liftOfSurjective_apply ..⟩
  obtain ⟨f₁, e₁⟩ := fac hj (by omega)
  obtain ⟨f₂, e₂⟩ := fac hk (by omega)
  refine ⟨T, f₁, f₂, fun a b e => ?_, su.forall₂.2 fun a b z => ?_⟩
  · obtain ⟨⟨c, hc⟩, d, hd⟩ := And.intro (sv a) (sw b)
    refine ⟨π (C (R₂.r b) + ∑ i, c i • X (.inl i) + ∑ i, d i • X (.inr i)), ?_⟩
    rw [e₁, e₂]; simp [hc, hd, e]
  rw [e₁, e₂]; refine Or.imp (@hj a) (@hk b) ?_
  have ord (k : ℕ) (a) : a ∈ idealOfVars (Fin m ⊕ Fin n) E.κ ^ k ↔ k ≤ a.toMvPowerSeries.order := (mem_pow_idealOfVars_iff' ..).trans
    ⟨fun h => MvPowerSeries.le_order fun d l => h d (mod_cast l), fun h d l => MvPowerSeries.coeff_of_lt_order (h.trans_lt' (mod_cast l))⟩
  have := Ideal.pow_le_pow_right (Nat.le_succ _) (ker.le ((map_mul π a b).trans z))
  rw [ord, MvPolynomial.coe_mul, MvPowerSeries.order_mul, Nat.cast_add] at this
  rw [ord, ord]; contrapose! this
  exact ENat.add_lt_add this.1 this.2

variable [Algebra O U]
def HasJetLifting (I : Ideal U) (z : U →ₐ[O] E.Λ) : Prop := ∀ {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R'), Surjective f → ∀ x : Tay E U R', x.pt = z → I ≤ x.ker →
  ∃ y : Tay E U R, I ≤ y.ker ∧ y.map f = x

theorem exists_image {κ : Type} [Field κ] [Algebra κ B] {T : ArtinLocalAlgebra κ} (f : T →ₐ[κ] B) (r : B →ₐ[κ] κ) :
    ∃ (Q : ArtinLocalAlgebra κ) (π : T →ₐ[κ] Q) (j : Q →ₐ[κ] B), Surjective π ∧ Injective j ∧ ∀ a, j (π a) = f a :=
  have := r.toRingHom.domain_nontrivial
  have := IsLocalRing.of_surjective' f.rangeRestrict.toRingHom f.rangeRestrict_surjective
  have := Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  ⟨⟨f.range, r.comp f.range.val⟩, f.rangeRestrict, f.range.val, f.rangeRestrict_surjective, Subtype.val_injective, fun _ => rfl⟩

theorem HasJetLifting.prime (p : ℕ) [Fact p.Prime] [IsScal p O] {I : Ideal (Ser O σ)} {z : Ser O σ →ₐ[O] E.Λ} (h : HasJetLifting I z) (_ : IsNoetherianRing (_ ⧸ I)) (l : I ≤ RingHom.ker z) :
    (sat I (RingHom.ker z)).IsPrime := by
  have q := RingHom.ker_isPrime z
  have c := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top q.ne_top l)
  refine ⟨ne_top_of_le_ne_top q.ne_top (sat_le q l le_rfl), fun {a b} m => ?_⟩
  obtain ⟨u, nu, m⟩ := (mem_sat q).1 m
  by_contra! n
  obtain ⟨R₁, x₁, p₁, l₁, n₁⟩ := TripodSolutions.IntegralHeckeFunctions.enough_res p VerticalConstants.res_ser c z l n.1
  obtain ⟨R₂, x₂, p₂, l₂, n₂⟩ := TripodSolutions.IntegralHeckeFunctions.enough_res p VerticalConstants.res_ser c z l n.2
  obtain ⟨T, f₁, f₂, onto, dom⟩ := exists_cover R₁ R₂
  obtain ⟨Q, π, j, su, inj, e⟩ := exists_image (f₁.prod f₂) (R₁.r.comp (AlgHom.fst ..))
  have this (a) : ∃ t, j t = (x₁.f a, x₂.f a) := let ⟨t, c, d⟩ := onto (x₁.f a) (x₂.f a) (by rw [x₁.res, x₂.res, p₁, p₂]); ⟨π t, (e t).trans (Prod.ext c d)⟩
  choose g hg using this
  obtain ⟨⟨M₁, g₁, m₁⟩, M₂, g₂, m₂⟩ := And.intro x₁.fin x₂.fin
  obtain ⟨y, le, eq⟩ := h π su ⟨⟨.mk' ⟨⟨g, inj (by simp [hg])⟩, fun _ _ => inj (by simp [hg])⟩ fun _ _ => inj (by simp [hg]),
      fun c => inj ((hg _).trans ((Prod.ext (x₁.f.commutes c) (x₂.f.commutes c)).trans (j.commutes (algebraMap E.Λ _ (algebraMap O _ c))).symm))⟩, z,
    fun a => (Lat.r_map ((AlgHom.fst ..).comp j) (g a)).symm.trans (by simp [hg, x₁.res, p₁]),
    (M₁.prod M₂).comap (j.toLinearMap.restrictScalars E.Λ), Submodule.fg_of_fg_map_injective (j.toLinearMap.restrictScalars E.Λ) inj ((g₁.prod g₂).of_le (Submodule.map_comap_le ..)),
    fun a => show j (g a) ∈ M₁.prod M₂ from hg a ▸ ⟨m₁ a, m₂ a⟩⟩ rfl fun a m => inj ((hg a).trans (by rw [map_zero]; exact Prod.ext (l₁ m) (l₂ m)))
  have k (a) : f₁ (y.f a) = x₁.f a ∧ f₂ (y.f a) = x₂.f a := Prod.mk.inj ((e (y.f a)).symm.trans ((congrArg (fun x : Tay E (Ser O σ) Q => j (x.f a)) eq).trans (hg a)))
  have := dom _ _ ((map_mul y.f (u * a) b).symm.trans (le (by rwa [mul_assoc])))
  rw [(k _).1, (k _).2, map_mul, (Lat.unit_iff_r.2 (by simpa [x₁.res, p₁] using nu) : IsUnit (x₁.f u)).mul_right_eq_zero] at this
  exact this.elim n₁ n₂

theorem exists_quad {κ : Type} [Field κ] {R : ArtinLocalAlgebra κ} {s : R} (h : R.r s = 0) : ∃ (T : ArtinLocalAlgebra κ) (re : T →ₐ[κ] R) (im : T →ₗ[κ] R), (∀ a b, ∃ t, re t = a ∧ im t = b) ∧
    im 1 = 0 ∧ ∀ a b, im (a * b) = re a * im b + im a * re b + s * (im a * im b) := by
  let re : QuadraticAlgebra R 0 s →ₐ[κ] R := .ofLinearMap ⟨⟨(·.re), fun _ _ => rfl⟩, fun _ _ => rfl⟩ rfl (by simp)
  have : Module.Finite κ (QuadraticAlgebra R 0 s) := .trans R _
  have nil {a : R} (h : R.r a = 0) := (Form.nil_of_r h).map (algebraMap R (QuadraticAlgebra R 0 s))
  refine ⟨Form.artinianLocalOf _ (R.r.comp re) fun a => ?_, re, ⟨⟨QuadraticAlgebra.im, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun a b => ⟨⟨a, b⟩, rfl, rfl⟩, rfl,
    fun a b => (QuadraticAlgebra.im_mul a b).trans (congrArg _ (mul_assoc ..))⟩
  have : IsNilpotent (⟨0, a.im⟩ : QuadraticAlgebra R 0 s) := .of_pow (m := 2) <| by
    convert (Commute.all _ (⟨0, a.im * a.im⟩ : QuadraticAlgebra R 0 s)).isNilpotent_mul_right (nil h) using 1
    ext <;> simp [sq, mul_assoc]
  convert (Commute.all ..).isNilpotent_add (nil (a := a.re - algebraMap _ _ (R.r a.re)) (by simp)) this using 1
  exact QuadraticAlgebra.ext (add_zero _).symm ((sub_zero _).trans (zero_add _).symm)

end ArtinAllFields.EF.Rat.Two
