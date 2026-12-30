import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
noncomputable section
namespace ArtinAllFields.AdicCompletionLimits
open ArtinSoluble IsLocalRing
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

theorem mem_of_forall [IsNoetherianRing B] {I J : Ideal B} (hI : I ≤ Ideal.jacobson ⊥) {b : B} (h : ∀ k : ℕ, b ∈ J ⊔ I ^ k) : b ∈ J := by
  refine Ideal.Quotient.eq_zero_iff_mem.1 ((I.iInf_pow_smul_eq_bot_of_le_jacobson (M := B ⧸ J) hI).le ((Submodule.mem_iInf _).2 fun k => ?_))
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup, sup_comm]
  exact h k

theorem exists_quot [IsLocalRing B] [IsNoetherianRing B] {J : Ideal B} (h : J ≤ maximalIdeal B) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (q : B →+* C), IsLocalHom q ∧ Function.Surjective q ∧ RingHom.ker q = J := by
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' h)
  exact ⟨B ⧸ J, inferInstance, .of_surjective' _ Ideal.Quotient.mk_surjective, inferInstance, Ideal.Quotient.mk J,
    .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

theorem exists_factor {q : A →+* B} (h : Function.Surjective q) {g : A →+* R} (le : RingHom.ker q ≤ RingHom.ker g) : ∃ k : B →+* R, g = k.comp q :=
  ⟨q.liftOfSurjective h ⟨g, le⟩, (q.liftOfRightInverse_comp _ _ ⟨g, le⟩).symm⟩

theorem mem_of_forall_artinian_map_eq_zero₂ [IsLocalRing B] [IsNoetherianRing B] {J : Ideal B} {b : B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], J ≤ RingHom.ker q → q b = 0) : b ∈ J := by
  obtain rfl | ne := eq_or_ne J ⊤
  · trivial
  refine mem_of_forall (maximalIdeal_le_jacobson _) fun k => sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) J ?_
  obtain ⟨C, _, _, _, q, _, su, e⟩ := exists_quot (sup_le (le_maximalIdeal ne) (Ideal.pow_le_self k.succ_ne_zero))
  have : IsArtinianRing C := (isArtinianRing_iff_isNilpotent_maximalIdeal C).2 ⟨k + 1, by
    rw [← map_maximalIdeal_of_surjective q su, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker q).2 (le_sup_right.trans e.ge)⟩
  exact e.le (h C q (le_sup_left.trans e.ge))

theorem eq_of_artinian_localHom [IsLocalRing B] [IsNoetherianRing B] {a b : B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], q a = q b) : a = b :=
  sub_eq_zero.1 (mem_of_forall_artinian_map_eq_zero₂ (J := ⊥) fun C _ _ _ q _ _ => by rw [map_sub, h C q, sub_self])

theorem polynomial_eq_of_artinian_localHom [IsLocalRing B] [IsNoetherianRing B] {a b : Polynomial B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], a.map q = b.map q) : a = b :=
  Polynomial.ext fun i => eq_of_artinian_localHom fun C _ _ _ q _ => by rw [← Polynomial.coeff_map, h C q, Polynomial.coeff_map]

theorem ideal_le_of_artinian_localHom [IsLocalRing B] [IsNoetherianRing B] {I J : Ideal B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], J.map q = ⊥ → I.map q = ⊥) : I ≤ J :=
  fun _ hb => mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ k => (Ideal.map_eq_bot_iff_le_ker q).1 (h C q ((Ideal.map_eq_bot_iff_le_ker q).2 k)) hb

theorem ideal_eq_of_artinian_localHom [IsLocalRing B] [IsNoetherianRing B] {I J : Ideal B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], I.map q = J.map q) : I = J :=
  le_antisymm (ideal_le_of_artinian_localHom fun C _ _ _ q _ => (h C q).trans) (ideal_le_of_artinian_localHom fun C _ _ _ q _ => (h C q).symm.trans)

theorem associated_iff [IsLocalRing B] {a b : B} : Associated a b ↔ Ideal.span {a} = Ideal.span {b} := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
  refine ⟨fun h => ⟨h.symm.dvd, h.dvd⟩, ?_⟩
  rintro ⟨⟨d, e⟩, c, rfl⟩
  rcases isUnit_or_isUnit_one_sub_self (c * d) with u | u
  · exact associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left u)
  · rw [show a = 0 from u.mul_left_eq_zero.1 (by linear_combination e), zero_mul]

theorem associated_of_artinian_localHom [IsLocalRing B] [IsNoetherianRing B] {a b : B}
    (h : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : B →+* C) [IsLocalHom q], Associated (q a) (q b)) : Associated a b :=
  associated_iff.2 (ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by simpa only [Ideal.map_span, Set.image_singleton] using associated_iff.1 (h C q))

theorem exists_lim (I J : Ideal B) [IsAdicComplete I B] (f : ℕ → B) (h : ∀ n, f (n + 1) - f n ∈ J ⊔ I ^ n) : ∃ L, ∀ n, f n - L ∈ J ⊔ I ^ n := by
  choose j hj i hi e using fun n => Submodule.mem_sup.1 (h n)
  obtain ⟨L, hL⟩ := Iwasawa.Adic.exists_sum I i (by simpa using hi)
  refine ⟨f 0 + L, fun n => Submodule.mem_sup.2 ⟨∑ k ∈ .range n, j k, sum_mem fun k _ => hj k, ∑ k ∈ .range n, i k - L, by simpa using hL n, ?_⟩⟩
  rw [← add_sub_assoc, ← Finset.sum_add_distrib, funext e, Finset.sum_range_sub]; ring

theorem exists_lim_of_step (I : Ideal B) [IsAdicComplete I B] (P : ℕ → B → Prop) {a : B} (h0 : P 0 a)
    (h : ∀ n b, P n b → ∃ c, P (n + 1) c ∧ c - b ∈ I ^ n) : ∃ L, ∀ n, ∃ b, P n b ∧ b - L ∈ I ^ n := by
  choose! s h1 h2 using h
  let f (n : ℕ) : B := Nat.rec a s n
  have hf (n : ℕ) : P n (f n) := Nat.rec (motive := fun n => P n (f n)) h0 (fun n => h1 n _) n
  obtain ⟨L, hL⟩ := exists_lim I ⊥ f fun n => Ideal.mem_sup_right (h2 n _ (hf n))
  exact ⟨L, fun n => ⟨f n, hf n, by simpa using hL n⟩⟩

theorem exists_ideal (I : Ideal B) [IsAdicComplete I B] (J : ℕ → Ideal B) (h : ∀ k m n, k ≤ m → k ≤ n → J m ≤ J n ⊔ I ^ k) :
    ∃ L : Ideal B, ∀ k, L ⊔ I ^ k = J k ⊔ I ^ k := by
  refine ⟨⨅ k, J k ⊔ I ^ k, fun k => le_antisymm (sup_le (iInf_le _ k) le_sup_right) (sup_le (fun a ha => ?_) le_sup_right)⟩
  obtain ⟨L, hL⟩ := exists_lim_of_step I (fun n b => b ∈ J (k + n) ∧ a - b ∈ I ^ k) (a := a) ⟨ha, by simp⟩ fun n b hb => by
    obtain ⟨c, hc, i, hi, rfl⟩ := Submodule.mem_sup.1 (h _ _ _ le_rfl (Nat.le_succ _) hb.1)
    exact ⟨c, ⟨hc, by simpa [← sub_sub] using add_mem hb.2 (Ideal.pow_le_pow_right (Nat.le_add_right k n) hi)⟩,
      by simpa using Ideal.pow_le_pow_right (Nat.le_add_left n k) hi⟩
  obtain ⟨b, hb, e⟩ := hL k
  refine Submodule.mem_sup.2 ⟨L, Ideal.mem_iInf.2 fun n => ?_, _, add_mem hb.2 e, by ring⟩
  obtain ⟨b, hb, e⟩ := hL n
  simpa using sub_mem (h n _ n (Nat.le_add_left n k) le_rfl hb.1) (Ideal.mem_sup_right e)

open TensorProduct in
theorem flat_of_colon [IsNoetherianRing B] (g : B →+* R)
    (h : ∀ (J J' : Ideal B) (a : B) (y : R), (∀ b, a * b ∈ J → b ∈ J') → g a * y ∈ J.map g → y ∈ J'.map g) : g.Flat := by
  classical
  let _ := g.toAlgebra
  refine Module.Flat.iff_lTensor_injective'.2 fun K => (injective_iff_map_eq_zero _).2 ?_
  let μ : R ⊗[B] K →ₗ[R] R := (AlgebraTensorModule.rid B R R).toLinearMap ∘ₗ K.subtype.baseChange R
  have hμ (a : K) : μ (mk B R K 1 a) = g a := by simp [μ, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have key (s : Finset K) : ∀ z ∈ Submodule.span R (mk B R K 1 '' s), μ z = 0 → z = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s _ ih =>
      intro z hz z0
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.mem_span_insert] at hz
      obtain ⟨y, z, hz, rfl⟩ := hz
      refine ih _ (add_mem ?_ hz) z0
      let Q : Ideal R := (Submodule.span R (mk B R K 1 '' s)).comap (LinearMap.toSpanSingleton R _ (mk B R K 1 a))
      let J : Ideal B := (Submodule.span B (s : Set K)).map K.subtype
      refine Ideal.map_comap_le (K := Q) (h J (Q.comap g) a y ?_ ?_)
      · rintro b ⟨c, hc, e⟩
        obtain rfl : c = b • a := Subtype.ext (e.trans (mul_comm _ _))
        have := Submodule.tmul_mem_baseChange_of_mem (1 : R) hc
        rwa [Submodule.baseChange_span, tmul_smul, ← algebraMap_smul R] at this
      · rw [map_add, map_smul, hμ, smul_eq_mul] at z0
        rw [mul_comm, eq_neg_of_add_eq_zero_left z0]
        refine neg_mem ((Submodule.span_le (p := Submodule.comap μ (J.map g))).2 ?_ hz)
        rintro _ ⟨c, hc, rfl⟩
        exact Submodule.mem_comap.2 (hμ c ▸ Ideal.mem_map_of_mem g ⟨c, Submodule.subset_span hc, rfl⟩)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := K)
  refine fun z hz => key s z (by rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]; trivial) ?_
  simp [μ, LinearMap.baseChange_eq_ltensor, hz]

theorem artin_rees [IsNoetherianRing B] (I : Ideal B) {J J' : Ideal B} {a : B} (h : ∀ b, a * b ∈ J → b ∈ J') (k : ℕ) :
    ∃ m : ℕ, ∀ b, a * b ∈ J ⊔ I ^ m → b ∈ J' ⊔ I ^ k := by
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul (M := B) (J ⊔ Ideal.span {a})
  refine ⟨k + c, fun b hb => ?_⟩
  obtain ⟨j, hj, i, hi, e⟩ := Submodule.mem_sup.1 hb
  have := Submodule.smul_mono le_rfl inf_le_right <| (hc (k + c) (by omega)).le (x := i) ⟨by simpa using hi,
    Submodule.mem_sup.2 ⟨-j, neg_mem hj, a * b, Ideal.mem_span_singleton.2 ⟨b, rfl⟩, by linear_combination -e⟩⟩
  simp only [Nat.add_sub_cancel, smul_eq_mul, Ideal.mul_sup] at this
  obtain ⟨j', hj', _, hy, rfl⟩ := Submodule.mem_sup.1 this
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.1 hy
  refine Submodule.mem_sup.2 ⟨b - z, h _ ?_, z, hz, by ring⟩
  rw [show a * (b - z) = j + j' by linear_combination -e]
  exact add_mem hj (Ideal.mul_le_inf hj').2

variable (I : Ideal A) (M : Submonoid A)

structure Ov (x : A →+* R) : Prop where
  complete : IsAdicComplete (I.map x) R
  isUnit : ∀ a ∈ M, IsUnit (x a)

structure IsLocalisedAdicCompletion (u : A →+* B) : Prop extends Ov I M u where
  noetherian : IsNoetherianRing B
  flat : u.Flat
  dense : ∀ b (k : ℕ), ∃ c ∈ M, ∃ a, u c * b - u a ∈ I.map u ^ k
  lift : ∀ {R : Type} [CommRing R] {y : A →+* R}, Ov I M y → ∃ g : B →+* R, y = g.comp u

theorem isCpl [IsNoetherianRing A] (L : Type) [CommRing L] [Algebra A L] [IsLocalization M L] :
    IsLocalisedAdicCompletion I M ((algebraMap L (AdicCompletion (I.map (algebraMap A L)) L)).comp (algebraMap A L)) := by
  have := IsLocalization.isNoetherianRing M L ‹_›
  have fg : (I.map (algebraMap A L)).FG := IsNoetherian.noetherian _
  refine ⟨⟨?_, fun a ha => (IsLocalization.map_units L (⟨a, ha⟩ : M)).map (algebraMap L _)⟩, inferInstance,
    .comp (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat L M)) (RingHom.flat_algebraMap_iff.2 inferInstance), fun b k => ?_, fun {R _ y} hy => ?_⟩
  · rw [← Ideal.map_map]; exact AdicCompletion.isAdicComplete_self _ fg
  · obtain ⟨l, hl⟩ := Submodule.Quotient.mk_surjective _ (b.val k)
    obtain ⟨⟨a, c⟩, e⟩ := IsLocalization.surj M l
    have := (AdicCompletion.pow_smul_top_eq_ker_eval (M := L) (n := k) fg).ge (x := b - algebraMap L _ l) (LinearMap.sub_mem_ker_iff.2 hl.symm)
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, Ideal.map_map] at this
    refine ⟨c, c.2, a, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, ← e, mul_comm l, map_mul, ← mul_sub]
    exact Ideal.mul_mem_left _ _ this
  · have := hy.complete
    obtain ⟨g, hg⟩ := CompletedLocal.exists_lift_adic (I.map (algebraMap A L)) (I.map y) (IsLocalization.lift (g := y) fun c : M => hy.isUnit c c.2)
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, IsLocalization.lift_comp])
    exact ⟨g, RingHom.ext fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, hg, IsLocalization.lift_eq]⟩

theorem exists_isLocalisedAdicCompletion [IsNoetherianRing A] : ∃ (B : Type) (_ : CommRing B) (u : A →+* B), IsLocalisedAdicCompletion I M u := ⟨_, _, _, isCpl I M (Localization M)⟩

variable {I M} {u : A →+* B}

theorem Ov.le_jacobson (h : Ov I M u) : I.map u ≤ Ideal.jacobson ⊥ := have := h.complete; IsAdicComplete.le_jacobson_bot _

theorem map_mem_pow (g : B →+* R) {k : ℕ} {b : B} (h : b ∈ I.map u ^ k) : g b ∈ I.map (g.comp u) ^ k := by
  rw [← Ideal.map_map, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem g h

theorem IsLocalisedAdicCompletion.ext (h : IsLocalisedAdicCompletion I M u) {g g' : B →+* R} (hg : IsAdicComplete (I.map (g.comp u)) R) (e : g.comp u = g'.comp u) : g = g' := by
  refine RingHom.ext fun b => sub_eq_zero.1 (Iwasawa.Adic.eq_zero (I.map (g.comp u)) fun k => ?_)
  obtain ⟨c, hc, a, m⟩ := h.dense b k
  have e' (a) : g' (u a) = g (u a) := (DFunLike.congr_fun e a).symm
  refine (Ideal.unit_mul_mem_iff_mem _ ((h.isUnit c hc).map g)).1 ?_
  have m' := map_mem_pow g' m
  rw [← e] at m'
  simpa [e', mul_sub] using sub_mem (map_mem_pow g m) m'

theorem IsLocalisedAdicCompletion.map_comap (h : IsLocalisedAdicCompletion I M u) {J : Ideal B} {k : ℕ} (le : I.map u ^ k ≤ J) : (J.comap u).map u = J := by
  refine le_antisymm Ideal.map_comap_le fun b hb => ?_
  obtain ⟨c, hc, a, m⟩ := h.dense b k
  rw [← Ideal.map_pow] at m le
  have : a ∈ J.comap u := by simpa using sub_mem (J.mul_mem_left (u c) hb) (le m)
  refine (Ideal.unit_mul_mem_iff_mem _ (h.isUnit c hc)).1 ?_
  simpa using add_mem (Ideal.map_mono (Ideal.map_le_iff_le_comap.1 le) m) (Ideal.mem_map_of_mem u this)

theorem IsLocalisedAdicCompletion.flat_of_comp [IsNoetherianRing R] (h : IsLocalisedAdicCompletion I M u) {g : B →+* R} (hj : I.map (g.comp u) ≤ Ideal.jacobson ⊥)
    (fl : (g.comp u).Flat) : g.Flat := by
  have := h.noetherian
  refine flat_of_colon g fun J J' a y hJ hy => mem_of_forall hj fun k => ?_
  obtain ⟨m, hm⟩ := artin_rees (I.map u) hJ k
  obtain ⟨c, hc, a₀, e⟩ := h.dense a m
  replace e := Ideal.mem_sup_right (S := J) e
  let _ := (g.comp u).toAlgebra
  have : Module.Flat A R := fl
  have key := FlatColon.mem (I := (J ⊔ I.map u ^ m).comap u) (J := (J' ⊔ I.map u ^ k).comap u) (a := a₀) (y := y) fun x hx =>
    hm _ ((Ideal.unit_mul_mem_iff_mem _ (h.isUnit c hc)).1 (by
      simpa [sub_mul, mul_assoc] using add_mem (Ideal.mul_mem_right (u x) _ e) (Ideal.mem_comap.1 hx)))
  rw [RingHom.algebraMap_toAlgebra, ← Ideal.map_map, ← Ideal.map_map, h.map_comap le_sup_right, h.map_comap le_sup_right] at key
  rw [← Ideal.map_map, ← Ideal.map_pow, ← Ideal.map_sup]
  refine key ?_
  simpa [sub_mul, mul_assoc] using sub_mem (Ideal.mul_mem_left _ (g (u c)) (Ideal.map_mono le_sup_left hy))
    (Ideal.mul_mem_right y _ (Ideal.mem_map_of_mem g e))

theorem IsLocalisedAdicCompletion.isLocalRing {𝔰 : Ideal A} [𝔰.IsPrime] (h : IsLocalisedAdicCompletion I 𝔰.primeCompl u) (le : I ≤ 𝔰) :
    ∃ _ : IsLocalRing B, 𝔰.map u = maximalIdeal B ∧ (maximalIdeal B).comap u = 𝔰 := by
  have z : 𝔰.map (algebraMap A 𝔰.ResidueField) = ⊥ := (Ideal.map_eq_bot_iff_le_ker _).2 (Ideal.ker_algebraMap_residueField 𝔰).ge
  obtain ⟨g, hg⟩ := h.lift (y := algebraMap A 𝔰.ResidueField) ⟨by rw [le_bot_iff.1 ((Ideal.map_mono le).trans z.le)]; infer_instance,
    fun a ha => Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.1 ha)⟩
  have ne : 𝔰.map u ≠ ⊤ := fun e => by rw [hg, ← Ideal.map_map, e, Ideal.map_top] at z; exact top_ne_bot z
  have key (b : B) : b ∈ 𝔰.map u ↔ b ∈ nonunits B := by
    refine ⟨fun hb => mt (Ideal.eq_top_of_isUnit_mem _ hb) ne, fun hb => ?_⟩
    obtain ⟨m, hm, hb⟩ := exists_max_ideal_of_mem_nonunits hb
    obtain ⟨c, hc, a, e⟩ := h.dense b 1
    rw [pow_one] at e
    have : u a ∈ m := by simpa using sub_mem (m.mul_mem_left (u c) hb) (Ideal.mem_sInf.1 (h.le_jacobson e) ⟨bot_le, hm⟩)
    have : a ∈ 𝔰 := not_not.1 fun n => hm.ne_top (m.eq_top_of_isUnit_mem this (h.isUnit a n))
    refine (Ideal.unit_mul_mem_iff_mem _ (h.isUnit c hc)).1 ?_
    simpa using add_mem (Ideal.map_mono le e) (Ideal.mem_map_of_mem u this)
  have := g.domain_nontrivial
  have : IsLocalRing B := .of_nonunits_add fun a b ha hb => (key _).1 (add_mem ((key _).2 ha) ((key _).2 hb))
  exact ⟨this, Ideal.ext key, le_antisymm (fun a ha => not_not.1 fun n => ha (h.isUnit a n)) fun a ha => (key _).1 (Ideal.mem_map_of_mem u ha)⟩

theorem exists_noeth [IsNoetherianRing A] [IsLocalRing R] {y : A →+* R} (hy : IsAdicComplete (I.map y) R) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (u : A →+* B) (g : B →+* R),
      IsLocalHom g ∧ Function.Injective g ∧ IsAdicComplete (I.map u) B ∧ y = g.comp u := by
  have ov : Ov I ((maximalIdeal R).comap y).primeCompl y := ⟨hy, fun a ha => not_not.1 ha⟩
  obtain ⟨B, _, u, h⟩ := exists_isLocalisedAdicCompletion I ((maximalIdeal R).comap y).primeCompl
  obtain ⟨_, e, -⟩ := h.isLocalRing (Ideal.map_le_iff_le_comap.1 (ov.le_jacobson.trans (jacobson_eq_maximalIdeal _ bot_ne_top).le))
  obtain ⟨g, rfl⟩ := h.lift ov
  have := h.noetherian
  obtain ⟨C, _, _, _, q, _, su, k⟩ := exists_quot (le_maximalIdeal (RingHom.ker_ne_top g))
  obtain ⟨g, rfl⟩ := exists_factor su k.le
  refine ⟨C, ‹_›, ‹_›, ‹_›, q.comp u, g, ⟨su.forall.2 fun b hb => IsUnit.map q (not_not.1 fun n => ?_)⟩,
    (injective_iff_map_eq_zero g).2 (su.forall.2 fun b hb => k.ge hb), ?_, rfl⟩
  · exact Ideal.map_comap_le (f := u) (K := (maximalIdeal R).comap (g.comp q)) (e.ge n) hb
  · let _ := q.toAlgebra
    have : Module.Finite B C := RingHom.Finite.of_surjective q su
    have := h.complete
    rw [← Ideal.map_map]
    exact (IsAdicComplete.map_algebraMap_iff (S := C) _ _).2 (CA.isAdicComplete_of_finite (I.map u))

end ArtinAllFields.AdicCompletionLimits
