import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.RingDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompleteNoetherian
noncomputable section
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter
open PowerSeries (X C)
open scoped PowerSeries LaurentSeries
open 𝕆
variable {R R' B : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [CommRing B] (f : R →+* R') [IsLocalHom f] {J : Ideal R} {e : ℕ}

theorem closed {x : R} (h : ∀ (I : Ideal R) (e : ℕ), J ≤ I → maximalIdeal R ^ e ≤ I → x ∈ I) : x ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine ((maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun n => ?_)
  rw [Ideal.smul_top_eq_map]
  exact Ideal.mem_quotient_iff_mem_sup.2 (h _ n le_sup_right le_sup_left)
theorem sep {x y : R} (h : ∀ (I : Ideal R) (e : ℕ), maximalIdeal R ^ e ≤ I → Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) : x = y :=
  sub_eq_zero.1 (closed (J := ⊥) fun I e _ l => Ideal.Quotient.eq.1 (h I e l))

theorem ofC (r : R) : of R (C r) = algebraMap R _ r := rfl
theorem isUnit_of_X : IsUnit (of R X) := Bdry.isUnit_T _ _
theorem mapOf (s) : 𝕆.map f (of R s) = of R' (s.map f) := Bdry.lift_algebraMap (B := Bdry ((maximalIdeal R').map (C (R := R'))) X) ..
theorem mapAlg (r : R) : 𝕆.map f (algebraMap R _ r) = algebraMap R' _ (f r) := by rw [← ofC, mapOf, PowerSeries.map_C, ofC]
theorem exists_lift (I : Ideal B) [IsAdicComplete I B] (φ : R⟦X⟧ →+* B) (l : ∀ r ∈ maximalIdeal R, φ (C r) ∈ I) (u : IsUnit (φ X)) : ∃ F : 𝕆 R →+* B, ∀ s, F (of R s) = φ s :=
  Bdry.exists_lift I φ (by rwa [Ideal.map_map, Ideal.map_le_iff_le_comap]) u

theorem bdry_dense [IsNoetherianRing B] (I : Ideal B) (T : B) (e : ℕ) (x : Bdry I T) : ∃ (m : ℕ) (s : B), x * algebraMap B _ T ^ m - algebraMap B _ s ∈ (I ^ e).map (algebraMap B (Bdry I T)) := by
  have (K : Ideal (Localization.Away T)) (x : AdicCompletion K (Localization.Away T)) : ∃ y : Localization.Away T, x - algebraMap _ _ y ∈ (K ^ e).map (algebraMap _ (AdicCompletion K (Localization.Away T))) := by
    obtain ⟨y, h⟩ := Submodule.Quotient.mk_surjective _ (x.val e)
    have := (AdicCompletion.pow_smul_top_eq_ker_eval (M := Localization.Away T) (n := e) K.fg_of_isNoetherianRing).ge (x := x - algebraMap _ _ y) (LinearMap.sub_mem_ker_iff.2 h.symm)
    rw [Ideal.smul_top_eq_map] at this
    exact ⟨y, this⟩
  obtain ⟨y, h : x - Bdry.ofAway I T y ∈ Ideal.map (Bdry.ofAway I T) _⟩ := this _ x
  rw [← Ideal.map_pow, Ideal.map_map] at h
  obtain ⟨m, s, q⟩ := IsLocalization.Away.surj T y
  exact ⟨m, s, by rw [← Bdry.ofAway_algebraMap I T s, ← q, map_mul, map_pow, Bdry.ofAway_algebraMap, ← sub_mul]; exact Ideal.mul_mem_right _ _ h⟩
theorem dense (e : ℕ) (x : 𝕆 R) : ∀ᶠ m : ℕ in atTop, ∃ s, x * of R X ^ m - of R s ∈ (maximalIdeal R ^ e).map (algebraMap R _) := by
  obtain ⟨m, s, h : x * of R X ^ m - of R s ∈ Ideal.map (of R) _⟩ := bdry_dense _ _ e x
  rw [← Ideal.map_pow, Ideal.map_map] at h
  refine eventually_atTop.2 ⟨m, fun n l => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨s * X ^ n, by rw [pow_add, map_mul, map_pow, ← mul_assoc, ← sub_mul]; exact Ideal.mul_mem_right _ _ h⟩
theorem dense' (e : ℕ) (x : 𝕆 R) (k : ℤ) : ∃ (m l : ℕ) (s : R⟦X⟧), k + m = l ∧ x * of R X ^ m - of R s ∈ (maximalIdeal R ^ e).map (algebraMap R _) :=
  let ⟨m, ⟨s, h⟩, _⟩ := ((dense e x).and (eventually_ge_atTop k.natAbs)).exists; ⟨m, (k + m).toNat, s, by omega, h⟩

theorem exists_ringHom_laurentSeries_coeff_eq (le : maximalIdeal R ^ e ≤ J) : ∃ F : 𝕆 R →+* (R ⧸ J)⸨X⸩, (∀ s, F (of R s) = s.map (Ideal.Quotient.mk J)) ∧
    ∀ {x k s} {m l : ℕ}, k + m = (l : ℤ) → x * of R X ^ m - of R s ∈ J.map (algebraMap R _) → (F x).coeff k = Ideal.Quotient.mk J (s.coeff l) := by
  let φ := (HahnSeries.ofPowerSeries ℤ _).comp (PowerSeries.map (Ideal.Quotient.mk J))
  have k (r) (m : r ∈ J) : φ (C r) = 0 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem.2 m]
  have z : (maximalIdeal R).map (φ.comp C) ^ e = ⊥ := by rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]; exact le.trans k
  have : IsAdicComplete ((maximalIdeal R).map (φ.comp C)) (R ⧸ J)⸨X⸩ :=
    { haus' x h := by simpa [z] using h e
      prec' f h := ⟨f e, fun n => (le_total n e).elim h fun l => by rw [show f e = f n by simpa [z] using h l]; exact .rfl⟩ }
  obtain ⟨F, h⟩ := exists_lift _ φ (fun _ => Ideal.mem_map_of_mem (φ.comp C)) (.of_mul_eq_one (HahnSeries.single (-1) 1) (by simp [φ]))
  refine ⟨F, h, fun {x j s m l} q d => ?_⟩
  have := (RingHom.sub_mem_ker_iff F).1 ((Ideal.map_le_iff_le_comap (f := algebraMap R _) (K := RingHom.ker F)).2 (fun r m => (h (C r)).trans (k r m)) d)
  rw [map_mul, ← map_pow, h, h, show φ (X ^ m) = HahnSeries.single (m : ℤ) 1 by simp [φ]] at this
  have := congrArg (·.coeff (j + m)) this
  simp only [HahnSeries.coeff_mul_single_add] at this
  simpa [q, φ] using this

theorem coeff_spec {x : 𝕆 R} {k : ℤ} {m l : ℕ} {s} (q : k + m = l) (h : x * of R X ^ m - of R s ∈ (maximalIdeal R ^ e).map (algebraMap R _)) :
    coeff k x - s.coeff l ∈ maximalIdeal R ^ e := by
  refine Classical.epsilon_spec (p := fun c => ∀ (e m l : ℕ) (s : R⟦X⟧), k + m = l →
    x * of R X ^ m - of R s ∈ (maximalIdeal R ^ e).map (algebraMap R _) → c - s.coeff l ∈ maximalIdeal R ^ e) ?_ e m l s q h
  choose m l s q h using fun e => dense' e x k
  choose F _ hF using fun e : ℕ => exists_ringHom_laurentSeries_coeff_eq (le_refl (maximalIdeal R ^ e))
  obtain ⟨c, hc⟩ := Iwasawa.Adic.exists_lim (maximalIdeal R) (fun e => (s e).coeff (l e)) fun a b le =>
    Ideal.Quotient.eq.1 ((hF a (q a) (h a)).symm.trans (hF a (q b) (Ideal.map_mono (Ideal.pow_le_pow_right le) (h b))))
  exact ⟨c, fun e _ _ _ a b => Ideal.Quotient.eq.1 (((hF e (q e) (h e)).trans (Ideal.Quotient.eq.2 (hc e))).symm.trans (hF e a b))⟩

theorem exists_laurentSeries_quotient_hom (le : maximalIdeal R ^ e ≤ J) : ∃ F : 𝕆 R →+* (R ⧸ J)⸨X⸩, (∀ s, F (of R s) = s.map (Ideal.Quotient.mk J)) ∧ ∀ x k, Ideal.Quotient.mk J (coeff k x) = (F x).coeff k :=
  (exists_ringHom_laurentSeries_coeff_eq le).imp fun _ h => ⟨h.1, fun x k => let ⟨_, _, _, a, b⟩ := dense' e x k; (Ideal.Quotient.eq.2 (le (coeff_spec a b))).trans (h.2 a (Ideal.map_mono le b)).symm⟩

theorem lin (k) : IsLinearMap R (coeff (R := R) k) := by
  constructor <;> refine fun x y => sep fun I e le => ?_ <;> obtain ⟨F, a, b⟩ := exists_laurentSeries_quotient_hom le
  · simp [b]
  · rw [Algebra.smul_def, ← ofC]; simp [a, b]
theorem coeff_sub (k) (x y : 𝕆 R) : coeff k (x - y) = coeff k x - coeff k y := (lin (R := R) k).map_sub x y
theorem coeffOf (k s) : coeff k (of R s) = if 0 ≤ k then s.coeff k.toNat else 0 := sep fun I e le => by
  obtain ⟨F, a, b⟩ := exists_laurentSeries_quotient_hom le
  rw [b, a, PowerSeries.coeff_coe]; cases k <;> simp [Int.negSucc_lt_zero, (Int.natCast_nonneg _).not_gt]
theorem coeff_shift (k) (m : ℕ) (x) : coeff k (x * of R X ^ m) = coeff (k - m) x := sep fun I e le => by
  obtain ⟨F, a, b⟩ := exists_laurentSeries_quotient_hom le
  simp [a, b, HahnSeries.coeff_mul_single]
theorem coeff_mem {x : 𝕆 R} (h : x ∈ J.map (algebraMap R _)) (k) : coeff k x ∈ J :=
  Submodule.smul_induction_on ((Ideal.smul_top_eq_map J).ge h) (fun r m x _ => (lin k).2 r x ▸ J.mul_mem_right _ m) fun x y a b => (lin k).1 x y ▸ J.add_mem a b
theorem coeffMap (k x) : coeff k (𝕆.map f x) = f (coeff k x) := sep fun I e le => by
  obtain ⟨m, l, s, a, b⟩ := dense' e x k
  have c := Iwasawa.pow_le_comap (map_maximalIdeal_le f) e
  have := (Ideal.map_le_iff_le_comap (K := ((maximalIdeal R' ^ e).map (algebraMap R' _)).comap (𝕆.map f))).2
    (fun r m => by simpa [mapAlg] using Ideal.mem_map_of_mem (algebraMap R' (𝕆 R')) (Ideal.mem_comap.1 (c m))) b
  simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, mapOf, PowerSeries.map_X] at this
  exact Ideal.Quotient.eq.2 (le (by simpa using sub_mem (coeff_spec a this) (Ideal.mem_comap.1 (c (coeff_spec a b)))))
theorem tends (x : 𝕆 R) (e : ℕ) : ∃ a, ∀ k < a, coeff k x ∈ maximalIdeal R ^ e :=
  let ⟨F, _, b⟩ := exists_laurentSeries_quotient_hom (le_refl (maximalIdeal R ^ e)); ⟨(F x).order, fun k l => Ideal.Quotient.eq_zero_iff_mem.1 ((b x k).trans (HahnSeries.coeff_eq_zero_of_lt_order l))⟩

theorem mem_open (le : maximalIdeal R ^ e ≤ J) {x : 𝕆 R} (h : ∀ k, coeff k x ∈ J) : x ∈ J.map (algebraMap R _) := by
  obtain ⟨m, s, d⟩ := (dense e x).exists
  replace d := Ideal.map_mono le d
  refine (Ideal.mul_unit_mem_iff_mem _ (isUnit_of_X.pow m)).1 ((Submodule.sub_mem_iff_left _ ?_).1 d)
  replace h (n : ℕ) : s.coeff n ∈ J := by simpa [coeff_sub, coeff_shift, coeffOf, J.sub_mem_iff_right (h _)] using coeff_mem d n
  obtain ⟨r, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  choose c e using fun d => (Submodule.mem_span_range_iff_exists_fun R).1 (h d)
  rw [show s = ∑ i, .mk (c · i) * C (a i) by ext d; simp [← e], map_sum]
  exact sum_mem fun i _ => by rw [map_mul, ofC]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Submodule.subset_span ⟨i, rfl⟩))

variable (R) in
theorem isMax : ((maximalIdeal R).map (algebraMap R (𝕆 R))).IsMaximal := by
  obtain ⟨F, a, b⟩ := exists_laurentSeries_quotient_hom (pow_one (maximalIdeal R)).le
  have s : Function.Surjective F := fun y => by
    obtain ⟨m, s, q⟩ := IsLocalization.Away.surj (X : (R ⧸ maximalIdeal R)⟦X⟧) y
    obtain ⟨s, rfl⟩ := PowerSeries.map_surjective _ Ideal.Quotient.mk_surjective s
    obtain ⟨x, e⟩ := (isUnit_of_X.pow m).dvd (a := of R s)
    exact ⟨x, ((isUnit_of_X.pow m).map F).mul_left_cancel (by rw [← map_mul, ← e, map_pow, a, a, PowerSeries.map_X, mul_comm]; exact q.symm)⟩
  have : (maximalIdeal R).map (algebraMap R (𝕆 R)) = RingHom.ker F := Ideal.ext fun x => (Iff.intro coeff_mem (mem_open (pow_one _).le)).trans <| by
    simp only [RingHom.mem_ker, HahnSeries.ext_iff, funext_iff, ← b, HahnSeries.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  let _ := Ideal.Quotient.field (maximalIdeal R)
  exact this ▸ RingHom.ker_isMaximal_of_surjective F s
scoped instance cnl : IsCNL (𝕆 R) :=
  let M := (maximalIdeal R).map (algebraMap R (𝕆 R))
  have m : M.IsMaximal := isMax R
  have c : IsAdicComplete (((maximalIdeal R).map C).map (of R)) (𝕆 R) := Bdry.isAdicComplete X (Ideal.fg_of_isNoetherianRing _)
  have c : IsAdicComplete M (𝕆 R) := by rwa [Ideal.map_map] at c
  have := isLocalRing_of_isAdicComplete_maximal M
  let _ := Ideal.Quotient.field M
  { isNoetherianRing := isNoetherianRing_of_isAdicComplete (I := M) ((Ideal.fg_of_isNoetherianRing _).map _), isAdicComplete := eq_maximalIdeal m ▸ c }
theorem max_eq : maximalIdeal (𝕆 R) = (maximalIdeal R).map (algebraMap R _) := (eq_maximalIdeal (isMax R)).symm
theorem memMap {x : 𝕆 R} : x ∈ J.map (algebraMap R _) ↔ ∀ k, coeff k x ∈ J := ⟨coeff_mem, fun h => closed fun I e a b => sup_le a b <| by
  rw [max_eq, ← Ideal.map_pow, ← Ideal.map_sup]; exact mem_open le_sup_right fun k => Ideal.mem_sup_left (h k)⟩
theorem ext_coeff₂ {x y : 𝕆 R} (h : ∀ k, coeff k x = coeff k y) : x = y := by
  simpa [sub_eq_zero] using (memMap (J := ⊥) (x := x - y)).2 (by simp [coeff_sub, h])
theorem localMap : IsLocalHom (𝕆.map f) := ((local_hom_TFAE _).out 1 4).2 <| show _ ≤ _ from fun x m => by
  rw [Ideal.mem_comap]
  rw [max_eq, memMap] at m ⊢
  exact fun k => coeffMap f k x ▸ map_nonunit f _ (m k)
theorem unitOf {s : R⟦X⟧} : IsUnit (of R s) ↔ s.map (residue R) ≠ 0 := by
  rw [← notMem_maximalIdeal, not_iff_not, max_eq, memMap]
  simp only [PowerSeries.ext_iff, PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, coeffOf]
  exact ⟨fun h n => by simpa using h n, fun h k => by split; exacts [h _, zero_mem _]⟩
theorem unique (φ : R⟦X⟧ →+* R') (l : IsLocalHom (φ.comp C)) (u : IsUnit (φ X)) : ∃! e : 𝕆 R →+* R', e.comp (of R) = φ := by
  refine existsUnique_of_exists_of_unique ((exists_lift _ φ (map_nonunit (φ.comp C)) u).imp fun _ h => RingHom.ext h) fun F F' a b => RingHom.ext fun x => sep fun I e le => ?_
  obtain ⟨m, s, d⟩ := (dense e x).exists
  have k {F : 𝕆 R →+* R'} (a : F.comp (of R) = φ) : F x * φ X ^ m - φ s ∈ I := by
    have c := Iwasawa.pow_le_comap (map_maximalIdeal_le (φ.comp C)) e
    subst a
    simpa using (Ideal.map_le_iff_le_comap (K := I.comap F)).2 (fun r m => le (c m)) d
  rw [Ideal.Quotient.eq, ← I.mul_unit_mem_iff_mem (u.pow m)]
  convert sub_mem (k a) (k b) using 1; ring
theorem exists_iff' {c : ℤ → R} : (∃ x, ∀ k, coeff k x = c k) ↔ ∀ e : ℕ, ∀ᶠ k in atBot, c k ∈ maximalIdeal R ^ e := by
  refine ⟨fun ⟨x, h⟩ e => let ⟨a, b⟩ := tends x e; (eventually_lt_atBot a).mono fun k l => h k ▸ b k l, fun h => ?_⟩
  have (e : ℕ) : ∃ x, ∀ k, coeff k x - c k ∈ maximalIdeal R ^ e := by
    obtain ⟨a, b⟩ := eventually_atBot.1 (h e)
    obtain ⟨x, q⟩ := (isUnit_of_X.pow a.natAbs).dvd (a := of R (.mk fun n => c (n - a.natAbs)))
    refine ⟨x, fun k => ?_⟩
    have := congrArg (coeff (k + a.natAbs)) q
    rw [mul_comm, coeff_shift, add_sub_cancel_right, coeffOf, PowerSeries.coeff_mk] at this
    rw [← this]; split_ifs with l
    · rw [Int.toNat_of_nonneg l]; simp
    · simpa using b k (by omega)
  choose x hx using this
  obtain ⟨y, hy⟩ := Iwasawa.Adic.exists_lim (maximalIdeal _) x fun a b l => by
    rw [max_eq, ← Ideal.map_pow, memMap]; intro k; simpa [coeff_sub] using sub_mem (hx a k) (Ideal.pow_le_pow_right l (hx b k))
  simp only [max_eq, ← Ideal.map_pow, memMap, coeff_sub] at hy
  exact ⟨y, fun k => sep fun I e le => Ideal.Quotient.eq.2 (le (by simpa using sub_mem (hx e k) (hy e k)))⟩
theorem coeffMul {x y : 𝕆 R} {a b : ℤ} (hx : ∀ k < a, coeff k x ∈ J) (hy : ∀ k < b, coeff k y ∈ J) (k) :
    coeff k (x * y) - ∑ i ∈ .Icc a (k - b), coeff i x * coeff (k - i) y ∈ J := closed fun I e l le => by
  obtain ⟨F, -, h⟩ := exists_laurentSeries_quotient_hom le
  have z {x k} (m : coeff k x ∈ J) : (F x).coeff k = 0 := h x k ▸ Ideal.Quotient.eq_zero_iff_mem.2 (l m)
  simp only [← Ideal.Quotient.eq, map_sum, map_mul, h, HahnSeries.coeff_mul]
  refine Finset.sum_of_injOn Prod.fst (fun i m j n e => ?_) (fun i m => ?_) (fun i _ m => ?_) fun i m => ?_
  · simp at m n; exact Prod.ext e (by omega)
  · simp at m ⊢; have := mt (z ∘ hx _) m.1; have := mt (z ∘ hy _) m.2.1; omega
  · by_contra n; exact m ⟨(i, k - i), by simp [left_ne_zero_of_mul n, right_ne_zero_of_mul n], rfl⟩
  · simp at m; simp [← m.2.2]
theorem flat : Module.Flat R (𝕆 R) := by
  have : Module.Flat R R⟦X⟧ :=
    have := Module.Flat.trans R (MvPolynomial Unit R) (AdicCompletion (MvPolynomial.idealOfVars Unit R) (MvPolynomial Unit R))
    have : IsScalarTower R (MvPolynomial Unit R) (MvPowerSeries Unit R) := .of_algebraMap_eq fun r => by simp [MvPowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply]; rfl
    .of_linearEquiv ((MvPowerSeries.toAdicCompletionAlgEquiv Unit R).restrictScalars R).toLinearEquiv
  have c (K : Ideal (Localization.Away (X : R⟦X⟧))) := RingHom.flat_algebraMap_iff.2 (AdicCompletion.flat_of_isNoetherian K)
  have c : (Bdry.ofAway ((maximalIdeal R).map (C (R := R))) X).Flat := c _
  exact RingHom.flat_algebraMap_iff.1 (((RingHom.flat_algebraMap_iff.2 this).comp (RingHom.flat_algebraMap_iff.2 inferInstance)).comp c)

end ArtinAllFields.EF.MC.BoundaryRing₂
