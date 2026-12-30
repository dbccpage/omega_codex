import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagSmoothness.SplitToExtension
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ExchangeFrameAlgebra
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open scoped Classical ArtinAllFields.EF.Smo

theorem exists_fin {T A S : Type} [CommRing A] [CommRing S] [IsNoetherianRing A] [IsNoetherianRing S] (x : T → A) (y : T → S) :
    ∃ (a : ℕ) (τ : Fin a → T), (∀ t, x t ∈ Ideal.span (Set.range (x ∘ τ))) ∧ ∀ t, y t ∈ Ideal.span (Set.range (y ∘ τ)) := by
  have one {A : Type} [CommRing A] [IsNoetherianRing A] (x : T → A) : ∃ s : Finset T, ∀ t, x t ∈ Ideal.span (x '' s) := by
    obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) (Set.range x)).1 (IsNoetherian.noetherian _)
    obtain ⟨s', hs'⟩ := Finset.subset_set_image_iff.1 (Set.image_univ (f := x) ▸ hs)
    refine ⟨s', fun t => ?_⟩
    have : x t ∈ Submodule.span A (Set.range x) := Submodule.subset_span ⟨t, rfl⟩
    rw [e, ← hs'.2, Finset.coe_image] at this
    exact this
  obtain ⟨s, hs⟩ := one x
  obtain ⟨s', hs'⟩ := one y
  refine ⟨_, fun l => ((s ∪ s').equivFin.symm l).1, fun t => Ideal.span_mono ?_ (hs t), fun t => Ideal.span_mono ?_ (hs' t)⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(s ∪ s').equivFin ⟨a, Finset.mem_union_left _ ha⟩, by simp⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(s ∪ s').equivFin ⟨a, Finset.mem_union_right _ ha⟩, by simp⟩

theorem jac_of_blow {T A S : Type} [CommRing A] [CommRing S] [IsCNL A] [IsCNL S] (f : S →+* A) (𝔮 : Ideal A) [𝔮.IsPrime]
    (u : S) (hu : f u ∉ 𝔮) (x : T → A) (y : T → S) (hx : ∀ t, x t ∈ maximalIdeal A) (hxy : ∀ t, f u * x t = f (y t))
    (gen : ∀ a, ∃ s, a - f s ∈ Ideal.span (Set.range x))
    (univ : ∀ (a : ℕ) (K : Ideal (Smo.PS a S)) [IsCNL (Smo.PS a S ⧸ K)], (∀ z, Ideal.Quotient.mk K (.C u) * z = 0 → z = 0) →
      (∀ t, ∃ z ∈ maximalIdeal _, Ideal.Quotient.mk K (.C u) * z = Ideal.Quotient.mk K (.C (y t))) →
      ∃ ψ : A →+* Smo.PS a S ⧸ K, IsLocalHom ψ ∧ ∀ s, ψ (f s) = Ideal.Quotient.mk K (.C s)) : Jacobian f 𝔮 := by
  obtain ⟨a, τ, h1, h2⟩ := exists_fin x y
  obtain ⟨π, πc, πx⟩ := Smo.ev f (maximalIdeal A) (x ∘ τ) fun l => hx _
  have e : (Ideal.span (.range MvPowerSeries.X)).map π = Ideal.span (Set.range (x ∘ τ)) := by
    rw [Ideal.map_span, ← Set.range_comp, show π ∘ MvPowerSeries.X = x ∘ τ from funext πx]
  have surj : Function.Surjective π := by
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span (.range MvPowerSeries.X)) π (haus := ?_)
      (Ideal.Quotient.mk_surjective.forall.2 fun b => ?_)
    · rw [e]
      exact .of_isLocalRing _ _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
        (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => hx _)))
    · obtain ⟨s, hs⟩ := gen b
      refine ⟨.C s, (Ideal.Quotient.eq.2 ?_).symm⟩
      rw [e, πc]
      exact Ideal.span_le.2 (Set.range_subset_iff.2 h1) hs
  let eq : Fin a → Smo.PS a S := fun l => .C u * .X l - .C (y (τ l))
  have z (l) : π (eq l) = 0 := by simp only [eq, map_sub, map_mul, πc, πx, Function.comp, hxy, sub_self]
  refine ⟨a, a, π, eq, fun l => CompatibilityTheory.MvPowerSeries.pderiv S l, surj, RingHom.ext πc, z, ?_, ?_⟩
  · have pr : (𝔮.comap π).IsPrime := Ideal.IsPrime.comap π
    set K := sat (Ideal.span (Set.range eq)) (𝔮.comap π) with hK
    have l : K ≤ 𝔮.comap π := sat_le pr (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by
      show π (eq l) ∈ 𝔮
      rw [z]; exact zero_mem _)) le_rfl
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top pr.ne_top l)
    have : IsCNL (Smo.PS a S ⧸ K) := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
    have nz (z : Smo.PS a S ⧸ K) (h : Ideal.Quotient.mk K (.C u) * z = 0) : z = 0 := by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Smo.sat_cancel (by rwa [Ideal.mem_comap, πc]) h)
    have eK (l) : Ideal.Quotient.mk K (.C u) * Ideal.Quotient.mk K (.X l) = Ideal.Quotient.mk K (.C (y (τ l))) := by
      rw [← map_mul]; exact Ideal.Quotient.eq.2 (le_sat pr (Ideal.subset_span ⟨l, rfl⟩))
    obtain ⟨ψ, lψ, hψ⟩ := univ a K nz fun t => by
      have : Ideal.span (Set.range (y ∘ τ)) ≤ Ideal.comap ((Ideal.Quotient.mk K).comp MvPowerSeries.C)
          (Ideal.span {Ideal.Quotient.mk K (.C u)} * maximalIdeal _) := by
        refine Ideal.span_le.2 (Set.range_subset_iff.2 fun l => ?_)
        exact Ideal.mem_comap.2 (Ideal.mem_span_singleton_mul.2 ⟨_, Smo.X_mem Ideal.Quotient.mk_surjective l, eK l⟩)
      exact Ideal.mem_span_singleton_mul.1 (Ideal.mem_comap.1 (this (h2 t)))
    intro r hr
    have := Smo.ps_ext (Ideal.Quotient.mk K) (ψ.comp π) (Smo.X_mem Ideal.Quotient.mk_surjective)
      (fun s => by rw [RingHom.comp_apply, πc, hψ]) (fun l => by
        rw [← sub_eq_zero]
        refine nz _ ?_
        rw [mul_sub, eK, RingHom.comp_apply, πx, ← hψ, ← hψ, ← map_mul, Function.comp, hxy, sub_self]) r
    rw [RingHom.comp_apply, RingHom.mem_ker.1 hr, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · have : (Matrix.of fun i k => CompatibilityTheory.MvPowerSeries.pderiv S i (eq k)) = Matrix.diagonal fun _ => (.C u : Smo.PS a S) := by
      ext1 i k
      by_cases h : i = k <;> simp [eq, MvPowerSeries.pderiv_X, MvPowerSeries.pderiv_C, h, Pi.single_apply, Matrix.diagonal_apply, eq_comm]
    rw [this, Matrix.det_diagonal, Finset.prod_const, map_pow, πc]
    exact fun m => hu (Ideal.IsPrime.mem_of_pow_mem ‹_› _ m)

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n c m : ℕ} {W : Set (WildPrime F)}

theorem erase_t (Z : WildPrime F → Set ℕ) (j) : erase O n Z ((uL O F n).t j) = (uL O F n).t j := congrArg (·.t j) (map_erase (O := O) Z)
theorem erase_δ (Z : WildPrime F → Set ℕ) (v g i) : erase O n Z ((uL O F n).δ v g i) = (uL O F n).δ v g i :=
  congrArg (·.δ v g i) (map_erase (O := O) Z)
theorem erase_y (Z : WildPrime F → Set ℕ) (v g) (i k : Fin (n + 1)) :
    erase O n Z (((uL O F n).c v g).y i k) = if Across (Z v) i k then 0 else ((uL O F n).c v g).y i k :=
  congrArg (fun P => (P.c v g).y i k) (map_erase (O := O) Z)
theorem map_exchangeScalar {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (ζ : R) (t : Fin n → R) :
    f (xU c m ζ t) = xU c m (f ζ) (f ∘ t) := by simp [xU]
theorem erase_xUnit (Z : WildPrime F → Set ℕ) (ζ : O) : erase O n Z (xUnit O n c m ζ) = xUnit O n c m ζ := by
  simp [xUnit, erase_t]
theorem avoids_erase (Z : WildPrime F → Set ℕ) {𝔭 : Ideal (𝕃 O F n)} (h : (uL O F n).Avoids O 1 𝔭) :
    (uL O F n).Avoids O 1 (𝔭.comap (erase O n Z)) := by
  simpa only [Par.Avoids, Ideal.mem_comap, map_sub, map_mul, erase_δ, FlaggedLoci.map_epow] using h

theorem loc_le_ker {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] {𝔠 : Cond F} :
    𝔠.loc O n ≤ RingHom.ker f ↔ IsLoc ((uL O F n).map f) ∧ ∀ r, 𝔠.Eqn O ((uL O F n).map f) r → r = 0 := by
  rw [Cond.loc, sup_le_iff, locs_le_ker_iff_isLoc, ← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, Cond.ideal, Ideal.span_eq_bot]; rfl

theorem rel_le_ker {B : Type} [CommRing B] [Algebra O B] (f : 𝕃 O F n →ₐ[O] B) (ζ : O) :
    Ideal.span (relSet c m W (algebraMap O _ ζ) (uL O F n)) ≤ RingHom.ker f ↔
      ∀ r ∈ relSet c m W (algebraMap O _ ζ) ((uL O F n).map f), r = 0 := by
  have e (v g i k) : f (rel c m (xU c m (algebraMap O _ ζ) (uL O F n).t) ((uL O F n).c v g).y i k) =
      rel c m (xU c m (algebraMap O _ ζ) ((uL O F n).map f).t) (((uL O F n).map f).c v g).y i k := by
    simp [rel, xU]
  rw [Ideal.span_le]
  constructor
  · rintro H _ ⟨v, hv, g, i, k, a, a', rfl⟩
    rw [← e]; exact H ⟨v, hv, g, i, k, a, a', rfl⟩
  · rintro H _ ⟨v, hv, g, i, k, a, a', rfl⟩
    exact (e v g i k).trans (H _ ⟨v, hv, g, i, k, a, a', rfl⟩)

theorem etale (h : c + 2 * m + 1 ≤ n) {𝔠 : Cond F} (V : 𝔠.Valid n) (f1 : F.F1) (ht : ∀ v ∈ W, v ∉ 𝔠.tie)
    (hc : ∀ v ∈ W, ∀ j ∈ 𝔠.cut v, j < c ∨ c + 2 * m < j) (hb : ∀ v ∈ W, ∀ j, j + 1 = c ∨ j = c + 2 * m + 1 → j ∈ 𝔠.cut v)
    (ζ : O) {𝔮 : Ideal (𝕃 O F n)} (q : 𝔮.IsPrime)
    (l : 𝔠.loc O n ⊔ Ideal.span (relSet c m W (algebraMap O _ ζ) (uL O F n)) ≤ 𝔮) (av : (uL O F n).Avoids O 1 𝔮)
    (hu : xUnit O n c m ζ ∉ 𝔮) : SmoothAt (erase O n (intervalBoundary c m W)) (Cond.loc O n { 𝔠 with cut := 𝔠.cut ⊔ intervalBoundary c m W })
      (𝔠.loc O n ⊔ Ideal.span (relSet c m W (algebraMap O _ ζ) (uL O F n))) 𝔮 := by
  have H := V.smooth_erase f1 q (le_sup_left.trans l) av (intervalBoundary c m W) fun v hv => .inl fun j hj => absurd hv (ht v hj.1)
  set I := 𝔠.loc O n ⊔ Ideal.span (relSet c m W (algebraMap O _ ζ) (uL O F n)) with hI
  set I₃ := Cond.loc O n { 𝔠 with cut := 𝔠.cut ⊔ intervalBoundary c m W } with hI₃
  set f := erase O n (intervalBoundary c m W) with hf
  have := H.cnl
  have := H.isCompleteNoetherianLocal_quotient₄
  have : IsCNL (𝕃 O F n ⧸ I) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left l q
  have le : I₃ ≤ I.comap f := H.le.trans (Ideal.comap_mono le_sup_left)
  have pr : (𝔮.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime l
  have lI : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have lI₃ : IsLocalHom (Ideal.Quotient.mk I₃) := .of_surjective _ Ideal.Quotient.mk_surjective
  have fq (r) : Ideal.quotientMap I f.toRingHom le (Ideal.Quotient.mk I₃ r) = Ideal.Quotient.mk I (f r) := rfl
  let T := {x : (Σ v : WildPrime F, Dec v.1) × Fin (n + 1) × Fin (n + 1) // x.1.1 ∈ W ∧ InFrameInterval c m (up x.1.1.1) x.2.1 ∧ InFrameInterval c m (!up x.1.1.1) x.2.2}
  let Y (v g) := ((uL O F n).c v g).y
  have ne (t : T) : t.1.2.1 ≠ t.1.2.2 := fun e => not_in_both t.2.2.1 (e ▸ t.2.2.2)
  have YX (v g i k) (ne : i ≠ k) : Y v g i k = Ser.X O (.c v g (.y i k)) := by simp [Y, uL, Loc.of, ElementCoordinate.of, ne]
  refine ⟨‹_›, q, l, le, jac_of_blow (T := T) _ _ (Ideal.Quotient.mk I₃ (xUnit O n c m ζ)) ?_
    (fun t => Ideal.Quotient.mk I (Y t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2))
    (fun t => Ideal.Quotient.mk I₃ (dl c m (up t.1.1.1.1) (Y t.1.1.1 t.1.1.2) t.1.2.1 t.1.2.2)) (fun t => ?_) ?_ ?_ ?_⟩
  · rw [fq, hf, erase_xUnit, Ideal.mem_quotient_iff_mem l]; exact hu
  · rw [YX _ _ _ _ (ne t)]; exact map_nonunit (Ideal.Quotient.mk I) _ (Ser.X_mem _)
  · rintro ⟨⟨⟨v, g⟩, i, k⟩, hv, a, a'⟩
    dsimp only at hv a a' ⊢
    have si := exchange_val_cases h i
    have sk := exchange_val_cases h k
    have n1 : ¬ Across (intervalBoundary c m W v) (exchangeIndexMap c m i) k := by
      rintro ⟨j, ⟨-, rfl⟩, e⟩
      generalize up v.1 = b at *
      cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at * <;> omega
    have n2 : ¬ Across (intervalBoundary c m W v) i (exchangeIndexMap c m k) := by
      rintro ⟨j, ⟨-, rfl⟩, e⟩
      generalize up v.1 = b at *
      cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at * <;> omega
    rw [fq, fq, hf, erase_xUnit, dl, Matrix.of_apply, if_pos ⟨a, a'⟩, map_sub, erase_y, erase_y, if_neg n1, if_neg n2, ← map_mul,
      eq_comm, Ideal.Quotient.eq]
    have : rel c m (xU c m (algebraMap O _ ζ) (uL O F n).t) (Y v g) i (exchangeIndexMap c m k) ∈ I :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨v, hv, g, i, _, a, (in_exchangeIndexMap_iff h _ _).2 a', rfl⟩)
    rw [rel, exchange_exchange_eq_self h] at this
    exact this
  · intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk I₃ r, ?_⟩
    rw [fq, ← map_sub, ← Ideal.mem_comap]
    have : IsLocalHom (AlgHom.id O (𝕃 O F n)) := Ser.isLocalHom_ser _
    refine Ser.sub_mem (AlgHom.id O _) f (fun b => ?_) r
    have e : f (Ser.X O b) = (er (intervalBoundary c m W) (uL O F n)).co b := by
      rw [← map_erase, Rep.loc_co_map, uL, Rep.loc_co_of]
    rw [e, AlgHom.id_apply]
    rcases er_co_eq_or_eq_zero (intervalBoundary c m W) (uL O F n) b with e' | ⟨e', v, g, i, k, rfl, ac⟩
    · rw [e', uL, Rep.loc_co_of, sub_self]; exact zero_mem _
    rw [e', sub_zero, ← YX v g i k fun e => FlaggedLoci.across_ne ac (congrArg _ e), Ideal.mem_comap]
    obtain ⟨j, ⟨hv, rfl⟩, ac⟩ := ac
    by_cases a : InFrameInterval c m (up v.1) i ∧ InFrameInterval c m (!up v.1) k
    · exact Ideal.subset_span ⟨⟨⟨⟨v, g⟩, i, k⟩, hv, a⟩, rfl⟩
    suffices Y v g i k ∈ I by rw [Ideal.Quotient.eq_zero_iff_mem.2 this]; exact zero_mem _
    refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
    by_cases o : Out (up v.1) i k
    · exact (Cond.Eqn.tri v g i k o).mem
    refine (Cond.Eqn.cut v g i k ?_).mem
    by_cases q1 : (i.1 ≤ c + 2 * m + 1 ↔ c + 2 * m + 1 < k.1)
    · exact ⟨_, hb v hv _ (.inr rfl), q1⟩
    generalize up v.1 = b at *
    have c0 : 0 < c := by cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a o <;> omega
    exact ⟨c - 1, hb v hv _ (.inl (by omega)), by
      cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a o <;> omega⟩
  · intro a K _ nz dv
    let g₀ : 𝕃 O F n →ₐ[O] Smo.PS a (𝕃 O F n ⧸ I₃) ⧸ K := (Ideal.Quotient.mkₐ O K).comp
      ((IsScalarTower.toAlgHom O (𝕃 O F n ⧸ I₃) (Smo.PS a (𝕃 O F n ⧸ I₃))).comp (Ideal.Quotient.mkₐ O I₃))
    have g0 (r) : g₀ r = Ideal.Quotient.mk K (.C (Ideal.Quotient.mk I₃ r)) := rfl
    have lK : IsLocalHom (Ideal.Quotient.mk K) := .of_surjective _ Ideal.Quotient.mk_surjective
    have lg : IsLocalHom g₀ := ⟨fun r u => by
      rw [g0] at u
      have := MvPowerSeries.isUnit_iff_constantCoeff.1 (lK.1 _ u)
      rw [MvPowerSeries.constantCoeff_C] at this
      exact lI₃.1 _ this⟩
    have lO : IsLocalHom (algebraMap O (Smo.PS a (𝕃 O F n ⧸ I₃) ⧸ K)) := ⟨fun r u => by
      rw [← g₀.commutes] at u
      exact (AnalyticLocalRing.loc (O := O) (B := 𝕃 O F n)).1 _ (lg.1 _ u)⟩
    obtain ⟨hP, hE⟩ := (loc_le_ker g₀ (𝔠 := { 𝔠 with cut := 𝔠.cut ⊔ intervalBoundary c m W })).1 fun r hr => by
      rw [RingHom.mem_ker, g0, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero, map_zero]
    set P := (uL O F n).map g₀ with hPd
    have uu : Ideal.Quotient.mk K (.C (Ideal.Quotient.mk I₃ (xUnit O n c m ζ))) = xU c m (algebraMap O _ ζ) P.t := by
      rw [← g0]; simp [xUnit, xU, P]
    rw [uu] at nz dv
    have ex (v g i k) : ∃ z ∈ maximalIdeal _, xU c m (algebraMap O _ ζ) P.t * z =
        if v ∈ W then dl c m (up v.1) (P.c v g).y i k else 0 := by
      by_cases a : v ∈ W ∧ InFrameInterval c m (up v.1) i ∧ InFrameInterval c m (!up v.1) k
      · obtain ⟨z, hz, e⟩ := dv ⟨⟨⟨v, g⟩, i, k⟩, a⟩
        refine ⟨z, hz, e.trans ?_⟩
        rw [← g0, if_pos a.1]
        simp [dl, a.2, P, Y]
      · refine ⟨0, zero_mem _, ?_⟩
        split_ifs with hv
        · rw [dl, Matrix.of_apply, if_neg fun e => a ⟨hv, e⟩, mul_zero]
        · exact mul_zero _
    choose X Xm hX using ex
    have mem (b : LCo F n) : (addX P fun v g => .of (X v g)).co b ∈ maximalIdeal _ := by
      have pm (b : LCo F n) : P.co b ∈ maximalIdeal _ := by rw [hPd, Rep.loc_co_map]; exact fun u => universalLocal_coord_mem_maximalIdeal b (lg.1 _ u)
      clear_value P
      rcases b with b | j | ⟨v, g, ⟨i, k⟩ | j⟩
      · exact pm (.par b)
      · exact pm (.t j)
      · convert add_mem (pm (.c v g (.y i k))) (Xm v g i k) using 1
        simp only [addX, Loc.co, ElementCoordinate.val, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]; ring
      · exact pm (.c v g (.e j))
    let φ := (addX P fun v g => .of (X v g)).hom O
    have eφ : (uL O F n).map φ = addX P fun v g => .of (X v g) := Loc.map_hom mem
    have lφ : IsLocalHom φ := (Ser.isLocalHom_iff φ).2 fun b => by rw [show φ (Ser.X O b) = _ from Ser.ev_X mem b]; exact mem b
    have kφ : I ≤ RingHom.ker φ := sup_le
      ((loc_le_ker φ).2 (by rw [eφ]; exact ⟨isLoc_addX h hb hP hE nz hX, eqn_addX ht hc hE nz hX⟩))
      ((rel_le_ker φ ζ).2 (by rw [eφ]; exact rel_addX h hb hE nz hX))
    have ec : φ.comp f = g₀ := by
      have : IsLocalHom (φ.comp f) := Rep.local_comp _ _
      rw [← Loc.hom_map (φ.comp f), ← Loc.hom_map g₀]
      congr 1
      have : (uL O F n).map (φ.comp f) = ((uL O F n).map f).map φ.toRingHom := rfl
      rw [this, hf, map_erase, map_eraseEntries]
      exact (congrArg (er (intervalBoundary c m W)) eφ).trans (er_midZ_addX_cancel hE nz hX)
    refine ⟨Ideal.Quotient.lift I φ.toRingHom fun r hr => kφ hr, ⟨Ideal.Quotient.mk_surjective.forall.2 fun r u => (lφ.1 r u).map _⟩,
      Ideal.Quotient.mk_surjective.forall.2 fun r => ?_⟩
    rw [fq, ← g0, ← ec]; rfl

end ArtinAllFieldsProofs.ExchangeFrameAlgebra
