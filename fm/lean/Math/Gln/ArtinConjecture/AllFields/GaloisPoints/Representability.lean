import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.LocalRingPoints
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}
  {A A' R R' : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing R'] {P : GPt F n R}

theorem IsLocPt.map [IsLocalRing R] [IsLocalRing R'] (h : IsLocPt b S P) (f : R →+* R') [IsLocalHom f] :
    IsLocPt b S (P.map f) :=
  ⟨h.1.map f (IsCont.jacobson_le f) f fun _ => rfl, map_natCast f p ▸ map_nonunit f _ h.2, fun c => by
    rw [GPt.coord_map, ← Univ.map_o f, ← map_sub]; exact map_nonunit f _ (h.3 c)⟩
theorem isNilPt_iff [IsLocalRing R] [IsArtinianRing R] : IsNilPt b S P ↔ IsLocPt b S P := by
  refine ⟨fun h => { h.1 with
    cont_y := fun i k => .of_isLocallyConstant (isCont_int_iff.1 (h.cont_y i k))
    cont_e := fun j => .of_isLocallyConstant (isCont_int_iff.1 (h.cont_e j))
    p_mem := h.2.not_isUnit, mem := fun c => (h.3 c).not_isUnit }, fun h => ?_⟩
  obtain ⟨m, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  exact Univ.nil_of_loc h (.id R) (e.le.trans bot_le)

instance : IsCNL (Y n b S) := by
  obtain ⟨⟨_, c, -, -⟩, m⟩ := Univ.good n b S
  have := isLocalRing_of_isAdicComplete_maximal (Univ.oIdeal b (upt n b S))
  rw [eq_maximalIdeal m] at c
  exact {}
variable (n b S) in
theorem Univ.oIdeal_universalPoint : Univ.oIdeal b (upt n b S) = maximalIdeal _ := eq_maximalIdeal (Univ.good n b S).2
instance : ResFin p (Y n b S) := by
  refine ⟨.of_surjective (fun a : Fin p => Ideal.Quotient.mk _ (a.1 : Y n b S)) ?_, (Univ.oIdeal_le.1 (Univ.oIdeal_universalPoint n b S).le).1⟩
  rintro ⟨y⟩
  exact ((Univ.good n b S).1.nat y).imp fun a h => (Ideal.Quotient.eq.2 (by rwa [ringJacobson_eq_maximalIdeal, ← Univ.oIdeal_universalPoint])).symm
instance Univ.isFFinite_Y : FFinite p (Y n b S) := Univ.isFFinite p _
theorem Y.exists_int (y : Y n b S) : ∃ a : ℤ, y - a ∈ maximalIdeal (Y n b S) :=
  let ⟨a, h⟩ := (Univ.good n b S).1.nat y; ⟨a.1, by rwa [Int.cast_natCast, ← Univ.oIdeal_universalPoint]⟩
variable (n b S) in
theorem isLocPt_universalPoint : IsLocPt b S (upt n b S) := by
  have sep := (Univ.good n b S).1.sep
  have o := Univ.oIdeal_le.1 (Univ.oIdeal_universalPoint n b S).le
  let ι := {K : Ideal (Y n b S) // IsNilPt b S ((upt n b S).map (Ideal.Quotient.mk K))}
  refine ⟨Univ.pt_of_sep (fun K : ι => Ideal.Quotient.mk K.1) (fun x y e => sub_eq_zero.1 (sep _ fun K N => Ideal.Quotient.eq.1 (e ⟨K, N⟩)))
    (fun K => K.2.1) fun u c => isCont_self_iff.2 fun m g => ?_, o.1, o.2⟩
  obtain ⟨K, l⟩ := chevalley (fun K : ι => K.1) (fun K L => ⟨⟨K.1 ⊓ L.1, Univ.nil_quot (fun i : Bool => Ideal.Quotient.mk (cond i L K).1) _
    (fun x => by simp only [Ideal.Quotient.eq_zero_iff_mem]; simp) fun i => (cond i L K).2⟩, inf_le_left, inf_le_right⟩)
    (eq_bot_iff.2 fun y h => sep y fun K N => (Submodule.mem_iInf _).1 h ⟨K, N⟩) m
  exact ((isCont_int_iff.1 (c K)).eventually_eq g).mono fun _ e => l (Ideal.Quotient.eq.1 e)
theorem Y.dense (y : Y n b S) (m : ℕ) :
    ∃ f : MvPolynomial (Coord F n) ℤ, y - MvPolynomial.aeval (upt n b S).coord f ∈ maximalIdeal (Y n b S) ^ m := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := (Univ.good n b S).1.dense (MvPolynomial.aeval (R := ℤ) (upt n b S).coord).toRingHom.range (fun c => ⟨.X c, by simp⟩) m y
  exact ⟨f, Univ.oIdeal_universalPoint n b S ▸ h⟩
theorem Univ.ext_of_pow {f g : Y n b S →+* R} (hf : ∃ m : ℕ, maximalIdeal _ ^ m ≤ RingHom.ker f) (h : (upt n b S).map f = (upt n b S).map g) : f = g := by
  obtain ⟨m, l⟩ := hf
  rw [← oIdeal_universalPoint] at l
  have l' : oIdeal b (upt n b S) ^ m ≤ RingHom.ker g := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, oIdeal_map] at l ⊢; rwa [← h]
  ext y
  obtain ⟨z, e, a⟩ := (good n b S).1.dense (f.eqLocus g) (fun c => by simpa using congrArg (·.coord c) h) m y
  rwa [(RingHom.sub_mem_ker_iff f).1 (l a), (RingHom.sub_mem_ker_iff g).1 (l' a)]
theorem Univ.max_pow_le {f : Y n b S →+* R} (h : IsNilPt b S ((upt n b S).map f)) : ∃ m : ℕ, maximalIdeal _ ^ m ≤ RingHom.ker f :=
  oIdeal_universalPoint n b S ▸ pow_le_ker (IsNoetherian.noetherian _) h

theorem IsLocPt.exists_hom [IsCNL R] (h : IsLocPt b S P) : ∃ f : Y n b S →+* R, IsLocalHom f ∧ (upt n b S).map f = P := by
  have N (m : ℕ) := Univ.nil_of_loc h (Ideal.Quotient.mk (maximalIdeal R ^ m)) Ideal.mk_ker.ge
  choose f e using fun m => Univ.exists_hom (N m)
  obtain ⟨f, e⟩ : ∃ f : Y n b S →+* R, (upt n b S).map f = P := by
    refine ⟨IsAdicComplete.liftRingHom (maximalIdeal R) f fun {m k} l => (Univ.ext_of_pow (Univ.max_pow_le (e m ▸ N m)) ?_).symm,
      Univ.ext_coord (congrFun (IsHausdorff.funext' (maximalIdeal R) fun m c => ?_))⟩
    · rw [Univ.map_comp, e, e]; rfl
    · simpa using congrArg (·.coord c) (e m)
  refine ⟨f, ((local_hom_TFAE f).out 1 3 rfl rfl).2 ?_, e⟩
  rw [← Univ.oIdeal_universalPoint, Univ.oIdeal_map, e]
  exact Univ.oIdeal_le.2 ⟨h.2, h.3⟩
theorem IsNilPt.exists_hom (h : IsNilPt b S P) :
    ∃ f : Y n b S →+* R, (∃ m : ℕ, maximalIdeal (Y n b S) ^ m ≤ RingHom.ker f) ∧ (upt n b S).map f = P :=
  let ⟨f, e⟩ := Univ.exists_hom h; ⟨f, Univ.max_pow_le (e ▸ h), e⟩
theorem Y.hom_ext [IsLocalRing R] [IsNoetherianRing R] {f g : Y n b S →+* R} [IsLocalHom f] [IsLocalHom g]
    (h : (upt n b S).map f = (upt n b S).map g) : f = g := by
  refine DFunLike.ext' (IsHausdorff.funext' (maximalIdeal R) fun m => RingHom.congr_fun (f := (Ideal.Quotient.mk _).comp f)
    (g := (Ideal.Quotient.mk _).comp g) (Univ.ext_of_pow (Univ.max_pow_le ?_) (by simp only [Univ.map_comp, h])))
  exact Univ.nil_of_loc ((isLocPt_universalPoint n b S).map f) (Ideal.Quotient.mk (maximalIdeal R ^ m)) Ideal.mk_ker.ge

theorem Y.exists_lift [Algebra (Y n b S) R] (h : IsPt b S (Y n b S) P) {N : Ideal R} (hN : N ≤ nilradical R)
    (e : ∀ c, P.coord c - algebraMap _ R ((upt n b S).coord c) ∈ N) :
    ∃ f : Y n b S →+* R, (upt n b S).map f = P ∧ ∀ y, f y - algebraMap _ R y ∈ N := by
  cases subsingleton_or_nontrivial R
  · exact ⟨algebraMap _ _, Univ.ext_coord fun _ => Subsingleton.elim _ _, by simp⟩
  obtain ⟨B, _, _, i, j, Q, _, ji, q, rfl⟩ := Univ.exists_local h hN e
  have ne : N.comap j ≠ ⊤ := Ideal.comap_ne_top _ (N.ne_top_iff_one.2 fun a => not_isNilpotent_one (hN a))
  have e' (c) : Q.coord c - i ((upt n b S).coord c) ∈ N.comap j := by simpa [ji] using e c
  have u := (isLocPt_universalPoint n b S).map i
  obtain ⟨f, _, rfl⟩ := IsLocPt.exists_hom ⟨q, u.2, fun c => by simpa using (maximalIdeal B).add_mem (le_maximalIdeal ne (e' c)) (u.3 c)⟩
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := N.comap j))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := N.comap j))
  have := Y.hom_ext (f := (Ideal.Quotient.mk (N.comap j)).comp f) (g := (Ideal.Quotient.mk _).comp i)
    (Univ.ext_coord fun c => by simpa using Ideal.Quotient.eq.2 (e' c))
  exact ⟨j.comp f, rfl, fun y => by simpa [ji] using Ideal.Quotient.eq.1 (RingHom.congr_fun this y)⟩
theorem Univ.der_zero (hp : IsNilpotent (p : R)) (f : Y n b S →+* R) {d} (hd : d ∈ Der f (Set.range (upt n b S).coord)) (y) : d y = 0 := by
  let _ := f.toAlgebra
  obtain ⟨N, fg, -, H⟩ := der_fg hp (toDer hd)
  refine IsCont.krull fg fun m => ?_
  obtain ⟨z, hz, a⟩ := (good n b S).1.dense (Algebra.adjoin ℤ (Set.range (upt n b S).coord)).toSubring (fun c => Algebra.subset_adjoin ⟨c, rfl⟩) (m + 1) y
  have := H _ _ _ a
  rwa [map_sub, Derivation.eqOn_adjoin (D1 := toDer hd) (D2 := 0) hd.2.2 hz, Derivation.zero_apply, sub_zero, oIdeal_universalPoint,
    ← ringJacobson_eq_maximalIdeal] at this
theorem Y.lift_ext (hp : IsNilpotent (p : R)) {N : Ideal R} (hN : IsNilpotent N) {f g : Y n b S →+* R} (e : ∀ y, f y - g y ∈ N)
    (h : (upt n b S).map f = (upt n b S).map g) : f = g := by
  let I : Ideal R := .span (Set.range fun y => f y - g y)
  have m (y) : f y - g y ∈ I := Ideal.subset_span ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := hN
  refine RingHom.ext fun y => sub_eq_zero.1 ((Univ.eq_bot_of_le_sq (I := I) ((Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 e)) k).trans hk.le)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun y => Ideal.Quotient.eq_zero_iff_mem.1 ?_))).le (m y))
  refine Univ.der_zero (hp.map (Ideal.Quotient.mk (I * I))) ((Ideal.Quotient.mk _).comp f) (d := fun y => Ideal.Quotient.mk _ (f y - g y))
    ⟨fun x y => by simp only [map_add, map_sub]; ring, fun x y => ?_, Set.forall_mem_range.2 fun c => ?_⟩ y
  · have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul (m x) (m y))
    simp only [map_mul, map_sub, RingHom.comp_apply] at this ⊢
    linear_combination -this
  · have := congrArg (·.coord c) h
    simp only [GPt.coord_map] at this
    simp [this]
theorem Y.der_ext (hp : IsNilpotent (p : R)) (f : Y n b S →+* R) : Der f (Set.range (upt n b S).coord) = ⊥ :=
  eq_bot_iff.2 fun _ h => funext (Univ.der_zero hp f h)
theorem isCont_der [IsCNL A] [ResFin p A] [Algebra A R] (hp : IsNilpotent (p : R)) {s d} (hd : d ∈ Der (algebraMap A R) s)
    {X : Type} [TopologicalSpace X] {h : X → A} (hh : IsCont A h) : IsCont A fun x => d (h x) := by
  have := Univ.isFFinite p A
  obtain ⟨N, fg, a, H⟩ := Univ.der_fg hp (Univ.toDer hd)
  refine ⟨N, fg, fun _ => a _, fun m x => (isCont_self_iff.1 hh (m + 1) x).mono fun y c => ?_⟩
  have := H _ _ _ c
  rwa [map_sub, ← ringJacobson_eq_maximalIdeal] at this

theorem lower_surjective (h : S ≤ T) : Function.Surjective (lower n b h) := by
  have e : (maximalIdeal _).map (lower n b h) = maximalIdeal _ := by simp only [← Univ.oIdeal_universalPoint, Univ.oIdeal_map, universalPoint_map_lower]
  have : IsHausdorff ((maximalIdeal _).map (lower n b h)) (Y n b S) := by rw [e]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ ?_
  rintro ⟨y⟩
  obtain ⟨a, m⟩ := Y.exists_int y
  exact ⟨a, (Ideal.Quotient.eq.2 (by rwa [e, map_intCast])).symm⟩
theorem Univ.pt_lower [Algebra A R] [IsNoetherianRing A] (h : IsPt b T A P) (hT : T.IsDeep)
    (H : ∀ w ∈ T.primes, w ∉ S.primes → P.η w = 0 ∧ (P.x (tau w)).e = 0) : IsPt b S A P := by
  refine { h with unr := ?_, η_zero := fun w a => ?_ }
  · rintro g ⟨w, s, i⟩
    by_cases t : w ∈ T; swap
    · exact h.unr g ⟨w, t, i⟩
    have s' := mt prime_mem.1 s
    have d : Deep (F.prime w) := (hT _ (T.mem_primes.1 (prime_mem.2 t))).resolve_left (not_wild s')
    obtain ⟨a, c⟩ := H _ (prime_mem.2 t) s'
    let m : F.G := ⟨_, F.mover_mem w⟩
    have := d.marked.isTau.I_le (K := F.K) d.1 (closed_ker h.1) ⟨tau (F.prime w), (mem_ker _).2 (El.ext (by simp [h.chart _ d, a, orderPolyShift]) c), rfl⟩
      (x := F.G.subtype (m * g * m⁻¹)) (Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i, (m * g * m⁻¹).2⟩)
    rwa [Subgroup.mem_map_iff_mem F.G.subtype_injective, (hom h.1).normal_ker.mem_comm_iff, inv_mul_cancel_left] at this
  · by_cases t : Deep w ∧ w.place ∈ T
    exacts [(H w (T.mem_primes.2 t.2) fun s => a ⟨t.1, S.mem_primes.1 s⟩).1, h.η_zero w t]
instance (h : S ≤ T) : IsLocalHom (lower n b h) := .of_surjective _ (lower_surjective h)
theorem ker_lower (h : S ≤ T) (hT : T.IsDeep) : RingHom.ker (lower n b h) =
    ⨆ w ∈ T.primes \ S.primes, (upt n b T).ηIdeal w ⊔ .span (Set.range ((upt n b T).x (tau w)).e) := by
  generalize hK : (⨆ w ∈ T.primes \ S.primes, (upt n b T).ηIdeal w ⊔ .span (Set.range ((upt n b T).x (tau w)).e)) = K
  have key {R : Type} [CommRing R] (f : Y n b T →+* R) : K ≤ RingHom.ker f ↔
      ∀ w ∈ T.primes, w ∉ S.primes → ((upt n b T).map f).η w = 0 ∧ (((upt n b T).map f).x (tau w)).e = 0 := by
    simp [← hK, GPt.ηIdeal, Ideal.span_le, Set.range_subset_iff, funext_iff]
  have le := (key (lower n b h)).2 fun w _ s => by
    rw [universalPoint_map_lower, (isLocPt_universalPoint n b S).unr (tau w) ⟨w.place, mt S.mem_primes.2 s, (isTau_tau (Univ.not_wild s)).1.1.1⟩]
    exact ⟨(isLocPt_universalPoint n b S).η_zero w fun a => s (S.mem_primes.2 a.2), rfl⟩
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := K))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := K))
  have u := (isLocPt_universalPoint n b T).map (Ideal.Quotient.mk K)
  obtain ⟨f, _, e⟩ := IsLocPt.exists_hom ⟨Univ.pt_lower u.1 hT ((key _).1 Ideal.mk_ker.ge), u.2, u.3⟩
  have := Y.hom_ext (f := f.comp (lower n b h)) (g := Ideal.Quotient.mk K) (by rw [Univ.map_comp, universalPoint_map_lower, e])
  exact le_antisymm (fun y m => by rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, RingHom.comp_apply, RingHom.mem_ker.1 m, map_zero]) le
theorem exists_ker_lower (h : S ≤ T) (hT : T.IsDeep) :
    ∃ s : Finset (Y n b T), RingHom.ker (lower n b h) = .span s ∧ s.card + expectedDimension n S ≤ expectedDimension n T := by
  classical
  refine ⟨((T.primes \ S.primes) ×ˢ Finset.univ).image fun a => Sum.elim ((upt n b T).η a.1) ((upt n b T).x (tau a.1)).e a.2, ?_, ?_⟩
  · refine eq_of_forall_ge_iff fun I => ?_
    rw [ker_lower h hT, Ideal.span_le, Finset.coe_image, Set.image_subset_iff, Finset.coe_product, Set.prod_subset_iff]
    simp [GPt.ηIdeal, Ideal.span_le, Set.range_subset_iff]
  · refine (Nat.add_le_add_right Finset.card_image_le _).trans_eq ?_
    rw [expectedDimension, expectedDimension, ← Univ.tamePrimeCount_sdiff (primes_subset.2 h), show tamePrimeCount (T.primes \ S.primes) = (T.primes \ S.primes).card from
      congrArg Finset.card (Finset.filter_true_of_mem fun w m => Univ.not_wild (Finset.mem_sdiff.1 m).2)]
    simp; ring

end ArtinAllFields.Gal
