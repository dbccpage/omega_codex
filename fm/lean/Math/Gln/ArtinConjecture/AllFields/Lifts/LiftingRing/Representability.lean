import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.SetDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.CompleteNoetherian
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Gal.Univ (ext_coord map_comp map_o o_mem eq_bot_of_le_sq ev_mem poly_mem integral_of_nil proj oIdeal oIdeal_le oIdeal_map der_fg toDer not_wild)
open Nil
variable {P : GPt F n R}

theorem IsLocLift.map [IsLocalRing R] [IsLocalRing R'] (h : IsLocLift b S P) (f : R →+* R') [IsLocalHom f] :
    IsLocLift b S (P.map f) :=
  ⟨h.1.map' f (IsCont.jacobson_le f) f fun _ => rfl, map_natCast f p ▸ map_nonunit f _ h.2, fun c => by
    rw [GPt.coord_map, ← map_o f, ← map_sub]; exact map_nonunit f _ (h.3 c)⟩

instance isCNL_liftingRing : IsCNL (𝒴 n b S) := by
  obtain ⟨⟨_, c, -, -⟩, m⟩ := good n b S
  have := isLocalRing_of_isAdicComplete_maximal (oIdeal b.frame (universalLift n b S))
  rw [eq_maximalIdeal m] at c
  exact {}

variable (n b S) in
theorem oIdeal_universalLift : oIdeal b.frame (universalLift n b S) = maximalIdeal _ := eq_maximalIdeal (good n b S).2

instance resFin_𝒴 : ResFin p (𝒴 n b S) := by
  refine ⟨.of_surjective (fun a : Fin p => Ideal.Quotient.mk _ (a.1 : 𝒴 n b S)) ?_, (oIdeal_le.1 (oIdeal_universalLift n b S).le).1⟩
  rintro ⟨y⟩
  exact ((good n b S).1.nat y).imp fun a h => (Ideal.Quotient.eq.2 (by rwa [ringJacobson_eq_maximalIdeal, ← oIdeal_universalLift])).symm

instance pComplete_𝒴 : PComplete p (𝒴 n b S) := .of_mem (maximalIdeal _) (ResFin.p_mem p _)
instance isFFinite_𝒴 : FFinite p (𝒴 n b S) := Univ.isFFinite p _

theorem 𝒴.exists_int (y : 𝒴 n b S) : ∃ a : ℤ, y - a ∈ maximalIdeal (𝒴 n b S) :=
  let ⟨a, h⟩ := (good n b S).1.nat y; ⟨a.1, by rwa [Int.cast_natCast, ← oIdeal_universalLift]⟩

variable (n b S) in
theorem isLocLift_universalLift : IsLocLift b S (universalLift n b S) := by
  have sep := (good n b S).1.sep
  have o := oIdeal_le.1 (oIdeal_universalLift n b S).le
  let ι := {K : Ideal (𝒴 n b S) // IsNilLift b S ((universalLift n b S).map (Ideal.Quotient.mk K))}
  refine ⟨pt_of_sep (fun K : ι => Ideal.Quotient.mk K.1) (fun x y e => sub_eq_zero.1 (sep _ fun K N => Ideal.Quotient.eq.1 (e ⟨K, N⟩)))
    (fun K => K.2.1) fun u c => isCont_self_iff.2 fun m g => ?_, o.1, o.2⟩
  obtain ⟨K, l⟩ := chevalley (fun K : ι => K.1) (fun K L => ⟨⟨K.1 ⊓ L.1, nil_quot (fun i : Bool => Ideal.Quotient.mk (cond i L K).1) _
    (fun x => by simp only [Ideal.Quotient.eq_zero_iff_mem]; simp) fun i => (cond i L K).2⟩, inf_le_left, inf_le_right⟩)
    (eq_bot_iff.2 fun y h => sep y fun K N => (Submodule.mem_iInf _).1 h ⟨K, N⟩) m
  exact ((isCont_int_iff.1 (c K)).eventually_eq g).mono fun _ e => l (Ideal.Quotient.eq.1 e)

theorem 𝒴.dense (y : 𝒴 n b S) (m : ℕ) :
    ∃ f : MvPolynomial (Coord F n) ℤ, y - MvPolynomial.aeval (universalLift n b S).coord f ∈ maximalIdeal (𝒴 n b S) ^ m := by
  obtain ⟨_, ⟨f, rfl⟩, h⟩ := (good n b S).1.dense (MvPolynomial.aeval (R := ℤ) (universalLift n b S).coord).toRingHom.range (fun c => ⟨.X c, by simp⟩) m y
  exact ⟨f, oIdeal_universalLift n b S ▸ h⟩

theorem ext_of_pow {f g : 𝒴 n b S →+* R} (hf : ∃ m : ℕ, maximalIdeal _ ^ m ≤ RingHom.ker f) (h : (universalLift n b S).map f = (universalLift n b S).map g) : f = g := by
  obtain ⟨m, l⟩ := hf
  rw [← oIdeal_universalLift] at l
  have l' : oIdeal b.frame (universalLift n b S) ^ m ≤ RingHom.ker g := by
    rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, oIdeal_map] at l ⊢; rwa [← h]
  ext y
  obtain ⟨z, e, a⟩ := (good n b S).1.dense (f.eqLocus g) (fun c => by simpa using congrArg (·.coord c) h) m y
  rwa [(RingHom.sub_mem_ker_iff f).1 (l a), (RingHom.sub_mem_ker_iff g).1 (l' a)]

theorem max_pow_le {f : 𝒴 n b S →+* R} (h : IsNilLift b S ((universalLift n b S).map f)) : ∃ m : ℕ, maximalIdeal _ ^ m ≤ RingHom.ker f :=
  oIdeal_universalLift n b S ▸ pow_le_ker (IsNoetherian.noetherian _) h

theorem IsLocLift.exists_hom [IsCNL R] (h : IsLocLift b S P) : ∃ f : 𝒴 n b S →+* R, IsLocalHom f ∧ (universalLift n b S).map f = P := by
  have N (m : ℕ) := nil_of_loc h (Ideal.Quotient.mk (maximalIdeal R ^ m)) Ideal.mk_ker.ge
  choose f e using fun m => Nil.exists_hom (N m)
  obtain ⟨f, e⟩ : ∃ f : 𝒴 n b S →+* R, (universalLift n b S).map f = P := by
    refine ⟨IsAdicComplete.liftRingHom (maximalIdeal R) f fun {m k} l => (ext_of_pow (max_pow_le (e m ▸ N m)) ?_).symm,
      ext_coord (congrFun (IsHausdorff.funext' (maximalIdeal R) fun m c => ?_))⟩
    · rw [map_comp, e, e]; rfl
    · simpa using congrArg (·.coord c) (e m)
  refine ⟨f, ((local_hom_TFAE f).out 1 3 rfl rfl).2 ?_, e⟩
  rw [← oIdeal_universalLift, oIdeal_map, e]
  exact oIdeal_le.2 ⟨h.2, h.3⟩

theorem 𝒴.hom_ext [IsLocalRing R] [IsNoetherianRing R] {f g : 𝒴 n b S →+* R} [IsLocalHom f] [IsLocalHom g]
    (h : (universalLift n b S).map f = (universalLift n b S).map g) : f = g := by
  refine DFunLike.ext' (IsHausdorff.funext' (maximalIdeal R) fun m => RingHom.congr_fun (f := (Ideal.Quotient.mk _).comp f)
    (g := (Ideal.Quotient.mk _).comp g) (ext_of_pow (max_pow_le ?_) (by simp only [map_comp, h])))
  exact nil_of_loc ((isLocLift_universalLift n b S).map f) (Ideal.Quotient.mk (maximalIdeal R ^ m)) Ideal.mk_ker.ge

theorem der_zero (hp : IsNilpotent (p : R)) (f : 𝒴 n b S →+* R) {d} (hd : d ∈ Der f (Set.range (universalLift n b S).coord)) (y) : d y = 0 := by
  let _ := f.toAlgebra
  obtain ⟨N, fg, -, H⟩ := der_fg hp (toDer hd)
  refine IsCont.krull fg fun m => ?_
  obtain ⟨z, hz, a⟩ := (good n b S).1.dense (Algebra.adjoin ℤ (Set.range (universalLift n b S).coord)).toSubring (fun c => Algebra.subset_adjoin ⟨c, rfl⟩) (m + 1) y
  have := H _ _ _ a
  rwa [map_sub, Derivation.eqOn_adjoin (D1 := toDer hd) (D2 := 0) hd.2.2 hz, Derivation.zero_apply, sub_zero, oIdeal_universalLift,
    ← ringJacobson_eq_maximalIdeal] at this

theorem 𝒴.lift_ext (hp : IsNilpotent (p : R)) {N : Ideal R} (hN : IsNilpotent N) {f g : 𝒴 n b S →+* R} (e : ∀ y, f y - g y ∈ N)
    (h : (universalLift n b S).map f = (universalLift n b S).map g) : f = g := by
  let I : Ideal R := .span (Set.range fun y => f y - g y)
  have m (y) : f y - g y ∈ I := Ideal.subset_span ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := hN
  refine RingHom.ext fun y => sub_eq_zero.1 ((eq_bot_of_le_sq (I := I) ((Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 e)) k).trans hk.le)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun y => Ideal.Quotient.eq_zero_iff_mem.1 ?_))).le (m y))
  refine der_zero (hp.map (Ideal.Quotient.mk (I * I))) ((Ideal.Quotient.mk _).comp f) (d := fun y => Ideal.Quotient.mk _ (f y - g y))
    ⟨fun x y => by simp only [map_add, map_sub]; ring, fun x y => ?_, Set.forall_mem_range.2 fun c => ?_⟩ y
  · have := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul (m x) (m y))
    simp only [map_mul, map_sub, RingHom.comp_apply] at this ⊢
    linear_combination -this
  · have := congrArg (·.coord c) h
    simp only [GPt.coord_map] at this
    simp [this]

theorem 𝒴.der_ext (hp : IsNilpotent (p : R)) (f : 𝒴 n b S →+* R) : Der f (Set.range (universalLift n b S).coord) = ⊥ :=
  eq_bot_iff.2 fun _ h => funext (der_zero hp f h)

theorem low_surjective (h : S ≤ T) : Function.Surjective (low n b h) := by
  have e : (maximalIdeal _).map (low n b h) = maximalIdeal _ := by simp only [← oIdeal_universalLift, oIdeal_map, universalLift_map_low]
  have : IsHausdorff ((maximalIdeal _).map (low n b h)) (𝒴 n b S) := by rw [e]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ ?_
  rintro ⟨y⟩
  obtain ⟨a, m⟩ := 𝒴.exists_int y
  exact ⟨a, (Ideal.Quotient.eq.2 (by rwa [e, map_intCast])).symm⟩

instance isLocalHom_low (l : S ≤ T) : IsLocalHom (low n b l) := .of_surjective _ (low_surjective l)

theorem isLift_pt (f : 𝒴 n b S →+* R) : letI := f.toAlgebra; IsLift b S (𝒴 n b S) (pt f) :=
  letI := f.toAlgebra; (isLocLift_universalLift n b S).1.map (Algebra.ofId _ R)

theorem IsLocLift.existsUnique [IsCNL R] (h : IsLocLift b S P) : ∃! f : 𝒴 n b S →+* R, IsLocalHom f ∧ pt f = P :=
  existsUnique_of_exists_of_unique h.exists_hom fun _ _ ⟨_, x⟩ ⟨_, y⟩ => 𝒴.hom_ext (x.trans y.symm)

variable (p) in
theorem isLocalHom_of_resFin [IsLocalRing A] [IsLocalRing R] [ResFin p R] (f : A →+* R) : IsLocalHom f := ⟨fun x u => by
  have : Finite (ResidueField R) := by have := ResFin.finite p R; rwa [ringJacobson_eq_maximalIdeal] at this
  obtain ⟨m, pos, e⟩ := (isOfFinOrder_of_finite (u.map (residue R)).unit).exists_pow_eq_one
  have e : residue R (f x) ^ m = 1 := congrArg Units.val e
  refine (isUnit_pow_iff pos.ne').1 ((isUnit_or_isUnit_one_sub_self (x ^ m)).resolve_right fun u => ((u.map f).map (residue R)).ne_zero ?_)
  simp only [map_sub, map_one, map_pow, e, sub_self]⟩

theorem hom_ext [IsCNL R] [ResFin p R] {f g : 𝒴 n b S →+* R} (e : pt f = pt g) : f = g :=
  have := isLocalHom_of_resFin p f; have := isLocalHom_of_resFin p g; 𝒴.hom_ext e

theorem hom_ext_nil [IsNoetherianRing R] (hp : IsNilpotent (p : R)) {f g : 𝒴 n b S →+* R} (nil : ∀ a, IsNilpotent (f a - g a)) (e : pt f = pt g) : f = g :=
  𝒴.lift_ext hp (IsNoetherianRing.isNilpotent_nilradical R) nil e

variable (n b S) in
theorem exists_surj : ∃ (a : ℕ) (c : Fin a → Coord F n) (π : MvPowerSeries (Fin a) ℤ_[p] →ₐ[ℤ_[p]] 𝒴 n b S), Surjective π ∧
    ∀ i, π (.X i) = (universalLift n b S).coord (c i) - (b.frame.o n _).coord (c i) := by
  obtain ⟨s, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := 𝒴 n b S) (.range fun c => (universalLift n b S).coord c - (b.frame.o n _).coord c)).1 (IsNoetherian.noetherian _)
  choose c hc using fun i => le (s.equivFin.symm i).2
  obtain ⟨π, h⟩ := CA.exists_eval (R := ℤ_[p]) (maximalIdeal _) _ fun i => (isLocLift_universalLift n b S).mem (c i)
  have := isLocalHom_of_resFin p π.toRingHom
  have k x (m : π x ∈ nonunits _) : π x ∈ (maximalIdeal _).map π.toRingHom := Ideal.mem_map_of_mem π.toRingHom fun u => m (u.map π)
  have e : (maximalIdeal _).map π.toRingHom = maximalIdeal _ := by
    refine (map_maximalIdeal_le _).antisymm ((oIdeal_universalLift n b S).ge.trans (oIdeal_le.2 ⟨?_, fun a => Submodule.span_le.2 (fun x m => ?_) (e.le (Submodule.subset_span ⟨a, rfl⟩))⟩))
    · have := k p; rw [map_natCast] at this; exact this (ResFin.p_mem p _)
    · simpa only [h, hc, Equiv.symm_apply_apply] using! k (.X (s.equivFin ⟨x, m⟩)) (by rw [h]; exact (isLocLift_universalLift n b S).mem _)
  have : IsHausdorff ((maximalIdeal _).map π.toRingHom) (𝒴 n b S) := by rw [e]; infer_instance
  refine ⟨_, c, π, surjective_of_mk_map_comp_surjective (I := maximalIdeal _) π.toRingHom ?_, h⟩
  rintro ⟨y⟩
  obtain ⟨a, m⟩ := 𝒴.exists_int y
  exact ⟨a, (Ideal.Quotient.eq.2 (by rwa [e, map_intCast])).symm⟩

theorem IsLift.exists_lift [IsCNL A] [Algebra A R] (h : IsLift b S A P) {B : Type} [CommRing B] [IsCNL B] (s : A →+* B) (su : Surjective s)
    (f : 𝒴 n b S →+* B) [IsLocalHom f] (j : B →+* R') (π : R →+* R') (nil : ∀ a, π a = 0 → IsNilpotent a) (c : π.comp (algebraMap A R) = j.comp s)
    (e : P.map π = pt (j.comp f)) : ∃ g : 𝒴 n b S →+* R, pt g = P ∧ π.comp g = j.comp f := by
  cases subsingleton_or_nontrivial R
  · have := π.codomain_trivial
    exact ⟨.mk' 1 fun _ _ => Subsingleton.elim _ _, ext_coord fun _ => Subsingleton.elim _ _, RingHom.ext fun _ => Subsingleton.elim _ _⟩
  have : Nontrivial R' := ⟨π 1, 0, fun e => not_isNilpotent_one (nil _ e)⟩
  have c a : π (algebraMap A R a) = j (s a) := RingHom.congr_fun c a
  have e a : π (P.coord a) = j (f ((universalLift n b S).coord a)) := by simpa [pt] using congrArg (·.coord a) e
  choose u hu using fun a => su (f ((universalLift n b S).coord a))
  obtain ⟨C, _, _, i, l, Q, _, li, q, rfl⟩ := exists_local h (N := RingHom.ker π) nil (u := u) fun a => by simp [c, e, hu]
  let r := (π.comp l).rangeRestrict
  have := isCNL_of_surjective_of_nontrivial r (π.comp l).rangeRestrict_surjective
  have := IsLocalHom.of_surjective r (π.comp l).rangeRestrict_surjective
  let j' : B →+* (π.comp l).range := j.codRestrict _ (su.forall.2 fun a => ⟨i a, by simp [li, c]⟩)
  have js a : j' (s a) = r (i a) := Subtype.ext ((congrArg π (li a)).trans (c a)).symm
  have : IsLocalHom j' := ⟨su.forall.2 fun a u => (((js a ▸ u).of_map r _).of_map i a).map s⟩
  have v := (isLocLift_universalLift n b S).map (j'.comp f)
  have eq : Q.map r = (universalLift n b S).map (j'.comp f) := ext_coord fun a => by rw [GPt.coord_map, GPt.coord_map]; have := e a; rw [GPt.coord_map] at this; exact Subtype.ext this
  obtain ⟨g, _, rfl⟩ := IsLocLift.exists_hom ⟨q, fun u => v.2 (map_natCast r p ▸ u.map r), fun a u => v.3 a (by
    rw [← eq, GPt.coord_map, ← map_o r, ← map_sub]; exact u.map r)⟩
  exact ⟨l.comp g, rfl, RingHom.ext fun a => congrArg Subtype.val (RingHom.congr_fun (𝒴.hom_ext (f := r.comp g) (g := j'.comp f) eq) a)⟩

theorem IsLocLift.lower [IsCNL R] (h : IsLocLift b T P) (hb : b.lev ≤ S) (H : ∀ w ∈ T.primes, w ∉ S.primes → P.η w = 0 ∧ (P.x (tau w)).e = 0) : IsLocLift b S P := by
  refine { h with unr := ?_, η_zero := fun w a => ?_ }
  · rintro g ⟨w, s, i⟩
    by_cases t : b.Ram T (F.prime w); swap
    · exact h.unr g ⟨w, t, i⟩
    have s' : F.prime w ∉ S.primes := fun m => s ⟨S.mem_primes.1 m, t.2⟩
    have o : F.prime w ∉ b.lev.primes := fun m => s' (primes_subset.2 hb m)
    have d : Deep (F.prime w) := (t.2.resolve_left (not_wild s')).resolve_right fun m => o (b.ram_le m)
    obtain ⟨a, c⟩ := H _ (T.mem_primes.2 t.1) s'
    let m : F.G := ⟨_, F.mover_mem w⟩
    have N := h.1.normal_ker fun j a => isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (by simpa [GPt.coord, Frame.o] using h.mem (.t j)))
    have k : tau (F.prime w) ∈ h.1.ker := ⟨b.mem_ker.2 fun v a => b.r_unr v a _ ⟨_, mt b.lev.mem_primes.2 o, (isTau_tau (not_wild s')).1.1.1⟩,
      El.ext (by simp [h.chart _ ⟨d, fun m => o (b.loose_le m)⟩, a, orderPolyShift]) c⟩
    have := d.marked.isTau.I_le (K := F.K) d.1 h.1.closed_ker ⟨_, k, rfl⟩
      (x := F.G.subtype (m * g * m⁻¹)) (Subgroup.mem_inf.2 ⟨by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 i, (m * g * m⁻¹).2⟩)
    rw [Subgroup.mem_map_iff_mem F.G.subtype_injective, N.mem_comm_iff, inv_mul_cancel_left] at this
    exact this.2
  · by_cases t : b.Chart w ∧ w.place ∈ T
    exacts [(H w (T.mem_primes.2 t.2) fun s => a ⟨t.1, S.mem_primes.1 s⟩).1, h.η_zero w t]

theorem ker_lower (hb : b.lev ≤ S) (h : S ≤ T) : RingHom.ker (low n b h) =
    ⨆ w ∈ T.primes \ S.primes, (universalLift n b T).ηIdeal w ⊔ .span (Set.range ((universalLift n b T).x (tau w)).e) := by
  generalize hK : (⨆ w ∈ T.primes \ S.primes, (universalLift n b T).ηIdeal w ⊔ .span (Set.range ((universalLift n b T).x (tau w)).e)) = K
  have key {R : Type} [CommRing R] (f : 𝒴 n b T →+* R) : K ≤ RingHom.ker f ↔
      ∀ w ∈ T.primes, w ∉ S.primes → ((universalLift n b T).map f).η w = 0 ∧ (((universalLift n b T).map f).x (tau w)).e = 0 := by
    simp [← hK, GPt.ηIdeal, Ideal.span_le, Set.range_subset_iff, funext_iff]
  have le := (key (low n b h)).2 fun w _ s => by
    rw [universalLift_map_low, (isLocLift_universalLift n b S).1.unr' (tau w) ⟨w.place, mt S.mem_primes.2 s, (isTau_tau (not_wild s)).1.1.1⟩]
    exact ⟨(isLocLift_universalLift n b S).η_zero w fun a => s (S.mem_primes.2 a.2), rfl⟩
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := K))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := K))
  have u := (isLocLift_universalLift n b T).map (Ideal.Quotient.mk K)
  obtain ⟨f, _, e⟩ := IsLocLift.exists_hom (u.lower hb ((key _).1 Ideal.mk_ker.ge))
  have := 𝒴.hom_ext (f := f.comp (low n b h)) (g := Ideal.Quotient.mk K) (by rw [map_comp, universalLift_map_low, e])
  exact le_antisymm (fun y m => by rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, RingHom.comp_apply, RingHom.mem_ker.1 m, map_zero]) le

theorem IsLift.unrIdeal_le [Algebra A R] (h : IsLift b S A P) (f : R →+* R') :
    unrIdeal b P ≤ RingHom.ker f ↔ ∀ v ∈ b.ram, (P.map f).x (tau v) = 1 ∧ (P.map f).x (sigma v) = 1 := by
  refine iSup₂_le_iff.trans (forall₂_congr fun v _ => ?_)
  have e g : Ideal.span (.range (P.x g).e) ≤ RingHom.ker f ↔ ((P.map f).x g).e = 0 := Ideal.span_le.trans (Set.range_subset_iff.trans funext_iff.symm)
  have y g : P.trivialityIdeal g ≤ RingHom.ker f ↔ (P.x g).y.map f = 1 := by
    rw [← Matrix.map_one f f.map_zero f.map_one]
    exact Ideal.span_le.trans ⟨fun l => Matrix.ext fun i k => (RingHom.sub_mem_ker_iff f).1 (l ⟨i, k, rfl⟩),
      fun e _ ⟨i, k, c⟩ => c ▸ (RingHom.sub_mem_ker_iff f).2 (congrFun₂ e i k)⟩
  simp only [sup_le_iff, e, y]
  refine ⟨fun ⟨⟨y, e⟩, s⟩ => ⟨El.ext y e, El.ext ?_ s⟩, fun ⟨a, c⟩ => ⟨⟨congrArg El.y a, congrArg El.e a⟩, congrArg El.e c⟩⟩
  change (P.x (tau v ^ Δ v)).y.map f = 1
  induction Δ v with
  | zero => simp [h.one]
  | succ a ih => rw [pow_succ, h.mul_y, map_orderMul, ih, y, orderMul_one]

end ArtinAllFields.GaloisLifts.LiftingRing
