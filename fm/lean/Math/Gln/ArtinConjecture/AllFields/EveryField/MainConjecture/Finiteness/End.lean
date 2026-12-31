import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Interpolation.NumberLocal
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.HeckeRingFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ClassicalPoints
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W A R O : Type} [CommRing A] [CommRing R] [CommRing O] {T : F.Lev}

theorem exists_finite_discreteValuationRing_factor [IsLocalRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] [IsScal p R] (ψ : A →+* R) : ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O)
    (_ : IsDiscreteValuationRing O) (_ : IsCNL O) (_ : Algebra ℤ_[p] O) (f : A →ₐ[ℤ_[p]] O) (i : O →+* R), Module.Finite ℤ_[p] O ∧ Function.Injective i ∧ IsLocalHom i ∧ i.comp f = ψ := by
  obtain ⟨B, _, _, _, π, j, inj, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℤ_[p] B) (_ : Module.Finite ℤ_[p] B) (π : A →ₐ[ℤ_[p]] B) (j : B →+* R), Function.Injective j ∧ j.comp π = ψ :=
    ⟨A ⧸ RingHom.ker ψ, _, _, inferInstance, Ideal.Quotient.mkₐ _ _, ψ.kerLift, ψ.kerLift_injective, rfl⟩
  have := inj.isDomain j
  have := j.charZero
  have : FaithfulSMul ℤ_[p] B := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun a z => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at z
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ (NeZero.ne _)) z)
  let _ := FractionRing.liftAlgebra ℤ_[p] (FractionRing B)
  let O := integralClosure ℤ_[p] (FractionRing B)
  have fin : Module.Finite ℤ_[p] O := IsIntegralClosure.finite ℤ_[p] (FractionRing ℤ_[p]) (FractionRing B) O
  have : IsDedekindDomain O := integralClosure.isDedekindDomain ℤ_[p] (FractionRing ℤ_[p]) (FractionRing B)
  have : IsCNL ℤ_[p] := {}
  have cnl := isCNL_of_finite_of_isDomain (algebraMap ℤ_[p] O) (RingHom.finite_algebraMap.2 fin)
  obtain ⟨k, hk⟩ : ∃ k : FractionRing B →+* FractionRing R, k.comp (algebraMap B _) = (algebraMap R _).comp j := ⟨IsFractionRing.map inj, IsLocalization.map_comp _⟩
  have ir := IsFractionRing.injective R (FractionRing R)
  obtain ⟨i, hi⟩ : ∃ i : O →+* R, ∀ x, algebraMap R _ (i x) = k x := by
    choose i h using fun x : O => (IsIntegrallyClosed.isIntegral_iff (R := R) (x := k x)).1
      (RingHom.IsIntegralElem.of_comp (f := j) (hk ▸ RingHom.IsIntegralElem.map (IsIntegral.tower_top (A := B) x.2) k))
    exact ⟨⟨⟨⟨i, ir (by simp [h])⟩, fun _ _ => ir (by simp [h])⟩, ir (by simp [h]), fun _ _ => ir (by simp [h])⟩, h⟩
  have ne : (maximalIdeal R).comap i ≠ ⊥ := fun h => NeZero.ne (p : O) (h.le (by rw [Ideal.mem_comap, map_natCast]; exact IsScal.p_mem))
  have eq := eq_maximalIdeal ((Ideal.comap_isPrime i (maximalIdeal R)).isMaximal ne)
  exact ⟨O, _, inferInstance, { not_a_field' := eq ▸ ne }, cnl, _, ((IsScalarTower.toAlgHom _ B _).codRestrict O fun b => (Algebra.IsIntegral.isIntegral b).algebraMap).comp π, i, fin,
    fun a b e => Subtype.ext (k.injective (by rw [← hi, e, hi])), ⟨fun a => not_imp_not.1 fun h => eq.ge h⟩, RingHom.ext fun a => ir ((hi _).trans (RingHom.congr_fun hk _))⟩

theorem rev_map (f : A →+* R) (D : Dat F n A) (v k) : f (D.rev v k) = (D.map f).rev v k := by
  rw [Dat.rev, ← Polynomial.coeff_map, ← Polynomial.reflect_map, Polynomial.map_comp, Dat.rev]
  congr 3 <;> simp [Dat.Q, RankInduction₂.poly, Polynomial.map_sum]

variable [IsCNL O]

section
variable [IsCNL R] [Algebra O R] [IsLocalHom (algebraMap O R)]

theorem map_hom {D : Dat F n R} (h : ∀ c, D.co c ∈ maximalIdeal R) : (uT O F n).map (D.hom O).toRingHom = D := by
  ext <;> simp [uT, Dat.of, Par.of, Dat.hom, Ser.ev_X h, Dat.co, Par.co]

theorem isLocal_hom {D : Dat F n R} (h : ∀ c, D.co c ∈ maximalIdeal R) : IsLocalHom (D.hom O) := (Ser.isLocalHom_iff _).2 fun c => by rw [Dat.hom, Ser.ev_X h]; exact h c

theorem rel_le [IsScal p O] [Algebra ℤ_[p] R] {b} {U : GPt F n R} (pt : IsLocPt b T U) (rep : Sh.IsRep T U) : rel₀ O n T ≤ RingHom.ker ((pointData U).hom O) := by
  have e : Dat.of (fun c => (pointData U).hom O (Ser.X O c)) = pointData U := by ext <;> simp [Dat.of, Par.of, Dat.hom, Ser.ev_X (pointData_mem pt), Dat.co, Par.co]
  intro r m
  simp only [rel₀, Ser.cut, Ideal.mem_iInf] at m
  refine m R _ _ ‹_› _ (isLocal_hom (pointData_mem pt)) ?_
  rw [e]
  refine ⟨fun v i => ⟨fun g h => ?_, IsCont.comp (h := U.δ v.1 i) (isCont_self_iff.2 fun e g => ?_) continuous_subtype_val, fun g h => (pt.tors v.1 v.2 g h).1 i⟩,
    fun v h => pt.η_zero _ fun k => h (T.mem_primes.2 k.2)⟩
  · obtain ⟨χ, -, e⟩ := Sh.ChartCharacters.wild_char (h := rep) (f := .id R) v.2 i
    have := χ.map_mul g h
    rwa [e, e, e] at this
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => isCont_self_iff.1 (pt.cont_y i k) e g, eventually_all.2 fun j => isCont_self_iff.1 (pt.cont_e j) e g] with h a b
  have : (U.map (Ideal.Quotient.mk (maximalIdeal R ^ e))).x h = (U.map (Ideal.Quotient.mk _)).x g :=
    Gal.El.ext (Matrix.ext fun i k => Ideal.Quotient.eq.2 (a i k)) (funext fun j => Ideal.Quotient.eq.2 (b j))
  rw [← Ideal.Quotient.eq, ← U.δ_map, ← U.δ_map, GPt.δ, GPt.loc, this]; rfl
end

variable [Algebra ℤ_[p] O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [IsCNL A] [Algebra ℤ_[p] A]

theorem tuple_map [Module.Finite ℤ_[p] O] {P : Rep p n A} (h : IsTuple T P) (f : A →ₐ[ℤ_[p]] O) [IsLocalHom (f : A →+* O)] : IsTuple T (P.map (f : A →+* O)) := by
  refine ⟨h.toIsRep.map _, ‹_›, mem_nonZeroDivisors_of_ne_zero (NeZero.ne _), h.field, h.f1, h.fixed, fun j => (h.t_dvd j).imp fun c d => by simpa using map_dvd f d,
    h.alg.imp fun e a w g m => ⟨fun k => by simp [(a w g m).1 k], fun k i => ?_⟩, fun L => (h.spans L).imp fun c s y => ?_⟩
  · have := congrArg f ((a w g m).2 k i)
    rwa [map_pow, map_mul, f.commutes, map_one] at this
  rw [y.matrix_eq_sum_single]
  simp only [Finset.smul_sum]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  have := Submodule.image_span_subset_span (f.toRingHom.toSemilinearMap.mapMatrix) _ ⟨_, s (.single i k 1), rfl⟩
  rw [Set.image_image] at this
  refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (y i k) this)
  ext a b
  change _ = y i k * f ((p : A) ^ c * Matrix.single i k (1 : A) a b)
  simp [Matrix.single_apply, apply_ite f, mul_comm]

variable {P : Rep p n O} {δ : Fin (n + 1) → (wildLev F).H →* Oˣ}

variable (T P δ) in
def eigOf : Sh.Eig (n + 1) T O := ⟨⟨fun i => (δ i).comp (T.mapH _ le_rfl).toMonoidHom, 0, fun v k => (-1) ^ (k.1 + 1) * (P.rep F (frob v.1.1)).charpolyRev.coeff (k + 1)⟩,
  fun v => (P.rep F (frob v)).charpolyRev⟩

theorem eigOf_δ (nb : Numbers δ P) {v : F.Prime} (w : Wild v) (g : F.G) (m : ↑g ∈ v.place.D) (i) : (eigOf T P δ).δ i (T.loc v.place g) = P.δ v.place g i := by
  rw [← nb.wild _ w g ⟨m, g.2⟩, ← T.levelNormHom_loc (wildLev F) le_rfl (T.isLevel.pPlaces_subset w) g.2]; rfl

variable [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [IsScal p R] [Algebra ℤ_[p] R] [Algebra (OO W) R] [IsLocalHom (algebraMap (OO W) R)] (𝔣 : Frame W n T) (𝔫 : Sh.Num F)

section
variable [PComplete p O] (h : IsTuple (wildLev F) P)
include h

theorem exists_wild : ∃ δ : _ → (wildLev F).H →* Oˣ, Numbers δ P :=
  (Interpolation₂.exists_of_loc h.toIsRep (w := fun v : (wildLev F).primes => v.1.place) (fun v => (wildLev F).mem_primes.1 v.2) (by simp)
    (fun u m => ⟨⟨_, (wildLev F).prime_mem_primes.2 m⟩, by simp⟩) fun v => Interpolation₂.isLoc_wild h.toIsRep ((wildLev F).mem_primes.1 v.2)).imp fun _ => And.left

theorem isIrr : (eigOf T P δ).IsIrr := by
  obtain ⟨c, s⟩ := h.spans ⊤
  have p0 (c : ℕ) : (p : O) ^ c ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine ⟨P.rep F, ⟨PComplete.mem_maximalIdeal p O, fun i k => ?_, fun g ⟨w, a, b⟩ => ?_⟩, ⟨p ^ c * ∏ j, P.t j,
    mul_ne_zero (p0 c) (Finset.prod_ne_zero_iff.2 fun j _ => (h.t_dvd j).elim fun c => ne_zero_of_dvd_ne_zero (p0 c)), fun m => ?_⟩, fun _ _ _ _ => rfl⟩
  · simp only [h.rep_apply]; exact (IsCont.const _).mul (h.cont i k)
  · rw [h.rep_apply, h.unr w a g ⟨b, g.2⟩, Gal.toMat_one]
  have d (i k) : ∃ d, ∏ j, P.t j = Gal.wt P.t i k * d := Finset.prod_dvd_prod_of_dvd _ _ fun j _ => by split_ifs <;> simp
  choose d e using d
  let L : Gal.Mat n O →ₗ[O] Gal.Mat n O := ⟨⟨Gal.toMat P.t, fun _ _ => Matrix.ext fun _ _ => mul_add ..⟩, fun _ _ => Matrix.ext fun _ _ => mul_left_comm ..⟩
  refine Set.mem_of_eq_of_mem (y := Gal.toMat P.t _) ?_ ((Submodule.span_le (p := (Submodule.span O (.range (P.rep F))).comap L)).2
    (Set.forall_mem_image.2 fun g k => Submodule.subset_span ⟨⟨g, k.1.1⟩, h.rep_apply _⟩) (s (.of fun i k => d i k * m i k)))
  ext i k; simp only [Gal.toMat_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, e i k]; ring

theorem isClassical (dp : T.IsDeep) (nb : Numbers δ P) : (eigOf T P δ).IsClassical fun v i => -((if v.place ∈ E.P then 1 else -1) * (2 * i.1 - n)) := by
  refine ⟨dp, ⟨fun i a => Interpolation₂.numbers_small h.toIsRep nb i _, fun _ _ => not_isUnit_zero⟩, rfl, fun v w i j l => ?_, fun v w g m u e i => ?_⟩
  · by_cases k : v.place ∈ E.P <;> simp [Gal.up, k] <;> omega
  obtain ⟨c, a⟩ := h.alg
  obtain rfl : u = Units.map (algebraMap ℤ_[p] O).toMonoidHom (F.ε g) := Units.ext e
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ c, NeZero.pos _, Units.ext ?_⟩
  rw [zpow_neg, div_inv_eq_mul, Units.val_pow_eq_pow_val, Units.val_mul, eigOf_δ nb w g (Place.I_le_D _ m), ← map_zpow]
  exact (a _ g ⟨m, g.2⟩).2 w i

theorem mult_end (dp : T.IsDeep) (nb : Numbers δ P) (f : O →+* R) [IsLocalHom f] (inj : Function.Injective f) (g : 𝕋 (OO W) F n →ₐ[OO W] R) [l : IsLocalHom g]
    (e : (uT (OO W) F n).map g.toRingHom = (P.dat F).map f) (rel : rel₀ (OO W) n T ≤ RingHom.ker g) {𝒜} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (V k) :
    𝔫.mult 𝒜 V (eig 𝔣 g.toRingHom) ⊥ k = 𝔫.mult 𝒜 V (eigOf T P δ) ⊥ k := by
  have : IsLocalHom g.toRingHom := ⟨l.1⟩
  have rev (v k) : g.toRingHom ((uT (OO W) F n).rev v k) = f ((P.rep F (frob v.1)).charpolyRev.coeff k) := by
    rw [rev_map, e, ← rev_map, h.rep_apply]
    let U : GPt F n O := ⟨P.t, fun g => ⟨P.x g, 0⟩, 1, 0⟩
    exact congrArg f (Sh.SolutionCorrespondence.IsDat.rev (P := U) (d := pointData U) ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ v k)
  rw [← Ideal.comap_bot_of_injective f inj]
  refine 𝔫.mult_map dp (PComplete.mem_maximalIdeal p O) (isClassical h dp nb).small h𝒜 f ⟨fun i => ?_, funext₂ fun v i => ?_, funext₂ fun v i => ?_⟩
    (fun v _ m => Polynomial.ext fun k => ((Sh.SolutionCorrespondence.eig_coeff 𝔣 _ ⟨v, Sh.SolutionCorrespondence.tame_of m⟩ k).trans (rev _ k)).trans (Polynomial.coeff_map ..).symm) ⊥ (Sh.SolutionCorrespondence.eig_small 𝔣 _)
  · refine ArtinAllFields.EisensteinLadder.FlagFilling.hom_ext (f := ((eig 𝔣 g.toRingHom).δ i).comp (T.part {v | Wild v.1}).toMonoidHom) (f' := (((eigOf T P δ).map f).δ i).comp (T.part {v | Wild v.1}).toMonoidHom)
      fun v a m => Units.ext ?_
    change ((eig 𝔣 g.toRingHom).δ i (T.part _ _)).1 = f ((eigOf T P δ).δ i (T.part _ _))
    rw [Sh.ChartCharacters.part_loc]; split_ifs with w; swap; · simp only [map_one, Units.val_one]
    rw [eigOf_δ nb w a m, eq_add_of_sub_eq' (ParallelLoci.FiniteHeckeLoci.eig_δ 𝔣 g rel ⟨v, w⟩ ⟨a, m⟩ i), ← map_one g, ← map_add]
    exact congrArg (fun D : Dat F n R => D.δ ⟨v, w⟩ ⟨a, m⟩ i) e
  · rw [Sh.SolutionCorrespondence.eig_datum]
    exact (congrArg g (𝔣.η v i)).trans (congrArg (fun D : Dat F n R => D.η ⟨v.1.1, v.2⟩ i) e)
  · rw [Sh.SolutionCorrespondence.eig_datum]
    refine (congrArg g.toRingHom (𝔣.s v i)).trans ?_
    rw [map_mul, rev]; simp [Sh.Eig.map, Sh.Datum.map, eigOf]
end

theorem poor_top_and_poor_bot_eig {P : Rep p n A} (h : IsTuple (wildLev F) P) (dp : T.IsDeep) (ψ : A →+* R) [IsLocalHom ψ] (m : ∀ c, (P.dat F).co c ∈ maximalIdeal A)
    (rel : rel₀ (OO W) n T ≤ RingHom.ker (((P.dat F).map ψ).hom (OO W))) (r : 𝔫.MultiplicityLowerBound (eig 𝔣 (((P.dat F).map ψ).hom (OO W)).toRingHom) ⊥) :
    𝔫.MultiplicitySumUpperBound ⊤ (eig 𝔣 (((P.dat F).map ψ).hom (OO W)).toRingHom) ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 (((P.dat F).map ψ).hom (OO W)).toRingHom) ⊥ := by
  replace m (c) : ((P.dat F).map ψ).co c ∈ maximalIdeal R := by rw [co_map]; exact map_nonunit ψ _ (m c)
  have e := map_hom (O := OO W) m
  have l := isLocal_hom (O := OO W) m
  generalize ((P.dat F).map ψ).hom (OO W) = g at *
  have := h.finite
  obtain ⟨O, _, _, _, _, _, f, i, _, inj, _, rfl⟩ := exists_finite_discreteValuationRing_factor ψ
  have := i.charZero
  have := isLocalHom_of_comp (f : A →+* O) i
  have : PComplete p O := .of_mem (maximalIdeal O) fun u => IsScal.p_mem (O := R) (by simpa using u.map i)
  replace h := tuple_map h f
  obtain ⟨δ, nb⟩ := exists_wild h
  have eq (𝒜) := mult_end 𝔣 𝔫 h dp nb i inj g (by rw [e, dat_map]; rfl) rel (𝒜 := 𝒜)
  simp only [Sh.Num.MultiplicitySumUpperBound, eq _ (.inl rfl), eq _ (.inr rfl)]
  exact Sh.Num.MultiplicityLowerBound.multiplicitySumUpperBound_bot 𝔫 (isClassical h dp nb) (isIrr h) fun 𝒜 a k => (r 𝒜 a k).trans_eq (eq 𝒜 a _ _)

end ArtinAllFields.EF.MC.TupleFiniteness
