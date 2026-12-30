import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open Filter Topology NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Fld)

variable {B : Base} (D : Datum B) (c : Coef B)

theorem isCompact_Oof : IsCompact {z : Ql B.p | z ∈ Oof B c.Ep} := by
  have := c.fin
  let S : Submodule ℚ_[B.p] (Ql B.p) := c.Ep.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[B.p] S := c.fin
  have : ProperSpace S := FiniteDimensional.proper ℚ_[B.p] S
  have h := (isCompact_closedBall (0 : S) 1).image continuous_subtype_val
  refine (Eq.subst (motive := IsCompact) ?_ h)
  ext z
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_setOf_eq, Oof, Subring.mem_inf]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.2, ?_⟩
    show Valued.v (s : Ql B.p) ≤ 1
    rw [PadicAlgCl.valuation_def]; exact hs
  · rintro ⟨h1, h2⟩
    have h2' : Valued.v z ≤ 1 := h2
    rw [PadicAlgCl.valuation_def] at h2'
    exact ⟨⟨z, h1⟩, h2', rfl⟩

theorem Oof_norm_le (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h : Valued.v (o : Ql B.p) ≤ 1 := o.2.2
  rw [PadicAlgCl.valuation_def] at h; exact h

theorem coe_prime_pow (k : ℕ) : (((B.p : c.O) ^ k : c.O) : Ql B.p) = (B.p : Ql B.p) ^ k :=
  (map_pow (Oof B c.Ep).subtype (B.p : c.O) k).trans (congrArg (· ^ k) (map_natCast (Oof B c.Ep).subtype B.p))

theorem span_pow_iff (o : c.O) (k : ℕ) :
    (∃ z : c.O, o = (B.p : c.O) ^ k * z) ↔ ‖(o : Ql B.p)‖ ≤ ‖(B.p : Ql B.p)‖ ^ k := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Subring.coe_mul, coe_prime_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (Oof_norm_le c z)
  · intro h
    have hp : (B.p : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 B.fp.out.ne_zero
    refine ⟨⟨(o : Ql B.p) / (B.p : Ql B.p) ^ k, c.Ep.div_mem o.2.1 (pow_mem (natCast_mem c.Ep B.p) k), ?_⟩, ?_⟩
    · show Valued.v ((o : Ql B.p) / (B.p : Ql B.p) ^ k) ≤ 1
      rw [PadicAlgCl.valuation_def]
      have : ‖(o : Ql B.p) / (B.p : Ql B.p) ^ k‖ ≤ 1 := by
        rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity)
      exact this
    · apply Subtype.ext
      rw [Subring.coe_mul, coe_prime_pow]
      field_simp

theorem norm_p_lt_one : ‖(B.p : Ql B.p)‖ < 1 := by
  have h : ‖((B.p : ℚ_[B.p]) : PadicAlgCl B.p)‖ = ‖(B.p : ℚ_[B.p])‖ := PadicAlgCl.norm_extends B.p _
  have h2 : ((B.p : ℚ_[B.p]) : PadicAlgCl B.p) = (B.p : Ql B.p) := map_natCast (algebraMap ℚ_[B.p] (PadicAlgCl B.p)) _
  rw [h2] at h
  rw [h]; exact Padic.norm_p_lt_one

theorem compactSpace_G : CompactSpace (WeightGroup D × Dg D) := by
  have : ∀ v : D.P, CompactSpace (v.1.adicCompletionIntegers D.F) := fun v =>
    isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v.1)
  have : ∀ v : D.P, CompactSpace (v.1.adicCompletionIntegers D.F)ˣ := fun v => inferInstance
  have : CompactSpace (Dg D) := inferInstanceAs (CompactSpace (Fin D.r → ℤ_[B.p]))
  infer_instance

theorem finite_level (U : OpenSubgroup (WeightGroup D × Dg D)) : Finite ((WeightGroup D × Dg D) ⧸ U.toSubgroup) := by
  have := compactSpace_G D
  exact Subgroup.quotient_finite_of_isOpen _ U.isOpen'

variable {G : Type} [CommGroup G] [TopologicalSpace G]
abbrev IwasawaAlgebraOverIntegers (G : Type) [CommGroup G] [TopologicalSpace G] : Type := ArtinSoluble.Iwasawa c.O G

def cf (U : OpenSubgroup G) (x : IwasawaAlgebraOverIntegers c G) (q : G ⧸ U.toSubgroup) : c.O :=
  MonoidAlgebra.coeff (ArtinSoluble.Iwasawa.proj U x) q

def IsCoefficientwiseLimit (x : ℕ → IwasawaAlgebraOverIntegers c G) (y : IwasawaAlgebraOverIntegers c G) : Prop :=
  ∀ U q, Tendsto (fun n => (cf c U (x n) q : Ql B.p)) (hyperfilter ℕ : Filter ℕ) (𝓝 (cf c U y q : Ql B.p))

variable {c}

theorem cLim_of_isIwasawaUltralimit {x : ℕ → IwasawaAlgebraOverIntegers c G} {y : IwasawaAlgebraOverIntegers c G} (h : IsIwasawaUltralimit B.p x y) : IsCoefficientwiseLimit c x y := by
  intro U q
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt_one (B := B))
  filter_upwards [h U k] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hn
  rw [show (cf c U (x n) q : Ql B.p) - cf c U y q = ((cf c U (x n) q - cf c U y q : c.O) : Ql B.p) from rfl]
  refine (span_pow_iff c _ k).1 ⟨MonoidAlgebra.coeff z q, ?_⟩
  unfold cf
  rw [← Finsupp.sub_apply, ← MonoidAlgebra.coeff_sub, ← map_sub, ← hz]
  rw [show ((B.p : ArtinSoluble.Iwasawa.Level c.O U) ^ k) = algebraMap c.O _ ((B.p : c.O) ^ k) by rw [map_pow, map_natCast], mul_comm,
    ← Algebra.smul_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem isIwasawaUltralimit_of_cLim (hG : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup)) {x : ℕ → IwasawaAlgebraOverIntegers c G} {y : IwasawaAlgebraOverIntegers c G} (h : IsCoefficientwiseLimit c x y) : IsIwasawaUltralimit B.p x y := by
  intro U k
  have := hG U
  have hp : (0 : ℝ) < ‖(B.p : Ql B.p)‖ ^ k := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) k
  filter_upwards [eventually_all.2 fun q => (Metric.tendsto_nhds.1 (h U q)) _ hp] with n hn
  have hz : ∀ q, ∃ z : c.O, cf c U (x n) q - cf c U y q = (B.p : c.O) ^ k * z := by
    intro q
    refine (span_pow_iff c _ k).2 ?_
    have := hn q
    rw [dist_eq_norm] at this
    exact this.le
  choose z hz using hz
  refine Ideal.mem_span_singleton'.2 ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm z), ?_⟩
  rw [show ((B.p : ArtinSoluble.Iwasawa.Level c.O U) ^ k) = algebraMap c.O _ ((B.p : c.O) ^ k) by rw [map_pow, map_natCast], mul_comm,
    ← Algebra.smul_def]
  ext q
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  exact congrArg Subtype.val (hz q).symm

theorem cLim_limit_unique {x : ℕ → IwasawaAlgebraOverIntegers c G} {y y' : IwasawaAlgebraOverIntegers c G} (h : IsCoefficientwiseLimit c x y) (h' : IsCoefficientwiseLimit c x y') : y = y' :=
  ArtinSoluble.Iwasawa.ext fun U => MonoidAlgebra.ext <| Finsupp.ext fun q => Subtype.ext (tendsto_nhds_unique (h U q) (h' U q))

theorem coeff_transition {U V : OpenSubgroup G} (hUV : U ≤ V) [Fintype (G ⧸ U.toSubgroup)]
    (v : ArtinSoluble.Iwasawa.Level c.O U) (b : G ⧸ V.toSubgroup) :
    MonoidAlgebra.coeff (ArtinSoluble.Iwasawa.transition c.O hUV v) b =
      ∑ a, if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id _) hUV a = b
        then MonoidAlgebra.coeff v a else 0 := by
  show Finsupp.mapDomain _ (MonoidAlgebra.coeff v) b = _
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun a => by simp)]
  exact Finset.sum_congr rfl fun a _ => by simp [Finsupp.single_apply]

theorem exists_cLim_of_finite_quotients (hG : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup)) (x : ℕ → IwasawaAlgebraOverIntegers c G) : ∃ y, IsCoefficientwiseLimit c x y := by
  have hl : ∀ U q, ∃ l : c.O, Tendsto (fun n => (cf c U (x n) q : Ql B.p)) (hyperfilter ℕ : Filter ℕ) (𝓝 (l : Ql B.p)) := by
    intro U q
    obtain ⟨l, hl, hle⟩ := (isCompact_Oof c).ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun n => (cf c U (x n) q : Ql B.p))
      (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact univ_mem' fun n => (cf c U (x n) q).2)
    exact ⟨⟨l, hl⟩, hle⟩
  choose l hl using hl
  have hyc : ∀ (U : OpenSubgroup G) (q), ((fun V => have := hG V
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (l V))) U : ArtinSoluble.Iwasawa.Level c.O U).coeff q = l U q :=
    fun U q => rfl
  refine ⟨ArtinSoluble.Iwasawa.mk (fun V => have := hG V
      MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (l V))) ?_, fun U q => ?_⟩
  · intro U V hUV
    have := hG U
    let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
    refine MonoidAlgebra.ext (Finsupp.ext fun b => Subtype.ext ?_)
    refine tendsto_nhds_unique ?_ (hl V b)
    rw [coeff_transition hUV]
    simp only [hyc, AddSubmonoidClass.coe_finsetSum]
    have e : (fun n => (cf c V (x n) b : Ql B.p)) = fun n => ∑ a : G ⧸ U.toSubgroup,
        ((if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id _) hUV a = b
          then cf c U (x n) a else 0 : c.O) : Ql B.p) := by
      funext n
      rw [cf, ← ArtinSoluble.Iwasawa.transition_proj hUV, coeff_transition hUV, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [e]
    refine tendsto_finsetSum _ fun a _ => ?_
    split_ifs with ha
    · exact hl U a
    · simp
  · simp only [cf, ArtinSoluble.Iwasawa.proj_mk]
    exact hl U q

theorem IsCoefficientwiseLimit.add {x x' : ℕ → IwasawaAlgebraOverIntegers c G} {y y' : IwasawaAlgebraOverIntegers c G} (h : IsCoefficientwiseLimit c x y) (h' : IsCoefficientwiseLimit c x' y') :
    IsCoefficientwiseLimit c (fun n => x n + x' n) (y + y') := by
  intro U q
  simp only [cf, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Subring.coe_add]
  exact (h U q).add (h' U q)

theorem IsCoefficientwiseLimit.mul (hG : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup)) {x x' : ℕ → IwasawaAlgebraOverIntegers c G} {y y' : IwasawaAlgebraOverIntegers c G} (h : IsCoefficientwiseLimit c x y) (h' : IsCoefficientwiseLimit c x' y') :
    IsCoefficientwiseLimit c (fun n => x n * x' n) (y * y') := by
  intro U q
  have := hG U
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have e : ∀ z z' : IwasawaAlgebraOverIntegers c G, (cf c U (z * z') q : Ql B.p) = ∑ a, (cf c U z a : Ql B.p) * cf c U z' (a⁻¹ * q) := by
    intro z z'
    rw [cf, map_mul, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun a => by simp),
      AddSubmonoidClass.coe_finsetSum]
    rfl
  simp only [e]
  exact tendsto_finsetSum _ fun a _ => (h U a).mul (h' U _)

theorem cLim_const_seq (x : IwasawaAlgebraOverIntegers c G) : IsCoefficientwiseLimit c (fun _ => x) x := fun _ _ => tendsto_const_nhds

theorem cLim_of_eventually_proj_eq {x x' : ℕ → IwasawaAlgebraOverIntegers c G} {y : IwasawaAlgebraOverIntegers c G}
    (h : ∀ U : OpenSubgroup G, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ArtinSoluble.Iwasawa.proj U (x n) = ArtinSoluble.Iwasawa.proj U (x' n))
    (hx : IsCoefficientwiseLimit c x y) : IsCoefficientwiseLimit c x' y := by
  intro U q
  refine (hx U q).congr' ?_
  filter_upwards [h U] with n hn
  rw [cf, cf, hn]

variable {D : Datum B}

theorem eventually_sub (U : OpenSubgroup (WeightGroup D × Dg D)) : ∀ᶠ n in atTop, ∀ v : Fin D.r → ℤ_[B.p],
    (∀ i, (B.p : ℤ_[B.p]) ^ n ∣ v i) → ((1 : WeightGroup D), Multiplicative.ofAdd v) ∈ U := by
  have ho : IsOpen {v : Fin D.r → ℤ_[B.p] | ((1 : WeightGroup D), Multiplicative.ofAdd v) ∈ U} :=
    U.isOpen'.preimage (Continuous.prodMk_right (1 : WeightGroup D) |>.comp continuous_ofAdd)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 (show ((1 : WeightGroup D), Multiplicative.ofAdd (0 : Fin D.r → ℤ_[B.p])) ∈ U
    from U.one_mem')
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (y := ((B.p : ℝ)⁻¹)) (inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt))
  filter_upwards [eventually_ge_atTop m] with n hn v hv
  refine hb ?_
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (v i) n).2 (Ideal.mem_span_singleton.2 (hv i))
  refine h1.trans_lt (lt_of_le_of_lt ?_ hm)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast B.fp.out.one_lt.le)) hn

theorem pow_dvd_val_mul_sub_add (n : ℕ) (a b : DiamondGroupModPow D n) (i : Fin D.r) : (B.p : ℤ_[B.p]) ^ n ∣
    ((Multiplicative.toAdd (a * b) i).val : ℤ_[B.p]) -
      (((Multiplicative.toAdd a i).val : ℤ_[B.p]) + ((Multiplicative.toAdd b i).val : ℤ_[B.p])) := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  set x := Multiplicative.toAdd a i
  set y := Multiplicative.toAdd b i
  rw [show Multiplicative.toAdd (a * b) i = x + y from rfl]
  have h := Nat.div_add_mod (x.val + y.val) (B.p ^ n)
  rw [← ZMod.val_add] at h
  refine ⟨-(((x.val + y.val) / B.p ^ n : ℕ) : ℤ_[B.p]), ?_⟩
  have h' : (B.p : ℤ_[B.p]) ^ n * (((x.val + y.val) / B.p ^ n : ℕ) : ℤ_[B.p]) + ((x + y).val : ℤ_[B.p]) =
      (x.val : ℤ_[B.p]) + (y.val : ℤ_[B.p]) := by exact_mod_cast h
  linear_combination h'

theorem eventually_liftD_mul (U : OpenSubgroup (WeightGroup D × Dg D)) : ∀ᶠ n in atTop, ∀ a b : DiamondGroupModPow D n,
    (((1 : WeightGroup D), diamondRepresentativeLift (a * b)) : (WeightGroup D × Dg D) ⧸ U.toSubgroup) =
      (((1 : WeightGroup D), diamondRepresentativeLift a) * ((1 : WeightGroup D), diamondRepresentativeLift b) : WeightGroup D × Dg D) := by
  filter_upwards [eventually_sub U] with n hn a b
  refine (QuotientGroup.eq.2 ?_).symm
  have e := hn (fun i => ((Multiplicative.toAdd (a * b) i).val : ℤ_[B.p]) -
      (((Multiplicative.toAdd a i).val : ℤ_[B.p]) + ((Multiplicative.toAdd b i).val : ℤ_[B.p]))) (pow_dvd_val_mul_sub_add n a b)
  refine (Eq.subst (motive := fun z => z ∈ U) ?_ e : _ ∈ U)
  refine Prod.ext (by simp) ?_
  apply Multiplicative.toAdd.injective
  funext i
  simp [diamondRepresentativeLift]
  ring

variable (D)

theorem lsum_single {R S M : Type} [CommRing R] [CommRing S] [CommMonoid M] [Fintype M] (ι : R →+* S) (g : M → S)
    (m : M) (r : R) : ∑ e, ι (MonoidAlgebra.coeff (MonoidAlgebra.single m r) e) * g e = ι r * g m := by
  rw [Finset.sum_eq_single m]
  · simp [MonoidAlgebra.coeff_single]
  · intro b _ hb
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hb]
  · exact fun h => absurd (Finset.mem_univ m) h

theorem lsum_mul {R S M : Type} [CommRing R] [CommRing S] [CommMonoid M] [Fintype M] (ι : R →+* S) (g : M → S)
    (hg : ∀ a b, g (a * b) = g a * g b) (s t : MonoidAlgebra R M) :
    ∑ e, ι (MonoidAlgebra.coeff (s * t) e) * g e =
      (∑ e, ι (MonoidAlgebra.coeff s e) * g e) * ∑ e, ι (MonoidAlgebra.coeff t e) * g e := by
  induction s using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, Finset.sum_add_distrib, hx, hy]
  | single e a =>
    induction t using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib, hx, hy]
    | single e' a' =>
      rw [MonoidAlgebra.single_mul_single, lsum_single, lsum_single, lsum_single, hg, map_mul, mul_mul_mul_comm]

theorem liftS_eq_sum {n : ℕ} (s : LevelWeightDiamondAlgebra D c n) : liftLevelToIwasawa D c s = ∑ e : DiamondGroupModPow D n,
    inW D c (MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) e) * ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e) := rfl

theorem coeff_add_monoidAlgebra_level {n : ℕ} (s t : LevelWeightDiamondAlgebra D c n) : MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s + t) =
    MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) +
      MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from t) :=
  MonoidAlgebra.coeff_add _ _

theorem lsum_add {R S M : Type} [CommRing R] [CommRing S] [Fintype M] (ι : R →+* S) (g : M → S) (s t : MonoidAlgebra R M) :
    ∑ e, ι (MonoidAlgebra.coeff (s + t) e) * g e =
      ∑ e, ι (MonoidAlgebra.coeff s e) * g e + ∑ e, ι (MonoidAlgebra.coeff t e) * g e := by
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem lsum_mul_map {R S T M : Type} [CommRing R] [CommRing S] [CommRing T] [CommMonoid M] [Fintype M]
    (ι : R →+* S) (g : M → S) (P : S →+* T) (hg : ∀ a b, P (g (a * b)) = P (g a) * P (g b)) (s t : MonoidAlgebra R M) :
    P (∑ e, ι (MonoidAlgebra.coeff (s * t) e) * g e) =
      P (∑ e, ι (MonoidAlgebra.coeff s e) * g e) * P (∑ e, ι (MonoidAlgebra.coeff t e) * g e) := by
  simp only [map_sum, map_mul]
  exact lsum_mul (P.comp ι) (fun e => P (g e)) hg s t

set_option maxHeartbeats 800000 in
theorem liftS_add {n : ℕ} (s t : LevelWeightDiamondAlgebra D c n) : liftLevelToIwasawa D c (s + t) = liftLevelToIwasawa D c s + liftLevelToIwasawa D c t :=
  lsum_add (inW D c) (fun e => ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e)) s t

set_option maxHeartbeats 800000 in
theorem eventually_proj_liftS_mul (U : OpenSubgroup (WeightGroup D × Dg D)) : ∀ᶠ n in atTop, ∀ s t : LevelWeightDiamondAlgebra D c n,
    ArtinSoluble.Iwasawa.proj U (liftLevelToIwasawa D c (s * t)) = ArtinSoluble.Iwasawa.proj U (liftLevelToIwasawa D c s) * ArtinSoluble.Iwasawa.proj U (liftLevelToIwasawa D c t) := by
  filter_upwards [eventually_liftD_mul U] with n hn
  intro s t
  refine lsum_mul_map (inW D c) (fun e => ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e)) (ArtinSoluble.Iwasawa.proj U).toRingHom ?_ s t
  intro a b
  show ArtinSoluble.Iwasawa.proj U _ = ArtinSoluble.Iwasawa.proj U _ * ArtinSoluble.Iwasawa.proj U _
  rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.proj_of, hn, MonoidAlgebra.single_mul_single, one_mul]
  rfl

theorem liftS_one (n : ℕ) : liftLevelToIwasawa D c (1 : LevelWeightDiamondAlgebra D c n) = 1 := by
  refine (lsum_single (inW D c) (fun e => ArtinSoluble.Iwasawa.of c.O (1, diamondRepresentativeLift e)) (1 : DiamondGroupModPow D n) 1).trans ?_
  rw [map_one, one_mul]
  have : diamondRepresentativeLift (B := B) (D := D) (1 : DiamondGroupModPow D n) = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    simp [diamondRepresentativeLift]
  rw [this]; exact map_one _

theorem exists_lim : ∃ l : bS D c →+* WeightDiamondIwasawaAlgebra D c, ∀ s x, IsLimS D c s x ↔ l s = x := by
  have hG := finite_level D
  have hfree : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  choose l hl using fun s : bS D c => exists_cLim_of_finite_quotients (c := c) hG fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n)
  refine ⟨{ toFun := l, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun s x => ⟨fun h => ?_, ?_⟩⟩
  · refine cLim_limit_unique (hl 1) ?_
    have : (fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from (1 : bS D c)) n)) = fun _ => 1 := funext (liftS_one D)
    rw [this]; exact cLim_const_seq 1
  · intro s t
    refine cLim_limit_unique (hl (s * t)) (cLim_of_eventually_proj_eq (fun U => ?_) ((hl s).mul hG (hl t)))
    filter_upwards [hfree (eventually_proj_liftS_mul D (c := c) U)] with n hn
    rw [map_mul]; exact (hn _ _).symm
  · refine cLim_limit_unique (hl 0) ?_
    have : (fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from (0 : bS D c)) n)) = fun _ => 0 := by
      funext n
      show liftLevelToIwasawa D c (0 : LevelWeightDiamondAlgebra D c n) = 0
      have := liftS_add D (c := c) (0 : LevelWeightDiamondAlgebra D c n) 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    rw [this]; exact cLim_const_seq 0
  · intro s t
    refine cLim_limit_unique (hl (s + t)) ?_
    have : (fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s + t) n)) =
        fun n => liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from s) n) + liftLevelToIwasawa D c ((show ∀ n, LevelWeightDiamondAlgebra D c n from t) n) :=
      funext fun n => liftS_add D _ _
    rw [this]; exact (hl s).add (hl t)
  · exact cLim_limit_unique (hl s) (cLim_of_isIwasawaUltralimit h)
  · rintro rfl
    exact isIwasawaUltralimit_of_cLim hG (hl s)

theorem exists_base : ∃ (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (_ : ∀ s x, IsLimS D c s x ↔ l s = x) (b : Bse D c)
    (e : b.A ≃+* WeightDiamondIwasawaAlgebra D c), ∀ s, e (b.s s) = l s := by
  obtain ⟨l, hl⟩ := exists_lim D (c := c)
  exact ⟨l, hl, ⟨WeightDiamondIwasawaAlgebra D c, l, Or.inl ⟨RingEquiv.refl _, fun x z h => (hl x z).1 h⟩⟩, RingEquiv.refl _, fun s => rfl⟩

end ArtinGaloisProofs.f2_22
