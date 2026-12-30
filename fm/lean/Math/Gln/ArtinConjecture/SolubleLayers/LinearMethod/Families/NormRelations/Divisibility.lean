import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.FamilyDivisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values

noncomputable section
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {G H A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (maximalIdeal A) A] {E : Edge p G} {E' : Edge p H} {Θ F : E.𝔸 A}

local instance (priority := low) padicAlg : NormedAlgebra ℚ_[p] (Ultra ℂ_[p]) := .restrictScalars ℚ_[p] ℂ_[p] _

abbrev up : Chars G ℂ_[p] →* Chars G (Ultra ℂ_[p]) := Chars.map (algebraMap _ _) Ultra.norm_const

theorem coe_up (χ : Chars G ℂ_[p]) (g) : (up χ g).1 = algebraMap ℂ_[p] _ (χ g) := rfl

theorem val_up (ι : A →+* Ultra ℂ_[p]) (χ : Chars G ℂ_[p]) : E.val ι Θ (up χ) = E.val ι Θ χ := by
  have : E.t (up χ) = algebraMap _ _ (E.t χ) := by simp only [Edge.t, coe_up, map_sub, map_one]
  simp only [Edge.val, Bdry.val, ev, this, coe_up, ← map_pow, ← map_inv₀, algebraMap_smul]

theorem root_mem {k K : Type} [Field k] [IsAlgClosed k] [Field K] (f : k →+* K) {z : K} {n : ℕ} (n0 : 0 < n) (h : z ^ n = 1) : ∃ a, f a = z :=
  (IsAlgClosed.splits _).mem_range_of_isRoot (i := f) (Polynomial.X_pow_sub_C_ne_zero n0 1) (by simp [h])

theorem descend (f : G →* Ultra ℂ_[p]) (c : Continuous f) {n : ℕ} (n0 : 0 < n) (h : ∀ g, f g ^ n = 1) :
    ∃ ξ : Chars G ℂ_[p], IsOfFinOrder ξ ∧ ∀ g, algebraMap ℂ_[p] _ (ξ g) = f g := by
  choose a e using fun g => root_mem (algebraMap ℂ_[p] _) n0 (h g)
  have i := algebraMap_isometry ℂ_[p] (Ultra ℂ_[p])
  exact ⟨⟨MonoidHom.toHomUnits ⟨⟨a, i.injective (by simp [e])⟩, fun _ _ => i.injective (by simp [e])⟩,
    .of_coeHom_comp (i.comp_continuous_iff.1 (c.congr fun g => (e g).symm))⟩, isOfFinOrder_iff_pow_eq_one.2
      ⟨n, n0, DFunLike.ext _ _ fun g => Units.ext (by rw [ContinuousMonoidHom.pow_apply]; exact i.injective (a₁ := a g ^ n) (by simp [e, h]))⟩, e⟩

theorem pow_eq {G C : Type} [Group G] [TopologicalSpace G] [NormedField C] {ξ : G →ₜ* Cˣ} (h : IsOfFinOrder ξ) : ∃ n > 0, ∀ g, (ξ g).1 ^ n = 1 :=
  h.exists_pow_eq_one.imp fun _ h => ⟨h.1, fun g => by simpa using congr(($(h.2) g).1)⟩

variable (p) in
def 𝔽 : Subfield (Ultra ℂ_[p]) := ⨆ C : Coef p, Rat.fld C.WW.subtype

theorem mem_𝔽 {z} : z ∈ 𝔽 p ↔ ∃ C : Coef p, z ∈ Rat.fld C.WW.subtype := Subfield.mem_iSup_of_directed <| Monotone.directed_le
  fun _ _ h => closure_mono (Subfield.closure_mono (by simpa using Coef.ultralimitRing_mono h))

theorem eventually_mem_integers_of_isOfFinOrder {G : Type} [Group G] [TopologicalSpace G] {ξ : G →ₜ* ℂ_[p]ˣ} (h : IsOfFinOrder ξ) :
    ∀ᶠ C : Coef p in atTop, ∀ g, (ξ g).1 ∈ C.IntegersInComplexPadic := by
  obtain ⟨n, n0, h⟩ := pow_eq h
  refine ((Polynomial.nthRootsFinset n (1 : ℂ_[p])).eventually_all (p := fun z (C : Coef p) => z ∈ C.IntegersInComplexPadic) |>.2 fun z hz => ?_).mono
    fun C k g => k _ ((Polynomial.mem_nthRootsFinset n0 _).2 (h g))
  rw [Polynomial.mem_nthRootsFinset n0] at hz
  have one : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 (by rw [← norm_pow, hz, norm_one])
  obtain ⟨a, rfl⟩ := root_mem (algebraMap (PadicAlgCl p) _) n0 hz
  rw [norm_algebraMap'] at one
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a)
  exact (eventually_ge_atTop ⟨.adjoin ℚ_[p] {a}⟩).mono fun C le =>
    Coef.Oc_le_Oc_of_le le (⟨a, ⟨IntermediateField.mem_adjoin_simple_self _ a, one⟩, rfl⟩)

theorem exists_coef {G : Type} [Group G] [TopologicalSpace G] {ξ : G →ₜ* ℂ_[p]ˣ} (h : IsOfFinOrder ξ) :
    ∀ᶠ C : Coef p in atTop, ∀ g, (ξ g).1 ∈ C.Br := (eventually_mem_integers_of_isOfFinOrder h).mono fun _ k g => Coef.Oc_le_Br (k g)

theorem const_mem {C : Coef p} {z} (h : z ∈ C.Br) : algebraMap ℂ_[p] _ z ∈ Rat.fld C.WW.subtype :=
  Rat.mem_fld (ι := C.WW.subtype) ⟨_, C.mem_ultralimitRing.2 ⟨_, fun _ => h, .const z⟩⟩

theorem valAt_mem (y : Pt p A) (h : OverAt E y.x Θ) (z : Roots p ℂ_[p]) {ξ} (f : IsOfFinOrder ξ) :
    ∀ᶠ n in atTop, valAt E y.x Θ (E.θ z n * ξ) ∈ 𝔽 p := by
  filter_upwards [(E.tendsto_θ_mul z ξ).eventually (y.valAt_eq h),
    (E.tendsto_along z ξ).eventually (E.hasSum_lc y.C.isPoint_ultralimitRing (y.overAt_iff.1 h) ξ)] with n e s
  obtain ⟨C, le, a, b⟩ := ((eventually_ge_atTop y.C).and ((exists_coef f).and (exists_coef ((E.isOfFinOrder_θ z n).mul f)))).exists
  rw [e, ← s.tsum_eq]
  refine mem_𝔽.2 ⟨C, tsum_mem Rat.isClosed_fld fun i => ?_⟩
  rw [Algebra.smul_def, map_zpow₀, Edge.t]
  refine mul_mem (zpow_mem (const_mem (sub_mem (b _) (one_mem _))) _) (Rat.isClosed_fld.mem_of_tendsto
    (Integ.tendsto_riemannSum_integral (p := p) (hM := y.C.isPoint_ultralimitRing.bdd.choose_spec) (hf := Units.continuous_val.comp ξ.continuous) _) (.of_forall fun U => ?_))
  rw [Integ.riemannSum₃, Integ.S_mapDomain]
  refine Subfield.sum_mem _ fun g _ => ?_
  beta_reduce; rw [Algebra.smul_def]
  exact mul_mem (const_mem (a _)) (Rat.mem_fld (ι := C.WW.subtype) (Coef.inclusionUltralimitRing le _))

theorem bounded {z} (h : z ∈ 𝔽 p) : ∀ᶠ k : ℕ in atTop, ∀ᶠ C : Coef p in atTop, (p : Ultra ℂ_[p]) ^ k * z ∈ C.WW := by
  obtain ⟨C, h⟩ := mem_𝔽.1 h
  have lt : ‖(p : Ultra ℂ_[p])‖ < 1 := (Rat.norm_lt C.isPoint_ultralimitRing).2 (PComplete.mem_maximalIdeal p C.WW)
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const z).norm.eventually_le_const (u := 1) (by simp)] with k le
  obtain ⟨a, e⟩ := Rat.exists_eq p C.isPoint_ultralimitRing Subtype.val_injective (mul_mem (pow_mem (natCast_mem _ p) k) h) le
  exact (eventually_ge_atTop C).mono fun _ l => e ▸ Coef.ultralimitRing_mono l a.2

theorem retract {K : Type} [Field K] (k : Subfield K) (Q : Polynomial K) : ∃ R : Polynomial K, (∀ i, R.coeff i ∈ k) ∧
    ∀ a ∈ k, ∀ b ∈ k, Q.eval a * b ∈ k → Q.eval a * b = R.eval a * b := by
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero' K)
  have lin : ∀ z, ∀ a ∈ k, (l (z * a)).1 = l z * a := fun z a h => by
    rw [mul_comm, mul_comm _ a]; exact congrArg Subtype.val (l.map_smul ⟨a, h⟩ z)
  refine ⟨.map k.subtype (∑ i ∈ Q.support, .monomial i (l (Q.coeff i))), fun i => by rw [Polynomial.coeff_map]; exact Subtype.prop _,
    fun a ha b hb h => ?_⟩
  have := lin 1 _ h
  rw [e, k.coe_one, one_mul, lin _ b hb] at this
  rw [← this, Q.eval_eq_sum]
  simp [Polynomial.sum, Polynomial.map_sum, Polynomial.eval_finsetSum, lin _ _ (pow_mem ha _)]

theorem over_eul (y : Pt p A) (P g) : OverAt E y.x (eul E P g) := y.overAt_of_isOver (Bdry.isOver_algebraMap _)

theorem val_eul {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] [NormedAlgebra K (Ultra ℂ_[p])]
    (y : Pt p A) (h : OverAt E y.x F) (P g) :
    ∀ᶠ χ in E.near K, valAt E y.x (eul E P g * F) χ = (P.map y.x).eval (algebraMap K _ (χ g)) * valAt E y.x F χ := by
  filter_upwards [(over_eul y P g).valAt_mul h, y.valAt_eul P g] with χ a b
  rw [a, b, Polynomial.eval_map]

variable (E) in
def Ratio (Θ F : Chars G ℂ_[p] → Ultra ℂ_[p]) (Q : Polynomial (Ultra ℂ_[p])) (g : G) (z : Roots p ℂ_[p]) (δ : Chars G ℂ_[p]) : Prop :=
  ∀ ξ, IsOfFinOrder ξ → ∃ᶠ χ in atTop.map (E.θ z · * (δ * ξ)), Θ χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * F χ

variable {Q : Polynomial (Ultra ℂ_[p])} {g : G} {z : Roots p ℂ_[p]} {δ : Chars G ℂ_[p]}

theorem Ratio.mp {Θ F} (h : Ratio E Θ F Q g z δ) (P : Chars G ℂ_[p] → Prop)
    (k : ∀ᶠ χ in E.near ℂ_[p], Θ χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * F χ → P χ) (ξ) (f : IsOfFinOrder ξ) :
    ∃ᶠ n in atTop, P (E.θ z n * (δ * ξ)) := frequently_map.1 ((h ξ f).mp (k.filter_mono (E.tendsto_θ_mul z _)))

theorem Ratio.near {y : Pt p A} (h : Ratio E (valAt E y.x Θ) (valAt E y.x F) Q g z δ) (a : OverAt E y.x Θ) (b : OverAt E y.x F) (ξ) :
    ∀ᶠ n in atTop, valAt E y.x Θ (E.θ z n * ξ) = Q.eval (algebraMap ℂ_[p] _ ((E.θ z n * ξ) g)) * valAt E y.x F (E.θ z n * ξ) := by
  let m {Θ} (h : OverAt E y.x Θ) : E.valAlg (Ultra ℂ_[p]) y.C.WW.subtype := ⟨_, Algebra.subset_adjoin ⟨_, 1, y.overAt_iff.1 h, rfl⟩⟩
  let f := m a - Q.aeval (m (over_eul y .X g)) * m b
  have e : ∀ᶠ χ in E.near ℂ_[p], f.1 (up χ) = 0 ↔ valAt E y.x Θ χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * valAt E y.x F χ := by
    filter_upwards [y.valAt_eq a, y.valAt_eq b, y.valAt_eq (over_eul y .X g), y.valAt_eul .X g] with χ a b c d
    simp only [f, m, Subalgebra.coe_sub, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe, Pi.sub_apply, Pi.mul_apply,
      Polynomial.aeval_fn_apply, one_mul, val_up, ← a, ← b, ← c, d, Polynomial.eval₂_X, sub_eq_zero, Polynomial.coe_aeval_eq_eval]
  have := E.eventually_eq_zero y.C.isPoint_ultralimitRing (z.map (algebraMap _ _)) f.2 (up δ) fun ξ fin => by
    obtain ⟨n, n0, k⟩ := pow_eq fin
    obtain ⟨η, fη, k⟩ := descend ((Units.coeHom _).comp ξ.toMonoidHom) (Units.continuous_val.comp ξ.continuous) n0 k
    obtain rfl : up η = ξ := DFunLike.ext _ _ fun g => Units.ext (k g)
    simpa only [map_mul, Edge.map_θ] using h.mp (fun χ => f.1 (up χ) = 0) (e.mono fun _ => Iff.mpr) η fη
  filter_upwards [(E.tendsto_θ_mul (z.map (algebraMap _ _)) (up ξ)).eventually this, (E.tendsto_θ_mul z ξ).eventually e] with n a e
  exact e.1 (by rwa [map_mul, Edge.map_θ])

theorem Ratio.eqAt {u v x} (h : Ratio E u v Q g z δ) (a : OverAt E x Θ) (b : OverAt E x F)
    (k : ∀ᶠ χ in E.near ℂ_[p], u χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * v χ → valAt E x Θ χ = valAt E x F χ) : EqAt E x Θ F :=
  a.eqAt b z δ (h.mp (fun χ => valAt E x Θ χ = valAt E x F χ) k)

theorem dvd_cancel [IsDomain A] (h : Regular E F) {c : A} (c0 : c ≠ 0) (d : F ∣ algebraMap A _ c * Θ) : F ∣ Θ := by
  obtain ⟨q, e⟩ := d
  have := h.mem_of_mul (F := q) (.span {c})
  simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨q, rfl⟩ := this ⟨_, e.symm⟩
  refine ⟨q, Module.Flat.isSMulRegular_of_nonZeroDivisors (M := E.𝔸 A) (mem_nonZeroDivisors_of_ne_zero c0) ?_⟩
  simp only [Algebra.smul_def, e]; ring

theorem eul_C (c : A) : eul E (.C c) g = algebraMap A _ c := by rw [eul, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply]

abbrev taut (C : Coef p) : Pt p C.WW := ⟨C, .id _⟩

theorem at_spec (y : Pt p A) (h : OverAt E y.x Θ) : OverAt E (taut y.C).x (E.spec y.f Θ) ∧
    ∀ᶠ χ in E.near ℂ_[p], valAt E (taut y.C).x (E.spec y.f Θ) χ = valAt E y.x Θ χ :=
  ⟨((taut y.C).overAt_spec y.f).2 h, (taut y.C).valAt_map y.f E.isHom_id h⟩

theorem Ratio.dvd {y : Pt p A} {P : Polynomial A} (h : Ratio E (valAt E y.x Θ) (valAt E y.x F) (P.map y.x * Q) g z δ)
    (a : OverAt E y.x Θ) (b : OverAt E y.x F) (h0 : P.coeff 0 = 1) (inf : ¬ IsOfFinOrder g) :
    ∃ y' : Pt p A, y'.x = y.x ∧ E.spec y'.f (eul E P g) ∣ E.spec y'.f Θ := by
  obtain ⟨R, mem, eR⟩ := retract (𝔽 p) Q
  have c := (over_eul y P g).mul b
  have r : Ratio E (valAt E y.x Θ) (valAt E y.x (eul E P g * F)) R g z 1 := fun ξ f => by
    rw [one_mul]
    refine (eventually_map.2 ?_).frequently
    filter_upwards [h.near a b ξ, (E.tendsto_θ_mul z ξ).eventually (val_eul y b P g), valAt_mem y a z f, valAt_mem y c z f] with n e k m m'
    rw [mul_comm _ Q, Polynomial.eval_mul, mul_assoc, ← k] at e
    exact e.trans (eR _ (mem_𝔽.2 ((exists_coef ((E.isOfFinOrder_θ z n).mul f)).exists.imp fun _ h => const_mem (h g))) _ m' (e ▸ m))
  obtain ⟨k, hk⟩ := (R.support.eventually_all.2 fun i _ => bounded (mem i)).exists
  obtain ⟨y', e, hC⟩ : ∃ y' : Pt p A, y'.x = y.x ∧ ∀ i ∈ R.support, (p : Ultra ℂ_[p]) ^ k * R.coeff i ∈ y'.C.WW :=
    ((eventually_ge_atTop y.C).and (R.support.eventually_all.2 hk)).exists.elim fun _ h => ⟨y.up h.1, rfl, h.2⟩
  obtain ⟨R', e'⟩ := (Polynomial.mem_lifts _).1 <| (Polynomial.lifts_iff_coeff_lifts (f := (taut y'.C).x) (.C ((p : Ultra ℂ_[p]) ^ k) * R)).2 fun i =>
    ⟨⟨_, (em (i ∈ R.support)).elim (hC i) fun h => by simp [Polynomial.notMem_support_iff.1 h]⟩, by rw [Polynomial.coeff_C_mul]; rfl⟩
  rw [← e] at a c r
  obtain ⟨a, ea⟩ := at_spec y' a
  obtain ⟨c, ec⟩ := at_spec y' c
  have key := eq_of_dense (E := E) (Θ := eul E (.C ((p : y'.C.WW) ^ k)) g * E.spec y'.f Θ) (F := eul E R' g * E.spec y'.f (eul E P g * F))
    fun u h => Subtype.ext <| h (taut y'.C).x <| r.eqAt ((over_eul _ _ _).mul a) ((over_eul _ _ _).mul c) <| by
      filter_upwards [ea, ec, val_eul _ a (.C ((p : y'.C.WW) ^ k)) g, val_eul _ c R' g] with χ ea ec va vc h
      rw [va, vc, ea, ec, h, e', Polynomial.eval_C_mul, Polynomial.map_C, Polynomial.eval_C, map_pow, map_natCast, mul_assoc]
  rw [eul_C, RingHom.map_mul] at key
  have : CharZero (Ultra ℂ_[p]) := algebraRat.charZero _
  refine ⟨y', e, dvd_cancel ?_ (NeZero.ne _) (((dvd_mul_right _ _).mul_left _).trans key.symm.dvd)⟩
  rw [spec_eul]; exact regular_eul (by simp [h0]) inf

theorem ker_aux {R R' : Type} [CommRing R] [CommRing R'] [IsNoetherianRing R] {I : Ideal R} {I' : Ideal R'} {T T'} (f : R →+* R')
    (s : Function.Surjective f) (F : Bdry I T →+* Bdry I' T') (e : ∀ a, F (algebraMap R _ a) = algebraMap _ _ (f a)) (hI : I' ≤ I.map f)
    (hT : ∃ u, f u = T' ∧ IsUnit (algebraMap R (Bdry I T) u)) {J : Ideal (Bdry I T)} (k : ∀ a, f a = 0 → algebraMap R _ a ∈ J) :
    ∃ l : _ →+* _, l.comp F = Ideal.Quotient.mk J := by
  obtain ⟨j, ej⟩ : ∃ j : R' →+* _, ∀ a, j (f a) = Ideal.Quotient.mk J (algebraMap R _ a) :=
    ⟨_, f.liftOfSurjective_comp_apply s ⟨(Ideal.Quotient.mk J).comp (algebraMap R _), fun a h => Ideal.Quotient.eq_zero_iff_mem.2 (k a h)⟩⟩
  let K := (Bdry.ideal I T).map (Ideal.Quotient.mk J)
  have : IsAdicComplete K (Bdry I T ⧸ J) := (IsAdicComplete.map_algebraMap_iff (S := Bdry I T ⧸ J) (Bdry.ideal I T) _).2 (CA.isAdicComplete_of_finite _)
  have m : ∀ a ∈ I, j (f a) ∈ K := fun a h => ej a ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ h)
  obtain ⟨u, rfl, hu⟩ := hT
  refine ⟨Bdry.lift K j (Ideal.map_le_iff_le_comap.2 (hI.trans (Ideal.map_le_iff_le_comap.2 m))) (ej u ▸ hu.map _), Bdry.hom_ext K ?_ ?_⟩ <;>
    simp only [RingHom.comp_apply, e, Bdry.lift_algebraMap]
  exacts [m, ej]

theorem mem_of_dvd {φ : G →ₜ* H} (h : E.IsHom E' φ) (s : Function.Surjective φ) (hD : ∀ d ∈ E'.D, ∃ g ∈ E.D, φ g = d) {J : Ideal (E.𝔸 A)}
    (k : ∀ a, Iwasawa.push A φ a = 0 → algebraMap _ _ a ∈ J) (hF : F ∈ J) (d : Edge.map h (.id A) F ∣ Edge.map h (.id A) Θ) : Θ ∈ J := by
  obtain ⟨l, e⟩ := ker_aux (Iwasawa.push A φ).toRingHom (Iwasawa.push_surjective s) (Edge.map h (.id A)) (by simp [Iwasawa.mapCoeff_id])
    (E'.I_le (fun a h => by simpa using Ideal.mem_map_of_mem (Iwasawa.push A φ).toRingHom (E.algebraMap_mem_I h)) fun d hd l => by
      obtain ⟨g, m, rfl⟩ := hD d hd
      simpa using Ideal.mem_map_of_mem (Iwasawa.push A φ).toRingHom (E.of_sub_one_mem_I A m ((h.ker _ m).1 l)))
    ((hD _ E'.γ_mem).elim fun g m => ⟨.of A g - 1, by simp [Edge.T, m.2],
      E.isUnit_of_sub_mem m.1 (mt (h.ker _ m.1).2 (m.2 ▸ E'.ℓ_γ)) (by simp)⟩) k
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← e] at hF ⊢
  exact zero_dvd_iff.1 (hF ▸ map_dvd l d)

theorem map_eul {φ : G →ₜ* H} (h : E.IsHom E' φ) (P) : Edge.map h (.id A) (eul E P g) = eul E' P (φ g) := by
  simp [eul, Iwasawa.mapCoeff_id, ← Polynomial.aeval_algHom_apply]

variable (p) in
theorem pow_sub_mem {d : A} (h : d - 1 ∈ maximalIdeal A) (n) : d ^ p ^ n - 1 ∈ maximalIdeal A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_mul, ← mul_geom_sum]
    exact Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 (by
      simpa [Ideal.Quotient.eq.2 h] using Ideal.Quotient.eq_zero_iff_mem.2 (PComplete.mem_maximalIdeal p A)))

theorem power_eq_one (f : AddChar ℤ_[p] A) (h : ∀ a, f a - 1 ∈ maximalIdeal A) {m : ℕ} (e : f 1 ^ m = 1) (a) : f a ^ m = 1 :=
  (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).2 fun n => by
    obtain ⟨b, k⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
    rw [show a = a.appr n • 1 + p ^ n • b by simp [← k], f.map_add_eq_mul, f.map_nsmul_eq_pow, f.map_nsmul_eq_pow, mul_pow,
      pow_right_comm, e, one_pow, one_mul, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ m) (pow_sub_mem p (h b) n)

variable (p) in
theorem exists_power {d : A} (h : d - 1 ∈ maximalIdeal A) : ∃ f : AddChar ℤ_[p] A, f 1 = d ∧ ∀ a, f a - 1 ∈ maximalIdeal A := by
  have pw := pow_sub_mem p h
  have cg : ∀ {n} {a b : ℕ}, (a : ZMod (p ^ n)) = b → Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) (d ^ a) = Ideal.Quotient.mk _ (d ^ b) :=
    fun {n a b} e => by
      rw [map_pow, map_pow]
      exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 e) (Ideal.Quotient.eq.2 (by simpa using pw n))
  have : ∀ a : ℤ_[p], ∃ f, ∀ n, Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) (d ^ (a.toZModPow n).val) = Ideal.Quotient.mk _ f :=
    fun a => IsPrecomplete.prec' _ fun le => cg (by simp [PadicInt.cast_toZModPow _ _ le])
  choose f e using this
  have ext : ∀ {a b : A}, (∀ n, Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) a = Ideal.Quotient.mk _ b) → a = b := IsHausdorff.eq_iff_smodEq.2
  have nat : ∀ m : ℕ, f m = d ^ m := fun m => ext fun n => (e _ n).symm.trans (cg (by simp))
  refine ⟨⟨f, by simpa using nat 0, fun a b => ext fun n => ?_⟩, by simpa using nat 1, fun a => ?_⟩
  · rw [map_mul, ← e, ← e, ← e, ← map_mul, ← pow_add]; exact cg (by simp)
  · have : d ^ (a.toZModPow 1).val - f a ∈ maximalIdeal A := by simpa using Ideal.Quotient.eq.1 (e a 1)
    exact Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 this).symm.trans (by simp [Ideal.Quotient.eq.2 h]))

theorem twist_inv (η : G →* Aˣ) (h h') : E.twist η h (E.twist η⁻¹ h' Θ) = Θ := by
  have e : ∀ a, E.twist η h (E.twist η⁻¹ h' (algebraMap (Iwasawa A G) _ a)) = algebraMap _ _ a := fun a => by
    rw [Edge.twist_algebraMap, Edge.twist_algebraMap]
    have k (e : Iwasawa A G ≃ₐ[A] Iwasawa A G) (h : ∀ g, e (.of A g) = .of A g) : e a = a :=
      RingHom.congr_fun (Iwasawa.eq_id (p := p) (F := e.toRingHom) e.commutes h) a
    rw [← AlgEquiv.trans_apply, k]
    intro g; simp; rw [← mul_assoc, ← map_mul]; simp
  exact RingHom.congr_fun (Bdry.hom_ext (F := (E.twist η h).comp (E.twist η⁻¹ h')) (F' := .id _) (E.𝕀 A)
    (fun a m => by rw [RingHom.comp_apply, e]; exact Ideal.mem_map_of_mem _ m) e) Θ

end ArtinSoluble.L.Fam.NormRelations
