import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Purity
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
variable (kb) in
structure IsGaloisRestrictionAlong (f : A →ₐ[ka] B) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) : Prop where
  cont : Continuous r
  surj : Function.Surjective r
  deg : ∀ g n, Deg ka g n ↔ Deg ka (r g) n
  frb : ∀ g n (z : B →ₐ[ka] kb), Frb z n g → Frb (z.comp f) n (r g)
theorem IsGaloisRestrictionAlong.geo {f : A →ₐ[ka] B} {r} (h : IsGaloisRestrictionAlong kb f r) (g) : Geo g ↔ Geo (r g) := by rw [← deg0 (ka := ka), h.deg, deg0]
variable (kb) in
theorem exists_isGaloisRestrictionAlong (f : A →ₐ[ka] B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ x, e (algebraMap A _ x) = algebraMap B _ (f x)) (ho : ∀ g : FractionFieldGaloisGroup A, ∃ g' : FractionFieldGaloisGroup B, ∀ x, g' (e x) = e (g x)) :
    ∃ r, IsGaloisRestrictionAlong kb f r ∧ ∀ g x, g (e x) = e (r g x) := by
  obtain ⟨r, h1, h2, h3, -⟩ := (localSystemRestriction_holds ka kb A B f fun x y h => inj (e.injective (by rw [he, he, h]))).2 e he
  refine ⟨r, ⟨h1, fun g => ?_, fun g n => ((h3 g).2 n).1, fun g n => ((h3 g).2 n).2⟩, h2⟩
  obtain ⟨g', h⟩ := ho g
  exact ⟨g', AlgEquiv.ext fun x => e.injective (by rw [← h2, h])⟩
theorem nf_iff {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} (h : ∀ g x, g (e x) = e (r g x)) (g) : g ∈ ImageFixingElements e ↔ r g = 1 := by
  simp [ImageFixingElements, h, AlgEquiv.ext_iff, e.injective.eq_iff]
variable (kb) in
theorem exists_isGaloisRestrictionAlong_localization_away {a : A} (ha : a ≠ 0) [IsDomain (Localization.Away a)] : ∃ r, IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A (Localization.Away a)) r := by
  obtain ⟨⟨e, he⟩, h⟩ := localSystemRestriction_holds ka kb A _ (IsScalarTower.toAlgHom ka A (Localization.Away a)) (algebraMap_localizationAway_injective ha)
  obtain ⟨r, h1, h2, h3, h4⟩ := h e he
  refine ⟨r, h1, (h4 fun y => ?_).2, fun g n => ((h3 g).2 n).1, fun g n => ((h3 g).2 n).2⟩
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj a y
  exact ⟨0, x, a ^ n, pow_ne_zero _ ha, by simpa using hx⟩
omit [IsDomain A] in
theorem loc_bij (a x : A) (n : ℕ) : Set.BijOn (fun z : Localization.Away a →ₐ[ka] kb => z.comp (IsScalarTower.toAlgHom ka A _)) (RationalPointsOfBasicOpen ka kb (algebraMap A _ x) n) (RationalPointsOfBasicOpen ka kb (a * x) n) := by
  refine ⟨fun z hz => ⟨?_, fun y => hz.2 _⟩, fun z _ z' _ h => ?_, fun z hz => ?_⟩
  · rw [map_mul]; exact mul_ne_zero ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map z).ne_zero hz.1
  · exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun y => AlgHom.congr_fun h y))
  · have h0 := hz.1
    rw [map_mul] at h0
    let z' : Localization.Away a →ₐ[ka] kb := IsLocalization.liftAlgHom (M := Submonoid.powers a) (f := z) (by
      rintro ⟨_, n, rfl⟩; simp [left_ne_zero_of_mul h0])
    have h1 : ∀ y, z' (algebraMap A _ y) = z y := fun y => by simp [z']
    refine ⟨z', ⟨by rw [h1]; exact right_ne_zero_of_mul h0, fun y => ?_⟩, AlgHom.ext h1⟩
    obtain ⟨m, y', hy⟩ := IsLocalization.Away.surj a y
    have := congrArg z' hy
    rw [map_mul, ← map_pow, h1, h1, ← eq_div_iff (by simp [left_ne_zero_of_mul h0])] at this
    rw [this, div_pow, hz.2, hz.2]
section
variable {f : A →ₐ[ka] B} {r} (h : IsGaloisRestrictionAlong kb f r) {X : LadicGaloisSystem l A} {a : A} {b : B}
theorem IsGaloisRestrictionAlong.unr (hu : X.Unr kb ka a) : (pull X r h.cont).Unr kb ka (f a) := fun z hz g hg => hu (z.comp f) hz _ (h.frb g 0 z hg)
theorem IsGaloisRestrictionAlong.rt (g) : rt (pull X r h.cont) g⁻¹ = rt X (r g)⁻¹ := by rw [← map_inv]; rfl
theorem IsGaloisRestrictionAlong.pu {io s} (hu : IsPureOfModulus ka kb X a io s) : IsPureOfModulus ka kb (pull X r h.cont) (f a) io s := fun n hn z hz g hg => by
  rw [h.rt]; exact hu n hn (z.comp f) hz _ (h.frb g n z hg)
theorem IsGaloisRestrictionAlong.ev (hP : Pts) (hb : Base ka kb l) (hN : Nice ka A a) (hN' : Nice ka B b) (hd : f a ∣ b) (hu : X.Unr kb ka a) {n} {z} (hz : z ∈ RationalPointsOfBasicOpen ka kb b n) :
    (pull X r h.cont).ev n z = X.ev n (z.comp f) := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb hN' hz
  rw [ev_eq hP hb hN' (unr_dvd (h.unr hu) hd) hz.1 hg, ev_eq hP hb hN hu (fun e => hz.1 (eq_zero_of_zero_dvd (e ▸ map_dvd z hd))) (h.frb g n z hg), h.rt]
theorem IsGaloisRestrictionAlong.cf : (pull X r h.cont).cofix (GeometricElements B) = X.cofix (GeometricElements A) := Submodule.ext fun v => by
  refine mem_cofix_iff.trans (Iff.trans ⟨fun H g hg => ?_, fun H g hg => H _ ((h.geo g).1 hg)⟩ (mem_cofix_iff (Z := X)).symm)
  obtain ⟨g, rfl⟩ := h.surj g
  exact H g ((h.geo g).2 hg)
theorem IsGaloisRestrictionAlong.ct (g) : ct (GeometricElements B) (pull X r h.cont) g = ct (GeometricElements A) X (r g) := congrArg (trC · (M X (r g))) h.cf
theorem IsGaloisRestrictionAlong.simple (hs : X.Simple) : (pull X r h.cont).Simple := ⟨hs.1, by
  have := hs.2
  rw [← h.surj.range_comp fun g => (X.ρ g).val] at this; exact this⟩
include h in
theorem IsGaloisRestrictionAlong.gm {m n : Type} {σ : FractionFieldGaloisGroup A → Matrix m n (PadicAlgCl l)} (H : HasGoodMatrixEntries fun g => σ (r g)) : HasGoodMatrixEntries σ := fun i j =>
  ⟨(h.cont.isClosedMap.isQuotientMap h.cont h.surj).continuous_iff.2 (H i j).1, (H i j).2.imp fun _ e => ⟨e.1, h.surj.forall.2 e.2⟩⟩
end
variable [Algebra A B] [IsScalarTower ka A B]
def RationalFibrePoints (b : B) (n : ℕ) (u : A →ₐ[ka] kb) : Set (B →ₐ[ka] kb) := {z | z b ≠ 0 ∧ Rat n z ∧ ∀ x, z (algebraMap A B x) = u x}
variable (ka kb) in
structure PushforwardCoinvariantData (b : B) (X : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) where
  a : A
  R0 : LadicGaloisSystem l A
  R1 : LadicGaloisSystem l A
  U : Matrix (Fin R0.d) (Fin X.d) (PadicAlgCl l)
  nice : Nice ka A a
  u0 : R0.Unr kb ka a
  u1 : R1.Unr kb ka a
  bs : IsRowBasis U (X.cofix (ImageFixingElements e))
  eq : ∀ g, M R0 (r g) * U = U * M X g
  tr : ∀ n, 1 ≤ n → ∀ u ∈ RationalPointsOfBasicOpen ka kb a n, ∑ᶠ z ∈ RationalFibrePoints b n u, X.tr n z = (Nat.card ka : PadicAlgCl l) ^ n * R0.tr n u - R1.tr n u
  pt : ∀ u : A →ₐ[ka] kb, u a ≠ 0 → ∃ n, 1 ≤ n ∧ ∃ z, z ∈ RationalFibrePoints b n u
theorem nonempty_pushforwardCoinvariantData (hP : Pts) (h1 : PushforwardRelDimOne) {b : B} {X : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} (hF : PushforwardHypotheses ka kb b X e) (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r)
    (hr : ∀ g x, g (e x) = e (r g x)) : Nonempty (PushforwardCoinvariantData ka kb b X e r) := by
  obtain ⟨hb, f1, f2, f3, f4, f5, f6⟩ := hF
  obtain ⟨a, R1, R2, p1, p2, p3, ⟨i, cy, p4, p5⟩, p6, p7⟩ := h1 ka kb l A B b X e hb f1 f2 f3 f4 f5 f6
  obtain ⟨U, hU⟩ := exists_matrix_vecMul_eq_linearMap (Submodule.subtype _ ∘ₗ i.toLinearMap)
  have bs : IsRowBasis U (X.cofix (ImageFixingElements e)) := by
    refine ⟨(rowBasis_iff_linearIndependent_and_span_eq.2 ⟨vecMul_injective_iff.1 fun x y (e : x ᵥ* U = y ᵥ* U) => i.injective (Subtype.ext (by simpa [hU] using e)), rfl⟩).1, fun v => ⟨fun hv => ⟨i.symm ⟨v, hv⟩, by simp [hU]⟩, ?_⟩⟩
    rintro ⟨y, rfl⟩; rw [hU]; exact (i y).2
  have eq : ∀ g, ((cy (r g) : PadicAlgCl l) • M R2 (r g)) * U = U * M X g := fun g => matrix_ext_vecMul fun v => by
    rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_smul, smul_vecMul, hU, hU]; exact p5 _ g (hr g) v
  obtain ⟨U', hU'⟩ := bs.1
  let R0 := mk (d := R2.d) ⟨⟨fun g => (cy g : PadicAlgCl l) • M R2 g, by simp⟩, fun x y => by simp [smul_smul, mul_comm]⟩ (h.gm (by
    convert ((HasGoodMatrixEntries.const U).mul (gm X)).mul (HasGoodMatrixEntries.const U') using 2 with g
    rw [← eq, Matrix.mul_assoc, hU', Matrix.mul_one]; rfl))
  have u0 : R0.Unr kb ka a := fun z hz g hg => M_one.2 (by
    change (cy g : PadicAlgCl l) • M R2 g = 1; rw [p4 0 z g hg, M_one.1 (p3 z hz g hg)]; simp)
  refine ⟨⟨a, R0, R1, U, p1, u0, p2, bs, eq, fun n hn u hu => (p6 n hn u hu.1 hu.2).trans ?_, fun u hu => ?_⟩⟩
  · obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb p1 hu
    congr 1
    rw [tr_eq hP hb p1 u0 hu.1 hg, ← p4 n u g hg]
    refine (tr_eq hP hb p1 p3 hu.1 hg).trans ?_
    change _ = _ * ((cy g⁻¹ : PadicAlgCl l) • M R2 g⁻¹).trace
    simp
  · obtain ⟨Q, q1, -, q2, -⟩ := p7 u hu
    have := (q2 1).not.1 (by simpa using (Ideal.ne_top_iff_one _).1 q1.ne_top)
    push Not at this
    obtain ⟨z, z1, z2, -⟩ := this
    have := f2.2.1
    obtain ⟨n, a, b⟩ := rat_ex hb z
    exact ⟨n, a, z, z1, b, z2⟩
theorem PushforwardCoinvariantData.pu (hP : Pts) (hb : Base ka kb l) {b : B} {X : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} (p : PushforwardCoinvariantData ka kb b X e r) (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r)
    (hN : Nice ka B b) {io s} (hs : 0 < s) (hu : IsPureOfModulus ka kb X b io s) : IsPureOfModulus ka kb p.R0 p.a io s := fun n hn u hu' g hg x hx => by
  obtain ⟨m, hm, z, z1, z2, z3⟩ := p.pt u hu'
  obtain ⟨g', hg'⟩ := exists_frb_of_mem_PQ hP hb hN (mem_PQ_mul ⟨z1, z2⟩ n)
  have h2 := h.frb _ _ _ hg'
  rw [show z.comp (IsScalarTower.toAlgHom ka A B) = u from AlgHom.ext z3, mul_comm] at h2
  have h3 : x ^ m ∈ rt p.R0 (r g'⁻¹) := by
    rw [map_inv, ← ev_eq hP hb p.nice p.u0 hu' h2, ev_eq hP hb p.nice p.u0 hu' (isFrobenius_pow₂ hg m), ← inv_pow, system_eigenvalues_pow]; exact Multiset.mem_map_of_mem _ hx
  have := hu _ (Nat.mul_pos hm hn) z z1 g' hg' _ (sub_root p.bs (p.eq _) h3)
  rwa [map_pow, norm_pow, mul_comm, pow_mul, pow_left_inj₀ (norm_nonneg _) (by positivity) (by omega)] at this
omit [Algebra A B] [IsScalarTower ka A B]
theorem isOfFinOrder_of_ne_zero_algebraicClosure [Finite A] (x : FractionFieldClosure A) (hx : x ≠ 0) : IsOfFinOrder x := by
  have : Finite (FractionRing A) := .of_surjective _ ((IsFractionRing.surjective_iff_isField (K := FractionRing A)).2 (Finite.isField_of_domain A))
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := FractionRing A) x)
  have : Finite (IntermediateField.adjoin (FractionRing A) {x}) := Module.finite_of_finite (FractionRing A)
  have := isOfFinOrder_of_finite (Units.mk0 (IntermediateField.AdjoinSimple.gen (FractionRing A) x) fun h => hx (congrArg Subtype.val h))
  exact ((algebraMap _ (FractionFieldClosure A)).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder this
theorem deg_all [Finite A] (hb : Base ka kb l) {g : FractionFieldGaloisGroup A} {n : ℕ} (h : Deg ka g n) (x : FractionFieldClosure A) : g x = x ^ Nat.card ka ^ n := by
  by_cases hx : x = 0
  · have := q2 hb; rw [hx, map_zero, zero_pow (by positivity)]
  · exact h x (isOfFinOrder_of_ne_zero_algebraicClosure x hx)
theorem fnz [Finite A] (u : A →ₐ[ka] kb) {a : A} (ha : a ≠ 0) : u a ≠ 0 := ((IsLeftRegular.isUnit_of_finite (IsRegular.of_ne_zero ha).left).map u).ne_zero
theorem fld [Finite A] (hP : Pts) (hb : Base ka kb l) : ∃ (c : ℕ) (F : FractionFieldGaloisGroup A), 1 ≤ c ∧ Deg ka F c ∧ Nat.card (A →ₐ[ka] kb) = c ∧ (∀ g : FractionFieldGaloisGroup A, ∀ n, Deg ka g n → c ∣ n) ∧
    (∀ g n (u : A →ₐ[ka] kb), Deg ka g n → Frb u n g) ∧ ∀ H : Subgroup (FractionFieldGaloisGroup A), IsClosed (H : Set (FractionFieldGaloisGroup A)) → F ∈ H → H = ⊤ := by
  obtain ⟨c, h1, h2, h3, h4⟩ := ff A hb
  obtain ⟨a, -, hN, -⟩ := (hP ka kb l A hb inferInstance).1 1 one_ne_zero
  have h5 : ∀ u : A →ₐ[ka] kb, ∃ g, Frb u c g := fun u => exists_frb_of_mem_PQ hP hb hN ⟨fnz u hN.1, fun x => by rw [← map_pow, (h4 c).2 dvd_rfl]⟩
  obtain ⟨-, -, u, -⟩ := pt_ex hb hN.1
  obtain ⟨F, hF⟩ := h5 u
  have hF := deg_of_frb hP hb hN (fnz u hN.1) hF
  refine ⟨c, F, h1, hF, h2, fun g n h => (h4 n).1 fun x => inj (by rw [map_pow, ← deg_all hb h, galois_apply_algebraMap]), fun g n u h => ?_, fun H hH hFH => top H hH (ringExpChar (FractionRing A)) fun v hv => ?_⟩
  · obtain ⟨-, ph, e, -⟩ := h5 u
    exact ⟨ph, e, fun x y hxy => by rw [← map_pow]; congr 1; exact Subtype.ext (by rw [← hxy, deg_all hb h]; rfl)⟩
  · let _ := (Finite.isField_of_domain A).toField
    have := Fintype.ofFinite A
    have hv := hv F hFH
    rw [deg_all hb hF, ← h3, Nat.card_eq_fintype_card] at hv
    obtain ⟨y, hy⟩ := (Polynomial.splits_iff_card_roots.2 (by
      rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq A Fintype.one_lt_card]; rfl)).mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero A Fintype.one_lt_card) (i := algebraMap A (FractionFieldClosure A)) (x := v) (by simp [hv])
    exact ⟨0, algebraMap A _ y, by simpa [← IsScalarTower.algebraMap_apply] using hy⟩
end PadicSections.G.FunctionFieldLanglands.GenericPurity
