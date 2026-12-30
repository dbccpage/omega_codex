import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
variable {D : Type} [CommRing D] [IsDomain D] [Algebra ka D]
theorem Ker.eq {S X : LadicGaloisSystem l A} (h : Ker S X) {g g'} (e : M S g = M S g') : M X g = M X g' := by
  have := h (g * g'⁻¹) (by rw [map_mul, e, ← map_mul]; simp)
  simpa [← map_mul] using congrArg (· * M X g') this
def IsMultiplicativeOnSystem (X : LadicGaloisSystem l B) (φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B) : Prop := M X (φ 1) = 1 ∧ (∀ g h, M X (φ (g * h)) = M X (φ g) * M X (φ h)) ∧ HasGoodMatrixEntries fun g => M X (φ g)
def fib (X : LadicGaloisSystem l B) {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B} (h : IsMultiplicativeOnSystem X φ) : LadicGaloisSystem l D := mk ⟨⟨fun g => M X (φ g), h.1⟩, h.2.1⟩ h.2.2
theorem IsMultiplicativeOnSystem.inv {X : LadicGaloisSystem l B} {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B} (h : IsMultiplicativeOnSystem X φ) (g) : M X (φ g⁻¹) = M X (φ g)⁻¹ := by
  have := h.2.1 g⁻¹ g
  rw [inv_mul_cancel, h.1] at this
  simpa [mul_assoc, ← map_mul] using (congrArg (· * M X (φ g)⁻¹) this).symm
theorem IsMultiplicativeOnSystem.rt {X : LadicGaloisSystem l B} {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B} (h : IsMultiplicativeOnSystem X φ) (g) : rt (fib X h) g⁻¹ = rt X (φ g)⁻¹ := congrArg (fun Y => Y.charpoly.roots) (h.inv g)
theorem IsMultiplicativeOnSystem.ker {S X : LadicGaloisSystem l B} {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B} (h : IsMultiplicativeOnSystem S φ) (k : Ker S X) : IsMultiplicativeOnSystem X φ := by
  refine ⟨k _ h.1, fun g g' => by rw [← map_mul]; exact k.eq (by rw [h.2.1, map_mul]), fun i j => ⟨?_, X.fin.imp fun _ e => ⟨e.1, fun g => e.2 _ i j⟩⟩⟩
  have hc : Continuous (Set.rangeFactorization (M S)) := (continuous_matrix S.cont).subtype_mk _
  let ψ : Set.range (M S) → PadicAlgCl l := fun y => M X y.2.choose i j
  have h1 : ∀ g, ψ (Set.rangeFactorization (M S) g) = M X g i j := fun g => congrFun (congrFun (k.eq (Set.rangeFactorization (M S) g).2.choose_spec) i) j
  have h2 : Continuous ψ := (hc.isClosedMap.isQuotientMap hc Set.rangeFactorization_surjective).continuous_iff.2 ((X.cont i j).congr fun g => (h1 g).symm)
  exact (h2.comp ((continuous_matrix fun i j => (h.2.2 i j).1).subtype_mk fun g => ⟨φ g, rfl⟩)).congr fun g => h1 (φ g)
variable [Algebra A B] [IsScalarTower ka A B]
structure FibreEigenvalueData (b : B) (S : LadicGaloisSystem l B) (e : FractionFieldClosure A →+* FractionFieldClosure B) (u : A →ₐ[ka] kb) (f : B →ₐ[ka] D) (φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B) : Prop where
  hN : Nice ka D 1
  td : Algebra.trdeg ka D = 1
  bij : ∀ n, 1 ≤ n → Set.BijOn (fun z : D →ₐ[ka] kb => z.comp f) (RationalPointsOfBasicOpen ka kb 1 n) {z ∈ RationalPointsOfBasicOpen ka kb b n | ∀ x, u x = 0 → z (algebraMap A B x) = 0}
  hm : IsMultiplicativeOnSystem S φ
  im : S.ρ '' (φ '' GeometricElements D) = S.ρ '' ImageFixingElements e
  frb : ∀ n (z : D →ₐ[ka] kb) g, Frb z n g → Frb (z.comp f) n (φ g)
theorem fd_ex (hR : Res) {b : B} {S : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} (hF : PushforwardHypotheses ka kb b S e) : ∃ a : A, a ≠ 0 ∧ ∀ u : A →ₐ[ka] kb, u a ≠ 0 →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra ka D) (f : B →ₐ[ka] D) (φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B), FibreEigenvalueData b S e u f φ := by
  obtain ⟨a, h1, h⟩ := hR ka kb l A B b S e hF
  refine ⟨a, h1.1, fun u hu => ?_⟩
  obtain ⟨D, _, _, _, f, φ, a1, a2, a3, ⟨⟨d, ρ, t1, t2⟩, hd, a4⟩, a5, a6⟩ := h u hu
  have hd' : d = S.d := hd
  subst hd'
  have a4 : ∀ g, M ⟨_, ρ, t1, t2⟩ g = M S (φ g) := a4
  exact ⟨D, _, _, _, f, φ, a1, a2, a3, ⟨by rw [← a4, map_one], fun g h => by rw [← a4, ← a4, ← a4, map_mul], funext a4 ▸ gm ⟨_, ρ, t1, t2⟩⟩, a5, a6⟩
variable {b : B} {S X : LadicGaloisSystem l B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {u : A →ₐ[ka] kb} {f : B →ₐ[ka] D} {φ : FractionFieldGaloisGroup D → FractionFieldGaloisGroup B} (k : FibreEigenvalueData b S e u f φ) (hb : Base ka kb l) (hX : Ker S X)
include k hX in
theorem FibreEigenvalueData.im1 {g} (hg : g ∈ GeometricElements D) : ∃ h ∈ ImageFixingElements e, M X h = M X (φ g) := by
  obtain ⟨h, a, b⟩ := k.im.le ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨h, a, hX.eq (congrArg Units.val b)⟩
include k hX in
theorem FibreEigenvalueData.im2 {h} (hh : h ∈ ImageFixingElements e) : ∃ g ∈ GeometricElements D, M X (φ g) = M X h := by
  obtain ⟨_, ⟨g, a, rfl⟩, b⟩ := k.im.ge ⟨h, hh, rfl⟩
  exact ⟨g, a, hX.eq (congrArg Units.val b)⟩
theorem FibreEigenvalueData.cf : (fib X (k.hm.ker hX)).cofix (GeometricElements D) = X.cofix (ImageFixingElements e) := Submodule.ext fun v => by
  refine mem_cofix_iff.trans (Iff.trans ⟨fun H g hg => ?_, fun H g hg => ?_⟩ (mem_cofix_iff (Z := X)).symm)
  · obtain ⟨g, a, b⟩ := k.im2 hX hg; rw [← b]; exact H g a
  · obtain ⟨g, a, b⟩ := k.im1 hX hg; have := H g a; rw [b] at this; exact this
include k hb
theorem FibreEigenvalueData.comp_ne_zero_and_lies_over (z : D →ₐ[ka] kb) : z.comp f b ≠ 0 ∧ ∀ x, u x = 0 → z.comp f (algebraMap A B x) = 0 := by
  have := k.hN.2.1
  obtain ⟨n, h1, h2⟩ := rat_ex hb z
  have := (k.bij n h1).1 ⟨by simp, h2⟩
  exact ⟨this.1.1, this.2⟩
theorem FibreEigenvalueData.unr (hu : X.Unr kb ka b) : (fib X (k.hm.ker hX)).Unr kb ka 1 := fun z _ g hg => M_one.2 ((M_one (X := X)).1 (hu _ (k.comp_ne_zero_and_lies_over hb z).1 _ (k.frb 0 z g hg)))
theorem FibreEigenvalueData.pu {io s} (hu : IsPureOfModulus ka kb X b io s) : IsPureOfModulus ka kb (fib X (k.hm.ker hX)) 1 io s := fun n hn z _ g hg => by
  rw [IsMultiplicativeOnSystem.rt]; exact hu n hn _ (k.comp_ne_zero_and_lies_over hb z).1 _ (k.frb n z g hg)
theorem FibreEigenvalueData.ev (hP : Pts) (hN : Nice ka B b) (hu : X.Unr kb ka b) {n z} (hz : z ∈ RationalPointsOfBasicOpen ka kb 1 n) : (fib X (k.hm.ker hX)).ev n z = X.ev n (z.comp f) := by
  obtain ⟨g, hg⟩ := exists_frb_of_mem_PQ hP hb k.hN hz
  rw [ev_eq hP hb k.hN (k.unr hb hX hu) hz.1 hg, ev_eq hP hb hN hu (k.comp_ne_zero_and_lies_over hb z).1 (k.frb n z g hg), IsMultiplicativeOnSystem.rt]
theorem FibreEigenvalueData.conj [Algebra.FiniteType ka A] {c : ℕ} (hc : 1 ≤ c) {F : FractionFieldGaloisGroup D} (hF : Deg ka F c) : ∃ C : Finset (A →ₐ[ka] kb), C.card ≤ c ∧ (∀ v, v ∈ C ↔ ∀ x, u x = 0 → v x = 0) ∧
    ∀ v ∈ C, ∀ a, u a ≠ 0 → v ∈ RationalPointsOfBasicOpen ka kb a c := by
  have := fin_range hb u
  have := k.hN.2.1
  obtain ⟨c0, h1, h2, -, h3⟩ := ff u.range hb
  have : Finite (u.range →ₐ[ka] kb) := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite (u.range →ₐ[ka] kb)
  have h4 : ∀ v : A →ₐ[ka] kb, (∃ j : u.range →ₐ[ka] kb, j.comp u.rangeRestrict = v) ↔ ∀ x, u x = 0 → v x = 0 := fun v =>
    ⟨by rintro ⟨j, rfl⟩ x hx; rw [AlgHom.comp_apply, show u.rangeRestrict x = 0 from Subtype.ext hx, map_zero], fun h =>
      ⟨AlgHom.liftOfSurjective _ u.rangeRestrict_surjective v fun x hx => h x (congrArg Subtype.val hx), AlgHom.liftOfSurjective_comp ..⟩⟩
  have h5 : ∀ x : u.range, x ^ Nat.card ka ^ c = x := u.rangeRestrict_surjective.forall.2 fun x => by
    have e1 : f (algebraMap A B (x ^ Nat.card ka ^ c0 - x)) = 0 := by
      by_contra h
      obtain ⟨-, -, z, hz, -⟩ := pt_ex hb h
      exact hz ((k.comp_ne_zero_and_lies_over hb z).2 _ (by rw [map_sub, map_pow, sub_eq_zero]; exact congrArg Subtype.val ((h3 c0).2 dvd_rfl (u.rangeRestrict x))))
    have hq := q2 hb
    have e2 : f (algebraMap A B (x ^ Nat.card ka ^ c - x)) = 0 := by
      simp only [map_sub, map_pow, sub_eq_zero] at e1 ⊢
      generalize f (algebraMap A B x) = t at e1
      by_cases ht : t = 0
      · rw [ht, zero_pow (by positivity)]
      have h6 : 1 < Nat.card ka ^ c0 := Nat.one_lt_pow (by omega) hq
      have : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card ka ^ c0 - 1, by omega, mul_right_cancel₀ ht (by rw [← pow_succ, Nat.sub_add_cancel h6.le, e1, one_mul])⟩
      exact inj (by rw [map_pow, ← hF (algebraMap D _ t) ((algebraMap D (FractionFieldClosure D)).toMonoidHom.isOfFinOrder this), galois_apply_algebraMap])
    obtain ⟨-, -, z, -⟩ := pt_ex hb (one_ne_zero (α := D))
    obtain ⟨j, hj⟩ := (h4 ((z.comp f).comp (IsScalarTower.toAlgHom ka A B))).2 (k.comp_ne_zero_and_lies_over hb z).2
    by_contra h
    refine fnz j (sub_ne_zero.2 h) ?_
    rw [← map_pow, ← map_sub]
    exact (AlgHom.congr_fun hj _).trans ((congrArg z e2).trans (map_zero z))
  refine ⟨Finset.univ.image fun j : u.range →ₐ[ka] kb => j.comp u.rangeRestrict, Finset.card_image_le.trans ?_, fun v => by simp [← h4], fun v hv a ha => ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h2]; exact Nat.le_of_dvd hc ((h3 c).1 h5)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨fnz j fun h => ha (congrArg Subtype.val h), fun x => by rw [AlgHom.comp_apply, ← map_pow, h5]⟩
include hX in
theorem FibreEigenvalueData.low (hP : Pts) (h1 : PushforwardRelDimOne) (hN : Nice ka B b) {r} (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r) (p : PushforwardCoinvariantData ka kb b X e r) (hu : X.Unr kb ka b) {io s} (hs : 0 < s)
    (hp : IsPureOfModulus ka kb X b io s) {n : ℕ} (hn : 1 ≤ n) (hz : u ∈ RationalPointsOfBasicOpen ka kb p.a n) : ∀ x ∈ p.R1.ev n u, ‖io x‖ < (Nat.card ka * s) ^ n := by
  have := p.nice.2.1
  have := k.hN.2.1
  have hq := q2 hb
  obtain ⟨c, F, c1, c2, -, c4⟩ := cu hP h1 hb k.hN k.td
  obtain ⟨T, L, e1, e2, e3, e4⟩ := c4 _ io s hs (k.unr hb hX hu) (k.pu hb hX hp)
  obtain ⟨C, d1, d2, d3⟩ := k.conj hb c1 c2
  obtain ⟨N, hN'⟩ := exists_ncard_rational_points_le hP hb (d := 1) (by simpa using k.td)
  have e1 : T.card = c * p.R0.d := e1.trans ((congrArg (fun W : Submodule (PadicAlgCl l) (Fin X.d → PadicAlgCl l) => c * Module.finrank (PadicAlgCl l) W) (k.cf hX)).trans (by rw [p.bs.rank]))
  have key := (cntTop (B := ∑ v ∈ C, ((p.R0.ev c v).map io).map ((Nat.card ka : ℂ) ^ c * ·)) (C := ∑ v ∈ C, (p.R1.ev c v).map io) (by positivity) 1 (fun m hm => ?_) (fun y hy => ?_) e2 e3 ?_).2
  · intro x hx
    have uC := (d2 u).2 fun _ h => h
    have : x ^ c ∈ (p.R1.ev c u).map (· ^ n) := by
      rw [← ev_pow hP hb p.nice p.u1 (d3 u uC _ hz.1), mul_comm, ev_pow hP hb p.nice p.u1 hz]; exact Multiset.mem_map_of_mem _ hx
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 this
    have := pow_lt_pow_left₀ (key _ (Multiset.mem_sum.2 ⟨u, uC, Multiset.mem_map_of_mem _ hy⟩)) (norm_nonneg _) (show n ≠ 0 by omega)
    rw [← norm_pow, ← map_pow, e, map_pow, norm_pow, pow_right_comm] at this
    exact lt_of_pow_lt_pow_left₀ c (by positivity) this
  · have hm' := Nat.mul_pos c1 hm
    have hf := ((hN' _ hm' (RationalPointsOfBasicOpen ka kb 1 (c * m)) fun z hz => hz.2).1.image _).subset (k.bij _ hm').2.2
    rw [← (e4 m hm).2, PointTraceSum, finsum_mem_eq_of_bijOn (f := fun z => io ((fib X (k.hm.ker hX)).tr (c * m) z)) (g := fun z => io (X.tr (c * m) z)) _ (k.bij _ hm') fun z hz => congrArg (fun s => io (Multiset.sum s)) (k.ev hb hX hP hN hu hz),
      sumFib b (c * m) C _ hf fun z => and_congr_right fun _ => (d2 (z.comp (IsScalarTower.toAlgHom ka A B))).symm, ps_sum, ps_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := d3 v hv _ hz.1
    have := congrArg io (p.tr _ hm' v (mem_PQ_mul hv' m))
    rw [tr_pow hP hb p.nice p.u0 hv', tr_pow hP hb p.nice p.u1 hv'] at this
    rw [ps_smul, ps_map, ps_map, ← pow_mul]
    refine Eq.trans (by simp) (this.symm.trans (io.toAddMonoidHom.map_finsum_mem _ (hf.subset fun z hz => ⟨⟨hz.1, hz.2.1⟩, fun x hx => ?_⟩)))
    rw [hz.2.2, (d2 v).1 hv x hx]
  · simp only [Multiset.mem_sum, Multiset.mem_map] at hy
    obtain ⟨v, hv, _, ⟨y, hy, rfl⟩, rfl⟩ := hy
    simp [(p.pu hP hb h hN hs hp).ev c1 (d3 v hv _ hz.1).1 y hy, mul_pow]
  · rw [Multiset.card_sum, e1]
    exact (Finset.sum_le_card_nsmul _ _ p.R0.d fun v _ => by simpa using ev_card _ _ _).trans (Nat.mul_le_mul_right _ d1)
end PadicSections.G.FunctionFieldLanglands.GenericPurity
