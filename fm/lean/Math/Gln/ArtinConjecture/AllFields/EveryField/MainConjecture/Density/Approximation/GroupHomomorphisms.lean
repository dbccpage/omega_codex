import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation.Algebra
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology
open Gal (Mat triangularAlgebraMul opow toMat tri Ot)
variable {p n : ℕ} {B C : Type} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C] {t : Fin n → B}
  {H : Subgroup (𝔾 p)} {T : Set (Place p)} {x : 𝔾 p → Mat n B}

theorem eq_of_sub_mem [IsNoetherianRing B] {a b : B} (h : ∀ r, a - b ∈ maximalIdeal B ^ r) : a = b := by
  refine sub_eq_zero.1 ((Submodule.eq_bot_iff _).1 ?_ _ (Submodule.mem_iInf _ |>.2 h))
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal B).ne_top

theorem isCont_iff {X : Type} [TopologicalSpace X] {h : X → B} :
    IsCont B h ↔ ∀ (r : ℕ) (t : X), ∀ᶠ t' in 𝓝 t, h t' - h t ∈ maximalIdeal B ^ r := by
  constructor
  · rintro ⟨N, -, -, hN⟩ r t
    filter_upwards [hN r t] with t' ht
    rw [ringJacobson_eq_maximalIdeal] at ht
    refine Submodule.smul_le.2 (fun a ha b _ => ?_) ht
    exact Ideal.mul_mem_right _ _ ha
  · refine fun h' => ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun r t => ?_⟩
    filter_upwards [h' r t] with t' ht
    rw [ringJacobson_eq_maximalIdeal, ← mul_one (h t' - h t)]
    exact Submodule.smul_mem_smul ht Submodule.mem_top

theorem _root_.ArtinAllFields.EF.MC.ParallelDensity.IsResiduallyTrivialRep.residuallyTrivialRep_one (hx : IsResiduallyTrivialRep H T t x) : x 1 = 1 := by
  have h := hx.mul 1 (one_mem H) 1 (one_mem H)
  rw [mul_one] at h
  have h2 := congrArg (triangularAlgebraMul t (oinv t (x 1))) h
  rwa [omul_omul_cancel_left (oinv_omul_eq_one_of_near (hx.near 1 (one_mem H))), oinv_omul_eq_one_of_near (hx.near 1 (one_mem H)), eq_comm] at h2

theorem _root_.ArtinAllFields.EF.MC.ParallelDensity.IsResiduallyTrivialRep.residuallyTrivialRep_inv (hx : IsResiduallyTrivialRep H T t x) {g : 𝔾 p} (hg : g ∈ H) : x g⁻¹ = oinv t (x g) :=
  (oinv_eq_of_omul_right_eq_one (hx.near g hg) (by rw [← hx.mul g hg _ (inv_mem hg), mul_inv_cancel, hx.residuallyTrivialRep_one])).symm

theorem opow_zero (y : Mat n B) : opow t y 0 = 1 := by
  rw [Gal.opow, pow_zero, ← Ot.of_one (t := t), LinearEquiv.symm_apply_apply]

theorem opow_succ (y : Mat n B) (k : ℕ) : opow t y (k + 1) = triangularAlgebraMul t (opow t y k) y := by
  apply (Ot.of t).injective
  simp [Gal.opow, pow_succ, Ot.of_algebraMul]

theorem _root_.ArtinAllFields.EF.MC.ParallelDensity.IsResiduallyTrivialRep.residuallyTrivialRep_pow (hx : IsResiduallyTrivialRep H T t x) {g : 𝔾 p} (hg : g ∈ H) (k : ℕ) :
    x (g ^ k) = opow t (x g) k := by
  induction k with
  | zero => rw [pow_zero, hx.residuallyTrivialRep_one, opow_zero]
  | succ k ih => rw [pow_succ, hx.mul _ (pow_mem hg k) _ hg, ih, opow_succ]

theorem near_opow {y : Mat n B} (hy : Near y) (k : ℕ) : Near (opow t y k) := by
  induction k with
  | zero => rw [opow_zero]; exact near_one
  | succ k ih => rw [opow_succ]; exact near_omul_of_near ih hy

theorem cong_pow (hp : (p : B) ∈ maximalIdeal B) {y : Mat n B} (hy : Near y) (r : ℕ) :
    Cong (r + 1) (opow t y (p ^ r)) 1 := by
  induction r with
  | zero =>
    rw [pow_zero, zero_add, show opow t y 1 = y by rw [opow_succ, opow_zero, Gal.one_orderMul]]
    intro i k; rw [pow_one]; simpa [Matrix.sub_apply] using hy i k
  | succ r ih =>
    set z := opow t y (p ^ r) with hz
    have e : opow t y (p ^ (r + 1)) - 1 = triangularAlgebraMul t (z - 1) (∑ j ∈ Finset.range p, opow t z j) := by
      apply (Ot.of t).injective
      rw [map_sub, Ot.of_algebraMul, map_sum, map_sub, Ot.of_one]
      simp only [hz, Gal.opow, LinearEquiv.apply_symm_apply]
      rw [mul_geom_sum, ← pow_mul, pow_succ]
    have s0 : (∑ j ∈ Finset.range p, opow t z j).map (residue B) = 0 := by
      ext i k
      simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]
      rw [Finset.sum_congr rfl fun j _ => show residue B (opow t z j i k) = (1 : Mat n _) i k from
        congrFun (congrFun (near_iff.1 (near_opow (t := t) (near_opow (t := t) hy _) j)) i) k]
      have h0 : (p : ResidueField B) = 0 := by rw [← map_natCast (residue B)]; exact (residue_eq_zero_iff _).2 hp
      simp [h0]
    intro i k
    rw [← Matrix.sub_apply, e, Gal.orderMul_apply]
    refine Ideal.sum_mem _ fun m _ => ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (ih i m)) ((residue_eq_zero_iff _).1 (congrFun (congrFun s0 m) k))

theorem opow_eq_one [IsNoetherianRing B] [Finite (ResidueField B)] (hp : (p : B) ∈ maximalIdeal B)
    (hx : IsResiduallyTrivialRep H .univ t x) {τ : 𝔾 p} (gen : Generates H .univ {τ}) {N : ℕ} (h : opow t (x τ) N = 1)
    {g : 𝔾 p} (hg : g ∈ H) : opow t (x g) N = 1 := by
  suffices key : ∀ r, Cong r (opow t (x g) N) 1 by
    ext i k; exact eq_of_sub_mem fun r => key r i k
  intro r
  rw [cong_iff]
  set q := Ideal.Quotient.mk (maximalIdeal B ^ r)
  have one_q : ((1 : Mat n B).map q) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have : Finite (B ⧸ maximalIdeal B) := inferInstanceAs (Finite (ResidueField B))
  have : Finite (B ⧸ maximalIdeal B ^ r) := Ideal.finite_quotient_pow (IsNoetherian.noetherian _) r
  have : Finite (Ot (q ∘ t)) := Finite.of_equiv _ (Ot.of (q ∘ t)).toEquiv
  let Φ : Mat n B → Ot (q ∘ t) := fun y => Ot.of (q ∘ t) (y.map q)
  have Φmul : ∀ a b, Φ (triangularAlgebraMul t a b) = Φ a * Φ b := fun a b => by
    simp only [Φ, Gal.map_orderMul, Ot.of_algebraMul]
  have Φone : Φ 1 = 1 := by simp only [Φ, one_q, Ot.of_one]
  let G : Subgroup (Ot (q ∘ t))ˣ :=
    { carrier := {u | ∃ y, Near y ∧ Φ y = u}
      one_mem' := ⟨1, near_one, by simp [Φone]⟩
      mul_mem' := by
        rintro u v ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
        exact ⟨triangularAlgebraMul t a b, near_omul_of_near ha hb, by rw [Φmul, ea, eb, Units.val_mul]⟩
      inv_mem' := by
        rintro u ⟨a, ha, ea⟩
        refine ⟨oinv t a, near_oinv_of_near ha, (Units.inv_eq_of_mul_eq_one_right ?_).symm⟩
        rw [← ea, ← Φmul, omul_oinv_eq_one_of_near ha, Φone] }
  let U : ∀ y : Mat n B, Near y → G := fun y hy =>
    ⟨⟨Φ y, Φ (oinv t y), by rw [← Φmul, omul_oinv_eq_one_of_near hy, Φone], by rw [← Φmul, oinv_omul_eq_one_of_near hy, Φone]⟩, y, hy, rfl⟩
  classical
  let f : 𝔾 p → G := fun g => if hg : g ∈ H then U (x g) (hx.near g hg) else 1
  have fval : ∀ g ∈ H, ((f g : (Ot (q ∘ t))ˣ) : Ot (q ∘ t)) = Φ (x g) := fun g hg => by simp [f, hg, U]
  have Φpow : ∀ (y : Mat n B) (k : ℕ), Φ (opow t y k) = Φ y ^ k := fun y k => by
    induction k with
    | zero => rw [opow_zero, Φone, pow_zero]
    | succ k ih => rw [opow_succ, Φmul, ih, pow_succ]
  have pg : IsPGroup p G := by
    rintro ⟨u, y, hy, e⟩
    refine ⟨r, Subtype.ext (Units.ext ?_)⟩
    show (u : Ot (q ∘ t)) ^ p ^ r = 1
    rw [← e, ← Φpow, ← Φone]
    exact congrArg (Ot.of (q ∘ t)) (cong_iff.1 (conv_mono (Nat.le_succ r) (cong_pow hp hy r)))
  have quo : IsQuo H .univ f := by
    refine ⟨fun a ha b hb => Subtype.ext (Units.ext ?_), ?_, fun w hw => absurd trivial hw⟩
    · show ((f (a * b) : (Ot (q ∘ t))ˣ) : Ot (q ∘ t)) = ((f a : (Ot (q ∘ t))ˣ) : Ot (q ∘ t)) * ((f b : (Ot (q ∘ t))ˣ) : Ot (q ∘ t))
      rw [fval _ (mul_mem ha hb), fval a ha, fval b hb, hx.mul a ha b hb, Φmul]
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro a
      have ev : ∀ᶠ b : H in 𝓝 a, ∀ i k, x b i k - x a i k ∈ maximalIdeal B ^ r :=
        eventually_all.2 fun i => eventually_all.2 fun k => isCont_iff.1 (hx.cont i k) r a
      filter_upwards [ev] with b hb
      refine Subtype.ext (Units.ext ?_)
      rw [fval _ b.2, fval _ a.2]
      exact congrArg (Ot.of (q ∘ t)) (cong_iff.1 hb)
  have mem := gen.gen G f pg quo g hg
  rw [Set.image_singleton, Submonoid.mem_closure_singleton] at mem
  obtain ⟨k, hk⟩ := mem
  have τH : τ ∈ H := gen.le rfl
  apply (Ot.of (q ∘ t)).injective
  change Φ (opow t (x g) N) = Φ 1
  rw [Φpow, ← fval g hg, ← hk]
  push_cast
  rw [fval τ τH, ← pow_mul, mul_comm, pow_mul, ← Φpow, h, Φone, one_pow]

theorem isOfFinOrder_cl_map {H' : Subgroup (𝔾 p)} (φ : H →* H') (hφ : Continuous φ) {g : H}
    (h : IsOfFinOrder (cl H .univ g)) : IsOfFinOrder (cl H' .univ (φ g)) := by
  simp only [cl, SetLike.coe_mem, ↓reduceDIte, Subtype.coe_eta, isOfFinOrder_iff_pow_eq_one, ← map_pow] at h ⊢
  obtain ⟨m, hm, e⟩ := h
  refine ⟨m, hm, ?_⟩
  have e' : g ^ m ∈ clKer H .univ := (QuotientGroup.eq_one_iff _).1 e
  refine (QuotientGroup.eq_one_iff _).2 ?_
  refine Subgroup.mem_sInf.2 fun V ⟨oV, cV, ⟨r, hr⟩, _⟩ => ?_
  refine Subgroup.mem_sInf.1 e' (V.comap φ) ⟨oV.preimage hφ, ?_, ⟨r, fun a => ?_⟩, fun w hw => absurd trivial hw⟩
  · rw [← Subgroup.map_le_iff_le_comap]
    refine le_trans ?_ cV
    rw [commutator_def, Subgroup.map_commutator, commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  · simpa using hr (φ a)

theorem int_unit_eq_one [Fact p.Prime] (h2 : p ≠ 2) {u : ℤ_[p]} (h1 : (p : ℤ_[p]) ∣ u - 1) {m : ℕ} (hm : 0 < m)
    (e : u ^ m = 1) : u = 1 := by
  have hp : p.Prime := Fact.out
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases d : p ∣ m
    · obtain ⟨m', rfl⟩ := d
      have m0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
      refine ih m' (lt_mul_left m0 hp.one_lt) m0 ?_
      have dv : (p : ℤ_[p]) ∣ u ^ m' - 1 := h1.trans (sub_one_dvd_pow_sub_one u m')
      obtain ⟨b, hb⟩ := dv
      have hv : u ^ m' = 1 + p * b := by rw [← hb]; ring
      obtain ⟨c, hc⟩ := odd_sq_dvd_geom_sum₂_sub (1 : ℤ_[p]) b (hp.odd_of_ne_two h2)
      simp only [one_pow, mul_one, ← hv] at hc
      have z : (u ^ m' - 1) * ∑ i ∈ Finset.range p, (u ^ m') ^ i = 0 := by
        rw [mul_geom_sum, ← pow_mul, mul_comm, e, sub_self]
      refine sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right fun s0 => ?_)
      rw [s0] at hc
      have : (p : ℤ_[p]) * (p * c + 1) = 0 := by linear_combination -hc
      have u0 : IsUnit ((p : ℤ_[p]) * c + 1) := by
        have : (p : ℤ_[p]) * c ∈ nonunits ℤ_[p] := fun hu => PadicInt.p_nonunit (isUnit_of_mul_isUnit_left hu)
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := ℤ_[p]) (a := (p : ℤ_[p]) * c + 1) (b := -((p : ℤ_[p]) * c)) (by ring) with h | h
        · exact h
        · exact absurd (IsUnit.neg_iff _ |>.1 h) this
      rw [u0.mul_left_eq_zero] at this
      exact hp.ne_zero (by exact_mod_cast this)
    · have z : (u - 1) * ∑ i ∈ Finset.range m, u ^ i = 0 := by rw [mul_geom_sum, e, sub_self]
      refine sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right fun s0 => d ?_)
      have : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
        have hd : (p : ℤ_[p]) ∣ ∑ i ∈ Finset.range m, (u ^ i - 1) :=
          Finset.dvd_sum fun i _ => h1.trans (sub_one_dvd_pow_sub_one u i)
        rw [Finset.sum_sub_distrib, s0] at hd
        simpa using hd
      rwa [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff] at this

theorem eps_eq_one [Fact p.Prime] (h2 : p ≠ 2) (hH : ∀ h ∈ H, (p : ℤ_[p]) ∣ eps p h - 1) {g : 𝔾 p} (hg : g ∈ H)
    (h : IsOfFinOrder (cl H .univ g)) : eps p g = 1 := by
  simp only [cl, hg, ↓reduceDIte, isOfFinOrder_iff_pow_eq_one, ← map_pow] at h
  obtain ⟨m, hm, e⟩ := h
  have e' : (⟨g, hg⟩ : H) ^ m ∈ clKer H .univ := (QuotientGroup.eq_one_iff _).1 e
  refine Units.ext (int_unit_eq_one h2 (hH g hg) hm ?_)
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  rw [map_one]
  let χ : H →* (ZMod (p ^ k))ˣ :=
    (Units.map (PadicInt.toZModPow (p := p) k).toMonoidHom).comp ((eps p).toMonoidHom.comp H.subtype)
  have := Subgroup.mem_sInf.1 e' χ.ker ⟨?_, ?_, ⟨k, fun a => ?_⟩, fun w hw => absurd trivial hw⟩
  · simpa [χ, MonoidHom.mem_ker, Units.ext_iff] using this
  · have o : IsOpen (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) := by
      have : (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ) ^ (-(k : ℤ))) := by
        ext z; simp [← PadicInt.norm_le_pow_iff_mem_span_pow]
      rw [this]
      exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne'
    have : (χ.ker : Set H) = (fun a : H => (eps p a : ℤ_[p]) - 1) ⁻¹' (Ideal.span {(p : ℤ_[p]) ^ k} : Set ℤ_[p]) := by
      ext a
      simp [χ, MonoidHom.mem_ker, Units.ext_iff, ← PadicInt.ker_toZModPow, RingHom.mem_ker, sub_eq_zero]
    rw [this]
    exact o.preimage ((Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)).sub continuous_const)
  · exact Abelianization.commutator_subset_ker χ
  · have d := dvd_sub_pow_of_dvd_sub (hH _ a.2) k
    rw [one_pow] at d
    have d' := map_dvd (PadicInt.toZModPow (p := p) k) ((dvd_mul_right _ _).trans (pow_succ (p : ℤ_[p]) k ▸ d))
    have z : ((p : ZMod (p ^ k)) ^ k) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [map_pow, map_natCast, z, zero_dvd_iff, map_sub, sub_eq_zero, map_pow, map_one] at d'
    simpa [χ, MonoidHom.mem_ker, Units.ext_iff] using d'

end ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
