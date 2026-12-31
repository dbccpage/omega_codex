import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.PointsAsLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.df1

noncomputable section
namespace DerivedPatching
namespace PlaceRepresentatives₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem lift_pt {F : Fld} {ρb : Rep a (kl l)} (fd : FiniteDimensional ℚ_[l] E) (ovr : Over E (Gal F) ρb)
    {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal F) ρb) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (j : Pt A) (r : Rep a A.R), Function.Injective j ∧
      IsPt (Gal F) r (j : A.R →+* Ql l) σ ∧ IsLift E (Gal F) ρb (maximalIdeal A.R) r := by
  have hgen : IsHom (Gal F) (gen σ) := IsHom.push _ hσ.1.1
  obtain ⟨E1, fd1, hE1⟩ := AutomorphicRepresentationsGL.LB.def_fld (k := F) (ρ := gen σ) ⟨hgen, hσ.1.2⟩
  obtain ⟨A, j, hj, hjx⟩ := ptA fd (le_sup_left : E ≤ E ⊔ E1) inferInstance
  have hres : ∀ g ∈ Gal F, ∀ i k, ∃ o : OE E, rs E o = (ρb g).val i k ∧
      ‖(gen σ g).val i k - o‖ < 1 := fun g hg i k => by
    obtain ⟨o, ho⟩ := ovr.2.2 g hg i k
    refine ⟨o, ho, ?_⟩
    let x : Ol l := (σ g).val i k
    let o' : Ol l := ⟨(o : Ql l), o.2.2⟩
    have h1 : residue (Ol l) x = (ρb g).val i k :=
      congrArg (fun u : GL (Fin a) (kl l) => u.val i k) (hσ.2 g hg)
    have h2 : residue (Ol l) o' = rs E o := rfl
    have h3 : residue (Ol l) (x - o') = 0 := by rw [map_sub, h1, h2, ho, sub_self]
    have h4 := res_iff.1 h3
    have h5 : (gen σ g).val i k - (o : Ql l) = ((x - o' : Ol l) : Ql l) := rfl
    rw [h5]; exact h4
  have hE' : ∀ g ∈ Gal F, ∀ i k, (gen σ g).val i k ∈ E ⊔ E1 := fun g hg i k =>
    (le_sup_right : E1 ≤ E ⊔ E1) (hE1 g hg i k)
  have hent : ∀ g ∈ Gal F, ∀ i k, (gen σ g).val i k ∈ (j : A.R →+* Ql l).range := fun g hg i k => by
    obtain ⟨o, -, ho⟩ := hres g hg i k
    exact hjx _ (hE' g hg i k) o ho
  have hr0 : ∀ g, ∃ v : GL (Fin a) A.R, g ∈ Gal F →
      Matrix.GeneralLinearGroup.map (j : A.R →+* Ql l) v = gen σ g := fun g => by
    by_cases hg : g ∈ Gal F
    · obtain ⟨v, hv⟩ := mem_range_GL (f := (j : A.R →+* Ql l)) hj (gen σ g) (hent g hg)
        (fun i k => by rw [← LocalLiftingRing.IsHom.inv hgen hg]; exact hent _ ((Gal F).inv_mem hg) i k)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose r hr using hr0
  have hrv : ∀ g ∈ Gal F, ∀ i k, j ((r g).val i k) = (gen σ g).val i k := fun g hg i k =>
    congrArg (fun u : GL (Fin a) (Ql l) => u.val i k) (hr g hg)
  refine ⟨A, j, r, hj, fun g hg => hr g hg, ⟨IsHom.of_push hj hgen fun g hg => hr g hg, fun N => ?_,
    fun g hg i k => ?_⟩⟩
  · obtain ⟨U, hU, hU'⟩ := cont_of_rep hσ.1 (N + 1)
    refine ⟨U, hU, fun g hg hgL i k => ?_⟩
    have h1 := mem_span_prime_pow_iff_norm_le.1 (hU' g hg hgL i k)
    set x := j (((r g).val - 1) i k)
    have hx : x = ((((σ g).val - 1) i k : Ol l) : Ql l) := by
      simp only [x, Matrix.sub_apply, map_sub, hrv g hgL]
      by_cases h : i = k <;> simp [h, Matrix.one_apply, gen] <;> rfl
    have hxE : x ∈ E ⊔ E1 := by
      simp only [x, Matrix.sub_apply, map_sub, hrv g hgL]
      refine sub_mem (hE' g hgL i k) ?_
      by_cases h : i = k <;> simp [h, Matrix.one_apply, one_mem, zero_mem]
    have hlE : ((l : Ql l) ^ N) ∈ E ⊔ E1 := pow_mem (by simpa using natCast_mem (E ⊔ E1) l) N
    have hl0 : (l : Ql l) ^ N ≠ 0 := pow_ne_zero _ l_ne
    obtain ⟨c, hc⟩ := hjx (x / (l : Ql l) ^ N) (div_mem hxE hlE) 0 (by
      rw [ZeroMemClass.coe_zero, sub_zero, norm_div, norm_pow, hx, div_lt_one (pow_pos (norm_pos_iff.2 l_ne) N)]
      calc _ ≤ ‖(l : Ql l)‖ ^ (N + 1) := h1
        _ < ‖(l : Ql l)‖ ^ N := pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 l_ne) norm_l N.lt_succ_self)
    have : ((r g).val - 1) i k = (l : A.R) ^ N * c := hj (by
      rw [map_mul, hc, map_pow, map_natCast, mul_div_cancel₀ _ hl0])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_mem A) N)
  · obtain ⟨o, ho, h2⟩ := hres g hg i k
    refine ⟨o, mem_of_lt A j ?_, ho⟩
    rwa [map_sub, AlgHom.commutes, hrv g hg]

def integralPointHom {A : CompleteNoetherianLocalAlgebra E} (j : Pt A) : A.R →+* Ol l :=
  (j : A.R →+* Ql l).codRestrict (Ol l).toSubring fun x => (pt_le A j x)

theorem pts_of {F : Fld} {T : Finset (Ideal Zb)} {σ : Rep 2 (Ol l)} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (h : Rsi F T E (red σ)) (rep : IsRep (Gal F) σ) (det : ∀ g ∈ Gal F, eps l g * (gen σ g).val.det = 1)
    (un : ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out F T P → Unram F P σ) (hU : UnG F T (red σ) emptyPrimeFamily 0 R₀ r₀) :
    ∃ (z : Pt R₀) (γ : GL (Fin 2) (Ol l)), IsPt (Gal F) r₀ (z : R₀.R →+* Ql l) (cj γ σ) := by
  obtain ⟨A, j, r, hj, hpt, hL⟩ := lift_pt h.fd h.ovr (σ := σ) ⟨rep, fun _ _ => rfl⟩
  have hrj : ∀ g ∈ Gal F, (r g).val.map j = (gen σ g).val := fun g hg => congrArg Units.val (hpt g hg)
  have gl : IsTaylorWilesLift F T (red σ) emptyPrimeFamily 0 A r := by
    refine ⟨hL, fun g hg => hj ?_, fun P hP ho _ g hg => ?_, fun i => i.elim0, fun i => i.elim0⟩
    · rw [map_mul, AlgHom.commutes, map_one]
      have e : j (r g).val.det = (gen σ g).val.det := by
        rw [← hrj g hg]; exact RingHom.map_det (j : A.R →+* Ql l) _
      rw [e]; exact det g hg
    · refine map_inj (f := (j : A.R →+* Ql l)) hj ?_
      refine (hpt g hg.2).trans ?_
      rw [map_one]; simp [gen, un P hP ho g hg]
  obtain ⟨f, ⟨β, -, hf⟩, -⟩ := hU.2 A r gl
  refine ⟨j.comp f, Matrix.GeneralLinearGroup.map (integralPointHom j) β, fun g hg => ?_⟩
  have e0 : Matrix.GeneralLinearGroup.map (Ol l).subtype (Matrix.GeneralLinearGroup.map (integralPointHom j) β) =
      Matrix.GeneralLinearGroup.map (j : A.R →+* Ql l) β := by ext i k; rfl
  have e1 : push ((j.comp f : R₀.R →ₐ[OE E] Ql l) : R₀.R →+* Ql l) r₀ g =
      Matrix.GeneralLinearGroup.map (j : A.R →+* Ql l) (push (f : R₀.R →+* A.R) r₀ g) := by ext i k; rfl
  rw [e1, hf g hg]
  show Matrix.GeneralLinearGroup.map (j : A.R →+* Ql l) (β * r g * β⁻¹) = Matrix.GeneralLinearGroup.map (Ol l).subtype (_ * σ g * _⁻¹)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, e0]
  congr 2
  exact hpt g hg
end PlaceRepresentatives₂
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation TameTaylorWilesSystems
open IsDedekindDomain RankTwoModularityLifting.PrimeTypeCoefficientField

noncomputable section
namespace DerivedPatching
namespace PlaceRepresentatives₂
variable {l : ℕ} [Fact l.Prime] {F : Fld}

theorem field2 {R : Rep 2 (Ol l)} (fK : FiniteDimensional ℚ F) (rep : IsRep (Gal F) R) (T : Finset (Ideal Zb))
    (E₁ : Cf l) (f₁ : FiniteDimensional ℚ_[l] E₁) : ∃ E : Cf l, E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧
      Over E (Gal F) (red R) ∧ (∀ g ∈ Gal F, ∀ α, (red R g).val.charpoly.IsRoot α → α ∈ (rs E).range) ∧
      (∀ P ∈ T, (l : Zb) ∈ P → Large E F P) ∧ zt l ∈ E := by
  obtain ⟨E₂, le₁, f₂, h₂⟩ := PolarisedDeformation.th3.exists_finiteDimensional_ge_mem E₁ f₁ {zt l}
  have hom := rep.1.red
  have sm := PolarisedDeformation.th2.sm_red_of_isRep rep
  have img := PolarisedDeformation.th2.fin_img fK hom sm
  let s : Set (kl l) := ⋃ M ∈ red R '' (Gal F : Set G),
    (Set.range (fun p : Fin 2 × Fin 2 => M.val p.1 p.2) ∪ {z | M.val.charpoly.IsRoot z})
  have hs : s.Finite := img.biUnion fun M _ => (Set.finite_range _).union
    (Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic _).ne_zero)
  obtain ⟨E, le, fE, lar, sub⟩ := PolarisedDeformation.th2.exE E₂ f₂ ((T.filter fun P => (l : Zb) ∈ P).image fun P => (F, P))
    (by intro p hp; obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp; exact fK) s hs
  exact ⟨E, le₁.trans le, fE, ⟨hom, sm, fun g hg i j =>
      RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inl ⟨(i, j), rfl⟩⟩))⟩,
    fun g hg α hα => RingHom.mem_range.2 (sub (Set.mem_iUnion₂.2 ⟨red R g, ⟨g, hg, rfl⟩, Or.inr hα⟩)),
    fun P hP hl => lar (F, P) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hP, hl⟩)),
    le (h₂ _ (Finset.mem_singleton_self _))⟩

variable {E : Cf l}

theorem root_of_unity_pow_eq_one : zt l ^ l = 1 := isPrimitiveRoot_zt.pow_eq_one

def zu (h : zt l ∈ E) : (OE E)ˣ :=
  Units.ofPowEqOne ⟨zt l, mem_coefficientRing_iff.2 ⟨h, ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : l.Prime).ne_zero).1
      (by rw [← norm_pow, root_of_unity_pow_eq_one, norm_one])).le⟩⟩ l
    (Subtype.ext root_of_unity_pow_eq_one) (Fact.out : l.Prime).ne_zero

theorem unit_root_of_unity_pow_eq_one_and_ne_one (h : zt l ∈ E) : zu h ^ l = 1 ∧ zu h ≠ 1 := by
  refine ⟨Units.pow_ofPowEqOne _ _, fun e => ?_⟩
  have e1 : zt l = 1 := congrArg (fun u : (OE E)ˣ => ((u : OE E) : Ql l)) e
  have := (isPrimitiveRoot_zt (l := l)).eq_orderOf
  rw [e1, orderOf_one] at this
  exact (Fact.out : l.Prime).one_lt.ne' this

theorem pow_zmod_val_add₅ {z : OE E} (hz : z ^ l = 1) (a b : ZMod (l ^ 1)) : z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  have : NeZero (l ^ 1) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (by rwa [pow_one]), pow_add]

theorem pow_zmod_val_one₂ (z : OE E) : z ^ (1 : ZMod (l ^ 1)).val = z := by
  have : Fact (1 < l ^ 1) := ⟨by simpa using (Fact.out : l.Prime).one_lt⟩
  rw [ZMod.val_one, pow_one]

variable [NumberField F]

theorem exists_tame_characters_with_value (hC : G.DiscreteLogarithmsExist) {D : Finset (TameTaylorWilesSystems.Pl F)} (z : OE E) (hz : z ^ l = 1)
    (hq : ∀ w ∈ D, (l : Zb) ∉ pv w ∧ loc F (pv w) ≤ Gal (cyc l)) {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (Fv w)ˣ}
    (hϖ : ∀ w, Unif (ϖ w)) : ∃ cU : ∀ w : TameTaylorWilesSystems.Pl F, Fv w → OE E, DerivedPatching.Tm D cU ϖ ∧
      (∀ w ∈ D, ∀ y, cU w y ^ l = 1) ∧ ∀ w ∈ D, cU w (rc w (pv w) (tg l F (pv w))) = z := by
  have fK : FiniteDimensional ℚ F := inferInstance
  have H : ∀ w : TameTaylorWilesSystems.Pl F, ∃ lg : Fv w → ZMod (l ^ 1), w ∈ D → lg (rc w (pv w) (tg l F (pv w))) = 1 ∧
      (∀ x y, Valued.v x = 1 → Valued.v y = 1 → lg (x * y) = lg x + lg y) ∧
      ∀ x, Valued.v (x - 1) < 1 → lg x = 0 := fun w => by
    by_cases hw : w ∈ D
    · obtain ⟨hl, hc⟩ := hq w hw
      obtain ⟨-, -, -, h⟩ := hC l F w (pv w) 1 (ov_pv_self w) hl (by rwa [pow_one])
      obtain ⟨lg, h⟩ := h _ (lGen_tg_of_notMem fK (ov_pv_self w).1 hl)
      exact ⟨lg, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose lg hlg using H
  have pl : ∀ (w : TameTaylorWilesSystems.Pl F) y, (z ^ (lg w y).val) ^ l = 1 := fun w y => by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  refine ⟨fun w y => z ^ (lg w y).val, ⟨fun w hw => ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩, hϖ⟩,
    fun w _ y => pl w y, fun w hw => ?_⟩
  · show z ^ (lg w 1).val = 1
    rw [(hlg w hw).2.2 1 (by simp), ZMod.val_zero, pow_zero]
  · show z ^ (lg w (x * y)).val = z ^ (lg w x).val * z ^ (lg w y).val
    rw [(hlg w hw).2.1 x y hx hy, pow_zmod_val_add₅ hz]
  · show z ^ (lg w x).val = 1
    rw [(hlg w hw).2.2 x hx, ZMod.val_zero, pow_zero]
  · show z ^ (lg w _).val = z
    rw [(hlg w hw).1, pow_zmod_val_one₂]

theorem exists_frobenius_trace_lift {ρb : Rep 2 (kl l)} (ovr : Over E (Gal F) ρb) (w : TameTaylorWilesSystems.Pl F)
    (hu : ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρb) : ∃ a : OE E, Trc ρb w a := by
  haveI := (ov_pv_self w).1
  obtain ⟨φ₀, f₀⟩ := CharactersWithLocalConditions.exists_frob F (pv w)
  have hi := (Gal F).inv_mem f₀.1
  obtain ⟨a, ha⟩ : (ρb φ₀⁻¹).val.trace ∈ (rs E).range := by
    rw [Matrix.trace]
    exact sum_mem fun i _ => ovr.2.2 _ hi i i
  refine ⟨a, fun P φ ov fr => ?_⟩
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver (ov_pv_self w) ov
  have f1 := ClassFieldsTheory.A.frob_conj fr hg
  rw [inv_smul_smul] at f1
  have e0 := ClassFieldsTheory.A.frob_eq f₀ f1
  have iF : φ₀⁻¹ * (g⁻¹ * φ * g) ∈ Gal F := mul_mem hi f1.1
  have h1 := hu _ (ov_pv_self w) _ ⟨e0, iF⟩
  have h2 : ρb (g⁻¹ * φ * g) = ρb φ₀ := by
    have := ovr.1 _ f₀.1 _ iF
    rwa [h1, mul_one, mul_inv_cancel_left] at this
  have a1 := ovr.1 g hg _ ((Gal F).inv_mem f1.1)
  have a2 := ovr.1 _ (mul_mem hg ((Gal F).inv_mem f1.1)) g⁻¹ ((Gal F).inv_mem hg)
  have e : g * (g⁻¹ * φ * g)⁻¹ * g⁻¹ = φ⁻¹ := by group
  rw [e, a1, LocalLiftingRing.IsHom.inv ovr.1 hg, LocalLiftingRing.IsHom.inv ovr.1 f1.1, h2] at a2
  rw [ha, a2, Units.val_mul, Units.val_mul, Matrix.trace_units_conj, LocalLiftingRing.IsHom.inv ovr.1 f₀.1]
end PlaceRepresentatives₂
end DerivedPatching
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation TameTaylorWilesSystems
open IsDedekindDomain RankTwoModularityLifting.PrimeTypeCoefficientField DerivedPatching.PlaceRepresentatives₂

noncomputable section
namespace DerivedPatching

theorem A.setup_exists (hC : G.DiscreteLogarithmsExist) : A.LiftingSetupExists := by
  intro l _ F _ B U D R E₁ ϖ bs lrg lv und t hϖ f₁
  have cm : CM (kp F) F := bs.1.1
  have fK : FiniteDimensional ℚ F := inferInstance
  have hF : kp F ≤ F := cm.le
  have big : 11 < l := lrg.1
  have pl : l.Prime := Fact.out
  obtain ⟨E, le, fE, ovr, eig, lar, hz⟩ := field2 fK t.rep (PlaceRepresentativeSet l F D) E₁ f₁
  have out : ∀ {P : Ideal Zb}, P.IsMaximal → (GreenbergWilesCohomology.Out F (PlaceRepresentativeSet l F D) P ↔ P ∉ U ∧ (l : Zb) ∉ P) :=
    fun hP => out_iff hF lv und hP
  have hq : ∀ w ∈ D, (l : Zb) ∉ pv w ∧ loc F (pv w) ≤ Gal (cyc l) := fun w hw => by
    obtain ⟨P₁, hU, ov⟩ := (und w).1 hw
    obtain ⟨g, hg, e⟩ := UnitaryFormTowers.same_place_of_liesOver ov (ov_pv_self w)
    have hu : pv w ∈ U := e ▸ lv.inv _ hU g (Gal_anti hF hg)
    exact ⟨lv.ne _ hu, (lv.q _ hu).trans gal_cyc⟩
  obtain ⟨cU, tm, ord, val⟩ := exists_tame_characters_with_value hC (zu hz : OE E)
    (by rw [← Units.val_pow_eq_pow_val, (unit_root_of_unity_pow_eq_one_and_ne_one hz).1, Units.val_one]) hq hϖ
  have unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P (red R) := fun P hP h1 h2 g hg => by
    simp [red, t.unr P hP h1 h2 g hg]
  have tr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ a : OE E, Trc (red R) w.1 a := fun w => exists_frobenius_trace_lift ovr w.1 fun P ov =>
    unr P ov.1 (w.2 P ov).2.1 (w.2 P ov).2.2.1
  choose a₀ ha using tr
  have hmax : ∀ {P : Ideal Zb} (s : G), P.IsMaximal → (s • P).IsMaximal := fun s h => by
    have := h
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  have residualCondition : Rsi F (PlaceRepresentativeSet l F D) E (red R) :=
    { cm := cm, fd := fE, big := by omega, reps := reps_T, ne := ne_T,
      ell := fun P hP ho => ((out hP).1 ho).2
      split := fun P hP => (mem_T hF lv und hP).2.elim (lv.spl P)
        fun h => inf_le_left.trans (lrg.2 P (mem_T hF lv und hP).1 h)
      inv := fun P hP s hs ho => by
        obtain ⟨h1, h2⟩ := (out (hmax s (mem_T hF lv und hP).1)).1 ho
        exact (mem_T hF lv und hP).2.elim (fun h => h1 (lv.inv P h s hs))
          fun h => h2 ((UnitaryFormTowers.same_nat ⟨s, hs, rfl⟩ l).1 h)
      ovr := ovr
      det := fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (t.det g hg)
      unr := fun P hP ho => unr P hP ((out hP).1 ho).1 ((out hP).1 ho).2
      irr := ModularityOverCMFields.imIrr l F (red R) (by omega) ovr.1 (fun g hg => by
        simpa [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hg.2] using ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (t.det g hg.1)) t.img
      zeta := by
        obtain ⟨σ, hσ, he, -⟩ := t.gen
        exact ⟨σ, by simpa using hσ 1, fun hc => he (by rw [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hc, one_pow])⟩
      eig := eig }
  refine ⟨E, PlaceRepresentativeSet l F D, tg l F, zu hz, cU, a₀, le, ⟨bs, lrg, lv, und, t, residualCondition, fun P hP => out hP, lar, card_T cm,
    fun P hP hl => lGen_tg_of_notMem fK (mem_T hF lv und hP).1 hl, unit_root_of_unity_pow_eq_one_and_ne_one hz, tm, fun w hw y _ => ord w hw y,
    fun P hP hl w ov => ?_, ha⟩⟩
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hP
  obtain rfl := place_eq_of_over₂ ov (ov_pv_self w')
  exact val w ((Finset.mem_union.1 hw').resolve_right fun h => hl ((mem_places_over_l_iff ov).1 h))

theorem A.deformation_ring_points_hold : A.Pts := fun _ _ _ _ _ _ _ _ h rep det un hU => PlaceRepresentatives₂.pts_of h rep det un hU
end DerivedPatching
end
end
