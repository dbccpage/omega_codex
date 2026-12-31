import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Raynaud.Kummer
import Gln.AnabelianGeometry.PadicSection.Covers.Raynaud.Theta
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.CountableDescent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Curve Forms ProPGrothendieck.MotivicMarkedExtensions.T1 AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
open ProPGrothendieck.CurveTowers.G (Gd ReducesToRegularForm)

namespace Raynaud
variable {p l : ℕ} [Fact p.Prime]

section Abstract
variable {k R F : Type} [Field k] [Field R] [Algebra k R] [Field F] [Algebra (PadicAlgCl p) F]
  {v : AbsoluteValue F ℝ} {D : Derivation (PadicAlgCl p) F F} {L L' : IntermediateField (PadicAlgCl p) F}
  {x : F} {g g' : ℕ} {ρ : PadicAlgCl p → k} {d : Derivation k R R} {r : F → R}

theorem residue_eq_iff (hv : IsNonarchimedean v) (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (ha1 : v a ≤ 1) (hb1 : v b ≤ 1) : r a = r b ↔ v (a - b) < 1 := by
  have := CurvesPositiveChar.absValueResidueHom_eq_zero_iff hv hr (⟨a, ha, ha1⟩ - ⟨b, hb, hb1⟩)
  rwa [map_sub, sub_eq_zero] at this

theorem residue_pow (hv : IsNonarchimedean v) (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {a : F} (ha : a ∈ L)
    (ha1 : v a ≤ 1) (n : ℕ) : r (a ^ n) = r a ^ n := map_pow (CurvesPositiveChar.absValueResidueHom hv hr) ⟨a, ha, ha1⟩ n

theorem derivation_residue (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {a : F} (ha : a ∈ L) (ha1 : v a ≤ 1) :
    d (r a) = r (D a) := (hr.1 a ha a ha ha1 ha1).2.2.2

theorem derivation_coordinate (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) (hx : D x = 1) (hL : Gd v D L x) :
    d (r x) = 1 := by
  rw [derivation_residue hr hL.1.1.1 hL.1.1.2.1, hx, CurvesPositiveChar.residue_map_one hr]

theorem derivation_integral (hx : D x = 1) (hL : Gd v D L x) {a : F} (ha : a ∈ L) (ha1 : v a ≤ 1) :
    D a ∈ L ∧ v (D a) ≤ 1 :=
  (hL.1.2.2.2.2 a ha).imp_right fun h => h.trans (by simpa [hx] using ha1)

variable (v D L') in
def FixesExactForms (σ : F → F) : Prop :=
  ∀ a ∈ L', v a ≤ 1 → ReducesToRegularForm v D L' (D a) → v (D (σ a) - D a) < 1

theorem FixesExactForms.differential_eq {σ : F → F} (h : FixesExactForms v D L σ)
    (hcoord : CoordinateStep) (hcan : CanonicalStep) (hp : p ≠ 2) (hv : IsNonarchimedean v)
    (hc : ∀ c : PadicAlgCl p, v (algebraMap _ F c) = ‖c‖) (hx : D x = 1) (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g)
    (hG : IsGalois L F) (hL : Gd v D L x) {κ R : Type} [Field κ] [Field R] [Algebra κ R]
    (hR : IsCurve κ R) {ρ : PadicAlgCl p → κ} {d : Derivation κ R R} {r : F → R} (hρ : CurvesPositiveChar.IsConstantResidueMap ρ)
    (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) {a b : F} (ha : a ∈ L) (hb : b ∈ L) (ha1 : v a ≤ 1) (hb1 : v b ≤ 1)
    (e : b = σ a) {a' b' : R} (ha' : r a = a') (hb' : r b = b')
    (hreg : KaehlerDifferential.D κ R a' ∈ regular κ R) :
    KaehlerDifferential.D κ R b' = KaehlerDifferential.D κ R a' := by
  subst e ha' hb'
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  obtain ⟨_, _, _, -⟩ := hcoord κ R hR
  have hx' := derivation_coordinate hr hx hL
  obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p κ ⟨R⟩ d _ hx').2.1
  obtain ⟨-, hD, hcan⟩ := (hcan p κ ⟨R⟩).2.2 d _ hx'
  have h₁ := derivation_integral hx hL ha ha1
  have h₂ := derivation_integral hx hL hb hb1
  replace hD (f : R) : KaehlerDifferential.D κ R f = d f • KaehlerDifferential.D κ R (r x) := hD f
  rw [hD, derivation_residue hr ha ha1] at hreg
  have hlt := h a ha ha1 (((CurvesPositiveChar.reductionPointsAndForms_holds p F v D L hp hv hc g x hg hG hx hL κ ρ ⟨R⟩ d r K hρ hr hK).2.2 _
    h₁.1).2 ⟨h₁.2, (hcan K hK _).1 hreg⟩)
  rw [hD (r a), hD (r (σ a)), derivation_residue hr ha ha1, derivation_residue hr hb hb1,
    (residue_eq_iff hv hr h₂.1 h₁.1 h₂.2 h₁.2).2 hlt]

theorem fixesExactForms [IsAlgClosed k] {C : CurvesPositiveChar.Fn k} {d : Derivation k C.F C.F} {r : F → C.F}
    {K : Dv k C.F} (hp : p ≠ 2) (hv : IsNonarchimedean v)
    (hc : ∀ c : PadicAlgCl p, v (algebraMap _ F c) = ‖c‖) (hx : D x = 1)
    (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g) (hg' : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L' g') (hG : IsGalois L F)
    (hG' : IsGalois L' F) (hL : Gd v D L x) (hL' : Gd v D L' x) (hfree : CurvesPositiveChar.MapsFixNoPoint v L L') (hρ : CurvesPositiveChar.IsConstantResidueMap ρ)
    (hr : CurvesPositiveChar.IsResidueFieldOf v D L ρ d r) (hK : CurvesPositiveChar.IsDivisorOfDualForm d K) (hl : l.Prime) (hpl : p ≠ l) {y : F} (hy : y ∈ L')
    (hy1 : v y = 1) (hyl : y ^ l ∈ L)
    (hgen : ∀ σ : F ≃ₐ[L] F, v (σ y - y) < 1 → ∀ a ∈ L', σ a = a) {E : Dv k C.F}
    (hE : ∀ V, ord V (r (y ^ l)) = l * E V) (hoff : ∀ j : ℕ, ¬ l ∣ j → ¬ CurvesPositiveChar.HasExactFormWithPoles p d K (j • E))
    (σ : F ≃ₐ[L] F) : FixesExactForms v D L' σ := by
  intro a ha ha1 hreg
  have := ((CurvesPositiveChar.rc_holds p).2 k ρ hρ).2.1
  obtain ⟨T, d', r', hr'⟩ := CurvesPositiveChar.field_statement_holds p F v D L' hp hv hc g' x hg' hx hL'.1 k ρ hρ
  obtain ⟨K', hK'⟩ := (CurvesPositiveChar.hs_holds p k T d' _ (derivation_coordinate hr' hx hL')).2.1
  obtain ⟨ψ, γ, hψ, hex, hGl, hrange, hγ⟩ := CurvesPositiveChar.deckGroupsReduce_holds p F v D L hp hv hc g x hg hG hx hL k ρ C d r K
    hρ hr hK L' T d' r' K' g' hg' hL' hfree hr' hK'
  have hrp := (CurvesPositiveChar.reductionPointsAndForms_holds p F v D L' hp hv hc g' x hg' hG' hx hL' k ρ T d' r' K' hρ hr' hK').2.2
  obtain ⟨hσa, hσa1⟩ := ((hfree.2 σ).1 a ha).imp_right (·.trans_le ha1)
  have h₁ := derivation_integral hx hL' ha ha1
  have h₂ := derivation_integral hx hL' hσa hσa1
  rw [← residue_eq_iff hv hr' h₂.1 h₁.1 h₂.2 h₁.2, ← derivation_residue hr' ha ha1,
    ← derivation_residue hr' hσa hσa1, ← (hγ σ).2.2 a ha ha1]
  refine derivation_apply_eq (derivation_coordinate hr hx hL) hK hex hGl hl hpl (y := r' y)
    (fun δ hδ => ?_) (CurvesPositiveChar.residue_ne_zero_of_abs_eq_one hr' hy hy1) ?_ hE hoff ((hrange _).1 ⟨σ, rfl⟩) ?_
  · obtain ⟨τ, rfl⟩ := (hrange δ).2 hδ
    obtain ⟨h₁, h₂⟩ := (hfree.2 τ).1 y hy
    refine ⟨(hγ τ).1, fun h => (hγ τ).2.1.2 (hgen τ ?_)⟩
    rwa [(hγ τ).2.2 y hy hy1.le, residue_eq_iff hv hr' h₁ hy (h₂.trans hy1).le hy1.le] at h
  · rw [hψ _ hyl (by simp [hy1]), residue_pow hv hr' hy hy1.le]
  · rw [derivation_residue hr' ha ha1]
    exact ((hrp _ h₁.1).1 hreg).2

theorem exists_independent (hc : ∀ c : PadicAlgCl p, v (algebraMap _ F c) = ‖c‖)
    (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g) (hL : Gd v D L x) (hl : l.Prime) :
    ∃ f : Fin (g + g) → L, Ind l f ∧ (∀ i, v (f i) = 1) ∧ ∀ i, CurvesPositiveChar.DivisorDivisibleBy (PadicAlgCl p) l (f i) := by
  obtain ⟨_, _, _, rfl⟩ := hg
  have := Fact.mk hl
  have : Module.IsTorsionFree (PadicAlgCl p) L := DivisionSemiring.to_moduleIsTorsionFree
  obtain ⟨f, hf, hd⟩ := ProPGrothendieck.AffinoidCountableDescent.r0_b l (k := PadicAlgCl p) L
  choose c c0 hc using fun i => CurvesPositiveChar.exists_ne_zero_abs_smul_eq_one hc hL (f i).2 (by simpa using hf.1 i)
  refine ⟨fun i => c i • f i, ⟨fun i => smul_ne_zero (c0 i) (hf.1 i), fun a ⟨u, hu⟩ => hf.2 a ?_⟩, hc,
    fun i V => (C.ord_smul V (c0 i) (f i)).symm ▸ hd i V⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, c i ^ a i)⁻¹ hl.pos
  refine ⟨b • u, ?_⟩
  simp only [smul_pow, ← hu, hb, Finset.prod_smul]
  rw [inv_smul_smul₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (c0 i))]

end Abstract

variable {X : Curve p} {v : ValuationSubring X.Ω} [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)
  {B Y : X.Cover} {y : X.Ω}

def galoisEquiv : geometricGroup X B ≃ (X.Ω ≃ₐ[Φ.field B] X.Ω) where
  toFun σ := { σ.1.toRingEquiv with commutes' := fun a => σ.2 ⟨a.1, a.2⟩ }
  invFun σ := ⟨{ σ.toRingEquiv with commutes' := fun a => σ.commutes ⟨_, (B ⊔ X.geometric).algebraMap_mem a⟩ },
    fun a => σ.commutes ⟨a.1, a.2⟩⟩

theorem mem_universalCover {g : ℕ} (hg : ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) (Φ.field B) g) (hB : X.IsEtale B)
    (hl : l ≠ 0) {f : Φ.field B} (f0 : f ≠ 0) (hf : CurvesPositiveChar.DivisorDivisibleBy (PadicAlgCl p) l f) (hy : y ^ l = f) :
    y ∈ X.universalCover := by
  obtain ⟨_, _, _, -⟩ := hg
  refine mem_universalCover_iff.2 fun w σ hw hσ => ?_
  have hfix (a : Φ.field B) : σ a = a :=
    mem_universalCover_iff.1 (sup_le hB.le X.geometric_le_universalCover a.2) w σ hw hσ
  obtain ⟨u, u0, h₁, h₂⟩ : ∃ u : Φ.field B, u ≠ 0 ∧ f / u ^ l ∈ w.comap (algebraMap _ X.Ω) ∧
      (f / u ^ l)⁻¹ ∈ w.comap (algebraMap _ X.Ω) := by
    by_cases htop : w.comap (algebraMap (Φ.field B) X.Ω) = ⊤
    · exact ⟨1, one_ne_zero, htop ▸ ValuationSubring.mem_top _, htop ▸ ValuationSubring.mem_top _⟩
    let V : Place (PadicAlgCl p) (Φ.field B) := ⟨_, fun c => by
      rcases eq_or_ne c 0 with rfl | c0
      · simp
      exact w.mem_of_valuation_le_one _ (valuation_eq_one_of_isAlgebraic hw
        ((Φ.isAlgebraic_iff _).2 ⟨c, rfl⟩) ((map_ne_zero (algebraMap _ X.Ω)).2 c0)).le, htop⟩
    obtain ⟨n, hn⟩ := hf V
    obtain ⟨u, u0, rfl⟩ := C.exists_ord_eq V n
    have : ord V (f / u ^ l) = 0 := by rw [C.ord_div V f0 (pow_ne_zero _ u0), C.ord_pow, hn, sub_self]
    exact ⟨u, u0, (C.mem_iff_ord V _).2 this.ge, (C.mem_iff_ord V _).2 (by rw [C.ord_inv, this, neg_zero])⟩
  have hpow : (y / u) ^ l = (f / u ^ l : Φ.field B) := by rw [div_pow, hy]; rfl
  have hunit : w.valuation (y / u) = 1 := by
    rw [← pow_eq_one_iff_left hl, ← map_pow, hpow]
    exact w.valuation_unit (.mkOfMulEqOne ⟨_, h₁⟩ ⟨_, h₂⟩ (Subtype.ext
      (congrArg Subtype.val (mul_inv_cancel₀ (div_ne_zero f0 (pow_ne_zero l u0))) :)))
  have := eq_of_pow_eq (l := l)
    (fun h => Nat.cast_ne_zero.2 hl (eq_zero_of_mem_nonunits hw (isAlgebraic_natCast l) h)) hunit
    (by rw [← map_pow, hpow, hfix]) (hσ.2 _ (w.mem_of_valuation_le_one _ hunit.le))
  rwa [map_div₀, hfix, div_left_inj' (by simpa using u0)] at this

theorem mem_of_abs_sub_lt (hcover : SmoothCoverStep) (hB : Φ.IsSmooth B) (hy : IsTameRoot l B v y)
    {b : X.Ω} (hb : b ∈ Φ.field B) (h : Φ.abs (y ^ l - b ^ l) < 1) : y ∈ Φ.field B := by
  classical
  have : NeZero l := ⟨fun h0 => hy.not_dvd (h0 ▸ dvd_zero p)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω l
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ Φ.field B, Φ.abs (y - c) < 1 := by
    rw [hζ.pow_sub_pow_eq_prod_sub_mul _ _ (NeZero.pos l), map_prod] at h
    contrapose! h
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun ξ hξ =>
      h _ (mul_mem ((le_sup_right : _ ≤ B ⊔ X.geometric) (mem_geometric_of_isAlgebraic
        (isAlgebraic_of_pow_eq_one (NeZero.ne l) ((Polynomial.mem_nthRootsFinset (NeZero.pos l) _).1 hξ)))) hb)
  obtain ⟨χ, hχ, hun⟩ := hy.exists_character Φ.isTypeTwo.isPadic
  obtain ⟨Y, hY⟩ := hun.exists_isCoverOf hB.isEtale
  obtain ⟨hle, hfree⟩ := (hcover p X v Φ B Y _ χ hB hun hY).2
  refine (mem_iff_forall_fixed (Z := B ⊔ X.geometric)).2 fun σ hσ => hy.apply_eq Φ.isTypeTwo.isPadic hσ ?_
  have h₁ : Φ.abs (σ (y - c)) = _ := ((hfree (galoisEquiv Φ ⟨σ, hσ⟩)).1 (y - c)
    (sub_mem (hY.mem_sup_iff.2 fun τ => (hχ τ).1) (hle hc))).2
  have := sub_mem (Φ.mem_nonunits_iff.2 (h₁.trans_lt hlt)) (Φ.mem_nonunits_iff.2 hlt)
  rwa [map_sub, show σ c = c from hσ ⟨c, hc⟩, sub_sub_sub_cancel_right] at this

theorem isNewOrdinary (hcoord : CoordinateStep) (hcan : CanonicalStep) (hgeneric : GenericFibreStep)
    (hspecial : SpecialFibreStep) (hY : Φ.IsSmooth Y) {γ : X.Galois}
    (h : FixesExactForms Φ.abs Φ.D (Φ.field Y) γ) : IsNewOrdinary X Y v γ := by
  obtain ⟨hG, g, -, -, hg, -⟩ := hgeneric p X v Φ Y hY.isEtale
  obtain ⟨hR, ρ, d, hρ, hr⟩ := hspecial p X v Φ Y hY
  intro f f' e
  exact h.differential_eq hcoord hcan Φ.ne_two Φ.isNonarchimedean Φ.abs_algebraMap Φ.D_x hg hG hY.good hR
    hρ hr (a := f.1.1) (b := f'.1.1) f.1.2 f'.1.2 ((Φ.mem_iff _).1 f.2) ((Φ.mem_iff _).1 f'.2) e
    (reduce_coe f) (reduce_coe f')

end Raynaud

open Raynaud in
theorem raynaudStep_of (hcoord : CoordinateStep) (hcan : CanonicalStep) (hgeneric : GenericFibreStep)
    (hspecial : SpecialFibreStep) (hcover : SmoothCoverStep) : RaynaudStep := by
  rintro p hp X v B N ⟨_, Φ, hB⟩
  have hv := Φ.isNonarchimedean
  obtain ⟨hG, g, g2, -, hg, -⟩ := hgeneric p X v Φ B hB.isEtale
  have ⟨_, _, _, _⟩ := hg
  obtain ⟨k, _, ρ, hρ⟩ := (CurvesPositiveChar.rc_holds p).1
  obtain ⟨_, _, hk⟩ := (CurvesPositiveChar.rc_holds p).2 k ρ hρ
  obtain ⟨R, d, r, hr⟩ := CurvesPositiveChar.field_statement_holds p X.Ω Φ.abs Φ.D _ Φ.ne_two hv Φ.abs_algebraMap g Φ.x hg Φ.D_x
    hB.good.1 k ρ hρ
  have hx := derivation_coordinate hr Φ.D_x hB.good
  obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p k R d _ hx).2.1
  obtain ⟨hgenus, s, -, hdiv⟩ := CurvesPositiveChar.reductionDivisorsAndGenus_holds p X.Ω Φ.abs Φ.D _ Φ.ne_two hv Φ.abs_algebraMap g Φ.x hg hG
    Φ.D_x hB.good k ρ R d r K hρ hr hK
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (eventually_exists_off_theta hk hx hgenus (by omega) hK)
  obtain ⟨l, hlarge, hl⟩ := Nat.exists_infinite_primes (M + N + p + 1)
  have hpl : p ≠ l := by omega
  obtain ⟨f, hind, hf1, hfd⟩ := exists_independent Φ.abs_algebraMap hg hB.good hl
  have root (a : Fin (g + g) → ℕ) : ∃ y, Φ.abs y = 1 ∧ IsTameRoot l B v y ∧
      r (y ^ l) = ∏ i, r (f i) ^ a i ∧ (y ∈ Φ.field B → ∀ i, l ∣ a i) := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, f i ^ a i).1 hl.pos
    have hy' : y ^ l = ∏ i, (f i).1 ^ a i := by simpa using hy
    have hy1 : Φ.abs y = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (Φ.abs.nonneg y) hl.ne_zero, ← map_pow, hy']
      simp [hf1]
    refine ⟨y, hy1, ⟨mt (Nat.prime_dvd_prime_iff_eq hp.out hl).1 hpl, ?_, hy ▸ (∏ i, f i ^ a i).2, ?_⟩, ?_,
      fun h => hind.2 a ⟨⟨y, h⟩, Subtype.ext hy.symm⟩⟩
    · exact ((v.valuation_le_one_iff y).2 ((Φ.mem_iff y).2 hy1.le)).eq_of_not_lt fun h =>
        (Φ.mem_nonunits_iff.1 h).ne hy1
    · refine mem_universalCover Φ hg hB.isEtale hl.ne_zero
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hind.1 i)) (fun V => ?_) hy
      rw [ord_prod_pow_fin f hind.1]
      exact Finset.dvd_sum fun i _ => (hfd i V).mul_left _
    · let u (i) : CurvesPositiveChar.absValueIntegerSubring Φ.abs hv (Φ.field B) := ⟨f i, (f i).2, (hf1 i).le⟩
      rw [hy', show ∏ i, (f i).1 ^ a i = (∏ i, u i ^ a i).1 by simp [u], ← CurvesPositiveChar.absValueResidueHom_apply hv hr]
      simp only [map_prod, map_pow]
      rfl
  have hind' : Ind l fun i => r (f i) := ⟨fun i => CurvesPositiveChar.residue_ne_zero_of_abs_eq_one hr (f i).2 (hf1 i), fun a ⟨b, hb⟩ => by
    obtain ⟨y, hy1, hy, hry, htriv⟩ := root a
    obtain ⟨b, hbL, hb1, rfl⟩ := hr.2.2 b
    refine htriv (mem_of_abs_sub_lt Φ hcover hB hy hbL ((residue_eq_iff hv hr hy.pow_mem (pow_mem hbL l)
      (by simp [hy1]) (by rw [map_pow]; exact pow_le_one₀ (Φ.abs.nonneg b) hb1)).1 ?_))
    rw [hry, residue_pow hv hr hbL hb1, ← hb]⟩
  obtain ⟨a, E, ha, hE, hoff⟩ := hM l (by omega) hl _ hind' fun i V => by
    classical
    rw [← (hdiv (C.dv _ (f i))).1 (f i) (hf1 i) (fun _ => rfl) V, Finsupp.mapDomain, Finsupp.sum_apply]
    refine Finset.dvd_sum fun U _ => ?_
    simp only [Finsupp.single_apply]
    split_ifs
    exacts [hfd i U, dvd_zero _]
  obtain ⟨y, hy1, hy, hry, htriv⟩ := root a
  obtain ⟨χ, hχ, hun⟩ := hy.exists_character Φ.isTypeTwo.isPadic
  obtain ⟨Y, hY⟩ := hun.exists_isCoverOf hB.isEtale
  obtain ⟨hsmooth, hfree⟩ := hcover p X v Φ B Y _ χ hB hun hY
  obtain ⟨hG', g', -, -, hg', -⟩ := hgeneric p X v Φ Y hY.isEtale
  refine ⟨l, χ, Y, hl, by omega, ?_, hun, hY, fun γ hγ => ?_⟩
  · have : Fact (Nat.card (Multiplicative (ZMod l))).Prime := ⟨(Nat.card_zmod l).symm.subst hl⟩
    refine MonoidHom.range_eq_top.1 (χ.range.eq_bot_or_eq_top_of_prime_card.resolve_left fun h => ?_)
    exact ha (htriv ((mem_iff_forall_fixed (Z := B ⊔ X.geometric)).2 fun σ hσ =>
      (hχ ⟨σ, hσ⟩).1 (h.le ⟨_, rfl⟩)))
  · refine isNewOrdinary Φ hcoord hcan hgeneric hspecial hsmooth (fixesExactForms Φ.ne_two hv
      Φ.abs_algebraMap Φ.D_x hg hg' hG hG' hB.good hsmooth.good hfree hρ hr hK hl hpl
      (hY.mem_sup_iff.2 fun σ => (hχ σ).1) hy1 hy.pow_mem (fun σ h a ha => ?_) (hry ▸ hE) hoff
      (galoisEquiv Φ ⟨γ, hγ⟩))
    obtain ⟨σ, rfl⟩ := (galoisEquiv Φ).surjective σ
    exact hY.mem_sup_iff.1 ha σ
      ((hχ σ).2 (hy.apply_eq Φ.isTypeTwo.isPadic σ.2 (Φ.mem_nonunits_iff.2 h)))

end MainClauses.AnabelianReciprocity.PadicSection.Covers
