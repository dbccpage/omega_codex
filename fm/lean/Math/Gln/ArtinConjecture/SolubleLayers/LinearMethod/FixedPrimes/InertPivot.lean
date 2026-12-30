import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyHypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Identities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.ProbeConstruction
namespace ArtinSoluble.L.Fix
open Polynomial
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem Cyc AxOn)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝓦 : FamilySystem p} [∀ i, B.Over (𝓦.D i).K.toSubgroup]


namespace InertPivot
open Filter ArtinSoluble.R
section avoid
variable {H A A' ι : Type} [Group H] [CommGroup A] [IsMulTorsionFree A] [CommGroup A'] [IsMulTorsionFree A']
theorem eventually_ne {u v : A} (h : u ≠ 1 ∨ v ≠ 1) : ∀ᶠ n : ℕ in cofinite, u * v ^ n ≠ 1 := by
  by_cases e : v = 1
  · exact .of_forall fun _ => by simpa [e] using h
  · exact ((mul_right_injective u).comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree e))).tendsto_cofinite.eventually
      (eventually_cofinite_ne 1)

theorem avoid (b : H →* A') {v : A'} (hv : v ≠ 1) (a : ι → H →* A) (u : ι → A) (s : Finset ι) :
    ∃ x, v * b x ≠ 1 ∧ ∀ j ∈ s, (∃ y, a j y ≠ 1) → u j * a j x ≠ 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simpa⟩
  | insert j s _ ih =>
    obtain ⟨x, h, k⟩ := ih
    by_cases e : ∃ y, a j y ≠ 1
    · obtain ⟨y, e⟩ := e
      obtain ⟨n, h1, h2, h3⟩ := ((eventually_ne (v := b y) (.inl h)).and ((eventually_ne (u := u j * a j x) (.inr e)).and
        (s.eventually_all.2 fun i m => eventually_imp_distrib_left.2 fun n => eventually_ne (v := a i y) (.inl (k i m n))))).exists
      refine ⟨x * y ^ n, ?_⟩
      simp only [map_mul, map_pow, ← mul_assoc, Finset.forall_mem_insert]
      exact ⟨h1, fun _ => h2, h3⟩
    · exact ⟨x, h, (Finset.forall_mem_insert ..).2 ⟨fun h => (e h).elim, k⟩⟩
end avoid

theorem univ_faithful {k : Type} [Field k] [CharP k p] {d : ℕ} (φ : Multiplicative (Fin d → ℤ_[p]) →* MvPowerSeries (Fin d) k)
    (h : ∀ i, φ (.ofAdd (Pi.single i 1)) = 1 + .X i) {x} (hx : φ x = 1) : x = 1 := by
  have : CharP (MvPowerSeries (Fin d) k) p := charP_of_injective_ringHom (MvPowerSeries.C (R := k)).injective p
  have n (x) : (φ x).constantCoeff ≠ 0 := (((Group.isUnit x).map φ).map _).ne_zero
  have one (x) (hx : φ (.ofAdd x) = 1) (i) : (p : ℤ_[p]) ∣ x i := by
    let L : (Fin d → ℤ_[p]) →+ k := .mk' (fun x => (φ (.ofAdd x)).coeff (.single i 1) / (φ (.ofAdd x)).constantCoeff) fun x y => by
      rw [div_add_div _ _ (n _) (n _)]
      simp [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.sum_antidiagonal_succ, add_comm]
    have e (j) : L (Pi.single j 1) = if i = j then 1 else 0 := by
      simp [L, h, MvPowerSeries.coeff_one, MvPowerSeries.coeff_index_single_X]
    have q (j) : ∃ m : ℕ, (p : ℤ_[p]) ∣ x j - m := ⟨_, by simpa [Ideal.mem_span_singleton] using (x j).appr_spec 1⟩
    choose m y q using q
    have z : L x = 0 := by simp [L, hx, MvPowerSeries.coeff_one]
    rw [show x = p • y + ∑ j, m j • Pi.single j 1 by ext j; simp [← q, Pi.single_apply]] at z
    simp only [map_add, map_sum, map_nsmul, e] at z
    exact (dvd_sub_left (Nat.cast_dvd_cast ((CharP.cast_eq_zero_iff k p (m i)).1 (by simpa using z)))).1 ⟨_, q i⟩
  have all (n : ℕ) : ∀ x, φ (.ofAdd x) = 1 → ∀ i, (p : ℤ_[p]) ^ n ∣ x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx i
      choose y e using one x hx
      rw [show x = p • y by ext; simp [e], ofAdd_nsmul, map_pow] at hx
      rw [e, pow_succ']
      exact mul_dvd_mul_left _ (ih y (frobenius_inj _ p (by simpa [frobenius_def] using hx)) i)
  refine Multiplicative.toAdd.injective (funext fun i => PadicInt.ext_of_toZModPow.1 fun n => ?_)
  simpa using (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 (all n x.toAdd hx i))

variable {D D₀ : Setting p} {g x : 𝔾 p}
theorem sq_mul (g x : 𝔾 p) : (g * x) ^ 2 = g ^ 2 * (g⁻¹ * x * g⁻¹⁻¹ * x) := by simp [sq, mul_assoc]

theorem sq_mem (hg : g ∈ D.F) (h : D.ω g = -1) (k : g ^ 2 ∈ D.K) : g ^ 2 ∈ D.K1 :=
  D.mem_K1.2 ⟨D.mem_Kω.2 ⟨k, by simp [h]⟩, by simp [sq, D.rot_mul g hg g hg, h]⟩

noncomputable def pair (hg : g ∈ D.F) (j : ZMod p) : D.K1.toSubgroup →* D.W := .mk' (fun x => D.ξ j (g * x * g⁻¹) * D.ξ j x) fun x y => by
  rw [Subgroup.coe_mul, ← conj_mul, D.ξ_mul_K1 (D.K1_le_K (D.conj_mem_K1 hg x.2)) (D.conj_mem_K1 hg y.2),
    D.ξ_mul_K1 (D.K1_le_K x.2) y.2, mul_mul_mul_comm]

theorem pair_unique (hg : g ∈ D.F) (h : D.ω g = -1) {i j} (hi : ∀ x, eps p x.1 = 1 → pair hg i x = 1)
    (hj : ∀ x, eps p x.1 = 1 → pair hg j x = 1) : i = j := by
  by_contra n
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by simpa [ZMod.ringChar_zmod_n] using D.p_ne_two)
  have ne : 2 * j - i ≠ i := fun e => n (mul_left_cancel₀ two (by linear_combination -e))
  obtain ⟨t, ht, r⟩ := D.rot_surj (j - i)
  obtain ⟨m, o⟩ := D.ξ_open
  obtain ⟨y, hy, e, v⟩ := o (Pi.mulSingle i (.ofAdd 1))
  have hx := D.conj_mem_K1 (inv_mem hg) hy
  have a := hi ⟨_, hx⟩ (by simp [e])
  have b := hj ⟨_, D.conj_mem_K1 (D.K_le_F (D.Kω_le_K ht)) hx⟩ (by simp [e])
  have c := D.ξ_conj (D.Kω_le_K ht) hx i
  have d := D.ξ_conj (D.Kω_le_K (D.conj_mem_Kω hg ht)) hy (2 * j - i)
  rw [D.act_Kω ht, r, sub_add_cancel] at c
  rw [show D.act (g * t * g⁻¹) (2 * j - i) = j by rw [D.act_Kω (D.conj_mem_Kω hg ht), D.rot_conj hg ht, h, r]; simp; ring] at d
  simp only [pair, MonoidHom.mk'_apply, mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel, mul_one, mul_inv_cancel_left] at a b c d
  rw [c, d, ← a, mul_left_inj, v, v, Pi.mulSingle_eq_of_ne ne, Pi.mulSingle_eq_same] at b
  have := congrFun (congrArg Multiplicative.toAdd (pow_left_injective (NeZero.ne _) b)) ⟨0, by have := D.le_d; have := D.seven_le; omega⟩
  simp at this

variable (D) in
def Simple (g : 𝔾 p) : Prop := g ∈ D.K1 ∧ ∀ i j, D.ξ i g = 1 → D.ξ j g = 1 → i = j

theorem Simple.pow (h : Simple D g) {n : ℕ} (hn : n ≠ 0) : Simple D (g ^ n) :=
  have k (i) (e : D.ξ i (g ^ n) = 1) : D.ξ i g = 1 := (pow_eq_one_iff_left hn).1 ((map_pow (D.ξHom i) ⟨g, h.1⟩ n).symm.trans e)
  ⟨pow_mem h.1 n, fun i j a b => h.2 i j (k i a) (k j b)⟩

noncomputable def pairΓ (hg : g ∈ D.F) : D.GK →* D.Γ :=
  D.toΓ.toMonoidHom.comp (D.conjGaloisGroupK _ (inv_mem hg)).toMonoidHom * D.toΓ.toMonoidHom

theorem good_of (hg : g ∈ D.F) (m : g ^ 2 ∈ D.K) {x : D.GK} (h : D.toΓ ⟨_, m⟩ * pairΓ hg x ≠ 1) : D.IsNontrivialInGamma ((g * x) ^ 2) := by
  rw [sq_mul]
  exact (Setting.Aux.goodElt_coe D (⟨_, m⟩ * (D.conjGaloisGroupK _ (inv_mem hg) x * x))).2 (by rw [map_mul, map_mul]; exact h)

theorem exists_refl (hg : g ∈ D.F) (gd : D.IsNontrivialInGamma (g ^ 2)) : ∃ x ∈ D.K, eps p x = 1 ∧ D.ω (g * x) = -1 ∧ D.IsNontrivialInGamma ((g * x) ^ 2) := by
  rcases Int.units_eq_one_or (D.ω g) with h | h
  · obtain ⟨n, k⟩ := eventually_atTop.1 (Nat.cofinite_eq_atTop ▸ eventually_ne (u := D.toΓ ⟨_, gd.1⟩) (v := pairΓ hg D.σK) (.inl gd.2))
    exact ⟨_, (D.σK ^ (2 * n + 1)).2, by simp, by simp [h, pow_succ], good_of hg gd.1 (by rw [map_pow]; exact k _ (by omega))⟩
  · exact ⟨1, one_mem _, by simp [h, gd]⟩

theorem exists_simple (hg : g ∈ D.F) (h₀ : g ∈ D₀.F) (h : D₀.ω g = -1) (hK : D.K ≤ D₀.K) (gd : D.IsNontrivialInGamma (g ^ 2)) (U : LimitField p)
    (u : U ≤ D.K) (u₀ : U ≤ D₀.K1) : ∃ x ∈ U, eps p x = 1 ∧ D.IsNontrivialInGamma ((g * x) ^ 2) ∧ Simple D₀ ((g * x) ^ 2) := by
  let H := U.toSubgroup ⊓ (eps p).toMonoidHom.ker
  let ι : H →* D.GK := Subgroup.inclusion fun _ m => u m.1
  have m := sq_mem h₀ h (hK gd.1)
  obtain ⟨x, a, b⟩ := avoid ((pairΓ hg).comp ι)
    (v := D.toΓ ⟨_, gd.1⟩) gd.2 (fun j => (pair (inv_mem h₀) j).comp (Subgroup.inclusion (H := H) fun _ m => u₀ m.1)) (D₀.ξ · (g ^ 2)) .univ
  have hx := u₀ x.2.1
  have hc := D₀.conj_mem_K1 (inv_mem h₀) hx
  have k (j) (e : D₀.ξ j ((g * x) ^ 2) = 1) (y : D₀.K1.toSubgroup) (hy : eps p y.1 = 1) : pair (inv_mem h₀) j y = 1 := by
    obtain ⟨n, hn, -, mem⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero y.1
    rw [sq_mul, D₀.ξ_mul_K1 (hK gd.1) (mul_mem hc hx), D₀.ξ_mul_K1 (D₀.K1_le_K hc) hx] at e
    rw [← pow_eq_one_iff_left hn.ne', ← map_pow]
    exact of_not_not fun ne => b j (Finset.mem_univ _) ⟨⟨_, mem, Subgroup.pow_mem _ (MonoidHom.mem_ker.2 hy) n⟩, ne⟩ e
  exact ⟨x, x.2.1, x.2.2, good_of hg gd.1 (x := ι x) a, sq_mul g x ▸ mul_mem m (mul_mem hc hx), fun i j a b => pair_unique _ (by simp [h]) (k i a) (k j b)⟩

theorem good_mul (gd : D.IsNontrivialInGamma g) {x : D.GK} (h : D.toΓ x = 1) : D.IsNontrivialInGamma (g * x) :=
  ⟨_, show D.toΓ (⟨g, gd.1⟩ * x) ≠ 1 by rw [map_mul, h, mul_one]; exact gd.2⟩

theorem good_sq (hg : g ∈ D.F) (gd : D.IsNontrivialInGamma (g ^ 2)) {x : D.GK} (h : D.toΓ x = 1) : D.IsNontrivialInGamma ((g * x) ^ 2) :=
  sq_mul g x ▸ good_mul gd (x := D.conjGaloisGroupK _ (inv_mem hg) x * x) (by rw [map_mul, h, mul_one, D.toGamma_conjK_eq_one _ h])

theorem of_ramKer {A : Type} [Group A] [TopologicalSpace A] [T1Space A] (f : D.GK →* A) (c : Continuous f)
    (h : ∀ w ∉ pPlaces p, ∀ g : D.GK, ↑g ∈ w.I → f g = 1) {g : D.GK} (hg : ↑g ∈ ramKer D.K (pPlaces p)) : f g = 1 :=
  mem_of_mem_ramKer (H := f.ker) (isLevel_pPlaces _).stable (isClosed_singleton.preimage c) (fun g ⟨w, a, b⟩ => h w a g b) hg

section axis
open IsLocalRing
variable {k : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ p} {m : ℕ} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam D k m} {ρ : Det D.GK (ZMod p) Y.T} (a : AxOn D₀ Y ρ) {γ : D.GK}
instance instCharPResidueFieldSubtypePadicAlgClMemSubringO : CharP (ResidueField k.O) p := by
  have h := (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal k.O))).ge PadicInt.p_nonunit
  exact (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using (residue_eq_zero_iff _).2 (Ideal.mem_comap.1 h))

noncomputable def chr : D₀.W →* MvPowerSeries (Fin D₀.d) (ResidueField k.O) :=
  (MvPowerSeries.map (residue k.O)).toMonoidHom.comp ((Units.coeHom _).comp a.θ)

theorem chr_eq_one {x} (h : chr a x = 1) : x = 1 := univ_faithful (chr a) (fun i => by simp [chr, a.univ.1 i]) h

theorem red_r (g : D₀.GK) (h : ↑g ∈ D₀.K1) : (a.r g).map (MvPowerSeries.map (residue k.O)) = .diagonal fun j => chr a (D₀.ξ j g) := by
  refine Matrix.ext fun i j => ?_
  have : residue k.O (a.ψ j g) = 1 := sub_eq_zero.1 (by simpa using (residue_eq_zero_iff _).2 (a.ψ_one j g g.2))
  by_cases e : i = j <;> simp [a.hr, D₀.act_K1 h, e, this, chr]

theorem red_poly (h : ↑γ ∈ D₀.K1) : (ρ.poly γ).map a.red = ∏ j, (1 - X * C (chr a (D₀.ξ j γ))) := by
  rw [AxOn.red, ← Polynomial.map_map, a.rho]
  refine (congrArg (·.poly ⟨γ, a.hK γ.2⟩) (Det.map_of a.r (MvPowerSeries.map (residue k.O)))).trans ?_
  refine (congrArg Matrix.charpolyRev (red_r a ⟨γ, a.hK γ.2⟩ h)).trans ?_
  rw [Matrix.charpolyRev, ← Matrix.det_diagonal]
  congr 1; refine Matrix.ext fun i j => ?_
  by_cases e : i = j <;> simp [e]

theorem eval_inv {G n A : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing A] (ρ : Det G n A) (g : G) :
    ρ.det g * (ρ.poly g⁻¹).eval 1 = (-1) ^ Fintype.card n * (ρ.poly g).eval 1 := by
  have e {A : Type} [CommRing A] (M : Matrix n n A) : M.charpolyRev.eval 1 = (1 - M).det := by
    rw [Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det, map_sub, map_one]; congr; ext; simp
  refine ρ.identity (fun ρ => ρ.det g * (ρ.poly g⁻¹).eval 1) (fun ρ => (-1) ^ Fintype.card n * (ρ.poly g).eval 1) (by simp) ?_
  intro A _ r
  simp [e, ← Matrix.det_neg, ← Matrix.det_mul, mul_sub, ← map_mul]

include a in
theorem root (h : ↑γ ∈ D₀.K1) (e : ρ.poly γ = ρ.poly γ⁻¹) : (ρ.poly γ).eval 1 = 0 := by
  have := Y.cover.1
  have q := eval_inv ρ γ
  rw [← e, ZMod.card, D.p_odd.neg_one_pow] at q
  refine (mul_eq_mul_right_iff.1 q).resolve_left fun d => ?_
  have d₁ : a.ax (ρ.det γ) = (a.r ⟨γ, a.hK γ.2⟩).det := by
    rw [← Det.det_of, ← Det.det_map]; exact congrArg (fun P => _ * Polynomial.coeff P _) (a.rho γ)
  have d₂ := congrArg (MvPowerSeries.map (residue k.O)) d₁
  rw [RingHom.map_det, RingHom.mapMatrix_apply, red_r a _ h, Matrix.det_diagonal, ← map_prod, d] at d₂
  simp only [map_neg, map_one] at d₂
  rw [(pow_eq_one_iff_left two_ne_zero).1 (chr_eq_one a (x := (∏ j, D₀.ξ j γ) ^ 2) (by rw [map_pow, ← d₂]; simp))] at d₂
  exact Ring.neg_one_ne_one_of_char_ne_two (R := ResidueField k.O) (by rw [ringChar.eq _ p]; exact D.p_ne_two)
    (by simpa using congrArg MvPowerSeries.constantCoeff d₂)

theorem Simple.notMem (h : Simple D₀ γ) (e : (ρ.poly γ).eval 1 = 0) : (derivative (ρ.poly γ)).eval 1 ∉ a.P := by
  have z := congrArg a.red e
  rw [← eval_one_map, red_poly a h.1, map_zero, eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨j, -, z⟩ := z
  have one {j} (z : (1 - X * C (chr a (D₀.ξ j γ))).eval 1 = 0) : D₀.ξ j γ = 1 := chr_eq_one a (sub_eq_zero.1 (by simpa using z)).symm
  have n : (∏ i ∈ Finset.univ.erase j, (1 - X * C (chr a (D₀.ξ i γ)))).eval 1 ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun i m y => Finset.ne_of_mem_erase m (h.2 _ _ (one y) (one z))
  rw [AxOn.P, RingHom.mem_ker, ← eval_one_map, ← derivative_map, red_poly a h.1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), one z]
  simpa using n
end axis

theorem cyclic {D' : Setting p} (E : ArtinGalois.ReciprocityTheoremAssembly.Ext D D') {n : ℕ} (C : Cyc D.F (p ^ n)) (hC : C.Cuts D'.F) (hp : ∀ v ∈ pPlaces p, C.Split v)
    {γ : D.GK} (h : piK C γ = .ofAdd 1) : Cyclic D D' (p ^ n) C.Z γ := by
  have k (g : D.GK) : piK C g = 1 ↔ ↑g ∈ D'.K := by rw [E.K]; exact (hC.2 _).symm.trans (and_iff_right g.2).symm
  have z {w} (h : ¬ C.Unr w) : w ∈ C.Z := ⟨⟨of_not_not fun m => h fun g i => C.fixed g (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia m i),
    fun m => h fun g i => hp w m g (w.I_le_D i)⟩, h⟩
  obtain ⟨S, hS, u⟩ := D'.F.exists_level
  refine ⟨E.K ▸ inf_le_left, ⟨n, rfl⟩, ⟨_, h, k⟩, E.c, E.R, ⟨fun g hg w m => z fun u => m.2 fun x i => ?_, hS.finite.subset (Set.image_mono ?_)⟩,
    fun _ m => m.1, fun w n g m => (k ⟨g, m.2⟩).1 (of_not_not (mt z n) _ m.1)⟩
  · simpa using u (⟨g, D.K_le_F hg⟩ * x * ⟨g, D.K_le_F hg⟩⁻¹) (Place.conj_mem_I_smul.2 i)
  · exact fun w m => of_not_not fun n => m.2 fun g i => (hC.2 g).1 (u w n i)
end InertPivot

theorem exists_pivot (hL : 𝓦.Laws) (hM : MoreLaws 𝓦) {i' i : 𝓦.I} (h : 𝓦.le i' i) (k : 𝓦.Kf) {n : ℕ} (C : Cyc (𝓦.D i).F (p ^ n))
    (hC : C.Cuts (𝓦.D i').F) (hp : ∀ v ∈ pPlaces p, C.Split v) {D₀ : ArtinSoluble.R.Setting p} (a : AxOn D₀ (𝓦.Y i k) (𝓦.ρ i k))
    {z : Place p} (hz : ArtinGalois.ReciprocityTheoremAssembly.Spl D₀ z) (tot : C.TotRam z) :
    ∃ γ₀ : (𝓦.D i).GK, ∀ γ : (𝓦.D i).GK, (γ₀ : 𝔾 p)⁻¹ * γ ∈ ramKer (𝓦.D i).K ((𝓦.D i).pR ∪ C.Z) →
      ∃ c : Cyclic (𝓦.D i) (𝓦.D i') (p ^ n) C.Z γ, piK C γ = .ofAdd 1 ∧ IsPivot B (𝓦.D i) (𝓦.ρ i k) γ ∧
        IsPivot B (𝓦.D i') (𝓦.ρ i' k) ⟨γ ^ p ^ n, c.pow_mem γ.2⟩ ∧ (derivative ((𝓦.ρ i k).poly γ)).eval 1 ∉ a.P ∧
        (𝓦.bc h k).b ((derivative ((𝓦.ρ i' k).poly ⟨γ ^ p ^ n, c.pow_mem γ.2⟩)).eval 1) ∉ a.P := by
  have E := hL.ext h
  have KF := (𝓦.D i).K_le_F
  obtain ⟨m, odd⟩ := (𝓦.D i).p_odd.pow (n := n)
  obtain ⟨g, hg, cc, ω, e, π, gd, s⟩ : ∃ g, ∃ hg : g ∈ (𝓦.D i).F, (complexConjugation p)⁻¹ * g ∈ (𝓦.D i).K ∧ (𝓦.D i).ω g = -1 ∧ eps p (g ^ 2) = 1 ∧
      C.π ⟨g, hg⟩ = .ofAdd (m + 1 : ZMod (p ^ n)) ∧ (𝓦.D i).IsNontrivialInGamma (g ^ 2) ∧ InertPivot.Simple D₀ (g ^ 2) := by
    obtain ⟨g, hg, cc, gd, e⟩ := hM.refl i
    obtain ⟨s, hs, es, ω, gd⟩ := InertPivot.exists_refl hg gd
    have h1 := mul_mem hg (KF hs)
    obtain ⟨τ, hτ, π⟩ := tot ((C.π ⟨_, h1⟩)⁻¹ * .ofAdd (m + 1 : ZMod (p ^ n)))
    have τ1 : ↑τ ∈ D₀.K1 := hz.2 ⟨z.I_le_D hτ, a.ext.F τ.2⟩
    have τK : ↑τ ∈ (𝓦.D i).K := a.ext.K.ge ⟨D₀.K1_le_K τ1, τ.2⟩
    have h2 : g * s * τ ∈ (𝓦.D i).F := mul_mem h1 τ.2
    have one {x} (h : x ∈ D₀.K1) : (𝓦.D i).ω x = 1 := a.ext.ω ▸ (D₀.mem_Kω.1 (D₀.K1_le_Kω h)).2
    have ω : (𝓦.D i).ω (g * s * τ) = -1 := by rw [map_mul, ω, one τ1, mul_one]
    obtain ⟨x, hx, ex, gd, sm⟩ := InertPivot.exists_simple h2 (a.ext.F h2) (a.ext.ω ▸ ω) a.hK
      (InertPivot.good_sq h1 gd (x := ⟨τ, τK⟩) (toTor_inertia hz.1.2 hτ)) ((𝓦.D i').K ⊓ D₀.K1) (fun _ m => (E.K.le m.1).1) inf_le_right
    have xK := E.K.le hx.1
    refine ⟨_, mul_mem h2 (KF xK.1), by simpa only [mul_assoc] using mul_mem (mul_mem (mul_mem cc hs) τK) xK.1,
      by rw [map_mul, ω, one hx.2, mul_one], by simpa [es, ex, Place.eps_eq_one_of_mem_I hz.1.2 hτ] using e, ?_, gd, sm⟩
    change C.π (⟨_, h1⟩ * τ * ⟨x, KF xK.1⟩) = _
    rw [map_mul, map_mul, π, (hC.2 ⟨x, KF xK.1⟩).1 xK.2, mul_one, mul_inv_cancel_left]
  have out {H : LimitField p} (l : (𝓦.D i).K ≤ H) (n : complexConjugation p ∉ H) : g ∉ H := fun m =>
    n (inv_mem_iff.1 ((mul_mem_cancel_right m).1 (l cc)))
  have nE := out (𝓦.D i).K_le_E (by simpa using (𝓦.D i).E.complex 1)
  have nB := out (H := B.LimitFieldOfE) (Base.Over.le_E (L := (𝓦.D i).K.toSubgroup)) (by simpa [Base.LimitFieldOfE, complexConjugation] using B.toZ.imaginary)
  have l : B.ell (g ^ 2) = 0 := by
    have := B.ell_conj g (g ^ 2)
    rw [show g * g ^ 2 * g⁻¹ = g ^ 2 by group] at this
    exact CharZero.eq_neg_self_iff.1 (by simpa [Base.sign, nB] using this)
  have root (j) {y} (hy : y ∈ (𝓦.D j).F) (n : y ∉ (𝓦.D j).E.E) (ω : (𝓦.D j).ω y = -1) (γ : (𝓦.D j).GK)
      (r : (y ^ 2)⁻¹ * γ ∈ ramKer (𝓦.D j).K (𝓦.D j).pR) : ((𝓦.ρ j k).poly γ).eval 1 = 0 := by
    have m : y ^ 2 ∈ (𝓦.D j).K.toSubgroup := inv_mem_iff.1 ((mul_mem_cancel_right γ.2).1 (ramKer_le _ _ r))
    rw [← mul_inv_cancel_left ⟨_, m⟩ γ, (hL.r01 j k).rho.lev _ _ (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right r))]
    exact InertPivot.root (𝓦.ax j k) (InertPivot.sq_mem hy ω m) (hM.conj_dual j k y hy n _ _ (by dsimp only; group))
  obtain ⟨γ₀, h₀⟩ : ∃ γ₀ : (𝓦.D i).GK, g ^ 2 = γ₀ := ⟨⟨_, gd.1⟩, rfl⟩
  have π₀ : piK C γ₀ = .ofAdd 1 := by
    refine (congrArg C.π (Subtype.ext h₀.symm : _ = (⟨g, hg⟩ : (𝓦.D i).F.toSubgroup) ^ 2)).trans ?_
    have : ((2 * m + 1 : ℕ) : ZMod (p ^ n)) = 0 := by rw [← odd, ZMod.natCast_self]
    rw [map_pow, π, ← ofAdd_nsmul]; congr 1; push_cast at this; linear_combination this
  rw [h₀] at e gd s l
  refine ⟨γ₀, fun γ r => ?_⟩
  have c₀ := InertPivot.cyclic E C hC hp π₀
  have eq := ramKer_eq (K := (𝓦.D i).K.toSubgroup) (L := (𝓦.D i').K.toSubgroup) ((𝓦.D i).isGoodModulus_basePlaces.toIsLevel.union c₀.primeSet).stable c₀.le
    fun w n => c₀.unr w fun m => n (.inr m)
  have rn (n : ℕ) : ((γ₀ : 𝔾 p) ^ n)⁻¹ * γ ^ n ∈ ramKer (𝓦.D i').K ((𝓦.D i).pR ∪ C.Z) := by
    rw [eq]
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ, mul_assoc] using mul_mem (conj_mem_ramKer (inv_mem γ₀.2) ih) r
  obtain ⟨u, hu⟩ : ∃ u, γ = γ₀ * u := ⟨_, (mul_inv_cancel_left ..).symm⟩
  have ru : ↑u ∈ ramKer (𝓦.D i).K ((𝓦.D i).pR ∪ C.Z) := by simpa [hu] using r
  have rp : ↑u ∈ ramKer (𝓦.D i).K (pPlaces p) := ramKer_mono le_rfl (Set.subset_union_left.trans Set.subset_union_left) ru
  have π₁ : piK C γ = .ofAdd 1 := by
    rw [hu, map_mul, π₀, show piK C u = 1 from (hC.2 _).1 ((𝓦.D i').K_le_F (ramKer_le _ _ (eq.ge ru))), mul_one]
  have c := InertPivot.cyclic E C hC hp π₁
  have l : B.ellRestrict (𝓦.D i).K γ = 1 := by
    rw [hu, map_mul, show B.ellRestrict _ u = 1 from InertPivot.of_ramKer (B.ellRestrict _).toMonoidHom (B.ellRestrict _).continuous (fun _ n _ m => B.ell_unr n m) rp, mul_one]
    exact l
  have eu : eps p u = 1 := InertPivot.of_ramKer ((eps p).toMonoidHom.comp (Subgroup.subtype _)) ((eps p).continuous.comp continuous_subtype_val)
    (fun _ n _ m => Place.eps_eq_one_of_mem_I n m) rp
  have P : IsPivot B (𝓦.D i) (𝓦.ρ i k) γ :=
    ⟨hu ▸ InertPivot.good_mul gd (InertPivot.of_ramKer (𝓦.D i).toΓ.toMonoidHom (𝓦.D i).toΓ.continuous (fun _ n _ m => toTor_inertia n m) rp),
      by simp [hu, e, eu], l, root i hg nE ω γ (h₀ ▸ ramKer_mono le_rfl Set.subset_union_left r)⟩
  have P' : IsPivot B (𝓦.D i') (𝓦.ρ i' k) ⟨γ ^ p ^ n, c.pow_mem γ.2⟩ := by
    refine ⟨c.goodElt P.good, by simp [P.eps], show B.ellRestrict (𝓦.D i).K (γ ^ p ^ n) = 1 by rw [map_pow, l, one_pow],
      root i' (y := g ^ p ^ n) ((hC.2 (⟨g, hg⟩ ^ p ^ n)).2 ?_) ?_ (by simp [E.ω, ω, odd, pow_succ]) _ ?_⟩
    · rw [map_pow, π, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl
    · rwa [E.E, odd, pow_succ, pow_mul, h₀, mul_mem_cancel_left (pow_mem ((𝓦.D i).K_le_E γ₀.2) m)]
    · rw [pow_right_comm, h₀, ArtinSoluble.R.Setting.pR, E.R]; exact ramKer_mono le_rfl Set.subset_union_left (rn _)
  have s : InertPivot.Simple D₀ γ := by
    have w := ArtinSoluble.R.Setting.PointWeights.wt_ramKer (D := D₀) (ramKer_mono a.hK subset_rfl rp)
    have this (j) : D₀.ξ j γ = D₀.ξ j γ₀ := by
      rw [hu, Subgroup.coe_mul, D₀.ξ_mul_K1 (a.hK γ₀.2) (w j).1, show D₀.ξ j u = 1 from congrArg Prod.fst (w j).2, mul_one]
    exact ⟨hu ▸ mul_mem s.1 (w 0).1, by simpa only [this] using s.2⟩
  have b := hL.rho h k ⟨γ ^ p ^ n, c.pow_mem γ.2⟩ (γ ^ p ^ n) rfl
  refine ⟨c, π₁, P, P', s.notMem a P.root, ?_⟩
  rw [← eval_one_map, ← derivative_map, b]
  exact InertPivot.Simple.notMem a (γ := γ ^ p ^ n) (s.pow c.ne_zero) (by rw [← b, eval_one_map, P'.root, map_zero])

end ArtinSoluble.L.Fix
