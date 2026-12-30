import Gln.Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.MaximumPrinciple
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisEmbeddings
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisReciprocity
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.TraceForm
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace GAsm
theorem galoisDataExist_of_latticeTheorem (hl : LatticeTheorem) (hd : BasedRingDualityBasics) (hp : SheetPredatumExists) (hfix : SheetsConjugateAndFixingGroup) (htr : GTr) (hext : DeepDivisibilityExtends) (hc : GCond) :
    GaloisDataExist := by
  intro n R B _ D hn φ hφ
  have hn0 : 0 < n := by omega
  obtain ⟨s, -, v, hv⟩ := hl n R B D.toBased D.π (D.θ D.π) φ D.πp ((hd R B D).2.1)
    (fun a c => (hd R B D).2.2.2.2.2.1 D.π a c) hφ ⟨0, hn0⟩
  have hφ' : D.Sh ((act s).comp φ) := (hd R B D).2.2.2.2.2.2.1 n φ s hφ
  obtain ⟨p, -, -⟩ := hp n R B D hn _ v hφ' hv
  obtain ⟨huniq, G, hG⟩ := hfix n R B D hn p
  obtain ⟨h, m, h0, hh⟩ := htr n R B D hn p G hG
  have hdiv : ∀ M, Del n ^ m ∣ ∑ s : G, act s (h * laurentMonomial₃ M) :=
    hext n G h (Del n ^ m) (hh.mono fun M hM => ⟨_, hM.symm⟩)
  have hD : Del n ^ m ≠ 0 := pow_ne_zero _ Del_ne_zero
  exact ⟨Gal.mk p.k p.v G h m (fun β => (hdiv β).choose) p.sh p.star p.mul p.lead huniq hG.1 h0
    (fun β => (hdiv β).choose_spec.symm)
    (hh.mono fun M hM => mul_left_cancel₀ hD (hM.trans (hdiv M).choose_spec))
    (hc n R B D hn p G hG h m h0 hh)⟩
end GAsm
end SchurFunctorLifts
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem laurentMaximumPrinciple_holds : LaurentMaximumPrinciple := by
  intro n κ S _ h
  obtain ⟨x, hx, hinj⟩ := DeepSetMaximumPrinciple.exists_inj S
  let χ := DeepSetMaximumPrinciple.chi x
  have hb : bar (e1 n) = ∑ r, laurentMonomial₃ (-er r) := by simp [e1, map_sum]
  obtain ⟨c, hc⟩ := DeepSetMaximumPrinciple.eventually_const_of_biharmonic (fun M => χ (κ M)) (S.image χ) (fun r => (x r : ℝ))
    (fun r => (((x r)⁻¹ : ℝˣ) : ℝ)) hx
    (fun r => by rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 (hx r)) (h.mono fun M hM => by
      obtain ⟨h1, h2, h3⟩ := hM
      refine ⟨Finset.mem_image_of_mem _ h1, ?_, ?_⟩
      · have := congrArg χ h2
        simpa only [χ, map_mul, map_sum, e1, DeepSetMaximumPrinciple.evalRealUnits_variable] using this
      · have := congrArg χ h3
        rw [hb] at this
        simpa only [χ, map_mul, map_sum, DeepSetMaximumPrinciple.evalRealUnits_inv_variable] using this)
  obtain ⟨M, hMc, hMS⟩ := (hc.and h).exists
  exact ⟨κ M, (hc.and h).mono fun M' hM' => hinj hM'.2.1 hMS.1 (hM'.1.trans hMc.symm)⟩

end SchurFunctorLifts

end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepHarmonicRigidity
variable {n : ℕ}

section
variable (F : W n → ℝ) (hn : 0 < n)
  (hF : ∀ᶠ M in deep n, 0 < F M ∧ ∑ r, F (M + er r) = n * F M ∧ ∑ r, F (M - er r) = n * F M)
include hn hF

theorem exists_G (r : Fin n) : ∃ (G : W n → ℝ) (g : ℝ), (∀ w, 0 < G w) ∧
    (∀ w, ∑ q, G (w + er q) = n * G w) ∧ (∀ w, ∑ q, G (w - er q) = n * G w) ∧
    (∀ w, G (w + er r) ≤ g * G w) ∧ G (er r) = g * G 0 ∧
    ∀ δ, 0 < δ → ∀ᶠ M in deep n, F (M + er r) ≤ (g + δ) * F M := by
  set f : W n → W n → ℝ := fun w M => F (M + w) / F M with hf
  set Sg := {c : ℝ | ∀ᶠ M in deep n, F (M + er r) ≤ c * F M}
  have hSne : Sg.Nonempty := by
    obtain ⟨C, -, h⟩ := ub F hn hF (er r); exact ⟨C, h⟩
  have hSbdd : BddBelow Sg := by
    refine ⟨0, fun c hc => ?_⟩
    obtain ⟨M, h1, h2, h3⟩ :=
      (hc.and (hF.and (deep_shift_ev (er r) (hF.mono fun M h => h.1)))).exists
    by_contra hneg
    rw [not_le] at hneg
    nlinarith [mul_neg_of_neg_of_pos hneg h2.1]
  have hmono : ∀ c c', c ∈ Sg → c ≤ c' → c' ∈ Sg := fun c c' hc hcc =>
    (hc.and hF).mono fun M hM => hM.1.trans (mul_le_mul_of_nonneg_right hcc hM.2.1.le)
  set g := sInf Sg
  have hev : ∀ δ, 0 < δ → ∀ᶠ M in deep n, F (M + er r) ≤ (g + δ) * F M := by
    intro δ hδ
    obtain ⟨c, hc, hlt⟩ := exists_lt_of_csInf_lt hSne (by linarith : sInf Sg < g + δ)
    exact hmono c _ hc hlt.le
  have hfr : ∀ δ, 0 < δ → ∃ᶠ M in deep n, (g - δ) * F M < F (M + er r) := by
    intro δ hδ
    by_contra h
    rw [not_frequently] at h
    have hm : g - δ ∈ Sg := h.mono fun M hM => le_of_not_gt hM
    have := csInf_le hSbdd hm
    linarith
  have hcl : MapClusterPt g (deep n) (f (er r)) := by
    refine mapClusterPt_iff_frequently.2 fun s hs => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ((hfr δ hδ).and_eventually ((hev (δ / 2) (by positivity)).and hF)).mono fun M hM => ?_
    apply hball
    have hFM := hM.2.2.1
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have h1 : g - δ < f (er r) M := by rw [hf]; dsimp only; rw [lt_div_iff₀ hFM]; exact hM.1
    have h2 : f (er r) M ≤ g + δ / 2 := by rw [hf]; dsimp only; rw [div_le_iff₀ hFM]; exact hM.2.1
    constructor <;> linarith
  obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hlim : ∀ w, ∃ x, 0 < x ∧ Tendsto (f w) U (𝓝 x) := by
    intro w
    obtain ⟨c, C, hc, h⟩ := bd F hn hF w
    have hU' : ∀ᶠ M in (U : Filter (W n)), f w M ∈ Icc c C := hU h
    obtain ⟨x, hx, hxl⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (f w))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hU')
    exact ⟨x, hc.trans_le hx.1, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hxl⟩
  choose G hGpos hG using hlim
  have hG0 : G 0 = 1 := by
    refine tendsto_nhds_unique (hG 0) (tendsto_const_nhds.congr' ?_)
    exact hU (hF.mono fun M hM => by rw [hf]; dsimp only; rw [add_zero, div_self hM.1.ne'])
  refine ⟨G, g, hGpos, fun w => ?_, fun w => ?_, fun w => ?_, ?_, hev⟩
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun q _ => hG (w + er q))
      (((hG w).const_mul (n : ℝ)).congr' ?_)
    refine hU (((deep_shift_ev w hF).and hF).mono fun M hM => ?_)
    rw [hf]; dsimp only
    rw [← Finset.sum_div]
    simp_rw [← add_assoc]
    rw [hM.1.2.1]; ring
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun q _ => hG (w - er q))
      (((hG w).const_mul (n : ℝ)).congr' ?_)
    refine hU (((deep_shift_ev w hF).and hF).mono fun M hM => ?_)
    rw [hf]; dsimp only
    rw [← Finset.sum_div]
    simp_rw [← add_sub_assoc]
    rw [hM.1.2.2]; ring
  · have hd : ∀ δ, 0 < δ → G (w + er r) ≤ (g + δ) * G w := by
      intro δ hδ
      refine le_of_tendsto_of_tendsto (hG (w + er r)) ((hG w).const_mul (g + δ)) ?_
      refine hU (((deep_shift_ev w (hev δ hδ)).and hF).mono fun M hM => ?_)
      rw [hf]; dsimp only
      rw [← add_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hM.1 hM.2.1.le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hd (ε / G w) (div_pos hε (hGpos w))
    rw [add_mul, div_mul_cancel₀ _ (hGpos w).ne'] at this
    exact this
  · rw [hG0, mul_one]
    exact tendsto_nhds_unique (hG (er r)) hUt

end
end DeepHarmonicRigidity
end SchurFunctorLifts
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepHarmonicRigidity
variable {n : ℕ}

theorem rigid (hn : 0 < n) (r : Fin n) (G : W n → ℝ) (g : ℝ) (hGpos : ∀ w, 0 < G w)
    (hA : ∀ w, ∑ q, G (w + er q) = n * G w) (hB : ∀ w, ∑ q, G (w - er q) = n * G w)
    (hle : ∀ w, G (w + er r) ≤ g * G w) (heq : G (er r) = g * G 0) : g ≤ 1 := by
  set D : W n → ℝ := fun w => g * G w - G (w + er r) with hD
  have hD0 : ∀ w, 0 ≤ D w := fun w => by simp only [hD]; linarith [hle w]
  have hDA : ∀ w, ∑ q, D (w + er q) = n * D w := by
    intro w
    simp only [hD]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hA]
    simp_rw [add_right_comm w _ (er r)]
    rw [hA]; ring
  have hDB : ∀ w, ∑ q, D (w - er q) = n * D w := by
    intro w
    simp only [hD]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hB]
    simp_rw [sub_add_eq_add_sub]
    rw [hB]; ring
  have hz : ∀ u, D u = 0 → ∀ q, D (u + er q) = 0 ∧ D (u - er q) = 0 := by
    intro u hu q
    have h1 : ∑ q, D (u + er q) = 0 := by rw [hDA, hu, mul_zero]
    have h2 : ∑ q, D (u - er q) = 0 := by rw [hDB, hu, mul_zero]
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hD0 _).1 h1 q (Finset.mem_univ _),
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hD0 _).1 h2 q (Finset.mem_univ _)⟩
  have hall := all_of (fun w => ∀ u, D u = 0 → D (u + w) = 0) (fun u hu => by rwa [add_zero])
    (fun v w hv hw u hu => by rw [← add_assoc]; exact hw _ (hv u hu))
    (fun q => ⟨fun u hu => (hz u hu q).1,
      fun u hu => by rw [← sub_eq_add_neg]; exact (hz u hu q).2⟩)
  have hD00 : D 0 = 0 := by simp only [hD]; rw [zero_add, heq]; ring
  have hexp : ∀ w, G (w + er r) = g * G w := fun w => by
    have := hall w 0 hD00
    simp only [hD, zero_add] at this
    linarith
  have hg : 0 < g := by
    by_contra h
    rw [not_lt] at h
    nlinarith [hGpos 0, hGpos (er r)]
  have hexp' : ∀ w, G (w - er r) = G w / g := fun w => by
    have := hexp (w - er r)
    rw [sub_add_cancel] at this
    rw [eq_div_iff hg.ne']
    linarith
  have hab := ab_ge (Finset.univ.erase r) G hGpos (n - g) (n - 1 / g)
    (fun w => by rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hA, hexp]; ring)
    (fun w => by rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hB, hexp']; ring)
  have hc : ((Finset.univ.erase r).card : ℝ) = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc] at hab
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : g * ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - g) * (n * g - 1) := by
    calc g * ((n : ℝ) - 1) ^ 2 ≤ g * (((n : ℝ) - g) * ((n : ℝ) - 1 / g)) :=
          mul_le_mul_of_nonneg_left hab hg.le
      _ = ((n : ℝ) - g) * ((n : ℝ) * g - g * (1 / g)) := by ring
      _ = _ := by rw [mul_one_div_cancel hg.ne']
  have h3 : (n : ℝ) * (g - 1) ^ 2 ≤ 0 := by nlinarith [h2]
  have h4 : (g - 1) ^ 2 ≤ 0 := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos hn' h]
  have h5 : (g - 1) ^ 2 = 0 := le_antisymm h4 (sq_nonneg _)
  have h6 : g - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h5
  linarith

end DeepHarmonicRigidity

theorem positiveHarmonicRigidity_holds : PositiveHarmonicRigidity := by
  intro n F hn hF ε hε r
  obtain ⟨G, g, hGpos, hA, hB, hle, heq, hev⟩ := DeepHarmonicRigidity.exists_G F hn hF r
  have hg := DeepHarmonicRigidity.rigid hn r G g hGpos hA hB hle heq
  exact ((hev ε hε).and hF).mono fun M hM =>
    hM.1.trans (mul_le_mul_of_nonneg_right (by linarith) hM.2.1.le)

end SchurFunctorLifts

end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R]

def L (b : Module.Basis B ℤ R) (v : W n → B) (M : W n) (f : IntLaurentPolynomialRing n) : R :=
  f.coeff.sum fun w c => c • b (v (M + w))

variable (b : Module.Basis B ℤ R) (v : W n → B)

theorem L_zero (M : W n) : L b v M 0 = 0 := by simp [L]

theorem L_add (M : W n) (f g : IntLaurentPolynomialRing n) : L b v M (f + g) = L b v M f + L b v M g := by
  unfold L
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul])

theorem shiftedBasisMap_smul_monomial (M w : W n) (c : ℤ) : L b v M (c • laurentMonomial₃ w) = c • b (v (M + w)) := by
  unfold L
  rw [AddMonoidAlgebra.coeff_smul]
  simp [laurentMonomial₃, Finsupp.sum_single_index]

theorem weightFunctional_laurentMonomial (M w : W n) : L b v M (laurentMonomial₃ w) = b (v (M + w)) := by
  simpa using shiftedBasisMap_smul_monomial b v M w 1

theorem L_sum {ι : Type*} (s : Finset ι) (M : W n) (f : ι → IntLaurentPolynomialRing n) :
    L b v M (∑ i ∈ s, f i) = ∑ i ∈ s, L b v M (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [L_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, L_add, ih]

theorem weightFunctional_laurentMonomial_mul (M a : W n) (f : IntLaurentPolynomialRing n) : L b v M (laurentMonomial₃ a * f) = L b v (M + a) f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd f g hf hg => simp only [mul_add, L_add, hf, hg]
  | hm w c =>
    rw [mul_smul_comm, ← laurentMonomial_add, shiftedBasisMap_smul_monomial, shiftedBasisMap_smul_monomial, add_assoc]

theorem L_neg (M : W n) (f : IntLaurentPolynomialRing n) : L b v M (-f) = - L b v M f := by
  have := L_add b v M f (-f)
  rw [add_neg_cancel, L_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem L_sub (M : W n) (f g : IntLaurentPolynomialRing n) : L b v M (f - g) = L b v M f - L b v M g := by
  rw [sub_eq_add_neg, L_add, L_neg, sub_eq_add_neg]

theorem L_smul (M : W n) (c : ℤ) (f : IntLaurentPolynomialRing n) : L b v M (c • f) = c • L b v M f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd f g hf hg => simp only [smul_add, L_add, hf, hg]
  | hm w d => rw [smul_smul, shiftedBasisMap_smul_monomial, shiftedBasisMap_smul_monomial, smul_smul]

theorem repr_L (M : W n) (f : IntLaurentPolynomialRing n) (e : B) :
    b.repr (L b v M f) e = f.coeff.sum fun w c => if v (M + w) = e then c else 0 := by
  unfold L Finsupp.sum
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul, b.repr_self]
  simp [Finsupp.single_apply]

variable {b v}

structure Good (v : W n → B) (Dp : Set (W n)) : Prop where
  mem : ∀ᶠ M in deep n, M ∈ Dp
  inj : Set.InjOn v Dp

theorem Good.near {Dp : Set (W n)} (h : Good v Dp) (T : Finset (W n)) :
    ∀ᶠ M in deep n, ∀ u ∈ T, M + u ∈ Dp :=
  (Filter.eventually_all_finset T).2 fun u _ => deep_shift_ev u h.mem

theorem repr_L_of {Dp : Set (W n)} (h : Good v Dp) {M : W n} {f : IntLaurentPolynomialRing n} {w : W n}
    (hM : ∀ u ∈ insert w f.coeff.support, M + u ∈ Dp) : b.repr (L b v M f) (v (M + w)) = f.coeff w := by
  rw [repr_L, Finsupp.sum]
  have key : ∀ u ∈ f.coeff.support, (if v (M + u) = v (M + w) then f.coeff u else 0) =
      if u = w then f.coeff u else 0 := by
    intro u hu
    have : v (M + u) = v (M + w) ↔ u = w := ⟨fun e => add_left_cancel (h.inj
      (hM u (Finset.mem_insert_of_mem hu)) (hM w (Finset.mem_insert_self _ _)) e), fun e => by rw [e]⟩
    simp only [this]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with hw
  · rfl
  · exact (by simpa using hw : f.coeff w = 0).symm

theorem repr_L_ev {Dp : Set (W n)} (h : Good v Dp) (f : IntLaurentPolynomialRing n) (w : W n) :
    ∀ᶠ M in deep n, b.repr (L b v M f) (v (M + w)) = f.coeff w :=
  (h.near (insert w f.coeff.support)).mono fun _ hM => repr_L_of h hM

theorem repr_L_out {M : W n} {f : IntLaurentPolynomialRing n} {e : B} (he : ∀ w ∈ f.coeff.support, v (M + w) ≠ e) :
    b.repr (L b v M f) e = 0 := by
  rw [repr_L, Finsupp.sum]
  exact Finset.sum_eq_zero fun w hw => if_neg (he w hw)

def Rep (b : Module.Basis B ℤ R) (v : W n → B) (x : R) (f : IntLaurentPolynomialRing n) : Prop :=
  ∀ᶠ M in deep n, x * b (v M) = L b v M f

theorem Rep.mulL {x : R} {f : IntLaurentPolynomialRing n} (h : Rep b v x f) (g : IntLaurentPolynomialRing n) :
    ∀ᶠ M in deep n, x * L b v M g = L b v M (f * g) := by
  induction g using IntLaurentPolynomialRing.ind with
  | h0 => simp [L_zero]
  | hadd g g' h1 h2 =>
    filter_upwards [h1, h2] with M a1 a2
    rw [L_add, mul_add, a1, a2, mul_add, L_add]
  | hm w c =>
    filter_upwards [deep_shift_ev w h] with M hM
    rw [shiftedBasisMap_smul_monomial, mul_smul_comm, hM, mul_smul_comm, mul_comm f, L_smul, weightFunctional_laurentMonomial_mul]

theorem Rep.add {x y : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v y g) : Rep b v (x + y) (f + g) := by
  filter_upwards [h, h'] with M a1 a2
  rw [add_mul, a1, a2, L_add]

theorem Rep.mul {x y : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v y g) : Rep b v (x * y) (f * g) := by
  filter_upwards [h', h.mulL g] with M a1 a2
  rw [mul_assoc, a1, a2]

theorem rep_one : Rep b v (1 : R) (1 : IntLaurentPolynomialRing n) := Eventually.of_forall fun M => by
  rw [one_mul, ← laurentMonomial_zero₄, weightFunctional_laurentMonomial, add_zero]

theorem rep_zero : Rep b v (0 : R) (0 : IntLaurentPolynomialRing n) := Eventually.of_forall fun M => by
  rw [zero_mul, L_zero]

theorem Rep.eq {Dp : Set (W n)} (hg : Good v Dp) {x : R} {f g : IntLaurentPolynomialRing n} (h : Rep b v x f) (h' : Rep b v x g) :
    f = g := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  obtain ⟨M, h1, h2, h3, h4⟩ := (h.and (h'.and ((repr_L_ev (b := b) hg f w).and (repr_L_ev (b := b) hg g w)))).exists
  rw [← h3, ← h4, ← h1, ← h2]

theorem exists_k {Dp : Set (W n)} (hg : Good v Dp) (hex : ∀ x : R, ∃ f : IntLaurentPolynomialRing n, Rep b v x f) :
    ∃ k : R →+* IntLaurentPolynomialRing n, ∀ x, Rep b v x (k x) := by
  choose k hk using hex
  exact ⟨{ toFun := k
           map_one' := (hk 1).eq hg rep_one
           map_zero' := (hk 0).eq hg rep_zero
           map_mul' := fun x y => (hk _).eq hg ((hk x).mul (hk y))
           map_add' := fun x y => (hk _).eq hg ((hk x).add (hk y)) }, hk⟩

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R] {b : Module.Basis B ℤ R} {v : W n → B}

def Sup (S : Finset (W n)) (g : IntLaurentPolynomialRing n) : Prop := ∀ w, w ∉ S → g.coeff w = 0

theorem coeff_sum_smul_monomial (S : Finset (W n)) (c : W n → ℤ) (u : W n) :
    (∑ w ∈ S, c w • laurentMonomial₃ w).coeff u = if u ∈ S then c u else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial]
    by_cases h1 : u = a
    · subst h1; simp [ha]
    · have : a ≠ u := fun e => h1 e.symm
      simp [h1, this]

theorem Sup.eq_sum {S : Finset (W n)} {g : IntLaurentPolynomialRing n} (h : Sup S g) : g = ∑ w ∈ S, g.coeff w • laurentMonomial₃ w := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun u => ?_)
  rw [coeff_sum_smul_monomial]
  split_ifs with hu
  · rfl
  · exact h u hu

theorem Sup.sub {S : Finset (W n)} {f g : IntLaurentPolynomialRing n} (hf : Sup S f) (hg : Sup S g) : Sup S (f - g) := by
  intro w hw
  have h1 := hf w hw
  have h2 := hg w hw
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h1, h2]
  simp

theorem Rep.eventually_mul_shiftedBasisMap {p : R} {e : IntLaurentPolynomialRing n} (h : Rep b v p e) (S : Finset (W n)) :
    ∀ᶠ M in deep n, ∀ g, Sup S g → p * L b v M g = L b v M (e * g) := by
  filter_upwards [(Filter.eventually_all_finset S).2 fun u _ => deep_shift_ev u h] with M hM g hg
  obtain ⟨c, rfl⟩ : ∃ c : W n → ℤ, g = ∑ w ∈ S, c w • laurentMonomial₃ w := ⟨_, hg.eq_sum⟩
  rw [L_sum, Finset.mul_sum, Finset.mul_sum, L_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [L_smul, weightFunctional_laurentMonomial, mul_smul_comm, mul_smul_comm, hM u hu, L_smul, mul_comm e, weightFunctional_laurentMonomial_mul]

theorem L_inj {Dp : Set (W n)} (h : Good v Dp) (T : Finset (W n)) :
    ∀ᶠ M in deep n, ∀ g, Sup T g → L b v M g = 0 → g = 0 := by
  filter_upwards [h.near T] with M hM g hg h0
  refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  by_cases hw : w ∈ T
  · have hs : ∀ u ∈ insert w g.coeff.support, M + u ∈ Dp := by
      intro u hu
      refine hM u ?_
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hw
      · by_contra hc
        exact (Finsupp.mem_support_iff.1 hu) (hg u hc)
    have := repr_L_of (b := b) h hs
    rw [h0] at this
    simpa using this.symm
  · simpa using hg w hw

theorem Sup.sup_sum_monomial_mul {S : Finset (W n)} (d : Fin n → W n) (h : Fin n → IntLaurentPolynomialRing n) (hh : ∀ r, Sup S (h r)) :
    Sup ((Finset.univ ×ˢ S).image fun q : Fin n × W n => d q.1 + q.2) (∑ r, laurentMonomial₃ (d r) * h r) := by
  intro w hw
  have : ∀ T : Finset (Fin n), (∑ r ∈ T, laurentMonomial₃ (d r) * h r).coeff w = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, add_zero, coeff_laurentMonomial_mul]
      refine hh a _ fun hc => hw ?_
      exact Finset.mem_image.2 ⟨(a, w - d a), by simp [hc], by simp⟩
  exact this _

theorem step {Dp : Set (W n)} (hg : Good v Dp) {p x : R} (d : Fin n → W n)
    (hp : ∀ᶠ M in deep n, p * b (v M) = ∑ r, b (v (M + d r))) (S : Finset (W n)) (κ : W n → IntLaurentPolynomialRing n)
    (hS : ∀ M, Sup S (κ M)) (hx : ∀ᶠ M in deep n, x * b (v M) = L b v M (κ M)) :
    ∀ᶠ M in deep n, (∑ r, laurentMonomial₃ (d r)) * κ M = ∑ r, laurentMonomial₃ (d r) * κ (M + d r) := by
  have hr : Rep b v p (∑ r, laurentMonomial₃ (d r)) := hp.mono fun M hM => by
    rw [hM, L_sum]; simp only [weightFunctional_laurentMonomial]
  filter_upwards [hp, hx, hr.eventually_mul_shiftedBasisMap S, L_inj (b := b) hg _,
    eventually_all.2 fun r => deep_shift_ev (d r) hx] with M h1 h2 h3 h4 h5
  have he : L b v M ((∑ r, laurentMonomial₃ (d r)) * κ M) = L b v M (∑ r, laurentMonomial₃ (d r) * κ (M + d r)) := by
    rw [← h3 _ (hS M), ← h2, L_sum]
    simp only [weightFunctional_laurentMonomial_mul, ← h5]
    rw [← Finset.mul_sum, ← h1]
    ring
  have hgeq : ∑ r, laurentMonomial₃ (d r) * (κ M - κ (M + d r)) =
      (∑ r, laurentMonomial₃ (d r)) * κ M - ∑ r, laurentMonomial₃ (d r) * κ (M + d r) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have := h4 (∑ r, laurentMonomial₃ (d r) * (κ M - κ (M + d r))) (Sup.sup_sum_monomial_mul d _ fun r => Sup.sub (hS _) (hS _)) (by
    rw [hgeq, L_sub, he, sub_self])
  rw [hgeq] at this
  exact sub_eq_zero.1 this

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R] {b : Module.Basis B ℤ R} {v : W n → B}

def Pos (b : Module.Basis B ℤ R) (y : R) : Prop := ∀ e, 0 ≤ b.repr y e

theorem expand (b : Module.Basis B ℤ R) (y : R) : y = ∑ a ∈ (b.repr y).support, b.repr y a • b a := by
  conv_lhs => rw [← b.linearCombination_repr y]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

theorem Pos.sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℤ) (y : ι → R) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hy : ∀ i ∈ s, Pos b (y i)) : Pos b (∑ i ∈ s, c i • y i) := by
  intro e
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [map_zsmul, Finsupp.smul_apply]
  simpa using mul_nonneg (hc i hi) (hy i hi e)

theorem pos_b (a : B) : Pos b (b a) := fun e => by
  rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp

theorem Pos.mul (hb : ∀ a c e, 0 ≤ b.repr (b a * b c) e) {y z : R} (hy : Pos b y) (hz : Pos b z) :
    Pos b (y * z) := by
  have h1 : ∀ c, Pos b (y * b c) := fun c => by
    have : y * b c = ∑ a ∈ (b.repr y).support, b.repr y a • (b a * b c) := by
      conv_lhs => rw [expand b y]
      rw [Finset.sum_mul]; simp only [smul_mul_assoc]
    rw [this]
    exact Pos.sum_smul _ _ _ (fun a _ => hy a) fun a _ e => hb a c e
  have : y * z = ∑ c ∈ (b.repr z).support, b.repr z c • (y * b c) := by
    conv_lhs => rw [expand b z]
    rw [Finset.mul_sum]; simp only [mul_smul_comm]
  rw [this]
  exact Pos.sum_smul _ _ _ (fun a _ => hz a) fun c _ => h1 c

theorem Pos.pow (hb : ∀ a c e, 0 ≤ b.repr (b a * b c) e) {o : B} (ho : b o = 1) {y : R} (hy : Pos b y)
    (i : ℕ) : Pos b (y ^ i) := by
  induction i with
  | zero => rw [pow_zero, ← ho]; exact pos_b o
  | succ i ih => rw [pow_succ]; exact ih.mul hb hy

theorem dom (hb : ∀ a c e, 0 ≤ b.repr (b a * b c) e) {X : R} {ρ : B} (hX : Pos b X)
    (h1 : 0 < b.repr X ρ) (a : B) (e : B) : b.repr (b ρ * b a) e ≤ b.repr (X * b a) e := by
  have hr : Pos b (X - b ρ) := by
    intro e
    rw [map_sub, Finsupp.sub_apply, b.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using hX e
  have := hr.mul hb (pos_b a) e
  rw [sub_mul, map_sub, Finsupp.sub_apply] at this
  omega

theorem Sup.support {S : Finset (W n)} {g : IntLaurentPolynomialRing n} (h : Sup S g) : g.coeff.support ⊆ S := fun u hu => by
  by_contra hc
  exact (Finsupp.mem_support_iff.1 hu) (h u hc)

theorem bar_e1 : bar (e1 n) = ∑ r, laurentMonomial₃ (-er r) := by
  simp [e1, map_sum]

theorem rep_of_dom (hk : LaurentMaximumPrinciple) (hn : 0 < n) {Dp : Set (W n)} (hg : Good v Dp) {p p' x X : R} {E : IntLaurentPolynomialRing n}
    (hp : ∀ᶠ M in deep n, p * b (v M) = ∑ r, b (v (M + er r)))
    (hp' : ∀ᶠ M in deep n, p' * b (v M) = ∑ r, b (v (M - er r)))
    (hX : Rep b v X E) (h0 : ∀ a e, 0 ≤ b.repr (x * b a) e)
    (h1 : ∀ a e, b.repr (x * b a) e ≤ b.repr (X * b a) e) : ∃ f, Rep b v x f := by
  let S := E.coeff.support
  let κ : W n → IntLaurentPolynomialRing n := fun M => ∑ w ∈ S, b.repr (x * b (v M)) (v (M + w)) • laurentMonomial₃ w
  have hc : ∀ M u, (κ M).coeff u = if u ∈ S then b.repr (x * b (v M)) (v (M + u)) else 0 :=
    fun M u => coeff_sum_smul_monomial S _ u
  have hS : ∀ M, Sup S (κ M) := fun M u hu => by rw [hc, if_neg hu]
  have hnear := hg.near S
  have hin : ∀ M, (∀ u ∈ S, M + u ∈ Dp) → ∀ w ∈ S, ∀ {g : IntLaurentPolynomialRing n}, Sup S g →
      ∀ u ∈ insert w g.coeff.support, M + u ∈ Dp := fun M hM w hw g hgS u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hM _ hw
    · exact hM _ (hgS.support hu)
  have hES : Sup S E := fun u hu => by simpa [S] using hu
  have hx : ∀ᶠ M in deep n, x * b (v M) = L b v M (κ M) := by
    filter_upwards [hnear, hX] with M hM hXM
    refine b.repr.injective (Finsupp.ext fun e => ?_)
    by_cases he : ∃ w ∈ S, v (M + w) = e
    · obtain ⟨w, hw, rfl⟩ := he
      rw [repr_L_of hg (hin M hM w hw (hS M)), hc, if_pos hw]
    · have hz : b.repr (L b v M E) e = 0 := repr_L_out fun w hw h => he ⟨w, hw, h⟩
      have hz' : b.repr (L b v M (κ M)) e = 0 :=
        repr_L_out fun w hw h => he ⟨w, (hS M).support hw, h⟩
      rw [hz']
      have a0 := h0 (v M) e
      have a1 := h1 (v M) e
      rw [hXM, hz] at a1
      omega
  let A : Set (IntLaurentPolynomialRing n) := {f | Sup S f ∧ ∀ w, 0 ≤ f.coeff w ∧ f.coeff w ≤ E.coeff w}
  have hA : A.Finite := by
    refine Set.Finite.of_finite_image (f := fun f : IntLaurentPolynomialRing n => fun w : S => f.coeff w) ?_ ?_
    · refine (Set.Finite.pi' (t := fun w : S => Set.Icc 0 (E.coeff w)) fun _ => Set.finite_Icc _ _).subset ?_
      rintro _ ⟨f, hf, rfl⟩ w
      exact hf.2 w
    · intro f hf g hg' h
      refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
      by_cases hw : w ∈ S
      · exact congrFun h ⟨w, hw⟩
      · rw [hf.1 w hw, hg'.1 w hw]
  have hmem : ∀ᶠ M in deep n, κ M ∈ hA.toFinset := by
    filter_upwards [hnear, hX] with M hM hXM
    rw [Set.Finite.mem_toFinset]
    refine ⟨hS M, fun w => ?_⟩
    rw [hc]
    split_ifs with hw
    · refine ⟨h0 _ _, ?_⟩
      have a1 := h1 (v M) (v (M + w))
      rw [hXM, repr_L_of hg (hin M hM w hw hES)] at a1
      exact a1
    · rw [hES w hw]; simp
  have r1 := step hg er hp S κ hS hx
  have r2 := step hg (fun r => -er r) (hp'.mono fun M hM => by simpa [sub_eq_add_neg] using hM) S κ hS hx
  obtain ⟨c, hc'⟩ := hk n κ hA.toFinset hn (by
    filter_upwards [hmem, r1, r2] with M a1 a2 a3
    refine ⟨a1, a2, ?_⟩
    rw [bar_e1]
    simpa [sub_eq_add_neg] using a3)
  exact ⟨c, by filter_upwards [hx, hc'] with M a1 a2; rw [a1, a2]⟩

theorem Rep.zsmul {x : R} {f : IntLaurentPolynomialRing n} (h : Rep b v x f) (c : ℤ) : Rep b v (c • x) (c • f) := by
  filter_upwards [h] with M a
  rw [smul_mul_assoc, a, L_smul]

theorem Rep.pow {x : R} {f : IntLaurentPolynomialRing n} (h : Rep b v x f) (i : ℕ) : Rep b v (x ^ i) (f ^ i) := by
  induction i with
  | zero => simpa using rep_one
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem good_of {Q : W n → IntLaurentPolynomialRing n} (h : ∀ᶠ M in deep n, Lead (Q M) M) (hQ : ∀ M M', v M = v M' → Q M = Q M') :
    Good v {M | Lead (Q M) M} := ⟨h, fun M hM M' hM' e => by
  have h1 := ((lead_iff _ _).1 hM).1
  have h2 := ((lead_iff _ _).1 hM').1
  rw [hQ M M' e, h2] at h1
  exact toLex.injective h1.symm⟩

theorem rep_all (hd : BasedRingDualityBasics) (hk : LaurentMaximumPrinciple) (hn : 0 < n) (D : Dat R B) {φ : R →+* IntLaurentPolynomialRing n} {v : W n → B}
    (hL : D.toBased.IsLatticeLabelling D.π φ v) {Dp : Set (W n)} (hg : Good v Dp) :
    Rep D.b v D.π (e1 n) ∧ Rep D.b v (D.θ D.π) (bar (e1 n)) ∧ ∀ x, ∃ f, Rep D.b v x f := by
  obtain ⟨-, hθp, -, -, -, -, -, hdown⟩ := hd R B D
  have hp : ∀ᶠ M in deep n, D.π * D.b (v M) = ∑ r, D.b (v (M + er r)) := hL.mono fun M h => h.2
  have hp' := hdown n φ v hL
  have r1 : Rep D.b v D.π (e1 n) := hp.mono fun M hM => by
    rw [hM, e1, L_sum]; simp only [weightFunctional_laurentMonomial]
  have r2 : Rep D.b v (D.θ D.π) (bar (e1 n)) := hp'.mono fun M hM => by
    rw [hM, bar_e1, L_sum]; simp only [weightFunctional_laurentMonomial, sub_eq_add_neg]
  refine ⟨r1, r2, ?_⟩
  have hb : ∀ ρ, ∃ f, Rep D.b v (D.b ρ) f := fun ρ => by
    obtain ⟨i, j, hij⟩ := D.gen ρ
    have hX : Pos D.b (D.π ^ i * D.θ D.π ^ j) :=
      (Pos.pow D.pos D.bo D.πp i).mul D.pos (Pos.pow D.pos D.bo hθp j)
    exact rep_of_dom hk hn hg hp hp' ((r1.pow i).mul (r2.pow j)) (fun a e => D.pos _ _ _)
      fun a e => dom D.pos hX hij a e
  intro x
  have : ∀ s : Finset B, ∃ f, Rep D.b v (∑ a ∈ s, D.b.repr x a • D.b a) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using rep_zero⟩
    | insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨g, hg'⟩ := hb a
      rw [Finset.sum_insert ha]
      exact ⟨_, (hg'.zsmul _).add hf⟩
  obtain ⟨f, hf⟩ := this (D.b.repr x).support
  rw [← expand] at hf
  exact ⟨f, hf⟩

end TopCoefficientRelation
end SchurFunctorLifts
end
end
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open LexLeadingExponent
namespace TopCoefficientRelation
variable {n : ℕ} {R B : Type} [CommRing R] {b : Module.Basis B ℤ R} {v : W n → B}

theorem coeff_fin {ι : Type*} (s : Finset ι) (g : ι → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ s, g i).coeff w = ∑ i ∈ s, (g i).coeff w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem coeff_psi (ψ : R →+* IntLaurentPolynomialRing n) (M : W n) (f : IntLaurentPolynomialRing n) (w : W n) :
    (ψ (L b v M f)).coeff w = ∑ u ∈ f.coeff.support, f.coeff u * (ψ (b (v (M + u)))).coeff w := by
  unfold L Finsupp.sum
  rw [map_sum, coeff_fin]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem top_L (ψ : R →+* IntLaurentPolynomialRing n) {M : W n} {f : IntLaurentPolynomialRing n} (hf : f ≠ 0)
    (hM : ∀ u ∈ f.coeff.support, Lead (ψ (b (v (M + u)))) (M + u)) :
    (ψ (L b v M f)).coeff (M + ofLex (ld f)) = lc f ∧
      ∀ w, (ψ (L b v M f)).coeff w ≠ 0 → toLex w ≤ toLex (M + ofLex (ld f)) := by
  have hmono : ∀ u ∈ f.coeff.support, toLex (M + u) ≤ toLex (M + ofLex (ld f)) := fun u hu => by
    have h := le_leadingExp_of_coeff_ne_zero (Finsupp.mem_support_iff.1 hu)
    rw [toLex_add, toLex_add, toLex_ofLex]
    exact add_le_add le_rfl h
  constructor
  · rw [coeff_psi, lc_eq hf, Finset.sum_eq_single (ofLex (ld f))]
    · rw [(hM _ (Finsupp.mem_support_iff.2 (coeff_leadingExp_ne_zero hf))).1, mul_one]
    · intro u hu hne
      by_contra hc
      have h1 := (hM u hu).2 _ (right_ne_zero_of_mul hc)
      rw [toLex_add, toLex_add] at h1
      have h2 : toLex (ofLex (ld f)) ≤ toLex u := le_of_add_le_add_left h1
      have h3 := le_leadingExp_of_coeff_ne_zero (Finsupp.mem_support_iff.1 hu)
      exact hne (toLex.injective (le_antisymm h3 h2))
    · intro h
      exact absurd (Finsupp.mem_support_iff.2 (coeff_leadingExp_ne_zero hf)) h
  · intro w hw
    rw [coeff_psi] at hw
    obtain ⟨u, hu, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact ((hM u hu).2 w (right_ne_zero_of_mul h)).trans (hmono u hu)

theorem leadingExponent_eq_of_max {g : IntLaurentPolynomialRing n} {a : W n} (h0 : g.coeff a ≠ 0) (h : ∀ w, g.coeff w ≠ 0 → toLex w ≤ toLex a) :
    g ≠ 0 ∧ ld g = toLex a ∧ lc g = g.coeff a := by
  have hg : g ≠ 0 := by rintro rfl; simp at h0
  have e : ld g = toLex a := le_antisymm (h _ (coeff_leadingExp_ne_zero hg)) (le_leadingExp_of_coeff_ne_zero h0)
  refine ⟨hg, e, ?_⟩
  rw [lc_eq hg, e, ofLex_toLex]

theorem top_rel (φ : R →+* IntLaurentPolynomialRing n) {Dp : Set (W n)} (hg : Good v Dp)
    (hDp : ∀ M ∈ Dp, Lead (φ (b (v M))) M) {x : R} {f : IntLaurentPolynomialRing n} (hx : Rep b v x f) (hf : f ≠ 0) :
    φ x ≠ 0 ∧ ld (φ x) = ld f ∧ lc (φ x) = lc f := by
  obtain ⟨M, h1, h2, h3⟩ := (hx.and (hg.mem.and (hg.near f.coeff.support))).exists
  have hl := hDp M h2
  obtain ⟨t1, t2⟩ := top_L (b := b) (v := v) φ hf fun u hu => hDp _ (h3 u hu)
  obtain ⟨g0, g1, g2⟩ := leadingExponent_eq_of_max (by rw [t1]; exact lc_ne_zero hf) t2
  rw [← h1, map_mul] at g0 g1 g2 t1
  have hx0 : φ x ≠ 0 := left_ne_zero_of_mul g0
  have hv0 : φ (b (v M)) ≠ 0 := right_ne_zero_of_mul g0
  obtain ⟨l1, l2⟩ := (lead_iff _ _).1 hl
  refine ⟨hx0, ?_, ?_⟩
  · rw [leadingExp_mul hx0 hv0, l1, toLex_add, toLex_ofLex, add_comm] at g1
    exact add_left_cancel g1
  · rw [lc_mul, l2, mul_one, t1] at g2
    exact g2

end TopCoefficientRelation

theorem gPre (hd : BasedRingDualityBasics) (hk : LaurentMaximumPrinciple) : SheetPredatumExists := by
  intro n R B _ D hn φ v hsh hL
  have hn0 : 0 < n := by omega
  have hlead : ∀ᶠ M in deep n, Lead (φ (D.b (v M))) M := hL.mono fun M h => h.1
  have hg := TopCoefficientRelation.good_of (v := v) hlead fun M M' e => by rw [e]
  obtain ⟨r1, r2, hex⟩ := TopCoefficientRelation.rep_all hd hk hn0 D hL hg
  obtain ⟨k, hk'⟩ := TopCoefficientRelation.exists_k hg hex
  obtain ⟨hθθ, -, -, -, -, hrec, -, -⟩ := hd R B D
  have hDp : ∀ M ∈ {M | Lead (φ (D.b (v M))) M}, Lead (φ (D.b (v M))) M := fun M h => h
  have hker : ∀ x, k x = 0 ↔ φ x = 0 := fun x => by
    constructor
    · intro h
      have h1 := hk' x
      rw [h] at h1
      obtain ⟨M, a1, a2⟩ := (h1.and hlead).exists
      rw [TopCoefficientRelation.L_zero] at a1
      have a3 := congrArg φ a1
      rw [map_mul, map_zero] at a3
      have a4 : φ (D.b (v M)) ≠ 0 := by
        intro e; have := a2.1; rw [e] at this; simp at this
      exact (mul_eq_zero.1 a3).resolve_right a4
    · intro h
      by_contra hc
      exact (TopCoefficientRelation.top_rel φ hg hDp (hk' x) hc).1 h
  have hkπ : k D.π = e1 n := (hk' _).eq hg r1
  have hkθ : k (D.θ D.π) = bar (e1 n) := (hk' _).eq hg r2
  have hsheet : D.Sh k := by
    refine ⟨fun a => ⟨fun w => ?_, fun h => (hsh.1 a).2 ((hker _).1 h)⟩, hkπ, hkθ⟩
    obtain ⟨M, a1, a2⟩ := ((hk' (D.b a)).and (TopCoefficientRelation.repr_L_ev (b := D.b) hg (k (D.b a)) w)).exists
    rw [← a2, ← a1]
    exact D.pos _ _ _
  have hstar : ∀ x, k (D.θ x) = bar (k x) := fun x => by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    show (k (D.θ x)).coeff w = (bar (k x)).coeff w
    rw [coeff_bar]
    obtain ⟨M, a1, a2, a3, a4⟩ := ((hk' (D.θ x)).and ((TopCoefficientRelation.repr_L_ev (b := D.b) hg (k (D.θ x)) w).and
      ((deep_shift_ev w (hk' x)).and (deep_shift_ev w (TopCoefficientRelation.repr_L_ev (b := D.b) hg (k x) (-w)))))).exists
    rw [← a2, ← a1, hrec (D.θ x) (v M) (v (M + w)), hθθ, a3, ← a4, add_neg_cancel_right]
  refine ⟨⟨k, v, hsheet, hstar, hk', ?_⟩, rfl, hker⟩
  filter_upwards [hlead] with M hM
  have h0 : k (D.b (v M)) ≠ 0 := fun h => by
    have := hM.1
    rw [(hker _).1 h] at this
    simp at this
  obtain ⟨-, t1, t2⟩ := TopCoefficientRelation.top_rel φ hg hDp (hk' (D.b (v M))) h0
  obtain ⟨l1, l2⟩ := (lead_iff _ _).1 hM
  exact (lead_iff _ _).2 ⟨t1 ▸ l1, t2 ▸ l2⟩

end SchurFunctorLifts
end
end
section
open Filter Cardinal
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LeadingTermTranscendence
variable {n : ℕ}

theorem lead_ne {f : IntLaurentPolynomialRing n} {a : W n} (h : Lead f a) : f ≠ 0 := by
  rintro rfl
  have := h.1
  simp at this

theorem lead_mul {f g : IntLaurentPolynomialRing n} {a b : W n} (hf : Lead f a) (hg : Lead g b) : Lead (f * g) (a + b) := by
  have hf' := (lead_iff _ _).1 hf
  have hg' := (lead_iff _ _).1 hg
  refine (lead_iff _ _).2 ⟨?_, ?_⟩
  · rw [leadingExp_mul (lead_ne hf) (lead_ne hg), hf'.1, hg'.1]
    rfl
  · rw [lc_mul, hf'.2, hg'.2, one_mul]

theorem lead_one : Lead (1 : IntLaurentPolynomialRing n) 0 := by
  have := (lead_iff (laurentMonomial₃ (0 : W n)) 0).2 ⟨leadingExponent_monomial _, leadingCoeff_laurent_monomial _⟩
  simpa using this

theorem lead_pow {f : IntLaurentPolynomialRing n} {a : W n} (h : Lead f a) (k : ℕ) : Lead (f ^ k) (k • a) := by
  induction k with
  | zero => simpa using lead_one
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact lead_mul ih h

theorem lead_prod {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (a : ι → W n)
    (h : ∀ i ∈ s, Lead (f i) (a i)) : Lead (∏ i ∈ s, f i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using lead_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact lead_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def L (M : W n) (d : Fin n →₀ ℕ) : W n := ∑ r, d r • (M + er r)

theorem L_apply (M : W n) (d : Fin n →₀ ℕ) (i : Fin n) :
    L M d i = (∑ r, (d r : ℤ)) * M i + d i := by
  simp [L, Finset.sum_apply, er, Pi.single_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem L_inj {M : W n} (hM : ∑ i, M i + 1 ≠ 0) {d e : Fin n →₀ ℕ} (h : L M d = L M e) : d = e := by
  have h1 : ∀ i, (∑ r, (d r : ℤ)) * M i + d i = (∑ r, (e r : ℤ)) * M i + e i := fun i => by
    rw [← L_apply, ← L_apply, h]
  have h2 : (∑ r, (d r : ℤ)) * (∑ i, M i + 1) = (∑ r, (e r : ℤ)) * (∑ i, M i + 1) := by
    have := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun i _ => h1 i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    linarith
  have h3 := mul_right_cancel₀ hM h2
  ext i
  have := h1 i
  rw [h3] at this
  exact_mod_cast add_left_cancel this

theorem algInd {M : W n} (hM : ∑ i, M i + 1 ≠ 0) (y : Fin n → IntLaurentPolynomialRing n)
    (hy : ∀ r, Lead (y r) (M + er r)) : AlgebraicIndependent ℤ y := by
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra h0
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support (fun d => toLex (L M d))
    (MvPolynomial.support_nonempty.2 h0)
  have hl : ∀ e : Fin n →₀ ℕ, Lead (∏ i, y i ^ e i) (L M e) := fun e =>
    lead_prod _ _ _ fun i _ => lead_pow (hy i) _
  have hc : (MvPolynomial.aeval y p).coeff (L M d) = p.coeff d := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single d]
    · rw [eq_intCast, ← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, (hl d).1]
      simp
    · intro e he hne
      rw [eq_intCast, ← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
      have : (∏ i, y i ^ e i).coeff (L M d) = 0 := by
        by_contra hn
        exact hne (L_inj hM (toLex.injective (le_antisymm (hmax e he) ((hl e).2 _ hn)))) 
      rw [this, smul_zero]
    · exact fun hn => absurd hd hn
  rw [hp] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact (MvPolynomial.mem_support_iff.1 hd) hc.symm

theorem isAlg : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℤ) (IntLaurentPolynomialRing n) := ⟨fun f => by
  obtain ⟨p, k, h⟩ := exists_mul_monomial_eq_polynomial f
  have ha : ((∏ i, MvPolynomial.X i) ^ k : MvPolynomial (Fin n) ℤ) ≠ 0 := fun h0 => by
    have := polyToLaurent_prod_X_pow (n := n) k
    rw [h0, map_zero] at this
    exact laurentMonomial_ne_zero _ this.symm
  refine ⟨Polynomial.C ((∏ i, MvPolynomial.X i) ^ k) * Polynomial.X - Polynomial.C p, fun h0 => ?_, ?_⟩
  · apply ha
    have := congrArg (fun P => Polynomial.coeff P 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero (one_ne_zero : (1 : ℕ) ≠ 0), sub_zero, Polynomial.coeff_zero] at this
    exact this
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, polyToLaurent_prod_X_pow]
    rw [← h, mul_comm, sub_self]⟩

theorem trdeg_le : Algebra.trdeg ℤ (IntLaurentPolynomialRing n) ≤ #(Fin n) := by
  have := isAlg (n := n)
  have : FaithfulSMul (MvPolynomial (Fin n) ℤ) (IntLaurentPolynomialRing n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 polyToLaurent_injective
  have h := trdeg_add_eq (A := IntLaurentPolynomialRing n) ℤ (MvPolynomial (Fin n) ℤ)
  have h0 : Algebra.trdeg (MvPolynomial (Fin n) ℤ) (IntLaurentPolynomialRing n) = 0 := trdeg_eq_zero
  rw [h0, MvPolynomial.trdeg_of_isDomain] at h
  simpa using h.symm.le

end LeadingTermTranscendence

open LeadingTermTranscendence in
theorem gAlg : LaurentAlgebraicOverImage := by
  intro n R _ k h q
  have e1 : ∀ᶠ M in deep n, ∀ r, ∃ x, Lead (k x) (M + er r) :=
    eventually_all.2 fun r => deep_shift_ev (er r) h
  obtain ⟨M, ⟨hx, hge⟩, -⟩ := deep_diff (e1.and (deep_ge 0)) 0
  choose x hx using hx
  have hM : ∑ i, M i + 1 ≠ 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => hge i
    omega
  have tb := (algInd hM (fun r => k (x r)) hx).isTranscendenceBasis_of_trdeg_le_of_finite trdeg_le
  have alg := tb.isAlgebraic
  obtain ⟨p, hp0, hp⟩ := alg.isAlgebraic q
  have hS : ∀ s : Algebra.adjoin ℤ (Set.range fun r => k (x r)), (s : IntLaurentPolynomialRing n) ∈ Set.range k := by
    rintro ⟨s, hs⟩
    induction hs using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨r, rfl⟩ := ha
      exact ⟨x r, rfl⟩
    | algebraMap c => exact ⟨(c : R), by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩
  have hl : p.map (algebraMap _ (IntLaurentPolynomialRing n)) ∈ Polynomial.lifts k := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_map]
    exact hS _
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 hl
  refine ⟨P, ?_, ?_⟩
  · rw [hP]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ _)).2 hp0
  · rw [← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap]
    exact hp

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace MonomialUnitPermutation
variable {n : ℕ}

theorem laurentMonomial_add_eq_mul (a b : W n) : laurentMonomial₃ (a + b) = laurentMonomial₃ a * laurentMonomial₃ b := by
  simp [laurentMonomial₃, AddMonoidAlgebra.single_mul_single]

theorem monomial_mul_monomial_neg_eq_one (a : W n) : laurentMonomial₃ a * laurentMonomial₃ (-a) = 1 := by
  rw [← laurentMonomial_add_eq_mul, add_neg_cancel]; rfl

theorem map_laurentMonomial_zsmul {K : Type} [Field K] (ι : IntLaurentPolynomialRing n →+* K) (k : ℤ) (v : W n) :
    ι (laurentMonomial₃ (k • v)) = ι (laurentMonomial₃ v) ^ k := by
  have h0 : ι (laurentMonomial₃ v) ≠ 0 := fun h => by
    have := congrArg ι (monomial_mul_monomial_neg_eq_one v); rw [map_mul, h, zero_mul, map_one] at this; exact zero_ne_one this
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [natCast_zsmul, LaurentMonomialExponents.laurent_monomial_nsmul, map_pow, zpow_natCast]
  · have h1 := congrArg ι (monomial_mul_monomial_neg_eq_one ((k : ℤ) • v))
    rw [map_mul, map_one, natCast_zsmul, LaurentMonomialExponents.laurent_monomial_nsmul, map_pow] at h1
    rw [zpow_neg, zpow_natCast, neg_smul, natCast_zsmul]
    exact eq_inv_of_mul_eq_one_right h1 |>.trans (by rfl)

theorem pow_zpow_comm {K : Type} [Field K] (a : K) (k : ℤ) (M : ℕ) : (a ^ k) ^ M = (a ^ M) ^ k := by
  rw [← zpow_natCast, ← zpow_natCast a M, ← zpow_mul, ← zpow_mul, mul_comm]

theorem w_eq (w : W n) : w = ∑ r, w r • er r := by
  ext j; simp [er, Pi.single_apply]

end MonomialUnitPermutation
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace MonomialUnitPermutation
variable {n : ℕ}

theorem core (K : Type) [Field K] [IsAlgClosed K] (ι : IntLaurentPolynomialRing n →+* K) (hι : Function.Injective ι) (M : ℕ)
    (hM : 0 < M) (ξ : Fin n → K) (w : Fin n → W n) (hξ : ∀ i, ξ i ^ M = ι (laurentMonomial₃ (w i)))
    (hs : ∑ i, ξ i = ι (e1 n)) : ∃ s : Perm (Fin n), ∀ i, ξ i = ι (laurentMonomial₃ (er (s i))) := by
  have hz : ∀ v : W n, ι (laurentMonomial₃ v) ≠ 0 := fun v h => by
    have := congrArg ι (monomial_mul_monomial_neg_eq_one v); rw [map_mul, h, zero_mul, map_one] at this; exact zero_ne_one this
  choose y hy using fun r => IsAlgClosed.exists_pow_nat_eq (ι (laurentMonomial₃ (er r))) hM
  have hy0 : ∀ r, y r ≠ 0 := fun r h => hz (er r) (by rw [← hy r, h, zero_pow hM.ne'])
  let χ : Multiplicative (W n) →* K :=
    { toFun := fun v => ∏ r, y r ^ (Multiplicative.toAdd v r)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add₀ (hy0 _), Finset.prod_mul_distrib] }
  have hχ : ∀ v : W n, χ (Multiplicative.ofAdd v) ^ M = ι (laurentMonomial₃ v) := by
    intro v
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [← Finset.prod_pow]
    simp_rw [pow_zpow_comm, hy, ← map_laurentMonomial_zsmul, ← map_prod, ← LaurentMonomialExponents.laurent_monomial_sum, ← w_eq]
  let C := integralClosure ℤ K
  let f : AddMonoidAlgebra C (W n) →+* K := (AddMonoidAlgebra.lift C K (W n) χ).toRingHom
  have hf : ∀ v (c : C), f (AddMonoidAlgebra.single v c) = (c : K) * χ (Multiplicative.ofAdd v) := by
    intro v c; simp [f, Algebra.smul_def]
  let g : IntLaurentPolynomialRing n →+* AddMonoidAlgebra C (W n) := (AddMonoidAlgebra.lift ℤ (AddMonoidAlgebra C (W n)) (W n)
    { toFun := fun v => AddMonoidAlgebra.single (M • Multiplicative.toAdd v) 1
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single, smul_add] }).toRingHom
  have hg : ∀ v : W n, g (laurentMonomial₃ v) = AddMonoidAlgebra.single (M • v) 1 := by
    intro v; simp [g, laurentMonomial₃]
  have hfg : f.comp g = ι := by
    refine RingHom.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_on with
    | of v =>
      change f (g (laurentMonomial₃ v)) = ι (laurentMonomial₃ v)
      rw [hg, hf, ← hχ, ofAdd_nsmul, map_pow]; simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_zsmul, hx]
  let _ := g.toAlgebra
  have hint : Algebra.IsIntegral (IntLaurentPolynomialRing n) (AddMonoidAlgebra C (W n)) := ⟨fun b => by
    induction b using AddMonoidAlgebra.induction_on with
    | of v =>
      refine IsIntegral.of_pow hM ?_
      rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_pow, one_pow, toAdd_ofAdd, ← hg]
      exact isIntegral_algebraMap
    | add x y hx hy => exact hx.add hy
    | smul r x hx =>
      rw [Algebra.smul_def]
      refine IsIntegral.mul ?_ hx
      exact ((integralClosure.isIntegral r).map (IsScalarTower.toAlgHom ℤ C (AddMonoidAlgebra C (W n)))).tower_top⟩
  have hfi : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine CompatibilityTheory.Ideal.eq_bot_of_comap_eq_bot (R := IntLaurentPolynomialRing n) ?_
    rw [RingHom.comap_ker]
    change RingHom.ker (f.comp g) = ⊥
    rw [hfg]; exact (RingHom.injective_iff_ker_eq_bot ι).1 hι
  have hχ0 : ∀ v, χ (Multiplicative.ofAdd v) ≠ 0 := fun v h => hz v (by rw [← hχ, h, zero_pow hM.ne'])
  have hζ : ∀ i, IsIntegral ℤ (ξ i / χ (Multiplicative.ofAdd (w i))) := fun i => IsIntegral.of_pow hM (by
    rw [div_pow, hξ, hχ, div_self (hz _)]; exact isIntegral_one)
  let ζ : Fin n → C := fun i => ⟨ξ i / χ (Multiplicative.ofAdd (w i)), hζ i⟩
  have hξζ : ∀ i, ξ i = (ζ i : K) * χ (Multiplicative.ofAdd (w i)) :=
    fun i => (div_mul_cancel₀ _ (hχ0 _)).symm
  have key : ∑ i, AddMonoidAlgebra.single (w i) (ζ i) = g (e1 n) := hfi (by
    rw [map_sum]; simp_rw [hf, ← hξζ]; rw [hs, ← RingHom.comp_apply, hfg])
  let u : Fin n → W n := fun r => M • er r
  have hu : Function.Injective u := by
    intro r r' h
    by_contra hne
    have := congrFun h r
    simp [u, er, Pi.single_apply, hne] at this
    omega
  have hcoef : ∀ r, ∑ i, (if w i = u r then ζ i else 0) = 1 := by
    intro r
    have h1 := congrArg (fun b => b.coeff (u r)) key
    simp only [e1, map_sum, hg, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
    rw [h1]
    simp only [show ∀ r', (M • er r' = u r) ↔ r' = r from fun r' => hu.eq_iff]
    simp
  have hex : ∀ r, ∃ i, w i = u r := by
    intro r; by_contra h; push_neg at h
    have := hcoef r
    simp [h] at this
  choose t ht using hex
  have htinj : Function.Injective t := fun r r' h => hu (by rw [← ht, ← ht, h])
  let e := Equiv.ofBijective t (Finite.injective_iff_bijective.1 htinj)
  have hw : ∀ i, w i = u (e.symm i) := fun i => by
    have := ht (e.symm i); rwa [show t (e.symm i) = i from e.apply_symm_apply i] at this
  refine ⟨e.symm, fun i => ?_⟩
  have h1 := hcoef (e.symm i)
  have h2 : ζ i = 1 := by
    simp only [hw, hu.eq_iff, e.symm.injective.eq_iff] at h1
    simpa using h1
  rw [hξζ i, h2, hw i]
  simp only [OneMemClass.coe_one, one_mul]
  rw [← hχ]
  change χ (Multiplicative.ofAdd (M • er _)) = _
  rw [ofAdd_nsmul, map_pow]

end MonomialUnitPermutation
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem gPerm : MonomialRootsPermutation := by
  intro n Ω _ ι ξ hι h hs
  choose m w hm hw using h
  let a := algebraMap Ω (AlgebraicClosure Ω)
  obtain ⟨s, hs'⟩ := MonomialUnitPermutation.core (AlgebraicClosure Ω) (a.comp ι) (a.injective.comp hι) (∏ i, m i)
    (Finset.prod_pos fun i _ => hm i) (fun i => a (ξ i)) (fun i => ((∏ j, m j) / m i) • w i)
    (fun i => by
      have h1 : ∏ j, m j = m i * ((∏ j, m j) / m i) :=
        (Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).symm
      simp only [RingHom.comp_apply]
      rw [LaurentMonomialExponents.laurent_monomial_nsmul, map_pow, ← hw i, ← map_pow, ← pow_mul, ← h1])
    (by rw [← map_sum, hs]; rfl)
  exact ⟨s, fun i => a.injective (hs' i)⟩

end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem ga (h1 : LatticeTheorem) (h2 : UnitDiscRootsMonomialPower) : GaloisDataExist :=
  GAsm.galoisDataExist_of_latticeTheorem h1 gDat (gPre gDat laurentMaximumPrinciple_holds)
    (gFix (gStar h1 (gPre gDat laurentMaximumPrinciple_holds) (gRoots h2 positiveHarmonicRigidity_holds integralityBranchBound_holds gRel gMin gAlg) gRay gPerm gDat) gAlg)
    (gTr (gAnn gRel) gDat) gExt (gCond gRel)
end SchurFunctorLifts
end
