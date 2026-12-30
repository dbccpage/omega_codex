import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part54

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Finset
open ProPGrothendieck.CurveTowers.O (sh_bd sh_ext sh_fac sh_term sh_tay)
open AbsoluteGrothendieck.L0 (Qb)
theorem sh_of (pt : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma) : ProPGrothendieck.CurveTowers.T.L.LocalSheetsOfOneRadius := by
  intro p _ Y T v D x ζ O na vc gd d1 iv hin hζ W s co
  classical
  obtain ⟨p1, p2, p3, p4⟩ := pt p Y T v D x ζ O na vc gd d1 iv hin hζ W s co
  have lr : ∀ a ∈ W.A, a ∈ LocalDiscRegularFunctions T W := fun a m => ⟨1, one_ne_zero, by
    rw [one_smul]; exact isIntegral_algebraMap (A := T.KK) (x := (⟨a, m⟩ : W.A))⟩
  have cs : ∀ c : Qb p, algebraMap _ T.KK c ∈ LocalDiscRegularFunctions T W := fun c => by
    rcases eq_or_ne c 0 with rfl | o
    · exact ⟨1, one_ne_zero, by rw [map_zero, smul_zero]; exact isIntegral_zero⟩
    · exact ⟨c⁻¹, inv_ne_zero o, by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ o, map_one]; exact isIntegral_one⟩
  have s0 : D s ≠ 0 := co.1.d0 gd.1.1 d1
  obtain ⟨C, hC⟩ : ∃ C, ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ C * v a := by
    have := galois_section12_lemma8 T
    have := (section12_lemma17 T O O.isOpen).1
    refine sh_bd (extendScalars (section12_lemma16 T O)) na (fun σ a => ?_) D fun t => by simpa [d1] using (gd.2.2.2.2 t t.2).2
    obtain ⟨c, -, e⟩ := section12_lemma3 T ⊤ isOpen_univ σ.toRingEquiv fun z hz => σ.commutes ⟨z, hz⟩
    rw [← iv c a, ← e]; rfl
  let R : Subring T.KK :=
    { carrier := LocalDiscRegularFunctions T W
      mul_mem' := fun a b => (p3 _).2 fun V o => mul_mem ((p3 _).1 a V o) ((p3 _).1 b V o)
      add_mem' := fun a b => (p3 _).2 fun V o => add_mem ((p3 _).1 a V o) ((p3 _).1 b V o)
      neg_mem' := fun a => (p3 _).2 fun V o => neg_mem ((p3 _).1 a V o)
      one_mem' := (p3 _).2 fun V _ => one_mem V
      zero_mem' := (p3 _).2 fun V _ => zero_mem V }
  let B : Subring T.KK := R ⊓ (fx (Qb p) T.af O).toSubring
  have lb : ∀ a ∈ W.A, a ∈ B := fun a m => ⟨lr a m, section12_lemma16 T O (co.1.mL m)⟩
  have cb : ∀ c : Qb p, algebraMap _ T.KK c ∈ B := fun c => ⟨cs c, (fx (Qb p) T.af O).algebraMap_mem c⟩
  have dO : ∀ a ∈ fx (Qb p) T.af O, D a ∈ fx (Qb p) T.af O := fun a m => (section12_lemma19 T _ _).2 fun q o => by
    rw [← section12_lemma6 T D (fun a ha => (gd.2.2.2.2 a ha).1), (section12_lemma19 T _ _).1 m q o]
  let d : B →+ B := AddMonoidHom.mk' (fun a => ⟨D a / D s, p1 a a.2.1, (fx (Qb p) T.af O).div_mem (dO a a.2.2) (dO s (lb s co.1.sA).2)⟩) fun a b => Subtype.ext (by simp [add_div])
  have dv : ∀ a, (d a).1 = D a / D s := fun _ => rfl
  have it : ∀ n a, (d^[n] a).1 = (fun b => D b / D s)^[n] a := fun n => Function.Semiconj.iterate_right (f := Subtype.val) (ga := d) (gb := fun b => D b / D s) dv n
  have M0 : 0 < max (C / v (D s)) 1 := one_pos.trans_le (le_max_right _ _)
  have vb : ∀ n (a : B), v (d^[n] a).1 ≤ max (C / v (D s)) 1 ^ n * v a := fun n a => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', dv, map_div₀, pow_succ', mul_assoc]
      refine (div_le_div_of_nonneg_right (hC _ (d^[n] a).2.2) (v.nonneg _)).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul (le_max_left _ _) ih (v.nonneg _) M0.le
  generalize max (C / v (D s)) 1 = M at M0 vb
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have r : 0 < ((p : ℝ) * M)⁻¹ := by positivity
  refine ⟨_, r, fun z hz => ?_⟩
  let z0 : B →+* ℂ_[p] :=
    { toFun := fun a => z a
      map_one' := by simpa [PadicComplex.coe_eq] using hz.1 1
      map_zero' := by simpa using hz.1 0
      map_add' := fun a b => (hz.2.1 a a.2.1 b b.2.1).1
      map_mul' := fun a b => (hz.2.1 a a.2.1 b b.2.1).2 }
  have ty0 : ∀ (a : B) n, ty T D s z a n = z0 (d^[n] a) / n.factorial := fun a n => by rw [ty, ← it]; rfl
  have bd : ∀ (a : B) n, ‖z0 (d^[n] a) / n.factorial‖ * ((p : ℝ) * M)⁻¹ ^ n ≤ v a := fun a n => by
    rw [norm_div]
    refine (mul_le_mul_of_nonneg_right (div_le_div₀ (mul_nonneg (by positivity) (v.nonneg _)) (((p4 z hz).1 _ (d^[n] a).2.1).trans (vb n a)) (by positivity) (sh_fac n))
      (by positivity)).trans_eq ?_
    rw [inv_pow, mul_pow]
    field_simp
  refine ⟨fun a m m' n => (ty0 ⟨a, m, m'⟩ n).symm ▸ bd ⟨a, m, m'⟩ n, fun c hc => ?_⟩
  obtain ⟨f, hf⟩ := sh_tay d (fun a b => Subtype.ext (by simp only [dv, Subring.coe_add, Subring.coe_mul, Derivation.leibniz, smul_eq_mul]; ring)) z0 _ bd hc
  let _ : Algebra B R := (Subring.inclusion inf_le_left).toAlgebra
  have : IsScalarTower B R T.KK := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective _)
  have : Algebra.IsIntegral B R := ⟨fun ⟨a, e, e0, m⟩ => (CompatibilityTheory.isIntegral_algebraMap_iff (B := T.KK) Subtype.val_injective).1 (by
    have := (isIntegral_algebraMap (A := T.KK) (x := (⟨_, cb e⁻¹⟩ : B))).mul
      (m.map_of_comp_eq (Subring.inclusion (show W.A ≤ B from lb)) (RingHom.id _) rfl)
    change IsIntegral B (algebraMap _ _ e⁻¹ * e • a) at this
    rwa [← Algebra.smul_def, inv_smul_smul₀ e0] at this)⟩
  obtain ⟨g, hg⟩ := sh_ext (S := R) f
  obtain ⟨z', zr⟩ : ∃ z' : T.KK → ℂ_[p], ∀ a : R, z' a = g a := ⟨fun a => if h : a ∈ R then g ⟨a, h⟩ else 0, fun a => dif_pos a.2⟩
  have zb : ∀ a : B, z' a = f a := fun a => (zr (algebraMap B R a)).trans (hg a)
  have ds1 : d ⟨s, lb s co.1.sA⟩ = 1 := Subtype.ext (div_self s0)
  have es : z' s = z s + c := by
    rw [zb ⟨s, lb s co.1.sA⟩, (hf _).2 (by rw [ds1]; exact Subtype.ext (by simp [dv])), ds1, map_one, one_mul]; rfl
  refine ⟨z', ⟨hz, ⟨fun e => ?_, fun a m b m' => ?_, fun a m l => ?_⟩, fun a m m' => ?_⟩, es⟩
  · have : d ⟨_, cb e⟩ = 0 := Subtype.ext (by simp [dv])
    rw [zb ⟨_, cb e⟩, (hf _).2 (by rw [this, map_zero]), this, map_zero, zero_mul, add_zero]
    exact hz.1 e
  · rw [zr ⟨a, m⟩, zr ⟨b, m'⟩, ← map_add, ← map_mul]
    exact ⟨zr (⟨a, m⟩ + ⟨b, m'⟩), zr (⟨a, m⟩ * ⟨b, m'⟩)⟩
  · have q := (div_lt_one r).2 hc
    rw [zb ⟨a, lb a m⟩, ← (hf _).1.tsum_eq]
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_).trans_lt (max_lt (hz.2.2 a m l) q)
    cases n with
    | zero => exact le_max_of_le_left (by simp [z0])
    | succ n =>
      exact le_max_of_le_right ((sh_term r (bd _ _)).trans ((mul_le_of_le_one_left (by positivity) (co.1.le m)).trans
        (pow_le_of_le_one (by positivity) q.le n.succ_ne_zero)))
  · rw [es, add_sub_cancel_left, zb ⟨a, m, m'⟩]
    simp only [ty0 ⟨a, m, m'⟩]
    exact (hf _).1
end ProPGrothendieck.CurveTowers.T.L
