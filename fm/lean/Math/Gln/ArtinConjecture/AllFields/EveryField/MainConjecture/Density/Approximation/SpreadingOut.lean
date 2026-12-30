import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation.GroupHomomorphisms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation.Geometry
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology
open Gal (Mat triangularAlgebraMul opow toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S}
  {B : Type} [CommRing B] [IsCNL B] {T : Set (Place p)} {s : (ℕ → GQ) → 𝔾 p} {Y : ParallelSolutionData M n B}

def dir (M : Mark D S) {w : Place p} (hw : w ∈ pPlaces p) : Dir M w := (exists_dir hw).some

def frm (Y : ParallelSolutionData M n B) {w : Place p} (a : Dir M w) : Mat n B := twist Y.t a.up (triangularAlgebraMul Y.t (Y.x a.g) (Y.j a.i))

open Classical in
def spread (t μ : Fin n → B) (Y : ParallelSolutionData M n B) (Bw : Place p → Mat n B) : Rep p n B where
  t := t
  x g := toMat μ (Y.x g)
  j w := if hw : w ∈ pPlaces p then toMat μ (triangularAlgebraMul Y.t (frm Y (dir M hw)) (Bw w)) else 1
  δ w g i := if hw : w ∈ pPlaces p then twist Y.t (dir M hw).up (Y.c (dir M hw).i ((dir M hw).d (dir M hw) g)) i i else 1

variable (hY : IsSl Y T s)
include hY

theorem x_cc (up : Bool) {g : 𝔾 p} (hg : g ∈ D.k) : Y.x (cc p up * g * (cc p up)⁻¹) = twist Y.t up (Y.x g) := by
  cases up
  · simp only [cc, twist, Bool.false_eq_true, ↓reduceIte]
    rw [oinv_eq_of_omul_left_eq_one (hY.near g hg) (hY.par g hg), Matrix.transpose_transpose]
  · simp [cc, twist]

theorem near_frm {w : Place p} (a : Dir M w) : Near (frm Y a) :=
  near_twist _ (near_omul_of_near (hY.near _ a.hg) (hY.j_near _))

theorem act {w w' : Place p} (a : Dir M w) (b : Dir M w') {h : 𝔾 p} (hh : h ∈ D.k) (e : h • w = w') :
    triangularAlgebraMul Y.t (Y.x h) (frm Y a) = triangularAlgebraMul Y.t (frm Y b) (twist Y.t a.up (Y.c a.i (a.d b h))) := by
  obtain ⟨hi, hup, hd⟩ := trans_eq a b hh e
  set h' := (cc p a.up)⁻¹ * h * cc p a.up with h'_def
  have h'k : h' ∈ D.k := mid_mem _ hh
  have hh' : h = cc p a.up * h' * (cc p a.up)⁻¹ := by simp [h', mul_assoc]
  have hjn := hY.j_near a.i
  have gd : h' * a.g = b.g * a.d b h := by simp [Dir.d, h', mul_assoc]
  rw [frm, frm, hup, hi]
  nth_rw 1 [hh']
  rw [x_cc hY _ h'k, ← twist_omul_of_near _ (hY.near _ h'k) (near_omul_of_near (hY.near _ a.hg) hjn),
    ← twist_omul_of_near _ (near_omul_of_near (hY.near _ b.hg) hjn) ((hY.loc a.i).near _ hd)]
  congr 1
  rw [← Gal.orderMul_assoc, ← hY.mul _ h'k _ a.hg, gd, hY.mul _ b.hg _ hd.2, Gal.orderMul_assoc, hY.frame a.i _ hd,
    ← Gal.orderMul_assoc]

variable {μ t : Fin n → B} {Bw : Place p → Mat n B}

theorem isRep (ht : Y.t = t * μ) (htm : ∀ j, t j ∈ maximalIdeal B)
    (hB : ∀ w (hw : w ∈ pPlaces p), Near (Bw w) ∧ Bw w ∈ tri n B (dir M hw).up) :
    IsRep D.E D.K.G T (spread t μ Y Bw) := by
  classical
  refine ⟨htm, fun g hg => near_toMat (hY.near g (D.K_le_k hg)), fun w hw => ?_, fun g hg h hh => ?_, fun i k => ?_,
    fun w hw g hg => ?_, fun w hw g hg => ?_, fun w hw g hg fo i => ?_⟩
  · simp only [spread, dif_pos hw]
    exact near_toMat (near_omul_of_near (near_frm hY _) (hB w hw).1)
  · show toMat μ (Y.x (g * h)) = triangularAlgebraMul t _ _
    rw [hY.mul g (D.K_le_k hg) h (D.K_le_k hh), ht, toMat_omul_mul_eq_omul_toMat]; rfl
  · rw [isCont_iff]
    intro r a
    have c : IsCont B fun g : D.K.G => Y.x g i k :=
      (hY.cont i k).comp (f := fun g : D.K.G => (⟨g, D.K_le_k g.2⟩ : D.k.toSubgroup)) (by fun_prop)
    filter_upwards [isCont_iff.1 c r a] with b hb
    show toMat μ (Y.x b) i k - toMat μ (Y.x a) i k ∈ _
    rw [Gal.toMat_apply, Gal.toMat_apply, ← mul_sub]
    exact Ideal.mul_mem_left _ _ hb
  · show toMat μ (Y.x g) = 1
    rw [hY.unr w hw g ⟨hg.1, D.K_le_k hg.2⟩, Gal.toMat_one]
  · have hg' : g ∈ D.k := D.K_le_k hg
    have hw' : g • w ∈ pPlaces p := Place.smul_mem_pPlaces.2 hw
    obtain ⟨hi, hup, hd⟩ := trans_eq (dir M hw) (dir M hw') hg' rfl
    obtain ⟨nB, tB⟩ := hB w hw
    obtain ⟨nB', tB'⟩ := hB _ hw'
    rw [hup] at tB'
    set a := dir M hw with ha
    set T₀ := twist Y.t a.up (Y.c a.i (a.d (dir M hw') g))
    have tT : T₀ ∈ tri n B a.up := tri_twist _ ((hY.loc _).near _ hd) ((hY.loc _).upper _ hd)
    have e := act hY a (dir M hw') hg' rfl
    have eP : decide (w ∈ D.E.P) = a.up := by simp [mem_P_iff a]
    refine ⟨toMat μ (triangularAlgebraMul Y.t (oinv Y.t (Bw (g • w))) (triangularAlgebraMul Y.t T₀ (Bw w))), ?_, ?_, fun gD i => ?_⟩
    · rw [eP]; exact toMat_tri (omul_mem_tri₂ (oinv_mem_tri_of_near nB' tB') (omul_mem_tri₂ tT tB))
    · simp only [spread, dif_pos hw, dif_pos hw', ← toMat_omul_mul_eq_omul_toMat, ← ht, ← ha]
      rw [← Gal.orderMul_assoc, e]
      conv_rhs => rw [Gal.orderMul_assoc, ← Gal.orderMul_assoc Y.t (Bw (g • w)), omul_oinv_eq_one_of_near nB', Gal.one_orderMul]
      rw [Gal.orderMul_assoc]
    · have same : ∀ w' (e : w = w') (h : w' ∈ pPlaces p), a.d (dir M h) g = a.d a g ∧ Bw w' = Bw w := by
        rintro _ rfl h; exact ⟨rfl, rfl⟩
      obtain ⟨ed, eB⟩ := same _ gD.symm hw'
      simp only [spread, dif_pos hw, ← ha, toMat_diag]
      rw [eB, orderMul_diag_of_triangular (oinv_mem_tri_of_near nB tB) (omul_mem_tri₂ tT tB), orderMul_diag_of_triangular tT tB, mul_left_comm,
        ← orderMul_diag_of_triangular (t := Y.t) (oinv_mem_tri_of_near nB tB) tB, oinv_omul_eq_one_of_near nB, Matrix.one_apply_eq, mul_one]
      simp only [T₀, ed]
  · simp only [spread, dif_pos hw]
    set a := dir M hw
    have c1 := (hY.loc a.i).tors _ (a.conj ⟨g, hg⟩).2 (isOfFinOrder_cl_map a.conj (continuous_conj a) (g := ⟨g, hg⟩) fo)
    have hd : a.d a g ∈ (M.w a.i).D ⊓ D.k.toSubgroup := (a.conj ⟨g, hg⟩).2
    cases a.up
    · have := orderMul_diag_of_triangular (t := Y.t) (oinv_mem_tri_of_near (t := Y.t) ((hY.loc _).near _ hd) ((hY.loc _).upper _ hd)) ((hY.loc _).upper _ hd) i
      rw [oinv_omul_eq_one_of_near ((hY.loc _).near _ hd), Matrix.one_apply_eq] at this
      change oinv Y.t (Y.c a.i (a.d a g)) i i = 1
      rw [show Y.c a.i (a.d a g) i i = 1 from c1 i, mul_one] at this
      exact this.symm
    · exact c1 i

variable [Algebra ℤ_[p] B]

theorem wild_char [PComplete p B] [Finite (ResidueField B)] (hp : (p : B) ∈ maximalIdeal B) {e : ℕ}
    (hwt : ∀ (u : M.U) i, Y.wt u i ^ p ^ e = 1) (v : M.V) {d : 𝔾 p} (hd : d ∈ (M.w v).D ⊓ D.k.toSubgroup)
    (hI : d ∈ (M.w v).I) (i : Fin (n + 1)) :
    (Y.c v d i i * algebraMap ℤ_[p] B ↑(eps p d ^ (2 * i.1 - n : ℤ))) ^ p ^ e = 1 := by
  have ep : ∀ h ∈ (M.w v).D ⊓ D.k.toSubgroup, (p : ℤ_[p]) ∣ eps p h - 1 := fun h hh =>
    (dvd_pow_self _ D.a_pos.ne').trans (D.K_mu h (split_K (M.wild.mem v) hh.1 hh.2.1))
  let H := (M.w v).D ⊓ D.k.toSubgroup
  let δ : H →* B :=
    { toFun := fun h => (Y.c v h i i * algebraMap ℤ_[p] B ↑(eps p (h : 𝔾 p) ^ (2 * i.1 - n : ℤ))) ^ p ^ e
      map_one' := by simp [(hY.loc v).residuallyTrivialRep_one]
      map_mul' := fun a b => by
        simp only [Subgroup.coe_mul, map_mul, mul_zpow, Units.val_mul]
        rw [(hY.loc v).mul _ a.2 _ b.2, orderMul_diag_of_triangular ((hY.loc v).upper _ a.2) ((hY.loc v).upper _ b.2)]
        ring }
  have mem1 : ∀ h : H, δ h - 1 ∈ maximalIdeal B := fun h => by
    rw [← residue_eq_zero_iff, map_sub, map_one]
    have a : residue B (Y.c v h i i) = 1 := by
      simpa using congrFun (congrFun (near_iff.1 ((hY.loc v).near _ h.2)) i) i
    have hu : residue B (algebraMap ℤ_[p] B (eps p (h : 𝔾 p) : ℤ_[p])) = 1 := by
      obtain ⟨c, hc⟩ := ep _ h.2
      have := congrArg (fun z => residue B (algebraMap ℤ_[p] B z)) hc
      simpa [(residue_eq_zero_iff _).2 hp, sub_eq_zero] using this
    let f : ℤ_[p]ˣ →* (ResidueField B)ˣ := Units.map ((residue B).comp (algebraMap ℤ_[p] B)).toMonoidHom
    have hz : residue B (algebraMap ℤ_[p] B ↑(eps p (h : 𝔾 p) ^ (2 * i.1 - n : ℤ))) = 1 := by
      show ((f (eps p (h : 𝔾 p) ^ (2 * i.1 - n : ℤ)) : (ResidueField B)ˣ) : ResidueField B) = 1
      rw [map_zpow, show f (eps p (h : 𝔾 p)) = 1 from Units.ext hu, one_zpow, Units.val_one]
    simp [δ, a, hz]
  have cont : IsCont B δ := by
    rw [isCont_iff]
    intro r a
    have c₁ := isCont_iff.1 ((hY.loc v).cont i i) r a
    have hc : Continuous fun h : H => ((eps p (h : 𝔾 p) ^ (2 * i.1 - n : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (((eps p).continuous.comp continuous_subtype_val).zpow _)
    have c₂ := (hc.tendsto a).eventually (Metric.closedBall_mem_nhds _ (zpow_pos (show (0 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos) (-(r : ℤ))))
    filter_upwards [c₁, c₂] with b h₁ h₂
    replace h₁ : Y.c v b i i - Y.c v a i i ∈ maximalIdeal B ^ r := h₁
    rw [← Ideal.Quotient.eq] at h₁ ⊢
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h₂
    obtain ⟨z, hz⟩ := h₂
    have h₂' : Ideal.Quotient.mk (maximalIdeal B ^ r) (algebraMap ℤ_[p] B ↑(eps p (b : 𝔾 p) ^ (2 * i.1 - n : ℤ)))
        = Ideal.Quotient.mk _ (algebraMap ℤ_[p] B ↑(eps p (a : 𝔾 p) ^ (2 * i.1 - n : ℤ))) := by
      rw [Ideal.Quotient.eq, ← map_sub, hz, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp r)
    simp only [δ, MonoidHom.coe_mk, OneHom.coe_mk, map_pow, map_mul, h₂', h₁]
  have tors : ∀ h : H, IsOfFinOrder (cl H .univ h) → δ h = 1 := fun h fo => by
    simp [δ, (hY.loc v).tors _ h.2 fo i, eps_eq_one D.B.odd ep h.2 fo]
  refine eq_of_sub_mem fun r => ?_
  obtain ⟨y, hy, hyr⟩ := (M.units v).gen B δ cont mem1 tors ⟨d, hd⟩ hI r
  have y1 : y = 1 := by
    refine (Submonoid.closure_le (S := ⊥)).2 ?_ hy
    rintro _ ⟨h, ⟨a, ha⟩, rfl⟩
    show δ h = 1
    simp only [δ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [← ha]
    exact hwt ⟨v, a⟩ i
  rw [y1] at hyr
  exact hyr

open Classical in
theorem isAlg_wild [PComplete p B] [Finite (ResidueField B)] (hp : (p : B) ∈ maximalIdeal B) {e : ℕ}
    (hwt : ∀ (u : M.U) i, Y.wt u i ^ p ^ e = 1) {w : Place p} (hw : w ∈ pPlaces p) {g : 𝔾 p} (hg : g ∈ w.I ⊓ D.K.G)
    (i : Fin (n + 1)) : (((spread t μ Y Bw).δ w g i) * algebraMap ℤ_[p] B
      ↑(eps p g ^ ((if w ∈ D.E.P then 1 else -1) * (2 * i.1 - n) : ℤ))) ^ p ^ e = 1 := by
  classical
  simp only [spread, dif_pos hw]
  set a := dir M hw
  have hd := (trans_eq a a (D.K_le_k hg.2) (Place.I_le_D w hg.1)).2.2
  have key := wild_char hY hp hwt a.i hd (d_mem_I a hg.1) i
  rw [eps_d] at key
  cases hup : a.up
  · have ni : w ∉ D.E.P := fun h => by simpa [hup] using (mem_P_iff a).1 h
    have := orderMul_diag_of_triangular (t := Y.t) (oinv_mem_tri_of_near (t := Y.t) ((hY.loc _).near _ hd) ((hY.loc _).upper _ hd)) ((hY.loc _).upper _ hd) i
    rw [oinv_omul_eq_one_of_near ((hY.loc _).near _ hd), Matrix.one_apply_eq] at this
    simp only [twist, Bool.false_eq_true, ↓reduceIte, Matrix.transpose_apply, if_neg ni, neg_one_mul]
    have pr : algebraMap ℤ_[p] B ↑(eps p g ^ (-(2 * i.1 - n) : ℤ)) * algebraMap ℤ_[p] B ↑(eps p g ^ (2 * i.1 - n : ℤ)) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one]
    have fin : (oinv Y.t (Y.c a.i (a.d a g)) i i * algebraMap ℤ_[p] B ↑(eps p g ^ (-(2 * i.1 - n) : ℤ))) ^ p ^ e *
        (Y.c a.i (a.d a g) i i * algebraMap ℤ_[p] B ↑(eps p g ^ (2 * i.1 - n : ℤ))) ^ p ^ e = 1 := by
      rw [← mul_pow, mul_mul_mul_comm, ← this, pr, one_mul, one_pow]
    rwa [key, mul_one] at fin
  · simpa [twist, if_pos ((mem_P_iff a).2 hup)] using key

omit [Algebra ℤ_[p] B] in
theorem tame_char [Finite (ResidueField B)] (hp : (p : B) ∈ maximalIdeal B) {e : ℕ} {w : Place p} {τ : 𝔾 p}
    (gen : Generates (w.I ⊓ D.k.toSubgroup) .univ {τ}) (hτ : opow Y.t (Y.x τ) (p ^ e) = 1)
    {f : 𝔾 p} (hf : f ∈ D.F) {g : 𝔾 p} (hg : g ∈ (f • w).I ⊓ D.k.toSubgroup) : Y.x (g ^ p ^ e) = 1 := by
  have res : IsResiduallyTrivialRep (w.I ⊓ D.k.toSubgroup) .univ Y.t Y.x :=
    ⟨fun a ha => hY.near a ha.2, fun a ha b hb => hY.mul a ha.2 b hb.2,
      fun i k => (hY.cont i k).comp (f := fun a : ↥(w.I ⊓ D.k.toSubgroup) => (⟨a, a.2.2⟩ : D.k.toSubgroup)) (by fun_prop),
      fun v hv => absurd trivial hv⟩
  have on : ∀ a ∈ w.I ⊓ D.k.toSubgroup, Y.x (a ^ p ^ e) = 1 := fun a ha => by
    rw [hY.residuallyTrivialRep_pow ha.2]; exact opow_eq_one hp res gen hτ ha
  have conj : ∀ a ∈ D.k, ∀ b ∈ D.k, Y.x b = 1 → Y.x (a * b * a⁻¹) = 1 := fun a ha b hb hx => by
    rw [hY.mul _ (mul_mem ha hb) _ (inv_mem ha), hY.mul a ha b hb, hx, Gal.orderMul_one, ← hY.mul a ha _ (inv_mem ha),
      mul_inv_cancel, hY.residuallyTrivialRep_one]
  have hb : f⁻¹ * g * f ∈ w.I ⊓ D.k.toSubgroup :=
    ⟨Place.mem_I_smul.1 hg.1, by simpa using conj_k (inv_mem hf) hg.2⟩
  have b1 := on _ hb
  have bk : (f⁻¹ * g * f) ^ p ^ e ∈ D.k := pow_mem hb.2 _
  have eg : g ^ p ^ e = f * (f⁻¹ * g * f) ^ p ^ e * f⁻¹ := by
    rw [← conj_pow]; simp [mul_assoc]
  rw [eg]
  by_cases fE : f ∈ D.E.E
  · exact conj f ⟨hf, fE⟩ _ bk b1
  · have hm : complexConjugation p * f ∈ D.k :=
      ⟨mul_mem D.c_mem hf, (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 ⟨fun h => absurd h E_conj_notMem, fun h => absurd h fE⟩⟩
    generalize (f⁻¹ * g * f) ^ p ^ e = b at b1 bk ⊢
    have ek : (complexConjugation p * f) * b * (complexConjugation p * f)⁻¹ ∈ D.k := mul_mem (mul_mem hm bk) (inv_mem hm)
    have := x_cc hY false ek
    rw [conj _ hm _ bk b1] at this
    simp only [cc, twist, Bool.false_eq_true, ↓reduceIte] at this
    rw [oinv_eq_of_omul_eq_one (t := Y.t) (y := 1) (z := 1) (by simp) (by simp), Matrix.transpose_one] at this
    rw [← this]
    have ci : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_right complexConjugation_sq₂
    congr 1
    simp only [mul_inv_rev, ci]
    simp [mul_assoc, complexConjugation_sq₂]
    simp [← mul_assoc, complexConjugation_sq₂]

end ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
