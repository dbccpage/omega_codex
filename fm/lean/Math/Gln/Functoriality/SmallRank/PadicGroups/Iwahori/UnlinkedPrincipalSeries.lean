import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LinkedSegments
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Mathlib.RingTheory.PiTensorProduct
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneRelations
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open AutomorphicComparison (ParabolicInducedSpace)
abbrev PS (v : Pl F) (z : Fin n → ℂ) := ParabolicInducedSpace (v := v) (borel n) (fun _ => triv _) z
theorem qi (z : ℂ) : (((qv v)⁻¹ : ℝ) : ℂ) ^ z = (qv v : ℂ) ^ (-z) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg (residueCard_pos₃ v).le]; exact Real.pi_pos.ne), Complex.cpow_neg]
theorem irr_pt (x : WeilDeligneTheory.Pt) {z : Fin n → ℂ} (h : IsUnlinkedParameter (qv x.v) fun a => (qv x.v : ℂ) ^ (-z a)) : IrrFn (PS x.v z) := by
  have c1 : ∀ i, Fintype.card ((borel n).B i) = 1 := fun i =>
    Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun b => Subtype.ext b.2⟩
  let π : ∀ i, Rp (GLv ((borel n).B i) x.v) := fun i => (triv _).tw (z i)
  have sc : ∀ i, SC (reindexToFin (π i)) := fun i => ⟨by rw [c1]; exact one_pos,
    Lc.good_reidx _ (Lc.good_tw Lc.good_triv _), fun c ⟨b, e⟩ => by have := c1 i; omega⟩
  let Δ : Fin n → Sg x.v := fun i => ⟨_, _, 0, sc i⟩
  refine (congrArg IrrFn (Lc.induced_twist_zero_eq (x := x) (β := borel n) (fun _ => triv _) z)).mp
    (LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n (borel n) π Δ (fun i => AutomorphicRepresentationsGL.ZelevinskyClassification.seg_self (sc i)) fun i j ⟨h1, _, D, e⟩ => ?_)
  have ch : ∀ i d τ, (Δ i).Mem d τ → d = 1 ∧ ∀ g y, τ.π g y = (‖g.val.det‖ : ℂ) ^ z i • y := by
    rintro i d τ ⟨f, k, l, T, hT⟩
    obtain rfl : k = 0 := Nat.le_zero.1 l
    refine ⟨(Fin.equiv_iff_eq.1 ⟨f⟩).trans (c1 i), fun g y => ?_⟩
    obtain ⟨y, rfl⟩ := T.surjective y
    rw [← hT, ← map_smul]; congr 1
    show (‖(Lc.rx _ g).val.det‖ : ℂ) ^ _ • (‖(Lc.rx _ (Lc.rx _ g)).val.det‖ : ℂ) ^ _ • y = _
    simp [Lc.det_reindexGL₂, Δ]
  rcases Nat.eq_zero_or_pos D.k with k0 | k0
  · refine h1 fun d τ m => ?_
    have a := (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 ((e _ _).2 (.inl m))
    have m' : (Δ j).Mem _ ((Δ j).σ.tw (((0 : ℕ) : ℂ) - (Δ j).k / 2)) := ⟨.refl _, 0, le_rfl, Lc.RIso.refl⟩
    have b := (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 ((e _ _).2 (.inr m'))
    rw [k0, LocalHarmonicAnalysis.GeometricLemma.mem_pts] at a b
    obtain ⟨r, r0, a⟩ := a
    obtain ⟨s, s0, b⟩ := b
    rw [Nat.le_zero.1 r0] at a; rw [Nat.le_zero.1 s0] at b
    rw [LocalHarmonicAnalysis.GeometricLemma.mem_cl, ← a, b]; exact (LocalHarmonicAnalysis.GeometricLemma.mem_cl _).1 m'
  · have k : ∀ r : ℕ, r ≤ D.k → ∃ a, D.m = 1 ∧ ∀ g y, (D.σ.tw (r - D.k / 2)).π g y = (‖g.val.det‖ : ℂ) ^ z a • y :=
      fun r l => ((e _ _).1 ⟨.refl _, r, l, Lc.RIso.refl⟩).elim (fun m => ⟨_, ch _ _ _ m⟩) fun m => ⟨_, ch _ _ _ m⟩
    obtain ⟨a, m1, ha⟩ := k 0 k0.le
    obtain ⟨b, -, hb⟩ := k 1 k0
    obtain ⟨y, y0⟩ := @exists_ne _ D.sc.2.1.2.1 0
    let g : GLv (Fin D.m) x.v := tG x.v 1
    have dg : ‖g.val.det‖ = (qv x.v)⁻¹ := by simp [g, uniformizerTorus_val, m1, norm_unif]
    have q0 : (qv x.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ _)
    have e1 : (‖g.val.det‖ : ℂ) ^ (((0 : ℕ) : ℂ) - D.k / 2) • D.σ.π g y = _ := ha g y
    have e2 : (‖g.val.det‖ : ℂ) ^ (((1 : ℕ) : ℂ) - D.k / 2) • D.σ.π g y = _ := hb g y
    rw [dg, qi, qi] at e1 e2
    refine h a b (smul_left_injective ℂ y0 ?_)
    simp only []
    rw [← e1, mul_smul, ← e2, smul_smul]; congr 1
    nth_rw 2 [← Complex.cpow_one (qv x.v : ℂ)]
    rw [← Complex.cpow_add _ _ q0]; congr 1; push_cast; ring
theorem irr {z : Fin n → ℂ} (h : IsUnlinkedParameter (qv v) fun a => (qv v : ℂ) ^ (-z a)) : IrrFn (PS v z) := by
  obtain ⟨x, c, t⟩ := RankinSelbergTheory.ex_pt v
  have i := irr_pt x (z := z) (t.q ▸ h)
  have gg : ∀ {X : Type} (f : GLv (Fin n) v → X), (f ∘ Ld.gm c) ∘ Ld.gm c.symm = f := fun f => funext fun g => congrArg f (Ld.gm_gm g)
  refine ⟨fun e => i.1 (eq_bot_iff.2 fun f hf => ?_), fun A a1 a2 => ?_⟩
  · have : f ∘ Ld.gm c.symm = 0 := e.le (t.symm.ind hf)
    exact funext fun g => (congrArg f (Ld.gm_gm (c := c.symm) g).symm).trans (congrFun this _)
  · refine (i.2 (A.map (LinearMap.funLeft ℂ _ (Ld.gm c))) ?_ ?_).imp (fun e => eq_bot_iff.2 fun f hf => ?_)
      fun e => a1.antisymm fun f hf => ?_
    · rintro _ ⟨f, hf, rfl⟩; exact t.ind (a1 hf)
    · rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, a2 (Ld.gm c g) f hf, funext fun u => (congrArg f (map_mul _ u g)).symm⟩
    · have : f ∘ Ld.gm c = 0 := e.le ⟨f, hf, rfl⟩
      rw [← gg f, this]; rfl
    · obtain ⟨f', a, b⟩ := e.ge (t.ind hf)
      have b : f' ∘ Ld.gm c = f ∘ Ld.gm c := b
      rwa [← gg f, ← b, gg]
end SimpleTraceFormula.Iw
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
variable {z a : Fin n → ℂ} {w w' : Equiv.Perm (Fin n)} {b g : GLv (Fin n) v}
def ch (z : Fin n → ℂ) (b : GLv (Fin n) v) : ℂ := ∏ a, (‖b.val a a‖ : ℂ) ^ (z a + rhoB n a)
theorem borel_act_eq_character_smul_one {l} (e : (borel n).HasLeviComponent l b) : Lc.act (borel n) (fun _ => triv _) z l = ch z b • 1 := by
  have : ∀ a, (l a).val.det = b.val a a := fun a => by
    have : Unique ((borel n).B a) := ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
    rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩, ← e.2]
  unfold Lc.act
  simp only [this, Lc.rho_borel]
  exact congrArg _ PiTensorProduct.map_one
theorem mem_principalSeries {f} : f ∈ PS v z ↔ FSmooth f ∧ ∀ b ∈ weightParabolicGL v (mu n), ∀ g, f (b * g) = ch z b • f g :=
  Lc.mem_I.trans (and_congr_right fun _ => ⟨fun h b hb g => by
    obtain ⟨l, e⟩ := (borel n).exists_hasLeviComponent (ut.1 hb)
    rw [h l b g e, borel_act_eq_character_smul_one e]; rfl, fun h l b g e => by rw [h b (ut.2 e.1), borel_act_eq_character_smul_one e]; rfl⟩)
abbrev al (v : Pl F) (z : Fin n → ℂ) : Fin n → ℂ := fun a => (qv v : ℂ) ^ (-z a)
theorem q0 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
theorem al0 (i) : al v z i ≠ 0 := by simp [residueCard_ne_zero₄]
theorem spherical_borel_mul (hb : b ∈ weightParabolicGL v (mu n)) (g) : iwasawaSphericalFunction (al v z) (b * g) = ch z b * iwasawaSphericalFunction (al v z) g := by
  rw [iwasawaSphericalFunction_upper_mul al0 (ut.1 hb)]; congr 1
  obtain ⟨u, μ, s, x1, x2, e, x3⟩ := Up.dec (ut.1 hb)
  simp only [ch, x3, norm_mul, diagonal_mem_integralGL_iff.1 x2 _, mul_one, npow]
  rw [e, isPhi_iwasawaSphericalFunction _ _ _ _ x2 x1, δnh, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_cpow (residueCard_pos₃ v).le, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0, rhoB]
  congr 1; push_cast; ring
abbrev TrivialBorelTensor (v : Pl F) (n : ℕ) := ⨂[ℂ] i, (triv (GLv ((borel n).B i) v)).Y
def ε : TrivialBorelTensor v n ≃ₗ[ℂ] ℂ := (constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv
theorem principalSeries_rightInvariant : IsRightInvariantSpace (PS v z) := AutomorphicComparison.rightInvariant_parabolicInducedSpace (borel n) (fun _ => triv _) z
abbrev RP (v : Pl F) (z : Fin n → ℂ) : Rp (GLv (Fin n) v) := AutomorphicComparison.invariantSubrepresentation (PS v z) principalSeries_rightInvariant
theorem smooth_RP : Smooth (RP v z).π := fun f => by
  have := AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f.1 f.2
  rwa [show {h | (RP v z).π h f = f} = {h | rt h f.1 = f.1} from Set.ext fun g => Subtype.ext_iff]
theorem sph_RP : (RP v z).Sph := by
  have r : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (fun g => ε.symm (iwasawaSphericalFunction (al v z) g)) =
      fun g => (ε.symm (iwasawaSphericalFunction (al v z) g) : TrivialBorelTensor v n) := fun k hk => funext fun g => by
    simp only [rt, (isPhi_iwasawaSphericalFunction _).right k hk]
  refine ⟨⟨_, mem_principalSeries.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, r⟩, fun b hb g => by rw [spherical_borel_mul hb, ← map_smul, smul_eq_mul]⟩⟩,
    fun e => ?_, fun k hk => Subtype.ext (r k hk)⟩
  have : (ε.symm (iwasawaSphericalFunction (al v z) (1 : GLv (Fin n) v)) : TrivialBorelTensor v n) = 0 := congrFun (congrArg Subtype.val e) 1
  simp [iwasawaSphericalFunction_of_integral (one_mem _)] at this
def InBorelIwahoriCell (w : Equiv.Perm (Fin n)) (g : GLv (Fin n) v) : Prop :=
  ∃ b ∈ weightParabolicGL v (mu n), ∃ i ∈ AutomorphicRepresentationsGL.Iw v n, g = b * permGL _ w * i
theorem Ce_parGL_mul_iff (hb : b ∈ weightParabolicGL v (mu n)) : InBorelIwahoriCell w (b * g) ↔ InBorelIwahoriCell w g :=
  ⟨fun ⟨c, x, i, y, e⟩ => ⟨_, mul_mem (inv_mem hb) x, i, y, by rw [mul_assoc, mul_assoc, ← mul_assoc c, ← e]; group⟩,
   fun ⟨c, x, i, y, e⟩ => ⟨_, mul_mem hb x, i, y, by rw [e]; group⟩⟩
theorem Ce_mul_iwahori_iff (hb : b ∈ AutomorphicRepresentationsGL.Iw v n) : InBorelIwahoriCell w (g * b) ↔ InBorelIwahoriCell w g :=
  ⟨fun ⟨c, x, i, y, e⟩ => ⟨c, x, _, mul_mem y (inv_mem hb), by rw [← mul_assoc, ← e]; group⟩,
   fun ⟨c, x, i, y, e⟩ => ⟨c, x, _, mul_mem y hb, by rw [e]; group⟩⟩
theorem exists_Ce (g : GLv (Fin n) v) : ∃ w, InBorelIwahoriCell w g := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  obtain ⟨a, ha, b, hb, w, m, e⟩ := (iwahoriBruhat F v n (unif v) (norm_unif v)).2.2.2 k
  have e : a * k * b = permGL _ w * tG v m := Units.ext (e.trans (Matrix.ext fun i j => by
    simp [uniformizerTorus_val, permGL, one_apply]))
  have yK : permGL _ w * tG v m ∈ IntegralGLSubgroup v (Fin n) := e ▸ mul_mem (mul_mem (I_le ha) hk) (I_le hb)
  have tI : tG v m ∈ AutomorphicRepresentationsGL.Iw v n := mem_I.2 (IsIwahoriElement₂.p tG_mem_levGL.1 ((mul_mem_cancel_left (permGL_mem w)).1 yK))
  obtain ⟨j, hj, p⟩ := (mem_I.1 ha).fac
  rw [show tμ n v μ = tG v μ from Units.ext rfl]
  refine ⟨w, (Ce_parGL_mul_iff (mul_mem (rad_le_par (mem_N.2 hu)) tG_mem_levGL.1)).2
    ⟨_, inv_mem p, _, mul_mem (mul_mem tI (c_le (principalCongruenceSubgroupGL_conj (inv_mem yK) hj))) (inv_mem hb), ?_⟩⟩
  rw [show k = a⁻¹ * (permGL _ w * tG v m) * b⁻¹ by rw [← e]; group]; group
theorem perm_inv_mul_mul_perm_apply (k : GLv (Fin n) v) (i j) : ((permGL _ w')⁻¹ * k * permGL _ w).val i j = k.val (w' i) (w j) := by
  rw [mul_permGL, permGL_inv_mul]
theorem eq_of_Ce_permGL (h : InBorelIwahoriCell w (permGL (Fv F v) w')) : w' = w := by
  obtain ⟨b, x, i, y, e⟩ := h
  have : ∀ j, w' j ≤ w j := fun j => not_lt.1 fun l => by
    have := norm_diag_eq_one_of_mem_iwahori₂ (inv_mem y) j
    rw [show i⁻¹ = (permGL _ w')⁻¹ * b * permGL _ w by rw [e]; group, perm_inv_mul_mul_perm_apply, ut.1 x _ _ l] at this
    simp at this
  have s := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => (w' j : ℕ)) (g := fun j => (w j : ℕ)) fun j _ => this j).1
    ((Equiv.sum_comp w' fun j => (j : ℕ)).trans (Equiv.sum_comp w fun j => (j : ℕ)).symm)
  exact Equiv.ext fun j => Fin.ext (s j (Finset.mem_univ _))
def fw (z : Fin n → ℂ) (w : Equiv.Perm (Fin n)) : fx (RP v z).π (AutomorphicRepresentationsGL.Iw v n) :=
  have r : ∀ k ∈ AutomorphicRepresentationsGL.Iw v n, rt k (fun g => ε.symm (if InBorelIwahoriCell w g then iwasawaSphericalFunction (al v z) g else 0)) =
      fun g => (ε.symm (if InBorelIwahoriCell w g then iwasawaSphericalFunction (al v z) g else 0) : TrivialBorelTensor v n) := fun k hk => funext fun g => by
    simp only [rt, Ce_mul_iwahori_iff hk, (isPhi_iwasawaSphericalFunction _).right k (I_le hk)]
  ⟨⟨_, mem_principalSeries.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, I_open, r⟩, fun b hb g => by
    rw [Ce_parGL_mul_iff hb, spherical_borel_mul hb, ← map_smul]; split_ifs <;> simp⟩⟩, fun k hk => Subtype.ext (r k hk)⟩
def ev (z : Fin n → ℂ) : fx (RP v z).π (AutomorphicRepresentationsGL.Iw v n) →ₗ[ℂ] Equiv.Perm (Fin n) → ℂ :=
  ⟨⟨fun f w => ε (f.1.1 (permGL _ w)), fun _ _ => funext fun _ => map_add ε _ _⟩, fun _ _ => funext fun _ => map_smul ε _ _⟩
theorem eval_cellFunction : ev z (fw (v := v) z w) = Pi.single w 1 := funext fun w' => by
  show ε (ε.symm _) = _
  rw [LinearEquiv.apply_symm_apply, iwasawaSphericalFunction_of_integral (permGL_mem _), Pi.single_apply]
  exact if_congr ⟨eq_of_Ce_permGL, fun e => ⟨1, one_mem _, 1, one_mem _, by simp [e]⟩⟩ rfl rfl
theorem ev_bij : Function.Bijective (ev (v := v) z) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (Subtype.ext (funext fun g => ?_)), fun c =>
    ⟨∑ w, c w • fw z w, by simp only [map_sum, map_smul, eval_cellFunction]; ext; simp [Pi.single_apply]⟩⟩
  obtain ⟨w, b, x, i, y, rfl⟩ := exists_Ce g
  have h1 : f.1.1 (_ * i) = f.1.1 (b * permGL _ w) := congrFun (congrArg Subtype.val (f.2 i y)) _
  rw [h1, (mem_principalSeries.1 f.1.2).2 b x, ε.map_eq_zero_iff.1 (congrFun e w), smul_zero]; rfl
theorem par_w {x : GLv (Fin n) v} : (permGL _ w)⁻¹ * x * permGL _ w ∈ weightParabolicGL v (mu n ∘ w) ↔ x ∈ weightParabolicGL v (mu n) := by
  simp only [mem_weightParabolicGL, perm_inv_mul_mul_perm_apply]
  exact ⟨fun h i j l => by simpa using h (w.symm i) (w.symm j) (by simpa using l), fun h i j => h _ _⟩
theorem val_w {a : Fin n → ℤ} (ha : Antitone a) {r} (hr : r ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n)) :
    (if InBorelIwahoriCell w (permGL _ w * (r * tG v a)) then iwasawaSphericalFunction (al v z) (permGL _ w * (r * tG v a)) else 0) =
    if ∃ x ∈ NN v n ⊓ IntegralGLSubgroup v (Fin n), x ∈ weightParabolicGL v (mu n ∘ w) ∧ x⁻¹ * r ∈ TorusConjugateIntegralSubgroup v a then
      ∏ j, ((qv v : ℂ) ^ (-(z (w j) + rhoB n (w j)))) ^ a j else 0 := by
  have tp : tG v a ∈ weightParabolicGL v (mu n ∘ w) := tG_mem_levGL.1
  split_ifs with h1 h2 h2
  · obtain ⟨x, x1, x2, x3⟩ := h2
    have p : permGL _ w * (x * tG v a) * (permGL _ w)⁻¹ ∈ weightParabolicGL v (mu n) := (par_w (w := w)).1 (by simpa [mul_assoc] using mul_mem x2 tp)
    rw [show permGL _ w * (r * tG v a) = permGL _ w * (x * tG v a) * (permGL _ w)⁻¹ *
      (permGL _ w * ((tG v a)⁻¹ * (x⁻¹ * r) * tG v a)) by group, spherical_borel_mul p, iwasawaSphericalFunction_of_integral (mul_mem (permGL_mem _) (mem_H.1 x3)), mul_one,
      ch, ← Equiv.prod_comp w]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← perm_inv_mul_mul_perm_apply, ← npow]; congr 3
    simp [mul_assoc, uniformizerTorus_val, mem_N.1 x1.1 j j]
  · obtain ⟨b, x, i, y, e⟩ := h1
    have kk := mu_inj.comp w.injective
    obtain ⟨m, m1, m2, m3⟩ := exists_radical_mul_mem_parabolic kk (tN hr.1 a)
    obtain ⟨m', n1, n2, n3⟩ := exists_iwahori_radical_mul_mem_parabolic kk y
    have e1 : (tG v a)⁻¹ * r * tG v a * m' = (tG v a)⁻¹ * ((permGL _ w)⁻¹ * b * permGL _ w) * (i * m') := by
      rw [show r = (permGL _ w)⁻¹ * (b * permGL _ w * i) * (tG v a)⁻¹ by rw [← e]; group]; group
    have p' : (tG v a)⁻¹ * r * tG v a * m' ∈ weightParabolicGL v (mu n ∘ w) := e1 ▸ mul_mem (mul_mem (inv_mem tp) (par_w.2 x)) n3
    obtain rfl : m' = m := inv_mul_eq_one.1 (rad_opp (mul_mem (inv_mem n2) m2) (by
      simpa [mul_assoc] using mul_mem (inv_mem p') m3))
    have u := upp ha m1 n1
    refine (h2 ⟨r * (tG v a * m' * (tG v a)⁻¹), mul_mem hr ⟨par_norm tG_mem_levGL.1 m1, I_le u⟩, ?_, mem_H.2 ?_⟩).elim
    · simpa [mul_assoc] using mul_mem (mul_mem tp m3) (inv_mem tp)
    · simpa [mul_assoc] using I_le (inv_mem n1)
  · obtain ⟨x, x1, x2, x3⟩ := h2
    exact (h1 ⟨permGL _ w * (x * tG v a) * (permGL _ w)⁻¹, (par_w (w := w)).1 (by simpa [mul_assoc] using mul_mem x2 tp), _,
      N_I ⟨tN (mul_mem (inv_mem x1.1) hr.1) a, mem_H.1 x3⟩, by group⟩).elim
  · rfl
theorem rho_sum (j : Fin n) : 2 * rhoB n j = ∑ b, ((if j < b then 1 else 0) - if b < j then 1 else 0) := by
  rw [← Lc.rho_borel, Blocks.rho, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, mul_div_cancel₀ _ two_ne_zero]; rfl
theorem exponentSum_eq_sum_rho (a : Fin n → ℤ) : (SS' 0 (mu n) (mu n ∘ w) a : ℂ) = ∑ j, (rhoB n j + rhoB n (w j)) * a j := by
  refine mul_left_cancel₀ two_ne_zero ?_
  have : ∀ j, 2 * rhoB n (w j) = ∑ b, ((if w j < w b then 1 else 0) - if w b < w j then 1 else 0) := fun j =>
    (rho_sum _).trans (Equiv.sum_comp w _).symm
  simp only [Finset.mul_sum, ← mul_assoc, mul_add, rho_sum, this, ← Finset.sum_add_distrib, Finset.sum_mul]
  have k : ∀ i j, ((if mu n j < mu n i ∧ (mu n ∘ w) j ≤ (mu n ∘ w) i ∧ (0 : Fin n → ℤ) i = (0 : Fin n → ℤ) j then a i - a j else 0 : ℤ) : ℂ) =
      (if i < j ∧ w i < w j then (a i : ℂ) else 0) - if i < j ∧ w i < w j then (a j : ℂ) else 0 := fun i j => by
    have : (mu n j < mu n i ∧ (mu n ∘ w) j ≤ (mu n ∘ w) i ∧ (0 : Fin n → ℤ) i = (0 : Fin n → ℤ) j) ↔ i < j ∧ w i < w j := by
      have := w.injective.eq_iff (a := i) (b := j)
      simp only [mu, Function.comp, Pi.zero_apply, and_true]; omega
    rw [if_congr this rfl rfl]; split_ifs <;> simp
  simp only [SS', Int.cast_sum, k, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j ∧ w i < w j then (a j : ℂ) else 0), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := w.injective.eq_iff (a := i) (b := j)
  split_ifs <;> first | omega | ring
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
theorem trace_principalSeries_doubleCoset (O : SmoothOperatorCalculus) {a : Fin n → ℤ} (ha : Antitone a) : trR μ (RP v z) (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a)) =
    μ.real (AutomorphicRepresentationsGL.Iw v n) * (qv v : ℂ) ^ (∑ i, rhoB n i * a i) * ∑ w : Equiv.Perm (Fin n), ∏ i, al v z (w i) ^ a i := by
  obtain ⟨R, h⟩ := ex_reps (v := v) a
  let E := LinearEquiv.ofBijective _ (ev_bij (v := v) (z := z))
  have := E.symm.finiteDimensional
  rw [trR, ftr_eq_trace_restrict _ _ (op_mem μ O smooth_RP _), LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun E), Matrix.trace,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  simp only []
  rw [show E.symm (Pi.single w 1) = fw z w from E.symm_apply_eq.2 eval_cellFunction.symm]
  show ε ((opR μ _ _ (fw z w).1).1 _) = _
  rw [op_val μ O smooth_RP ha h (fw z w).2, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, map_smul, map_sum,
    Finset.sum_congr rfl fun r hr => (show ε (((RP v z).π (r * tG v a) (fw z w).1).1 (permGL _ w)) = _ from
      (ε.apply_symm_apply _).trans (val_w (z := z) (w := w) ha (h.1 r hr))), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, ← Complex.ofReal_natCast, cnt ha h, Complex.ofReal_zpow, smul_eq_mul, mul_assoc, ← Complex.cpow_intCast, exponentSum_eq_sum_rho]
  congr 1
  have ps : ∀ f : Fin n → ℂ, (qv v : ℂ) ^ (∑ i, f i) = ∏ i, (qv v : ℂ) ^ f i := fun f => by
    simp only [Complex.cpow_def_of_ne_zero q0, Finset.mul_sum, Complex.exp_sum]
  simp only [ps, ← Finset.prod_mul_distrib, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
  exact Finset.prod_congr rfl fun i _ => congrArg _ (by ring)
end SimpleTraceFormula.Iw
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open MeasureTheory
open scoped Classical
variable {z : Fin n → ℂ} {ρ : Rp (GLv (Fin n) v)}
theorem emb_iso' (g : ρ.Good) (i : IrrFn (PS v z)) : Lc.Emb (PS v z) ρ → IsIsomorphicRep ρ (RP v z) := fun ⟨T, a, b, c⟩ => by
  have e : LinearMap.range T = PS v z := (i.2 _ (by rintro _ ⟨y, rfl⟩; exact b y)
    (by rintro g _ ⟨y, rfl⟩; exact ⟨_, c g y⟩)).resolve_left fun e => by
      obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
      exact hy (a ((e.le ⟨y, rfl⟩).trans (map_zero T).symm))
  exact ⟨LinearEquiv.ofBijective (T.codRestrict _ b) ⟨fun _ _ e => a (congrArg Subtype.val e), fun f =>
    let ⟨y, hy⟩ := e.ge f.2; ⟨y, Subtype.ext hy⟩⟩, fun g y => Subtype.ext (c g y)⟩
theorem sub_iso (g : ρ.Good) (i : IrrFn (PS v z)) : AutomorphicComparison.IsSubquotientRep (PS v z) ρ → IsIsomorphicRep ρ (RP v z) := fun ⟨A, a, b, q⟩ => by
  have := g.2.1
  obtain rfl := (i.2 A a b).resolve_left fun e => by
    obtain ⟨T, t, -⟩ := q
    rw [e, Submodule.map_bot] at t; exact bot_ne_top t
  exact emb_iso' g i (Lc.quo_emb b i q)
theorem ex_w (χ : {a : Fin n → ℤ // Antitone a} → ℂ) (h0 : ∀ a, χ a ≠ 0)
    (h : ∀ a b, χ ⟨a.1 + b.1, a.2.add b.2⟩ = χ a * χ b) : ∃ w : Fin n → ℂ, ∀ a, χ a = ∏ i, ((qv v : ℂ) ^ (-w i)) ^ a.1 i := by
  obtain ⟨u, hu⟩ := LocalHarmonicAnalysis.CasselmanShalikaSymplectic.extend (Γ := ℂˣ) (fun a : Fin n → ℤ => Antitone a)
    (fun a => if e : Antitone a then Units.mk0 (χ ⟨a, e⟩) (h0 _) else 1) (fun a b x y => x.add y)
    (fun a b x y => Units.ext (by
      simp only [dif_pos x, dif_pos y, dif_pos (show Antitone (a + b) from x.add y)]; exact h ⟨a, x⟩ ⟨b, y⟩))
    fun a => let ⟨k, x, y⟩ := ((eventually_antitone_smul_add 0).and (eventually_antitone_smul_add a)).exists; ⟨_, x, by rwa [add_zero, add_comm]⟩
  have l0 : Complex.log (qv v) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (one_lt_residueCard₇ v)).ne'
  refine ⟨fun i => -(Complex.log (u (.ofAdd (Pi.single i 1))) / Complex.log (qv v)), fun a => ?_⟩
  simp only [neg_neg, Complex.cpow_def_of_ne_zero q0, mul_div_cancel₀ _ l0, Complex.exp_log (Units.ne_zero _)]
  have := congrArg Units.val (hu a.1 a.2)
  rw [dif_pos a.2] at this
  refine this.symm.trans ?_
  simp only [← Units.val_zpow_eq_zpow_val, ← map_zpow, ← Units.coe_prod, ← map_prod, ← ofAdd_zsmul, ← ofAdd_sum]
  congr 3; ext j; simp [Pi.single_apply]
theorem multiset_eq_of_character_sums_eq {M M' : Multiset (Fin n → ℂ)} (h0 : ∀ α ∈ M + M', ∀ i, α i ≠ 0) (h : ∀ a : Fin n → ℤ, StrictAnti a →
    (M.map fun α => ∏ i, α i ^ a i).sum = (M'.map fun α => ∏ i, α i ^ a i).sum) : M = M' := by
  have inj : Function.Injective fun (β : Fin n → ℂ) (_ : Unit) => β := fun a b e => congrFun e ()
  have k : ∀ (N : Multiset (Fin n → ℂ)) (f : _ → ℂ), N ≤ M + M' → (N.map f).sum = ∑ β ∈ (M + M').toFinset, (N.count β : ℂ) * f β :=
    fun N f l => by
      rw [Finset.sum_multiset_map_count, Finset.sum_subset (Multiset.toFinset_subset.2 (Multiset.subset_of_le l))
        fun β _ e => by simp [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 e)]]
      simp
  have := cone Unit n ((M + M').toFinset.image fun β _ => β) (fun γ => (M.count (γ ()) : ℂ) - M'.count (γ ()))
    (fun α hα u => by
      obtain ⟨β, b, rfl⟩ := Finset.mem_image.1 hα
      exact h0 β (Multiset.mem_toFinset.1 b)) fun a ha => by
      rw [Finset.sum_image inj.injOn]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.univ_unique, Finset.prod_singleton]
      rw [← k _ _ le_self_add, ← k _ _ le_add_self, h _ (ha _), sub_self]
  refine Multiset.ext.2 fun β => ?_
  by_cases e : β ∈ M + M'
  · exact_mod_cast sub_eq_zero.1 (this _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 e)))
  · have := Multiset.count_eq_zero.2 e
    rw [Multiset.count_add] at this; omega
end SimpleTraceFormula.Iw
namespace SimpleTraceFormula
open Iw
theorem iwahoriDoubleCosetTrace_of_smoothOperatorCalculus (O : SmoothOperatorCalculus) : IwahoriDoubleCosetTrace := fun F _ _ v n _ _ μ _ _ ρ g => by
  have := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) (I_open (v := v) (n := n))
  obtain ⟨M, m1, m2, m3⟩ := mult _ (fx ρ.π (AutomorphicRepresentationsGL.Iw v n)) (fun a : {a : Fin n → ℤ // Antitone a} => IwahoriHeckeOperator₃ g.1 a.1)
    (fun a b => by rw [Commute, SemiconjBy, ← iwahoriHeckeOperator_add _ a.2 b.2, ← iwahoriHeckeOperator_add _ b.2 a.2, add_comm]) rfl
  have : ∀ χ, ∃ w : Fin n → ℂ, χ ∈ M → (∀ a, χ a = ∏ i, ((qv v : ℂ) ^ (-w i)) ^ a.1 i) ∧
      Lc.Emb (PS v fun a => w a - rhoB n a) ρ := fun χ => by
    by_cases h : χ ∈ M
    · obtain ⟨l, l0, hl⟩ := m3 χ h
      obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
      obtain ⟨w, hw⟩ := ex_w (v := v) χ (fun a e => l0 (LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective (UU_injective_of_antitone g.1 a.2) x
        rw [hl, e, zero_mul]; rfl)) fun a b => mul_right_cancel₀ hy (by
          rw [← hl, iwahoriHeckeOperator_add _ a.2 b.2, Module.End.mul_apply, hl, hl, mul_assoc])
      exact ⟨w, fun _ => ⟨hw, (borel₂ g.1 l l0 w fun a ha y => (hl ⟨a, ha⟩ y).trans (by rw [hw])).emb g Lc.rho_borel⟩⟩
    · exact ⟨0, fun e => absurd e h⟩
  choose w hw using this
  have ps : ∀ f : Fin n → ℂ, (qv v : ℂ) ^ (∑ i, f i) = ∏ i, (qv v : ℂ) ^ f i := fun f => by
    simp only [Complex.cpow_def_of_ne_zero q0, Finset.mul_sum, Complex.exp_sum]
  have tr : ∀ a : Fin n → ℤ, StrictAnti a → trR μ ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw v n) (tG v a)) = μ.real (AutomorphicRepresentationsGL.Iw v n) *
      (qv v : ℂ) ^ (∑ i, rhoB n i * a i) *
        ((M.map fun χ => al v fun a => w χ a - rhoB n a).map fun α => ∏ i, α i ^ a i).sum := fun a ha => by
    rw [trace_doubleCoset_eq_trace_iwahoriHeckeOperator μ O g.1 ha.antitone, m2 ⟨a, ha.antitone⟩, mul_assoc, mul_assoc, ← Complex.cpow_intCast,
      show (SS' 0 (mu n) (mu n) a : ℂ) = _ from exponentSum_eq_sum_rho (w := 1) a, Multiset.map_map]
    simp only [← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun χ h => congrArg _ ?_)
    simp only [(hw χ h).1, Function.comp, ps, ← Finset.prod_mul_distrib, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
    exact Finset.prod_congr rfl fun i _ => congrArg _ (by simp only [Equiv.Perm.one_apply]; ring)
  have tm : ∀ a, tμ n v a = tG v a := fun a => Units.ext rfl
  refine ⟨M.map fun χ => al v fun a => w χ a - rhoB n a, fun α h => ?_, ?_, fun a ha => tm a ▸ tr a ha, ?_, fun α h u => ?_⟩
  · obtain ⟨χ, h', rfl⟩ := Multiset.mem_map.1 h
    exact ⟨_, fun _ => rfl, (hw χ h').2.subquotient_of_embedding⟩
  · rw [Multiset.card_map, m1, show fx ρ.π (AutomorphicRepresentationsGL.Iw v n) = Representation.invariants (ρ.π.comp (AutomorphicRepresentationsGL.Iw v n).subtype) from
      Submodule.ext fun x => ⟨fun h a => h a.1 a.2, fun h a ha => h ⟨a, ha⟩⟩]
  · rintro α ⟨-, z, s, e⟩ u
    obtain rfl : α = al v z := funext e
    refine multiset_eq_of_character_sums_eq (fun α h => ?_) fun a ha => ?_
    · rcases Multiset.mem_add.1 h with h | h <;> obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 h <;> exact fun _ => al0 _
    · have := (((O _ μ localGL_locallyProfinite).2 ρ g.1).2.2.2.2.1 _ (sub_iso g (irr u) s) _ (locallyConstantCompactSupport_iwahoriDoubleCoset (tG v a))).trans (trace_principalSeries_doubleCoset μ O ha.antitone)
      rw [tr a ha] at this
      rw [mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
        ⟨I_open.measure_ne_zero _ ⟨1, one_mem _⟩, I_cpt.measure_lt_top.ne⟩)) (by simp [residueCard_ne_zero₄])) this, Multiset.map_map]
      rfl
  · obtain ⟨χ, h', rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨e, he⟩ := Lc.RIso.symm (emb_iso' g (irr u) (hw χ h').2)
    obtain ⟨y, y0, hy⟩ := sph_RP (v := v) (z := fun a => w χ a - rhoB n a)
    exact ⟨⟨e y, e.map_ne_zero_iff.2 y0, fun k hk => by rw [← he, hy k hk]⟩, _, (hw χ h').2.subquotient_of_embedding, fun _ => rfl⟩
end SimpleTraceFormula
end
end
