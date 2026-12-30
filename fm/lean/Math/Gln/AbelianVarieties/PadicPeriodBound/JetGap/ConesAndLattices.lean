import Gln.AbelianVarieties.PadicPeriodBound.JetGap.GradingWithCuts
import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.ConesWithMultiplicity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
open HeightLimitLattices.Gr FiniteLengthSystem PP Tower Tower.Sight WF Ov
namespace Up

def ConeLatticeConclusion {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R) (x : ℕ → LeveledPartitionParty Name) (n : ℕ → ℕ) (d : Z.zero.X → Z.zero.X → ℝ)
    (y : Z.zero.X) (k : ℕ → ∀ j, R.G j) (t : ℕ → ∀ j, Matrix (R.σ j) (R.σ j) ℤ) (nb : ℕ → ℕ) (X : Ext R) : Prop :=
  ∃ (W : LatW dg X.reg.tower) (I : LengthPreservingMonotoneMap Z.N W.N) (gr : LengthPreservingMonotoneMap W.N W.N) (dW : Fil W.N → Fil W.N → ℝ) (ι : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (W.Tj j)),
    (∀ j z, W.e j ((ι j).f z) = ext (X.L j) (kap (R.π j) (X.μ j) z)) ∧ (∀ z, I.f (Z.U.cls z) = W.U.cls fun j => (ι j).f (z j)) ∧
    IsCut W (fun j a => X.deg j a.2.2) gr ∧ IsoOn Z.zero.K I.fil ∧ (∀ x ∈ Z.zero.K, I.fil x ∈ St W.K) ∧
    (∀ x ∈ St W.K, gr.fil x ∈ St W.K) ∧ ∀ S : X.reg.tower.Sight, Fine S n X.H₁ →
      Nonempty (Look (src Z.zero x d y k t nb) (world W) I.fil gr.fil dW S)
def OverT : Prop := ∀ {A : Arith} {dg : Degree A} {R : Reg} (Z : Lat0 dg R) x n d, Few R x n → IsD Z x n d →
  ∀ y ∈ Z.zero.K, ∀ (k : ℕ → ∀ j, R.G j) (t : ℕ → ∀ j, Matrix (R.σ j) (R.σ j) ℤ), (∀ w j, IsUnit (t w j)) →
    (∀ w, Z.zero.mv (fun j => R.π j (k w j)⁻¹) (fun j => intCastMatrix₂ ℚ (t w j)) y = y) →
    ∃ nb : ℕ → ℕ, Tendsto nb R.U atTop ∧ ∀ X : Ext R, ConeLatticeConclusion Z x n d y k t nb X

set_option maxHeartbeats 800000 in
theorem overT (h : Head) (hG : GrdLaws) (J₀ : JoinProperty.{0, 0}) (J₁ : JoinProperty.{0, 1}) (J₂ : JoinProperty.{1, 0})
    (J₃ : JoinProperty.{1, 1}) (hP : PlaceGoal) (hR : GradingWithCutsStatement) : OverT := by
  intro A dg R Z x n d few isD y hy kw tw uw fx
  have Ta := (h.2.2.2 A dg).1
  obtain ⟨xy, uy, rfl⟩ := lim_surj Z.U R.le y
  obtain ⟨nb, zy, nt, zn, zl⟩ := slow Z.U R.le (fun w j => mvV A.toLeveledPartitionPartyModel (R.π j (kw w j)⁻¹) (intCastMatrix₂ ℚ (tw w j))) uy fx
  refine ⟨nb, nt, fun X => ?_⟩
  obtain ⟨Z'⟩ := exists_lat0 h dg X.reg
  obtain ⟨W⟩ := nonempty_limitLatticeOverField h (limitLatticeCrossStatement_holds h) dg X.reg.tower
  obtain ⟨io, ii, hio, im⟩ := exists_induced_lattice_map h Z' W
  have mid : Mid X.reg.tower X.H₁ := ⟨fun j => ⟨X.reg.H₀_ge j, X.sq j⟩, X.small⟩
  obtain ⟨gr, gc, gm, gl⟩ := hR W X.H₁ (fun j a => X.deg j a.2.2) mid fun j a => (X.deg_lt j _).trans_le
    (card_le_of_surjective (fun a : R.G j × R.σ j × X.μ j => a.2.2) fun q => ⟨(1, 1, q), rfl⟩)
  let eb : ∀ j, LengthPreservingMonotoneMap (T0 A R j) (T0 A X.reg j) := fun j => emb A (R.σ j) (X.μ j)
  have el : ∀ C j x, x ∈ Z.g.Low C j → (eb j).f x ∈ Z'.g.Low |C| j := fun C j x a => (Z'.low _ _ _).2 (by
    rw [← mul_assoc]; exact pi_low Ta (low_up Z X a).1 (low_up Z X a).2)
  let I : LengthPreservingMonotoneMap Z.N W.N := (um Z'.U W.U io).comp (um Z.U Z'.U eb)
  have iI : Iso I.fil := LengthPreservingMonotoneMap.iso fun a b =>
    (congrArg _ (ultraproductMap_inf Z.U Z'.U eb (fun _ => emb_inf) a b)).trans (ultraproductMap_inf Z'.U W.U io ii _ _)
  let c₀ : ∀ j, ℕ → T0 A R j := fun j b => (Z.ds j).f fun _ => chn (A.F (x j)) (n j) b
  have ch : ∀ j, Chn (c₀ j) (2 * n j) := fun j =>
    valuedMap_isChain ((Z.ds j).comp (diag (fun _ => R.σ j) (fun _ => A.M.Sub Unit) 0)) (hG.chn _ _ (few.1 j).2)
  have ce : ∀ j b, c₀ j b () = HarderNarasimhan.directSumSub fun _ => chn (A.F (x j)) (n j) b := fun j b => Z.ds_eq _ _
  obtain ⟨GW, _, gW, jW, -⟩ := exists_gradedDist_ultralimit W.U hG J₀ (fun j b => (io j).f ((eb j).f (c₀ j b))) (fun j => 2 * n j)
    fun j => valuedMap_isChain ((io j).comp (eb j)) (ch j)
  refine ⟨W, I, gr, fun a b => dist (gW.fil a) (gW.fil b), fun j => (io j).comp (eb j), fun j z => hio j ((eb j).f z),
    fun z => (congrArg _ (ultraproductMap_class _ _ _ _)).trans (ultraproductMap_class _ _ _ _), gc,
    ⟨fun c x _ => iI.2.1 c x, fun x _ y _ => ⟨iI.1.dist_eq x y, iI.2.2 x y⟩⟩, fun x hx => St_map I ?_ hx,
    fun x hx => St_map gr gm hx, fun S fi => ?_⟩
  · rintro _ ⟨z, c, rfl, hz⟩
    exact im _ ⟨_, |c|, (ultraproductMap_class _ _ _ _).symm, hz.mono fun j a => el _ _ _ a⟩
  have hH := fine_le fi X.reg.H₀_ge
  obtain ⟨V⟩ := nonempty_limitLatticeAtPlaces h (limitLatticeCrossStatement_holds h) W S
  obtain ⟨Pk⟩ := families_along_all_choices Z.U S.P Z.g R.le
  obtain ⟨Pk'⟩ := families_along_all_choices Z'.U S.P Z'.g R.le
  obtain ⟨r', ri', rc', hc⟩ := exists_red' h Z' V hH io hio Pk'.UF
  let ι : ∀ j, LengthPreservingMonotoneMap (MeanLengthFamily S.P (T0 A R) j) (InducedPlaceFamilyLattice A S j) := famV fun j _ => eb j
  let r : LengthPreservingMonotoneMap Pk.N V.Λ.W := r'.comp (um Pk.UF Pk'.UF ι)
  have re : ∀ s, r.f (Pk.UF.cls s) = r'.f (Pk'.UF.cls fun j => (ι j).f (s j)) := fun s => congrArg r'.f (ultraproductMap_class _ _ _ _)
  have rp : ∀ s : ∀ j, MeanLengthFamily S.P (T0 A R) j, (∀ᶠ j in (R.U : Filter ℕ), ∀ p, A.Word (s j p ())) →
      r.f (Pk.UF.cls s) = pf V fun j p => kap (R.π j) (X.μ j) (s j p) := fun s a =>
    (re s).trans (hc _ (a.mono fun j a p _ => Arith.word_pi fun _ => a p))
  have ri : ∀ x ∈ (Z.g.fam S.P).K Pk.UF, ∀ y ∈ (Z.g.fam S.P).K Pk.UF, r.f (x ⊓ y) = r.f x ⊓ r.f y := by
    have m : ∀ x ∈ (Z.g.fam S.P).K Pk.UF, (um Pk.UF Pk'.UF ι).f x ∈ (Z'.g.fam S.P).K Pk'.UF := by
      rintro _ ⟨z, c, rfl, hz⟩
      exact ⟨_, |c|, (ultraproductMap_class _ _ _ _).symm, hz.mono fun j a p => el _ _ _ (a p)⟩
    exact fun x a y b => (congrArg r'.f (ultraproductMap_inf _ _ ι (fun j u v => funext fun p => emb_inf (u p) (v p)) x y)).trans
      (ri' _ (m x a) _ (m y b))
  have ro : ∀ θ (N : ℕ → Type) [∀ j, Fintype (N j)] (k : ∀ j, S.P j → N j → R.G j) (t : ∀ j, N j → Matrix (R.σ j) (R.σ j) ℤ)
      (c : ∀ j, S.P j → N j → Matrix (X.μ j) (X.μ j) ℂ), Tame θ →
      Off θ (fun j p => ∑ n, kr ℂ (k j p n) (intCastMatrix₂ ℂ (t j n) ⊗ₖ c j p n)) → (∀ j n, IsUnit (intCastMatrix₂ ℚ (t j n))) →
      ∀ x z : ∀ j, MeanLengthFamily S.P (T0 A R) j,
      (∀ j p n, (mvV A.toLeveledPartitionPartyModel (R.π j (k j p n)⁻¹) (intCastMatrix₂ ℚ (t j n))).f (x j p) ≤ z j p) →
      V.act θ (r.f (Pk.UF.cls x)) ≤ r.f (Pk.UF.cls z) := by
    intro θ N _ k t c ht ho hu s z l
    rw [re, re]
    refine off_gen h V Pk'.UF r' hc ι (fun j => famD _ _ (wD A (R.σ j)))
      (fun j => ⟨fun _ _ => Arith.word_bot, closure_familySublattice_eq_univ _ _ (closure_wordSublattice_eq_univ _), fun x a p _ => Arith.word_pi fun _ => a p ()⟩)
      (fun j (m : N j) => famV (P := fun _ => S.P j) (T := fun _ => T0 A R j) (T' := fun _ => T0 A R j)
        (fun _ p => mvV A.toLeveledPartitionPartyModel (R.π j (k j p m)⁻¹) (intCastMatrix₂ ℚ (t j m))) 0)
      (fun j m x a p _ => Arith.word_map _ (Arith.word_act _ (a p ()))) θ (fun j => N j × X.μ j × X.μ j)
      (fun j p m => kr ℚ (k j p m.1) (intCastMatrix₂ ℚ (t j m.1) ⊗ₖ single m.2.1 m.2.2 1)) (fun j p m => c j p m.1 m.2.1 m.2.2) ht ?_
      (fun j x z l p m => inducedSub_pi_map_translationKronecker_le _ _ _ _ _ fun _ _ _ => ?_) s z fun j m p => l j p m
    · convert ho using 3 with j p
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun m _ => (kronecker_eq_sum_single (k j p m) (t j m) (c j p m)).symm
    · rw [← invertibleReplacement_eq_of_isUnit (hu j m.1)]
      exact l m.1 p ()
  obtain ⟨ψ, hi, hf⟩ := Pk.red₁ _ r ri
  obtain ⟨G, _, g, g₁, g₂, g₃⟩ := hP V X.H₁ n (fun j b => kap (R.π j) (X.μ j) (c₀ j b)) 1 mid fi fun j =>
    ⟨isChain_kappa (ch j), fun b => by
      have s := chain_mem_steps (A := A) (few.1 j).1 (n j) b
      refine kap_low Ta ?_ ?_ <;> rw [ce]
      · exact Arith.word_tensorDirectSum fun _ => Arith.word_step s
      · rw [Ta.deg_dsum _ fun _ => Arith.word_step s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        nlinarith [Ta.deg_step _ s, Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (card (R.σ j))]⟩
  obtain ⟨GF, _, gF, jF, dF⟩ := exists_gradedDist_ultralimit Pk.UF hG J₀ (fun j b _ => c₀ j b) (fun j => 2 * n j)
    fun j => valuedMap_isChain (diag S.P (T0 A R) j) (ch j)
  have gf : ∀ y z, Pk.φ.In y → Pk.φ.In z → ∃ a b, Rep Z.U a y ∧ Rep Z.U b z ∧ Pk.φ.fam y = Pk.UF.lim (tf a) ∧
      Pk.φ.fam z = Pk.UF.lim (tf b) ∧
      (∀ p : ∀ j, S.P j, Tendsto (fun j => dG (c₀ j) (2 * n j) (a j (p j)) (b j (p j)) ^ 2) R.U (𝓝 (d (y p) (z p) ^ 2))) ∧
      Tendsto (fun j => (weightAux (S.P j)).1 * ∑ p, dG (c₀ j) (2 * n j) (a j p) (b j p) ^ 2) R.U
        (𝓝 (dist (g.fil (ψ.fam y)) (g.fil (ψ.fam z)) ^ 2)) := fun y z hy hz => by
    obtain ⟨a, ra, ea⟩ := Pk.rep y hy
    obtain ⟨b, rb, eb⟩ := Pk.rep z hz
    have k : ∀ x ∈ (Z.g.fam S.P).K Pk.UF, ∀ y ∈ (Z.g.fam S.P).K Pk.UF,
        val ((g.comp r).f x ⊔ (g.comp r).f y) = val (gF.f x ⊔ gF.f y) := by
      rintro _ ⟨s, c, rfl, hs⟩ _ ⟨s', c', rfl, hs'⟩
      change val (g.f (r.f _) ⊔ g.f (r.f _)) = _
      rw [rp s (hs.mono fun j a p => (low_up Z X (a p)).1), rp s' (hs'.mono fun j a p => (low_up Z X (a p)).1)]
      refine tendsto_nhds_unique (g₂ _ _ (|c| + |c'|) ((hs.and hs').mono fun j a p u hu => ?_)) ((jF s s').congr fun j => ?_)
      · have H : 0 ≤ X.H₁ j * card (R.σ j) := mul_nonneg (zero_le_one.trans (X.reg.H₀_ge j)) (Nat.cast_nonneg _)
        rw [← mul_assoc]
        rcases hu with rfl | rfl
        · exact kap_low Ta (low_up Z X (a.1 p)).1 ((low_up Z X (a.1 p)).2.trans (by nlinarith [mul_nonneg (abs_nonneg c') H]))
        · exact kap_low Ta (low_up Z X (a.2 p)).1 ((low_up Z X (a.2 p)).2.trans (by nlinarith [mul_nonneg (abs_nonneg c) H]))
      · have a : (card (R.G j × R.σ j × X.μ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
        refine (gradedJoinVal_uniformFamily _ _ _ _).trans ?_
        simp only [gradedJoinVal_kappa, ← Finset.mul_sum]
        change (card (S.P j) : ℝ)⁻¹ * _ = _ / (_ * (card (R.G j × R.σ j × X.μ j) : ℝ))
        rw [mul_comm (card (S.P j) : ℝ), mul_div_mul_left _ _ a, div_eq_inv_mul]
    refine ⟨a, b, ra, rb, ea, eb, fun p => ?_, ?_⟩
    · rw [← (ra.2 p).2, ← (rb.2 p).2]
      exact (isD _ _ (ra.2 p).1 (rb.2 p).1).pow 2
    · have e : dist (g.fil (ψ.fam y)) (g.fil (ψ.fam z)) = dist (gF.fil (Pk.φ.fam y)) (gF.fil (Pk.φ.fam z)) := by
        rw [hf, hf]
        exact le_antisymm (dist_le J₂ (g.comp r) gF (fun x a y b => (k x a y b).le) (Pk.low _ hy) (Pk.low _ hz))
          (dist_le J₁ gF (g.comp r) (fun x a y b => (k x a y b).ge) (Pk.low _ hy) (Pk.low _ hz))
      rw [e, ea, eb]
      exact ((dF _ _ ra.1 rb.1).pow 2).congr fun j => gradedDist_uniformFamily hG J₀ (ch j) _ _
  let rd : LengthPreservingMonotoneMap W.N V.Λ.W := ⟨V.red, V.red_val, V.red_top⟩
  let ac : S.Mat → LengthPreservingMonotoneMap V.Λ.W V.Λ.W := fun t => LengthPreservingMonotoneMap.ofIso (V.act t) (V.act_val t)
  let dg₀ := um Z.U Pk.UF (diag S.P (T0 A R))
  have tk : ∀ (k : ∀ j, S.P j → R.G j) (t t' : ∀ j, Matrix (R.σ j) (R.σ j) ℂ) (C : ℝ), (∀ᶠ j in (R.U : Filter ℕ),
      ∀ a b, ‖t j a b‖ ≤ Real.exp (C * X.H₁ j) ∧ ‖t' j a b‖ ≤ Real.exp (C * X.H₁ j)) → _ := fun k t t' C a =>
    exists_eventually_complexBoundedOn (S := S) (fun j p => kr ℂ (k j p) (t j ⊗ₖ (1 : Matrix (X.μ j) (X.μ j) ℂ)))
      (fun j p => kr ℂ (k j p)⁻¹ (t' j ⊗ₖ (1 : Matrix (X.μ j) (X.μ j) ℂ))) C
      (a.mono fun j a p u v => ⟨norm_permKronecker_kronecker_one_le _ (fun u v => (a u v).1) _ _, norm_permKronecker_kronecker_one_le _ (fun u v => (a u v).2) _ _⟩)
  refine ⟨{
    Y := Fil V.Λ.W
    red := rd.fil
    red_lip := rd.lip
    red_nrm := fun x => (Fil.inner_le_mapVal V.red V.red_val V.red_top x x).2
    red_iso := fun h => isoOn_red rd (V.red_inf h)
    φ := ψ
    reduce_inclusion := fun x _ => ?_
    act := fun t => (ac t).fil
    act_iso := fun t _ => LengthPreservingMonotoneMap.iso (V.act t).map_inf
    act_mul := fun t t' t'' a b c y => Fil.ext (funext fun s => V.act_mul t t' t'' a b c (y.step s))
    off_red := fun t θ a b c x => Fil.ext (funext fun s => V.off_red t θ a b c (Fil.step x s))
    act_fam := fun k t y hz hy => ?_
    span := fun n k t ϱ ϱ' c θ y hy ha hϱ _ hx hθ ho => ?_
    words := fun c θ ht ho => ?_
    block := fun k => ?_
    grade := fun dp θ θ₀ a b t u hu y hy => ?_
    g := ⟨Fil G, g.fil, g.lip, fun x => (Fil.inner_le_mapVal g.f g.hv g.ht x x).2, g.smul⟩
    g_red := fun dp u hu v hv => ?_
    g_eq := fun y z hy hz e => ?_
    g_iso := fun y z hy hz e => ?_
    g_act := fun k t C a θ e u v => ?_ }⟩
  · rw [hf, Pk.const]
    refine Fil.ext (funext fun a => (rc' _).trans ?_)
    change r'.f ((um _ _ _).f ((um _ _ _).f (Fil.step x a))) = r'.f ((um _ _ _).f ((um _ _ _).f (Fil.step x a)))
    obtain ⟨s, e⟩ := Z.U.surj (Fil.step x a)
    rw [← e, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
    rfl
  · rw [hi] at hy ⊢
    obtain ⟨m₁, m₂⟩ := Pk.mv (fun j p => mvV A.toLeveledPartitionPartyModel (R.π j (k j p)⁻¹) (intCastMatrix₂ ℚ (t j).1)) y hy fun C =>
      (Z.mv_low _ hz C).imp fun C' a => a.mono fun j a p => (a true).2 _
    refine ⟨m₁, Eq.trans ?_ ((hf _).trans (congrArg r.fil m₂)).symm⟩
    rw [hf]
    refine Fil.ext (funext fun a => ?_)
    change V.act _ (r.f ((Pk.φ.fam y).step a)) = r.f ((um _ _ _).f ((Pk.φ.fam y).step a))
    refine ValLat.eq_of_le_of_val_le ?_ (by rw [V.act_val, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv, LengthPreservingMonotoneMap.hv])
    obtain ⟨x, e⟩ := Pk.UF.surj ((Pk.φ.fam y).step a)
    rw [← e, ultraproductMap_class]
    obtain ⟨C, hz⟩ := hz
    obtain ⟨C', c0, b⟩ := tk k (fun j => intCastMatrix₂ ℂ (t j).1) (fun j => intCastMatrix₂ ℂ (t j)⁻¹.1) |C| (hz.mono fun j a u v => by
      have l := Real.exp_le_exp.2 (mul_le_mul (le_abs_self C) (X.ge j) (zero_le_one.trans (R.H₀_ge j)) (abs_nonneg C))
      exact ⟨(Complex.norm_intCast _).trans_le (((a true).2 u v).trans l),
        (Complex.norm_intCast _).trans_le (((a false).2 u v).trans l)⟩)
    refine ro _ (fun _ => Unit) (fun j p _ => k j p) (fun j _ => (t j).1) (fun _ _ _ => 1)
      ⟨C', c0, b.mono fun j b p => ⟨(b p _ (hH j)).1, _, permKronecker_kronecker_one_inv_mul _ _ (by rw [← castM_mul, (t j).inv_mul, castM_one]),
        (b p _ (hH j)).2⟩⟩ ?_ (fun j _ => isUnit_castMatrix ℚ (t j).mul_inv) x _ fun _ _ _ => le_rfl
    convert off_refl _ using 3
    simp
  · rw [hi] at hy
    obtain ⟨x, ⟨ui, rp⟩, e⟩ := Pk.rep y hy
    have hu : ∀ j a, IsUnit (intCastMatrix₂ ℚ (t j a)) := fun j a => isUnit_castMatrix ℚ (t' := t j (-a)) (by
      rw [← (ha j a (-a)).2.1, add_neg_cancel, (ha j a a).2.2])
    have k0 : ∀ j, k j 0 = 1 := fun j => by simpa using (ha j 0 0).1
    let m : ∀ j, (Fin n → ℤ) → LengthPreservingMonotoneMap (T0 A R j) (T0 A R j) := fun j a =>
      mvV A.toLeveledPartitionPartyModel (R.π j (k j a)⁻¹) (intCastMatrix₂ ℚ (t j a))
    rw [hf, e]
    refine spanGoal Pk.UF V.Λ.W ((LengthPreservingMonotoneMap.ofIso (V.act θ) (V.act_val θ)).comp r) r n (fun j a => famV (fun j _ => m j a) j) ϱ ϱ' (tf x)
      (fun j a u v => funext fun p => Z.mv_iso j _ _ (u p) (v p)) (fun j a b z => funext fun p => ?_)
      (fun j z => funext fun p => ?_) hϱ ui (fun ε hε => ?_) fun s z l => ?_
    · change (mvV _ _ _).f _ = _
      rw [(ha j a b).2.1, add_comm a, (ha j b a).1, _root_.mul_inv_rev, map_mul, castM_mul]
      exact (rational_lattice_laws ℚ _ _).mul _ _ _ _ (hu j a) (hu j b) _
    · change (mvV _ _ _).f _ = _
      rw [k0, (ha j 0 0).2.2, inv_one, map_one, castM_one]
      exact (rational_lattice_laws ℚ _ _).one _
    · have : ∀ j, ∃ q : S.P j × {a : Fin n → ℤ // ∀ i, |a i| ≤ ϱ' j}, dist ((m j q.2).fil (x j q.1)) (x j q.1) ≤ ε →
          ∀ p (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ' j) → dist ((m j a).fil (x j p)) (x j p) ≤ ε := fun j => by
        by_cases g : ∀ p (a : Fin n → ℤ), (∀ i, |a i| ≤ ϱ' j) → dist ((m j a).fil (x j p)) (x j p) ≤ ε
        · exact ⟨(Classical.arbitrary _, ⟨0, fun _ => by simp⟩), fun _ => g⟩
        · push Not at g
          obtain ⟨p, a, g₁, g₂⟩ := g
          exact ⟨(p, ⟨a, g₁⟩), fun g => absurd g g₂.not_ge⟩
      choose q hq using this
      obtain ⟨u₁, u₂⟩ := rp fun j => (q j).1
      obtain ⟨v₁, v₂⟩ := ultraproductMap_lim Z.U Z.U (fun j => m j (q j).2) u₁
      have td := Z.U.tendsto_dist v₁ u₁
      have fx : (um Z.U Z.U fun j => m j (q j).2).fil (y fun j => (q j).1) = y fun j => (q j).1 :=
        hx (fun j => (q j).1) (fun j => (q j).2) fun j => (q j).2.2
      rw [← v₂, u₂, fx, dist_self] at td
      filter_upwards [td.eventually_le_const hε] with j g a b
      exact dist_toFiltration_le (x := fun p => (m j a).fil (x j p)) hε.le fun p => hq j g p a b
    · refine ro θ (fun j => (Finset.Icc (fun _ => -(ϱ j : ℤ)) (fun _ => ϱ j) : Finset (Fin n → ℤ))) (fun j _ a => k j a)
        (fun j a => t j a) (fun j p a => c j p a) hθ ?_ (fun j a => hu j a) s z fun j p a => l j a (fun i => ?_) p
      · convert ho using 3 with j p
        exact Finset.sum_coe_sort _ fun a => kr ℂ (k j a) (intCastMatrix₂ ℂ (t j a) ⊗ₖ c j p a)
      · have := Finset.mem_Icc.1 a.2
        exact abs_le.2 ⟨this.1 i, this.2 i⟩
  · rw [hf, Pk.const]
    refine act_lim Z.U (((ac θ).comp r).comp dg₀) (r.comp dg₀) uy zn fun b => ?_
    change V.act θ (r.f ((um _ _ _).f _)) ≤ r.f ((um _ _ _).f _)
    rw [ultraproductMap_class, ultraproductMap_class]
    refine ro θ (fun j => Finset.range (nb j)) (fun j _ w => kw w j) (fun j w => tw w j) (fun j p w => c j p w) ht ?_
      (fun j w => let ⟨_, e⟩ := (uw w j).exists_right_inv; isUnit_castMatrix ℚ e) _ _
      fun j p w => zl j w (Finset.mem_range.1 w.2) b
    convert ho using 3 with j p
    exact Finset.sum_coe_sort _ fun w => kr ℂ (kw w j) (intCastMatrix₂ ℂ (tw w j) ⊗ₖ c j p w)
  · have bl : ∀ j (k : X.μ j → R.G j) (a b : R.G j × R.σ j × X.μ j), ‖blk k a b‖ ≤ Real.exp (0 * X.H₁ j) := fun j k a b => by
      rw [blk_apply]; split_ifs <;> simp
    obtain ⟨C, c0, b⟩ := exists_eventually_complexBoundedOn (S := S) (fun j p => blk (k j p)) (fun j p => blk (k j p)⁻¹) 0
      (.of_forall fun j p a b => ⟨bl _ _ _ _, bl _ _ _ _⟩)
    have ht : Tame (S := S) fun j p => blk (k j p) :=
      ⟨C, c0, b.mono fun j b p => ⟨(b p _ (hH j)).1, _, blk_inv _ _, (b p _ (hH j)).2⟩⟩
    refine ⟨ht, fun y _ fy => ?_⟩
    obtain ⟨s, us, rfl⟩ := lim_surj Z.U R.le y
    let m : ∀ j, S.P j → X.μ j → LengthPreservingMonotoneMap (T0 A R j) (T0 A R j) := fun j p q =>
      mvV A.toLeveledPartitionPartyModel (R.π j (k j p q)⁻¹) (intCastMatrix₂ ℚ 1)
    let ι₂ : ∀ j, LengthPreservingMonotoneMap (MeanLengthFamily S.P (MeanLengthFamily X.μ (T0 A R)) j) (InducedPlaceFamilyLattice A S j) := famV fun j _ => piV A (R.σ j) (X.μ j)
    obtain ⟨u₁, u₂⟩ := ultraproductMap_lim Z.U Pk.UF (diag S.P (T0 A R)) us
    obtain ⟨v₁, v₂⟩ := ultraproductMap_lim Pk.UF Pk'.UF ι u₁
    rw [hf, Pk.const, u₂]
    change ((ac _).comp r').fil ((um Pk.UF Pk'.UF ι).fil _) = r'.fil ((um Pk.UF Pk'.UF ι).fil _)
    rw [v₂]
    refine act_lim Pk'.UF _ _ v₁ (z := fun j => (ι₂ j).fil (FamT.toFil _ fun p => FamT.toFil _ fun q => (m j p q).fil (s j)))
      (fun ε hε => ?_) fun b => ?_
    · refine (worst (P := fun j => S.P j × X.μ j) (Q := fun j a => dist ((m j a.1 a.2).fil (s j)) (s j) ≤ ε) fun a => ?_).mono
        fun j a => ?_
      · obtain ⟨w₁, w₂⟩ := ultraproductMap_lim Z.U Z.U (fun j => m j (a j).1 (a j).2) us
        have td := Z.U.tendsto_dist w₁ us
        have fx : (um Z.U Z.U fun j => m j (a j).1 (a j).2).fil (Z.U.lim s) = Z.U.lim s := fy (fun j => (a j).1) fun j => (a j).2
        rw [← w₂, fx, dist_self] at td
        exact td.eventually_le_const hε
      · refine le_trans ((ι₂ j).lip.dist_le_mul _ (FamT.toFil _ fun p => FamT.toFil _ fun q => s j)) ?_
        rw [NNReal.coe_one, one_mul]
        exact dist_toFiltration_le hε.le fun p => dist_toFiltration_le hε.le fun q => a (p, q)
    · refine off_gen h V Pk'.UF r' hc ι₂ (fun j => famD _ _ (famD _ _ (wD A (R.σ j))))
        (fun j => ⟨fun _ _ _ => Arith.word_bot, closure_familySublattice_eq_univ _ _ (closure_familySublattice_eq_univ _ _ (closure_wordSublattice_eq_univ _)),
          fun x a p _ => Arith.word_pi fun q => a p q ()⟩)
        (fun j (_ : Unit) => famV (fun j p => famV (P := fun _ => X.μ j) (T := fun _ => T0 A R j) (T' := fun _ => T0 A R j)
          (fun _ q => m j p q) 0) j)
        (fun j _ x a p q _ => Arith.word_map _ (Arith.word_act _ (a p q ()))) _ X.μ
        (fun j p q => kr ℚ (k j p q) (intCastMatrix₂ ℚ 1 ⊗ₖ single q q 1)) (fun _ _ _ => 1) ht ?_
        (fun j x z l p q => inducedSub_pi_map_translationKronecker_le _ _ _ _ _ fun a b e => ?_) (fun j _ _ => (s j).step b)
        (fun j p q => (m j p q).f ((s j).step b)) fun _ _ => le_rfl
      · convert off_refl _ using 3 with j p
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [one_smul, castM_one]
        refine (Ca.permKronecker_map (Rat.castHom ℂ) _ _).trans (congrArg _ ?_)
        ext a b
        simp only [map_apply, kroneckerMap_apply, one_apply, single_apply]
        split_ifs <;> simp
      · obtain ⟨rfl, rfl⟩ : q = a ∧ q = b := by
          by_contra k
          exact e (by simp [single_apply, k])
        rw [← invertibleReplacement_eq_of_isUnit (isUnit_castMatrix ℚ (mul_one 1))]
        exact l () p q ()
  · refine J₃ _ _ _ _ rfl (fun s => ((((ac θ₀).comp rd).comp gr).hv _).trans (((ac θ).comp rd).hv _).symm) (fun _ => rfl)
      fun s s' => ?_
    rw [hf]
    obtain ⟨z, e, w⟩ := rep_dense Pk.UF R.le _ (fun j => closure_familySublattice_eq_univ _ (S.P j) (closure_wordSublattice_eq_univ (A := A) (R.σ j)))
      ((Pk.φ.fam fun _ => y).step s')
    rw [r.fil_step, ← e, rp z (.of_forall fun j p => w j p ())]
    refine cl_join (((ac θ₀).comp rd).comp gr) ((ac θ).comp rd) _ _ (gl S V θ θ₀ _ dp a b t (.of_forall fun j p =>
      ⟨word_inducedSub (Arith.word_pi fun _ => w j p ()), fun i => ?_⟩)) (hu s)
    have := inducedSub_pi_map_translationKronecker_le (π := R.π j) 1 1 (diagonal fun q => if X.deg j q = i then 1 else 0) (fun _ => z j p ()) (fun _ => z j p ())
      fun _ _ _ => by rw [inv_one, map_one, A.act.one, Sub.map_one]
    convert this using 2
    exact diagonal_translationKronecker _ fun q => if X.deg j q = i then 1 else 0
  · have k : ∀ x ∈ W.K, ∀ y ∈ W.K, val ((g.comp rd).f x ⊔ (g.comp rd).f y) = val (gW.f x ⊔ gW.f y) := fun x a y b => by
      obtain ⟨s, c, rfl, hs⟩ := (W.mem_K _).1 a
      obtain ⟨s', c', rfl, hs'⟩ := (W.mem_K _).1 b
      refine tendsto_nhds_unique (g₁ dp (fun j b => (io j).f ((eb j).f (c₀ j b))) s s' (max c c')
        (fun j b => hio j ((eb j).f (c₀ j b))) ((hs.and hs').mono fun j a u hu => ?_)) (jW s s')
      have H := mul_nonneg (zero_le_one.trans (X.reg.tower.H_ge j))
        (Nat.cast_nonneg (α := ℝ) (card (X.reg.tower.G j × B (X.reg.tower.L j))))
      rcases hu with e | e <;> rw [e]
      exacts [⟨a.1.1, a.1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) H)⟩,
        ⟨a.2.1, a.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) H)⟩]
    exact le_antisymm (dist_le J₂ (g.comp rd) gW (fun x a y b => (k x a y b).le) hu hv)
      (dist_le J₁ gW (g.comp rd) (fun x a y b => (k x a y b).ge) hu hv)
  · rw [hi] at hy hz
    obtain ⟨a, b, -, -, -, -, t₁, t₂⟩ := gf y z hy hz
    have := limit_mean_le_of_selections (c := 0) t₁ t₂ fun p => by rw [show d (y p) (z p) = 0 from e p]; simp
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
  · rw [hi] at hy hz
    obtain ⟨a, b, ra, rb, ea, eb, t₁, t₂⟩ := gf y z hy hz
    obtain ⟨s₁, s₂⟩ := ra.sq Pk.UF rb
    have t₃ := fun p => (t₁ p).sub (s₁ p)
    have t₄ := t₂.sub s₂
    simp only [← mul_sub, ← Finset.sum_sub_distrib] at t₄
    have z : ∀ p, d (y p) (z p) ^ 2 - dist (y p) (z p) ^ 2 = 0 := fun p => by
      rw [show d (y p) (z p) = dist (y p) (z p) from e p, sub_self]
    have := le_antisymm (limit_mean_le_of_selections t₃ t₄ fun p => (z p).le) (le_mean t₃ t₄ fun p => (z p).ge)
    rw [← ea, ← eb, ← (isoOn_red r ri).dist_eq (Pk.low _ hy) (Pk.low _ hz), ← hf, ← hf, sub_eq_zero] at this
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  · obtain ⟨C', -, b⟩ := tk k (fun j => (t j).1) (fun j => (t j)⁻¹.1) C (a.mono fun j a => a.2)
    have k := g₃ θ C' (fun j => R.σ j × R.σ j) (fun j p q => kr ℚ (k j p) (single q.1 q.2 1 ⊗ₖ (1 : Matrix (X.μ j) (X.μ j) ℚ)))
      (fun j _ q => (t j).1 q.1 q.2) ((a.and b).mono fun j a p => by
        subst e
        refine ⟨(a.2 p _ le_rfl).1, ⟨_, permKronecker_kronecker_one_inv_mul _ _ (t j).inv_mul, (a.2 p _ le_rfl).2⟩, translationKronecker_eq_sum_single _ _,
          fun q b => inducedSub_pi_map_translationKronecker_le _ _ _ _ _ fun _ _ _ => ?_⟩
        rw [ce, (rational_lattice_laws ℚ A.toLeveledPartitionPartyModel _).ren, map_inv, act_filtrationChain_of_fixed (a.1.1 p)]
        exact direct_sum_const_map_le _ _)
    have hv := fun s => ((g.comp (ac θ)).hv s).trans (g.hv s).symm
    exact le_antisymm (J₃ _ _ _ _ rfl (fun _ => hv _) (fun _ => hv _) fun _ _ => (k _ _).le)
      (J₃ _ _ _ _ rfl (fun _ => (hv _).symm) (fun _ => (hv _).symm) fun _ _ => (k _ _).ge)

end Up
end PeriodBoundGradedLattices
