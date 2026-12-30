import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightOfLifts
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.Statements

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem u0_tr_tr_atEveryPrime : procyclicLiftsKeepWeightAtEveryPrime p := by
  intro hZP H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e0 hL d w hd1 hV
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hH0o : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hG.2.1
  have hP : ProP p F := hG.2.2.1
  have hS : Surf p (⊤ : Subgroup F) := hG.2.2.2.1
  intro c hc hdc W hWn hWo y hy
  obtain ⟨t, ht⟩ := hy
  intro H k φ hyW hHo hHle hK hE hne
  classical
  have := hWn
  let m0 : F → ℂ_[p] := fun x => if h : x ∈ W then φ ⟨x, h⟩ else 0
  have hm0 : ∀ x (h : x ∈ W), m0 x = φ ⟨x, h⟩ := fun x h => dif_pos h
  have hm0A : ∀ x ∈ W, ∀ y ∈ W, m0 (x * y) = m0 x + m0 y := by
    intro x hx y hy
    rw [hm0 _ (W.mul_mem hx hy), hm0 x hx, hm0 y hy]
    exact hE.1.2 ⟨x, hx⟩ ⟨y, hy⟩
  have hm0C : ContinuousOn m0 W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (fun u : W => m0 u) = φ := funext fun u => hm0 u u.2
    show Continuous fun u : W => m0 u
    rw [e]
    exact hE.1.1
  have hm0E : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ x ∈ W, m0 (ρ σ x) =
      (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • m0 x) := by
    intro σ hσ x hx
    have hx' : ρ σ x ∈ W := (hK σ hσ x).2 hx
    rw [hm0 _ hx', hm0 x hx]
    exact hE.2 σ hσ ⟨x, hx⟩ hx'
  have hm0_one : m0 1 = 0 := u0_tr_m_one hm0A
  have hm0_conj : ∀ g ∈ W, ∀ x ∈ W, m0 (g * x * g⁻¹) = m0 x := by
    intro g hg x hx
    rw [hm0A _ (W.mul_mem hg hx) _ (W.inv_mem hg), hm0A _ hg _ hx, u0_tr_m_inv hm0A hg]
    abel
  have hconjW : ∀ x ∈ W, t * x * t⁻¹ ∈ W := fun x hx => hWn.conj_mem x hx t
  let m : F → ℂ_[p] := fun x => m0 (t * x * t⁻¹)
  have hmA : ∀ x ∈ W, ∀ y ∈ W, m (x * y) = m x + m y := by
    intro x hx y hy
    show m0 (t * (x * y) * t⁻¹) = m0 (t * x * t⁻¹) + m0 (t * y * t⁻¹)
    rw [← hm0A _ (hconjW x hx) _ (hconjW y hy)]
    congr 1
    group
  have hmC : ContinuousOn m W :=
    hm0C.comp (by fun_prop : Continuous fun x : F => t * x * t⁻¹).continuousOn
      (fun x hx => hconjW x hx)
  have hmE : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ u0_tr_S p H W hK t → ∀ x ∈ W, m (ρ σ x) =
      (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • m x) := by
    rintro σ ⟨h0, hσH, hσt⟩ x hx
    have hσt' : t⁻¹ * ρ σ t ∈ W := hσt
    have hg : ρ σ t * t⁻¹ ∈ W := by
      have e : ρ σ t * t⁻¹ = t * (t⁻¹ * ρ σ t) * t⁻¹ := by group
      rw [e]
      exact hconjW _ hσt'
    show m0 (t * ρ σ x * t⁻¹) = _ * ((σ : padicInertiaSubgroup p) • m0 (t * x * t⁻¹))
    have e : t * ρ σ x * t⁻¹ =
        (ρ σ t * t⁻¹)⁻¹ * ρ σ (t * x * t⁻¹) * (ρ σ t * t⁻¹)⁻¹⁻¹ := by
      rw [map_mul, map_mul, map_inv]
      group
    rw [e, hm0_conj _ (W.inv_mem hg) _ ((hK σ hσH _).2 (hconjW x hx)), hm0E σ hσH _ (hconjW x hx)]
  have hfinQ : Finite (F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  haveI : Fintype (u0_tr_C W d) := Fintype.ofFinite _
  have hfin : IsOfFinOrder (d : F ⧸ W) := isOfFinOrder_of_finite _
  have hdV : d ∈ u0_tr_V W d := (mem_preimage_iff_mk_mem d).2 (Subgroup.mem_zpowers _)
  have hWV : W ≤ u0_tr_V W d := fun x hx => (mem_preimage_iff_mk_mem x).2 (by
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _)
  have hVo : IsOpen (u0_tr_V W d : Set F) := Subgroup.isOpen_mono hWV hWo
  have hout : ∀ q : u0_tr_C W d, (((q : F ⧸ W).out : F) : F ⧸ W) = q := fun q =>
    QuotientGroup.out_eq' _
  let φV : u0_tr_V W d → ℂ_[p] := u0_tr_sum W d m (fun q => (q : F ⧸ W).out)
  let H3 : Subgroup (padicInertiaSubgroup p) := u0_tr_S p H W hK t ⊓ u0_tr_S p H W hK d
  have hH3o : IsOpen (H3 : Set (padicInertiaSubgroup p)) :=
    (u0_tr_S_open p hA hH0o H hHo W hWo hK t).inter (u0_tr_S_open p hA hH0o H hHo W hWo hK d)
  have hH3le : H3 ≤ H0 := fun x hx => u0_tr_S_le p H W hK t (Subgroup.mem_inf.mp hx).1
  have hfwd : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ u0_tr_S p H W hK d → ∀ x, x ∈ u0_tr_V W d →
      ρ σ x ∈ u0_tr_V W d := by
    rintro σ ⟨h0, hσH, hσd⟩ x hx
    have hmk : ((((ρ σ : MulAut F) : F →* F) x : F) : F ⧸ W) = (x : F ⧸ W) :=
      u0_tr_mk_fix (α := ((ρ σ : MulAut F) : F →* F)) (fun z hz => (hK σ hσH z).2 hz) hσd hx
    have hmk' : ((ρ σ x : F) : F ⧸ W) = (x : F ⧸ W) := hmk
    rw [mem_preimage_iff_mk_mem, hmk']
    exact (mem_preimage_iff_mk_mem x).1 hx
  have hK3 : actionPreservesSubgroup p ρ H3 (u0_tr_V W d) := by
    intro σ hσ x
    have hσd := (Subgroup.mem_inf.mp hσ).2
    constructor
    · intro h
      have h2 := hfwd σ⁻¹ ((u0_tr_S p H W hK d).inv_mem hσd) _ h
      rwa [action_inv_apply_apply₂ p] at h2
    · exact hfwd σ hσd x
  have hE3 : isCyclotomicEigenHom p ρ (u0_tr_V W d) H3 k φV := by
    refine ⟨⟨u0_tr_sum_cont hWo hmC _ hout, fun u v => u0_tr_sum_mul hmA _ hout u v⟩, ?_⟩
    intro σ hσ u h
    have hS := Subgroup.mem_inf.mp hσ
    obtain ⟨h0, hσH, hσd⟩ := hS.2
    let f : ℂ_[p] →+ ℂ_[p] := AddMonoidHom.mk'
      (fun z => (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • z)) (fun a b => by
        rw [← mul_add]
        congr 1
        exact smul_add _ _ _)
    exact u0_tr_sum_nat hmA ((ρ σ : MulAut F) : F →* F) (fun z hz => (hK σ hσH z).2 hz) hσd f
      (fun x hx => hmE σ hS.1 x hx) u h
  have hval : φV ⟨d, hdV⟩ = m (d ^ orderOf (d : F ⧸ W)) := by
    show u0_tr_sum W d m _ ⟨d, hdV⟩ = _
    rw [u0_tr_sum_sec hmA _ (fun q => d ^ (((finEquivZPowers hfin).symm q : Fin _) : ℕ)) hout ?_]
    · exact u0_tr_sum_d hmA hfin hdV
    · intro q
      rw [QuotientGroup.mk_pow]
      exact pow_finEquivZPowers_symm_apply hfin q
  have hdnW : d ^ orderOf (d : F ⧸ W) ∈ W := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]
  have hdn1 : d ^ orderOf (d : F ⧸ W) ≠ 1 := by
    obtain ⟨e, -, he1, -, heinj⟩ := hZP F hP hS d
    intro h
    have h1 : e (Multiplicative.ofAdd ((orderOf (d : F ⧸ W) : ℕ) : ℤ_[p])) = e 1 := by
      calc e (Multiplicative.ofAdd ((orderOf (d : F ⧸ W) : ℕ) : ℤ_[p]))
          = e ((Multiplicative.ofAdd (1 : ℤ_[p])) ^ orderOf (d : F ⧸ W)) := by
            rw [← ofAdd_nsmul, nsmul_one]
        _ = d ^ orderOf (d : F ⧸ W) := by rw [map_pow, he1]
        _ = e 1 := by rw [h, map_one]
    have h2 := congrArg Multiplicative.toAdd (heinj hd1 h1)
    rw [toAdd_ofAdd, toAdd_one] at h2
    exact hfin.orderOf_pos.ne' (Nat.cast_eq_zero.mp h2)
  have hz1 : t * d ^ orderOf (d : F ⧸ W) * t⁻¹ ≠ 1 := by
    intro h
    apply hdn1
    calc d ^ orderOf (d : F ⧸ W) = t⁻¹ * (t * d ^ orderOf (d : F ⧸ W) * t⁻¹) * t := by group
      _ = 1 := by rw [h]; group
  have hzy : t * d ^ orderOf (d : F ⧸ W) * t⁻¹ ∈ Cyc y := by
    rw [ht]
    exact Subgroup.mem_inf.mpr ⟨conj_mem_cyc_conj_of_mem₂ t ((Cyc c).pow_mem hdc _), hconjW _ hdnW⟩
  have hyW' : Cyc y ≤ W := by rw [ht]; exact inf_le_right
  have hm0y : m0 y ≠ 0 := by rw [hm0 y hyW]; exact hne
  have hy1 : y ≠ 1 := by
    intro h
    apply hm0y
    rw [h]
    exact hm0_one
  obtain ⟨ey, hey, hey1, heyr, heyinj⟩ := hZP F hP hS y
  obtain ⟨u, hu⟩ := (heyr _).1 hzy
  have hu0 : Multiplicative.toAdd u ≠ 0 := by
    intro h0
    apply hz1
    rw [← hu, show u = 1 from h0, map_one]
  have hmem : ∀ x, ey x ∈ W := fun x => hyW' ((heyr _).2 ⟨x, rfl⟩)
  let f : ℤ_[p] → ℂ_[p] := fun a => m0 (ey (Multiplicative.ofAdd a))
  have hfc : Continuous f := hm0C.comp_continuous (hey.comp continuous_ofAdd) (fun a => hmem _)
  have hfa : ∀ a b, f (a + b) = f a + f b := fun a b => by
    show m0 (ey (Multiplicative.ofAdd (a + b))) = m0 (ey (Multiplicative.ofAdd a)) + m0 (ey (Multiplicative.ofAdd b))
    rw [ofAdd_add, map_mul]
    exact hm0A _ (hmem _) _ (hmem _)
  have hlin := u0_tr_lin p f hfc hfa (Multiplicative.toAdd u)
  have hf1 : f 1 = m0 y := by
    show m0 (ey (Multiplicative.ofAdd 1)) = m0 y
    rw [hey1]
  have hfu : f (Multiplicative.toAdd u) = m0 (t * d ^ orderOf (d : F ⧸ W) * t⁻¹) := by
    show m0 (ey (Multiplicative.ofAdd (Multiplicative.toAdd u))) = _
    rw [ofAdd_toAdd, hu]
  have hfz : m0 (t * d ^ orderOf (d : F ⧸ W) * t⁻¹) ≠ 0 := by
    rw [← hfu, hlin, hf1]
    exact mul_ne_zero (u0_tr_iota_ne p _ hu0) hm0y
  have hφVd : φV ⟨d, hdV⟩ ≠ 0 := by
    rw [hval]
    exact hfz
  exact hV _ hVo hdV H3 k φV hdV hH3o hH3le hK3 hE3 hφVd

end

end AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
