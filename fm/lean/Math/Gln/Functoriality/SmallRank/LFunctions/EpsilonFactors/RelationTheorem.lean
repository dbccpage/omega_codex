import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
section
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory.H IsDedekindDomain NumberField Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.X
lemma sum_fiber_eq_zero_of_power_sums_vandermonde {I : Type} [Fintype I] (c f : I → ℂ) (h : ∀ n : ℕ, ∑ i, c i ^ n * f i = 0) (c₀ : ℂ) :
    ∑ i with c i = c₀, f i = 0 := by
  have key : ∀ (s : Finset ℂ) (n : ℕ), ∑ i, c i ^ n * ((∏ d ∈ s, (c i - d)) * f i) = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert a s ha ih =>
      intro n
      have := congrArg₂ (fun u v => u - a * v) (ih (n + 1)) (ih n)
      simp only [mul_sum, ← sum_sub_distrib, mul_zero, sub_zero] at this
      rw [← this]; exact sum_congr rfl fun i _ => by rw [prod_insert ha]; ring
  have := key ((univ.image c).erase c₀) 0
  simp only [pow_zero, one_mul] at this
  rw [← sum_filter_add_sum_filter_not univ (fun i => c i = c₀), sum_eq_zero (s := univ.filter fun i => ¬ c i = c₀)
    (fun i hi => by rw [prod_eq_zero (i := c i) (by simpa using hi) (sub_self _), zero_mul]), add_zero,
    sum_congr rfl (g := fun i => (∏ d ∈ (univ.image c).erase c₀, (c₀ - d)) * f i)
      (fun i hi => by rw [(mem_filter.1 hi).2]), ← mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (prod_ne_zero_iff.2 fun d hd => sub_ne_zero.2 (ne_of_mem_erase hd).symm)
variable {x y : Pt}
lemma fi (h : x.IsLocalExtension y) : (y.W.subgroupOf x.W).FiniteIndex := (weil.sub x y h).2.choose_spec.2.2.2.1
lemma leW (h : x.IsLocalExtension y) : y.W ≤ x.W := fun _ hg => ((E.memW h).1 hg).1
lemma ind_mul (h : x.IsLocalExtension y) {θ : G → ℂ} {u : G} {c : ℂ} (hu : u ∈ x.W)
    (e : ∀ t ∈ x.W, ∀ g, θ (g * (t⁻¹ * u * t)) = c * θ g) (g : G) :
    induceCharacter x.W y.W θ (g * u) = c * induceCharacter x.W y.W θ g := by
  have := fi h
  have : Fintype (x.W ⧸ y.W.subgroupOf x.W) := Fintype.ofFinite _
  by_cases hg : g ∈ x.W
  · rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (mul_mem hg hu), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← e _ t.out.2]; congr 1; simp [mul_assoc]
  · rw [induceCharacter, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ fun k => hg ((mul_mem_cancel_right hu).1 k), mul_zero]
lemma weilCharacter_mul_right (χ : y.Kˣ →* ℂˣ) (u : y.W) (g : G) : chQ y χ (g * u) = χ (weilReciprocityMap y u) * chQ y χ g := by
  by_cases hg : g ∈ y.W
  · lift g to y.W using hg
    rw [← Subgroup.coe_mul, chQ, subgroupExtendByZero_coe, subgroupExtendByZero_coe, map_mul, map_mul, Units.val_mul, mul_comm]
  · rw [chQ, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ fun k => hg ((mul_mem_cancel_right u.2).1 k), mul_zero]
def weilDegreeHom₃ (x : Pt) : x.W →* Multiplicative ℤ := MonoidHom.mk' (fun w => Multiplicative.ofAdd (deg x.k x.P w))
  fun a b => congrArg Multiplicative.ofAdd (weil.mul x a a.2 b b.2)
def weilFrobenius (x : Pt) : x.W := ⟨_, (weil.phi x).1⟩
lemma unr_W {A : Type} [CommGroup A] (l : x.W →* A) (h : ∀ w : x.W, (w : G) ∈ LocalInertiaGroup x.k x.P → l w = 1) (w : x.W) :
    l w = l (weilFrobenius x) ^ (-deg x.k x.P w) := by
  have e : weilDegreeHom₃ x (w * weilFrobenius x ^ deg x.k x.P w) = 1 := by
    rw [map_mul, map_zpow]
    change Multiplicative.ofAdd _ * Multiplicative.ofAdd (deg x.k x.P (Phi x.k x.P)) ^ _ = 1
    rw [(weil.phi x).2.1, ← ofAdd_zsmul, ← ofAdd_add]; simp
  have := h _ ((weil.ker x _ (Subtype.prop _)).1.1 e)
  rwa [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at this
lemma isCh_one_chQ_of_continuous (hc : CFT) {χ : y.Kˣ →* ℂˣ} (h : Continuous χ) : IsCh y.k y.P 1 (chQ y χ) := (ch1 hc y _).2 ⟨χ, h, rfl⟩
lemma om_recL_eq_nrm (hc : CFT) (s) (w : y.W) : (E.om y s (weilReciprocityMap y w) : ℂ) = nrm y.k y.P s w := by
  rw [E.coe_normQuasicharacter, show E.F.od (weilReciprocityMap y w) = _ from ord_weilReciprocityMap hc y w, nrm]; simp
lemma rel_lam (hc : CFT) (hF : T.DelFin) (x : Pt) (I : Type) [Fintype I] (m : I → ℤ) (y : I → Pt)
    (χ : ∀ i, (y i).Kˣ →* ℂˣ) (h : ∀ i, x.IsLocalExtension (y i) ∧ Continuous (χ i))
    (R : ∑ i, (m i : ℂ) • induceCharacter x.W (y i).W (chQ (y i) (χ i)) = 0) : ∃ lam : Pt → ℂ, (∀ y, lam y ≠ 0) ∧
    ∏ i, (lam (y i) * tate (y i) (χ i) (psi (y i)) (sd (y i) (psi (y i)))) ^ m i = 1 := by
  choose M M1 M2 using fun i => rec_small hc (x := y i) (V := (χ i).ker) (by
    obtain ⟨n, hn⟩ := exists_principalUnits_le_ker (χ i) (h i).2
    exact Subgroup.isOpen_mono (H₁ := PrincipalUnits₅ _ n) hn (isOpen_principalUnits₃ _ n))
  obtain ⟨N, hN, nN, l1, l2⟩ := exists_normal_gal_le_gal (show FiniteDimensional ℚ (⨆ i, M i ⊔ (y i).k : Fld) from inferInstance) x.fd
  have l3 : ∀ i, Gal N ≤ Gal (M i) := fun i => l1.trans (Gal_anti (le_sup_left.trans (le_iSup (fun i => M i ⊔ (y i).k) i)))
  have l4 : ∀ i, Gal N ≤ Gal (y i).k := fun i => l1.trans (Gal_anti (le_sup_right.trans (le_iSup (fun i => M i ⊔ (y i).k) i)))
  let y₀ := ptP N hN x.P x.max
  have a0 : x.IsLocalExtension y₀ := ⟨fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) z hz, rfl⟩
  have a : ∀ i, (y i).IsLocalExtension y₀ := fun i => ⟨fun z hz => mem_of_fixed fun g hg => mem_Gal.1 (l4 i hg) z hz, (h i).1.2.symm⟩
  obtain ⟨eW, f, f0, -, df, -⟩ := weil.sub x y₀ a0
  let j : ∀ i, y₀.W →* (y i).W := fun i => Subgroup.inclusion (leW (a i))
  have tr : ∀ i (w : y₀.W), (w : G) ∈ LocalInertiaGroup y₀.k y₀.P → χ i (weilReciprocityMap _ (j i w)) = 1 := fun i w hw =>
    M2 i _ ⟨(a i).2 ▸ hw.1, l4 i hw.2⟩ (l3 i hw.2)
  let z := weilFrobenius y₀
  have zW : (z : G) ∈ x.W := leW a0 z.2
  let c : I → ℂ := fun i => χ i (weilReciprocityMap _ (j i z))
  have r1 : ∀ i g, induceCharacter x.W (y i).W (chQ (y i) (χ i)) (g * z) = c i * induceCharacter x.W (y i).W (chQ (y i) (χ i)) g :=
    fun i => ind_mul (h i).1 zW fun t ht g => by
      have m1 : t⁻¹ * z * t ∈ x.W := mul_mem (mul_mem (inv_mem ht) zW) ht
      have m2 : t⁻¹ * z * t ∈ y₀.W := eW.ge ⟨m1, show _ ∈ Gal N by simpa using nN.conj_mem _ (eW.le z.2).2 t⁻¹⟩
      have d : deg y₀.k y₀.P (t⁻¹ * z * t) = -1 := by
        have := (conj_D weil ((weil.le x).2 ht) z).2
        rw [df _ m2, df _ z.2, mul_right_inj' (by omega)] at this
        exact this.trans (weil.phi y₀).2.1
      have := unr_W (((χ i).comp (weilReciprocityMap _)).comp (j i)) (tr i) ⟨_, m2⟩
      rw [d, neg_neg, zpow_one] at this
      exact (weilCharacter_mul_right (χ i) (j i ⟨_, m2⟩) g).trans (congrArg (fun u : ℂˣ => (u : ℂ) * _) this)
  have r2 : ∀ i (n : ℕ) g, induceCharacter x.W (y i).W (chQ (y i) (χ i)) (g * z ^ n) =
      c i ^ n * induceCharacter x.W (y i).W (chQ (y i) (χ i)) g := fun i n g => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, r1, ih]; ring
  obtain ⟨lam, h1, h2⟩ := hF x N hN
  refine ⟨lam, h1, ?_⟩
  rw [← prod_fiberwise_of_maps_to (t := univ.image c) (g := c) fun i hi => mem_image_of_mem c hi]
  refine prod_eq_one fun c₀ h0 => ?_
  obtain ⟨i₀, -, e0⟩ := mem_image.1 h0
  have c0 : c₀ ≠ 0 := e0 ▸ Units.ne_zero _
  obtain ⟨s, hs⟩ : ∃ s, nrm y₀.k y₀.P s z = c₀ := by
    have lq : Complex.log y₀.q ≠ 0 := by
      rw [← Complex.natCast_log]; exact_mod_cast (Real.log_pos (by exact_mod_cast (weil.phi y₀).2.2.1)).ne'
    refine ⟨-(Complex.log c₀ / Complex.log y₀.q), ?_⟩
    rw [nrm, show deg y₀.k y₀.P z = -1 from (weil.phi y₀).2.1, Complex.cpow_def_of_ne_zero (H.q_ne y₀),
      ← Complex.exp_log c0]
    congr 1; rw [Complex.exp_log c0]; field_simp; simp
  have nr : ∀ i s (w : y₀.W), (E.om (y i) s (weilReciprocityMap _ (j i w)) : ℂ) = nrm y₀.k y₀.P s w := fun i s w => by
    rw [om_recL_eq_nrm hc, (E.liesOver_one_of_le₂ (a i)).nrm weil s w.2]; simp [j]
  have := h2 {i // c i = c₀} (fun i => m i) (fun i => y i) (fun i => χ i * E.om (y i) (-s)) (fun i => ⟨(h i).1,
    fun g hg => (ab_D (h i).1).ge ⟨hg.1, l4 i hg.2⟩, fun w hw => ?_⟩) ?_ s
  · rw [prod_subtype _ (p := fun i => c i = c₀) (by simp), ← this]
    refine prod_congr rfl fun i _ => ?_
    congr 3; ext b
    simp [E.coe_normQuasicharacter, mul_assoc, ← Complex.cpow_add _ _ (H.q_ne _)]
  · have m2 : (w : G) ∈ y₀.W := eW ▸ ⟨leW (h i).1 w.2, hw⟩
    have := unr_W (((χ i * E.om (y i) (-s)).comp (weilReciprocityMap _)).comp (j i)) (fun w hw => Units.ext (by
      simp [tr i w hw, nr, nrm_I weil y₀ _ hw])) ⟨_, m2⟩
    refine this.trans ?_
    rw [show ((χ i * E.om (y i) (-s)).comp (weilReciprocityMap _)).comp (j i) (weilFrobenius y₀) = 1 from Units.ext ?_, one_zpow]
    change c i * (E.om (y i) (-s) (weilReciprocityMap _ (j i z)) : ℂ) = 1
    rw [nr, i.2, ← hs, ← Pi.mul_apply (nrm _ _ s), ← nrm_add weil]; simp
  · funext g
    have := sum_fiber_eq_zero_of_power_sums_vandermonde c (fun i => m i * induceCharacter x.W (y i).W (chQ (y i) (χ i)) g) (fun n => by
      simpa [r2, mul_left_comm] using congrFun R (g * z ^ n)) c₀
    rw [sum_subtype _ (p := fun i => c i = c₀) (F := inferInstance) (by simp)] at this
    simp only [E.character_mul_normQuasicharacter (rec' hc weil), E.induceCharacter_mul_norm (h _).1 (isCh_one_chQ_of_continuous hc (h _).2), Finset.sum_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, ← mul_assoc, ← sum_mul, this, zero_mul, Pi.zero_apply]
end ClassFieldsTheory.X
namespace ClassFieldsTheory
theorem delRel (hc : CFT) (hF : T.DelFin) (hV : T.LocalTransferRelation) : T.DelRel := by
  intro x ψ I _ m y χ χ' ψ' dy g h R
  obtain ⟨a, ha⟩ := X.dual (psi_good x) g
  choose f hf using fun i => (ext x (y i) (h i).1).exists
  let b : ∀ i, (y i).Kˣ := fun i => A.un (f i) a
  have v := hV x I m y χ χ' (fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩) R a b fun i f' hf' => by
    rw [(ext x (y i) (h i).1).unique hf' (hf i)]; rfl
  obtain ⟨lam, l1, l2⟩ := X.rel_lam hc hF x (I × Bool) (fun p => bif p.2 then m p.1 else -m p.1) (fun p => y p.1)
    (fun p => bif p.2 then χ p.1 else χ' p.1) (fun ⟨i, t⟩ => ⟨(h i).1, by
      cases t; exacts [(h i).2.2.1, (h i).2.1]⟩) (by
      rw [← R, Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by simp [sub_eq_add_neg])
  have v' := congrArg (fun u : ℂˣ => (u : ℂ)) v
  rw [Fintype.prod_prod_type] at l2
  simp only [Units.coe_prod, Units.val_one] at v'
  rw [← mul_one (1 : ℂ)]
  nth_rewrite 1 [← v']
  rw [← l2, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i
  have gy : GoodPsi (y i) (ψ' i) := by
    obtain ⟨p, p1, p2⟩ := trGood x (y i) h1 ψ g
    rwa [show ψ' i = p from DFunLike.ext _ _ fun u => (h4 u).trans (p2 u).symm]
  have e : ∀ u, ψ' i u = psi (y i) (b i * u) := fun u => by
    have k := (isExt_iff h1.1).1 (hf i)
    rw [h4, ha, psi_tr h1, tr_eq h1.1 k, tr_eq h1.1 k]
    let _ := (f i).toAlgebra
    rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]; rfl
  have := (psi'.sd (y i) _ (psi_good _)).1
  obtain ⟨c, c0, hc⟩ := X.tate_meas (sd (y i) (psi (y i))) (dy i)
  have n1 := tateNe _ _ _ _ (psi_good (y i)) this h3
  rw [X.tate_psi (psi_good _) gy e h2, X.tate_psi (psi_good _) gy e h3, hc, hc]
  simp only [Fintype.prod_bool, cond_true, cond_false, zpow_neg, ← inv_zpow, ← mul_zpow,
    Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val]
  have := l1 (y i); have := zpow_ne_zero (od (b i)) (H.q_ne (y i))
  congr 1; field_simp
end ClassFieldsTheory
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.X
variable {x y z : Pt} {n : ℕ} {θ : G → ℂ}
def weilInductionAddHom (h : x.IsLocalExtension y) : (G → ℂ) →+ (G → ℂ) := AddMonoidHom.mk' (induceCharacter x.W y.W) fun a b => funext fun g => by
  have := fi h
  have : Fintype (x.W ⧸ y.W.subgroupOf x.W) := Fintype.ofFinite _
  by_cases hg : g ∈ x.W
  · simp [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, finsum_eq_sum_of_fintype, sum_add_distrib]
  · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
def conjRestrictionAddHom (H : Subgroup G) (s : G) : (G → ℂ) →+ (G → ℂ) := AddMonoidHom.mk' (restrictConjCharacter H s) fun a b => funext fun g => by
  by_cases hg : g ∈ H
  · simp [restrictConjCharacter_of_mem hg]
  · simp [restrictConjCharacter_of_not_mem hg]
lemma cls (h : IsCh x.k x.P n θ) {u} (hu : u ∈ x.W) (g) : θ (u⁻¹ * g * u) = θ g :=
  (isWeilCharacter_iff.1 h).cls weil ((weil.le _).2 hu) g
lemma ind_not {S U : Subgroup G} {g} (h : g ∉ S) : induceCharacter S U θ g = 0 := subgroupExtendByZero_of_not_mem _ h
lemma ind_self (h : IsCh x.k x.P n θ) : induceCharacter x.W x.W θ = θ := funext fun g => by
  by_cases hg : g ∈ x.W
  · have R : Reps x.W x.W fun _ : Unit => 1 := ⟨fun _ => one_mem _, fun s hs => ⟨(), by simpa using hs⟩, fun _ _ _ => rfl⟩
    simp [induceCharacter_eq_sum R θ (fun u _ hu => cls h hu) hg]
  · rw [ind_not hg, (isWeilCharacter_iff.1 h).not_mem hg]
lemma isCh_relIndex_mul_indC (h : x.IsLocalExtension y) (hθ : IsCh y.k y.P n θ) : IsCh x.k x.P (y.W.relIndex x.W * n) (induceCharacter x.W y.W θ) :=
  ((isWeilCharacter_iff.1 hθ).ind weil h).isWeilCharacter₂
lemma le_trans' (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) : x.IsLocalExtension z := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
lemma ind_trans (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) (hθ : IsCh z.k z.P n θ) :
    induceCharacter x.W y.W (induceCharacter y.W z.W θ) = induceCharacter x.W z.W θ := funext fun g => by
  by_cases hg : g ∈ x.W
  swap; · rw [ind_not hg, ind_not hg]
  obtain ⟨T, _, r, a⟩ := exists_reps _ _ (fi h)
  obtain ⟨T', _, r', b⟩ := exists_reps _ _ (fi h')
  have R : Reps x.W z.W fun p : T × T' => r p.1 * r' p.2 := ⟨fun p => mul_mem (a.mem _) (leW h (b.mem _)),
    fun s hs => by
      obtain ⟨t, ht⟩ := a.ex s hs
      obtain ⟨t', ht'⟩ := b.ex _ ht
      exact ⟨(t, t'), by simpa [mul_assoc] using ht'⟩, fun ⟨t, t'⟩ ⟨u, u'⟩ e => by
      obtain rfl : t = u := a.inj _ _ (by
        simpa [mul_assoc] using mul_mem (mul_mem (b.mem t') (leW h' e)) (inv_mem (b.mem u')))
      rw [b.inj t' u' (by simpa [mul_assoc] using e)]⟩
  rw [induceCharacter_eq_sum R θ (fun u _ hu => cls hθ hu) hg, induceCharacter_eq_sum a _ (fun u _ hu => cls (isCh_relIndex_mul_indC h' hθ) hu) hg,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  by_cases k : (r t)⁻¹ * g * r t ∈ y.W
  · rw [induceCharacter_eq_sum b θ (fun u _ hu => cls hθ hu) k]; simp [mul_assoc]
  · rw [ind_not k, sum_eq_zero fun t' _ => (isWeilCharacter_iff.1 hθ).not_mem fun e => k ?_]
    simpa [mul_assoc] using mul_mem (mul_mem (b.mem t') (leW h' e)) (inv_mem (b.mem t'))
lemma ind_conj {x' y' : Pt} {s : G} (h : x.IsLocalExtension y) (a : ∀ g, g ∈ x'.W ↔ s⁻¹ * g * s ∈ x.W)
    (b : ∀ g, g ∈ y'.W ↔ s⁻¹ * g * s ∈ y.W) (hθ : IsCh y.k y.P n θ) {n'} (hθ' : IsCh y'.k y'.P n' (restrictConjCharacter y'.W s θ)) :
    restrictConjCharacter x'.W s (induceCharacter x.W y.W θ) = induceCharacter x'.W y'.W (restrictConjCharacter y'.W s θ) := funext fun g => by
  by_cases hg : g ∈ x'.W
  swap; · rw [ind_not hg, restrictConjCharacter_of_not_mem hg]
  obtain ⟨T, _, r, c⟩ := exists_reps _ _ (fi h)
  have R : Reps x'.W y'.W fun t => s * r t * s⁻¹ := ⟨fun t => (a _).2 (by simpa [mul_assoc] using c.mem t),
    fun u hu => (c.ex _ ((a u).1 hu)).imp fun t ht => (b _).2 (by simpa [mul_assoc] using ht),
    fun t t' e => c.inj _ _ (by simpa [mul_assoc] using (b _).1 e)⟩
  rw [restrictConjCharacter_of_mem hg, induceCharacter_eq_sum R _ (fun u _ hu => cls hθ' hu) hg, induceCharacter_eq_sum c _ (fun u _ hu => cls hθ hu) ((a g).1 hg)]
  refine sum_congr rfl fun t _ => ?_
  by_cases k : (s * r t * s⁻¹)⁻¹ * g * (s * r t * s⁻¹) ∈ y'.W
  · rw [restrictConjCharacter_of_mem k]; simp [mul_assoc]
  · rw [restrictConjCharacter_of_not_mem k, (isWeilCharacter_iff.1 hθ).not_mem fun e => k ((b _).2 (by simpa [mul_assoc] using e))]
lemma tr_self (x : Pt) (b : x.K) : x.tr x b = b := by
  rw [tr_eq le_rfl (f := RingHom.id _) ex_id]
  exact Algebra.trace_self_apply b
lemma tr_trans (h : x.IsLocalExtension y) (h' : y.IsLocalExtension z) (b : z.K) : x.tr z b = x.tr y (y.tr z b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le h).ex
  obtain ⟨f', hf'⟩ := (liesOver_inclusion_of_le h').ex
  rw [tr_eq h.1 hf, tr_eq h'.1 hf', tr_eq (h.1.trans h'.1) (f := f'.comp f) (hf'.comp hf)]
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  let _ := (f'.comp f).toAlgebra
  have : IsScalarTower x.K y.K z.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := hf.fin
  have := hf'.fin
  have : Module.Free x.K y.K := Module.Free.of_divisionRing _ _
  have : Module.Free y.K z.K := Module.Free.of_divisionRing _ _
  rw [Algebra.trace_trace]
lemma localTrace_transport {x' y' : Pt} {s σ F τ E} (h : A.Tp x x' s σ F) (h' : A.Tp y y' s τ E) (l : x.IsLocalExtension y) (l' : x'.IsLocalExtension y') (b) :
    x'.tr y' (E b) = F (x.tr y b) := by
  obtain ⟨f, hf⟩ := (liesOver_inclusion_of_le l).ex
  obtain ⟨f', hf'⟩ := (liesOver_inclusion_of_le l').ex
  have e1 := hf'.comp h.ex
  rw [show (inc l'.1).comp σ.toRingHom = τ.toRingHom.comp (inc l.1) from RingHom.ext fun a => Subtype.ext
    ((h.res a).trans (h'.res (inc l.1 a)).symm)] at e1
  rw [tr_eq l'.1 hf', tr_eq l.1 hf]
  let _ := f.toAlgebra
  let _ := f'.toAlgebra
  rw [Algebra.trace_eq_of_equiv_equiv F E (e1.uniq (h'.ex.comp hf)), F.apply_symm_apply]
lemma brauer0_loc (hB : T.Brauer0) (x : Pt) {n} (ρ : x.D →* Mat n ℂ) {N₀ : Fld} (h0 : FiniteDimensional ℚ N₀)
    (h : ∀ g : x.D, (g : G) ∈ Gal N₀ → ρ g = 1) : ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (y : I → Pt)
    (θ : I → G → ℂ), (∀ i, x.IsLocalExtension (y i) ∧ IsCh (y i).k (y i).P 1 (θ i)) ∧
      restrictConjCharacter x.W 1 (ch ρ) - n • triv x.W = ∑ i, m i • (induceCharacter x.W (y i).W (θ i) - induceCharacter x.W (y i).W (triv (y i).W)) := by
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 x.fd
  have := gal_fi hN
  let U := (Gal N).subgroupOf x.D
  let ρ' : x.D ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, _, m, H, χ, e⟩ := hB (x.D ⧸ U) n ρ'
  choose y y1 y2 using fun i => E.exists_sub x hN hn l2 (((H i).comap (QuotientGroup.mk' U)).map x.D.subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, by
      have : (QuotientGroup.mk' U) ⟨g, hg.1⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg.2
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  let j : x.W →* x.D ⧸ U := (QuotientGroup.mk' U).comp (Subgroup.inclusion (weil.le x).2)
  have hj : ∀ i (g : x.W), (g : G) ∈ (y i).W ↔ j g ∈ H i := fun i g => by
    rw [E.memW (y1 i), y2]
    exact ⟨fun ⟨_, a, b, c⟩ => by
      have : a = Subgroup.inclusion (weil.le x).2 g := Subtype.ext c
      subst this; exact b, fun a => ⟨g.2, _, a, rfl⟩⟩
  let c : ∀ i, (H i →* ℂˣ) → (y i).W →* ℂˣ := fun i χ => χ.comp
    ((j.comp (Subgroup.inclusion (leW (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i χ, IsCh (y i).k (y i).P 1 (subgroupExtendByZero₃ fun g => (c i χ g : ℂ)) := fun i χ =>
    ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp (c i χ)), ⟨N, hN, fun g _ b => by
      have : c i χ g = χ 1 := congrArg χ (Subtype.ext ((QuotientGroup.eq_one_iff _).2 b))
      simp [this]⟩, by simp [ch]⟩
  refine ⟨I, inferInstance, m, y, _, fun i => ⟨y1 i, hc i (χ i)⟩, funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  swap; · simp [restrictConjCharacter_of_not_mem hg, ind_not hg, triv, subgroupExtendByZero_of_not_mem _ hg]
  have js : Function.Surjective j := fun t => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨w, hw, e⟩ := weil.dense x N hN d d.2
    exact ⟨⟨w, hw⟩, QuotientGroup.eq.2 e⟩
  have key : ∀ i χ, SymmetricPowerDeduction.indChar (H i) χ (j ⟨g, hg⟩) = induceCharacter x.W (y i).W (subgroupExtendByZero₃ fun g => (c i χ g : ℂ)) g := fun i χ => by
    choose r hr using fun t : (x.D ⧸ U) ⧸ H i => js t.out
    have : Fintype ((x.D ⧸ U) ⧸ H i) := Fintype.ofFinite _
    have R : Reps x.W (y i).W fun t => (r t : G) := ⟨fun t => (r t).2, fun s hs => ⟨j ⟨s, hs⟩,
      (hj i ((r _)⁻¹ * ⟨s, hs⟩)).2 (by
        rw [map_mul, map_inv, hr]; exact QuotientGroup.eq.1 (Quotient.out_eq _))⟩, fun t t' e => by
      have := (hj i ((r t)⁻¹ * r t')).1 e
      rw [map_mul, map_inv, hr, hr, ← QuotientGroup.eq] at this
      simpa using this⟩
    rw [induceCharacter_eq_sum R _ (fun u _ hu g => cls (hc i χ) hu g) hg, SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype]
    refine sum_congr rfl fun t _ => ?_
    have e2 : t.out⁻¹ * j ⟨g, hg⟩ * t.out = j ((r t)⁻¹ * ⟨g, hg⟩ * r t) := by rw [map_mul, map_mul, map_inv, hr]
    have e3 : (r t : G)⁻¹ * g * r t = (((r t)⁻¹ * ⟨g, hg⟩ * r t : x.W) : G) := by simp
    rw [e3]
    generalize (r t)⁻¹ * ⟨g, hg⟩ * r t = u at e2
    generalize t.out⁻¹ * j ⟨g, hg⟩ * t.out = u' at e2
    subst e2
    split_ifs with h3
    · rw [subgroupExtendByZero_of_mem₂ _ ((hj i u).2 h3)]; rfl
    · rw [subgroupExtendByZero_of_not_mem _ (mt (hj i u).1 h3)]
  rw [Pi.sub_apply, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, ch, subgroupExtendByZero_of_mem₂ _ ((weil.le x).2 hg), Finset.sum_apply,
    Pi.smul_apply, triv, subgroupExtendByZero_of_mem₂ _ hg, nsmul_eq_mul, mul_one]
  refine (e (j ⟨g, hg⟩)).symm.trans (sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, zsmul_eq_mul, key, key]; rfl
end ClassFieldsTheory.X
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.X
def Adm (x : Pt) (ψ : AddChar x.K Circle) (y : Pt) (χ χ' : y.Kˣ →* ℂˣ) (ψ' : AddChar y.K Circle)
    (dy : Measure y.K) : Prop :=
  x.IsLocalExtension y ∧ Continuous χ ∧ Continuous χ' ∧ (∀ b, ψ' b = ψ (x.tr y b)) ∧ dy.IsAddHaarMeasure
def Gen (x : Pt) (ψ : AddChar x.K Circle) : Set ((G → ℂ) × Additive ℂˣ) := {p | ∃ y χ χ' ψ' dy,
  Adm x ψ y χ χ' ψ' dy ∧ p.1 = induceCharacter x.W y.W (chQ y χ) - induceCharacter x.W y.W (chQ y χ') ∧
    (p.2.toMul : ℂ) = tate y χ ψ' dy / tate y χ' ψ' dy}
def Val (x : Pt) (ψ : AddChar x.K Circle) (θ : G → ℂ) (z : ℂ) : Prop :=
  ∃ u : ℂˣ, (u : ℂ) = z ∧ (θ, Additive.ofMul u) ∈ AddSubgroup.closure (Gen x ψ)
variable {x y : Pt} {ψ : AddChar x.K Circle} {ψ' : AddChar y.K Circle} {θ θ' : G → ℂ} {z z' : ℂ} {n : ℕ}
  {χ χ' : y.Kˣ →* ℂˣ} {dy : Measure y.K}
lemma Val.ne (h : Val x ψ θ z) : z ≠ 0 := let ⟨u, e, _⟩ := h; e ▸ u.ne_zero
lemma Val.zero : Val x ψ 0 1 := ⟨1, rfl, zero_mem _⟩
lemma Val.add : Val x ψ θ z → Val x ψ θ' z' → Val x ψ (θ + θ') (z * z') := fun ⟨u, a, b⟩ ⟨u', a', b'⟩ =>
  ⟨u * u', by simp [a, a'], add_mem b b'⟩
lemma Val.neg : Val x ψ θ z → Val x ψ (-θ) z⁻¹ := fun ⟨u, a, b⟩ => ⟨u⁻¹, by simp [a], neg_mem b⟩
lemma Val.sub (h : Val x ψ θ z) (h' : Val x ψ θ' z') : Val x ψ (θ - θ') (z / z') := by
  rw [sub_eq_add_neg, div_eq_mul_inv]; exact h.add h'.neg
lemma good_tr (h : x.IsLocalExtension y) (g : GoodPsi x ψ) (e : ∀ b, ψ' b = ψ (x.tr y b)) : GoodPsi y ψ' := by
  obtain ⟨p, p1, p2⟩ := trGood x y h ψ g
  rwa [show ψ' = p from DFunLike.ext _ _ fun u => (e u).trans (p2 u).symm]
lemma Val.gen (g : GoodPsi x ψ) (h : Adm x ψ y χ χ' ψ' dy) :
    Val x ψ (induceCharacter x.W y.W (chQ y χ) - induceCharacter x.W y.W (chQ y χ')) (tate y χ ψ' dy / tate y χ' ψ' dy) :=
  have g' := good_tr h.1 g h.2.2.2.1
  ⟨Units.mk0 _ (div_ne_zero (tateNe _ _ _ _ g' h.2.2.2.2 h.2.1) (tateNe _ _ _ _ g' h.2.2.2.2 h.2.2.1)), rfl,
    AddSubgroup.subset_closure ⟨y, χ, χ', ψ', dy, h, rfl, rfl⟩⟩
lemma Val.induct (Q : (G → ℂ) → ℂ → Prop) (gen : ∀ y χ χ' ψ' dy, Adm x ψ y χ χ' ψ' dy →
      Q (induceCharacter x.W y.W (chQ y χ) - induceCharacter x.W y.W (chQ y χ')) (tate y χ ψ' dy / tate y χ' ψ' dy)) (zero : Q 0 1)
    (add : ∀ a b c d, Q a b → Q c d → Q (a + c) (b * d)) (neg : ∀ a b, Q a b → Q (-a) b⁻¹) (h : Val x ψ θ z) :
    Q θ z := by
  obtain ⟨u, rfl, h⟩ := h
  refine AddSubgroup.closure_induction (p := fun p _ => Q p.1 (p.2.toMul : ℂˣ)) ?_ zero ?_ ?_ h
  · rintro p ⟨y, χ, χ', ψ', dy, a, b, c⟩
    rw [b, c]; exact gen _ _ _ _ _ a
  · exact fun p q _ _ a b => add _ _ _ _ a b
  · exact fun p _ a => by simpa using neg _ _ a
lemma Val.map (L : (G → ℂ) →+ (G → ℂ)) (gen : ∀ w χ χ' ψ'' dw, Adm y ψ' w χ χ' ψ'' dw →
      Val x ψ (L (induceCharacter y.W w.W (chQ w χ) - induceCharacter y.W w.W (chQ w χ'))) (tate w χ ψ'' dw / tate w χ' ψ'' dw))
    (h : Val y ψ' θ z) : Val x ψ (L θ) z :=
  h.induct (fun a b => Val x ψ (L a) b) gen (by simpa using Val.zero)
    (fun _ _ _ _ a b => by simpa using a.add b) fun _ _ a => by simpa using a.neg
lemma Val.uniq (hR : T.DelRel) (g : GoodPsi x ψ) (h : Val x ψ θ z) (h' : Val x ψ θ z') : z = z' := by
  obtain ⟨u, a, b⟩ := h.sub h'
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup, Submodule.mem_span_set'] at b
  obtain ⟨k, m, p, e⟩ := b
  choose y χ χ' ψ' dy h1 h2 h3 using fun i => (p i).2
  have := hR x ψ (Fin k) m y χ χ' ψ' dy g h1 (by
    simpa [Prod.fst_sum, h2, ← Int.cast_smul_eq_zsmul ℂ] using congrArg Prod.fst e)
  rw [← div_eq_one_iff_eq h'.ne, ← a, ← this]
  have := congrArg (fun p => (p.2.toMul : ℂ)) e
  simpa [Prod.snd_sum, toMul_sum, h3] using this.symm
variable (hc : CFT)
include hc
lemma Val.ind (h : x.IsLocalExtension y) (g : GoodPsi x ψ) (e : ∀ b, ψ' b = ψ (x.tr y b)) (v : Val y ψ' θ z) :
    Val x ψ (weilInductionAddHom h θ) z := v.map _ fun w χ χ' ψ'' dw a => by
  rw [map_sub]
  change Val x ψ (induceCharacter _ _ _ - induceCharacter _ _ _) _
  rw [ind_trans h a.1 (isCh_one_chQ_of_continuous hc a.2.1), ind_trans h a.1 (isCh_one_chQ_of_continuous hc a.2.2.1)]
  exact Val.gen g ⟨le_trans' h a.1, a.2.1, a.2.2.1, fun b => by rw [a.2.2.2.1, e, tr_trans h a.1], a.2.2.2.2⟩
section tp
variable {x' : Pt} {s : G} {σ : x.k ≃+* x'.k} {F : x.K ≃+* x'.K}
omit hc in
lemma transport_symm₂ (h : A.Tp x x' s σ F) : A.Tp x' x s⁻¹ σ.symm F.symm := by
  obtain ⟨E, k⟩ := A.exists_localTransport (x := x') (x' := x) (s := s⁻¹) (σ := σ.symm) (fun a => by
    obtain ⟨a, rfl⟩ := σ.surjective a
    rw [h.res]; simp) (by rw [h.pl, inv_smul_smul])
  have := h.ex.comp k.ex
  rw [show σ.toRingHom.comp σ.symm.toRingHom = RingHom.id _ from RingHom.ext fun a => by simp] at this
  rwa [show F.symm = E from RingEquiv.ext fun a => F.symm_apply_eq.2 (DFunLike.congr_fun (ex_id.uniq this) a)]
lemma mem_weilGroup_transport_iff (h : A.Tp x x' s σ F) (g) : g ∈ x'.W ↔ s⁻¹ * g * s ∈ x.W := ⟨fun a => by
  obtain ⟨w, e, -⟩ := (transport_symm₂ h).rc hc ⟨g, a⟩
  simpa [e] using w.2, fun a => by
  obtain ⟨w, e, -⟩ := h.rc hc ⟨_, a⟩
  simpa [e, mul_assoc] using w.2⟩
lemma weilCharacter_transport (h : A.Tp x x' s σ F) (χ : x.Kˣ →* ℂˣ) :
    restrictConjCharacter x'.W s (chQ x χ) = chQ x' (χ.comp (A.un F.symm.toRingHom)) := funext fun g => by
  by_cases hg : g ∈ x'.W
  swap; · rw [restrictConjCharacter_of_not_mem hg, chQ, subgroupExtendByZero_of_not_mem _ hg]
  obtain ⟨w, e, e'⟩ := h.rc hc ⟨_, (mem_weilGroup_transport_iff hc h g).1 hg⟩
  rw [restrictConjCharacter_of_mem hg, chQ, chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ ((mem_weilGroup_transport_iff hc h g).1 hg),
    show (⟨g, hg⟩ : x'.W) = w from Subtype.ext (by simp [e, mul_assoc]), e', MonoidHom.comp_apply]
  congr 2; ext; simp
lemma Val.tp (h : A.Tp x x' s σ F) {φ : AddChar x'.K Circle} (g : GoodPsi x' φ) (e : ∀ a, φ (F a) = ψ a)
    (v : Val x ψ θ z) : Val x' φ (conjRestrictionAddHom x'.W s θ) z := v.map _ fun y χ χ' ψ' dy ⟨a1, a2, a3, a4, a5⟩ => by
  obtain ⟨y', τ, E, l, t⟩ := (transport_symm₂ h).pull a1
  have t' := transport_symm₂ t
  rw [inv_inv] at t'
  have c : Continuous (A.un E.toRingHom) := Units.continuous_map t.ex.1
  have k : ∀ χ : y.Kˣ →* ℂˣ, Continuous χ → restrictConjCharacter x'.W s (induceCharacter x.W y.W (chQ y χ)) =
      induceCharacter x'.W y'.W (chQ y' (χ.comp (A.un E.toRingHom))) ∧ tate y χ ψ' dy =
      tate y' (χ.comp (A.un E.toRingHom)) (ψ'.compAddMonoidHom E.toAddMonoidHom) (dy.map E.symm) := fun χ a => ⟨by
    have := weilCharacter_transport hc t' χ
    rw [ind_conj a1 (mem_weilGroup_transport_iff hc h) (mem_weilGroup_transport_iff hc t') (isCh_one_chQ_of_continuous hc a) (n' := 1) (by rw [this]; exact isCh_one_chQ_of_continuous hc (a.comp c)), this]; rfl,
    (tate_transport E.symm t'.ex.1 t.ex.1 t'.val t'.q a (a.comp c) (fun b => congrArg χ (Units.ext (by simp)))
      fun b => by simp).symm⟩
  rw [map_sub]
  change Val x' φ (restrictConjCharacter _ _ _ - restrictConjCharacter _ _ _) _
  rw [(k χ a2).1, (k χ' a3).1, (k χ a2).2, (k χ' a3).2]
  refine Val.gen g ⟨l, a2.comp c, a3.comp c, fun b => ?_,
    E.symm.toAddEquiv.isAddHaarMeasure_map dy t'.ex.1 t.ex.1⟩
  obtain ⟨b, rfl⟩ := E.symm.surjective b
  rw [localTrace_transport h t' a1 l, e, ← a4]; simp
end tp
omit hc in
lemma triv_eq (x : Pt) : triv x.W = chQ x 1 := rfl
omit hc in
lemma ex_gen (g : GoodPsi x ψ) (h : x.IsLocalExtension y) (a : Continuous χ) (b : Continuous χ') :
    ∃ z, Val x ψ (induceCharacter x.W y.W (chQ y χ) - induceCharacter x.W y.W (chQ y χ')) z := by
  obtain ⟨p, -, p2⟩ := trGood x y h ψ g
  obtain ⟨dy, d, -⟩ := exists_haar y one_pos
  exact ⟨_, Val.gen g ⟨h, a, b, p2, d⟩⟩
def Sp (x : Pt) (ψ : AddChar x.K Circle) : AddSubgroup (G → ℂ) where
  carrier := {θ | ∃ z, Val x ψ θ z}
  zero_mem' := ⟨_, Val.zero⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  neg_mem' := fun ⟨_, a⟩ => ⟨_, a.neg⟩
lemma ex_val (hB : T.Brauer0) (g : GoodPsi x ψ) (h : IsCh x.k x.P n θ) : ∃ z, Val x ψ (θ - n • triv x.W) z := by
  have c1 : ∀ y : Pt, Continuous (1 : y.Kˣ →* ℂˣ) := fun _ => continuous_const
  have key : ∃ n : ℕ, θ 1 = n ∧ θ - n • triv x.W ∈ Sp x ψ := by
    rw [← (isWeilCharacter_iff.1 h).dec weil]
    refine Multiset.sum_induction (fun θ : G → ℂ => ∃ n : ℕ, θ 1 = n ∧ θ - n • triv x.W ∈ Sp x ψ) _
      (fun a b ⟨n, a1, a2⟩ ⟨m, b1, b2⟩ => ⟨n + m, by simp [a1, b1], ?_⟩) ⟨0, by simp, by simp⟩ fun _ h => ?_
    · convert add_mem a2 b2 using 1; rw [add_smul]; abel
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨n, ρ, N, t, h1, h2, e⟩ := a.1.art weil
    obtain ⟨I, _, m, y, η, k1, k2⟩ := brauer0_loc hB x ρ h1 h2
    rw [e, mul_assoc, ← nrm_add weil]
    generalize (t * Complex.I + a.2 : ℂ) = s
    refine ⟨n, by simp [restrictConjCharacter_of_mem (one_mem x.W), ch, subgroupExtendByZero_of_mem₂ _ (one_mem x.D), nrm_I weil x s (one_mem _),
      show (⟨1, one_mem x.D⟩ : x.D) = 1 from rfl], ?_⟩
    rw [show restrictConjCharacter x.W 1 (ch ρ) * nrm x.k x.P s - n • triv x.W = (restrictConjCharacter x.W 1 (ch ρ) - n • triv x.W) * nrm x.k x.P s +
      n • (triv x.W * nrm x.k x.P s - triv x.W) by simp only [nsmul_eq_mul]; ring, k2, sum_mul]
    refine add_mem (sum_mem fun i _ => ?_) (nsmul_mem ?_ _)
    · obtain ⟨χ, c, e⟩ := (ch1 hc _ _).1 (k1 i).2
      rw [smul_mul_assoc, sub_mul, ← E.induceCharacter_mul_norm (k1 i).1 (k1 i).2, ← E.induceCharacter_mul_norm (k1 i).1 (E.isCh_one_triv _), e, triv_eq,
        ← E.character_mul_normQuasicharacter (rec' hc weil), ← E.character_mul_normQuasicharacter (rec' hc weil)]
      exact zsmul_mem (ex_gen g (k1 i).1 (c.mul (E.continuous_normQuasicharacter s)) ((c1 _).mul (E.continuous_normQuasicharacter s))) _
    · have c : Continuous (1 * E.om x s : x.Kˣ →* ℂˣ) := (c1 x).mul (E.continuous_normQuasicharacter s)
      have := ex_gen g ⟨le_rfl, rfl⟩ c (c1 x)
      rwa [ind_self (isCh_one_chQ_of_continuous hc c), ind_self (isCh_one_chQ_of_continuous hc (c1 x)),
        E.character_mul_normQuasicharacter (rec' hc weil)] at this
  obtain ⟨m, a, b⟩ := key
  obtain rfl : n = m := Nat.cast_inj.1 ((isWeilCharacter_iff.1 h).one.symm.trans a)
  exact b
end ClassFieldsTheory.X
end
end
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.X
def eD : EpsFun := fun x ψ dx θ =>
  tate x 1 ψ dx ^ ⌊(θ 1).re⌋₊ * Classical.epsilon (Val x ψ (θ - ⌊(θ 1).re⌋₊ • triv x.W))
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {θ : G → ℂ} {z : ℂ} {n : ℕ}
lemma c1 (y : Pt) : Continuous (1 : y.Kˣ →* ℂˣ) := continuous_const
lemma eD_eq_tate_pow_mul (hR : T.DelRel) (g : GoodPsi x ψ) (h : IsCh x.k x.P n θ) (v : Val x ψ (θ - n • triv x.W) z) (dx) :
    eD x ψ dx θ = tate x 1 ψ dx ^ n * z := by
  rw [eD, (isWeilCharacter_iff.1 h).one, Complex.natCast_re, Nat.floor_natCast,
    Val.uniq hR g (Classical.epsilon_spec (p := Val x ψ (θ - n • triv x.W)) ⟨z, v⟩) v]
lemma isEpsilon_deligneEpsilon (hc : CFT) (hR : T.DelRel) (hB : T.Brauer0) : IsEps eD where
  ne x ψ dx n θ g d h := by
    obtain ⟨z, v⟩ := ex_val hc hB g h
    rw [eD_eq_tate_pow_mul hR g h v]
    exact mul_ne_zero (pow_ne_zero _ (tateNe _ _ _ _ g d (c1 x))) v.ne
  iso x P' hP' ho' ψ dx n θ s hs e g d h := by
    obtain ⟨z, v⟩ := ex_val hc hB g h
    have t : A.Tp x (mvP x P' hP' ho') s (RingEquiv.refl _) (RingEquiv.refl _) :=
      ⟨fun a => (mem_Gal.1 hs a a.2).symm, e, ex_id⟩
    have v' := v.tp hc t (φ := ψ) g fun _ => rfl
    rw [map_sub, map_nsmul, triv_eq, show conjRestrictionAddHom _ s (chQ x 1) = _ from weilCharacter_transport hc t 1] at v'
    have o : WeilDeligneTheory.Ov x (mvP x P' hP' ho') s := ⟨le_rfl, hs, e⟩
    rw [eD_eq_tate_pow_mul hR g h v, eD_eq_tate_pow_mul (x := mvP x P' hP' ho') hR g (o.res weil (isWeilCharacter_iff.1 h)).isWeilCharacter₂ v']
    congr 2
    unfold tate
    rw [H.q_eq, H.q_eq]; rfl
  add x ψ dx n n' θ θ' g d h h' := by
    obtain ⟨z, v⟩ := ex_val hc hB g h
    obtain ⟨z', v'⟩ := ex_val hc hB g h'
    rw [eD_eq_tate_pow_mul hR g h v, eD_eq_tate_pow_mul hR g h' v', eD_eq_tate_pow_mul hR g ((isWeilCharacter_iff.1 h).add (isWeilCharacter_iff.1 h')).isWeilCharacter₂ (z := z * z') (by
      convert v.add v' using 1; rw [add_smul]; abel)]
    ring
  meas x ψ dx n θ a g d h _ := by
    obtain ⟨z, v⟩ := ex_val hc hB g h
    rw [eD_eq_tate_pow_mul hR g h v, eD_eq_tate_pow_mul hR g h v, tate_smul]; ring
  ind x y ψ ψ' dx dy n θ θ' l g e d d' h h' := by
    have g' := good_tr l g e
    obtain ⟨z, v⟩ := ex_val hc hB g' h
    obtain ⟨z', v'⟩ := ex_val hc hB g' h'
    obtain ⟨u, w⟩ := ex_val hc hB g (isCh_relIndex_mul_indC l h)
    obtain ⟨u', w'⟩ := ex_val hc hB g (isCh_relIndex_mul_indC l h')
    have a := (v.sub v').ind hc l g e
    have b := w.sub w'
    rw [sub_sub_sub_cancel_right] at a b
    rw [map_sub] at a
    have := (div_eq_div_iff v'.ne w'.ne).1 (Val.uniq hR g a b)
    rw [eD_eq_tate_pow_mul hR g' h v, eD_eq_tate_pow_mul hR g' h' v', eD_eq_tate_pow_mul hR g (isCh_relIndex_mul_indC l h) w, eD_eq_tate_pow_mul hR g (isCh_relIndex_mul_indC l h') w']
    linear_combination -(tate x 1 ψ dx ^ (y.W.relIndex x.W * n) * tate y 1 ψ' dy ^ n) * this
  one x ψ dx χ g d h := by
    have v := Val.gen g (χ := χ) (χ' := 1) (ψ' := ψ) (dy := dx) ⟨⟨le_rfl, rfl⟩, h, c1 x, fun b => by rw [tr_self], d⟩
    rw [ind_self (isCh_one_chQ_of_continuous hc h), ind_self (isCh_one_chQ_of_continuous hc (c1 x)), ← triv_eq, ← one_nsmul (triv x.W)] at v
    rw [eD_eq_tate_pow_mul hR g (isCh_one_chQ_of_continuous hc h) v, pow_one, mul_div_cancel₀ _ (tateNe _ _ _ _ g d (c1 x))]
lemma eps_eq (hc : CFT) {e : EpsFun} (he : IsEps e) (g : GoodPsi x ψ) (d : dx.IsAddHaarMeasure)
    (h : IsCh x.k x.P n θ) (v : Val x ψ (θ - n • triv x.W) z) : e x ψ dx θ = tate x 1 ψ dx ^ n * z := by
  have ne : ∀ {θ}, E.Ch x θ → e x ψ dx θ ≠ 0 := fun ⟨_, a⟩ => he.ne x ψ dx _ _ g d a
  have add : ∀ {θ θ'}, E.Ch x θ → E.Ch x θ' → e x ψ dx (θ + θ') = e x ψ dx θ * e x ψ dx θ' :=
    fun ⟨_, a⟩ ⟨_, b⟩ => he.add x ψ dx _ _ _ _ g d a b
  have tr : ∀ n : ℕ, E.Ch x (n • triv x.W) ∧ e x ψ dx (n • triv x.W) = tate x 1 ψ dx ^ n := fun n => by
    induction n with
    | zero =>
      have := add E.Ch.zero E.Ch.zero
      rw [add_zero] at this
      exact ⟨by simpa using E.Ch.zero, by simpa using (mul_eq_left₀ (ne E.Ch.zero)).1 this.symm⟩
    | succ n ih =>
      rw [succ_nsmul, add ih.1 ⟨_, E.isCh_one_triv x⟩, ih.2, pow_succ, ← he.one x ψ dx 1 g d (c1 x)]
      exact ⟨ih.1.add ⟨_, E.isCh_one_triv x⟩, rfl⟩
  obtain ⟨A, B, a, b, e1, e2⟩ := v.induct (fun θ z => ∃ A B, E.Ch x A ∧ E.Ch x B ∧ θ = A - B ∧
    e x ψ dx A = z * e x ψ dx B) (fun y χ χ' ψ' dy ⟨a1, a2, a3, a4, a5⟩ => ⟨_, _, ⟨_, isCh_relIndex_mul_indC a1 (isCh_one_chQ_of_continuous hc a2)⟩,
      ⟨_, isCh_relIndex_mul_indC a1 (isCh_one_chQ_of_continuous hc a3)⟩, rfl, by
      have g' := good_tr a1 g a4
      have := he.ind x y ψ ψ' dx dy 1 _ _ a1 g a4 d a5 (isCh_one_chQ_of_continuous hc a2) (isCh_one_chQ_of_continuous hc a3)
      rw [he.one _ _ _ _ g' a5 a2, he.one _ _ _ _ g' a5 a3] at this
      rw [div_mul_eq_mul_div, eq_div_iff (tateNe _ _ _ _ g' a5 a3), this, mul_comm]⟩)
    ⟨0, 0, .zero, .zero, by simp, by simp⟩
    (fun _ _ _ _ ⟨A, B, a, b, c, k⟩ ⟨A', B', a', b', c', k'⟩ => ⟨A + A', B + B', a.add a', b.add b', by
      rw [c, c']; abel, by rw [add a a', add b b', k, k']; ring⟩)
    fun _ u ⟨A, B, a, b, c, k⟩ => ⟨B, A, b, a, by rw [c, neg_sub], by
      rw [k, inv_mul_cancel_left₀ (left_ne_zero_of_mul (k ▸ ne a))]⟩
  have := congrArg (e x ψ dx) (sub_eq_sub_iff_add_eq_add.1 e1)
  rw [add ⟨_, h⟩ b, add a (tr n).1, (tr n).2, e2] at this
  exact mul_right_cancel₀ (ne b) (by linear_combination this)
end ClassFieldsTheory.X
namespace ClassFieldsTheory
theorem deligneEpsilonExistence_of_relation (hc : CFT) (hR : T.DelRel) (hB : T.Brauer0) : DeligneEpsilonExistsUnique₂ :=
  ⟨⟨_, X.isEpsilon_deligneEpsilon hc hR hB⟩, fun _ _ he he' _ _ _ _ _ g d h =>
    let ⟨_, v⟩ := X.ex_val hc hB g h; (X.eps_eq hc he g d h v).trans (X.eps_eq hc he' g d h v).symm⟩
theorem deligneEpsilonExistence_of_finite_level (hc : CFT) (hF : T.DelFin) (hV : T.LocalTransferRelation) (hB : T.Brauer0) : DeligneEpsilonExistsUnique₂ := deligneEpsilonExistence_of_relation hc (delRel hc hF hV) hB
end ClassFieldsTheory
end
end
section
open scoped Classical
open WeilDeligneTheory Finset MulAction Subgroup
noncomputable section
namespace ClassFieldsTheory.D
def Eig (F : ℕ → ℂ) (p : ℂ) : Prop := ∃ M : Multiset ℂ, (∀ n, F n = (M.map (· ^ n)).sum) ∧ M.prod = p
lemma ps_inj {M M' : Multiset ℂ} (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' :=
  multiset_map_sum_injective ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective)
    (funext fun k => (multiset_map_sum_apply₃ ..).trans ((h k.toAdd).trans (multiset_map_sum_apply₃ ..).symm))
lemma Eig.uniq {F p p'} (h : Eig F p) (h' : Eig F p') : p = p' := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', a', rfl⟩ := h'
  rw [ps_inj fun k => (a k).symm.trans (a' k)]
lemma Eig.congr {F F' p} (h : Eig F p) (e : ∀ n, F' n = F n) : Eig F' p := (funext e : F' = F) ▸ h
lemma eig_cyc {f : ℕ} (hf : 0 < f) (α : ℂ) :
    Eig (fun k => if f ∣ k then f * α ^ (k / f) else 0) ((-1) ^ (f + 1) * α) := by
  have : ∃ m : Multiset ℂ, m.card = f ∧
      ∀ k, (m.map (· ^ k)).sum = if f ∣ k then f * α ^ (k / f) else 0 := by
    obtain ⟨β, rfl⟩ := IsAlgClosed.exists_pow_nat_eq α hf
    have hω := Complex.isPrimitiveRoot_exp f hf.ne'
    generalize Complex.exp _ = ω at hω
    refine ⟨(range f).val.map fun i => ω ^ i * β, by simp, fun j => Eq.symm ?_⟩
    rw [Multiset.map_map]
    show _ = ∑ i ∈ range f, (ω ^ i * β) ^ j
    simp only [mul_pow, ← sum_mul, pow_right_comm ω _ j]
    split_ifs with e
    · rw [(hω.pow_eq_one_iff_dvd j).2 e, ← pow_mul, Nat.mul_div_cancel' e]; simp
    · have := mul_geom_sum (ω ^ j) f
      rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at this
      rw [this.resolve_left (mt (hω.pow_eq_one_iff_dvd j).1 e), zero_mul]
  obtain ⟨m, c, h⟩ := this
  refine ⟨m, fun k => (h k).symm, ?_⟩
  have := E.prod_neg_mul_eq_of_power_sums hf α m h 1
  simp only [mul_one, one_pow] at this
  rw [Multiset.prod_map_neg, c] at this
  have e : ((-1 : ℂ) ^ f) * (-1) ^ f = 1 := by rw [← mul_pow]; simp
  calc m.prod = (-1) ^ f * ((-1) ^ f * m.prod) := by rw [← mul_assoc, e, one_mul]
    _ = _ := by rw [this]; ring
lemma Eig.add {F F' p p'} (h : Eig F p) (h' : Eig F' p') : Eig (F + F') (p * p') := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', a', rfl⟩ := h'
  exact ⟨M + M', fun n => by simp [a, a'], by simp⟩
lemma eig_zero : Eig 0 1 := ⟨0, fun n => by simp, by simp⟩
lemma eig_sum {J : Type} (s : Finset J) {F : J → ℕ → ℂ} {p : J → ℂ} (h : ∀ j ∈ s, Eig (F j) (p j)) :
    Eig (fun n => ∑ j ∈ s, F j n) (∏ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => exact eig_zero
  | insert a s ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Eig.nsmul {F p} (h : Eig F p) (k : ℕ) : Eig (fun n => k • F n) (p ^ k) := by
  simpa using eig_sum (range k) fun _ _ => h
lemma Eig.tw {F p} (h : Eig F p) {d : ℕ} (hd : F 0 = d) (c : ℂ) : Eig (fun n => F n * c ^ n) (p * c ^ d) := by
  obtain ⟨M, a, rfl⟩ := h
  have : M.card = d := by simpa [hd, eq_comm] using a 0
  refine ⟨M.map (· * c), fun n => ?_, by simp [Multiset.prod_map_mul, this]⟩
  simp [a, mul_pow, Multiset.sum_map_mul_right]
lemma prod_zpow_eq_one_iff {I : Type} [Fintype I] (m : I → ℤ) {p : I → ℂ} (h0 : ∀ i, p i ≠ 0) :
    ∏ i, p i ^ m i = 1 ↔ ∏ i, p i ^ (m i).toNat = ∏ i, p i ^ (-m i).toNat := by
  rw [← div_eq_one_iff_eq (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (h0 i)), ← prod_div_distrib]
  refine Eq.congr_left (prod_congr rfl fun i _ => ?_)
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (h0 i), Int.toNat_sub_toNat_neg]
lemma sum_toNat_smul_eq_sum_neg_toNat_smul {I : Type} [Fintype I] (m : I → ℤ) {x : I → ℂ} (h : ∑ i, (m i : ℂ) * x i = 0) :
    ∑ i, (m i).toNat • x i = ∑ i, (-m i).toNat • x i := by
  rw [← sub_eq_zero, ← sum_sub_distrib, ← h]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ← sub_mul, ← Int.cast_natCast, ← Int.cast_natCast (-m i).toNat,
    ← Int.cast_sub, Int.toNat_sub_toNat_neg]
lemma eig_rel {I : Type} [Fintype I] (m : I → ℤ) {F : I → ℕ → ℂ} {p : I → ℂ} (h : ∀ i, Eig (F i) (p i))
    (h0 : ∀ i, p i ≠ 0) (e : ∀ n, ∑ i, (m i : ℂ) * F i n = 0) : ∏ i, p i ^ m i = 1 :=
  (prod_zpow_eq_one_iff m h0).2 ((eig_sum _ fun i _ => (h i).nsmul _).uniq
    ((eig_sum _ fun i _ => (h i).nsmul _).congr fun n => sum_toNat_smul_eq_sum_neg_toNat_smul m (e n)))

theorem det_induced_eq_transfer_mul {Γ : Type} [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] (g : Γ) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ χ : H →* ℂˣ, Eig (fun n => SymmetricPowerDeduction.indChar H χ (g ^ n)) (MonoidHom.transfer χ g * c) := by
  let := H.fintypeQuotientOfFiniteIndex
  let l := fun q : orbitRel.Quotient (zpowers g) (Γ ⧸ H) => Function.minimalPeriod (g • ·) q.out
  have l0 : ∀ q, 0 < l q := fun q => (minimalPeriod_pos g q.out).pos
  refine ⟨∏ q, (-1) ^ (l q + 1), prod_ne_zero_iff.2 fun _ _ => by simp, fun χ => ?_⟩
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Units.coe_prod, ← prod_mul_distrib]
  simp only [mul_comm _ ((-1 : ℂ) ^ _)]
  refine (eig_sum _ fun q _ => eig_cyc (l0 q) _).congr fun n => ?_
  let F := fun x : Γ => if h : x ∈ H then (χ ⟨x, h⟩ : ℂ) else 0
  have hF : ∀ (u : H) x, F ((u : Γ)⁻¹ * x * u) = F x := fun u x => by
    by_cases hx : x ∈ H
    · have h2 : (u : Γ)⁻¹ * x * u ∈ H := mul_mem (mul_mem (inv_mem u.2) hx) u.2
      simp only [F, dif_pos hx, dif_pos h2]
      rw [show (⟨_, h2⟩ : H) = u⁻¹ * ⟨x, hx⟩ * u from rfl, map_mul, map_mul, mul_right_comm]; simp
    · rw [show F x = 0 from dif_neg hx]
      exact dif_neg fun h => hx (by simpa [mul_assoc] using mul_mem (mul_mem u.2 h) (inv_mem u.2))
  show ∑ᶠ x : Γ ⧸ H, F (x.out⁻¹ * g ^ n * x.out) = _
  rw [finsum_eq_sum_of_fintype, ← (quotientEquivSigmaZMod H g).symm.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  have : ∀ k : ZMod (l q), F (((quotientEquivSigmaZMod H g).symm ⟨q, k⟩).out⁻¹ * g ^ n *
      ((quotientEquivSigmaZMod H g).symm ⟨q, k⟩).out) = F (q.out.out⁻¹ * g ^ n * q.out.out) := fun k => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H (g ^ (k.cast : ℤ) * q.out.out)
    rw [quotientEquivSigmaZMod_symm_apply, ← Quotient.coe_smul_out, smul_eq_mul, hu,
      ← hF u (q.out.out⁻¹ * g ^ n * q.out.out)]
    congr 1; group
  simp only [this, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs with e
  · obtain ⟨j, rfl⟩ := e
    have h1 := QuotientGroup.out_conj_pow_minimalPeriod_mem H g q.out
    have h2 : q.out.out⁻¹ * g ^ (l q * j) * q.out.out = (q.out.out⁻¹ * g ^ l q * q.out.out) ^ j := by
      rw [pow_mul]; simpa using (conj_pow (a := q.out.out⁻¹) (b := g ^ l q) (i := j)).symm
    rw [h2, Nat.mul_div_cancel_left _ (l0 q), ← Units.val_pow_eq_pow_val, ← map_pow]
    exact congrArg _ (dif_pos (pow_mem h1 j))
  · rw [show F _ = 0 from dif_neg fun h => e ?_, mul_zero]
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, Quotient.mk_smul_out,
      eq_comm, pow_smul_eq_iff_minimalPeriod_dvd] at h
    exact h

theorem prod_epsilon_zpow_eq_one_of_functionalEquation {I : Type} [Fintype I] (m : I → ℤ) {f g e A B : I → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i))
    (hg : ∀ i, Differentiable ℂ (g i)) (he : ∀ i, Differentiable ℂ (e i)) (e0 : ∀ i s, e i s ≠ 0)
    (h1 : ∀ i s, 1 < s.re → f i s = s * (1 - s) * A i s ∧ g i s = s * (1 - s) * B i s ∧ A i s ≠ 0 ∧ B i s ≠ 0)
    (h2 : ∀ s, 1 < s.re → ∏ i, A i s ^ m i = 1 ∧ ∏ i, B i s ^ m i = 1)
    (h3 : ∀ i s, f i s = e i s * g i (1 - s)) (s : ℂ) : ∏ i, e i s ^ m i = 1 := by
  have id : ∀ {u v : ℂ → ℂ}, Differentiable ℂ u → Differentiable ℂ v → (∀ s, 1 < s.re → u s = v s) →
      ∀ s, u s = v s := fun hu hv h => congrFun
    (AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (Complex.analyticOnNhd_univ_iff_differentiable.2 hu)
      (Complex.analyticOnNhd_univ_iff_differentiable.2 hv)
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)) h))
  let a := ∑ i, (m i).toNat
  let b := ∑ i, (-m i).toNat
  have k : ∀ {f A : I → ℂ → ℂ}, (∀ i, Differentiable ℂ (f i)) → (∀ s, 1 < s.re →
      (∀ i, f i s = s * (1 - s) * A i s ∧ A i s ≠ 0) ∧ ∏ i, A i s ^ m i = 1) → ∀ s,
      (∏ i, f i s ^ (m i).toNat) * (s * (1 - s)) ^ b = (∏ i, f i s ^ (-m i).toNat) * (s * (1 - s)) ^ a :=
    fun hf h => id (by fun_prop) (by fun_prop) fun s hs => by
      obtain ⟨x, y⟩ := h s hs
      simp only [fun i => (x i).1, mul_pow _ (_ : ℂ) (Int.toNat _), prod_mul_distrib, prod_pow_eq_pow_sum,
        (prod_zpow_eq_one_iff m fun i => (x i).2).1 y]
      simp only [← mul_pow]; ring
  have kf := k hf fun s hs => ⟨fun i => ⟨(h1 i s hs).1, (h1 i s hs).2.2.1⟩, (h2 s hs).1⟩
  have kg := k hg fun s hs => ⟨fun i => ⟨(h1 i s hs).2.1, (h1 i s hs).2.2.2⟩, (h2 s hs).2⟩
  rw [prod_zpow_eq_one_iff m fun i => e0 i s]
  have := id (u := fun s => ∏ i, e i (1 - s) ^ (m i).toNat) (v := fun s => ∏ i, e i (1 - s) ^ (-m i).toNat)
    (by fun_prop) (by fun_prop) (fun s hs => ?_) (1 - s)
  · simpa using this
  have u0 : s * (1 - s) ≠ 0 := mul_ne_zero (fun e => by simp [e] at hs; linarith)
    fun e => by rw [← sub_eq_zero.1 e] at hs; simp at hs
  have x := kf (1 - s)
  simp only [h3, sub_sub_cancel, mul_pow (e _ _), prod_mul_distrib, mul_comm (1 - s), mul_assoc] at x
  rw [← kg s] at x
  exact mul_right_cancel₀ (mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by
    rw [(h1 i s hs).2.1]; exact mul_ne_zero u0 (h1 i s hs).2.2.2)) (pow_ne_zero _ u0)) x
end ClassFieldsTheory.D
end
end
section
open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace ClassFieldsTheory.H
variable {k : Fld} [NumberField k]
abbrev LocalFunctionFamily₂ (k : Fld) [NumberField k] : Type := ∀ v : Pl k, (ptV k v).K → ℂ
abbrev mu (v : Pl k) : Measure (ptV k v).K := sd (ptV k v) (ps v)
instance (v : Pl k) : (mu v).IsAddHaarMeasure := (psi'.sd _ _ (psi_good _)).1
def IsIntegerIndicatorAlmostEverywhere (φ : LocalFunctionFamily₂ k) : Prop := ∀ᶠ v in cofinite, φ v = ind 0
def LocalFunctionProduct₂ (φ : LocalFunctionFamily₂ k) (q : k) : ℂ := ∏' v, φ v (al v q)
def hat (φ : LocalFunctionFamily₂ k) : LocalFunctionFamily₂ k := fun v y => ∫ z, φ v z * ps v (z * y) ∂mu v
def vol (v : Pl k) : ℝ := (mu v).real (ptV k v).O
def Cst (k : Fld) [NumberField k] : ℝ := (√|(discr k : ℝ)| * ∏ᶠ v : Pl k, vol v)⁻¹
lemma ex_fin {p : Pl k → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ T : Finset (Pl k), ∀ v ∉ T, p v :=
  ⟨(eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
lemma vol_one {v : Pl k} (h : nPsi (ptV k v) (ps v) = 0) : vol v = 1 := by
  rw [vol, (psi'.sd _ _ (psi_good _)).2, h]; simp
lemma cst_pos : 0 < Cst k := inv_pos.2 (mul_pos (Real.sqrt_pos.2 (by simpa using discr_ne_zero k))
  (finprod_induction _ one_pos (fun _ _ => mul_pos) fun _ => vol_pos))
variable {φ : LocalFunctionFamily₂ k}
lemma indicator_zero_eq_one_of_valuation_le_one {x : Pt} {y : x.K} (h : Valued.v y ≤ 1) : ind 0 y = 1 := if_pos h
lemma localFunctionProduct_eq_finset_prod₂ {q : k} {T : Finset (Pl k)} (h : ∀ v ∉ T, φ v = ind 0 ∧ Valued.v (al v q) ≤ 1) :
    LocalFunctionProduct₂ φ q = ∏ v ∈ T, φ v (al v q) := tprod_eq_prod fun v hv => by rw [(h v hv).1, indicator_zero_eq_one_of_valuation_le_one (h v hv).2]
lemma hasProd_localFunctionProduct₂ (h : IsIntegerIndicatorAlmostEverywhere φ) (q : k) : HasProd (fun v => φ v (al v q)) (LocalFunctionProduct₂ φ q) := by
  obtain ⟨T, hT⟩ := ex_fin (h.and (valuation_toCompletion_eventually_le_one q))
  exact (multipliable_of_ne_finset_one (s := T) fun v hv => by rw [(hT v hv).1, indicator_zero_eq_one_of_valuation_le_one (hT v hv).2]).hasProd
lemma localFunctionProduct_eq_zero₂ {q : k} (v : Pl k) (h : φ v (al v q) = 0) : LocalFunctionProduct₂ φ q = 0 :=
  (hasProd_zero_of_exists_eq_zero ⟨v, h⟩).tprod_eq
lemma hat_ind {v} (h : φ v = ind 0) (h' : nPsi (ptV k v) (ps v) = 0) : hat φ v = ind 0 := by
  funext y
  rw [hat, h, int_ind_psi (psi_good _), h', ← vol, vol_one h']; simp
lemma IsIntegerIndicatorAlmostEverywhere.hat (h : IsIntegerIndicatorAlmostEverywhere φ) : IsIntegerIndicatorAlmostEverywhere (hat φ) := (h.and (psi'.ae k)).mono fun _ h => hat_ind h.1 h.2
def HasLevelAtAllPlaces (N : ℕ) (φ : LocalFunctionFamily₂ k) : Prop := ∀ v, (∀ y h, Valued.v h ≤ Valued.v (al v N) → φ v (y + h) = φ v y) ∧
  ∀ y, φ v y ≠ 0 → Valued.v (al v N * y) ≤ 1
lemma exists_hasLevelAtAllPlaces (h : IsIntegerIndicatorAlmostEverywhere φ) (hl : ∀ v, ∃ m, HasSupportAndPeriodLevel m (φ v)) : ∃ N, 0 < N ∧ HasLevelAtAllPlaces N φ := by
  obtain ⟨S, hS⟩ := ex_fin h
  choose m hm using hl
  obtain ⟨N, N0, hN⟩ := exists_level S m
  refine ⟨N, N0, fun v => ?_⟩
  obtain ⟨m, h1, h2⟩ : ∃ m, HasSupportAndPeriodLevel m (φ v) ∧ Valued.v (al v N) ≤ exp (-m) := by
    by_cases hv : v ∈ S
    · exact ⟨_, hm v, hN v hv⟩
    · exact ⟨0, by rw [hS v hv]; exact hasLevel_indicator₂ 0, valuation_toCompletion_natCast_le_one v N⟩
  exact ⟨fun y a ha => h1.1 y a (ha.trans h2), fun y hy => mul_le_exp (k := 0) h2 (h1.2 y hy) (by simp)⟩
lemma HasLevelAtAllPlaces.lev {N : ℕ} (h : HasLevelAtAllPlaces N φ) (N0 : 0 < N) : Lev N (LocalFunctionProduct₂ φ) := by
  refine ⟨N0, fun q hq => int_of fun v => ?_, fun q a => ?_⟩
  · rw [map_mul]; exact (h v).2 _ fun e => hq (localFunctionProduct_eq_zero₂ v e)
  · refine tprod_congr fun v => ?_
    rw [map_add, (h v).1]
    rw [map_mul, map_mul]; exact mul_le_of_le_one_right' (valuation_toCompletion_integer_le_one v a)
lemma HasLevelAtAllPlaces.ft {N : ℕ} (h : HasLevelAtAllPlaces N φ) (N0 : 0 < N) (ha : IsIntegerIndicatorAlmostEverywhere φ) (hi : ∀ v, Integrable (φ v) (mu v)) (y : k) :
    FT N (LocalFunctionProduct₂ φ) y = Cst k * LocalFunctionProduct₂ (hat φ) y := by
  have hN : (N : k) ≠ 0 := by exact_mod_cast N0.ne'
  unfold FT
  split_ifs with A
  swap
  · obtain ⟨a, ha⟩ := not_forall.1 A
    obtain ⟨T, hT⟩ := ex_fin (valuation_toCompletion_eventually_le_one ((N : k) * (a : k) * y))
    rw [eT_prod T _ hT] at ha
    obtain ⟨v, -, hv⟩ := by simpa only [not_forall] using mt Finset.prod_eq_one ha
    refine (mul_eq_zero_of_right _ (localFunctionProduct_eq_zero₂ v (int_tr (z := al v ((N : k) * (a : k))) (fun z => ?_)
      fun e => hv (Circle.ext e)))).symm
    rw [(h v).1, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul, ← map_mul]
    · ring
    · rw [map_mul, map_mul]; exact mul_le_of_le_one_right' (valuation_toCompletion_integer_le_one v a)
  obtain ⟨T, hT⟩ := ex_fin (((ha.and (psi'.ae k)).and (valuation_toCompletion_eventually_le_one y)).and (val_one_ae hN))
  simp only [← valuation_toCompletion] at hT
  have : Finite (𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [N0.ne'])
  have := Fintype.ofFinite (𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2})
  let n := Units.mk0 _ hN
  have vn : ∀ v, Valued.v (al v N) = exp (-od (lu v n)) := fun v => completion_valued_eq_exp_neg_ord₂ (lu v n)
  have key := int_avg (μ := Measure.pi fun v : T => mu v.1)
    (fun g => ∀ v : T, Valued.v (g v) ≤ Valued.v (al v.1 N))
    (fun a b ha hb v => Valuation.map_sub_le _ (ha v) (hb v))
    (fun (x : 𝓞 k ⧸ Ideal.span {(N : 𝓞 k) ^ 2}) (v : T) => al v.1 (((Quotient.out x : 𝓞 k) : k) / N))
    (F := fun g => ∏ v : T, φ v (g v) * ps v.1 (g v * al v.1 y)) (η := fun g => ∏ v : T, ind (-od (lu v.1 n)) (g v))
    (fun g => by simp only [ind, vn, Finset.prod_boole]; simp)
    (Integrable.fintype_prod_dep fun v => (hasLevel_indicator₂ _).int) (fun g t ht => Finset.prod_congr rfl fun v _ => ?_)
    (fun g hg => ?_) fun a b hab => ?_
  · rw [integral_fintype_prod_eq_prod fun (v : T) z => φ v z * ps v.1 (z * al v.1 y),
      integral_fintype_prod_eq_prod fun (v : T) => ind (-od (lu v.1 n))] at key
    rw [localFunctionProduct_eq_finset_prod₂ (T := T) fun v hv => ⟨hat_ind (hT v hv).1.1.1 (hT v hv).1.1.2, (hT v hv).1.2⟩,
      ← Finset.prod_coe_sort, finsum_eq_sum_of_fintype]
    simp only [hat]
    rw [key, ← mul_assoc]
    congr 1
    · have e := prod_formula n T fun v hv => completion_ord_eq_iff.2 (hT v hv).2
      have e2 : |(Algebra.norm ℚ (n : k) : ℚ)| = (N : ℚ) ^ Module.finrank ℚ k := by
        rw [show (n : k) = algebraMap ℚ k N by simp [n], Algebra.norm_algebraMap]; simp
      rw [e2] at e
      simp only [int_ind, Finset.prod_mul_distrib, zpow_neg, Finset.prod_inv_distrib]
      rw [Cst, finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by_contra fun n =>
        hv (vol_one (hT v n).1.1.2), ← Finset.prod_coe_sort]
      rw [← Finset.prod_coe_sort] at e
      have e3 := congrArg (fun t : ℝ => (t : ℂ)) e
      have e4 : ∏ v : T, (vol v.1 : ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => vol_ne
      push_cast at e3 ⊢
      rw [e3]; simp only [vol] at e4 ⊢; field_simp
    · refine Finset.sum_congr rfl fun x _ => ?_
      have i : ∀ v ∉ T, Valued.v (al v (((Quotient.out x : 𝓞 k) : k) / N)) ≤ 1 := fun v hv => by
        rw [map_div₀, map_div₀, (hT v hv).2, div_one]; exact valuation_toCompletion_integer_le_one _ _
      rw [localFunctionProduct_eq_finset_prod₂ (T := T) fun v hv => ⟨(hT v hv).1.1.1, i v hv⟩, eT_prod T _ fun v hv => by
        rw [map_mul, map_mul]; exact mul_le_one' (i v hv) (hT v hv).1.2]
      simp only [Finset.prod_mul_distrib, ← map_mul]
      rw [Finset.prod_coe_sort T fun v => φ v (al v _), Finset.prod_coe_sort T fun v => (ps v (al v _) : ℂ)]
      congr 1; exact map_prod Circle.coeHom _ _
  · have := dual_loc (y := (N : k) * y) (fun a => by rw [mul_left_comm, ← mul_assoc]; exact A a) v.1
      (z := t v / al v.1 N) (by rw [map_div₀]; exact div_le_one_of_le₀ (ht v) zero_le)
    rw [map_mul (al v.1), ← mul_assoc, div_mul_cancel₀ _ (by simpa using hN)] at this
    rw [Pi.add_apply, (h v).1 _ _ (ht v), add_mul, AddChar.map_add_eq_mul, this, mul_one]
  · obtain ⟨q, hq⟩ := approx (fun v => if hv : v ∈ T then al v N * g ⟨v, hv⟩ else 0)
      (T.eventually_cofinite_notMem.mono fun v hv => by simp [hv]) (pow_ne_zero 2 hN)
    have sq : ∀ v, Valued.v (al v ((N : k) ^ 2)) ≤ 1 := fun v => Nat.cast_pow (α := k) N 2 ▸ valuation_toCompletion_natCast_le_one v (N ^ 2)
    obtain ⟨a, rfl⟩ := int_of (q := q) fun v => by
      have h1 := (hq v).trans (sq v)
      split_ifs at h1 with hv
      · simpa using Valuation.map_sub_le _ ((h v).2 _ (left_ne_zero_of_mul
          (Finset.prod_ne_zero_iff.1 hg ⟨v, hv⟩ (Finset.mem_univ _)))) h1
      · simpa using h1
    refine ⟨Ideal.Quotient.mk _ a, fun v => ?_⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out
      (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 k) ^ 2}) a)))
    have h1 := hq v
    rw [dif_pos v.2] at h1
    rw [Pi.sub_apply, eq_add_of_sub_eq hc.symm, ← mul_le_mul_iff_right₀ (zero_lt_iff.2 (al_ne v.1 hN)), ← map_mul,
      ← map_mul, ← map_mul, ← pow_two, mul_sub, ← map_mul, mul_div_cancel₀ _ hN]
    push_cast
    rw [map_add, add_comm, ← sub_sub]
    refine Valuation.map_sub_le _ h1 ?_
    rw [map_mul, map_mul]; exact mul_le_of_le_one_left' (valuation_toCompletion_integer_le_one _ _)
  · obtain ⟨c, hc⟩ := int_of (q := (((Quotient.out a : 𝓞 k) : k) / (N : k) - ((Quotient.out b : 𝓞 k) : k) / (N : k)) / (N : k)) fun v => by
      rw [map_div₀, map_div₀, map_sub]
      refine div_le_one_of_le₀ ?_ zero_le
      by_cases hv : v ∈ T
      · exact hab ⟨v, hv⟩
      · rw [← map_sub, ← sub_div, map_div₀, map_div₀, (hT v hv).2, div_one]
        simpa using valuation_toCompletion_integer_le_one v (Quotient.out a - Quotient.out b)
    rw [← Ideal.Quotient.mk_out a, ← Ideal.Quotient.mk_out b, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨c, RingOfIntegers.ext ?_⟩
    push_cast; simp only [← RingOfIntegers.coe_eq_algebraMap]; rw [hc]; field_simp
lemma fourierTransform_localFunctionProduct (h : IsIntegerIndicatorAlmostEverywhere φ) (hl : ∀ v, ∃ m, HasSupportAndPeriodLevel m (φ v)) :
    ∃ N, Lev N (LocalFunctionProduct₂ φ) ∧ FT N (LocalFunctionProduct₂ φ) = fun y => Cst k * LocalFunctionProduct₂ (hat φ) y := by
  obtain ⟨N, N0, hN⟩ := exists_hasLevelAtAllPlaces h hl
  exact ⟨N, hN.lev N0, funext (hN.ft N0 h fun v => (hl v).choose_spec.int)⟩
end ClassFieldsTheory.H
end
end
