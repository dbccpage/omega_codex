import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.LocalInvariant
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology PadicPeriodWeights
open PadicHodge (Γ Qp epsL BdR σD)
variable {p : ℕ} [hp : Fact p.Prime] {H N : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} {c c' h a a' : Γ p → Qp p} {κ : Γ p → Γ p → Qp p}
  {b : BdRScalarExtension p} {s : Γ p}

theorem Chart.inv_eq_zero (E : Chart H) (hκ : κ ∈ Two H) {w : Γ p → BdRScalarExtension p} (mem : ∀ g, w g ∈ ee p) (cts : DeRhamContinuousOn H fun g => cp 1 (w g))
    (sm : ∀ᶠ u in 𝓝 1, ∀ g ∈ H, cp (u * 1) (w g) = σD u (cp 1 (w g)))
    (d : ∀ g ∈ H, ∀ k ∈ H, ∀ s, al (epsL g : Qp p) * cp (s * g) (w k) - cp s (w (g * k)) + cp s (w g) = al (κ g k))
    (res : ∀ q : Γ p ⧸ H, ∃ s : Γ p, ↑s = q ∧ Res s (fun g => tt p 1 * cp s (w g)) 0) : E.inv κ = 0 := by
  obtain ⟨u, hu⟩ := glue E.isOpen isChar_eps (F := Fil p 0) (w := w) (fun a _ => fil_smul a)
    (fun g hg k hk s => by rw [map_add, map_sub, component_smul, component_galoisAction, d g hg k hk]; exact (leadingTerm_zero_al _).mem) fun q => by
      obtain ⟨s, e, u, r⟩ := res q
      refine ⟨s, e, tt p (-1) * u, r.mono fun g r => mem_of_eq (fil_mul (leadingTerm_tt_one (-1)).mem r) ?_⟩
      have : al (epsL g : Qp p) * al ((epsL g : Qp p) ^ (-1 : ℤ)) = 1 := by rw [← map_mul]; simp
      rw [twistedCoboundary_one, twistedCoboundary_apply, map_mul, σ_tt, cyclotomic_conj₂, mul_zero, map_zero]
      linear_combination -cp s (w g) * tt_neg (p := p) 1 - tt p (-1) * σD (cj s g) u * this
  obtain ⟨b, hb, e⟩ := exists_mem_ee_component_sub_mem_fil u
  have : ∀ g ∈ H, ∃ a, ∀ s, al a = cp s (w g) - (al (epsL g : Qp p) * cp (s * g) b - cp s b) := fun g hg =>
    (exists_eq_smul_one_of_mem_ee (x := w g - cob epsL g b) (sub_mem (mem g) (cob_mem_ee hb)) fun s =>
      mem_of_eq (add_mem (sub_mem (hu g hg s) (fil_smul (epsL g) (e (s * g)))) (e s)) (by simp only [map_sub, component_coboundary]; ring)).imp
      fun a e s => by simpa using congrArg (cp s) e.symm
  choose! f hf using this
  refine E.inv_cobd (h := f) hκ ⟨(AddMonoidHomClass.isometry_of_norm toPadicComplex₂ norm_toCp_eq).comp_continuousOn_iff.1 <|
    (cts.sub (((DeRhamContinuousOn.of (continuousOnInFiniteExtension_char E.isOpen isChar_eps)).mul (cts_component_mul _ 1 b)).sub (.const (cp 1 b)))).lead (n := 0) fun g hg => hf g hg 1 ▸ leadingTerm_zero_al _, ?_⟩
    fun g hg k hk => al.injective ?_
  · filter_upwards [sm, eventually_component_mul b] with u e1 e2 g hg
    refine al.injective ?_
    rw [hf g hg (u * 1), ← galois_al, hf g hg 1, mul_assoc u, e1 g hg, e2, e2]; simp
  · rw [map_add, map_sub, map_mul, ← d g hg k hk 1, hf g hg 1, hf k hk g, hf _ (mul_mem hg hk) 1, ε_mul, Units.val_mul, map_mul, one_mul, one_mul]; ring

theorem IsBeCoboundary.cup (e : IsBeCoboundary H (epsL / χ) b c) (hh : h ∈ Z1 H (ofChar χ)) {g k} (hg : g ∈ H) (hk : k ∈ H) (s) :
    al (epsL g : Qp p) * cp (s * g) (h k • b) - cp s (h (g * k) • b) + cp s (h g • b) = al (cupRight h c g k) := by
  rw [← div_mul_cancel (epsL g) (χ g)]
  simp only [cupRight_apply, component_smul, (mem_cocycles_ofChar_iff.1 hh).1 g hg k hk, Units.val_mul, map_mul, map_add, map_sub, ← e.2 g hg s, Pi.div_apply]; ring

theorem hom_mem_cocycles_trivial (hh : IsHom H h) : h ∈ Z1 H (ofChar 1) := mem_cocycles_ofChar_iff.2 ⟨by simpa using hh.1, hh.2⟩
theorem logCyclotomic_mem_cocycles_trivial : lε ∈ Z1 H (ofChar 1) := hom_mem_cocycles_trivial ⟨fun _ _ _ _ => lε_mul .., continuousOnInFiniteExtension_logCyclotomic.1⟩

def IsExponentialClass (H : Subgroup (Γ p)) (c a : Γ p → Qp p) : Prop := ∃ b, IsBeCoboundary H epsL b c ∧ ∀ s, HasLeadingTerm₂ (-1) (cp s b) (toPadicComplex₂ (a s / epsL s))

theorem IsExponentialClass.zero : IsExponentialClass H 0 0 := ⟨0, ⟨zero_mem _, by simp⟩, fun s => by simpa using hasLeadingTerm_zero⟩
theorem IsExponentialClass.add : IsExponentialClass H c a → IsExponentialClass H c' a' → IsExponentialClass H (c + c') (a + a') := fun ⟨_, e, l⟩ ⟨_, e', l'⟩ =>
  ⟨_, e.add e', fun s => by simpa only [Pi.add_apply, add_div, map_add] using (l s).add (l' s)⟩
theorem IsExponentialClass.smul (r : Qp p) : IsExponentialClass H c a → IsExponentialClass H (r • c) (r • a) := fun ⟨_, e, l⟩ =>
  ⟨_, e.smul r, fun s => by simpa only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul, component_smul] using (l s).smul r⟩
theorem IsExponentialClass.mono (k : IsExponentialClass H c a) (l : N ≤ H) : IsExponentialClass N c a := k.imp fun _ h => ⟨h.1.mono l, h.2⟩
theorem IsExponentialClass.conj [n : H.Normal] (s : Γ p) : IsExponentialClass H c a → IsExponentialClass H (c ∘ cj s⁻¹) fun t => a (t * s) / epsL s := fun ⟨b, e, l⟩ =>
  ⟨ga s b, ⟨ga_mem_ee s e.1, fun g hg t => by
    rw [Function.comp_apply, ← e.2 (cj s⁻¹ g) (n.conj_mem g hg _) (t * s), cyclotomic_conj₂]; simp [cj, mul_assoc]⟩,
    fun t => by simpa only [component_galoisAction, ε_mul, Units.val_mul, div_mul_eq_div_div_swap] using l (t * s)⟩
theorem IsExponentialClass.mem (k : IsExponentialClass H c a) (ho : IsOpen (H : Set (Γ p))) : cupRight lε c ∈ Two H :=
  cup_mem ho char_triv (by rw [div_one]; exact k.choose_spec.1.z1 ho isChar_eps) logCyclotomic_mem_cocycles_trivial

open Classical in
theorem Pole.ku {r : Qp p} (P : Pole H epsL s (-1) b c (toPadicComplex₂ r)) : IsExponentialClass H c fun t => if s⁻¹ * t ∈ H then epsL s * r else 0 := by
  refine ⟨b, P.ex, (mul_left_surjective s).forall.2 fun g => ?_⟩
  beta_reduce
  split_ifs with m
  · have := (P.mul (g := g) (by simpa using m)).ld.smul (epsL g : Qp p)⁻¹
    rw [← component_smul, inv_smul_smul₀ (Units.ne_zero _), ← map_mul] at this
    rwa [ε_mul, Units.val_mul, mul_div_mul_left _ _ (Units.ne_zero _), div_eq_inv_mul]
  · rw [zero_div, map_zero]; exact fil_succ.1 (P.only _ m)

theorem exists_isExponentialClass_sum (ho : IsOpen (H : Set (Γ p))) [Fintype (Γ p ⧸ H)] : ∃ c : Γ p ⧸ H → Γ p → Qp p, ∀ a : Γ p ⧸ H → Qp p,
    IsExponentialClass H (∑ q, a q • c q) fun s => a s := by
  classical
  have : ∀ q : Γ p ⧸ H, ∃ c, IsExponentialClass H c fun t => if q = t then 1 else 0 := fun q => by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, c, Ω, P⟩ := exists_pole (n := -1) (s := s) ho isChar_eps (by omega) (by simp)
    obtain ⟨r, rfl⟩ := exists_alg (s := s) (c := Ω) ((P.ex.inv ho s).mono fun g h => by simpa using (twistedCoboundary_mem_fil_succ_iff P.ld).1 h)
    refine ⟨(epsL s * r)⁻¹ • c, ?_⟩
    refine (congrArg (IsExponentialClass H _) (funext fun t => ?_)).mp (P.ku.smul (epsL s * r : Qp p)⁻¹)
    simp only [QuotientGroup.eq, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, inv_mul_cancel₀ (mul_ne_zero (epsL s).ne_zero (ne_zero_of_map P.ne))]
  choose c k using this
  refine ⟨c, fun a => ?_⟩
  have : ∀ T : Finset _, IsExponentialClass H (∑ q ∈ T, a q • c q) (∑ q ∈ T, a q • fun t : Γ p => if q = t then (1 : Qp p) else 0) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact .zero
    | insert q T n ih => simpa only [Finset.sum_insert n] using ((k q).smul (a q)).add ih
  convert this .univ using 2; simp

theorem Chart.reduce (E : Chart H) (hχ : IsChar H χ) (e : IsBeCoboundary H (epsL / χ) b c) (hh : h ∈ Z1 H (ofChar χ)) (k : IsExponentialClass H c' a)
    (res : ∀ q : Γ p ⧸ H, ∃ s : Γ p, ↑s = q ∧ Res s (fun g => tt p 1 * cp s b * al (h g)) (a s / epsL s)) :
    E.inv (cupRight h c) = E.inv (cupRight lε c') := by
  have ho := E.isOpen
  have ⟨b', e', l⟩ := k
  have f := continuousOnInFiniteExtension_cocycle ho hχ hh
  rw [← div_one epsL] at e'
  rw [← sub_eq_zero, ← map_sub]
  refine E.inv_eq_zero (sub_mem (cup_mem ho hχ (e.z1 ho (char_div isChar_eps hχ)) hh) (k.mem ho)) (w := fun g => h g • b - lε g • b')
    (fun g => sub_mem (Subalgebra.smul_mem _ e.1 _) (Subalgebra.smul_mem _ e'.1 _)) ?_ ?_ (fun g hg k hk s => ?_) fun q => ?_
  · simpa only [map_sub, component_smul] using ((DeRhamContinuousOn.of f).mul (.const _)).sub ((DeRhamContinuousOn.of continuousOnInFiniteExtension_logCyclotomic).mul (.const _))
  · filter_upwards [f.2, eventually_component_mul b, eventually_component_mul b'] with u f a b g hg
    simp only [map_sub, component_smul, map_mul, galois_al, f g hg, gal_lε, a, b]
  · simp only [Pi.sub_apply, map_sub]; linear_combination e.cup hh hg hk s - e'.cup logCyclotomic_mem_cocycles_trivial hg hk s
  · obtain ⟨s, e, u, r⟩ := res q
    have := HasLeadingTerm₂.sub (n := 0) ((leadingTerm_tt_one 1).mul (l s)) (leadingTerm_zero_al (a s / epsL s : Qp p))
    rw [one_mul, sub_self] at this
    exact ⟨s, e, u, r.mono fun g r => mem_of_eq (sub_mem r (fil_smul (lε g) (fil_succ.2 this))) (by
      simp only [map_sub, component_smul, map_mul, map_zero]; ring)⟩

theorem Chart.reduce_hom (E : Chart H) {w : Qp p} (hh : h ∈ Z1 H (ofChar 1)) (hw : ∀ s, HasWt h s w) (k : IsExponentialClass H c a) (k' : IsExponentialClass H c' (w • a)) :
    E.inv (cupRight h c) = E.inv (cupRight lε c') := by
  obtain ⟨b, e, l⟩ := k
  refine E.reduce (b := b) char_triv (by rwa [div_one]) hh k' (QuotientGroup.mk_surjective.forall.2 fun s => ⟨s, rfl, ?_⟩)
  have := HasLeadingTerm₂.sub (n := 0) ((leadingTerm_tt_one 1).mul (l s)) (leadingTerm_zero_al (a s / epsL s : Qp p))
  rw [one_mul, sub_self] at this
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm w]
  exact ((res_al_iff_hasWeight.2 (hw s)).smul _).congr (.of_forall fun g => mem_of_eq (fil_smul (h g) (fil_succ.2 this)) (by ring))

theorem Chart.trace (E : Chart H) [Fintype (Γ p ⧸ H)] (T : Chart (⊤ : Subgroup (Γ p))) (k : IsExponentialClass ⊤ c' 1) (ne : T.inv (cupRight lε c') ≠ 0) :
    ∃ u : ℤ_[p]ˣ, ∀ c (a : Γ p ⧸ H → Qp p), (IsExponentialClass H c fun s => a s) → E.inv (cupRight lε c) = zq u.1 * T.inv (cupRight lε c') * ∑ q, a q := by
  classical
  obtain ⟨N, _, o, le⟩ : ∃ N : Subgroup (Γ p), N.Normal ∧ IsOpen (N : Set (Γ p)) ∧ N ≤ H :=
    ⟨H.normalCore, inferInstance, PhiModuleTheory.T.NormalCoreOpen.core_open E.isOpen, H.normalCore_le⟩
  have := N.quotient_finite_of_isOpen o
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (Γ p ⧸ N)
  have := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨F⟩ := nonempty_chart o
  obtain ⟨B, hB⟩ := exists_isExponentialClass_sum o
  obtain ⟨l, L⟩ : ∃ l : Γ p ⧸ N → Qp p, ∀ c (a : Γ p ⧸ N → Qp p), (IsExponentialClass N c fun s => a s) → F.inv (cupRight lε c) = ∑ q, a q * l q :=
    ⟨fun q => F.inv (cupRight lε (B q)), fun c a k => (F.reduce_hom (w := 1) logCyclotomic_mem_cocycles_trivial (fun _ => HasWt.eps.congr (.of_forall fun g => (lε.eq_1 g).symm)) k
      (by rw [one_smul]; exact hB a)).trans (by simp)⟩
  obtain ⟨u, hu⟩ := T.inv_res F le_top
  obtain ⟨v, hv⟩ := E.inv_res F le
  have U : ∀ u : ℤ_[p]ˣ, zq u.1 ≠ 0 := fun u => (u.isUnit.map zq).ne_zero
  have n0 : (N.index : Qp p) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have S := (L _ 1 (k.mono le_top)).symm.trans (hu _ (k.mem T.isOpen))
  simp only [Pi.one_apply, one_mul, Subgroup.relIndex_top_right] at S
  have C : ∀ q, l q = l 1 := QuotientGroup.mk_surjective.forall.2 fun s => by
    obtain ⟨r, h⟩ := F.inv_conj s⁻¹
    have e : ∀ a : Γ p ⧸ N → Qp p, (epsL s : Qp p)⁻¹ * ∑ q, a (q * s) * l q = r * ∑ q, a q * l q := fun a => by
      rw [← L _ a (hB a), ← h _ ((hB a).mem o) _ (((hB a).conj s).mem o) (by simp only [cupRight_apply, lε_mul, logCyclotomic_conj, Function.comp_apply, implies_true]),
        L _ (fun q => a (q * s) / epsL s) ((hB a).conj s)]
      simp only [Finset.mul_sum, div_eq_inv_mul, mul_assoc]
    have e1 := e 1
    simp only [Pi.one_apply, one_mul, S] at e1
    obtain rfl := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (U u) n0) ne) e1
    simpa using (e fun q => if q = s then 1 else 0).symm
  rw [Finset.sum_congr rfl fun q _ => C q, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index, nsmul_eq_mul] at S
  replace C : ∀ q, l q = zq u.1 * T.inv (cupRight lε c') := fun q => (C q).trans (mul_left_cancel₀ n0 (by rw [S]; ring))
  refine ⟨v⁻¹ * u, fun c a k => ?_⟩
  have e := (hv _ (k.mem E.isOpen)).symm.trans (L _ (fun q => a (Subgroup.quotientEquivProdOfLE le q).1) (k.mono le))
  simp only [C, ← Finset.sum_mul] at e
  rw [(Subgroup.quotientEquivProdOfLE le).sum_comp (fun x => a x.1), Fintype.sum_prod_type_right] at e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card] at e
  rw [Units.val_mul, map_mul, map_units_inv, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ (U v)]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := H ⧸ N.subgroupOf H))) (by linear_combination e)

end ArtinSoluble.P.DeRhamPeriods₂
