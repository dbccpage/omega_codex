import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.LocalClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' F'' : Fld E} {w : Place p}

theorem relIndex_eq {ψ : F.G → ZMod p} (h : F.IsStep F' ψ) (ns : ¬ w.Split F.G F'.G) :
    F'.G.relIndex (w.D ⊓ F.G) = p := by
  let k : ↥(w.D ⊓ F.G) →* Multiplicative (ZMod p) :=
    .mk' (fun g => .ofAdd (ψ ⟨g, g.2.2⟩)) fun a b =>
      (congrArg Multiplicative.ofAdd (h.map_mul ⟨a, a.2.2⟩ ⟨b, b.2.2⟩)).trans (ofAdd_add _ _)
  have hk : k.ker = F'.G.subgroupOf (w.D ⊓ F.G) := by
    ext g
    exact (h.ker ⟨g, g.2.2⟩).symm
  have top : k.range = ⊤ := by
    have : (Nat.card (Multiplicative (ZMod p))).Prime := by simpa using hp.out
    have := Fact.mk this
    refine (k.range.eq_bot_or_eq_top_of_prime_card).resolve_left fun e => ns fun x hx => ?_
    have : (⟨x, hx⟩ : ↥(w.D ⊓ F.G)) ∈ k.ker := by rw [MonoidHom.range_eq_bot_iff.1 e]; simp
    rwa [hk] at this
  rw [Subgroup.relIndex, ← hk, Subgroup.index_ker, top]
  simp

theorem smooth_of_continuousOn {α : Type} [AddGroup α] [TopologicalSpace α] [DiscreteTopology α] {H : Subgroup (𝔾 p)} {η : 𝔾 p → α}
    (mul : ∀ g ∈ H, ∀ h ∈ H, η (g * h) = η g + η h) (cont : ContinuousOn η H) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a ∈ H, ∀ u ∈ H, u ∈ U → η (a * u) = η a := by
  have h1 : η 1 = 0 := by simpa using mul 1 H.one_mem 1 H.one_mem
  obtain ⟨O, hO, hh⟩ := continuousOn_iff'.1 cont {0} (isOpen_discrete _)
  have m1 : (1 : 𝔾 p) ∈ O := ((Set.ext_iff.1 hh 1).1 ⟨h1, H.one_mem⟩).1
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO m1
  refine ⟨U, fun a ha u hu hu' => ?_⟩
  rw [mul a ha u hu, (show η u = 0 from ((Set.ext_iff.1 hh u).2 ⟨hU hu', hu⟩).1), add_zero]

theorem class_torsion {ψ : F.G → ZMod p} (h : F.IsStep F' ψ) (hw : w ∈ pPlaces p) (ns : ¬ w.Split F.G F'.G)
    {η : 𝔾 p → ZMod p} (mul : ∀ g ∈ w.D ⊓ F.G, ∀ h ∈ w.D ⊓ F.G, η (g * h) = η g + η h)
    (cont : ContinuousOn η (w.D ⊓ F.G : Subgroup (𝔾 p))) (le : F'' ≤ F') {g : 𝔾 p} (hg : g ∈ w.D ⊓ F''.G)
    (ht : IsOfFinOrder (cl (w.D ⊓ F''.G) Set.univ g)) : η g = 0 := by
  have le' : w.D ⊓ F''.G ≤ w.D ⊓ F'.G := inf_le_inf_left _ (show F''.G ≤ F'.G from le)
  have hg' := le' hg
  replace ht : IsOfFinOrder (cl (w.D ⊓ F'.G) Set.univ g) := by
    rw [← Cl.map_cl (S := Set.univ) (T := Set.univ) le' le_rfl hg]
    exact MonoidHom.isOfFinOrder _ ht
  rw [cl_of_mem hg', isOfFinOrder_iff_pow_eq_one] at ht
  obtain ⟨m, hm, ht⟩ := ht
  rw [← map_pow] at ht
  obtain ⟨k, hk0, hq⟩ := F.q_spec
  set n := max m k with hn
  have hkn : k ≤ n := le_max_right _ _
  obtain ⟨U, hU⟩ := smooth_of_continuousOn mul cont
  let v : F.G → ℤ := fun a => (η a).val
  let C : F.G → F.G → ℤ := fun a b => (v a + v b - v (a * b)) / p
  have hC : ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → (p : ℤ) * C a b = v a + v b - v (a * b) := fun a b ha hb => by
    refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
    simp only [v, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Subgroup.coe_mul,
      mul a ⟨ha, a.2⟩ b ⟨hb, b.2⟩, sub_self]
  have vs : ∀ a u : F.G, ↑a ∈ w.D → ↑u ∈ w.D → (u : 𝔾 p) ∈ U → v (a * u) = v a := fun a u ha hu hu' => by
    simp only [v, Subgroup.coe_mul, hU a ⟨ha, a.2⟩ u ⟨hu, u.2⟩ hu']
  let ρ : Representation ℤ F.K.toSubgroup (ZMod (p ^ n)) := Representation.trivial ℤ _ _
  let β : F.K.toSubgroup → F.K.toSubgroup → ZMod (p ^ n) := fun a b => (C a b : ZMod (p ^ n))
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hβ : β ∈ Z2 ρ w.D := by
    refine ⟨⟨U, fun a b u u' ha hb hu hu' uU uU' => ?_⟩, fun a b c ha hb hc => ?_⟩
    · refine congrArg (Int.cast (R := ZMod (p ^ n))) (mul_left_cancel₀ hp0 ?_)
      rw [hC _ _ (mul_mem ha hu) (mul_mem hb hu'), hC _ _ ha hb, vs a u ha hu uU, vs b u' hb hu' uU']
      congr 1
      simp only [v, Subgroup.coe_mul, mul (a * u) ⟨mul_mem ha hu, mul_mem a.2 u.2⟩ (b * u') ⟨mul_mem hb hu', mul_mem b.2 u'.2⟩,
        hU a ⟨ha, a.2⟩ u ⟨hu, u.2⟩ uU, hU b ⟨hb, b.2⟩ u' ⟨hu', u'.2⟩ uU', mul a ⟨ha, a.2⟩ b ⟨hb, b.2⟩]
    · simp only [β, ρ, Representation.trivial_apply, ← Int.cast_add]
      refine congrArg (Int.cast (R := ZMod (p ^ n))) (mul_left_cancel₀ hp0 ?_)
      rw [mul_add, mul_add, hC _ _ (mul_mem ha hb) hc, hC _ _ ha hb, hC _ _ hb hc, hC _ _ ha (mul_mem hb hc), mul_assoc a b c]
      ring
  let hA : IsTorsionKilledByPow p (ZMod (p ^ k)) := IsTorsionKilledByPow.zmod k
  let α := ArtinSoluble.Dual.twist F.K.toSubgroup hA
  let α' := ArtinSoluble.Dual.twist F'.K.toSubgroup hA
  have α1 : ∀ (a : F.G) (x : ZMod (p ^ k)), α a x = x := fun a x => by
    rw [(ArtinSoluble.Dual.isTwist_twist _ hA).apply, pmul_zmod, show (eps p a : ℤ_[p]) = _ from F.ε_eq a, map_add, map_one, map_mul, map_natCast, hq,
      ZMod.natCast_self, zero_mul, add_zero, one_mul]
  let π : ZMod (p ^ n) →+ ZMod (p ^ k) := (ZMod.castHom (pow_dvd_pow p hkn) _).toAddMonoidHom
  let γ : F.K.toSubgroup → F.K.toSubgroup → ZMod (p ^ k) := fun a b => π (β a b)
  have hγ : γ ∈ Z2 α w.D :=
    ⟨hβ.1.imp fun U hU a b u v ha hb hu hv uU vU => congrArg π (hU a b u v ha hb hu hv uU vU), fun a b c ha hb hc => by
      have := congrArg π (hβ.2 a b c ha hb hc)
      simp only [ρ, Representation.trivial_apply, map_add] at this
      simpa only [γ, α1] using this⟩
  have pγ : ArtinSoluble.Dual.inv w γ ∈ (nsmulAddMonoidHom (α := ZMod (p ^ k)) p).ker := by
    rw [AddMonoidHom.mem_ker, ← ArtinSoluble.Dual.inv_map (ArtinSoluble.Dual.isTwist_twist _ hA) hA _ hγ]
    refine (ArtinSoluble.Dual.inv_eq_zero_iff (ArtinSoluble.Dual.isTwist_twist F.K.toSubgroup hA) ?_).2
      ⟨fun a => (v a : ZMod (p ^ k)), ⟨U, fun a u ha hu uU => by simp only [vs a u ha hu uU]⟩, fun a b ha hb => ?_⟩
    · have := Submodule.smul_mem _ (p : ℤ) hγ
      convert this using 1
      ext a b; simp
    · show p • γ a b = _
      rw [α1]
      have := congrArg (Int.cast (R := ZMod (p ^ k))) (hC a b ha hb)
      push_cast at this
      simp only [γ, β, π, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_intCast, nsmul_eq_mul, this]
      ring
  have hle : F'.G ≤ F.G := h.le
  let ρ' : Representation ℤ F'.K.toSubgroup (ZMod (p ^ n)) := Representation.trivial ℤ _ _
  let i : F'.K.toSubgroup → F.K.toSubgroup := Subgroup.inclusion hle
  let β' : F'.K.toSubgroup → F'.K.toSubgroup → ZMod (p ^ n) := fun a b => β (i a) (i b)
  let γ' : F'.K.toSubgroup → F'.K.toSubgroup → ZMod (p ^ k) := fun a b => γ (i a) (i b)
  have inv0 : ArtinSoluble.Dual.inv w γ' = 0 := by
    rw [show γ' = fun a b => γ (Subgroup.inclusion hle a) (Subgroup.inclusion hle b) from rfl,
      ArtinSoluble.Dual.inv_res (ArtinSoluble.Dual.isTwist_twist _ hA) (L := F'.K) hle hγ, show F'.K.toSubgroup.relIndex (w.D ⊓ F.K.toSubgroup) = p from relIndex_eq h ns]
    exact pγ
  have hM : IsTorsionKilledByPow p (ZMod (p ^ n)) := IsTorsionKilledByPow.zmod n
  obtain ⟨g₀, hg₀, hσ, hψ⟩ := h.witness w hw
  have qmem : (F.q : ZMod (p ^ n)) ∈ ArtinSoluble.Dual.coinvRel ρ' w := by
    have g' : (g₀ : 𝔾 p) ∈ F'.K.toSubgroup := (h.ker g₀).2 hψ
    have hd : IsUnit (F.dε g₀) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hσ
    obtain ⟨j, hj⟩ := (hd.map (PadicInt.toZModPow (p := p) n)).exists_left_inv
    have mem : ρ' ⟨g₀, g'⟩ 1 - pmul (eps p g₀ : ℤ_[p]) (1 : ZMod (p ^ n)) ∈ ArtinSoluble.Dual.coinvRel ρ' w :=
      Submodule.subset_span ⟨⟨g₀, g'⟩, 1, hg₀, rfl⟩
    rw [Representation.trivial_apply, pmul_zmod, mul_one, show (eps p g₀ : ℤ_[p]) = _ from F.ε_eq g₀, map_add, map_one,
      map_mul, map_natCast, sub_add_cancel_left] at mem
    convert Submodule.smul_mem _ (-(j.val : ℤ)) mem using 1
    rw [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination -(F.q : ZMod (p ^ n)) * hj
  let f : ZMod (p ^ k) →+ ZMod (p ^ n) ⧸ ArtinSoluble.Dual.coinvRel ρ' w :=
    ZMod.lift (p ^ k) ⟨zmultiplesHom _ ((ArtinSoluble.Dual.coinvRel ρ' w).mkQ 1), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← map_nsmul, nsmul_one, ← hq]
      exact (Submodule.Quotient.mk_eq_zero _).2 qmem⟩
  have hf : ∀ x, f (π x) = (ArtinSoluble.Dual.coinvRel ρ' w).mkQ x := fun x => by
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
    simp only [f, π, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_intCast, ZMod.lift_coe, zmultiplesHom_apply,
      ← map_zsmul, zsmul_one]
  have hβ' : β' ∈ Z2 ρ' w.D :=
    ⟨hβ.1.imp fun U hU a b u v ha hb hu hv uU vU => hU (i a) (i b) (i u) (i v) ha hb hu hv uU vU,
      fun a b c ha hb hc => hβ.2 (i a) (i b) (i c) ha hb hc⟩
  have hγ' : γ' ∈ Z2 α' w.D :=
    ⟨hγ.1.imp fun U hU a b u v ha hb hu hv uU vU => hU (i a) (i b) (i u) (i v) ha hb hu hv uU vU,
      fun a b c ha hb hc => hγ.2 (i a) (i b) (i c) ha hb hc⟩
  have tr : ArtinSoluble.Dual.trace ρ' w β' = 0 := by
    rw [ArtinSoluble.Dual.trace, show (fun a b => (ArtinSoluble.Dual.coinvRel ρ' w).mkQ (β' a b)) = fun a b => f (γ' a b) from funext fun a => funext fun b => (hf _).symm,
      ArtinSoluble.Dual.inv_map (ArtinSoluble.Dual.isTwist_twist _ hA) (hM.quot _) f hγ', inv0, map_zero]
  obtain ⟨u, ⟨U', su⟩, hu⟩ := (ArtinSoluble.Dual.trace_eq_zero_iff (fun _ => ⟨default, fun _ _ => rfl⟩) hM hβ').1 tr
  have hkey : ∀ x y : ℤ, (x : ZMod (p ^ n)) = y → ((p * x : ℤ) : ZMod (p ^ (n + 1))) = ((p * y : ℤ) : ZMod (p ^ (n + 1))) :=
    fun x y e => by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e ⊢
      rw [← mul_sub, pow_succ', Nat.cast_mul]
      exact mul_dvd_mul_left _ e
  let t : ↥(w.D ⊓ F'.G) → ℤ := fun a => v ⟨a, hle a.2.2⟩ - p * (u ⟨a, a.2.2⟩).val
  let θ : ↥(w.D ⊓ F'.G) →* Multiplicative (ZMod (p ^ (n + 1))) := .mk' (fun a => .ofAdd (t a : ZMod (p ^ (n + 1)))) fun a b => by
    rw [← ofAdd_add, ← Int.cast_add]
    refine congrArg Multiplicative.ofAdd ?_
    have e1 := hC ⟨a, hle a.2.2⟩ ⟨b, hle b.2.2⟩ a.2.1 b.2.1
    have e2 : (C ⟨a, hle a.2.2⟩ ⟨b, hle b.2.2⟩ : ZMod (p ^ n)) =
        (((u ⟨a, a.2.2⟩).val : ℤ) + (u ⟨b, b.2.2⟩).val - (u ⟨(a * b : ↥(w.D ⊓ F'.G)), (a * b).2.2⟩).val : ℤ) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      refine (hu ⟨a, a.2.2⟩ ⟨b, b.2.2⟩ a.2.1 b.2.1).trans ?_
      simp only [ρ', Representation.trivial_apply]
      show u ⟨b, b.2.2⟩ - u ⟨(a : 𝔾 p) * b, _⟩ + u ⟨a, a.2.2⟩ = _
      ring
    have e3 := hkey _ _ e2
    have : t a + t b - t (a * b) = p * C ⟨a, hle a.2.2⟩ ⟨b, hle b.2.2⟩ - p * (((u ⟨a, a.2.2⟩).val : ℤ) + (u ⟨b, b.2.2⟩).val - (u ⟨(a * b : ↥(w.D ⊓ F'.G)), (a * b).2.2⟩).val) := by
      rw [e1]
      simp only [t]
      show _ = v ⟨a, _⟩ + v ⟨b, _⟩ - v ⟨(a : 𝔾 p) * b, _⟩ - _
      simp only [Subgroup.coe_mul]
      ring
    have := congrArg (Int.cast (R := ZMod (p ^ (n + 1)))) this
    push_cast at this e3 ⊢
    linear_combination -this - e3
  have θc : Continuous θ := by
    refine continuous_of_continuousAt_one θ (continuousAt_def.2 fun s hs => Filter.mem_of_superset
      ((((U.isOpen'.inter U'.isOpen').preimage continuous_subtype_val)).mem_nhds ⟨U.one_mem', U'.one_mem'⟩) fun a ha => ?_)
    suffices θ a = θ 1 by rw [Set.mem_preimage, this]; exact mem_of_mem_nhds hs
    have e1 := vs 1 ⟨a, hle a.2.2⟩ w.D.one_mem a.2.1 ha.1
    have e2 := su 1 ⟨a, a.2.2⟩ w.D.one_mem a.2.1 ha.2
    rw [one_mul] at e1 e2
    refine congrArg Multiplicative.ofAdd (congrArg Int.cast ?_)
    simp only [t, e1, e2]
    rfl
  have := IsFiniteZpModule.of_isPGroup (p := p) (G := Multiplicative (ZMod (p ^ (n + 1)))) fun x => ⟨n + 1, by
    rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have := eq_one_of_clKer (p := p) ⟨θ, θc⟩ (x := ⟨g, hg'⟩ ^ m) ((QuotientGroup.eq_one_iff (N := clKer (w.D ⊓ F'.G) Set.univ) ((⟨g, hg'⟩ : ↥(w.D ⊓ F'.G)) ^ m)).1 ht)
  rw [map_pow] at this
  have z : ((m : ℤ) * t ⟨g, hg'⟩ : ℤ) = (0 : ZMod (p ^ (n + 1))) := by
    have := congrArg Multiplicative.toAdd this
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul] at this
    push_cast; exact this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  obtain ⟨a, m', hm', e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.out.ne_one
  have ha : a ≤ n := by
    have : a < p ^ a := Nat.lt_pow_self hp.out.one_lt
    have : p ^ a ≤ m := Nat.le_of_dvd hm ⟨m', e⟩
    omega
  have hd : (p : ℤ) ∣ m' * t ⟨g, hg'⟩ := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero a hp0)).1 ((pow_succ (p : ℤ) a ▸ pow_dvd_pow (p : ℤ) (by omega : a + 1 ≤ n + 1)).trans ?_)
    rw [← mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← e]
    exact z
  have ht0 := ((Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd hd).resolve_left fun h => hm' (Int.natCast_dvd_natCast.1 h)
  rw [dvd_sub_left (dvd_mul_right _ _), ← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht0
  simpa [v] using ht0

end ArtinAllFieldsProofs.CyclicStepsUnramified
