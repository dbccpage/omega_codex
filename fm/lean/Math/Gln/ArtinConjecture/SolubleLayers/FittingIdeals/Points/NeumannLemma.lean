import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.NearbyPoints
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.ProbeConstruction
import Gln.ArtinConjecture.SolubleLayers.Algebra.Density.SahLemma
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]
open Pointwise Density
namespace PointWeights

theorem exists_filter (H : Type) [Group H] : ∃ ℱ : Filter H, ℱ.NeBot ∧ (∀ U : Subgroup H, U.FiniteIndex → ∀ᶠ γ in ℱ, γ ∈ U) ∧
    ∀ B : Subgroup H, ¬ B.FiniteIndex → ∀ g, ∀ᶠ γ in ℱ, g⁻¹ * γ ∉ B := by
  classical
  refine ⟨{ sets := {Z | ∃ (U : Subgroup H) (s : Finset (H × Subgroup H)), U.FiniteIndex ∧ (∀ i ∈ s, ¬ i.2.FiniteIndex) ∧
              ∀ γ ∈ U, (∀ i ∈ s, i.1⁻¹ * γ ∉ i.2) → γ ∈ Z}
            univ_sets := ⟨⊤, ∅, inferInstance, by simp⟩
            sets_of_superset := fun ⟨U, s, a, b, c⟩ h => ⟨U, s, a, b, fun γ d e => h (c γ d e)⟩
            inter_sets := fun ⟨U, s, _, b, c⟩ ⟨U', s', _, b', c'⟩ => ⟨U ⊓ U', s ∪ s', inferInstance,
              Finset.forall_mem_union.2 ⟨b, b'⟩,
              fun γ d e => ⟨c γ d.1 (Finset.forall_mem_union.1 e).1, c' γ d.2 (Finset.forall_mem_union.1 e).2⟩⟩ },
    ⟨fun h => ?_⟩, fun U hU => ⟨U, ∅, hU, by simp, fun _ h _ => h⟩, fun B hB g => ⟨⊤, {(g, B)}, inferInstance, by simpa, by simp⟩⟩
  obtain ⟨U, s, hU, hs, h⟩ := empty_mem_iff_bot.2 h
  have := Fintype.ofFinite (H ⧸ U)
  obtain ⟨k, hk, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := (Finset.univ : Finset (H ⧸ U)) ×ˢ s)
    (H := fun k => k.2.2) (g := fun k => k.1.out * k.2.1) (Set.eq_univ_of_forall fun γ => by
      by_contra hn
      refine h ((γ : H ⧸ U).out⁻¹ * γ) (QuotientGroup.eq.1 (by simp)) fun i hi hm => hn ?_
      exact Set.mem_iUnion₂.2 ⟨(γ, i), by simpa, (mem_leftCoset_iff _).2 (by simpa [mul_assoc] using hm)⟩)
  exact hs _ (Finset.mem_product.1 hk).2 hf

theorem eventually_ne_zero {H M A : Type} [Group H] [Group M] [AddCommGroup A] {ℱ : Filter H}
    (hℱ : ∀ B : Subgroup H, ¬ B.FiniteIndex → ∀ g, ∀ᶠ γ in ℱ, g⁻¹ * γ ∉ B) (i : H →* M) {F : M → A} (h : Moves i.range F) :
    ∀ᶠ γ in ℱ, F (i γ) ≠ 0 := by
  by_cases h0 : ∃ g, F (i g) = 0
  swap; · exact .of_forall (not_exists.1 h0)
  obtain ⟨g, hg⟩ := h0
  let f : H →* Multiplicative A := .mk' (fun γ => .ofAdd (F (i γ) - F 1)) fun a b => by
    rw [← ofAdd_add, map_mul, h.affine _ ⟨a, rfl⟩ _ ⟨b, rfl⟩]; congr 1; abel
  refine (hℱ f.ker (fun _ => h.infinite ?_) g).mono fun γ h1 h2 => h1 ?_
  · refine (Set.finite_range fun a : H ⧸ f.ker => (QuotientGroup.kerLift f a).toAdd + F 1).subset ?_
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, sub_add_cancel (F (i γ)) (F 1)⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv]; simp [f, hg, h2]

variable (D) in
def CommutatorFixingK1 : Subgroup (𝔾 p) where
  carrier := {g | ∃ h : g ∈ D.K1, ∀ (A : Type) [CommGroup A] (f : D.GK →* A), f ⟨g, D.K1_le_K h⟩ = 1}
  one_mem' := ⟨one_mem _, fun _ _ f => f.map_one⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun A _ f =>
    (f.map_mul ⟨a, D.K1_le_K ha.1⟩ ⟨b, D.K1_le_K hb.1⟩).trans (by rw [ha.2, hb.2, mul_one])⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun A _ f => (f.map_inv ⟨a, D.K1_le_K ha.1⟩).trans (by rw [ha.2, inv_one])⟩

theorem conj_mem_Ab {u : 𝔾 p} (hg : g ∈ D.F) (hu : u ∈ CommutatorFixingK1 D) : g * u * g⁻¹ ∈ CommutatorFixingK1 D :=
  ⟨D.conj_mem_K1 hg hu.1, fun A _ f => hu.2 A (f.comp (D.conjGaloisGroupK g hg).toMonoidHom)⟩

theorem comm_mem_Ab {z : 𝔾 p} (hz : z ∈ D.K1) (hg : g ∈ D.K) :
    z * g * z⁻¹ * g⁻¹ ∈ CommutatorFixingK1 D ∧ ∀ j, D.wt j (z * g * z⁻¹ * g⁻¹) = D.wt j z / D.wt (D.act g⁻¹ j) z := by
  have h1 := D.conj_mem_K1 (D.K_le_F hg) (inv_mem hz)
  rw [show z * g * z⁻¹ * g⁻¹ = z * (g * z⁻¹ * g⁻¹) by group]
  refine ⟨⟨mul_mem hz h1, fun A _ f => ?_⟩, fun j => ?_⟩
  · exact (by simp : ∀ z g : D.GK, f (z * (g * z⁻¹ * g⁻¹)) = 1) ⟨z, D.K1_le_K hz⟩ ⟨g, hg⟩
  · rw [wt_mul_K1 _ (D.K1_le_K hz) h1, wt_conj _ hg (inv_mem hz), wt_inv _ hz, div_eq_mul_inv]

variable (D) in
def CommutatorKernelV : Subgroup (𝔾 p) where
  carrier := {g | g ∈ CommutatorFixingK1 D ∧ ∀ j, D.wt j g = 1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun j => by rw [wt_mul_K1 _ (D.K1_le_K ha.1.1) hb.1.1, ha.2, hb.2, mul_one]⟩
  inv_mem' ha := ⟨inv_mem ha.1, fun j => by rw [wt_inv _ ha.1.1, ha.2, inv_one]⟩

theorem conj_mem_commutatorKernelV {u : 𝔾 p} (hg : g ∈ D.K) (hu : u ∈ CommutatorKernelV D) : g * u * g⁻¹ ∈ CommutatorKernelV D :=
  ⟨conj_mem_Ab (D.K_le_F hg) hu.1, fun j => by rw [wt_conj _ hg hu.1.1, hu.2]⟩

theorem wt_outer {u : 𝔾 p} (hu : u ∈ D.K1) (hg : g ∈ D.K1) (j) : D.wt j (u * D.c * g * (u * D.c)⁻¹) = (D.wt (-j) g)⁻¹ := by
  rw [show u * D.c * g * (u * D.c)⁻¹ = u * (D.c * g * D.c⁻¹) * u⁻¹ by group,
    wt_conj _ (D.K1_le_K hu) (D.conj_mem_K1 D.c_mem_F hg), D.act_K1 (inv_mem hu), wt_c _ (D.K1_le_K hg)]

theorem eventually_detect {κ : Type} [Field κ] {ρ : MatRep D.GK (ZMod p) κ} (hy : D.MemOpenSet y) (hρ : D.Near y ρ)
    {M : Subgroup (𝔾 p)} (hM : M ≤ D.K.toSubgroup) (hM' : D.Kω.toSubgroup ≤ M) {h : M → ZMod p → κ}
    (hh : ∀ a b, h (a * b) = h a + (ρ.res hM).lin a (h b)) (h0 : h ∉ LinearMap.range (cobd (ρ.res hM).lin))
    {ℱ : Filter (CommutatorKernelV D)} (hℱ : ∀ B : Subgroup (CommutatorKernelV D), ¬ B.FiniteIndex → ∀ g, ∀ᶠ γ in ℱ, g⁻¹ * γ ∉ B) {u : 𝔾 p} (hu : u ∈ D.K1) :
    ∀ᶠ γ : CommutatorKernelV D in ℱ, ∀ m : M, m.1 = (γ.1 * u * D.c) ^ 2 → h m 0 ≠ 0 := by
  have h1M {g} (hg : g ∈ D.K1) : g ∈ M := hM' (D.K1_le_Kω hg)
  have hF : u * D.c ∈ D.F := mul_mem (D.K_le_F (D.K1_le_K hu)) D.c_mem_F
  let Θ : M →* M := ((MulAut.conj (u * D.c)).toMonoidHom.comp M.subtype).codRestrict M fun m =>
    (mul_mem_cancel_right (inv_mem m.2)).1 (hM' (D.mem_Kω.2 ⟨mul_mem (D.conj_mem_K hF (hM m.2)) (hM (inv_mem m.2)), by
      change D.ω (u * D.c * m * (u * D.c)⁻¹ * m.1⁻¹) = 1
      generalize u * D.c = g
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]⟩))
  have hsp := hρ.span_eq_top hy
  obtain ⟨θ, η, e, hn, -⟩ := hρ
  obtain ⟨z, -, hz, -, a, ha, hza⟩ := hy.exists_scalar ⊤
  have hsc (m : M) (hm : m.1 ∈ D.K1) (a) (h : ∀ j, D.wt j m = a) (v) :
      (ρ.res hM).lin m v = (θ a.1 * η ⟨m, hM m.2⟩ : κˣ).1 • v := funext fun j => by
    rw [← h j, e]; exact mulVec_K1 θ η (g := ⟨m, hM m.2⟩) hm v j
  let Z : M := ⟨z, h1M hz⟩
  have hza' j : D.wt j (Θ Z) = a⁻¹ := by rw [← hza (-j)]; exact wt_outer hu hz j
  have hΓ (m : M) : D.toΓ ⟨m, hM m.2⟩ = (D.wt 0 m).2 := by rw [wt_eq 0 (hM m.2)]
  have hζ : ¬ IsOfFinOrder (θ a.1 * η ⟨Z, hM Z.2⟩ : κˣ).1 := fun h => by
    obtain ⟨n, h0, h⟩ := (Units.isOfFinOrder_val.1 h).exists_pow_eq_one
    rw [mul_pow, ← map_pow, ← map_pow] at h
    have := hn _ _ h
    rw [map_pow, hΓ, hza] at this
    exact ha ((pow_mem_ptKer h0.ne').1 this)
  have hS : SahLemmaHypotheses (ρ.res hM).lin ((CommutatorKernelV D).subgroupOf M) := by
    refine ⟨⟨fun n hn g => conj_mem_commutatorKernelV (hM g.2) hn⟩, fun γ hγ => LinearMap.ext fun v => ?_, ?_, Z, fun g => ?_,
      isUnit_sub_one_of_scalar (hsc Z hz a hza) fun h => hζ (h ▸ IsOfFinOrder.one)⟩
    · have : η ⟨γ, hM γ.2⟩ = 1 := hγ.1.2 _ η
      rw [hsc γ hγ.1.1 1 hγ.2, this]; simp
    · have := congrArg (Submodule.map Matrix.toLin'.toLinearMap) hsp
      rw [Submodule.map_top, LinearEquiv.range, Submodule.map_span] at this
      rw [eq_top_iff, ← this]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hM' hg⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := comm_mem_Ab hz (hM g.2)
      exact ⟨h1, fun j => (h2 j).trans (by simp [hza])⟩
  have := hS.moves_inert Θ (fun γ hγ => ⟨conj_mem_Ab hF hγ.1, fun j => (wt_outer hu hγ.1.1 j).trans (inv_eq_one.2 (hγ.2 _))⟩)
    (hsc Z hz a hza) (hsc (Θ Z) (D.conj_mem_K1 hF hz) _ hza') hζ (fun h => by
      replace h := div_eq_one.2 (Units.ext h)
      rw [mul_div_mul_comm, ← map_div, ← map_div] at h
      have := hn _ _ h
      rw [map_div, hΓ, hΓ, hza, hza'] at this
      exact ha ((pow_mem_ptKer two_ne_zero).1 (by rw [sq, ← div_inv_eq_mul]; exact this)))
    hh (fun ⟨v, hv⟩ => h0 ⟨v, (funext hv).symm⟩) (ℓ := LinearMap.proj 0) (fun h => by simpa using LinearMap.congr_fun h 1)
    ⟨(u * D.c) ^ 2, h1M (sq_mem_K1 (by simpa using hu))⟩
  have hle : CommutatorKernelV D ≤ M := fun _ h => h1M h.1.1
  rw [← Subgroup.inclusion_range hle] at this
  refine (eventually_ne_zero hℱ _ this).mono fun γ hγ m hm e => hγ (Eq.trans (congrArg (fun m => h m 0) ?_) e)
  ext
  change γ.1 * (u * D.c * γ.1 * (u * D.c)⁻¹) * (u * D.c) ^ 2 = _
  rw [hm, sq, sq]; group

theorem exists_dir (x : D.W) : ∃ u ∈ CommutatorFixingK1 D, ∀ j, j ≠ 0 → ∃ n : ℤ, n ≠ 0 ∧ D.ξ j u / D.ξ (-j) u = x ^ n := by
  obtain ⟨m, hm⟩ := D.ξ_open
  obtain ⟨b, hb, -, e⟩ := hm fun j => x ^ j.val
  obtain ⟨h1, h2⟩ := comm_mem_Ab hb (inv_mem D.σ_mem_K)
  refine ⟨_, h1, fun j hj => ⟨2 * (p ^ m : ℕ) * ((j.val : ℤ) - ((-j).val : ℤ)), ?_, ?_⟩⟩
  · exact mul_ne_zero (by simp [(Fact.out : p.Prime).ne_zero]) (sub_ne_zero.2 fun h =>
      ZMod.ne_neg_self D.p_odd hj (ZMod.val_injective _ (Int.ofNat_inj.1 h)))
  · have h3 j : D.ξ j (b * D.σ⁻¹ * b⁻¹ * D.σ⁻¹⁻¹) = D.ξ j b / D.ξ (D.act D.σ⁻¹⁻¹ j) b := congrArg Prod.fst (h2 j)
    rw [h3, h3]
    simp only [inv_inv, act_σ, neg_neg, e]
    generalize j.val = a, (-j).val = c, p ^ m = k
    simp only [div_eq_mul_inv]; group
end PointWeights
open PointWeights

variable {κ : Type} [Field κ] {ρ : MatRep D.GK (ZMod p) κ} {𝓕 : Filter D.Probe}

variable (X) in
theorem exists_generic (hx : x ≠ 1) : ∃ 𝓕, D.Generic X x 𝓕 := by
  classical
  obtain ⟨ℱ, _, hfin, hinf⟩ := exists_filter (CommutatorKernelV D)
  obtain ⟨u₀, hu₀, hdir⟩ := exists_dir x
  let 𝓤 : Filter (𝔾 p) := atTop.bind fun n : ℕ => ℱ.map fun γ => γ.1 * u₀ ^ n.factorial
  have h𝓤 {P : 𝔾 p → Prop} : (∀ᶠ u in 𝓤, P u) ↔ ∀ᶠ n : ℕ in atTop, ∀ᶠ γ in ℱ, P (γ.1 * u₀ ^ n.factorial) := .rfl
  have hAb : ∀ᶠ u in 𝓤, u ∈ CommutatorFixingK1 D := h𝓤.2 (.of_forall fun n => .of_forall fun γ => mul_mem γ.2.1 (pow_mem hu₀ _))
  have hd : ∀ᶠ u in 𝓤, ∀ j, j ≠ 0 → ∃ n : ℤ, n ≠ 0 ∧ D.ξ j u / D.ξ (-j) u = x ^ n :=
    h𝓤.2 (.of_forall fun n => .of_forall fun γ j hj => by
      obtain ⟨k, hk, e⟩ := hdir j hj
      have h j : D.wt j (γ.1 * u₀ ^ n.factorial) = D.wt j u₀ ^ n.factorial := by
        rw [wt_mul_K1 _ (D.K1_le_K γ.2.1.1) (pow_mem hu₀.1 _), γ.2.2, one_mul, wt_pow _ hu₀.1]
      replace h j : D.ξ j (γ.1 * u₀ ^ n.factorial) = D.ξ j u₀ ^ n.factorial := congrArg Prod.fst (h j)
      exact ⟨k * n.factorial, by positivity, by rw [h, h, ← div_pow, e, zpow_mul, zpow_natCast]⟩)
  let 𝓕 : Filter D.Probe := 𝓤.bind fun u => atTop.bind fun Y : Finset _ => 𝓟 {q | Over u {w | w.char ∈ Y} q}
  have key {S : Set (Place p)} (hS : (Place.char '' S).Finite) {P : D.Probe → Prop} (h : ∀ᶠ u in 𝓤, ∀ q, Over u S q → P q) :
      ∀ᶠ q in 𝓕, P q := eventually_bind.2 <| h.mono fun u hu => eventually_bind.2 <| (eventually_ge_atTop hS.toFinset).mono
    fun Y hY q ⟨h1, h2, t, ht, r, hr, h3, h4⟩ =>
      have : S ⊆ {w | w.char ∈ Y} := fun w hw => hY (hS.mem_toFinset.2 ⟨w, hw, rfl⟩)
      hu q ⟨fun h => h1 (this h), h2, t, ht, r, hr, ramKer_mono le_rfl this h3, h4⟩
  have hsq (u : 𝔾 p) : (u * D.c) ^ 2 = u * (D.c * u * D.c⁻¹) * (D.c * D.c) := by rw [sq]; group
  have hcl {S} (hS : IsPrimeSet D.K S) : ∀ᶠ q in 𝓕, toCl _ S q.φK = 1 := by
    refine key hS.finite (hAb.mono fun u hu q ⟨_, _, t, ht, r, hr, h3, h4⟩ => ?_)
    have hu' := conj_mem_Ab D.c_mem_F hu
    have : IsFiniteZpModule p (Cl D.K.toSubgroup S) := ⟨Fact.out, inferInstance, inferInstance, inferInstance,
      fun U g => (Cl.exists_pow_mem U).imp fun _ h => h g,
      (Cl.fg hS).imp fun _ h => dense_iff_closure_eq.2 (congrArg SetLike.coe h)⟩
    have e : q.φK = ⟨t, D.K1_le_K ht⟩ * (⟨u, D.K1_le_K hu.1⟩ * ⟨_, D.K1_le_K hu'.1⟩ * ⟨_, D.N_le_K D.c_sq⟩ * ⟨r, D.K1_le_K hr⟩) *
      (⟨t, D.K1_le_K ht⟩ : D.GK)⁻¹ := Subtype.ext (by rw [hsq] at h4; exact h4)
    rw [e]
    let f := (toCl D.K.toSubgroup S).toMonoidHom
    exact f.normal_ker.conj_mem _ (mul_mem (mul_mem (mul_mem (hu.2 _ f) (hu'.2 _ f)) (D.map_N (toCl _ S) D.c_sq))
      ((cl_of_mem _).symm.trans (cl_eq_one_of_mem_ramKer h3))) _
  refine ⟨𝓕, ⟨fun h => ?_⟩, key (S := ∅) (by simp) (hd.mono fun u hu q hq j hj => hq.2.1 j ▸ hu j hj), fun L => ?_,
    fun hS => key hS.finite (.of_forall fun _ _ h => h.1), hcl, ?_⟩
  · obtain ⟨n, hn⟩ := (h𝓤.1 ((eventually_bind.1 (eventually_false_iff_eq_bot.2 h)).and (hAb.and hd))).exists
    obtain ⟨γ, h1, h2, h3⟩ := hn.exists
    obtain ⟨Y, hY⟩ := (eventually_bind.1 h1).exists
    obtain ⟨q, hq⟩ := exists_over (S := {w | w.char ∈ Y}) h2.1 (h2.2 _ ((eps p).toMonoidHom.comp (Subgroup.subtype _)))
      (fun j hj => by obtain ⟨k, hk, e⟩ := h3 j hj; rw [e]; exact fun h => hx ((IsMulTorsionFree.zpow_eq_one_iff_left hk).1 h))
      ⟨fun _ _ _ h => by simpa using h, Y.finite_toSet.subset (Set.image_subset_iff.2 fun _ h => h)⟩
    exact hY hq
  · obtain ⟨S, hS, hI⟩ := L.U.exists_level
    obtain ⟨k, hk, hkL⟩ := exists_pow_mem L.U u₀
    have : ∀ᶠ u in 𝓤, u ∈ L.U := h𝓤.2 ((eventually_ge_atTop k).mono fun n hn =>
      (hfin (L.U.toSubgroup.subgroupOf _) inferInstance).mono fun γ hγ => by
        obtain ⟨m, hm⟩ := Nat.dvd_factorial hk.bot_lt hn
        rw [hm, pow_mul]; exact mul_mem hγ (pow_mem hkL m))
    refine key hS.finite (this.mono fun u hu q ⟨_, _, t, ht, r, _, h3, h4⟩ => ?_)
    rw [q.split_iff, h4, hsq]
    exact L.conj_mem _ (D.setting_le_conjugationFixedField (D.K1_le_K ht)) _ (mul_mem (mul_mem (mul_mem hu (L.conj_mem _ D.conjugation_mem_conjugationFixedField _ hu)) (L.N_le D.c_sq))
      ((ramKer_le_iff (L := L.U.toSubgroup) (hS.stable.mono le_top) L.U.isClosed).2 (fun w hw _ h => hI w hw h.1) h3))
  · intro A κ _ _ _ _ y ρ hy hρ M hM hM' S hS h hh h0
    have h1M {g} (hg : g ∈ D.K1) : g ∈ M := hM' (D.K1_le_Kω hg)
    have hT := isPrimeSet_primesOf D.K.toSubgroup hS.finite
    have : ∀ᶠ u in 𝓤, ∀ m : M, m.1 = (u * D.c) ^ 2 → h m 0 ≠ 0 :=
      h𝓤.2 (.of_forall fun n => eventually_detect hy hρ hM hM' hh.mul h0 hinf (pow_mem hu₀.1 _))
    obtain ⟨θ, η, rfl, -, S', hS', hη⟩ := hρ
    refine (hcl hS').mp (key hT.finite ((this.and hAb).mono fun u ⟨hu, hu'⟩ q ⟨_, _, t, ht, r, hr, h3, h4⟩ hq hφ hz => ?_))
    have hr0 : h ⟨r, h1M hr⟩ = 0 := by
      rw [← ramKer_eq hT.stable hM fun w _ g hg => h1M (D.K1_unram w ⟨hg.1, D.K_le_F hg.2⟩)] at h3
      exact IsContCocycle.ramKer (K := ⟨M, Subgroup.isOpen_mono hM' D.Kω.isOpen⟩) hh hS.stable
        (ramKer_mono (T := primesOf _ S) le_rfl (fun w hw => ⟨w, hw, 1, one_mem _, one_smul _ _⟩) h3)
    let m : M := ⟨(u * D.c) ^ 2, h1M (sq_mem_K1 (by simpa using hu'.1))⟩
    have e : (⟨q.φ, hφ⟩ * ⟨t, h1M ht⟩ : M) = ⟨t, h1M ht⟩ * (m * ⟨r, h1M hr⟩) := Subtype.ext (eq_mul_inv_iff_mul_eq.1 h4)
    replace e := congrArg h e
    rw [hh.mul, hh.mul, hh.mul, hr0, map_zero, add_zero] at e
    replace e : h ⟨q.φ, hφ⟩ 0 + ((D.V θ).twist η q.φK).mulVec (h ⟨t, h1M ht⟩) 0 =
      h ⟨t, h1M ht⟩ 0 + ((D.V θ).twist η ⟨t, D.K1_le_K ht⟩).mulVec (h m) 0 := congrFun e 0
    rw [mulVec_K1 θ η (g := q.φK) q.φ_mem_K1, mulVec_K1 θ η (g := ⟨t, D.K1_le_K ht⟩) ht, hz, hη q.φK (D.K1_le_Kω q.φ_mem_K1) hq] at e
    exact hu m rfl (by simpa using e)

theorem MemOpenSet.exists_generic (hy : D.MemOpenSet y) : ∃ x 𝓕, D.Generic X x 𝓕 ∧ ∀ᶠ q in 𝓕, D.Simple y q := by
  obtain ⟨x, hx⟩ := hy.axis
  obtain ⟨𝓕, h⟩ := Setting.exists_generic X (x := x) fun e => hx (e ▸ one_mem _)
  exact ⟨x, 𝓕, h, h.dir.mono fun _ h => h.simple hx⟩

theorem Generic.exists (h : D.Generic X x 𝓕) {P : D.Probe → Prop} (hP : ∀ᶠ q in 𝓕, P q) : ∃ q, P q :=
  have := h.neBot; hP.exists

theorem Generic.detectK (h𝓕 : D.Generic X x 𝓕) {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra A κ] (hy : D.MemOpenSet y)
    (hρ : D.Near y ρ) (hS : IsPrimeSet D.K S) {h} (hh : h ∈ ρ.cocycles A S) (h0 : h ∉ LinearMap.range (cobd ρ.lin)) :
    ∀ᶠ q in 𝓕, h q.φK 0 ≠ 0 :=
  (h𝓕.detect (A := A) hy hρ le_rfl D.Kω_le_K hS (h := h) hh h0).mono fun q h => h q.φK.2
end ArtinSoluble.R.Setting
