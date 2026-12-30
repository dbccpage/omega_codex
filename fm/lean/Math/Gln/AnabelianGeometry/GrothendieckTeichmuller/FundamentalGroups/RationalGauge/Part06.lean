import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R Filter Topology

private theorem fac_ne (ν : ℕ) : ((ν.factorial : ℕ) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero ν)

private def sc {K : Type} (ν : ℕ) (a : K ↪ ℚ) : K ↪ ℚ :=
  ⟨fun i => a i / (ν.factorial : ℕ), fun _ _ h => a.injective
    ((div_left_inj' (fac_ne ν)).1 h)⟩

private theorem sc_apply {K : Type} (ν : ℕ) (a : K ↪ ℚ) (i : K) :
    sc ν a i = a i / (ν.factorial : ℕ) := rfl

private theorem eventually_Iv_div_factorial (q : ℚ) : ∀ᶠ ν : ℕ in atTop, RationalScalarCondition (q / (ν.factorial : ℕ)) := by
  filter_upwards [eventually_ge_atTop (q⁻¹).den] with ν hν
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (q⁻¹).den_pos hν
  refine ⟨k * (q⁻¹).num, ?_⟩
  have h := Rat.mul_den_eq_num (q⁻¹)
  rw [inv_div, div_eq_mul_inv, hk]
  push_cast
  rw [← h]; ring

private theorem adm_ev {K : Type} [Finite K] (a : K ↪ ℚ) (ha : ∀ i, a i ≠ 0) :
    ∀ᶠ ν : ℕ in atTop, Adm (sc ν a) := by
  have h1 : ∀ᶠ ν : ℕ in atTop, ∀ i, RationalScalarCondition (3 * a i / (ν.factorial : ℕ)) :=
    eventually_all.2 fun i => eventually_Iv_div_factorial _
  have h2 : ∀ᶠ ν : ℕ in atTop, ∀ i j, RationalScalarCondition ((a i - a j) / (ν.factorial : ℕ)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_Iv_div_factorial _
  have h3 : ∀ᶠ ν : ℕ in atTop, ∀ i j, RationalScalarCondition (3 * (a i + a j) / (ν.factorial : ℕ)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_Iv_div_factorial _
  filter_upwards [h1, h2, h3] with ν h1 h2 h3
  refine ⟨fun i => ⟨div_ne_zero (ha i) (fac_ne ν), ?_⟩, fun i j => ⟨?_, ?_⟩⟩
  · have := h1 i
    rwa [mul_div_assoc] at this
  · have := h2 i j
    rwa [sub_div] at this
  · have := h3 i j
    rwa [mul_div_assoc, add_div] at this

private theorem pt_sc {K : Type} (ν : ℕ) (a : K ↪ ℚ) : pt q0 (sc ν a) = pt q0 a := by
  have h : ((ν.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero ν)
  refine Quotient.sound ⟨(ν.factorial : ℕ), 0, h, fun i => ?_⟩
  show q0 (a i) = _ * q0 (a i / (ν.factorial : ℕ)) + 0
  rw [map_div₀, map_natCast]
  field_simp
  ring

private theorem inc_pt {K : Type} (a : Option K ↪ ℚ)
    (x : PuncturedLine (cf q0 (Function.Embedding.some.trans a))) (hx : x.1 = q0 (a none)) :
    inc _ x = pt q0 a := by
  show mk (lineToConf _ x) = mk (cf q0 a)
  congr 1
  refine Subtype.ext (funext fun o => ?_)
  cases o
  · exact hx
  · rfl

private theorem lp_two (ke : GaugePermutesFibreGroup) {m : ProfiniteInt₃} {B : Fam} (hB : Sys m B) {s : GaugeType ℚ} (hs : IsLocalGauge B s)
    {K J : Type} [Finite K] [Finite J] [Nontrivial K] (ρ : Option K ↪ ℚ) (α β : J → ℚ)
    (η : J ↪ ℚ) (h : Two ρ α β η) : GaugesKeepFormGraph B (s _ ρ) (s J η) ρ α β := by
  intro l x hl hx r hr
  have hc : s _ ρ ∈ ProfiniteFundamentalGroup (inc _ x) := by
    rw [inc_pt ρ x hx]; exact hs.mem _ ρ h.adm.1
  obtain ⟨r', hr', e⟩ := (ke m B hB K _ x _ hc).mapsTo ⟨r, hr, rfl⟩
  exact ⟨r', hr', e.symm, hs.lin K J ρ α β η h l x hl hx r hr r' hr' e.symm⟩

private theorem diff_zero {K J : Type} (a : Option K ↪ ℚ) (α β : J → ℚ)
    (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans a)), M J))
    (hl : Rep l (fun z j => α j * z.1 + β j)) (j k : J) (h : α j ≠ α k) :
    ∃ i, (α j - α k) * a (some i) + (β j - β k) = 0 := by
  by_contra hn
  have h' : α j - α k ≠ 0 := sub_ne_zero.2 h
  obtain ⟨t, ht⟩ : ∃ t : ℚ, (α j - α k) * t + (β j - β k) = 0 :=
    ⟨-(β j - β k) / (α j - α k), by field_simp; ring⟩
  have hz : (t : ℂ) ∉ Set.range (cf q0 (Function.Embedding.some.trans a)).1 := by
    rintro ⟨i, hi⟩
    have : a (some i) = t := q0.injective hi
    exact hn ⟨i, by rw [this, ht]⟩
  obtain ⟨b, hb, -⟩ := hl ⟨t, hz⟩
  have e : b.1 j = b.1 k := by
    rw [hb]
    have h2 : α j * t + β j = α k * t + β k := by linarith
    show (α j : ℂ) * (t : ℂ) + β j = (α k : ℂ) * (t : ℂ) + β k
    exact_mod_cast h2
  exact h (by rw [b.2 e])

private theorem tr_cont (B : Fam) {I : Type} (g : G (M I)) :
    Continuous fun c : G (M I) => tr B c c g := by
  unfold tr; fun_prop

private theorem pi_closed {X : Type} [TopologicalSpace X] (x : X) :
    IsClosed (ProfiniteFundamentalGroup x : Set (G X)) := Subgroup.isClosed_topologicalClosure _

theorem l2_of : lL2 := by
  rintro ke ra m B hB ⟨s, hs⟩
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hl : ∀ (K : Type) (a : K ↪ ℚ), ∃ c : G (M K),
      Tendsto (fun ν => s K (sc ν a)) (hyperfilter ℕ : Ultrafilter ℕ) (𝓝 c) := fun K a => by
    obtain ⟨c, -, hc⟩ := isCompact_univ.ultrafilter_le_nhds
      ((hyperfilter ℕ).map fun ν => s K (sc ν a)) (by simp)
    exact ⟨c, hc⟩
  choose t ht using hl
  refine ⟨t, fun K _ a ha => ?_, fun K K' _ j a ha g hg => ?_, ?_⟩
  · refine (pi_closed _).mem_of_tendsto (ht K a) ?_
    filter_upwards [hU (adm_ev a ha)] with ν hν
    have := hs.mem K _ hν
    rwa [pt_sc] at this
  · have h1 := ((profinitePathMap (fg j)).continuous.comp (tr_cont B g)).continuousAt.tendsto.comp (ht K a)
    have h2 := (tr_cont B (profinitePathMap (fg j) g)).continuousAt.tendsto.comp (ht K' (j.trans a))
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
    filter_upwards [hU (adm_ev a ha)] with ν hν
    exact hs.gaugeLiesOverOfAdmissible K K' j _ hν g (by rwa [pt_sc])
  · intro K J _ _ _ a α β η ha hη hα h2 l x hl hx r hr
    have hz : ∀ j, ∃ i, α j * a (some i) + β j = 0 := fun j => by
      obtain ⟨i, hi⟩ := (h2 j j).2.2
      exact ⟨i, by linarith⟩
    have hη0 : ∀ j, η j ≠ 0 := fun j h0 => by
      obtain ⟨i, hi⟩ := hz j
      have : α j * a none = α j * a (some i) := by linarith [hη j]
      exact Option.some_ne_none i (a.injective (mul_left_cancel₀ (hα j).ne' this)).symm
    have hC : IsClosed ((fun r' => (profinitePathMap (inc _) r', profinitePathMap l r')) '' (ProfiniteFundamentalGroup x : Set (G _))) :=
      ((pi_closed x).isCompact.image
        ((profinitePathMap (inc _)).continuous.prodMk (profinitePathMap l).continuous)).isClosed
    have h1 := ((tr_cont B (profinitePathMap (inc _) r)).continuousAt.tendsto.comp (ht _ a)).prodMk_nhds
      ((tr_cont B (profinitePathMap l r)).continuousAt.tendsto.comp (ht _ η))
    obtain ⟨r', hr', e⟩ := hC.mem_of_tendsto h1 (by
      filter_upwards [hU (adm_ev a ha), hU (adm_ev η hη0)] with ν h3 h4
      have hn := fac_ne ν
      have tw : Two (sc ν a) α (fun j => β j / (ν.factorial : ℕ)) (sc ν η) := by
        refine ⟨⟨h3, h4⟩, fun j => ?_, fun j => ⟨hα j, ?_⟩,
          fun j k => ⟨(h2 j k).1, (h2 j k).2.1, ?_, fun hjk => ?_⟩⟩
        · simp only [sc_apply, hη j]; ring
        · obtain ⟨i, hi⟩ := hz j
          refine ⟨i, ?_⟩
          rw [sc_apply]; linear_combination ((ν.factorial : ℕ) : ℚ)⁻¹ * hi
        · obtain ⟨i, hi⟩ := (h2 j k).2.2
          refine ⟨i, ?_⟩
          rw [sc_apply]; linear_combination ((ν.factorial : ℕ) : ℚ)⁻¹ * hi
        · obtain ⟨i, hi⟩ := diff_zero a α β l hl j k hjk
          refine ⟨i, ?_⟩
          rw [sc_apply]; linear_combination ((ν.factorial : ℕ) : ℚ)⁻¹ * hi
      have lp := ra B K J _ _ (sc ν a) a α _ α β (ν.factorial : ℕ) 0 ((ν.factorial : ℕ) : ℚ)⁻¹ 0 0
        hn (inv_ne_zero hn) (fun i => by rw [sc_apply]; field_simp; ring)
        (fun j => ⟨by field_simp; ring, by field_simp; ring⟩) (lp_two ke hB hs _ _ _ _ tw)
      obtain ⟨r', hr', e1, e2⟩ := lp l x hl hx r hr
      exact ⟨r', hr', Prod.ext e1.symm e2.symm⟩)
    exact ⟨r', hr', (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
