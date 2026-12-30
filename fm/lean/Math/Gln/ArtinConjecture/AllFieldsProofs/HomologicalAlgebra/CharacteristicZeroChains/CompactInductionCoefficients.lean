import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.StageComplexes.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical Topology Pointwise
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains.Coef
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology ArtinAllFieldsProofs.EfAuto

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

section parts
variable (T : Set (ArtinSoluble.Z.K.Pl K))

theorem pP (x : GA K N) : part T (part T x) = part T x := by rw [part_part, Set.inter_self]
theorem pQ (x : GA K N) : part Tᶜ (part Tᶜ x) = part Tᶜ x := by rw [part_part, Set.inter_self]
theorem pPQ (x : GA K N) : part T (part Tᶜ x) = 1 := by rw [part_part, Set.inter_compl_self, part_empty]
theorem pQP (x : GA K N) : part Tᶜ (part T x) = 1 := by rw [part_part, Set.compl_inter_self, part_empty]
theorem part_mul_part_compl_comm (x y : GA K N) : part T x * part Tᶜ y = part Tᶜ y * part T x :=
  (part_commute T Tᶜ disjoint_compl_right x y).eq
theorem pmul (x : GA K N) : part T x * part Tᶜ x = x := part_mul_compl T x
end parts

variable {p : ℕ} [NeZero p] {R : Type} [CommRing R] (T : Set (ArtinSoluble.Z.K.Pl K)) (J : Subgroup (GA K N))

theorem rho_inj {W : Rep.{0} R J} (j : J) {v w : W} (e : W.ρ j v = W.ρ j w) : v = w := by
  have h1 : ∀ u : W, W.ρ j⁻¹ (W.ρ j u) = u := fun u => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← h1 v, e, h1]

omit [NeZero p] in
theorem rel_of {W : Rep.{0} R J} {f : GA K N → W}
    (h : ∀ b ∈ compactIndRelations p K N T J R, ∀ g, b.2.2 • W.ρ b.2.1 (f (g * b.1)) = f g)
    (g x : GA K N) (hx : part T x ∈ J) (hq : part Tᶜ x ∈ cong p K N) :
    W.ρ ⟨part T x, hx⟩ (f (g * x)) = f g := by
  simpa using h (x, ⟨part T x, hx⟩, 1) ⟨rfl, hq, rfl⟩ g

theorem exists_fix {W : Rep.{0} R J} (sm : ArtinAllFields.EF.Sh.IsSmoothRep W) (fin : Module.Finite R W) :
    ∀ᶠ j in 𝓝 (1 : J), ∀ w : W, W.ρ j w = w := by
  have sm' : ∀ v : W, ∀ᶠ g in 𝓝 (1 : J), W.ρ g v = v := sm
  obtain ⟨s, hs⟩ := fin.fg_top
  have : ∀ᶠ j in 𝓝 (1 : J), ∀ w ∈ s, W.ρ j w = w := (Filter.eventually_all_finset s).2 fun w _ => sm' w
  filter_upwards [this] with j hj w
  have hw : w ∈ Submodule.span R (s : Set W) := hs ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx => exact hj x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

theorem smooth_of {W : Rep.{0} R J} (co : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (sm : ArtinAllFields.EF.Sh.IsSmoothRep W) (fin : Module.Finite R W)
    {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) : ∀ᶠ z in 𝓝 (1 : GA K N), ∀ a, f (z * a) = f a := by
  obtain ⟨hr, C₀, hC₀, hs⟩ := hf
  have hfix : ∀ᶠ y in 𝓝 (1 : GA K N), ∀ j : J, (j : GA K N) = y → ∀ w : W, W.ρ j w = w := by
    have := exists_fix J sm fin
    rw [nhds_subtype, Filter.eventually_comap] at this
    exact this
  let U₁ : Set (GA K N) := {y | part T y ∈ J ∧ part Tᶜ y ∈ cong p K N ∧
    ∀ j : J, (j : GA K N) = part T y → ∀ w : W, W.ρ j w = w}
  have hU₁ : U₁ ∈ 𝓝 (1 : GA K N) := by
    have c1 : part T ⁻¹' (J : Set (GA K N)) ∈ 𝓝 (1 : GA K N) := co.isOpen.mem_nhds (by simp [J.one_mem])
    have c2 : part Tᶜ ⁻¹' (cong p K N : Set (GA K N)) ∈ 𝓝 (1 : GA K N) :=
      (isOpen_cong.preimage (continuous_part _)).mem_nhds (by simp [(cong p K N).one_mem])
    have c3 : ∀ᶠ y in 𝓝 (1 : GA K N), ∀ j : J, (j : GA K N) = part T y → ∀ w : W, W.ρ j w = w :=
      ((continuous_part T).tendsto' 1 1 (map_one _)).eventually hfix
    filter_upwards [c1, c2, c3] with y h1 h2 h3 using ⟨h1, h2, h3⟩
  have hU : ∀ c ∈ C₀, (fun y => c⁻¹ * y) ⁻¹' U₁ ∈ 𝓝 c := fun c _ =>
    ((continuous_const_mul c⁻¹).tendsto' c 1 (inv_mul_cancel c)) hU₁
  obtain ⟨t, -, ht⟩ := hC₀.elim_nhds_subcover _ hU
  have hz : ∀ᶠ z in 𝓝 (1 : GA K N), ∀ c ∈ t, c⁻¹ * z * c ∈ U₁ ∧ c⁻¹ * z⁻¹ * c ∈ U₁ := by
    refine (Filter.eventually_all_finset t).2 fun c _ => ?_
    have t1 : Tendsto (fun z : GA K N => c⁻¹ * z * c) (𝓝 1) (𝓝 1) := by
      have : Continuous (fun z : GA K N => c⁻¹ * z * c) := (continuous_const.mul continuous_id).mul continuous_const
      exact this.tendsto' 1 1 (by rw [mul_one, inv_mul_cancel])
    have t2 : Tendsto (fun z : GA K N => c⁻¹ * z⁻¹ * c) (𝓝 1) (𝓝 1) := by
      have : Continuous (fun z : GA K N => c⁻¹ * z⁻¹ * c) := (continuous_const.mul continuous_inv).mul continuous_const
      exact this.tendsto' 1 1 (by rw [inv_one, mul_one, inv_mul_cancel])
    exact (t1.eventually hU₁).and (t2.eventually hU₁)
  have Umul : ∀ x y : GA K N, (part T x ∈ J ∧ part Tᶜ x ∈ cong p K N) → (part T y ∈ J ∧ part Tᶜ y ∈ cong p K N) →
      (part T (x * y) ∈ J ∧ part Tᶜ (x * y) ∈ cong p K N) := fun x y hx hy => by
    rw [map_mul, map_mul]; exact ⟨J.mul_mem hx.1 hy.1, (cong p K N).mul_mem hx.2 hy.2⟩
  have Uinv : ∀ x : GA K N, (part T x ∈ J ∧ part Tᶜ x ∈ cong p K N) →
      (part T x⁻¹ ∈ J ∧ part Tᶜ x⁻¹ ∈ cong p K N) := fun x hx => by
    rw [map_inv, map_inv]; exact ⟨J.inv_mem hx.1, (cong p K N).inv_mem hx.2⟩
  have bU : ∀ b ∈ compactIndRelations p K N T J R, part T b.1 ∈ J ∧ part Tᶜ b.1 ∈ cong p K N := fun b hb =>
    ⟨hb.1 ▸ b.2.1.2, hb.2.1⟩
  filter_upwards [hz] with z hz a
  by_cases hin : ∃ c ∈ t, part T (c⁻¹ * a) ∈ J ∧ part Tᶜ (c⁻¹ * a) ∈ cong p K N
  · obtain ⟨c, hc, hu⟩ := hin
    have hu' := (hz c hc).1
    have k1 : f (c * (c⁻¹ * z * c)) = f c := by
      have := rel_of T J hr c (c⁻¹ * z * c) hu'.1 hu'.2.1
      rwa [hu'.2.2 ⟨part T (c⁻¹ * z * c), hu'.1⟩ rfl] at this
    have e1 : z * a = c * (c⁻¹ * z * c) * (c⁻¹ * a) := by group
    apply rho_inj J ⟨part T (c⁻¹ * a), hu.1⟩
    rw [e1, rel_of T J hr _ _ hu.1 hu.2, k1, ← rel_of T J hr c (c⁻¹ * a) hu.1 hu.2, mul_inv_cancel_left]
  · push Not at hin
    have zero_of : ∀ y : GA K N, (∀ b ∈ compactIndRelations p K N T J R, ∀ c ∈ t, c⁻¹ * (y * b.1) ∈ U₁ →
        part T (c⁻¹ * a) ∈ J ∧ part Tᶜ (c⁻¹ * a) ∈ cong p K N) → f y = 0 := fun y hy =>
      hs y fun b hb hm => by
        obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.1 (ht hm)
        exact hin c hct (hy b hb c hct hc).1 (hy b hb c hct hc).2
    rw [zero_of (z * a) fun b hb c hct hc => ?_, zero_of a fun b hb c hct hc => ?_]
    · have e : c⁻¹ * a = c⁻¹ * (a * b.1) * b.1⁻¹ := by group
      rw [e]; exact Umul _ _ ⟨hc.1, hc.2.1⟩ (Uinv _ (bU b hb))
    · have e : c⁻¹ * a = c⁻¹ * z⁻¹ * c * (c⁻¹ * (z * a * b.1)) * b.1⁻¹ := by group
      rw [e]
      exact Umul _ _ (Umul _ _ ⟨(hz c hct).2.1, (hz c hct).2.2.1⟩ ⟨hc.1, hc.2.1⟩) (Uinv _ (bU b hb))

theorem coef_of_compactIndMaximalTame {W : Rep.{0} R J} (co : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (sm : ArtinAllFields.EF.Sh.IsSmoothRep W) (fin : Module.Finite R W)
    {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) :
    f ∈ coef T (cong p K N) (ArtinAllFields.EF.Sh.indSub {b : GA K N × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} W) := by
  have hsm := smooth_of T J co sm fin hf
  obtain ⟨hr, C₀, hC₀, hs⟩ := hf
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, fun u hu a => ?_, hsm, ?_⟩
  · rintro b ⟨hb1, hb2⟩ g
    rw [hb2, one_smul]
    have hPb : part T (part T b.1) ∈ J := by rw [pP, hb1]; exact b.2.1.2
    have h := rel_of T J hr (x * part T g) (part T b.1) hPb (by rw [pQP]; exact (cong p K N).one_mem)
    have ej : (⟨part T (part T b.1), hPb⟩ : J) = b.2.1 :=
      Subtype.ext (by show part T (part T b.1) = (b.2.1 : GA K N); rw [pP, hb1])
    rw [ej] at h
    show W.ρ b.2.1 (f (x * part T (g * b.1))) = f (x * part T g)
    rw [map_mul, ← mul_assoc]; exact h
  · have tz : Tendsto (fun z : GA K N => x * part T z * x⁻¹) (𝓝 1) (𝓝 1) := by
      have : Continuous (fun z : GA K N => x * part T z * x⁻¹) :=
        (continuous_const.mul (continuous_part T)).mul continuous_const
      exact this.tendsto' 1 1 (by rw [map_one, mul_one, mul_inv_cancel])
    filter_upwards [tz.eventually hsm] with z hz a
    show f (x * part T (z * a)) = f (x * part T a)
    rw [map_mul, ← hz (x * part T a)]
    congr 1; group
  · refine ⟨(fun y => (part T x)⁻¹ * part T y) '' C₀, hC₀.image (continuous_const.mul (continuous_part T)), fun g hg => ?_⟩
    show f (x * part T g) = 0
    refine hs _ fun b hb hmem => hg (g⁻¹ * part T g * part T b.1, b.2.1, 1) ⟨?_, rfl⟩ ⟨_, hmem, ?_⟩
    · simp only [map_mul, map_inv, pP]; rw [hb.1]; group
    · simp only [map_mul, pP]; group
  · have h1 : part T (part Tᶜ u) ∈ J := by rw [pPQ]; exact J.one_mem
    have h := rel_of T J hr a (part Tᶜ u) h1 (by rw [pQ]; exact part_mem_cong _ hu)
    have e : (⟨part T (part Tᶜ u), h1⟩ : J) = 1 := Subtype.ext (pPQ T u)
    rwa [e, map_one, Module.End.one_apply] at h
  · refine ⟨(fun q : GA K N × GA K N => q.1 * q.2) '' ((part Tᶜ '' C₀) ×ˢ (cong p K N : Set (GA K N))),
      ((hC₀.image (continuous_part _)).prod isCompact_cong).image continuous_mul, fun a ha => ?_⟩
    refine hs a fun b hb hmem => ha ⟨(part Tᶜ (a * b.1), (part Tᶜ b.1)⁻¹), ⟨⟨_, hmem, rfl⟩, inv_mem hb.2.1⟩, ?_⟩
    simp [map_mul]

theorem compactIndMaximalTame_of_coef {W : Rep.{0} R J} {f : GA K N → W}
    (hf : f ∈ coef T (cong p K N) (ArtinAllFields.EF.Sh.indSub {b : GA K N × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} W)) :
    f ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h1, h2, -, C₁, hC₁, hs1⟩ := hf
  refine ⟨fun b hb g => ?_, ?_⟩
  · obtain ⟨hb1, hb2, hb3⟩ := hb
    have e : f (g * b.1) = f (g * part T b.1) := by
      have h := h2 (part Tᶜ b.1) hb2 (g * part T b.1)
      rw [pQ, mul_assoc, pmul] at h
      exact h
    rw [e]
    have h := (h1 g).1 b ⟨hb1, hb3⟩ 1
    simpa only [one_mul, map_one, mul_one] using h
  · have hU : ∀ c ∈ C₁, (fun y => c⁻¹ * y) ⁻¹' (part Tᶜ ⁻¹' (cong p K N : Set (GA K N))) ∈ 𝓝 c := fun c _ =>
      ((continuous_const_mul c⁻¹).tendsto' c 1 (inv_mul_cancel c))
        ((isOpen_cong.preimage (continuous_part _)).mem_nhds (by simp [(cong p K N).one_mem]))
    obtain ⟨t, -, ht⟩ := hC₁.elim_nhds_subcover _ hU
    choose Cc hCc hsc using fun c : GA K N => ((h1 (part Tᶜ c)).2.2)
    refine ⟨⋃ c ∈ t, (fun a => part T a * part Tᶜ c) '' Cc c,
      t.isCompact_biUnion fun c _ => (hCc c).image ((continuous_part T).mul continuous_const), fun g hg => ?_⟩
    by_contra hne
    have hQ : part Tᶜ g ∈ C₁ := by
      by_contra h; exact hne (hs1 g h)
    obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.1 (ht hQ)
    have hc' : part Tᶜ (c⁻¹ * part Tᶜ g) ∈ cong p K N := hc
    set v := part Tᶜ (c⁻¹ * part Tᶜ g) with hv
    have hQg : part Tᶜ g = part Tᶜ c * v := by rw [hv, map_mul, map_inv, pQ]; group
    have hPv : part T v = 1 := pPQ T _
    have hQv : part Tᶜ v = v := pQ T _
    have hg' : g = part T g * (part Tᶜ c * v) := by rw [← hQg, pmul]
    have e1 : f g = f (part Tᶜ c * part T g) := by
      have h := h2 v hc' (part T g * part Tᶜ c)
      rw [hQv] at h
      calc f g = f (part T g * part Tᶜ c * v) := by rw [mul_assoc, ← hg']
        _ = f (part T g * part Tᶜ c) := h
        _ = f (part Tᶜ c * part T g) := by rw [part_mul_part_compl_comm]
    have hF : f (part Tᶜ c * part T g) ≠ 0 := e1 ▸ hne
    have hex : ¬ ∀ b ∈ ({b : GA K N × J × R | part T b.1 = b.2.1 ∧ b.2.2 = 1} : Set _), g * b.1 ∉ Cc c :=
      fun h => hF (hsc c g h)
    push Not at hex
    obtain ⟨b, ⟨hb1, -⟩, hbm⟩ := hex
    have c1 : v * part T b.1 = part T b.1 * v := by rw [← hQv]; exact (part_mul_part_compl_comm T _ _).symm
    have c2 : part Tᶜ c * part T b.1 = part T b.1 * part Tᶜ c := (part_mul_part_compl_comm T _ _).symm
    refine hg (part T b.1 * v⁻¹, b.2.1, 1) ⟨?_, ?_, rfl⟩ (Set.mem_iUnion₂.2 ⟨c, hct, g * b.1, hbm, ?_⟩)
    · show part T (part T b.1 * v⁻¹) = b.2.1
      rw [map_mul, map_inv, pP, hPv, inv_one, mul_one, hb1]
    · show part Tᶜ (part T b.1 * v⁻¹) ∈ cong p K N
      rw [map_mul, map_inv, pQP, hQv, one_mul]; exact inv_mem hc'
    · show part T (g * b.1) * part Tᶜ c = g * (part T b.1 * v⁻¹)
      rw [map_mul]
      calc part T g * part T b.1 * part Tᶜ c = part T g * (part Tᶜ c * part T b.1) := by rw [c2]; group
        _ = part T g * part Tᶜ c * (part T b.1 * v) * v⁻¹ := by group
        _ = part T g * part Tᶜ c * (v * part T b.1) * v⁻¹ := by rw [c1]
        _ = part T g * (part Tᶜ c * v) * (part T b.1 * v⁻¹) := by group
        _ = g * (part T b.1 * v⁻¹) := by rw [← hg']

end ThetaMeasures.EfAuto.CharacteristicZeroChains.Coef

namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.Cx ArtinAllFieldsProofs.EfAuto

theorem s2Coef_holds : ArtinAllFieldsProofs.EfAuto.StageDecomposition.S2Coef := by
  intro p _ K _ _ N R _ J _ co W sm fin
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext f
  exact ⟨Coef.compactIndMaximalTame_of_coef _ J, Coef.coef_of_compactIndMaximalTame _ J co sm fin⟩

end ThetaMeasures.EfAuto.CharacteristicZeroChains
