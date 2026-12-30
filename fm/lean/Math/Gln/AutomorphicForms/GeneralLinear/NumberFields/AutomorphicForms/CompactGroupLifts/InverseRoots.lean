import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (HasRationalZetaIntegral)
variable {k : Type} [Field k] [NumberField k]

namespace LocalInverseRoots

theorem sat_iff {Y : RealIsobaricSum k} (u : Y.Unitary) {v a} : Y.HasIsobaricSatakeParameters v a ↔ ∃ b : Fin Y.r → Multiset ℂ, (∀ i, Sat v (Y.f i).φ (b i)) ∧ a = ∑ i, b i := by
  simp [RealIsobaricSum.HasIsobaricSatakeParameters, u _]

theorem eigen {Y : RealIsobaricSum k} {γ} (h : Has Y γ) (i) : Eigen (Y.f i) := h.2.mono fun _ ⟨b, hb, _⟩ => ⟨b i, hb i⟩

theorem has {γ : Sys k} (h : IsWeaklyAutomorphic γ) : ∃ Y, Has Y γ := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  choose f hf using fun i => (hc i).1
  exact ⟨⟨r, f, 0⟩, fun _ => rfl, S.eventually_cofinite_notMem.mono fun v hv => (sat_iff fun _ => rfl).2 ⟨fun i => c i v, fun i => hf i v hv, e v hv⟩⟩

theorem poles_sum {ι : Type} [Fintype ι] {v : Pl k} {o : ι → ℂ → ℤ} {β : ι → Multiset ℂ} (h : ∀ i, Poles v (o i) (β i)) : Poles v (∑ i, o i) (∑ i, β i) := fun z => by
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl fun i _ => h i z]
  split_ifs <;> simp

theorem form {v : Pl k} {f : Form k} (e : Eigen f) : ∃ o β, HasRationalZetaIntegral v f o ∧ Poles v o β ∧ β.card ≤ f.n ∧ (β.card = f.n → ∃ α : List ℂ, HasIwahoriExponents v f α ∧ α = β) := by
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨o, ho⟩ := s_WhittakerRays_St_o0 k v f e
  obtain ⟨α, p, -, -, hn, hx, hα⟩ := s_WhittakerRays_St_o4 k v f o ho e
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  let c : ℂ → ℕ := fun z => if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then (o z).toNat else 0
  have le : ∀ z, c z ≤ α.count z := fun z => by
    simp only [c]
    split_ifs with h
    · have := hα z h.1
      omega
    · omega
  obtain ⟨β, hβ⟩ : ∃ β : Multiset ℂ, ∀ z, β.count z = c z := ⟨∑ z ∈ α.toFinset, Multiset.replicate (c z) z, fun z => by
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq', List.mem_toFinset]
    split_ifs with h
    · rfl
    · have := le z
      rw [List.count_eq_zero_of_not_mem h] at this
      omega⟩
  have le' : β ≤ α := Multiset.le_iff_count.2 fun z => by rw [hβ, Multiset.coe_count]; exact le z
  have cd : β.card ≤ α.length := Multiset.card_le_card le'
  refine ⟨o, β, ho, fun z => ?_, cd.trans hn, fun h => ⟨α, hx (by omega), (Multiset.eq_of_le_of_card_le le' (h ▸ hn)).symm⟩⟩
  simp only [hβ, c]
  split_ifs with h
  · refine Int.toNat_of_nonneg (not_lt.1 fun h0 => ?_)
    have h1 := (s_WhittakerRays_St_o1 k v f o e ho z h.1).2 h0
    have h2 := Real.log_lt_log (by have := h.1; positivity) h.2
    rw [ht, lt_div_iff₀ (Real.log_pos hq)] at h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  · rfl

theorem of_sat {v : Pl k} {f : Form k} {o a} (e : Eigen f) (ho : HasRationalZetaIntegral v f o) (h : Sat v f.φ a) (h1 : ∀ z ∈ a, ‖z‖ = 1) : Poles v o a := fun z => by
  have := s_Ra_adelesLocallyCompact k
  obtain ⟨α, hα, rfl⟩ := s_SphericalZetaIntegral_St_sphX k v f a e h
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  split_ifs with hz
  · rw [s_WhittakerRays_St_o3 k v f o α ho hα z hz.1, List.count_eq_zero_of_not_mem (a := z / q v) fun h0 => ?_, Multiset.coe_count]
    · simp
    · have := h1 _ h0
      rw [norm_div, Complex.norm_of_nonneg (by linarith), div_eq_one_iff_eq (by linarith)] at this
      have h2 := hz.2
      rw [this] at h2
      nlinarith
  · rw [Multiset.count_eq_zero.2 fun h0 => hz ⟨fun h2 => by simpa [h2] using h1 z h0, by simpa [h1 z h0] using hq⟩]
    rfl

theorem uniq {γ : Sys k} {v β β'} : IsLr γ v β → IsLr γ v β' → β = β' := by
  rintro ⟨Y, o, h, ho, p⟩ ⟨Y', o', h', ho', p'⟩
  have := s_Ra_adelesLocallyCompact k
  refine Multiset.ext.2 fun z => Int.natCast_inj.1 ?_
  rw [p, p']
  split_ifs with hz
  · simpa [h.1 _, h'.1 _] using s_WeakTransferTowers_St_smO k v _ _ Y.f Y.x Y'.f Y'.x o o'
      ((h.2.and h'.2).mono fun u ⟨⟨b, hb, e⟩, b', hb', e'⟩ => ⟨b, b', hb, hb', e.symm.trans e'⟩) ho ho' z hz.1
  · rfl

theorem eq {γ : Sys k} {v β} (h : IsLr γ v β) : lr γ v = β := by
  have h' : ∃ β, IsLr γ v β := ⟨β, h⟩
  rw [lr, dite_eq_left h']
  exact uniq h'.choose_spec h

theorem isobaric_inverseRoots_spec {Y : RealIsobaricSum k} {γ} (h : Has Y γ) (v) : IsLr γ v (lr γ v) ∧ (lr γ v).card ≤ Y.rank ∧ ((lr γ v).card = Y.rank → ExactTransfers.HasIwahoriParameters Y v (lr γ v)) := by
  choose o β ho p le fl using fun i => form (v := v) (eigen h i)
  have H : IsLr γ v (∑ i, β i) := ⟨Y, o, h, ho, poles_sum p⟩
  rw [eq H, Multiset.card_sum]
  refine ⟨H, Finset.sum_le_sum fun i _ => le i, fun e => ?_⟩
  choose α hα e using fun i => fl i ((Finset.sum_eq_sum_iff_of_le fun i _ => le i).1 e i (Finset.mem_univ i))
  exact ⟨α, hα, by simp only [e]⟩

theorem add {γ δ : Sys k} {v β β'} : IsLr γ v β → IsLr δ v β' → IsLr (γ + δ) v (β + β') := by
  rintro ⟨Y, o, h, ho, p⟩ ⟨Y', o', h', ho', p'⟩
  refine ⟨⟨Y.r + Y'.r, Fin.append Y.f Y'.f, 0⟩, Fin.append o o', ⟨fun _ => rfl, (h.2.and h'.2).mono fun u ⟨s, s'⟩ => ?_⟩, fun i => ?_, fun z => ?_⟩
  · obtain ⟨b, hb, e⟩ := (sat_iff h.1).1 s
    obtain ⟨b', hb', e'⟩ := (sat_iff h'.1).1 s'
    refine (sat_iff fun _ => rfl).2 ⟨Fin.append b b', fun i => ?_, by simp [Fin.sum_univ_add, e, e']⟩
    have : ∀ (g : Form k) a, g = Fin.append Y.f Y'.f i → a = Fin.append b b' i → Sat u g.φ a := by
      refine i.addCases (fun i => ?_) fun i => ?_ <;> simp only [Fin.append_left, Fin.append_right] <;> rintro _ _ rfl rfl
      exacts [hb i, hb' i]
    exact this _ _ rfl rfl
  · refine i.addCases (fun i => ?_) fun i => ?_ <;> simp only [Fin.append_left, Fin.append_right]
    exacts [ho i, ho' i]
  · rw [Multiset.count_add, Nat.cast_add, p, p']
    split_ifs <;> simp [Fin.sum_univ_add]

variable (ur : Main.Unramified k)
include ur

theorem wa {Y : RealIsobaricSum k} {γ} (h : Has Y γ) : IsWeaklyAutomorphic γ := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl k), ∀ v ∉ S, Y.HasIsobaricSatakeParameters v (γ v) := ⟨(eventually_cofinite.1 h.2).toFinset, by simp⟩
  refine ⟨S, Finset.univ.val.map fun i => FunctorialLifts₂.sat (Y.f i), fun c hc => ?_, fun v hv => ?_⟩
  rotate_left
  · rw [← (FunctorialLifts₂.members h.1 (hS v hv)).2, FunctorialLifts₂.sy, Multiset.bind_map, Multiset.bind_map]
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hc
  have s := fun v hv => ((FunctorialLifts₂.members h.1 (hS v hv)).1 _ (Multiset.mem_map_of_mem _ hi)).sat
  exact ⟨⟨_, s⟩, fun v hv => ur _ v _ (s v hv)⟩

theorem sat {Y : RealIsobaricSum k} {γ} (h : Has Y γ) {v a} (s : Y.HasIsobaricSatakeParameters v a) : lr γ v = a ∧ a.card = Y.rank ∧ ∀ z ∈ a, ‖z‖ = 1 := by
  obtain ⟨b, hb, rfl⟩ := (sat_iff h.1).1 s
  choose o β ho _ using fun i => form (v := v) (eigen h i)
  refine ⟨eq ⟨Y, o, h, ho, poles_sum fun i => of_sat (eigen h i) (ho i) (hb i) (ur _ v _ (hb i))⟩, ?_, fun z hz => ?_⟩
  · rw [Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => (hb i).1
  · obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 hz
    exact ur _ v _ (hb i) z hz

end LocalInverseRoots
open LocalInverseRoots

theorem s_lr : St_lr := fun k _ _ ur =>
  have ex : ∀ γ : Sys k, IsWeaklyAutomorphic γ → ∀ v, IsLr γ v (lr γ v) := fun _ h v => (has h).elim fun _ h => (isobaric_inverseRoots_spec h v).1
  { ex := ex
    eq := fun _ _ _ => eq
    congr := fun γ δ h => by
      have : IsLr γ = IsLr δ := by
        have e : ∀ Y : RealIsobaricSum k, Has Y γ ↔ Has Y δ := fun Y => and_congr_right fun _ => eventually_congr (h.mono fun v hv => by rw [hv])
        funext v β
        simp only [IsLr, e]
      unfold lr
      rw [this]
    add := ⟨funext fun v => eq ⟨⟨0, Fin.elim0, 0⟩, 0, ⟨fun _ => rfl, .of_forall fun _ => ⟨0, fun i => i.elim0, rfl⟩⟩, fun i => i.elim0, fun z => by simp⟩,
      fun γ δ h h' => funext fun v => eq (add (ex γ h v) (ex δ h' v))⟩
    sat := fun _ _ h => ⟨wa ur h, fun _ _ s => (sat ur h s).1⟩
    full := fun γ h => by
      obtain ⟨Y, h⟩ := has h
      obtain ⟨Z, r, u, fl, -⟩ := s_ExactTransfers_St_fin k Y γ h.1 h.2
      have key : ∀ v, (lr γ v).card = Y.rank → (∀ z ∈ lr γ v, ‖z‖ = 1) → Z.HasIsobaricSatakeParameters v (lr γ v) := fun v c n =>
        fl v _ ((isobaric_inverseRoots_spec h v).2.2 c) fun z hz => by simp [ht, n z hz]
      refine ⟨Z, ⟨u, h.2.mono fun v s => ?_⟩, fun v => r ▸ ⟨(isobaric_inverseRoots_spec h v).2.1, key v⟩⟩
      obtain ⟨e, c, n⟩ := sat ur h s
      rw [← e] at c n ⊢
      exact key v c n }

end GeneralLinearForms.Local
