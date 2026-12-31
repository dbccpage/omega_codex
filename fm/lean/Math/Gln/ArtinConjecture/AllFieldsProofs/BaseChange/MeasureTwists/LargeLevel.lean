import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.MeasureTwists.Twist
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.MeasureTwists.RegularQuotient
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LargeLevelJetDerivation
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T V : F.Lev} {W : Type} [CommRing W] [IsCoef p W]

theorem zetaMul_one (T : F.Lev) : T.zetaMul 1 = T.zeta := by
  rw [Lev.zetaMul, Lev.int_one, Pt.aug_taylor]; rfl

variable {θ υ : Iwasawa W T.LevelClassGroup} {u : (Iwasawa W T.LevelClassGroup)ˣ}

theorem zeta_mem (hred : θ - u * (coef T W T.zeta * υ) ∈ fib T W) {P : Ideal (Iwasawa W T.LevelClassGroup)} [hP : P.IsPrime]
    (hf : fib T W ≤ P) (hυ : υ ∉ P) (hθ : θ ∈ P) : coef T W T.zeta ∈ P := by
  have : (u : Iwasawa W T.LevelClassGroup) * (coef T W T.zeta * υ) ∈ P := by simpa using sub_mem hθ (hf hred)
  exact (hP.mem_or_mem ((P.unit_mul_mem_iff_mem u.isUnit).1 this)).resolve_right hυ

theorem diff_iff (hred : θ - u * (coef T W T.zeta * υ) ∈ fib T W) {P : Ideal (Iwasawa W T.LevelClassGroup)} [hP : P.IsPrime]
    (hf : fib T W ≤ P) (hυ : υ ∉ P) (hz : coef T W T.zeta ∈ P) :
    (diff T θ ∈ P ↔ coef T W T.zeta' ∈ P) ∧ (diff T θ ∈ P → D T (F.dε * F.dε) θ ∈ P → coef T W (T.zetaMul (F.dε * F.dε)) ∈ P) := by
  have hux : (u : Iwasawa W T.LevelClassGroup) * υ ∉ P := fun h => hυ ((P.unit_mul_mem_iff_mem u.isUnit).1 h)
  generalize hx : (u : Iwasawa W T.LevelClassGroup) * υ = x at hux
  have hred' : θ - x * coef T W T.zeta ∈ fib T W := by
    rw [← hx]; convert hred using 1; ring
  obtain ⟨h1, h2⟩ := D_fib hred'
  rw [D_sub _ _ Lev.isFn_dε, D_comb _ _ Lev.isFn_dε _ dε_comb, map_natCast, ← coef_zetaMul Lev.isFn_dε] at h1
  have hq : (F.q : Iwasawa W T.LevelClassGroup) ∈ P := hf q_mem_fib
  have k1 : diff T θ - x * coef T W T.zeta' ∈ P := by
    have := add_mem (add_mem (hf h1) (P.mul_mem_left (D T F.dε x) hz))
      (P.mul_mem_right (D T F.dε x * coef T W T.zeta') hq)
    convert this using 1
    simp only [diff, D]; ring
  refine ⟨⟨fun h => (hP.mem_or_mem (x := x) ?_).resolve_left hux, fun h => ?_⟩, fun h h' => ?_⟩
  · simpa using sub_mem h k1
  · simpa using add_mem k1 (P.mul_mem_left x h)
  · have hz' : coef T W T.zeta' ∈ P := (hP.mem_or_mem (x := x) (by simpa using sub_mem h k1)).resolve_left hux
    have hfn : T.IsFn (F.dε * F.dε) := Lev.isFn_dε.mul Lev.isFn_dε
    rw [D_sub _ _ hfn] at h2
    have hp := P.mem_of_dvd (p_dvd_D_sq x (coef T W T.zeta)) (hf natCast_mem_fib)
    rw [← coef_zetaMul Lev.isFn_dε, ← coef_zetaMul hfn] at hp
    refine (hP.mem_or_mem (x := x) ?_).resolve_left hux
    have := sub_mem (sub_mem (sub_mem h' (hf h2)) (add_mem (P.mul_mem_left (D T (F.dε * F.dε) x) hz)
      (P.mul_mem_left 2 (P.mul_mem_left (D T F.dε x) hz')))) hp
    convert this using 1
    ring

theorem diffInv_mem {P : Ideal (Iwasawa W T.LevelClassGroup)} (hf : fib T W ≤ P) (x : Iwasawa W T.LevelClassGroup) : diffInv T x ∈ P ↔ diff T x ∈ P := by
  have h0 : (F.q : Iwasawa W T.LevelClassGroup) * D T (F.dε * dinv F) x ∈ P := P.mul_mem_right _ (hf q_mem_fib)
  rw [← diff_sub_diffInv] at h0
  exact ⟨fun h => by simpa using add_mem h0 h, fun h => by simpa using sub_mem h h0⟩

def Big (T : F.Lev) (𝔭 : Ideal T.Λ) (k : ℕ) (f : Fin k → F.G → ℤ_[p]) : Prop :=
  ∀ 𝔮 ≤ 𝔭, 𝔮.IsPrime → (p : T.Λ) ∈ 𝔮 → (∀ i, T.zetaMul (f i) ∈ 𝔮) → (k : ℕ∞) < 𝔮.height

variable {Θ : Iwasawa W T.LevelClassGroup} {ψ : F.G → ℤ_[p]} {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)}

theorem memAt_level [𝔓.IsPrime] (hh : ClosedFibreHeightBound T W) (hred : θ - u * (coef T W T.zeta * υ) ∈ fib T W) (hf : fib T W ≤ 𝔓) (hυ : υ ∉ 𝔓)
    (hl : T.IsLink (𝔓.comap (coef T W)))
    (h2 : Big T (𝔓.comap (coef T W)) 2 ![1, F.dε])
    (h3 : Big T (𝔓.comap (coef T W)) 3 ![1, F.dε, ψ])
    (h3' : Big T (𝔓.comap (coef T W)) 3 ![1, F.dε, F.dε * F.dε])
    (hL : ∀ P : Ideal (Iwasawa W T.LevelClassGroup), P.IsPrime → P ≤ 𝔓 → fib T W ≤ P → T.IsLink (P.comap (coef T W)) →
      coef T W (T.zetaMul ψ) ∉ P → ∀ f ∈ ({Θ, diff T Θ} : Set _), MemAt P (tors W T.LevelClassGroup ⊔ Ideal.span {θ, diff T θ}) f) :
    MemAt 𝔓 (tors W T.LevelClassGroup ⊔ Ideal.span {θ, diff T θ * diffInv T θ}) Θ := by
  have ht : tors W T.LevelClassGroup ≤ 𝔓 := le_sup_right.trans hf
  have hpR : (p : Iwasawa W T.LevelClassGroup) ∈ 𝔓 := hf natCast_mem_fib
  have := Ideal.map_isPrime_of_surjective (π_surjective T W) ((ker_π T W).trans_le ht)
  have loc : ∀ (Q : Ideal (Iwasawa W (Free T))), Q.IsPrime → Q ≤ 𝔓.map (π T W) → (p : Iwasawa W (Free T)) ∈ Q → π T W θ ∈ Q →
      (π T W (diff T θ * diffInv T θ) ∈ Q) →
      let P := Q.comap (π T W)
      let 𝔮 := P.comap (coef T W)
      P ≤ 𝔓 ∧ fib T W ≤ P ∧ 𝔮 ≤ 𝔓.comap (coef T W) ∧ (p : T.Λ) ∈ 𝔮 ∧ T.zeta ∈ 𝔮 ∧ T.zeta' ∈ 𝔮 ∧ 3 ≤ 𝔮.height ∧
        diff T θ ∈ P ∧ diffInv T θ ∈ P ∧ 𝔮.height ≤ Q.height := by
    intro Q hQ le hp hθQ hg P 𝔮
    have leP : P ≤ 𝔓 := (Ideal.comap_mono le).trans_eq (comap_le_of_tors ht)
    have fP : fib T W ≤ P := by
      refine sup_le ?_ ((ker_π T W).ge.trans (Ideal.comap_mono bot_le))
      rw [IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
      simpa [P] using hp
    have hυP : υ ∉ P := fun h => hυ (leP h)
    have hz := zeta_mem (P := P) hred fP hυP hθQ
    have hd : diff T θ ∈ P := by
      have hg' : diff T θ * diffInv T θ ∈ P := hg
      exact ((inferInstance : P.IsPrime).mem_or_mem hg').elim id (diffInv_mem fP θ).1
    have hz' := (diff_iff hred fP hυP hz).1.1 hd
    have hpq : (p : T.Λ) ∈ 𝔮 := by simpa [𝔮, P] using hp
    have le' : 𝔮 ≤ 𝔓.comap (coef T W) := Ideal.comap_mono leP
    have h := h2 𝔮 le' inferInstance hpq (Fin.forall_fin_two.2 ⟨by simp [zetaMul_one]; exact hz, by simpa [𝔮] using hz'⟩)
    refine ⟨leP, fP, le', hpq, hz, hz', ?_, hd, (diffInv_mem fP θ).2 hd, height_le hh Q hp⟩
    exact (ENat.add_one_le_iff (by simp)).2 h
  have hpπ : (p : Iwasawa W (Free T)) ∈ 𝔓.map (π T W) := by simpa using Ideal.mem_map_of_mem (π T W) hpR
  have ht3 : Near.HasExpectedHeight (𝔓.map (π T W)) [(p : Iwasawa W (Free T)), π T W (diff T θ * diffInv T θ), π T W θ] := by
    intro Q le hQ m
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m
    obtain ⟨-, -, -, -, -, -, h, -, -, k⟩ := loc Q hQ le m.1 m.2.2 m.2.1
    simpa using h.trans k
  have hmem : MemAt (𝔓.map (π T W)) (Ideal.ofList [π T W (diff T θ * diffInv T θ), π T W θ]) (π T W Θ) := by
    refine ht3.memAt hpπ fun Q le hQ m hQ3 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m
    obtain ⟨leP, fP, le', hpq, hz, hz', h3q, hd, hdI, hhe⟩ := loc Q hQ le m.1 m.2.2 m.2.1
    set P := Q.comap (π T W) with hPdef
    refine memAt_down ?_
    have e3 : (P.comap (coef T W)).height ≤ 3 := hhe.trans (le_of_eq (by simpa using hQ3))
    have notψ : coef T W (T.zetaMul ψ) ∉ P := fun h => (h3 _ le' inferInstance hpq (by
      simp [Fin.forall_fin_succ, zetaMul_one]; exact ⟨hz, hz', h⟩)).not_ge e3
    have notε : coef T W (T.zetaMul (F.dε * F.dε)) ∉ P := fun h => (h3' _ le' inferInstance hpq (by
      simp [Fin.forall_fin_succ, zetaMul_one]; exact ⟨hz, hz', h⟩)).not_ge e3
    have hP : P.IsPrime := inferInstance
    have hzP : coef T W T.zeta ∈ P := hz
    have hυP : υ ∉ P := fun h => hυ (leP h)
    have hlink : T.IsLink (P.comap (coef T W)) := hl.of_le le' hpq hz hz'
    have htP : tors W T.LevelClassGroup ≤ P := le_sup_right.trans fP
    set Tr := tors W T.LevelClassGroup
    have hΘ := hL P hP leP fP hlink notψ
    obtain ⟨s₁, hs₁, e₁⟩ := hΘ Θ (Or.inl rfl)
    obtain ⟨s₂, hs₂, e₂⟩ := hΘ (diff T Θ) (Or.inr rfl)
    obtain ⟨τ, hτ, hτd, hτσ⟩ := exists_untwist (W := W) (T := T)
    have emap : Tr ⊔ Ideal.span {θ, diff T θ} ≤ (Tr ⊔ Ideal.span {θ, diffInv T θ}).comap τ := by
      refine sup_le ((untwist_tors hτ).trans (Ideal.comap_mono le_sup_left)) (Ideal.span_le.2 ?_)
      rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, Ideal.mem_comap]
      · rw [hτ]
        exact sub_mem (Ideal.mem_sup_right (Ideal.subset_span (Or.inl rfl)))
          (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span (Or.inr rfl))))
      · rw [hτd]; exact Ideal.mem_sup_right (Ideal.subset_span (Or.inr rfl))
    have hτP : ∀ x ∉ P, τ x ∉ P := fun x hx h => hx (by
      rw [hτ] at h
      simpa using add_mem h (P.mul_mem_right (diffInv T x) (fP q_mem_fib)))
    have e₃ : τ (s₁ * s₂) * Θ ∈ Tr ⊔ Ideal.span {θ, diffInv T θ} := by
      have : s₁ * s₂ * (Θ + (F.q : Iwasawa W T.LevelClassGroup) * diff T Θ) ∈ Tr ⊔ Ideal.span {θ, diff T θ} := by
        convert add_mem (Ideal.mul_mem_left _ s₂ e₁) (Ideal.mul_mem_left _ (s₁ * (F.q : Iwasawa W T.LevelClassGroup)) e₂) using 1
        ring
      have := emap this
      rwa [Ideal.mem_comap, map_mul, hτσ] at this
    have hs₃ : τ (s₁ * s₂) ∉ P := hτP _ (hP.mul_notMem hs₁ hs₂)
    obtain ⟨t, htt, w, hw, e₁'⟩ := Submodule.mem_sup.1 e₁
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hw
    have he : D T (F.dε * dinv F) θ ∉ P := fun h => notε ((diff_iff hred fP hυP hzP).2 hd (by
      simpa using sub_mem h (P.mem_of_dvd (p_dvd_D_second θ) (fP natCast_mem_fib))))
    obtain ⟨n, -, hn⟩ := F.q_spec
    have e₄ : (p : Iwasawa W T.LevelClassGroup) ^ n * (τ (s₁ * s₂) * b * D T (F.dε * dinv F) θ) ∈ Tr ⊔ Ideal.span {θ, diffInv T θ} := by
      have key : (F.q : Iwasawa W T.LevelClassGroup) * (τ (s₁ * s₂) * b * D T (F.dε * dinv F) θ) =
          s₁ * (τ (s₁ * s₂) * Θ) - τ (s₁ * s₂) * (t + (a * θ + b * diffInv T θ)) := by
        linear_combination (-(τ (s₁ * s₂) * b)) * diff_sub_diffInv (T := T) θ + τ (s₁ * s₂) * e₁'
      rw [← Nat.cast_pow, ← hn, key]
      exact sub_mem (Ideal.mul_mem_left _ _ e₃) (Ideal.mul_mem_left _ _
        (add_mem (Ideal.mem_sup_left htt) (Ideal.mem_sup_right (Ideal.mem_span_pair.2 ⟨a, b, rfl⟩))))
    have htI : Near.HasExpectedHeight (P.map (π T W)) [(p : Iwasawa W (Free T)), π T W (diffInv T θ), π T W θ] := by
      intro Q' le2 hQ' m'
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at m'
      have le3 : Q' ≤ 𝔓.map (π T W) := le2.trans (Ideal.map_mono leP)
      obtain ⟨-, -, -, -, -, -, h, -, -, k⟩ := loc Q' hQ' le3 m'.1 m'.2.2 (by
        rw [map_mul]; exact Q'.mul_mem_left _ m'.2.1)
      simpa using h.trans k
    obtain ⟨s₄, hs₄, e₅⟩ := cancel_pow htP htI n _ e₄
    obtain ⟨t', htt', w', hw', e₅'⟩ := Submodule.mem_sup.1 e₅
    obtain ⟨a', b', rfl⟩ := Ideal.mem_span_pair.1 hw'
    let k := s₄ * (τ (s₁ * s₂) * D T (F.dε * dinv F) θ)
    refine ⟨k * s₁, hP.mul_notMem (hP.mul_notMem hs₄ (hP.mul_notMem hs₃ he)) hs₁, ?_⟩
    have : k * s₁ * Θ = (k * t + t' * diff T θ) + ((k * a + a' * diff T θ) * θ + b' * (diff T θ * diffInv T θ)) := by
      simp only [k]
      linear_combination (-(s₄ * (τ (s₁ * s₂) * D T (F.dε * dinv F) θ))) * e₁' - diff T θ * e₅'
    rw [this]
    exact add_mem (Ideal.mem_sup_left (add_mem (Ideal.mul_mem_left _ _ htt) (Ideal.mul_mem_right _ _ htt')))
      (Ideal.mem_sup_right (Ideal.mem_span_pair.2 ⟨_, _, rfl⟩))
  have := memAt_up hmem
  rwa [comap_le_of_tors ht] at this

end ArtinAllFieldsProofs.LargeLevelJetDerivation
