import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.JacquetRallisLatticeIdentity
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]

def Rep (L' L : Submodule (oF F) V) (T : Finset V) : Prop :=
  (∀ t ∈ T, t ∈ L') ∧ (∀ x ∈ L', ∃ t ∈ T, x - t ∈ L) ∧ ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L → t = t'
def Per (L : Submodule (oF F) V) (h : V → ℂ) : Prop := ∀ x, ∀ m ∈ L, h (x + m) = h x

variable {L L' L₂ M : Submodule (oF F) V} {T T' : Finset V} {h : V → ℂ}

theorem Per.eq (hp : Per L h) {x y : V} (hxy : x - y ∈ L) : h x = h y := by
  have := hp y _ hxy
  simpa using this

theorem rep_sum_eq (hT : Rep L' L T) (hT' : Rep L' L T') (hp : Per L h) :
    ∑ t ∈ T, h t = ∑ t ∈ T', h t := by
  have f : ∀ t ∈ T, ∃ t' ∈ T', t - t' ∈ L := fun t ht => hT'.2.1 t (hT.1 t ht)
  have g : ∀ t' ∈ T', ∃ t ∈ T, t' - t ∈ L := fun t ht => hT.2.1 t (hT'.1 t ht)
  choose! i hi hi' using f
  choose! j hj hj' using g
  refine Finset.sum_nbij' i j hi hj ?_ ?_ ?_
  · intro t ht
    apply hT.2.2 _ (hj _ (hi t ht)) _ ht
    have h1 := hj' _ (hi t ht)
    have h2 := hi' t ht
    have : j (i t) - t = -((i t - j (i t)) + (t - i t)) := by abel
    rw [this]; exact L.neg_mem (L.add_mem h1 h2)
  · intro t ht
    apply hT'.2.2 _ (hi _ (hj t ht)) _ ht
    have h1 := hi' _ (hj t ht)
    have h2 := hj' t ht
    have : i (j t) - t = -((j t - i (j t)) + (t - j t)) := by abel
    rw [this]; exact L.neg_mem (L.add_mem h1 h2)
  · intro t ht
    exact hp.eq (hi' t ht)

theorem per_one : Per L (fun _ => (1 : ℂ)) := fun _ _ _ => rfl

theorem rep_card (hT : Rep L' L T) (hT' : Rep L' L T') : T.card = T'.card := by
  have := rep_sum_eq hT hT' (per_one (L := L))
  simpa using this

theorem rep_shift (hT : Rep L' L T) {a : V} (ha : a ∈ L') : Rep L' L (T.image (· + a)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact L'.add_mem (hT.1 s hs) ha
  · intro x hx
    obtain ⟨t, ht, h1⟩ := hT.2.1 (x - a) (L'.sub_mem hx ha)
    refine ⟨t + a, Finset.mem_image.2 ⟨t, ht, rfl⟩, ?_⟩
    have : x - (t + a) = x - a - t := by abel
    rwa [this]
  · intro t ht t' ht' h1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht'
    have : s + a - (s' + a) = s - s' := by abel
    rw [this] at h1
    rw [hT.2.2 s hs s' hs' h1]

theorem sum_shift (hT : Rep L' L T) (hp : Per L h) {a : V} (ha : a ∈ L') :
    ∑ t ∈ T, h (t + a) = ∑ t ∈ T, h t := by
  have := rep_sum_eq (rep_shift hT ha) hT hp
  rw [← this, Finset.sum_image]
  intro x _ y _ hxy
  exact add_right_cancel hxy

theorem sum_twist (hT : Rep L' L T) (hp : Per L h) {a : V} (ha : a ∈ L') {w : ℂ} (hw : w ≠ 1)
    (hh : ∀ x, h (x + a) = w * h x) : ∑ t ∈ T, h t = 0 := by
  have h1 := sum_shift hT hp ha
  simp only [hh, ← Finset.mul_sum] at h1
  have h2 : (w - 1) * ∑ t ∈ T, h t = 0 := by rw [sub_mul, h1]; ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hw
  · exact h3

def tw (T T' : Finset V) : Finset V := (T ×ˢ T').image fun p => p.1 + p.2

theorem tw_inj (hL : L₂ ≤ L) (hT : Rep L' L T) (hT' : Rep L L₂ T') :
    Set.InjOn (fun p : V × V => p.1 + p.2) (T ×ˢ T' : Finset (V × V)) := by
  rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h3
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
  simp only at h3
  have h4 : a - c = d - b := by
    have : a = c + d - b := by rw [← h3]; abel
    rw [this]; abel
  have h5 : a = c := hT.2.2 a h1.1 c h2.1 (by rw [h4]; exact L.sub_mem (hT'.1 d h2.2) (hT'.1 b h1.2))
  subst h5
  have h6 : b = d := add_left_cancel h3
  rw [h6]

theorem rep_tw (hL : L₂ ≤ L) (hL' : L ≤ L') (hT : Rep L' L T) (hT' : Rep L L₂ T') : Rep L' L₂ (tw T T') := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_product] at hab
    exact L'.add_mem (hT.1 a hab.1) (hL' (hT'.1 b hab.2))
  · intro x hx
    obtain ⟨t, ht, h1⟩ := hT.2.1 x hx
    obtain ⟨t', ht', h2⟩ := hT'.2.1 _ h1
    refine ⟨t + t', Finset.mem_image.2 ⟨(t, t'), Finset.mem_product.2 ⟨ht, ht'⟩, rfl⟩, ?_⟩
    have : x - (t + t') = x - t - t' := by abel
    rwa [this]
  · intro t ht t' ht' h1
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.1 ht'
    rw [Finset.mem_product] at hab hcd
    simp only at hab hcd h1 ⊢
    have h2 : a - c ∈ L := by
      have h3 : a - c = (a + b - (c + d)) + (d - b) := by abel
      rw [h3]
      exact L.add_mem (hL h1) (L.sub_mem (hT'.1 d hcd.2) (hT'.1 b hab.2))
    have h3 : a = c := hT.2.2 a hab.1 c hcd.1 h2
    subst h3
    have h4 : b - d ∈ L₂ := by
      have : b - d = a + b - (a + d) := by abel
      rw [this]; exact h1
    rw [hT'.2.2 b hab.2 d hcd.2 h4]

theorem sum_tw (hL : L₂ ≤ L) (hT : Rep L' L T) (hT' : Rep L L₂ T') (f : V → ℂ) :
    ∑ x ∈ tw T T', f x = ∑ t ∈ T, ∑ t' ∈ T', f (t + t') := by
  rw [tw, Finset.sum_image (tw_inj hL hT hT'), Finset.sum_product]

theorem card_tw (hL : L₂ ≤ L) (hT : Rep L' L T) (hT' : Rep L L₂ T') :
    (tw T T').card = T.card * T'.card := by
  rw [tw, Finset.card_image_of_injOn (tw_inj hL hT hT'), Finset.card_product]

theorem sum_tw_per (hL : L₂ ≤ L) (hT : Rep L' L T) (hT' : Rep L L₂ T') (hp : Per L h) :
    ∑ x ∈ tw T T', h x = T'.card * ∑ t ∈ T, h t := by
  rw [sum_tw hL hT hT', Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl fun t' ht' => hp t t' (hT'.1 t' ht')]
  simp

theorem rep_of_cover {C : Finset V} (hC : ∀ c ∈ C, c ∈ L') (hcov : ∀ x ∈ L', ∃ c ∈ C, x - c ∈ L) :
    ∃ T, Rep L' L T := by
  have key : ∀ C : Finset V, (∀ c ∈ C, c ∈ L') → ∃ T : Finset V, (∀ t ∈ T, t ∈ L') ∧
      (∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L → t = t') ∧ ∀ c ∈ C, ∃ t ∈ T, c - t ∈ L := by
    intro C
    induction C using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simp, by simp, by simp⟩
    | insert a C ha ih =>
      intro hC
      obtain ⟨T, h1, h2, h3⟩ := ih fun c hc => hC c (Finset.mem_insert_of_mem hc)
      by_cases hex : ∃ t ∈ T, a - t ∈ L
      · refine ⟨T, h1, h2, ?_⟩
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hex
        · exact h3 c hc
      · simp only [not_exists, not_and] at hex
        refine ⟨insert a T, ?_, ?_, ?_⟩
        · intro t ht
          rcases Finset.mem_insert.1 ht with rfl | ht
          · exact hC _ (Finset.mem_insert_self _ _)
          · exact h1 t ht
        · intro t ht t' ht' h4
          rcases Finset.mem_insert.1 ht with h6 | h6 <;> rcases Finset.mem_insert.1 ht' with h7 | h7
          · rw [h6, h7]
          · rw [h6] at h4; exact absurd h4 (hex _ h7)
          · have : a - t ∈ L := by
              rw [h7] at h4
              have := L.neg_mem h4
              rwa [neg_sub] at this
            exact absurd this (hex _ h6)
          · exact h2 t h6 t' h7 h4
        · intro c hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact ⟨c, Finset.mem_insert_self _ _, by simp⟩
          · obtain ⟨t, ht, h5⟩ := h3 c hc
            exact ⟨t, Finset.mem_insert_of_mem ht, h5⟩
  obtain ⟨T, h1, h2, h3⟩ := key C hC
  refine ⟨T, h1, ?_, h2⟩
  intro x hx
  obtain ⟨c, hc, h4⟩ := hcov x hx
  obtain ⟨t, ht, h5⟩ := h3 c hc
  refine ⟨t, ht, ?_⟩
  have : x - t = (x - c) + (c - t) := by abel
  rw [this]; exact L.add_mem h4 h5

theorem rep_coarser (hT : Rep L' L T) (hLM : L ≤ M) : ∃ T₂, Rep L' M T₂ :=
  rep_of_cover hT.1 fun x hx => by
    obtain ⟨t, ht, h1⟩ := hT.2.1 x hx
    exact ⟨t, ht, hLM h1⟩

theorem rep_filter (hT : Rep L' L T) (hLM : L ≤ M) (hML : M ≤ L') : Rep M L (T.filter (· ∈ M)) := by
  refine ⟨fun t ht => (Finset.mem_filter.1 ht).2, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, h1⟩ := hT.2.1 x (hML hx)
    refine ⟨t, Finset.mem_filter.2 ⟨ht, ?_⟩, h1⟩
    have : t = x - (x - t) := by abel
    rw [this]; exact M.sub_mem hx (hLM h1)
  · intro t ht t' ht' h1
    exact hT.2.2 t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1 h1

theorem sum_filter_supp (hT : Rep L' L T) (hz : ∀ x, x ∉ M → h x = 0) :
    ∑ t ∈ T.filter (· ∈ M), h t = ∑ t ∈ T, h t := by
  apply Finset.sum_filter_of_ne
  intro x _ hx
  by_contra h1
  exact hx (hz x h1)

theorem finsum_quot (hT : Rep L' M T) (hp : Per M h) (hz : ∀ x, x ∉ L' → h x = 0) :
    ∑ᶠ x : V ⧸ M, h (Quotient.out x) = ∑ t ∈ T, h t := by
  have hout : ∀ x : V ⧸ M, (Submodule.Quotient.mk (Quotient.out x) : V ⧸ M) = x := fun x => Quotient.out_eq x
  have h0 : ∀ t : V, h (Quotient.out (Submodule.Quotient.mk t : V ⧸ M)) = h t := by
    intro t
    apply hp.eq
    rw [← Submodule.Quotient.eq, hout]
  have hinj : Set.InjOn (fun t : V => (Submodule.Quotient.mk t : V ⧸ M)) (T : Set V) := by
    intro t ht t' ht' h1
    exact hT.2.2 t ht t' ht' ((Submodule.Quotient.eq M).1 h1)
  rw [finsum_eq_sum_of_support_subset (s := T.image fun t => (Submodule.Quotient.mk t : V ⧸ M))]
  · rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun t _ => h0 t
  · intro x hx
    have h1 : Quotient.out x ∈ L' := by
      by_contra h2
      exact hx (hz _ h2)
    obtain ⟨t, ht, h2⟩ := hT.2.1 _ h1
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, ?_⟩)
    rw [← hout x]
    exact ((Submodule.Quotient.eq M).2 h2).symm

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]

theorem mem_integers_of_norm_le_one {x : F} (h : ‖x‖ ≤ 1) : x ∈ oF F := Subring.subset_closure h

theorem norm_of_mem [IsUltrametricDist F] {x : F} (h : x ∈ oF F) : ‖x‖ ≤ 1 := by
  refine Subring.closure_induction (p := fun x _ => ‖x‖ ≤ 1) (fun y hy => hy) ?_ ?_ ?_ ?_ ?_ h
  · simp
  · simp
  · intro a b _ _ ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  · intro a _ ha
    simpa using ha
  · intro a b _ _ ha hb
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb

theorem smul_mem' (M : Submodule (oF F) V) {u : F} (hu : ‖u‖ ≤ 1) {x : V} (hx : x ∈ M) : u • x ∈ M :=
  M.smul_mem (⟨u, mem_integers_of_norm_le_one hu⟩ : oF F) hx

def UniformizerPowerLattice (ϖ : F) (L₀ : Submodule (oF F) V) (k : ℤ) : Submodule (oF F) V where
  carrier := {x | (ϖ ^ (-k)) • x ∈ L₀}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, smul_add] at *
    exact L₀.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    have : (ϖ ^ (-k)) • (c • x) = c • ((ϖ ^ (-k)) • x) := by
      rw [Subring.smul_def, smul_comm]; rfl
    rw [this]; exact L₀.smul_mem c hx

theorem mem_uniformizerPowerLattice {ϖ : F} {L₀ : Submodule (oF F) V} {k : ℤ} {x : V} : x ∈ UniformizerPowerLattice ϖ L₀ k ↔ (ϖ ^ (-k)) • x ∈ L₀ := Iff.rfl

structure IsSelfDualLatticeData (q : ℕ) (ϖ : F) (ψ : AddChar F ℂ) (β : V → V → F) (L₀ : Submodule (oF F) V) : Prop where
  lf : LF F q ϖ
  cnd : HasUnitConductor₂ ϖ ψ
  addl : ∀ x x' y, β (x + x') y = β x y + β x' y
  smull : ∀ (a : F) x y, β (a • x) y = a * β x y
  symm : ∀ x y, β x y = β y x
  lat : Lat L₀
  sd : ∀ y, (∀ x ∈ L₀, ‖β x y‖ ≤ 1) ↔ y ∈ L₀

variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ} {β : V → V → F} {L₀ : Submodule (oF F) V}

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem ult : IsUltrametricDist F := S.lf.ultra
theorem ne : ϖ ≠ 0 := S.lf.ne
theorem addr (x y y' : V) : β x (y + y') = β x y + β x y' := by
  rw [S.symm, S.addl, S.symm y, S.symm y']
theorem smulr (a : F) (x y : V) : β x (a • y) = a * β x y := by
  rw [S.symm, S.smull, S.symm]
theorem zerol (y : V) : β 0 y = 0 := by
  have := S.smull 0 0 y
  simpa using this
theorem zeror (y : V) : β y 0 = 0 := by rw [S.symm, S.zerol]
theorem form_neg_left₂ (x y : V) : β (-x) y = - β x y := by
  have := S.smull (-1) x y
  simpa using this
theorem form_neg_right₂ (x y : V) : β x (-y) = - β x y := by rw [S.symm, S.form_neg_left₂, S.symm]
theorem form_sub_left₂ (x x' y : V) : β (x - x') y = β x y - β x' y := by
  rw [sub_eq_add_neg, S.addl, S.form_neg_left₂, sub_eq_add_neg]

theorem zpow_mul_self (a b : ℤ) : ϖ ^ a * ϖ ^ b = ϖ ^ (a + b) := (zpow_add₀ S.ne a b).symm

theorem norm_zpow_le {k : ℤ} (hk : 0 ≤ k) : ‖ϖ ^ k‖ ≤ 1 := by
  rw [norm_zpow]
  exact zpow_le_one₀ (norm_pos_iff.2 S.ne) S.lf.lt.le hk

theorem smul_smul_z (a b : ℤ) (x : V) : ϖ ^ a • ϖ ^ b • x = ϖ ^ (a + b) • x := by
  rw [smul_smul, S.zpow_mul_self]

theorem Lk_antitone {a b : ℤ} (h : a ≤ b) : UniformizerPowerLattice ϖ L₀ b ≤ UniformizerPowerLattice ϖ L₀ a := by
  intro x hx
  rw [mem_uniformizerPowerLattice] at *
  have : ϖ ^ (-a) • x = ϖ ^ (b - a) • ϖ ^ (-b) • x := by
    have e : b - a + -b = -a := by ring
    rw [S.smul_smul_z, e]
  rw [this]
  exact smul_mem' _ (S.norm_zpow_le (by omega)) hx

omit S in
theorem Lk_zero_eq_self : UniformizerPowerLattice ϖ L₀ 0 = L₀ := by
  ext x; simp [mem_uniformizerPowerLattice]

theorem mem_Lk_iff_zpow_smul_mem {a : ℤ} (k : ℤ) {x : V} : x ∈ UniformizerPowerLattice ϖ L₀ a ↔ ϖ ^ k • x ∈ UniformizerPowerLattice ϖ L₀ (a + k) := by
  rw [mem_uniformizerPowerLattice, mem_uniformizerPowerLattice, S.smul_smul_z]
  have : -(a + k) + k = -a := by ring
  rw [this]

theorem sd_le {x y : V} (hx : x ∈ L₀) (hy : y ∈ L₀) : ‖β x y‖ ≤ 1 := (S.sd y).2 hy x hx

theorem pair_le {a b : ℤ} (hab : 0 ≤ a + b) {m y : V} (hm : m ∈ UniformizerPowerLattice ϖ L₀ a) (hy : y ∈ UniformizerPowerLattice ϖ L₀ b) : ‖β m y‖ ≤ 1 := by
  have h1 := S.sd_le hm hy
  rw [S.smull, S.smulr] at h1
  have h2 : β m y = ϖ ^ (a + b) * (ϖ ^ (-a) * (ϖ ^ (-b) * β m y)) := by
    have : ϖ ^ (a + b) * (ϖ ^ (-a) * (ϖ ^ (-b))) = 1 := by
      have e : a + b + (-a + -b) = 0 := by ring
      rw [S.zpow_mul_self, S.zpow_mul_self, e, zpow_zero]
    rw [← mul_assoc (ϖ ^ (-a)), ← mul_assoc, this, one_mul]
  rw [h2, norm_mul]
  exact mul_le_one₀ (S.norm_zpow_le hab) (norm_nonneg _) h1

theorem addChar_eq_one_of_norm_le_one₂ {z : F} (hz : ‖z‖ ≤ 1) : ψ z = 1 := S.cnd.1 z hz

theorem exists_psi {M : Submodule (oF F) V} {x y : V} (hx : x ∈ M) (h1 : ¬ ‖β x y‖ ≤ 1) : ∃ a ∈ M, ψ (β a y) ≠ 1 := by
  obtain ⟨z, hz, hz'⟩ := S.cnd.2
  have hb : 1 < ‖β x y‖ := not_le.1 h1
  set b := β x y with hbdef
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hb; simp at hb; linarith
  have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 S.ne
  have h2 : ‖b⁻¹‖ ≤ ‖ϖ‖ := S.lf.disc _ (by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hb)
  refine ⟨(z * b⁻¹) • x, smul_mem' _ ?_ hx, ?_⟩
  · rw [norm_mul]
    calc ‖z‖ * ‖b⁻¹‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := mul_le_mul hz h2 (norm_nonneg _) (by positivity)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [S.smull, ← hbdef, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    exact hz'

def perpSubmodule (S : IsSelfDualLatticeData q ϖ ψ β L₀) (M : Submodule (oF F) V) : Submodule (oF F) V where
  carrier := {y | ∀ x ∈ M, ‖β x y‖ ≤ 1}
  add_mem' := by
    intro a b ha hb x hx
    have := S.ult
    rw [S.addr]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha x hx) (hb x hx))
  zero_mem' := by
    intro x _
    simp [S.zeror]
  smul_mem' := by
    intro c y hy x hx
    have := S.ult
    rw [Subring.smul_def, S.smulr, norm_mul]
    exact mul_le_one₀ (norm_of_mem c.2) (norm_nonneg _) (hy x hx)

theorem perp_eq (M : Submodule (oF F) V) : perp β M = S.perpSubmodule M := by
  have : {y | ∀ x ∈ M, ‖β x y‖ ≤ 1} = (S.perpSubmodule M : Set V) := rfl
  rw [perp, this, Submodule.span_eq]

theorem mem_perp {M : Submodule (oF F) V} {y : V} : y ∈ perp β M ↔ ∀ x ∈ M, ‖β x y‖ ≤ 1 := by
  rw [S.perp_eq]; rfl

theorem perp_anti {M M' : Submodule (oF F) V} (h : M ≤ M') : perp β M' ≤ perp β M := by
  intro y hy
  rw [S.mem_perp] at *
  exact fun x hx => hy x (h hx)

theorem mem_perp_uniformizerPowerLattice {k : ℤ} {y : V} : y ∈ perp β (UniformizerPowerLattice ϖ L₀ k) ↔ y ∈ UniformizerPowerLattice ϖ L₀ (-k) := by
  rw [S.mem_perp]
  constructor
  · intro h
    rw [mem_uniformizerPowerLattice, neg_neg, ← S.sd]
    intro x hx
    have h1 : ϖ ^ k • x ∈ UniformizerPowerLattice ϖ L₀ k := by
      rw [mem_uniformizerPowerLattice, S.smul_smul_z]; simpa using hx
    have := h _ h1
    rwa [S.smull, ← S.smulr] at this
  · intro h x hx
    exact S.pair_le (by omega) hx h

end IsSelfDualLatticeData
end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ} {β : V → V → F} {L₀ : Submodule (oF F) V}

theorem rep_self (L : Submodule (oF F) V) : Rep L L {(0 : V)} := by
  refine ⟨by simp [L.zero_mem], fun x hx => ⟨0, by simp, by simpa using hx⟩, by simp⟩

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem pow_small (a : F) : ∃ n : ℕ, ‖ϖ ^ (n : ℤ) * a‖ ≤ 1 := by
  have hp : 0 < (‖a‖ + 1)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp S.lf.lt
  refine ⟨n, ?_⟩
  rw [norm_mul, norm_zpow, zpow_natCast]
  have h1 : ‖ϖ‖ ^ n * ‖a‖ ≤ (‖a‖ + 1)⁻¹ * (‖a‖ + 1) :=
    mul_le_mul hn.le (by linarith) (norm_nonneg _) hp.le
  rwa [inv_mul_cancel₀ (by positivity)] at h1

theorem span_pow (P : Submodule (oF F) V) {v : V} (hv : v ∈ Submodule.span F (P : Set V)) :
    ∃ k : ℕ, ∀ j : ℤ, (k : ℤ) ≤ j → ϖ ^ j • v ∈ P := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨0, fun j hj => smul_mem' _ (S.norm_zpow_le (by omega)) hx⟩
  | zero => exact ⟨0, fun j _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨max k l, fun j hj => ?_⟩
    rw [smul_add]
    exact P.add_mem (hk j (by omega)) (hl j (by omega))
  | smul a x _ hx =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨n, hn⟩ := S.pow_small a
    refine ⟨k + n, fun j hj => ?_⟩
    have : ϖ ^ j • a • x = (ϖ ^ (n : ℤ) * a) • ϖ ^ (j - n) • x := by
      rw [smul_smul, smul_smul, mul_comm (ϖ ^ (n : ℤ)) a, mul_assoc, S.zpow_mul_self, mul_comm]
      congr 2; ring_nf
    rw [this]
    exact smul_mem' _ hn (hk _ (by push_cast at hj; omega))

theorem fg_le {M P : Submodule (oF F) V} (hM : M.FG) (hP : Submodule.span F (P : Set V) = ⊤) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → M ≤ UniformizerPowerLattice ϖ P (-N') := by
  obtain ⟨G, rfl⟩ := hM
  have h1 : ∀ g : V, ∃ k : ℕ, ∀ j : ℤ, (k : ℤ) ≤ j → ϖ ^ j • g ∈ P := fun g =>
    S.span_pow P (by rw [hP]; trivial)
  choose k hk using h1
  refine ⟨G.sup k, fun N' hN => Submodule.span_le.2 fun g hg => ?_⟩
  have h2 : k g ≤ N' := (Finset.le_sup (f := k) hg).trans hN
  show ϖ ^ (- -(N' : ℤ)) • g ∈ P
  rw [neg_neg]
  exact hk g _ (by omega)

theorem lat_bounds {M : Submodule (oF F) V} (hM : Lat M) :
    ∃ N : ℕ, ∀ N' : ℕ, N ≤ N' → UniformizerPowerLattice ϖ L₀ N' ≤ M ∧ M ≤ UniformizerPowerLattice ϖ L₀ (-N') := by
  obtain ⟨N₁, h1⟩ := S.fg_le hM.1 S.lat.2
  obtain ⟨N₂, h2⟩ := S.fg_le S.lat.1 hM.2
  refine ⟨max N₁ N₂, fun N' hN => ⟨fun x hx => ?_, h1 N' (by omega)⟩⟩
  have h3 := h2 N' (by omega) hx
  have h4 : ϖ ^ (- -(N' : ℤ)) • ϖ ^ (-(N' : ℤ)) • x ∈ M := h3
  rw [S.smul_smul_z] at h4
  simpa using h4

theorem isLattice_uniformizerPowerLattice (k : ℤ) : Lat (UniformizerPowerLattice ϖ L₀ k) := by
  constructor
  · let f : V →ₗ[oF F] V :=
      { toFun := fun x => ϖ ^ k • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          rw [Subring.smul_def, Subring.smul_def, smul_comm] }
    have : UniformizerPowerLattice ϖ L₀ k = L₀.map f := by
      ext x
      constructor
      · intro hx
        refine ⟨_, hx, ?_⟩
        show ϖ ^ k • ϖ ^ (-k) • x = x
        rw [S.smul_smul_z]; simp
      · rintro ⟨y, hy, rfl⟩
        show ϖ ^ (-k) • ϖ ^ k • y ∈ L₀
        rw [S.smul_smul_z]; simpa using hy
    rw [this]
    exact S.lat.1.map f
  · rw [eq_top_iff]
    intro v _
    obtain ⟨k₀, hk₀⟩ := S.span_pow L₀ (v := v) (by rw [S.lat.2]; trivial)
    have hw : ϖ ^ ((k₀ : ℤ) + k) • v ∈ UniformizerPowerLattice ϖ L₀ k := by
      rw [mem_uniformizerPowerLattice, S.smul_smul_z]
      have : -k + (k₀ + k) = (k₀ : ℤ) := by ring
      rw [this]
      exact hk₀ _ le_rfl
    have h1 := Submodule.smul_mem _ (ϖ ^ (-((k₀ : ℤ) + k))) (Submodule.subset_span (R := F) hw)
    rw [S.smul_smul_z] at h1
    simpa using h1

theorem rep_step : ∃ T, Rep (UniformizerPowerLattice ϖ L₀ 0) (UniformizerPowerLattice ϖ L₀ 1) T := by
  have := S.ult
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 S.lat.1
  obtain ⟨s, -, hs1, -, hs3⟩ := S.lf.card
  have hgm : ∀ i, g i ∈ L₀ := fun i => by
    rw [← hg]; exact Submodule.subset_span ⟨i, rfl⟩
  apply rep_of_cover (C := (Fintype.piFinset fun _ : Fin n => s).image fun f => ∑ i, f i • g i)
  · intro c hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hc
    rw [Lk_zero_eq_self]
    exact L₀.sum_mem fun i _ => smul_mem' _ (hs1 _ (Fintype.mem_piFinset.1 hf i)) (hgm i)
  · intro x hx
    rw [Lk_zero_eq_self, ← hg] at hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    have h1 : ∀ i, ∃ y ∈ s, ‖(c i : F) - y‖ < 1 := fun i => hs3 _ (norm_of_mem (c i).2)
    choose f hf hf' using h1
    refine ⟨∑ i, f i • g i, Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hf, rfl⟩, ?_⟩
    rw [mem_uniformizerPowerLattice, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine L₀.sum_mem fun i _ => ?_
    have h2 : ϖ ^ (-(1 : ℤ)) • (c i • g i - f i • g i) = (ϖ⁻¹ * ((c i : F) - f i)) • g i := by
      rw [Subring.smul_def, ← sub_smul, smul_smul, zpow_neg_one]
    rw [h2]
    refine smul_mem' _ ?_ (hgm i)
    have h3 := S.lf.disc _ (hf' i)
    have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 S.ne
    rw [norm_mul, norm_inv]
    calc ‖ϖ‖⁻¹ * ‖(c i : F) - f i‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem rep_scale {a b : ℤ} {T : Finset V} (k : ℤ) (hT : Rep (UniformizerPowerLattice ϖ L₀ a) (UniformizerPowerLattice ϖ L₀ b) T) :
    Rep (UniformizerPowerLattice ϖ L₀ (a + k)) (UniformizerPowerLattice ϖ L₀ (b + k)) (T.image (ϖ ^ k • ·)) := by
  have hne : ϖ ^ k ≠ 0 := zpow_ne_zero _ S.ne
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact (S.mem_Lk_iff_zpow_smul_mem k).1 (hT.1 s hs)
  · intro x hx
    have h1 : ϖ ^ (-k) • x ∈ UniformizerPowerLattice ϖ L₀ a := by
      rw [S.mem_Lk_iff_zpow_smul_mem k, S.smul_smul_z]; simpa using hx
    obtain ⟨t, ht, h2⟩ := hT.2.1 _ h1
    refine ⟨ϖ ^ k • t, Finset.mem_image.2 ⟨t, ht, rfl⟩, ?_⟩
    have h3 := (S.mem_Lk_iff_zpow_smul_mem k).1 h2
    rw [smul_sub, S.smul_smul_z] at h3
    simpa using h3
  · intro t ht t' ht' h1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht'
    rw [← smul_sub] at h1
    rw [hT.2.2 s hs s' hs' ((S.mem_Lk_iff_zpow_smul_mem k).2 h1)]

theorem exists_e : ∃ e : ℕ, 0 < e ∧ ∀ (n : ℕ) (a : ℤ), ∃ T, Rep (UniformizerPowerLattice ϖ L₀ a) (UniformizerPowerLattice ϖ L₀ (a + n)) T ∧ T.card = e ^ n := by
  obtain ⟨T₁, h1⟩ := S.rep_step
  have hpos : 0 < T₁.card := by
    obtain ⟨t, ht, _⟩ := h1.2.1 0 (Submodule.zero_mem _)
    exact Finset.card_pos.2 ⟨t, ht⟩
  refine ⟨T₁.card, hpos, fun n => ?_⟩
  induction n with
  | zero =>
    intro a
    exact ⟨{0}, by simpa using rep_self _, by simp⟩
  | succ n ih =>
    intro a
    obtain ⟨T, hT, hc⟩ := ih a
    have h2 := S.rep_scale (a + n) h1
    have e1 : (0 : ℤ) + (a + n) = a + n := by ring
    have e2 : (1 : ℤ) + (a + n) = a + (n + 1 : ℕ) := by push_cast; ring
    rw [e1, e2] at h2
    have hle : UniformizerPowerLattice ϖ L₀ (a + (n + 1 : ℕ)) ≤ UniformizerPowerLattice ϖ L₀ (a + n) := S.Lk_antitone (by push_cast; omega)
    have hle' : UniformizerPowerLattice ϖ L₀ (a + n) ≤ UniformizerPowerLattice ϖ L₀ a := S.Lk_antitone (by omega)
    refine ⟨_, rep_tw hle hle' hT h2, ?_⟩
    rw [card_tw hle hT h2, hc, Finset.card_image_of_injective, pow_succ]
    intro x y hxy
    exact smul_right_injective V (zpow_ne_zero _ S.ne) hxy

def e (S : IsSelfDualLatticeData q ϖ ψ β L₀) : ℕ := Classical.choose S.exists_e
theorem e_pos : 0 < S.e := (Classical.choose_spec S.exists_e).1
theorem rep_ex (n : ℕ) (a : ℤ) : ∃ T, Rep (UniformizerPowerLattice ϖ L₀ a) (UniformizerPowerLattice ϖ L₀ (a + n)) T := by
  obtain ⟨T, h, _⟩ := (Classical.choose_spec S.exists_e).2 n a
  exact ⟨T, h⟩
theorem card_chain {n : ℕ} {a : ℤ} {T : Finset V} (hT : Rep (UniformizerPowerLattice ϖ L₀ a) (UniformizerPowerLattice ϖ L₀ (a + n)) T) : T.card = S.e ^ n := by
  obtain ⟨T', h, hc⟩ := (Classical.choose_spec S.exists_e).2 n a
  rw [rep_card hT h, hc]; rfl

end IsSelfDualLatticeData
end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ} {β : V → V → F} {L₀ : Submodule (oF F) V}

theorem latticeIndex_eq_card {M N : Submodule (oF F) V} {T : Finset V} (hT : Rep M (M ⊓ N) T) : ix M N = T.card := by
  let f : T → M ⧸ N.comap M.subtype := fun t => Submodule.Quotient.mk ⟨t, hT.1 t t.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h1 := (Submodule.Quotient.eq _).1 hab
      have h2 : (a : V) - b ∈ N := h1
      exact Subtype.ext (hT.2.2 a a.2 b b.2 ⟨M.sub_mem (hT.1 a a.2) (hT.1 b b.2), h2⟩)
    · intro x
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨t, ht, h1⟩ := hT.2.1 y hy
      refine ⟨⟨t, ht⟩, ?_⟩
      refine (Submodule.Quotient.eq _).2 ?_
      have h2 : t - y ∈ N := by
        have := N.neg_mem h1.2
        rwa [neg_sub] at this
      exact h2
  rw [ix, ← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem per_psi {L : Submodule (oF F) V} {y : V} (hy : ∀ m ∈ L, ‖β m y‖ ≤ 1) : Per L (fun x => ψ (β x y)) := by
  intro x m hm
  simp only
  rw [S.addl, AddChar.map_add_eq_mul, S.addChar_eq_one_of_norm_le_one₂ (hy m hm), mul_one]

theorem char_sum {M₁ L : Submodule (oF F) V} {T₁ : Finset V} (hT : Rep M₁ L T₁) {y : V} (hy : ∀ m ∈ L, ‖β m y‖ ≤ 1) :
    ∑ t ∈ T₁, ψ (β t y) = if (∀ x ∈ M₁, ‖β x y‖ ≤ 1) then (T₁.card : ℂ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl fun t ht => S.addChar_eq_one_of_norm_le_one₂ (h t (hT.1 t ht))]; simp
  · simp only [not_forall] at h
    obtain ⟨x, hx, h1⟩ := h
    obtain ⟨a, ha, ha'⟩ := S.exists_psi hx h1
    refine sum_twist hT (S.per_psi hy) ha ha' fun x => ?_
    rw [S.addl, AddChar.map_add_eq_mul, mul_comm]

theorem duality {N : ℤ} {T Tm Tp : Finset V} {M : Submodule (oF F) V} (h1 : UniformizerPowerLattice ϖ L₀ N ≤ M) (h2 : M ≤ UniformizerPowerLattice ϖ L₀ (-N))
    (hT : Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T) (hTm : Rep M (UniformizerPowerLattice ϖ L₀ N) Tm) (hTp : Rep (perp β M) (UniformizerPowerLattice ϖ L₀ N) Tp) :
    Tm.card * Tp.card = T.card := by
  have hLP : UniformizerPowerLattice ϖ L₀ N ≤ perp β M := fun y hy => S.mem_perp.2 fun x hx => S.pair_le (by omega) (h2 hx) hy
  have hPL : perp β M ≤ UniformizerPowerLattice ϖ L₀ (-N) := fun y hy => S.mem_perp_uniformizerPowerLattice.1 (S.perp_anti h1 hy)
  have A : ∑ g ∈ T, ∑ h ∈ Tm, ψ (β g h) = T.card := by
    rw [Finset.sum_comm]
    have h3 : ∀ h ∈ Tm, ∑ g ∈ T, ψ (β g h) = if h ∈ UniformizerPowerLattice ϖ L₀ N then (T.card : ℂ) else 0 := by
      intro h hh
      rw [S.char_sum hT fun m hm => S.pair_le (by omega) hm (h2 (hTm.1 h hh))]
      have : (∀ x ∈ UniformizerPowerLattice ϖ L₀ (-N), ‖β x h‖ ≤ 1) ↔ h ∈ UniformizerPowerLattice ϖ L₀ N := by
        rw [← S.mem_perp, S.mem_perp_uniformizerPowerLattice, neg_neg]
      simp only [this]
    rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const]
    have h4 := rep_filter hTm (le_refl _) h1
    have h5 : (Tm.filter (· ∈ UniformizerPowerLattice ϖ L₀ N)).card = 1 := by
      rw [rep_card h4 (rep_self _)]; simp
    simp [h5]
  have B : ∑ g ∈ T, ∑ h ∈ Tm, ψ (β g h) = Tm.card * Tp.card := by
    have h3 : ∀ g ∈ T, ∑ h ∈ Tm, ψ (β g h) = if g ∈ perp β M then (Tm.card : ℂ) else 0 := by
      intro g hg
      have h4 := S.char_sum hTm (y := g) fun m hm => S.pair_le (by omega) hm (hT.1 g hg)
      have h5 : (∀ x ∈ M, ‖β x g‖ ≤ 1) ↔ g ∈ perp β M := S.mem_perp.symm
      simp only [h5] at h4
      rw [← h4]
      exact Finset.sum_congr rfl fun h _ => by rw [S.symm]
    rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const]
    have h4 := rep_filter hT hLP hPL
    rw [rep_card h4 hTp]
    simp [mul_comm]
  have := A.symm.trans B
  exact_mod_cast this.symm

theorem vol_eq {N : ℤ} {T Tm : Finset V} {M : Submodule (oF F) V} (h1 : UniformizerPowerLattice ϖ L₀ N ≤ M) (h2 : M ≤ UniformizerPowerLattice ϖ L₀ (-N))
    (hT : Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T) (hTm : Rep M (UniformizerPowerLattice ϖ L₀ N) Tm) :
    vol β M = Tm.card / Real.sqrt T.card := by
  have hLP : UniformizerPowerLattice ϖ L₀ N ≤ perp β M := fun y hy => S.mem_perp.2 fun x hx => S.pair_le (by omega) (h2 hx) hy
  have hPL : perp β M ≤ UniformizerPowerLattice ϖ L₀ (-N) := fun y hy => S.mem_perp_uniformizerPowerLattice.1 (S.perp_anti h1 hy)
  set P := perp β M with hP
  have hLI : UniformizerPowerLattice ϖ L₀ N ≤ M ⊓ P := le_inf h1 hLP
  have hTp := rep_filter hT hLP hPL
  set Tp := T.filter (· ∈ P)
  have hdual := S.duality h1 h2 hT hTm hTp
  obtain ⟨Tb, hTb⟩ := rep_coarser hTm hLI
  obtain ⟨Tc, hTc⟩ := rep_coarser hTp (show UniformizerPowerLattice ϖ L₀ N ≤ P ⊓ M by rw [inf_comm]; exact hLI)
  have hTi := rep_filter hTm hLI inf_le_left
  set Ti := Tm.filter (· ∈ M ⊓ P)
  have hc1 : Tm.card = Tb.card * Ti.card := by
    rw [rep_card hTm (rep_tw hLI inf_le_left hTb hTi), card_tw hLI hTb hTi]
  have hTc' : Rep P (M ⊓ P) Tc := by rwa [inf_comm] at hTc
  have hc2 : Tp.card = Tc.card * Ti.card := by
    rw [rep_card hTp (rep_tw hLI inf_le_right hTc' hTi), card_tw hLI hTc' hTi]
  have hi : 0 < Ti.card := by
    obtain ⟨t, ht, _⟩ := hTi.2.1 0 (Submodule.zero_mem _)
    exact Finset.card_pos.2 ⟨t, ht⟩
  have hc : 0 < Tc.card := by
    obtain ⟨t, ht, _⟩ := hTc.2.1 0 (Submodule.zero_mem _)
    exact Finset.card_pos.2 ⟨t, ht⟩
  have hb : 0 < Tb.card := by
    obtain ⟨t, ht, _⟩ := hTb.2.1 0 (Submodule.zero_mem _)
    exact Finset.card_pos.2 ⟨t, ht⟩
  rw [vol, latticeIndex_eq_card hTb, latticeIndex_eq_card hTc]
  have hD : (T.card : ℝ) = Tm.card * Tp.card := by exact_mod_cast hdual.symm
  have hb' : (0 : ℝ) < Tb.card := by exact_mod_cast hb
  have hc' : (0 : ℝ) < Tc.card := by exact_mod_cast hc
  have hi' : (0 : ℝ) < Ti.card := by exact_mod_cast hi
  have hm' : (Tm.card : ℝ) = Tb.card * Ti.card := by exact_mod_cast hc1
  have hp' : (Tp.card : ℝ) = Tc.card * Ti.card := by exact_mod_cast hc2
  have h3 : (Tb.card : ℝ) / Tc.card = (Tm.card : ℝ) ^ 2 / T.card := by
    rw [hD, hm', hp']; field_simp
  rw [h3, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

theorem rep_sym {N : ℕ} {T : Finset V} (hT : Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T) :
    Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ (-N + (2 * N : ℕ))) T := by
  have : -(N : ℤ) + (2 * N : ℕ) = N := by push_cast; ring
  rwa [this]

theorem exists_rep (N : ℕ) : ∃ T, Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T := by
  obtain ⟨T, hT⟩ := S.rep_ex (2 * N) (-N)
  have : -(N : ℤ) + (2 * N : ℕ) = N := by push_cast; ring
  rw [this] at hT
  exact ⟨T, hT⟩

theorem sqrt_card {N : ℕ} {T : Finset V} (hT : Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T) :
    Real.sqrt T.card = (S.e : ℝ) ^ N := by
  rw [S.card_chain (S.rep_sym hT)]
  push_cast
  rw [pow_mul', Real.sqrt_sq (by positivity)]

theorem Lk_natCast_le_Lk_neg (N : ℕ) : UniformizerPowerLattice ϖ L₀ N ≤ UniformizerPowerLattice ϖ L₀ (-N) := S.Lk_antitone (by omega)

end IsSelfDualLatticeData

def IsPeriodicSupportedAtLevel (ϖ : F) (L₀ : Submodule (oF F) V) (N : ℕ) (Φ : V → ℂ) : Prop :=
  Per (UniformizerPowerLattice ϖ L₀ N) Φ ∧ ∀ x, x ∉ UniformizerPowerLattice ϖ L₀ (-N) → Φ x = 0

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem latticeIntegral_eq_sum_div {N : ℕ} {T : Finset V} {Φ : V → ℂ} (hT : Rep (UniformizerPowerLattice ϖ L₀ (-N)) (UniformizerPowerLattice ϖ L₀ N) T) (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) :
    sint β Φ = (∑ t ∈ T, Φ t) / (S.e : ℂ) ^ N := by
  have hex : ∃ M : Submodule (oF F) V, Lat M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x := ⟨_, S.isLattice_uniformizerPowerLattice N, hΦ.1⟩
  obtain ⟨hM, hper⟩ := Classical.epsilon_spec hex
  rw [sint]
  set M := Classical.epsilon fun M : Submodule (oF F) V => Lat M ∧ ∀ x, ∀ m ∈ M, Φ (x + m) = Φ x with hMdef
  obtain ⟨N₀, hN₀⟩ := S.lat_bounds hM
  set K := max N N₀ with hK
  obtain ⟨h1, h2⟩ := hN₀ K (by omega)
  obtain ⟨TK, hTK⟩ := S.exists_rep K
  have hm := rep_filter hTK h1 h2
  set Tm := TK.filter (· ∈ M)
  obtain ⟨Tq, hTq⟩ := rep_coarser hTK h1
  have hsupp : ∀ x, x ∉ UniformizerPowerLattice ϖ L₀ (-K) → Φ x = 0 := fun x hx =>
    hΦ.2 x fun h3 => hx (S.Lk_antitone (by omega) h3)
  rw [S.vol_eq h1 h2 hTK hm, finsum_quot hTq hper hsupp, S.sqrt_card hTK]
  have hperK : Per (UniformizerPowerLattice ϖ L₀ K) Φ := fun x m hm' => hper x m (h1 hm')
  have e1 : ∑ t ∈ TK, Φ t = Tm.card * ∑ t ∈ Tq, Φ t := by
    rw [rep_sum_eq hTK (rep_tw h1 h2 hTq hm) hperK, sum_tw_per h1 hTq hm hper]
  have hle : UniformizerPowerLattice ϖ L₀ (-N) ≤ UniformizerPowerLattice ϖ L₀ (-K) := S.Lk_antitone (by omega)
  have hKN : UniformizerPowerLattice ϖ L₀ K ≤ UniformizerPowerLattice ϖ L₀ N := S.Lk_antitone (by omega)
  have hNN := S.Lk_natCast_le_Lk_neg N
  have h3 := rep_filter hTK (hKN.trans hNN) hle
  obtain ⟨T3, hT3⟩ := S.rep_ex (K - N) N
  have e2 : (N : ℤ) + (K - N : ℕ) = K := by
    have : N ≤ K := by omega
    push_cast [this]; ring
  rw [e2] at hT3
  have e3 : ∑ t ∈ TK, Φ t = T3.card * ∑ t ∈ T, Φ t := by
    rw [← sum_filter_supp hTK hΦ.2, rep_sum_eq h3 (rep_tw hKN hNN hT hT3) (fun x m hm' => hΦ.1 x m (hKN hm')),
      sum_tw_per hKN hT hT3 hΦ.1]
  have hc3 : T3.card = S.e ^ (K - N) := by
    apply S.card_chain (a := N)
    rw [e2]; exact hT3
  have he : (S.e : ℂ) ≠ 0 := by exact_mod_cast S.e_pos.ne'
  have hKpow : (S.e : ℂ) ^ K = (S.e : ℂ) ^ (K - N) * (S.e : ℂ) ^ N := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [div_mul_eq_mul_div, ← e1, e3, hc3, hKpow]
  push_cast
  field_simp

end IsSelfDualLatticeData
end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ} {β : V → V → F} {L₀ : Submodule (oF F) V}

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem Sn_of_le {N K : ℕ} (h : N ≤ K) {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) : IsPeriodicSupportedAtLevel ϖ L₀ K Φ :=
  ⟨fun x m hm => hΦ.1 x m (S.Lk_antitone (by omega) hm), fun x hx => hΦ.2 x fun h1 => hx (S.Lk_antitone (by omega) h1)⟩

theorem Sn_sub_fun {N : ℕ} {Φ Φ' : V → ℂ} (h : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) (h' : IsPeriodicSupportedAtLevel ϖ L₀ N Φ') : IsPeriodicSupportedAtLevel ϖ L₀ N (fun x => Φ x - Φ' x) :=
  ⟨fun x m hm => by simp only [h.1 x m hm, h'.1 x m hm], fun x hx => by simp [h.2 x hx, h'.2 x hx]⟩

theorem Sn_const_mul {N : ℕ} {Φ : V → ℂ} (c : ℂ) (h : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) : IsPeriodicSupportedAtLevel ϖ L₀ N (fun x => c * Φ x) :=
  ⟨fun x m hm => by simp only [h.1 x m hm], fun x hx => by simp [h.2 x hx]⟩

theorem Sn_mul_character {N K : ℕ} (hNK : N ≤ K) {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) {y : V} (hy : y ∈ UniformizerPowerLattice ϖ L₀ (-K)) :
    IsPeriodicSupportedAtLevel ϖ L₀ K (fun x => Φ x * ψ (β x y)) := by
  have h := S.Sn_of_le hNK hΦ
  refine ⟨fun x m hm => ?_, fun x hx => by simp [h.2 x hx]⟩
  have h2 := S.per_psi (ψ := ψ) (y := y) (fun m hm => S.pair_le (a := K) (by omega) hm hy) x m hm
  simp only at h2 ⊢
  rw [h.1 x m hm, h2]

theorem exists_K (N : ℕ) (y : V) : ∃ K : ℕ, N ≤ K ∧ y ∈ UniformizerPowerLattice ϖ L₀ (-K) := by
  obtain ⟨k, hk⟩ := S.span_pow L₀ (v := y) (by rw [S.lat.2]; trivial)
  refine ⟨max N k, by omega, ?_⟩
  rw [mem_uniformizerPowerLattice, neg_neg]
  exact hk _ (by omega)

theorem four_eq {N K : ℕ} (hNK : N ≤ K) {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) {y : V} (hy : y ∈ UniformizerPowerLattice ϖ L₀ (-K)) {T : Finset V}
    (hT : Rep (UniformizerPowerLattice ϖ L₀ (-K)) (UniformizerPowerLattice ϖ L₀ K) T) :
    four β ψ Φ y = (∑ t ∈ T, Φ t * ψ (β t y)) / (S.e : ℂ) ^ K :=
  S.latticeIntegral_eq_sum_div hT (S.Sn_mul_character hNK hΦ hy)

theorem isPeriodicSupportedAtLevel_fourier {N : ℕ} {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) : IsPeriodicSupportedAtLevel ϖ L₀ N (four β ψ Φ) := by
  constructor
  · intro y m hm
    have : (fun x => Φ x * ψ (β x (y + m))) = fun x => Φ x * ψ (β x y) := by
      funext x
      by_cases h : x ∈ UniformizerPowerLattice ϖ L₀ (-N)
      · rw [S.addr, AddChar.map_add_eq_mul, S.addChar_eq_one_of_norm_le_one₂ (S.pair_le (by omega) h hm), mul_one]
      · simp [hΦ.2 x h]
    simp only [four, this]
  · intro y hy
    have h1 : ¬ ∀ x ∈ UniformizerPowerLattice ϖ L₀ N, ‖β x y‖ ≤ 1 := by
      rw [← S.mem_perp, S.mem_perp_uniformizerPowerLattice]; exact hy
    simp only [not_forall] at h1
    obtain ⟨x, hx, h2⟩ := h1
    obtain ⟨a, ha, ha'⟩ := S.exists_psi hx h2
    obtain ⟨K, hNK, hK⟩ := S.exists_K N y
    obtain ⟨T, hT⟩ := S.exists_rep K
    rw [S.four_eq hNK hΦ hK hT]
    have hp := S.Sn_mul_character (y := y) hNK hΦ hK
    rw [sum_twist hT hp.1 (S.Lk_antitone (by omega) ha) ha', zero_div]
    intro x
    rw [hΦ.1 x a ha, S.addl, AddChar.map_add_eq_mul]
    ring

theorem four_sub {N : ℕ} {Φ Φ' : V → ℂ} (h : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) (h' : IsPeriodicSupportedAtLevel ϖ L₀ N Φ') (y : V) :
    four β ψ (fun x => Φ x - Φ' x) y = four β ψ Φ y - four β ψ Φ' y := by
  obtain ⟨K, hNK, hK⟩ := S.exists_K N y
  obtain ⟨T, hT⟩ := S.exists_rep K
  rw [S.four_eq hNK h hK hT, S.four_eq hNK h' hK hT, S.four_eq hNK (S.Sn_sub_fun h h') hK hT, ← sub_div,
    ← Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem four_mul {N : ℕ} {Φ : V → ℂ} (c : ℂ) (h : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) (y : V) :
    four β ψ (fun x => c * Φ x) y = c * four β ψ Φ y := by
  obtain ⟨K, hNK, hK⟩ := S.exists_K N y
  obtain ⟨T, hT⟩ := S.exists_rep K
  rw [S.four_eq hNK h hK hT, S.four_eq hNK (S.Sn_const_mul c h) hK hT, ← mul_div_assoc, Finset.mul_sum]
  simp only [mul_assoc]

theorem neg_mem_uniformizerPowerLattice {k : ℤ} {x : V} : -x ∈ UniformizerPowerLattice ϖ L₀ k ↔ x ∈ UniformizerPowerLattice ϖ L₀ k := neg_mem_iff

theorem four_four {N : ℕ} {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) (z : V) : four β ψ (four β ψ Φ) z = Φ (-z) := by
  have hg := S.isPeriodicSupportedAtLevel_fourier (ψ := ψ) hΦ
  by_cases hz : z ∈ UniformizerPowerLattice ϖ L₀ (-N)
  · obtain ⟨T, hT⟩ := S.exists_rep N
    have he : (S.e : ℂ) ≠ 0 := by exact_mod_cast S.e_pos.ne'
    have hcard : (T.card : ℂ) = (S.e : ℂ) ^ N * (S.e : ℂ) ^ N := by
      rw [S.card_chain (S.rep_sym hT)]
      push_cast
      rw [two_mul, pow_add]
    rw [S.four_eq le_rfl hg hz hT]
    have h1 : ∀ y ∈ T, four β ψ Φ y * ψ (β y z) =
        (∑ t ∈ T, Φ t * ψ (β y (t + z))) / (S.e : ℂ) ^ N := by
      intro y hy
      rw [S.four_eq le_rfl hΦ (hT.1 y hy) hT, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [S.addr, AddChar.map_add_eq_mul, S.symm t y]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm]
    obtain ⟨t₀, ht₀, h2⟩ := hT.2.1 (-z) ((S.neg_mem_uniformizerPowerLattice).2 hz)
    have h3 : ∀ t ∈ T, ∑ y ∈ T, Φ t * ψ (β y (t + z)) =
        if t = t₀ then Φ t * T.card else 0 := by
      intro t ht
      have htz : t + z ∈ UniformizerPowerLattice ϖ L₀ (-N) := Submodule.add_mem _ (hT.1 t ht) hz
      rw [← Finset.mul_sum, S.char_sum hT fun m hm => S.pair_le (by omega) hm htz]
      have h4 : (∀ x ∈ UniformizerPowerLattice ϖ L₀ (-N), ‖β x (t + z)‖ ≤ 1) ↔ t = t₀ := by
        rw [← S.mem_perp, S.mem_perp_uniformizerPowerLattice, neg_neg]
        constructor
        · intro h5
          apply hT.2.2 t ht t₀ ht₀
          have : t - t₀ = (t + z) + (-z - t₀) := by abel
          rw [this]
          exact Submodule.add_mem _ h5 h2
        · rintro rfl
          have := Submodule.neg_mem _ h2
          have e : -(-z - t) = t + z := by abel
          rwa [e] at this
      simp only [h4]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' T t₀, if_pos ht₀, hcard, hΦ.1.eq h2]
    field_simp
  · rw [(S.isPeriodicSupportedAtLevel_fourier hg).2 z hz, hΦ.2 _ fun h => hz ((S.neg_mem_uniformizerPowerLattice).1 h)]

end IsSelfDualLatticeData
end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ} {β : V → V → F} {L₀ : Submodule (oF F) V}

def pull (g : V ≃ₗ[F] V) (L₀ : Submodule (oF F) V) : Submodule (oF F) V where
  carrier := {x | g x ∈ L₀}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact L₀.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    have : g (c • x) = c • g x := by
      rw [Subring.smul_def, map_smul, Subring.smul_def]
    rw [this]; exact L₀.smul_mem c hx

theorem mem_pull {g : V ≃ₗ[F] V} {x : V} : x ∈ pull g L₀ ↔ g x ∈ L₀ := Iff.rfl

namespace IsSelfDualLatticeData
variable (S : IsSelfDualLatticeData q ϖ ψ β L₀)
include S

theorem selfDual_pullback (g : V ≃ₗ[F] V) (hg : ∀ x y, β (g x) (g y) = β x y) : IsSelfDualLatticeData q ϖ ψ β (pull g L₀) := by
  refine ⟨S.lf, S.cnd, S.addl, S.smull, S.symm, ⟨?_, ?_⟩, ?_⟩
  · let f : V →ₗ[oF F] V :=
      { toFun := fun x => g.symm x
        map_add' := fun x y => map_add _ x y
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          rw [Subring.smul_def, Subring.smul_def, map_smul] }
    have : pull g L₀ = L₀.map f := by
      ext x
      constructor
      · intro hx
        exact ⟨_, hx, g.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        show g (g.symm y) ∈ L₀
        simpa using hy
    rw [this]
    exact S.lat.1.map f
  · rw [eq_top_iff]
    intro v _
    obtain ⟨k, hk⟩ := S.span_pow L₀ (v := g v) (by rw [S.lat.2]; trivial)
    have hw : ϖ ^ (k : ℤ) • v ∈ pull g L₀ := by
      rw [mem_pull, map_smul]; exact hk _ le_rfl
    have h1 := Submodule.smul_mem _ (ϖ ^ (-(k : ℤ))) (Submodule.subset_span (R := F) hw)
    rw [S.smul_smul_z] at h1
    simpa using h1
  · intro y
    constructor
    · intro h
      rw [mem_pull, ← S.sd]
      intro x hx
      have := h (g.symm x) (by show g (g.symm x) ∈ L₀; simpa using hx)
      rw [← hg] at this
      simpa using this
    · intro hy x hx
      rw [← hg]
      exact S.sd_le hx hy

theorem mem_uniformizerPowerLattice_pull {g : V ≃ₗ[F] V} {k : ℤ} {x : V} : x ∈ UniformizerPowerLattice ϖ (pull g L₀) k ↔ g x ∈ UniformizerPowerLattice ϖ L₀ k := by
  rw [mem_uniformizerPowerLattice, mem_pull, map_smul, mem_uniformizerPowerLattice]

theorem latticeIntegral_isometry_of_periodic (g : V ≃ₗ[F] V) (hg : ∀ x y, β (g x) (g y) = β x y) {N : ℕ} {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ) :
    sint β (fun x => Φ (g x)) = sint β Φ := by
  have S' := S.selfDual_pullback g hg
  obtain ⟨T, hT⟩ := S.exists_rep N
  have hS : IsPeriodicSupportedAtLevel ϖ (pull g L₀) N (fun x => Φ (g x)) := by
    refine ⟨fun x m hm => ?_, fun x hx => hΦ.2 _ fun h => hx (S.mem_uniformizerPowerLattice_pull.2 h)⟩
    simp only
    rw [map_add, hΦ.1 _ _ (S.mem_uniformizerPowerLattice_pull.1 hm)]
  have hinj : Function.Injective (g.symm : V → V) := g.symm.injective
  have hT' : Rep (UniformizerPowerLattice ϖ (pull g L₀) (-N)) (UniformizerPowerLattice ϖ (pull g L₀) N) (T.image g.symm) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      rw [S.mem_uniformizerPowerLattice_pull]; simpa using hT.1 s hs
    · intro x hx
      obtain ⟨t, ht, h1⟩ := hT.2.1 (g x) (S.mem_uniformizerPowerLattice_pull.1 hx)
      refine ⟨g.symm t, Finset.mem_image.2 ⟨t, ht, rfl⟩, ?_⟩
      rw [S.mem_uniformizerPowerLattice_pull, map_sub]; simpa using h1
    · intro t ht t' ht' h1
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 ht'
      rw [S.mem_uniformizerPowerLattice_pull, map_sub] at h1
      simp only [LinearEquiv.apply_symm_apply] at h1
      rw [hT.2.2 s hs s' hs' h1]
  have e1 : ((S'.e : ℝ)) ^ N = (S.e : ℝ) ^ N := by
    rw [← S'.sqrt_card hT', ← S.sqrt_card hT, Finset.card_image_of_injective _ hinj]
  have e2 : ((S'.e : ℂ)) ^ N = (S.e : ℂ) ^ N := by exact_mod_cast e1
  rw [S'.latticeIntegral_eq_sum_div hT' hS, S.latticeIntegral_eq_sum_div hT hΦ, e2, Finset.sum_image fun x _ y _ h => hinj h]
  simp

theorem four_iso (g : V ≃ₗ[F] V) (hg : ∀ x y, β (g x) (g y) = β x y) {N : ℕ} {Φ : V → ℂ} (hΦ : IsPeriodicSupportedAtLevel ϖ L₀ N Φ)
    (hinv : ∀ x, Φ (g x) = Φ x) (y : V) : four β ψ Φ (g y) = four β ψ Φ y := by
  obtain ⟨K, hNK, hK⟩ := S.exists_K N (g y)
  have h1 := S.latticeIntegral_isometry_of_periodic g hg (S.Sn_mul_character (ψ := ψ) hNK hΦ hK)
  simp only [hg, hinv] at h1
  exact h1.symm

theorem latticeIntegral_smul_uniformizer_inv {N : ℕ} {f : V → ℂ} (hf : IsPeriodicSupportedAtLevel ϖ L₀ N f) :
    sint β (fun x => f (ϖ ^ (-1 : ℤ) • x)) = sint β f / S.e := by
  have e0 : ((N + 1 : ℕ) : ℤ) + -1 = N := by push_cast; ring
  have hS : IsPeriodicSupportedAtLevel ϖ L₀ (N + 1) (fun x => f (ϖ ^ (-1 : ℤ) • x)) := by
    refine ⟨fun x m hm => ?_, fun x hx => hf.2 _ fun h => hx ?_⟩
    · simp only
      have h1 := (S.mem_Lk_iff_zpow_smul_mem (-1)).1 hm
      rw [e0] at h1
      rw [smul_add, hf.1 _ _ h1]
    · have h1 := (S.mem_Lk_iff_zpow_smul_mem 1).1 h
      rw [S.smul_smul_z] at h1
      have e : (1 : ℤ) + -1 = 0 := by norm_num
      rw [e, zpow_zero, one_smul] at h1
      exact S.Lk_antitone (by push_cast; omega) h1
  obtain ⟨T₁, hT₁⟩ := S.exists_rep (N + 1)
  obtain ⟨T, hT⟩ := S.exists_rep N
  have h2 := S.rep_scale (-1) hT₁
  rw [e0] at h2
  have hinj : Function.Injective (fun x : V => ϖ ^ (-1 : ℤ) • x) :=
    smul_right_injective V (zpow_ne_zero _ S.ne)
  have h3 := rep_filter h2 (S.Lk_natCast_le_Lk_neg N) (S.Lk_antitone (by push_cast; omega))
  have e1 : ∑ t ∈ T₁, f (ϖ ^ (-1 : ℤ) • t) = ∑ t ∈ T, f t := by
    rw [rep_sum_eq hT h3 hf.1, sum_filter_supp h2 hf.2, Finset.sum_image fun x _ y _ h => hinj h]
  have he : (S.e : ℂ) ≠ 0 := by exact_mod_cast S.e_pos.ne'
  rw [S.latticeIntegral_eq_sum_div hT₁ hS, S.latticeIntegral_eq_sum_div hT hf, e1, pow_succ]
  field_simp

theorem Sn_comp_neg {N : ℕ} {f : V → ℂ} (hf : IsPeriodicSupportedAtLevel ϖ L₀ N f) : IsPeriodicSupportedAtLevel ϖ L₀ N (fun x => f (-x)) := by
  refine ⟨fun x m hm => ?_, fun x hx => hf.2 _ fun h => hx (S.neg_mem_uniformizerPowerLattice.1 h)⟩
  simp only
  rw [neg_add, hf.1 _ _ (Submodule.neg_mem _ hm)]

theorem latticeIntegral_smul_neg_uniformizer_inv {N : ℕ} {f : V → ℂ} (hf : IsPeriodicSupportedAtLevel ϖ L₀ N f) :
    sint β (fun x => f ((-ϖ⁻¹) • x)) = sint β f / S.e := by
  have h1 := S.latticeIntegral_smul_uniformizer_inv (S.Sn_comp_neg hf)
  have h2 := S.latticeIntegral_isometry_of_periodic (LinearEquiv.neg F) (fun x y => by
    show β (-x) (-y) = β x y
    rw [S.form_neg_left₂, S.form_neg_right₂, neg_neg]) hf
  have h3 : sint β (fun x => f (-x)) = sint β f := h2
  rw [h3] at h1
  rw [← h1]
  congr 1
  funext x
  rw [zpow_neg_one, neg_smul]

theorem four_zero (y : V) : four β ψ (fun _ => (0 : ℂ)) y = 0 := by
  have h0 : IsPeriodicSupportedAtLevel ϖ L₀ 0 (fun _ => (0 : ℂ)) := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨K, hNK, hK⟩ := S.exists_K 0 y
  obtain ⟨T, hT⟩ := S.exists_rep K
  rw [S.four_eq hNK h0 hK hT]
  simp

end IsSelfDualLatticeData
end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}
variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {R : Submodule (oF F) A}

def b0 (lam : A →ₗ[F] F) (x y : A) : F := lam (x * y)

theorem fg_monogenicOrder {X : A} (hX : IsIntegral (oF F) X) : (MonogenicOrder (F := F) X).FG := by
  have h := hX.fg_adjoin_singleton
  have e : (Algebra.adjoin (oF F) {X}).toSubmodule = MonogenicOrder (F := F) X := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]; rfl
  rwa [e] at h

theorem span_monogenicOrder {X : A} (h : Algebra.adjoin F {X} = ⊤) : Submodule.span F (MonogenicOrder (F := F) X : Set A) = ⊤ := by
  have e : (Algebra.adjoin F {X}).toSubmodule = Submodule.span F (Set.range (X ^ ·)) := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  rw [h] at e
  rw [eq_top_iff]
  have : (⊤ : Submodule F A) = Submodule.span F (Set.range (X ^ ·)) := by
    rw [← e]; rfl
  rw [this]
  exact Submodule.span_mono fun y hy => Submodule.subset_span hy

theorem selfDualLatticeData_order {a b : F} {X : A} (D : Dat F q ϖ a b A X lam) (hψ : HasUnitConductor₂ ϖ ψ) : IsSelfDualLatticeData q ϖ ψ (b0 lam) (MonogenicOrder (F := F) X) := by
  obtain ⟨h1, -, -, h4, h5, h6⟩ := D
  refine ⟨h1, hψ, ?_, ?_, ?_, ⟨fg_monogenicOrder h5, span_monogenicOrder h4⟩, h6⟩
  · intro x x' y; simp [b0, add_mul]
  · intro c x y; simp [b0]
  · intro x y; simp [b0, mul_comm]

variable (S : IsSelfDualLatticeData q ϖ ψ (b0 lam) R)
include S

theorem S2 : IsSelfDualLatticeData q ϖ ψ (splitPairing lam) (R.prod R) := by
  have hult := S.ult
  refine ⟨S.lf, S.cnd, ?_, ?_, ?_, ⟨S.lat.1.prod S.lat.1, ?_⟩, ?_⟩
  · intro x x' y
    simp only [splitPairing, Prod.fst_add, Prod.snd_add]
    rw [← map_add]; congr 1; ring
  · intro c x y
    simp only [splitPairing, Prod.smul_fst, Prod.smul_snd]
    have h1 : (c • x.1) * y.2 + y.1 * (c • x.2) = c • (x.1 * y.2 + y.1 * x.2) := by
      simp [smul_add, smul_mul_assoc, mul_smul_comm]
    rw [h1, map_smul, smul_eq_mul]
  · intro x y
    simp only [splitPairing]; congr 1; ring
  · rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    obtain ⟨k, hk⟩ := S.span_pow R (v := x) (by rw [S.lat.2]; trivial)
    obtain ⟨l, hl⟩ := S.span_pow R (v := y) (by rw [S.lat.2]; trivial)
    have hw : ϖ ^ ((max k l : ℕ) : ℤ) • ((x, y) : A × A) ∈ R.prod R :=
      ⟨hk _ (by omega), hl _ (by omega)⟩
    have h1 := Submodule.smul_mem _ (ϖ ^ (-((max k l : ℕ) : ℤ))) (Submodule.subset_span (R := F) hw)
    rw [smul_smul, S.zpow_mul_self] at h1
    simpa using h1
  · rintro ⟨u, v⟩
    constructor
    · intro h
      refine ⟨(S.sd u).1 fun x hx => ?_, (S.sd v).1 fun x hx => ?_⟩
      · have := h (0, x) ⟨Submodule.zero_mem _, hx⟩
        simpa [splitPairing, b0, mul_comm] using this
      · have := h (x, 0) ⟨hx, Submodule.zero_mem _⟩
        simpa [splitPairing, b0] using this
    · rintro ⟨hu, hv⟩ ⟨x, y⟩ ⟨hx, hy⟩
      simp only [splitPairing, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (S.sd_le hx hv) ?_)
      have := S.sd_le hy hu
      simpa [b0, mul_comm] using this

omit S in
theorem mem_uniformizerPowerLattice_prod {k : ℤ} {p : A × A} : p ∈ UniformizerPowerLattice ϖ (R.prod R) k ↔ p.1 ∈ UniformizerPowerLattice ϖ R k ∧ p.2 ∈ UniformizerPowerLattice ϖ R k := Iff.rfl

omit S in
theorem rep_prod {L' L : Submodule (oF F) A} {T : Finset A} {k l : ℤ} (h1 : L' = UniformizerPowerLattice ϖ R k) (h2 : L = UniformizerPowerLattice ϖ R l) (hT : Rep L' L T) :
    Rep (UniformizerPowerLattice ϖ (R.prod R) k) (UniformizerPowerLattice ϖ (R.prod R) l) (T ×ˢ T) := by
  subst h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_product] at ht
    exact ⟨hT.1 _ ht.1, hT.1 _ ht.2⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨t, ht, h3⟩ := hT.2.1 x hx
    obtain ⟨t', ht', h4⟩ := hT.2.1 y hy
    exact ⟨(t, t'), Finset.mem_product.2 ⟨ht, ht'⟩, ⟨h3, h4⟩⟩
  · rintro ⟨x, y⟩ h3 ⟨z, w⟩ h4 ⟨h5, h6⟩
    rw [Finset.mem_product] at h3 h4
    rw [hT.2.2 x h3.1 z h4.1 h5, hT.2.2 y h3.2 w h4.2 h6]

theorem e2 (N : ℕ) : ((S2 S).e : ℂ) ^ N = (S.e : ℂ) ^ N * (S.e : ℂ) ^ N := by
  obtain ⟨T, hT⟩ := S.exists_rep N
  have h1 := (S2 S).sqrt_card (rep_prod rfl rfl hT)
  rw [Finset.card_product, S.card_chain (S.rep_sym hT)] at h1
  have h2 : Real.sqrt (((S.e ^ (2 * N) * S.e ^ (2 * N) : ℕ)) : ℝ) = (S.e : ℝ) ^ N * (S.e : ℝ) ^ N := by
    push_cast
    rw [Real.sqrt_mul_self (by positivity), two_mul, pow_add]
  rw [h2] at h1
  exact_mod_cast h1.symm

def PP (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (Φ : A × A → ℂ) (x z : A) : ℂ := four (b0 lam) ψ (fun y => Φ (x, y)) z

theorem slice {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (x : A) : IsPeriodicSupportedAtLevel ϖ R N (fun y => Φ (x, y)) := by
  refine ⟨fun y m hm => ?_, fun y hy => h.2 _ fun h1 => hy h1.2⟩
  have := h.1 (x, y) (0, m) (mem_uniformizerPowerLattice_prod.2 ⟨Submodule.zero_mem _, hm⟩)
  simpa using this

theorem sliceP {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (u : A) : IsPeriodicSupportedAtLevel ϖ R N (fun x => PP lam ψ Φ x u) := by
  refine ⟨fun x m hm => ?_, fun x hx => ?_⟩
  · have : (fun y => Φ (x + m, y)) = fun y => Φ (x, y) := by
      funext y
      have := h.1 (x, y) (m, 0) (mem_uniformizerPowerLattice_prod.2 ⟨hm, Submodule.zero_mem _⟩)
      simpa using this
    simp only [PP, this]
  · have : (fun y => Φ (x, y)) = fun _ => (0 : ℂ) := by
      funext y
      exact h.2 _ fun h1 => hx h1.1
    simp only [PP, this]
    exact S.four_zero u

theorem fourier_splitPairing_eq_iterated {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (u v : A) :
    four (splitPairing lam) ψ Φ (u, v) = four (b0 lam) ψ (fun x => PP lam ψ Φ x u) v := by
  obtain ⟨K₁, h1, hu⟩ := S.exists_K N u
  obtain ⟨K₂, h2, hv⟩ := S.exists_K K₁ v
  have hu' : u ∈ UniformizerPowerLattice ϖ R (-K₂) := S.Lk_antitone (by omega) hu
  have hNK : N ≤ K₂ := by omega
  obtain ⟨T, hT⟩ := S.exists_rep K₂
  have hT2 := rep_prod (R := R) rfl rfl hT
  rw [(S2 S).four_eq hNK h (y := (u, v)) ⟨hu', hv⟩ hT2, S.four_eq hNK (sliceP S h u) hv hT, e2 S, Finset.sum_product]
  have h3 : ∀ x ∈ T, PP lam ψ Φ x u * ψ (b0 lam x v) =
      (∑ y ∈ T, Φ (x, y) * ψ (splitPairing lam (x, y) (u, v))) / (S.e : ℂ) ^ K₂ := by
    intro x _
    rw [PP, S.four_eq hNK (slice S h x) hu' hT, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [splitPairing, b0, map_add]
    rw [AddChar.map_add_eq_mul, mul_comm u y]
    ring
  rw [Finset.sum_congr rfl h3, ← Finset.sum_div, div_div]

theorem PP_fourier_eq_PP_neg_swap {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (u z : A) :
    PP lam ψ (four (splitPairing lam) ψ Φ) u z = PP lam ψ Φ (-z) u := by
  have : (fun v => four (splitPairing lam) ψ Φ (u, v)) = four (b0 lam) ψ (fun x => PP lam ψ Φ x u) := by
    funext v; exact fourier_splitPairing_eq_iterated S h u v
  rw [PP, this, S.four_four (sliceP S h u)]

def nn (lam : A →ₗ[F] F) (ψ : AddChar F ℂ) (s : F) (Φ : A × A → ℂ) (p : A × A) : ℂ := ψ (s * lam (p.1 * p.2)) * Φ p

omit S in
theorem PP_nn_eq_PP_add_smul (s : F) (Φ : A × A → ℂ) (x z : A) : PP lam ψ (nn lam ψ s Φ) x z = PP lam ψ Φ x (z + s • x) := by
  simp only [PP, four]
  congr 1
  funext y
  simp only [nn, b0, mul_add, map_add, mul_smul_comm, map_smul, smul_eq_mul]
  rw [AddChar.map_add_eq_mul, mul_comm y x]
  ring

theorem partialFourier_inj {N : ℕ} {Φ Φ' : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (h' : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ')
    (he : ∀ x z, PP lam ψ Φ x z = PP lam ψ Φ' x z) (p : A × A) : Φ p = Φ' p := by
  obtain ⟨x, y⟩ := p
  have h1 : four (b0 lam) ψ (fun y => Φ (x, y)) = four (b0 lam) ψ (fun y => Φ' (x, y)) := by
    funext z; exact he x z
  have h2 := S.four_four (ψ := ψ) (slice S h x) (-y)
  rw [h1, S.four_four (slice S h' x)] at h2
  simpa using h2.symm

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.LatticeQuotientRepresentatives
open UnitaryTraceFormula.Fl
variable {F : Type} [NormedField F] {V : Type} [AddCommGroup V] [Module F V]
variable {q : ℕ} {ϖ : F} {ψ : AddChar F ℂ}

theorem IsSelfDualLatticeData.Sn_succ_comp_neg_inv_smul {β : V → V → F} {L₀ : Submodule (oF F) V} (S : IsSelfDualLatticeData q ϖ ψ β L₀) {N : ℕ} {f : V → ℂ} (hf : IsPeriodicSupportedAtLevel ϖ L₀ N f) :
    IsPeriodicSupportedAtLevel ϖ L₀ (N + 1) (fun x => f ((-ϖ⁻¹) • x)) := by
  have e0 : ((N + 1 : ℕ) : ℤ) + -1 = N := by push_cast; ring
  have e1 : ∀ x : V, (-ϖ⁻¹) • x = -(ϖ ^ (-1 : ℤ) • x) := fun x => by rw [zpow_neg_one, neg_smul]
  refine ⟨fun x m hm => ?_, fun x hx => hf.2 _ fun h => hx ?_⟩
  · simp only
    have h1 := (S.mem_Lk_iff_zpow_smul_mem (-1)).1 hm
    rw [e0] at h1
    rw [smul_add, hf.1 _ _ ?_]
    rw [e1]; exact Submodule.neg_mem _ h1
  · rw [e1] at h
    have h1 := (S.mem_Lk_iff_zpow_smul_mem 1).1 (S.neg_mem_uniformizerPowerLattice.1 h)
    rw [S.smul_smul_z] at h1
    have e : (1 : ℤ) + -1 = 0 := by norm_num
    rw [e, zpow_zero, one_smul] at h1
    exact S.Lk_antitone (by push_cast; omega) h1

variable {A : Type} [CommRing A] [Algebra F A] {lam : A →ₗ[F] F} {R : Submodule (oF F) A}
variable (S : IsSelfDualLatticeData q ϖ ψ (b0 lam) R)
include S

theorem small {s : F} (hs : ‖s‖ ≤ ‖ϖ‖⁻¹) {a b : ℤ} (hab : 1 ≤ a + b) {x m : A} (hx : x ∈ UniformizerPowerLattice ϖ R a) (hm : m ∈ UniformizerPowerLattice ϖ R b) :
    ‖s * lam (x * m)‖ ≤ 1 := by
  have h1 := (S.mem_Lk_iff_zpow_smul_mem (-1)).1 hm
  have h2 := S.pair_le (by omega) hx h1
  rw [S.smulr, zpow_neg_one] at h2
  have hne := S.ne
  have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 hne
  have e : s * lam (x * m) = (s * ϖ) * (ϖ⁻¹ * b0 lam x m) := by
    simp only [b0]; field_simp
  rw [e, norm_mul]
  refine mul_le_one₀ ?_ (norm_nonneg _) h2
  rw [norm_mul]
  calc ‖s‖ * ‖ϖ‖ ≤ ‖ϖ‖⁻¹ * ‖ϖ‖ := by gcongr
    _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem Sn_succ_nn {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) {s : F} (hs : ‖s‖ ≤ ‖ϖ‖⁻¹) :
    IsPeriodicSupportedAtLevel ϖ (R.prod R) (N + 1) (nn lam ψ s Φ) := by
  have S2' := S2 S
  have hult := S.ult
  have hle := S2'.Lk_antitone (a := N) (b := ((N + 1 : ℕ) : ℤ)) (by push_cast; omega)
  constructor
  · intro p m hm
    have h0 := h.1 p m (hle hm)
    by_cases hp : p ∈ UniformizerPowerLattice ϖ (R.prod R) (-N)
    · obtain ⟨hp1, hp2⟩ := mem_uniformizerPowerLattice_prod.1 hp
      obtain ⟨hm1, hm2⟩ := mem_uniformizerPowerLattice_prod.1 hm
      have hm1' : m.1 ∈ UniformizerPowerLattice ϖ R (-N) := S.Lk_antitone (by push_cast; omega) hm1
      have e : s * lam ((p + m).1 * (p + m).2) =
          s * lam (p.1 * p.2) + (s * lam (p.1 * m.2) + s * lam (m.2 * p.2) * 0 + s * lam (p.2 * m.1) + s * lam (m.1 * m.2)) := by
        simp only [Prod.fst_add, Prod.snd_add, mul_zero, add_zero]
        have : (p.1 + m.1) * (p.2 + m.2) = p.1 * p.2 + p.1 * m.2 + p.2 * m.1 + m.1 * m.2 := by ring
        rw [this]
        simp only [map_add]; ring
      have h1 := small S hs (a := -N) (b := ((N + 1 : ℕ) : ℤ)) (by push_cast; omega) hp1 hm2
      have h2 := small S hs (a := -N) (b := ((N + 1 : ℕ) : ℤ)) (by push_cast; omega) hp2 hm1
      have h3 := small S hs (a := -N) (b := ((N + 1 : ℕ) : ℤ)) (by push_cast; omega) hm1' hm2
      have h4 : ‖s * lam (p.1 * m.2) + s * lam (m.2 * p.2) * 0 + s * lam (p.2 * m.1) + s * lam (m.1 * m.2)‖ ≤ 1 := by
        rw [mul_zero, add_zero]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)
      simp only [nn]
      rw [e, AddChar.map_add_eq_mul, S.addChar_eq_one_of_norm_le_one₂ h4, mul_one, h0]
    · simp only [nn]
      rw [h0, h.2 p hp]; simp
  · intro p hp
    have : p ∉ UniformizerPowerLattice ϖ (R.prod R) (-N) := fun h1 => hp (S2'.Lk_antitone (by push_cast; omega) h1)
    simp only [nn]
    rw [h.2 p this]; simp

theorem PP_comp_neg_inv_smul {N : ℕ} {Φ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Φ) (x z : A) :
    PP lam ψ (fun p => Φ ((-ϖ⁻¹) • p)) x z = PP lam ψ Φ ((-ϖ⁻¹) • x) ((-ϖ) • z) / S.e := by
  have hne := S.ne
  obtain ⟨K, hNK, hK⟩ := S.exists_K N ((-ϖ) • z)
  have hf := S.Sn_mul_character (ψ := ψ) hNK (slice S h ((-ϖ⁻¹) • x)) hK
  have h1 := S.latticeIntegral_smul_neg_uniformizer_inv hf
  have e : (fun y => Φ ((-ϖ⁻¹) • x, (-ϖ⁻¹) • y) * ψ (b0 lam ((-ϖ⁻¹) • y) ((-ϖ) • z))) =
      fun y => Φ ((-ϖ⁻¹) • ((x, y) : A × A)) * ψ (b0 lam y z) := by
    funext y
    have e1 : b0 lam ((-ϖ⁻¹) • y) ((-ϖ) • z) = b0 lam y z := by
      rw [S.smull, S.smulr, ← mul_assoc]
      have : -ϖ⁻¹ * -ϖ = 1 := by field_simp
      rw [this, one_mul]
    rw [e1]; rfl
  simp only [e] at h1
  exact h1

theorem rel {N : ℕ} {Ψ : A × A → ℂ} (h : IsPeriodicSupportedAtLevel ϖ (R.prod R) N Ψ) (p : A × A) :
    nn lam ψ ϖ⁻¹ (four (splitPairing lam) ψ (nn lam ψ ϖ (four (splitPairing lam) ψ (nn lam ψ ϖ⁻¹ Ψ)))) p =
      S.e * four (splitPairing lam) ψ Ψ ((-ϖ⁻¹) • p) := by
  have hne := S.ne
  have S2' := S2 S
  have hpos : 0 < ‖ϖ‖ := norm_pos_iff.2 hne
  have ha : ‖ϖ⁻¹‖ ≤ ‖ϖ‖⁻¹ := by rw [norm_inv]
  have hs : ‖ϖ‖ ≤ ‖ϖ‖⁻¹ := by
    have := S.lf.lt
    exact this.le.trans ((one_le_inv₀ hpos).2 this.le)
  have h1 := Sn_succ_nn (ψ := ψ) S h ha
  have g1 := S2'.isPeriodicSupportedAtLevel_fourier (ψ := ψ) h1
  have h2 := Sn_succ_nn (ψ := ψ) S g1 hs
  have g2 := S2'.isPeriodicSupportedAtLevel_fourier (ψ := ψ) h2
  have h3 := Sn_succ_nn (ψ := ψ) S g2 ha
  have g0 := S2'.isPeriodicSupportedAtLevel_fourier (ψ := ψ) h
  have m0 := S2'.Sn_succ_comp_neg_inv_smul g0
  have m1 := S2'.Sn_const_mul (S.e : ℂ) m0
  have m2 := S2'.Sn_of_le (K := N + 1 + 1 + 1) (by omega) m1
  refine partialFourier_inj S h3 m2 (fun x z => ?_) p
  have c1 : ∀ v : A, ϖ • ϖ⁻¹ • v = v := fun v => by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  have c2 : ∀ v : A, ϖ⁻¹ • ϖ • v = v := fun v => by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  have a1 : -(x + ϖ • (-(z + ϖ⁻¹ • x))) = ϖ • z := by
    simp only [smul_neg, smul_add, c1]; abel
  have a2 : -(z + ϖ⁻¹ • x) + ϖ⁻¹ • (-(x + ϖ • (-(z + ϖ⁻¹ • x)))) = (-ϖ⁻¹) • x := by
    rw [a1, c2, neg_smul]; abel
  have he : (S.e : ℂ) ≠ 0 := by exact_mod_cast S.e_pos.ne'
  have hR : PP lam ψ (fun p => (S.e : ℂ) * four (splitPairing lam) ψ Ψ ((-ϖ⁻¹) • p)) x z =
      S.e * PP lam ψ (fun p => four (splitPairing lam) ψ Ψ ((-ϖ⁻¹) • p)) x z :=
    S.four_mul _ (slice S m0 x) z
  rw [hR, PP_comp_neg_inv_smul S g0, PP_fourier_eq_PP_neg_swap S h, PP_nn_eq_PP_add_smul, PP_fourier_eq_PP_neg_swap S h2 , PP_nn_eq_PP_add_smul, PP_fourier_eq_PP_neg_swap S h1, PP_nn_eq_PP_add_smul, a2, a1]
  have a3 : -((-ϖ) • z) = ϖ • z := by rw [neg_smul, neg_neg]
  rw [a3]
  field_simp

end UnitaryTraceFormula.LatticeQuotientRepresentatives
end
end
