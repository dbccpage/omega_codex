import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.MixedLevelCochains.CMTypes
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.UniformLimit
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData

namespace ArtinSoluble.C
open Z
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B}

def Typ.IsStd (t : Typ B) : Prop := ∀ g ∈ t.Φ, t.Ω g = periodOf B.ι t.k t.Φ g

theorem Zeta.hasCochains (hB : B.IsStd) (h : t.Good) (s : t.IsStd) : HasCochains t := by
  obtain ⟨k, _, e⟩ := exists_field (G := t.k.toSubgroup) t.k.isOpen
  obtain ⟨X, cm⟩ := MixedLevelCochains.exists_cm hB h e
  choose ω hω using MixedLevelCochains.exists_ω X
  intro n
  choose! C H using MixedLevelCochains.level n hω
  refine ⟨C, fun F _ σ le en => ?_⟩
  obtain ⟨_, S, hσ, val⟩ := cm.exists_setup h s le en
  obtain ⟨u, hu⟩ := MixedLevelCochains.exists_fund (pl F '' t.conn) S.rank
  choose E hE using fun N N0 => H N N0 S u hu
  obtain ⟨Θ, hΘ⟩ := MixedLevelCochains.exists_glue fun j => E _ j.factorial_ne_zero u
  have eq (N N0 φ test z inv) := hΘ φ (E N N0 u φ) ((MixedLevelCochains.eventually_test test (pl F '' t.mixed)).mono fun j k =>
    (hE _ j.factorial_ne_zero).unique (hE N N0) hω k test z inv)
  obtain ⟨sg, cobd⟩ := (hE 1 one_ne_zero).cobd
  refine ⟨E 1 one_ne_zero, Θ, u, sg, ⟨(hE 1 _).bound, fun g φ c a b => ?_⟩, fun φ test z inv => ?_, fun N N0 φ z inv test => ?_, hu.1⟩
  · rw [cobd g φ c a b, mul_assoc c, MixedLevelCochains.Setup.reg, hσ, cm.ι]; rfl
  · obtain ⟨j, test⟩ := (MixedLevelCochains.eventually_test test (pl F '' t.mixed)).exists
    rw [val, eq _ j.factorial_ne_zero (B.ι ∘ φ) (MixedLevelCochains.test_map test _ (map_zero _)) (fun y => (map_eq_zero _).2 (z y))
      fun g m => congrArg (B.ι ∘ ·) (inv g m), ← cm.ι]
    exact (hE _ _).tendsto hω test z inv
  · rw [eq N N0.ne' φ test z inv]
    exact ⟨by rintro rfl; rfl, (hE N _).bound u φ test⟩

theorem Zeta.heckeUniform (hB : B.IsStd) (h : t.Good) (s : t.IsStd) : HeckeUniform t := by
  obtain ⟨k, _, e⟩ := exists_field (G := t.k.toSubgroup) t.k.isOpen
  obtain ⟨X, cm⟩ := MixedLevelCochains.exists_cm hB h e
  choose ω hω using MixedLevelCochains.exists_ω X
  intro n N N0 ε ε0
  obtain ⟨C, H⟩ := MixedLevelCochains.level n hω N N0.ne'
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 (1 * C)
  filter_upwards [Filter.eventually_forall_ge_atTop.2 (MixedLevelCochains.eventually_far n hω δ0)] with j far F _ σ le en φ test z inv b j' hj
  obtain ⟨_, S, hσ, val⟩ := cm.exists_setup h s le en
  obtain ⟨u, hu⟩ := MixedLevelCochains.exists_fund (pl F '' t.conn) S.rank
  obtain ⟨E, hE⟩ := H S u hu
  have (i : ℕ) (hi : j ≤ i) := (hE.val φ test z inv 1 (cm.ι ▸ b) δ _ (far i hi)).trans lt.le
  rw [val, ← sub_add_sub_cancel _ (E u (X.ι ∘ φ))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this j le_rfl) ((norm_sub_rev _ _).trans_le (this j' hj)))

theorem Typ.IsStd.bar (s : t.IsStd) (hB : B.IsStd) (h : t.Good) : t.bar.IsStd := by
  exact fun g m => (s _ ((h.conj_mem g).2 m)).trans (Zeta.MixedLevelCochains.periodOf_bar hB h m)

theorem Typ.isStd_katz (hB : B.IsStd) (star : Bool) : (katz B star).IsStd := by
  have s : (katz B false).IsStd := Zeta.MixedLevelCochains.periodOf_katz hB
  cases star
  · exact s
  convert s.bar hB (good_katz B _)
  simp [katz, bar, Base.type, Set.compl_def]

theorem Typ.isStd_flip {F : Flip B} (h : F.IsStd) (τ : GQ) : (flip F τ).IsStd := h τ

end ArtinSoluble.C
