import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.SpaceDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Lemmas
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod.Space
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C} (E : Space c) {L : Subgroup (𝔾 p)} {χ : 𝔾 p → Cˣ} {r r' : Row p N}

theorem mem_orb : E.pre.slot r' ∈ orb L (E.pre.slot r) ↔ ∃ d, ∃ l ∈ L, r' = ⟨B.dec₀ d * r.g * l⁻¹, r.i⟩ := by
  constructor
  · rintro ⟨l, h, e⟩
    rw [← E.pre.slot_smul] at e
    obtain ⟨d, k⟩ := B.place_eq_iff.1 (congrArg Site.v e).symm
    exact ⟨d, l, h, Row.ext (by simp [k, mul_assoc]) (congrArg Site.i e).symm⟩
  · rintro ⟨d, l, h, rfl⟩
    exact ⟨l, h, (E.pre.slot_smul _ _).symm.trans (Site.ext (B.place_eq_iff.2 ⟨d, mul_assoc _ _ _⟩).symm rfl)⟩

theorem col_apply {e} (m : e ∈ E.cols) (h : Eig L χ e) (d g i) {l} (hl : l ∈ L) :
    e ⟨B.dec₀ d * g * l⁻¹, i⟩ = (χ l : C) • E.σ d (e ⟨g, i⟩) := m d g i ▸ h l hl ⟨_, i⟩

theorem col_mem {e} (m : e ∈ E.cols) (h : Eig L χ e) (r) : e r ∈ eig E.σ (L.comap (B.dec r.g).toMonoidHom) (χ ∘ B.dec r.g) :=
  fun u hu => (E.col_apply m h u r.g r.i (l := B.dec r.g u) hu).symm.trans (by simp [B.dec_apply, mul_assoc])

theorem exists_col (hχ : IsChar L χ) (r : Row p N) {a} (h : a ∈ eig E.σ (L.comap (B.dec r.g).toMonoidHom) (χ ∘ B.dec r.g)) :
    ∃ e, E.pre.IsCol L χ (E.pre.slot r) e ∧ e r = a := by
  let f (x : PadicAbsoluteGaloisGroup₂ p × L) : Row p N := ⟨B.dec₀ x.1 * r.g * x.2.1⁻¹, r.i⟩
  let v (x : PadicAbsoluteGaloisGroup₂ p × L) := (χ x.2 : C) • E.σ x.1 a
  have fac : v.FactorsThrough f := by
    rintro ⟨d, l⟩ ⟨d', l'⟩ e
    obtain ⟨u, rfl⟩ := mul_left_surjective d d'
    obtain ⟨m, rfl⟩ := mul_left_surjective l l'
    have e : B.dec₀ d * r.g * l.1⁻¹ = B.dec₀ d * (B.dec₀ u * r.g * m.1⁻¹) * l.1⁻¹ := by
      simpa [f, mul_assoc] using congrArg Row.g e
    have k : B.dec r.g u = m := by
      rw [B.dec_apply, mul_assoc, ← eq_mul_inv_iff_mul_eq.1 (mul_left_cancel (mul_right_cancel e)), inv_mul_cancel_left]
    have := congrArg (fun z => (χ l : C) • E.σ d z) (h u (show B.dec r.g u ∈ L from k ▸ m.2))
    simpa [v, k, hχ l l.2 m m.2, mul_smul] using this.symm
  have key (d) (l : L) (g i) : f.extend v 0 ⟨B.dec₀ d * g * l.1⁻¹, i⟩ = (χ l : C) • E.σ d (f.extend v 0 ⟨g, i⟩) := by
    by_cases m : ∃ x, f x = ⟨g, i⟩
    · obtain ⟨x, e⟩ := m
      have : f (d * x.1, l * x.2) = ⟨B.dec₀ d * g * l.1⁻¹, i⟩ := by cases e; simp [f, mul_assoc]
      rw [← this, ← e, fac.extend_apply, fac.extend_apply]
      simp [v, hχ l l.2 _ x.2.2, mul_smul]
    · rw [Function.extend_apply' _ _ _ m, Function.extend_apply']
      · simp
      rintro ⟨x, e⟩
      exact m ⟨(d⁻¹ * x.1, l⁻¹ * x.2), by
        simpa [f, mul_assoc] using congrArg (fun r : Row p N => (⟨(B.dec₀ d)⁻¹ * r.g * l, r.i⟩ : Row p N)) e⟩
  refine ⟨f.extend v 0, ⟨fun d g i => by simpa [hχ.map_one] using key d 1 g i, fun l hl r => by simpa using key 1 ⟨l, hl⟩ r.g r.i,
    fun r' n => Function.extend_apply' _ _ _ fun ⟨x, e⟩ => n (E.mem_orb.2 ⟨x.1, _, x.2.2, e.symm⟩)⟩, ?_⟩
  have : f (1, 1) = r := by simp [f]
  rw [← this, fac.extend_apply]
  simp [v, hχ.map_one]

theorem _root_.ArtinSoluble.L.Purity₂.IsChar.comap {k G Γ : Type} [Field k] [Group G] [Group Γ] {L : Subgroup Γ} {χ : Γ → kˣ} (h : IsChar L χ) (f : G →* Γ) :
    IsChar (L.comap f) (χ ∘ f) := fun a ha b hb => (congrArg χ (map_mul f a b)).trans (h _ ha _ hb)

theorem null_eq (hχ : IsChar L χ) (r : Row p N) : E.pre.null L χ r = aug E.σ (L.comap (B.dec r.g).toMonoidHom) (χ ∘ B.dec r.g) := by
  have key {e} (m : e ∈ E.cols) {u} (h : B.dec r.g u ∈ L) : (χ (B.dec r.g u) : C) • E.σ u (e r) - e r =
      (χ (B.dec r.g u) : C) • (e ((B.dec r.g u)⁻¹ • r) - (χ (B.dec r.g u)⁻¹ : C) • e r) := by
    rw [hχ.map_inv h, ← m u r.g r.i]; simp [smul_sub, B.dec_apply, mul_assoc]
  refine (bot_sup_eq _).trans (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨e, m, l, hl, s, rfl⟩
    obtain ⟨l, rfl⟩ := inv_surjective l
    obtain ⟨u, rfl⟩ := B.mem_D.1 (inv_mem_iff.1 (show l⁻¹ ∈ (B.place r.g).D from congrArg Site.v s))
    rw [inv_mem_iff] at hl
    exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 (Submodule.subset_span ⟨u, hl, e r, (key m hl).symm⟩)
  · rintro _ ⟨u, h, v, rfl⟩
    obtain ⟨e, m, rfl⟩ := E.exists_col (L := ⊥) .one r (a := v) fun u h => by
      obtain rfl : u = 1 := B.dec_injective r.g ((Subgroup.mem_bot.1 h).trans (map_one _).symm)
      simp
    rw [Function.comp_apply, key m.mem h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, m.mem, _, L.inv_mem h, Site.ext ((B.place r.g).D.inv_mem (B.mem_D.2 ⟨u, rfl⟩)) rfl, rfl⟩)

theorem finiteIndex_comap {G Γ : Type} [Group G] [Group Γ] (L : Subgroup Γ) [L.FiniteIndex] (f : G →* Γ) : (L.comap f).FiniteIndex :=
  ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩

@[reducible] def blocks : Blocks C (𝔾 p) where
  toPreBlocks := E.pre
  full L χ _ hχ r v := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((E.compl _ _ (finiteIndex_comap L _) (hχ.comap (B.dec r.g).toMonoidHom)).sup_eq_top.ge (Submodule.mem_top (x := v)))
    obtain ⟨e, h, k⟩ := E.exists_col hχ r ha
    exact ⟨e, h, by rwa [k, add_sub_cancel_left, E.null_eq hχ]⟩
  bound L _ := by
    choose n hn using fun q : 𝔾 p ⧸ L => E.bound _ (finiteIndex_comap L (B.dec q.out).toMonoidHom)
    obtain ⟨m, hm⟩ := Finite.exists_le n
    refine ⟨m, fun χ _ s => ?_⟩
    obtain ⟨r, rfl⟩ := E.pre.slot_surj s
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L r.g
    let r' : Row p N := ⟨(r.g : 𝔾 p ⧸ L).out, r.i⟩
    have o : E.pre.slot r' ∈ orb L (E.pre.slot r) := E.mem_orb.2 ⟨1, _, l⁻¹.2, by simp [r', hl]⟩
    rw [show Submodule.span C {e | E.pre.IsCol L χ (E.pre.slot r) e} = _ from Submodule.span_eq (E.pre.colSpace L χ _)]
    refine (LinearMap.rank_le_of_injective ((LinearMap.proj r').restrict (p := E.pre.colSpace L χ (E.pre.slot r))
      fun e h => E.col_mem h.mem h.eig r') ?_).trans ((hn _ _).trans (Nat.cast_le.2 (hm _)))
    refine (injective_iff_map_eq_zero _).2 fun e z => Subtype.ext (funext fun t => ?_)
    by_cases k : E.pre.slot t ∈ orb L (E.pre.slot r')
    · obtain ⟨d, l, hl, rfl⟩ := E.mem_orb.1 k
      rw [E.col_apply e.2.mem e.2.eig _ _ _ hl, show e.1 r' = 0 from congrArg Subtype.val z]; simp
    · exact e.2.on t (orb_eq o ▸ k)

end ArtinSoluble.L.Purity₂.Mod.Space
