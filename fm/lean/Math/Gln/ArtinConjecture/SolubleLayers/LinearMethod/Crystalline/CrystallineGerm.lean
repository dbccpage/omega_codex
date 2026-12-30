import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Main
namespace ArtinSoluble.L.Crys
variable {p : ℕ} [Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p}

private theorem Root.Level.up_eq (L : R.Level D) : L.site.up = {j | ∃ t, R.seed.w (R.D.B.place R.g) j t ≠ R.D.basic.top} := rfl

private theorem Geo.Step.φ_π {S S' : Site p C A (ZMod p)} {X : Geo S} {X' : Geo S'} (E : X.Step X') (g) :
    E.φ (S'.π _ g) = S.π _ (E.below.incl g) := by
  rw [← X'.tor_dec, ← X.tor_dec, E.φ_tor]
  exact congrArg _ (Subtype.ext (E.dec_v _ _ rfl).symm)

private theorem Site.Below.coe_incl {S S' : Site p C A (ZMod p)} (h : S.Below S') (g) : (h.incl g).1 = g.1 := rfl

theorem Root.Fields.exists_tower (𝔉 : R.Fields) : ∃ 𝒯 : Tower C R.loc, (𝒯.S 𝒯.low).K (𝒯.S 𝒯.low).v = R.D.B.fld R.D.K R.g ∧
    ∀ j (s : (𝒯.S 𝒯.low).H (𝒯.S 𝒯.low).v), (𝒯.S 𝒯.low).ψ ((𝒯.S 𝒯.low).v, j) s = R.ψ (R.D.B.place R.g) j (R.D.B.dec R.g s) := by
  obtain ⟨L₀, sp₀⟩ := (𝔉.above 𝔉.low).exists_level
  have e (i) {α : Type} (f : Base p → 𝔾 p → α) : f (𝔉.D i).B ((𝔉.D i).B.pr (𝔉.D i).K R.g).emb = f R.D.B R.g := by
    rw [(𝔉.above i).emb, (𝔉.above i).B_eq]
  have e₀ : L₀.site.K L₀.site.v = R.D.B.fld R.D.K R.g := (e 𝔉.low (·.fld (𝔉.D 𝔉.low).K)).trans (by rw [𝔉.K_low])
  refine ⟨⟨Σ' (i : 𝔉.I) (L : R.Level (𝔉.D i)), L.HasSpecial, ⟨_, L₀, sp₀⟩, (·.2.1.site), fun k => (𝔉.kurihara₂ _ k.2.1).1, (·.2.1.geo),
    fun k => (𝔉.kurihara₂ _ k.2.1).2, ?_, ?_, (·.2.2), ?_⟩, e₀, fun j s => e 𝔉.low fun B g => R.ψ (B.place g) j (B.dec g s)⟩ <;>
    rintro ⟨i, L, sp⟩
  · exact fun s => congrArg (R.ρ.map R.ι) ((e i fun B g => Lines.inK R.D.K.toSubgroup (B.dec g s)).symm.trans
      (dif_pos (L.le (L.geo.dec _ s).2)))
  · exact ⟨e₀.trans_le ((R.D.B.fld_mono L.le _).trans (e i (·.fld (𝔉.D i).K)).ge), fun j s t k =>
      (e i fun B g => R.ψ (B.place g) j (B.dec g t)).trans (k ▸ (e 𝔉.low fun B g => R.ψ (B.place g) j (B.dec g s)).symm),
      fun j => (e i fun B g => R.seed.w (B.place g) j).trans (e 𝔉.low fun B g => R.seed.w (B.place g) j).symm,
      congrArg Basic.top (L.basic_eq.trans L₀.basic_eq.symm), L.up_eq.trans L₀.up_eq.symm⟩
  intro χ c ξ pow ne
  obtain ⟨j, st, kill, ar⟩ := 𝔉.step i _ (e i (·.fld (𝔉.D i).K)) (ξ.comp (L.site.π L.site.v)) pow ne
  obtain ⟨L', E, sp', c', gen⟩ := L.step sp (𝔉.above j) st c
  refine ⟨⟨j, L', sp'⟩, E, ar L L' E, c', fun g => ?_, gen⟩
  refine (congrArg ξ (E.φ_π g)).trans (kill _ ?_)
  rw [← e j Base.dec, E.below.coe_incl g]
  exact (L'.geo.dec _ g).2

variable (p) in
theorem statement : Statement p := by
  intro C A A₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R 𝔉 f ρ₀ K e bc hρ alg rat det
  obtain ⟨𝒯, k, hψ⟩ := 𝔉.exists_tower
  obtain rfl := e.trans k.symm
  obtain ⟨Q, h⟩ := 𝒯.induct
  exact h.isCrys f bc hρ alg (fun j g => hψ j g ▸ rat _ _) det

end ArtinSoluble.L.Crys
