import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Nonvanishing
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S Z : Set (Place p)}

theorem IsGoodModulus.exists_large_avoid (hS : D.IsGoodModulus S) (hc : D.CStable S) (hZ : (Place.char '' Z).Finite)
    (hd : Disjoint S Z) : ∃ S', S ⊂ S' ∧ D.IsLarge S' ∧ D.CStable S' ∧ Disjoint S' Z := by
  have hf := Moduli.finite_union hZ hS.finite
  obtain ⟨Q₁, f₁, h⟩ := Moduli.ev_large D _ hf
  obtain ⟨Q₂, f₂, w, hw⟩ := Moduli.exists_fresh_nonempty D hf
  obtain ⟨Q, hQ, f, hcQ⟩ := (f₁.union f₂).exists_cStable
  exact ⟨S ∪ Q, ⟨Set.subset_union_left, fun e => f₂.notMem hw (.inr (e (.inr (hQ (.inr hw)))))⟩,
    h _ (f.isGoodModulus hS) fun _ e => .inr (hQ (.inl e)), fun v hv => hv.imp (hc v) (hcQ v),
    hd.union_left (Set.disjoint_left.2 fun v hv e => f.notMem hv (.inl e))⟩

theorem IsGoodModulus.exists_large (hS : D.IsGoodModulus S) : ∃ S', S ⊆ S' ∧ D.IsLarge S' ∧ D.CStable S' := by
  obtain ⟨S₁, h₁, hS₁, hc⟩ := hS.exists_cStable
  obtain ⟨S', h', a, b, -⟩ := hS₁.exists_large_avoid hc (Z := ∅) (by simp) (by simp)
  exact ⟨S', h₁.trans h'.1, a, b⟩

end ArtinSoluble.R.Setting
