import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.EigensystemUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

theorem tcK {k K : DworkFamily.St.Fld} [NumberField k] [NumberField K] [IsTotallyComplex k] (h : k ≤ K) :
    IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2
    (IsTotallyComplex.isComplex (w.comap (IntermediateField.inclusion h).toRingHom)) (hw.comap _)

theorem tcD {B : Base} (D : Datum B) : IsTotallyComplex D.K := tcK D.hEK

theorem nu_fst {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (g : WeightGroup D' × Dg D') : (L.ν g).1 = (L.ν (g.1, 1)).1 := by
  have hg : g = (g.1, 1) * (1, Multiplicative.ofAdd (Multiplicative.toAdd g.2)) := by
    ext <;> simp
  conv_lhs => rw [hg]
  rw [map_mul, L.νD]
  simp

theorem rel_of {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') {χ : Arith D} {χ' : Arith D'} (hδ : χ.δ = 1) (hδ' : χ'.δ = 1)
    (hμ : ∀ g, χ'.μ g = χ.μ (L.ν (g, 1)).1) (g : WeightGroup D' × Dg D') :
    (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2 := by
  rw [hδ, hδ', hμ, nu_fst L g]
  simp

theorem lev_of {B : Base} {D : Datum B} {χ : Arith D} (hδ : χ.δ = 1) (n : ℕ) : χ.Lev n := by
  intro x; rw [hδ]; rfl

theorem exists_satake_of_unramified {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : ArtinGalois.Aut.Unr w φ) :
    ∃ a, HasSatakeParameters₂ w φ a := by
  obtain ⟨-, ψ, hψ, h0, a, ha⟩ := h
  exact ⟨a, ψ, hψ, h0, ha⟩

theorem satAt_of_unr {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {w : RamanujanSelberg.Pl K} {φ : RamanujanSelberg.G K n → ℂ} (h : ArtinGalois.Aut.Unr w φ) :
    ∃ a, SatAt w φ a := by
  obtain ⟨-, ψ, hψ, h0, a, ha⟩ := h
  exact ⟨a, ψ, hψ, h0, ha⟩

theorem pt_eq (hI : AutomorphicInputs) (hS : WeightRingProperties) (hTow : BaseChangeTowerProperties) {B : Base} {D D₁ : Datum B} {c : Coef B} (L₁ : DatumLiesOver D D₁)
    (τ : ∀ n, AbstractLevelHeckeAlgebra D₁ c n →+* AbstractLevelHeckeAlgebra D c n) (τT : bT D₁ c →+* bT D c) (hτ : ∀ t n, (τT t).at n = τ n (t.at n))
    (hev : ∀ᶠ n in NatHyperfilter₂, ∀ (χ : Arith D) (χ' : Arith D₁) φ φ' f, χ.Lev n →
        (∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L₁.ν g).1 * χ.δ (L₁.ν g).2) →
        (∀ (w' : PlaceOutsideLevel D₁ n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' → ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n)))
    {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {y0 : bT D c →+* DworkFamily.St.Ql B.p} (hδ0 : χ0.δ = 1) (h0 : LimOf χ0 y0 fun _ => φ0)
    {χ1 : Arith D₁} {φ1 : RamanujanSelberg.G D₁.K D₁.N → ℂ} (hBC : IsCuspidalBaseChange₃ φ0 φ1) (hμ : ∀ g, χ1.μ g = χ0.μ (L₁.ν (g, 1)).1) (hδ1 : χ1.δ = 1)
    (hunr1 : ∀ w : RamanujanSelberg.Pl D₁.K, ¬ D₁.LiesAbovePlaceSet₂ D₁.S0 w → ArtinGalois.Aut.Unr w φ1)
    {y1 : bT D₁ c →+* DworkFamily.St.Ql B.p}
    (h1 : ∃ f : ∀ n, AbstractLevelHeckeAlgebra D₁ c n →+* DworkFamily.St.Ql B.p, (∀ᶠ n in NatHyperfilter₂, EvF n χ1 φ1 (f n)) ∧ IsLim y1 f) :
    y1 = y0.comp τT := by
  have := tcD D
  obtain ⟨f0, hf0, hl0⟩ := h0
  obtain ⟨f1, hf1, hl1⟩ := h1
  have hlim : IsLim (y0.comp τT) fun n => (f0 n).comp (τ n) := by
    intro t
    have := hl0 (τT t)
    simp only [RingHom.comp_apply]
    refine this.congr fun n => ?_
    have h := hτ t n
    simp only [bT.at] at h
    rw [h]
  have hN : 0 < D₁.N := B.fp.out.pos
  have hCu1 : IsAlmostSphericalCuspForm φ1 := ⟨hBC.2.1, hBC.2.2.2.1⟩
  refine isLim_unique hl1 hlim ?_
  filter_upwards [hf1, hf0, hev] with n hn1 hn0 hnev
  refine eigensystem_unique_of_satake hS (lev_of hδ1 n) (fun w => ?_) hn1 ?_
  · refine exists_satake_of_unramified (hunr1 w.1 fun hw => w.2 ?_)
    obtain ⟨v, hv, hwv⟩ := hw
    exact ⟨v, Or.inl hv, hwv⟩
  · refine hnev χ0 χ1 φ0 φ1 (f0 n) (lev_of hδ0 n) (rel_of L₁ hδ0 hδ1 hμ) ?_ hn0.2
    intro w' w e a' hd ha'
    obtain ⟨a, ha⟩ := satAt_of_unr (hn0.1.2.2.2.1 w.1 w.2)
    refine ⟨a, ha, ?_⟩
    have h2 := (hTow B D.K D₁.K D.N B.fp.out.pos L₁.reach φ0 φ1 hBC).1 w'.1 w.1 e a hd ha
    exact satAt_unique hI hN hCu1 ha' h2

end ArtinGaloisProofs.F9_one
