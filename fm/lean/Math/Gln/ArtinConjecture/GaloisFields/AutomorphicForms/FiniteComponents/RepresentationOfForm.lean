import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ParameterComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FormLocalComponentsFinite
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.AutomorphicParameterComparison

def VecSat : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal →
  ∀ ψ ∈ π.V, ψ ≠ 0 → ∀ᶠ u in cofinite, ∀ a, π.HasSatakeParameters u a → RamanujanSelberg.Sat u ψ a

theorem multiset_eq_of_esymm_eq₉ {n : ℕ} {a b : Multiset ℂ} (ha : Multiset.card a = n) (hb : Multiset.card b = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have e : (a.map fun t => Polynomial.X - Polynomial.C t).prod =
      (b.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [← Polynomial.roots_multiset_prod_X_sub_C a, e, Polynomial.roots_multiset_prod_X_sub_C]

theorem sat_unique {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {u : RamanujanSelberg.Pl F}
    {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat u φ a) (hb : RamanujanSelberg.Sat u φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.hkL F n u).2.2.1
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have hq : (0 : ℝ) < RamanujanSelberg.q u := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero fun h => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  refine multiset_eq_of_esymm_eq₉ ha.1 hb.1 fun i hi => ?_
  have e := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
  have c0 : ((√(RamanujanSelberg.q u) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
  exact mul_left_cancel₀ c0 (mul_right_cancel₀ hg e)

theorem loc_of_rep (hFL : AutomorphicRepresentation.FormLink) (hV : VecSat) {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F)
    (hs : Sph f.φ) (π : AutomorphicRepresentation.Rep F f.n) (hπ : RepOf f π) (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n)
    (h : π.Loc v σ.π) : Loc v f.φ σ := by
  obtain ⟨hc, hu, hsat⟩ := hπ
  have hW : π.W = ⊥ := hc.2.1
  obtain ⟨T, ⟨y0, hy0⟩, hT⟩ := h
  have hcf := ((hFL F).1 f.n π hc hu).1
  refine ⟨hs, T, fun e => hy0 (by simp [hW, e]), fun g y x => ?_, fun y hy => ⟨hcf _ (hT y).1 hy, ?_⟩⟩
  · have := (hT y).2 g
    rw [hW, Submodule.mem_bot, sub_eq_zero] at this
    rw [this]
    rfl
  · filter_upwards [hV F f.n π hc _ (hT y).1 hy, hsat] with u hu' hb a ha
    obtain ⟨b, hb1, hb2⟩ := hb
    rw [sat_unique f.cusp.ne ha hb1]
    exact hu' b hb2

theorem rep_loc_ex (L : Lent) {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (hc : π.Cuspidal)
    (v : RamanujanSelberg.Pl F) : ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n, π.Loc v σ.π := by
  obtain ⟨a, ε, r, hr⟩ := L.fn.1.1.2.2.1
  obtain ⟨φ, hφ⟩ := ((L.fn.1.2.2 a ε r hr).1 F n π hc).2.1
  obtain ⟨σ, hσ, -⟩ := hφ.1 v
  exact ⟨σ, hσ⟩

def LocalComponentUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n),
  Loc v f.φ σ → Loc v f.φ σ' → σ.Iso σ'

theorem rep_of_loc (L : Lent) (hV : VecSat) (hU : LocalComponentUnique) {F : Type} [Field F] [NumberField F]
    (f : RamanujanSelberg.Form F) (hs : Sph f.φ) (π : AutomorphicRepresentation.Rep F f.n) (hπ : RepOf f π) (v : RamanujanSelberg.Pl F) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) f.n)
    (h : Loc v f.φ σ) : π.Loc v σ.π := by
  obtain ⟨σ', h'⟩ := rep_loc_ex L π hπ.1 v
  obtain ⟨e, he⟩ := hU F f v σ σ' h (loc_of_rep L.ck.1.2.1 hV f hs π hπ v σ' h')
  obtain ⟨T, ⟨y0, hy0⟩, hT⟩ := h'
  refine ⟨T.comp e.toLinearMap, ⟨e.symm y0, by simpa using hy0⟩, fun y => ⟨(hT (e y)).1, fun g => ?_⟩⟩
  have := (hT (e y)).2 g
  rw [he g y] at this
  simpa using this

theorem brFin (L : Lent) (hV : VecSat) (hU : LocalComponentUnique) : FinitePlaceComparison := by
  intro F _ _ f hs
  have hFL : AutomorphicRepresentation.FormLink := L.ck.1.2.1
  refine ⟨?_, fun π hπ v σ => ⟨rep_of_loc L hV hU f hs π hπ v σ, loc_of_rep hFL hV f hs π hπ v σ⟩⟩
  obtain ⟨π, hc, hu, hsat⟩ := (hFL F).2 f
  exact ⟨π, hc, hu, hs.mono fun u ⟨a, ha⟩ => ⟨a, ha, hsat u a ha⟩⟩

end ArtinGaloisProofs.FormLocalComponentsFinite
