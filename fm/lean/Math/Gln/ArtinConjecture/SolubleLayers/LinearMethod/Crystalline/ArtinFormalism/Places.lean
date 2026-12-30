import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ArtinFormalism.SplitPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevelSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
namespace ArtinSoluble.L.Crys.ArtinFormalism₂
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p} (L : R.Level D) (L' : R.Level D') {s : Weil p} {l : 𝔾 p}

theorem link_facts {B B' : Base p} (eB : B' = B) {K K' : LimitField p} [B.Over K.toSubgroup] [B'.Over K'.toSubgroup] (le : K' ≤ K)
    {v : B.PrimesAboveP K} {w : B'.PrimesAboveP K'} (hl : l ∈ K) (e : w.emb = B.dec₀ (gal s) * v.emb * l * 1) :
    l • B'.place w.emb = B.place v.emb ∧ (∀ g, B.dec v.emb ((gal s)⁻¹ * g * gal s) = l * B'.dec w.emb g * l⁻¹) ∧
    (∀ g : w.K.fixingSubgroup, (gal s)⁻¹ * g * gal s ∈ v.K.fixingSubgroup) ∧
    ∃ j : v.K →ₐ[ℚ_[p]] w.K, (∀ x : v.K, gal s x = j x) ∧ ∀ σ : Emb p w.K, side (σ.comp j) = side σ := by
  subst eB
  have hL (g) (h : g ∈ K'.toSubgroup) : 1 * g * 1⁻¹ ∈ K.toSubgroup := by simpa using le h
  have k : Multivectors.Link 1 v w s := ⟨l, hl, e⟩
  refine ⟨?_, fun g => by simp [e, Base.dec_apply, mul_assoc], fun g => (Multivectors.PlacesOfLimitFields.loc_eq hL k g).1,
    (Multivectors.PlacesOfLimitFields.exists_emb hL k).imp fun j h => ⟨h, Multivectors.PlacesOfLimitFields.side_comp k (one_mem _) h⟩⟩
  rw [e, mul_one, Base.place_mul, smul_inv_smul, Base.place_eq_iff]; exact ⟨_, rfl⟩

theorem exists_under (le : D'.K ≤ D.K) {v : D.B.PrimesAboveP D.K} {w : D'.B.PrimesAboveP D'.K} (hl : l ∈ D.K) (e : w.emb = D.B.dec₀ (gal s) * v.emb * l * 1) :
    ∃ U : Under L.geo L'.geo v w s, ∀ i, U.vert i = R.D.act l i := by
  obtain ⟨pl, dec, mem, j, hj, sd⟩ := link_facts (L'.B_eq.trans L.B_eq.symm) le hl e
  have lR : l ∈ R.D.K := L.le hl
  refine ⟨⟨⟨l⁻¹, D.K.inv_mem hl⟩, R.D.act l, j, hj, fun g => ⟨_, mem g⟩, fun _ => rfl, inv_smul_eq_iff.2 pl.symm, fun g => ?_, fun i g => ?_,
    fun i σ => ?_, fun i k ne => (R.ρ_seed ⟨l⁻¹, _⟩ i k).trans (if_neg fun h => ne ?_)⟩, fun _ => rfl⟩
  · show D'.B.dec w.emb g = l⁻¹ * D.B.dec v.emb ((gal s)⁻¹ * g * gal s) * l⁻¹⁻¹
    rw [dec]; group
  · show R.ψ (D'.B.place w.emb) i (D'.B.dec w.emb g) = R.ψ (D.B.place v.emb) (R.D.act l i) (D.B.dec v.emb ((gal s)⁻¹ * g * gal s))
    rw [dec, ← pl, R.ψ_smul _ (Base.place_mem ..) i (D'.B.dec w.emb g) ⟨D'.B.mem_D.2 ⟨_, rfl⟩, L'.le (D'.B.loc D'.K w.emb g).2⟩ l lR]
  · show (D'.basic.top - R.seed.w (D'.B.place w.emb) i (side σ)).toNat = (D.basic.top - R.seed.w (D.B.place v.emb) (R.D.act l i) (side (σ.comp j))).toNat
    rw [sd, ← pl, R.seed.w_smul _ (Base.place_mem ..) l (R.D.K_le_kF lR), L.basic_eq, L'.basic_eq]
  · rw [h, ← R.D.act_mul (R.D.K_le_F lR) (R.D.K_le_F (inv_mem lR))]; simp

theorem exists_link (le : D'.K ≤ D.K) (w : D'.B.PrimesAboveP D'.K) : ∃ (v : D.B.PrimesAboveP D.K) (s : _) (U : Under L.geo L'.geo v w s),
    (∃ l ∈ D.K.toSubgroup, w.emb = D.B.dec₀ (gal s) * v.emb * l * 1) ∧ (w = L'.site.v → v = L.site.v ∧ s = 1 ∧ ∀ i, U.vert i = i) := by
  by_cases h : w = D'.B.pr D'.K R.g
  · have e : w.emb = D.B.dec₀ (gal 1) * (D.B.pr D.K R.g).emb * 1 * 1 := by simp [h, L.emb, L'.emb]
    obtain ⟨U, hU⟩ := exists_under L L' le (one_mem _) e
    exact ⟨_, _, U, ⟨1, one_mem _, e⟩, fun _ => ⟨rfl, rfl, by simp [hU]⟩⟩
  obtain ⟨v, s, l, hl, e⟩ : ∃ (v : D.B.PrimesAboveP D.K) (s : _), ∃ l ∈ D.K.toSubgroup, w.emb = D.B.dec₀ (gal s) * v.emb * l * 1 := by
    rw [L.B_eq, ← L'.B_eq]; exact ⟨_, Multivectors.exists_link D.K 1 w⟩
  exact ⟨v, s, (exists_under L L' le hl e).choose, ⟨l, hl, e⟩, fun k => (h k).elim⟩

end ArtinSoluble.L.Crys.ArtinFormalism₂
