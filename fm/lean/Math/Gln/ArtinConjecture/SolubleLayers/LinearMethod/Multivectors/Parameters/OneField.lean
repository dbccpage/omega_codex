import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.UnramifiedCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.CentralWeil
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {B : Base p} {W : Basic} {π : Z.Form} {e : GQ}
attribute [local irreducible] PadicHodge.res

theorem decompositionEmbedding_eq_loc (s) : decompositionEmbedding₃ B e s = B.toZ.loc e s := (Hecke.toAbsoluteGalois_dec B _ s).trans (by rw [toAbsGaloisRat_ofAbsGaloisRat])

theorem place_eq : e⁻¹ • B.v₀ = B.toZ.inducedPlace e := by rw [B.v₀_eq, ← B.toZ.inducedPlace_mul, one_mul]

theorem model_deg {j} (Y : ClassFieldTheory₃.Model K j) {r : ℕ} (q : GaloisComparison.qq Y.x.k Y.x.P = p ^ r) :
    r = (unif K).f ∧ ∀ w : Y.x.W, WeilDeligneTheory.deg Y.x.k Y.x.P w = -ord (Y.U (WeilDeligneTheory.weilReciprocityMap Y.x w)) := by
  obtain ⟨f, f0, dg, nm⟩ := Y.down
  have rs (w : Y.x.W) : PadicHodge.res j (Y.toD.symm (WeilDeligneTheory.F.weilGroupInclusion Y.x w)) = w.1 := Y.res_symm _
  have val (w : Y.x.W) := (ClassFieldTheory₃.Model.val_eq (nm w _ (rs w).symm)).1
  simp only [valuation_norm] at val
  have ex (n : ℕ) : ∃ w : Y.x.W, WeilDeligneTheory.deg Y.x.k Y.x.P w = -n := by
    obtain ⟨a, b, -⟩ := WeilDeligneTheory.weil.phi Y.x
    induction n with
    | zero => exact ⟨1, (WeilDeligneTheory.weil.ker Y.x 1 (one_mem _)).1.2 (one_mem _)⟩
    | succ n ih => exact ih.elim fun w h => ⟨w * ⟨_, a⟩, by rw [Subgroup.coe_mul, WeilDeligneTheory.weil.mul Y.x _ w.2 _ a, h, b]; push_cast; ring⟩
  obtain rfl : f = (unif K).f := by
    obtain ⟨w, h⟩ := ex 1
    obtain ⟨w', -, h'⟩ := Y.rel_artinMap (ϖ K)
    refine Nat.dvd_antisymm ?_ ?_ <;> rw [← Int.natCast_dvd_natCast]
    · simpa [h'] using Dvd.intro _ (val w').symm
    · have := val w; rw [h] at this; exact ⟨ord (Y.U (WeilDeligneTheory.weilReciprocityMap Y.x w)), by push_cast at this; linarith⟩
  refine ⟨?_, fun w => mul_left_cancel₀ (Nat.cast_ne_zero.2 f0.ne') (by linarith [val w])⟩
  obtain ⟨w, h⟩ := ex r
  obtain ⟨s, hs⟩ : ∃ s : K.fixingSubgroup, PadicHodge.res j s = w.1 := ⟨_, rs w⟩
  have d := (dg s (r * (unif K).f)).2 (by rw [hs, h]; exact ⟨w.2, by push_cast; ring⟩)
  have := WeilDeligneTheory.weil.uniq Y.x (PadicHodge.res j s) (-(unif K).f) ⟨(Y.eq.ge s.2).2, 0, (unif K).f, by simp, fun x => (Y.emb.1 _).2 (by
    have := d (j x) ((Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral (IsIntegral.map j.toIntAlgHom x.2).tower_top)
    rw [q, ← pow_mul, pow_zero, pow_one]; push_cast
    rw [map_sub, map_pow]
    convert this; exact PadicHodge.res_spec ..)⟩
  rw [hs, h] at this; simpa using this

variable (hK : ∀ s, decompositionEmbedding₃ B e s ∈ π.G ↔ s ∈ K.fixingSubgroup)
include hK

theorem resDeg_eq_and_deg_artinMap_eq_neg_ord : Z.resDeg π.G (e⁻¹ • B.v₀) = (unif K).f ∧
    ∀ u, ∃ w : (Z.PadicHeckeCharacter.pt π.K (e⁻¹ • B.v₀)).W, w.1 = decompositionEmbedding₃ B e (art K u) ∧ WeilDeligneTheory.deg π.K (e⁻¹ • B.v₀).ideal w = -ord u := by
  rw [place_eq]
  obtain ⟨i, E⟩ := ClassFieldsTheory.LT.exists_emb (y := Z.PadicHeckeCharacter.pt π.K (B.toZ.inducedPlace e)) (B.toZ.ind_inducedPlace e)
  let Y : ClassFieldTheory₃.Model K (B.toZ.emb e) := ⟨_, i, E, Subgroup.ext fun s => (LarsenPink.mem_localGaloisSubgroup_iff (B.toZ.ind_inducedPlace e)).trans (by
    rw [← hK, decompositionEmbedding_eq_loc, ← B.toZ.loc_eq_res]; rfl)⟩
  have q := Z.PartialLFunctionIdentity.residueCard_place_eq_char_pow_resDeg π (B.toZ.inducedPlace e)
  rw [B.toZ.char_inducedPlace] at q
  refine (model_deg Y q).imp_right fun h u => ?_
  obtain ⟨w, a, b⟩ := Y.rel_artinMap u
  exact ⟨w, by rw [decompositionEmbedding_eq_loc, B.toZ.loc_eq_res]; exact a, (h w).trans (by rw [b])⟩

theorem isFrob_artin_uniformiser {u : Kˣ} (h : ord u = 1) : Z.IsFrob π.G (e⁻¹ • B.v₀) (decompositionEmbedding₃ B e (art K u)) := by
  obtain ⟨w, a, b⟩ := (resDeg_eq_and_deg_artinMap_eq_neg_ord hK).2 u
  rw [← a]
  refine ArtinSoluble.C.Zeta.ArtinReciprocity.isFrob ?_
  rw [← h, ← b]; exact WeilDeligneTheory.isDeg_deg w.2

variable [IsIso B] (hπ : IsBasic B W π) {α : Fin W.N → ℂ_[p]ˣ} (hH : π.H B.ι (e⁻¹ • B.v₀) = ∏ i, (1 - C (α i).1 * X))
include hπ hH

theorem isPar_unr : IsPar B π e fun i => unr K (α i) where
  smooth _ := smooth_of_unram (unram_unr _)
  ram _ n := (n (unram_unr _)).elim
  euler _ a b := by simp [hH, unram_unr, ord_unif a b]
  cen := by
    obtain ⟨ω, cc, al⟩ := hπ.exists_cc
    refine ⟨ω, cc, fun u => ?_⟩
    obtain ⟨w, a, b⟩ := (resDeg_eq_and_deg_artinMap_eq_neg_ord hK).2 u
    have t : (π.H B.ι (e⁻¹ • B.v₀)).coeff π.N = -∏ i, (α i).1 := by rw [hH, hπ.rank, (top α).2, Odd.neg_one_pow (n := W.N) ⟨W.b, rfl⟩, neg_one_mul]
    rw [← a, Z.Form.CentralCharacterDeterminant.of_full (B := B.toZ) al cc.2 (by simp [t, Finset.prod_eq_zero_iff]) w, b, t]
    simp [Finset.prod_zpow]

end ArtinSoluble.L.Multivectors.Par
