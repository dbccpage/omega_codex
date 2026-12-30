import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
open ArtinGalois.Data (stepWeights)

structure Arch : Prop where
  inf : ArtinGalois.TopN2.InfPar'
  span : ∀ (k : DworkFamily.St.Fld) [NumberField k] (n) (φ : RamanujanSelberg.G k n → ℂ), 0 < n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 →
    RamanujanSelberg.IsCuspForm ψ ∧ ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a

theorem weights_le {g i} (h : i ∈ weights B g) : |i| ≤ (B.b * B.κ : ℤ) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 h)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (abs_le.2 (Finset.mem_Icc.1 ha)) (by positivity)

theorem step_neg {X : Type} (b κ) (f : ℤ → X) : (stepWeights b κ).map (fun a => f (-a)) = (stepWeights b κ).map f := by
  simp only [stepWeights, Multiset.map_map]
  exact Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _) (fun a _ => -a) (by simp; omega) (by simp)
    (fun a h => ⟨-a, by simp at h ⊢; omega, neg_neg a⟩) (by simp)

theorem above {D : Datum B} (e : D.K →+* ℂ) : ∃ τ, D.Above (ArtinGalois.Fam.pe e) τ ∨ D.Above (ArtinGalois.Fam.pe (ComplexEmbedding.conjugate e)) τ := by
  by_contra n
  simp only [not_exists, not_or] at n
  have two : Nat.card (B.E →+* Qp B.p) = 2 := by rw [Nat.card_eq_fintype_card, Embeddings.card, ← B.dE]
  have := ((Nat.card_eq_two_iff' (B.jp.comp (algebraMap B.E Qb))).1 two).unique
    (y₁ := ArtinGalois.Fam.rs D.hEK (ArtinGalois.Fam.pe (ComplexEmbedding.conjugate e))) (y₂ := ArtinGalois.Fam.rs D.hEK (ArtinGalois.Fam.pe e))
    (fun k => (n _).2 ⟨rfl, k⟩) fun k => (n _).1 ⟨rfl, k⟩
  exact IsTotallyComplex.complexEmbedding_not_isReal (ArtinGalois.Fam.rs D.hEK e) (RingHom.ext fun x => B.iC.symm.injective (RingHom.congr_fun this x))

theorem wt_eq (inf : Arch) {D : Datum B} {χ : ArtinGalois.Fam.Arith D} (m : ∀ τ, χ.m τ = 0) {φ} (h : ArtinGalois.Fam.HasWt (ArtinGalois.Fam.lamOf χ) φ)
    {π : Z.Form} (is : π.IsUnitaryFormOf φ) : π.wt = weights B := by
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨pos, cu, odd, sp, k, hk, rfl⟩ := is
  have par : ∀ τ, ArtinGalois.Fam.parOf (ArtinGalois.Fam.lamOf χ) τ = (stepWeights B.b B.κ).map fun a => (2 * a, 0) := fun τ => by
    have : D.N = _ := B.hp
    simp only [ArtinGalois.Fam.parOf, stepWeights, Multiset.map_map]
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _) (fun a _ => (B.b - a.1 : ℤ)) (by simp; omega) (by simp [Fin.ext_iff])
      (fun a h => ?_) (by simp [ArtinGalois.Fam.RegularWeightTuple.a, ArtinGalois.Fam.lamOf, ArtinGalois.Fam.basic, m, mul_comm])
    have := Finset.mem_Icc.1 (Finset.mem_def.2 h)
    exact ⟨⟨(B.b - a).toNat, by omega⟩, Finset.mem_univ_val _, by dsimp only; omega⟩
  have key : ∀ σ, ∃ ψ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((weights B 1).val.map fun k : ℤ => (k : ℂ) - (0 : ℝ)) := fun σ => by
    have cx : (InfinitePlace.mk σ).IsComplex :=
      ⟨σ, fun r => IsTotallyComplex.complexEmbedding_not_isReal _ (r.comp (IntermediateField.inclusion D.hEK).toRingHom), rfl⟩
    obtain ⟨ψ, mem, ne, this⟩ := (inf.inf _ _ φ cu sp).2 _ cx ((stepWeights B.b B.κ).map fun a => (2 * a, 0)) (by
      obtain ⟨τ, a | a⟩ := above (InfinitePlace.mk σ).embedding
      · exact par τ ▸ (h _ cx τ).1 a
      · rw [← step_neg]; simpa [par] using (h _ cx τ).2 a)
    have s := inf.span _ _ φ pos cu sp ψ mem ne
    refine ⟨ψ, s.1, s.2, ?_⟩
    rw [weights, Multiset.toFinset_val, Multiset.Nodup.dedup (s := stepWeights _ _) ((Finset.nodup _).map (mul_left_injective₀ (by have := B.hκ; omega)))]
    obtain e | e := InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk σ).mk_embedding
    · simpa [e, AutomorphicRepresentationsGL.pz] using this.1
    · rw [← step_neg]; simpa [e, AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div] using this.2
  have e := Z.Form.IsCusp.inf (π := ⟨D.K, ⟨_, pos, φ, cu⟩, 0, odd, sp, fun _ => weights B 1, key⟩)
    (P := P) ⟨hP.1, hP.2⟩
  exact funext fun g => Finset.val_injective (Multiset.map_injective (f := fun k : ℤ => (k : ℂ) - (0 : ℝ)) (fun a b => by simp) ((hP.inf _).symm.trans (e _)))

theorem eventually_wt_eq_weights_of_isPushedForward (hM : AuxiliaryFamilyStatements) (inf : Arch) (hX : X.IsClassicalPointFamily G.fam) {y} (hy : y ∈ X.pts) : ∀ᶠ m in NatHyperfilter, (X.π y m).wt = weights B := by
  obtain ⟨χ, x, Fs, -, ⟨cl, ⟨f, hf, -⟩, -⟩, is⟩ := hX.forms y hy
  obtain ⟨-, -, -, ex, un, -⟩ := hM.weights B G.D c
  obtain ⟨χ', a, b, m, -⟩ := ex χ.μ χ.δ cl.2.1 χ.fδ
  obtain rfl := un _ _ a b
  filter_upwards [is, hf] with n is hf using wt_eq inf m hf.1.2.2.1 is

end ArtinSoluble.Main.LayerFamilies
