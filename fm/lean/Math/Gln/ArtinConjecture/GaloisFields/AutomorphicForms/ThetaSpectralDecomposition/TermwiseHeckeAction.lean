import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Invariance
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaSpectralExpansion
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sp

section fin1
variable {k : Fld} [NumberField k] {N : ℕ}

def rho : RamanujanSelberg.G k N →* GL (Fin N) (InfiniteAdeleRing k) :=
  Matrix.GeneralLinearGroup.map (RingHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k)

theorem rho_apply (u : RamanujanSelberg.G k N) (a b : Fin N) : (rho u).val a b = (u.val a b).1 := rfl

theorem fin1_iff (u : RamanujanSelberg.G k N) : Fin1 u ↔ rho u = 1 := by
  constructor
  · intro h
    ext a b
    rw [rho_apply, h a b, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  · intro h a b
    rw [← rho_apply, h, Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]

theorem fin1_jFin (w : RamanujanSelberg.Pl k) (x : GL (Fin N) (w.adicCompletion k)) : Fin1 (RamanujanSelberg.finitePlaceEmbedding w x) := by
  intro a b
  simp only [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, Matrix.one_apply, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply,
    Matrix.map_apply, Matrix.sub_apply]
  have hR : ∀ p q : RamanujanSelberg.Ad k, (p + q).1 = p.1 + q.1 := fun p q => rfl
  rw [hR]
  change _ + (0 : InfiniteAdeleRing k) = _
  rw [add_zero]
  split_ifs <;> rfl

theorem word_expand (hF : HeckeDoubleCosetFinite) (l : List (Σ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k))) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → RamanujanSelberg.G k N), (∀ r, Fin1 (A r)) ∧ ∀ (F : RamanujanSelberg.G k N → ℂ) z,
      l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) F z = ∑ r, F (z * A r) := by
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => (fin1_iff _).2 (map_one _), fun F z => by simp⟩
  | cons p l ih =>
    obtain ⟨ι, _, A, hA, hAF⟩ := ih
    have hO := hF k p.1 N p.2
    let O : Finset (GL (Fin N) (p.1.adicCompletion k) ⧸ RamanujanSelberg.KO p.1 N) := hO.toFinset
    let B : {h // h ∈ O} × ι → RamanujanSelberg.G k N := fun q => RamanujanSelberg.finitePlaceEmbedding p.1 q.1.1.out * A q.2
    refine ⟨{h // h ∈ O} × ι, inferInstance, B, fun q => ?_, fun F z => ?_⟩
    · rw [fin1_iff, map_mul, (fin1_iff _).1 (fin1_jFin _ _), (fin1_iff _).1 (hA q.2), one_mul]
    · simp only [List.foldr_cons]
      show (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO p.1 N) ((p.2 : GL (Fin N) (p.1.adicCompletion k)) :
        GL (Fin N) (p.1.adicCompletion k) ⧸ RamanujanSelberg.KO p.1 N),
          l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) F (z * RamanujanSelberg.finitePlaceEmbedding p.1 h.out)) = _
      rw [finsum_mem_eq_finite_toFinset_sum _ hO, Fintype.sum_prod_type, ← Finset.sum_coe_sort O]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hAF]
      simp only [mul_assoc, B]
end fin1

theorem apply_act_mul_eq_of_Arch_of_Fin1 (hR : ThR) {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N κ : ℕ} (l : (k →+* ℂ) → Multiset ℤ)
    (Φa : RamanujanSelberg.G k N → ℂ) (harch : Arch l κ Φa) (s z u : RamanujanSelberg.G k N) (hu : Fin1 u) :
    Φa (g.act s (z * u)) = Φa (g.act s z) := by
  obtain ⟨x, Φ, v, hΦ, -⟩ := harch
  have h1 : rho (g.act s (z * u)) = rho (g.act s z) := by
    unfold GlobalChoices.act
    have hb : g.bar (z * u) = g.bar z * g.bar u := map_mul _ _ _
    rw [hb, mul_inv_rev]
    simp only [map_mul, map_inv, (fin1_iff _).1 hu, (fin1_iff _).1 (hR k g _ u hu), inv_one, one_mul, mul_one]
  rw [hΦ, hΦ]
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  congr 1
  unfold cI
  ext a b
  simp only [Matrix.map_apply]
  rw [← rho_apply, h1, rho_apply]

theorem thetaHeckeWordExpansion_of (hF : HeckeDoubleCosetFinite) (hR : ThR) (hC : ThC) : ThetaHeckeWordExpansion := by
  intro hIn hSubgroupTreeOfCharts hSat hFC k _ _ k' L K _ _ hS T gc hB g n O hn
  obtain ⟨κ₀, hc⟩ := hC hIn hSubgroupTreeOfCharts hSat hFC k k' L K hS T gc hB g n O hn
  refine ⟨κ₀, fun κ hκ Tw hN S t ht i => ⟨fun l hl y => ?_, (hc κ hκ Tw hN S t ht i).2⟩⟩
  obtain ⟨ι, _, A, hA, hAF⟩ := word_expand hF l
  have hsum := (hc κ hκ Tw hN S t ht i).1
  have ht1 : Fin1 t := ht.2.1
  have hu : ∀ r, Fin1 (t * A r * t⁻¹) := fun r => by
    rw [fin1_iff, map_mul, map_mul, map_inv, (fin1_iff _).1 ht1, (fin1_iff _).1 (hA r)]
    simp
  unfold hw
  simp only [hAF, Finset.mul_sum]
  refine hasSum_sum fun r _ => ?_
  have h : HasSum (fun s : g.RationalSymmetricSpaceModCenter (2 * n + 1) => S.Φ i 0 (g.act s.out.1.1 (y * (t * A r) * t⁻¹)))
      (g.θ (S.Φ i 0) (y * (t * A r) * t⁻¹)) := (hsum (y * (t * A r) * t⁻¹)).hasSum
  convert h using 1
  funext s
  show S.Φa (g.act _ y) * S.Φf i 0 _ = S.Φa (g.act _ (y * (t * A r) * t⁻¹)) * S.Φf i 0 (g.act _ (y * (t * A r) * t⁻¹))
  rw [show y * (t * A r) * t⁻¹ = y * (t * A r * t⁻¹) by group, apply_act_mul_eq_of_Arch_of_Fin1 hR g _ _ S.arch _ _ _ (hu r)]

theorem reducedC (hR : ThR) (hC : ThC) (hD : TranslatedThetaFiniteDecomposition) : ArtinGalois.BaseChangeLemmaOfInputs.GSpecN :=
  assembleFin inv (thetaHeckeWordExpansion_of hkFin hR hC) hkFin hD

end ArtinGaloisProofs.ThetaSpectralExpansion
