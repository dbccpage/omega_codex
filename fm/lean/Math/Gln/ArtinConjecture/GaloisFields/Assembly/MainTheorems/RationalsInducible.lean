import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalsInducible

theorem nthRoots_one' (b : ℂ) : Polynomial.nthRoots 1 b = {b} := by
  rw [Polynomial.nthRoots, pow_one, Polynomial.roots_X_sub_C]

theorem inertiaDeg_of_surjective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hs : Function.Surjective (algebraMap R S)) (p : Ideal R) (q : Ideal S) [q.LiesOver p] [p.IsMaximal]
    [q.IsMaximal] : q.inertiaDeg R = 1 := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q]
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  have hb : Function.Bijective (Algebra.ofId (R ⧸ p) (S ⧸ q)) := by
    refine ⟨(algebraMap (R ⧸ p) (S ⧸ q)).injective, fun y => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk p x, rfl⟩
  rw [← (AlgEquiv.ofBijective _ hb).toLinearEquiv.finrank_eq, Module.finrank_self]

theorem inducible_of_equiv (K : CharactersWithLocalConditions.Fld) [NumberField K] (σ : ℚ ≃+* K) : ArtinGalois.Aut.Inducible K := by
  intro f hf
  obtain ⟨π, hn, hd, -, -⟩ := RamanujanSelberg.dnF K f
  obtain ⟨pl, hpl, ht⟩ := RamanujanSelberg.tr ℚ K σ
  obtain ⟨π', hn', -, hv⟩ := ht π
  obtain ⟨g, hg, hs, -⟩ := RamanujanSelberg.up ℚ π'
  let S : RamanujanSelberg.RealIsobaricSum ℚ := ⟨1, fun _ => g, fun _ => 0⟩
  refine ⟨S, hf, fun _ => rfl, ?_, Eventually.of_forall fun v b hb => ?_⟩
  · have hfr : Module.finrank ℚ K = 1 := by
      rw [← Module.finrank_self ℚ]
      exact (AlgEquiv.ofRingEquiv (f := σ) fun q => map_ratCast σ.toRingHom q).toLinearEquiv.finrank_eq.symm
    show (∑ _i : Fin 1, g.n) = f.n * Module.finrank ℚ K
    rw [hfr, Fin.sum_univ_one, mul_one, hg, hn', hn]
  have surj : Function.Surjective (algebraMap (𝓞 ℚ) (𝓞 K)) := fun y =>
    ⟨RingOfIntegers.mapRingHom (σ.symm : K →+* ℚ) y, RingOfIntegers.ext (by
      show algebraMap ℚ K (σ.symm (y : K)) = (y : K)
      rw [RingHom.ext_rat (algebraMap ℚ K) σ.toRingHom]
      exact σ.apply_symm_apply _)⟩
  have un : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = pl w := fun w => by
    refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
    rw [hpl]
    show algebraMap (𝓞 ℚ) (𝓞 K) x ∈ w.asIdeal ↔ _
    rw [show algebraMap (𝓞 ℚ) (𝓞 K) x = RingOfIntegers.mapRingHom (σ : ℚ →+* K) x from RingOfIntegers.ext (by
      show algebraMap ℚ K (x : ℚ) = σ (x : ℚ)
      rw [RingHom.ext_rat (algebraMap ℚ K) σ.toRingHom]; rfl)]
  have hset : {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) = v} = {pl.symm v} := Set.ext fun w => by
    simp [un, Equiv.eq_symm_apply]
  have hw : (pl.symm v).under (𝓞 ℚ) = v := by rw [un]; simp
  obtain ⟨-, hsat⟩ := hb _ hw
  have : (pl.symm v).asIdeal.IsMaximal := (pl.symm v).isMaximal
  have : ((pl.symm v).asIdeal.under (𝓞 ℚ)).IsMaximal := ((pl.symm v).under (𝓞 ℚ)).isMaximal
  rw [hset, finsum_mem_singleton,
    inertiaDeg_of_surjective surj ((pl.symm v).asIdeal.under (𝓞 ℚ)) (pl.symm v).asIdeal]
  have hbind : (b (pl.symm v)).bind (Polynomial.nthRoots 1) = b (pl.symm v) := by
    rw [show Polynomial.nthRoots 1 = fun z : ℂ => {z} from funext nthRoots_one']
    exact (Multiset.bind_singleton _ _).trans (Multiset.map_id' _)
  rw [hbind]
  obtain ⟨h1, h2⟩ := hd _ _ hsat
  obtain ⟨e1, e2, -⟩ := hv (pl.symm v)
  rw [Equiv.apply_symm_apply] at e1 e2
  refine ⟨fun _ => b (pl.symm v), fun _ => ?_, ?_⟩
  · have h := hs v (e1.2 h1)
    rwa [show RamanujanSelberg.satR π'.1.2 v = b (pl.symm v) from (e2 h1).trans h2] at h
  · show _ = ∑ _i : Fin 1, _
    simp [S]

end ArtinGaloisProofs.RationalsInducible

theorem ArtinGalois.Top.kTIndQ_holds : ArtinGalois.Top.RatInducible := fun K _ h => by
  subst h
  exact ArtinGaloisProofs.RationalsInducible.inducible_of_equiv _ (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).symm.toRingEquiv
