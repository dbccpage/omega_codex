import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Polynomial Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
lemma cheb_near {F : Fld} [NumberField F] (N₀ : Fld) [FiniteDimensional ℚ N₀] (hF : F ≤ N₀) {g : G}
    (hg : g ∈ Gal F) {t : Set G} (ht : t ∈ 𝓝 g) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (P : Ideal Zb) (_ : P.IsMaximal) (M : Fld), (∀ p ∈ B, (p : Zb) ∉ P) ∧ N₀ ≤ M ∧ Ine P ⊓ Gal F ≤ Gal M ∧
      ∃ φ ∈ t, IsFrob F P φ ∧ g⁻¹ * φ ∈ Gal M := by
  have c : ContinuousAt (fun x : G => g * x) 1 := by fun_prop
  have := c.tendsto (by rwa [mul_one])
  obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have := hN
  obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal (N₀ ⊔ Nn)
  obtain ⟨P, hP, hB', hI, φ, hφ, hφg⟩ := (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) F M fdM
    ⟨hF.trans (le_sup_left.trans hkM), fun x _ h hh => hM x h hh⟩ g hg B hB
  have e : g⁻¹ * φ ∈ Gal M := by simpa using inv_mem hφg
  refine ⟨P, hP, M, hB', le_sup_left.trans hkM, hI, φ, ?_, hφ, e⟩
  have h3 := hs (Gal_anti (le_sup_right.trans hkM) e)
  simpa using h3
lemma dec_le {F K : Fld} [NumberField F] [FiniteDimensional ℚ K] (hK : F ≤ K) {P : Ideal Zb} [P.IsMaximal] {φ : G}
    (hφ : IsFrob F P φ) (hm : φ ∈ Gal K) (hI : Ine P ⊓ Gal F ≤ Gal K) : Dec P ⊓ Gal F ≤ Gal K := fun x hx => by
  obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc K hK hφ hx.2 hx.1
  exact mul_mem (mul_mem (pow_mem hm j) (hI hi)) hn
lemma ex_prime_v {F : Fld} [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨P, hP, e⟩ := CharactersWithLocalConditions.exists_over v
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under F P p).2 hpP⟩
lemma bad_primes {F : Fld} [NumberField F] (π : Cusp F (Fin 2)) (l : ℕ) (hl : l.Prime) :
    ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime) ∧ l ∈ B ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), (∀ p ∈ B, (p : Zb) ∉ P) →
      (π.loc (PolarisedDeformation.pt F P hP).v).Sph := by
  have U := (LocalHarmonicAnalysis.flathAll _ _ π).unr
  have hU : {v | ¬ (π.loc v).Sph}.Finite := U.mono fun v a => a _ (LocalHarmonicAnalysis.locAll.1 _ _ π v).1
  choose f f1 f2 using fun v : HeightOneSpectrum (𝓞 F) => ex_prime_v v
  refine ⟨insert l (hU.toFinset.image f), fun p hp => ?_, Finset.mem_insert_self _ _, fun P hP h => ?_⟩
  · rcases Finset.mem_insert.1 hp with rfl | h
    · exact hl
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h; exact f1 v
  · by_contra ne
    exact h (f (PolarisedDeformation.pt F P hP).v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (hU.mem_toFinset.2 ne)))
      ((nat_mem_under F P _).1 (f2 (PolarisedDeformation.pt F P hP).v))
lemma iso_symm {H : Subgroup G} {n : ℕ} {A : Type} [CommRing A] {r r' : Rep n A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩
theorem galGL_of (pg : PatchG) (fk : SplitCMFieldFamilyExists) (lk : GaloisRepOverSplitCMField) : WeightTwoHilbertGaloisRepExists := by
  intro F _ _ π l _ ι hw
  have hl : l.Prime := Fact.out
  let I := {B : Finset ℕ // ∀ p ∈ B, p.Prime}
  choose d hFd hGd hfd hE hS using fun i : I => fk F l i.1 hl i.2
  choose r ir ss fr using fun i => lk F (d i) π l ι (hFd i) hw (hE i)
  let D : Set G := {φ | ∃ P, ∃ hP : P.IsMaximal, (l : Zb) ∉ P ∧ (π.loc (PolarisedDeformation.pt F P hP).v).Sph ∧ IsFrob F P φ}
  obtain ⟨B₀, hB₀, hlB, hbad⟩ := bad_primes π l hl
  have dense : (Gal F : Set G) ⊆ closure (Subgroup.closure D : Set G) := fun g hg => by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨P, hP, M, hoff, -, -, φ, hφt, hφ, -⟩ := cheb_near F le_rfl hg ht B₀ hB₀
    exact ⟨φ, hφt, Subgroup.subset_closure ⟨P, hP, hoff l hlB, hbad P hP hoff, hφ⟩⟩
  have fin : ∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (d i).K := fun s hs => by
    have h : ∀ φ : s, ∃ p : ℕ, p.Prime ∧ ∃ P, ∃ _ : P.IsMaximal, (p : Zb) ∈ P ∧ IsFrob F P (φ : G) := fun φ => by
      obtain ⟨P, hP, -, -, h⟩ := hs φ.2
      obtain ⟨p, h1, h2⟩ := CharactersWithLocalConditions.exists_prime_under P
      exact ⟨p, h1, P, hP, h2, h⟩
    choose f f1 f2 using h
    refine ⟨⟨Finset.univ.image f, fun p hp => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp; exact f1 x
    · obtain ⟨P, hP, h1, h2⟩ := f2 ⟨φ, hφ⟩
      exact hS _ P hP ⟨f ⟨φ, hφ⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), h1⟩ ⟨frob_Dec h2, h2.1⟩
  have tr : ∀ i j, ∀ g ∈ Gal (d i).K ⊓ Gal (d j).K, (r i g).val.trace = (r j g).val.trace := by
    intro i j g ⟨gi, gj⟩
    apply UnitarySimilitudeShimura.FromSplitPrimes.trace_eq_of_map_trace_eq
    by_contra ne
    have c1 : ContinuousOn (fun g => (gen (r i) g).val.trace) (Gal (d i).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir i).2
    have c2 : ContinuousOn (fun g => (gen (r j) g).val.trace) (Gal (d j).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir j).2
    have t := ((c1 g gi).continuousAt ((isOpen_Gal _).mem_nhds gi)).ne_iff_eventually_ne
      ((c2 g gj).continuousAt ((isOpen_Gal _).mem_nhds gj)) |>.1 ne
    have t' := (continuous_inv.tendsto g⁻¹).eventually (by simpa using t)
    have hFi : F ≤ (d i).K := (hGd i).1
    obtain ⟨P, hP, M, hoff, hle, hI, φ, hφt, hφ, hφg⟩ := cheb_near ((d i).K ⊔ (d j).K)
      (hFi.trans le_sup_left) (inv_mem (Gal_anti hFi gi)) t' B₀ hB₀
    have key : ∀ m, g ∈ Gal (d m).K → (d m).K ≤ M → Dec P ⊓ Gal F ≤ Gal (d m).K ∧ IsFrob (d m).K P φ := fun m gm hm => by
      have e := Gal_anti hm hφg
      rw [inv_inv] at e
      have a : φ ∈ Gal (d m).K := by simpa using mul_mem (inv_mem gm) e
      have s := dec_le (hGd m).1 hφ a (hI.trans (Gal_anti hm))
      exact ⟨s, ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff (hGd m).1 hP s).2 φ).2 hφ⟩
    obtain ⟨s1, p1⟩ := key i gi (le_sup_left.trans hle)
    obtain ⟨s2, p2⟩ := key j gj (le_sup_right.trans hle)
    have f1 := fr i P hP (hoff l hlB) s1 (hbad P hP hoff)
    have f2 := fr j P hP (hoff l hlB) s2 (hbad P hP hoff)
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ p1).trans (f2.2 φ p2).symm)
    apply hφt
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  obtain ⟨R, iR, sR, hR⟩ := pg l 2 F I (fun i => (d i).K) r D (fun i => ⟨hfd i, hGd i, ir i, ss i⟩)
    (fun φ ⟨_, _, _, _, h⟩ => h.1) dense fin tr
  refine ⟨R, iR, sR, fun P hP hlP hs => ?_⟩
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  let i : I := ⟨{p}, by simpa using hp⟩
  have sp := hS i P hP ⟨p, by simp [i], hpP⟩
  exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le (hGd i).1 hP sp (iso_symm (hR i)) (fr i P hP hlP sp hs)
end HilbertGaloisRepresentation
