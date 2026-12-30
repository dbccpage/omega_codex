import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LocalHeckeStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteEtaleTrace
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.RationalPointStalks
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.Existence
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Specialization
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace TraceBaseChange
variable {Λ : Type} [CommRing Λ]
theorem isTrace_baseChange {X X' C C' : SmallScheme₂} {c : C ⟶ X} {c' : C' ⟶ X'} {g : X' ⟶ X} {g' : C' ⟶ C} {P : D Λ X} {P' : D Λ X'}
    {φ : DerivedArrowOver c 0 (done Λ C) P} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} {χ : DerivedArrowOver g 0 P' P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'} (hb : IsBC φ' φ (DerivedArrowOver.u g') χ) (h : IsTr φ τ)
    (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0) : IsTr φ' τ' := by
  intro T X₁ g₁ g₁' c₁ P₁ φ₁ χ₁ hb₁ I _ a ha hu τ₁ hτ₁ n w
  have hbt := hb₁.trans4i hb
  rw [u_comp_u₂] at hbt
  refine h φ₁ _ hbt I a ha hu τ₁ ?_ n w
  rw [← derivedArrow_comp_assoc_degree_zero τ₁ χ₁ χ (Category.id_comp g₁) rfl rfl, hτ₁,
    derivedArrow_comp_assoc_degree_zero (DerivedArrowOver.u g₁) τ' χ (Category.comp_id g₁) (Category.id_comp g) rfl, hτ,
    ← derivedArrow_comp_assoc_degree_zero (DerivedArrowOver.u g₁) (DerivedArrowOver.u g) τ rfl (Category.comp_id g) (Category.comp_id _), u_comp_u₂]
theorem traceMap_eq_of_isTrace {X C : SmallScheme₂} {c : C ⟶ X} [IsFinite c] [Etale c] {P Q : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P}
    {ψ : DerivedArrowOver c 0 (done Λ C) Q} (hφ : φ.IsPush) (hψ : ψ.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {τ' : DerivedArrowOver (𝟙 X) 0 (done Λ X) Q} (hτ : IsTr φ τ) (hτ' : IsTr ψ τ') (n : ℤ) (y : EtaleHypercohomology (done Λ C) n) :
    trL hψ τ' n y = trL hφ τ n y := by
  obtain ⟨ι, rfl⟩ := (hφ 0 0 (add_zero 0) Q).2 ψ
  have hι : ι.IsCartesianOfDegree := (DerivedArrowOver.isPush_iff_isCartesianOfDegree ι).1 (DerivedArrowOver.IsPush.of_comp _ _ hψ hφ)
  obtain rfl := (exists_isTr c hψ).unique hτ' (isTr_comp hτ ι hι)
  obtain ⟨w, rfl⟩ := hψ.wtSurj n y
  rw [trL_act_of_isPush, ← act_act_degree_zero _ _ _ (Category.comp_id c), trL_act_of_isPush,
    act_act_degree_zero _ _ _ (Category.id_comp _)]
theorem isPush_u {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] (p : Sp Ω' ⟶ Sp Ω) :
    (DerivedArrowOver.u (Λ := Λ) p).IsPush := by
  obtain ⟨P, φ, hφ, -⟩ := exists_push_n p (done Λ (Sp Ω')) (bounded_single₂ _) 0
  obtain ⟨α, hα⟩ := (hφ 0 0 (add_zero 0) _).2 (DerivedArrowOver.u (Λ := Λ) p)
  have hα : φ.comp α p 0 = DerivedArrowOver.u p := hα
  have hu : (DerivedArrowOver.u (Λ := Λ) p).Acyc := (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (DerivedArrowOver.cst_isCartesianOfDegree _)
  have hc : α.IsCartesianOfDegree := by
    refine (DerivedArrowOver.isCartesianOfDegree_iff_acyc α).2 fun n k h => ?_
    obtain rfl : n = k := by omega
    refine (Function.Bijective.of_comp_iff' (hφ.acyc n n (zero_add n)) _).1 ?_
    have e : ((fun c => φ.act c n) ∘ fun c : EtaleHypercohomology (done Λ (Sp Ω)) n => α.act c n) = fun c => (DerivedArrowOver.u p).act c n := by
      funext c
      rw [← hα]
      exact act_act_degree_zero _ _ _ (Category.comp_id p)
    rw [e]
    exact hu n n (zero_add n)
  rw [← hα]
  exact hφ.comp hc.isPush _ _
end TraceBaseChange
open TraceBaseChange
theorem heckeBaseChange_holds (Λ : Type) [CommRing Λ] : HeckeCommutesWithBaseChange Λ := by
  intro X X' C C' d₁ d₂ _ _ b bC c₁ c₂ sq hw n T T' ⟨P, φ, hφ, τ, hτ, eT⟩ ⟨P₂, φ₂, hφ₂, τ₂, hτ₂, eT'⟩ y
  have : IsFinite c₂ := MorphismProperty.of_isPullback sq (inferInstanceAs (IsFinite d₂))
  have : Etale c₂ := MorphismProperty.of_isPullback sq (inferInstanceAs (Etale d₂))
  obtain ⟨P', φ', τ', χ, hφ', hb, hw'⟩ := Van.exists_down sq hφ τ
  subst eT eT'
  rw [Van.puL_trL_comp_puL_baseChange hφ hφ' hb hw' hw.symm n y, LinearMap.comp_apply, LinearMap.comp_apply,
    traceMap_eq_of_isTrace hφ' hφ₂ (isTrace_baseChange hb hτ hw') hτ₂]
theorem smoothBaseChangeFieldExt_holds (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] : SmoothBaseChangeFieldExt Λ l := by
  intro K K' _ _ _ _ σ X X' f _ _ f' b hl sq n
  have hb : IsBC (DerivedArrowOver.u (Λ := Λ) b) (DerivedArrowOver.u (specMapOfRingHom₂ σ)) (DerivedArrowOver.u f') (DerivedArrowOver.u f) := ⟨sq.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, by
    rw [gal_u_comp, gal_u_comp]⟩
  have hp : (DerivedArrowOver.u (Λ := Λ) b).IsPush :=
    smooth_baseChange_along (k := k) (by simpa using inv_pow_spec_field hl 1) (specMapOfRingHom₂ σ) f _ _ _ _ hb (bounded_single₂ _) (isPush_u _)
  exact hp.acyc n n (zero_add n)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory EtaleCohomologyTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace MiddleDegreeVanishing
open ArithmeticGroupCohomology
namespace PushforwardGenericHeckeElement
theorem step_one (hM : UniformisedCohomology.Main) (hD : HeckeActionOnGroupCohomology) (hS : SumFib) (hO : OrbFinAll) (hCpt : CorrespondenceCompactification) {F : Type} [Field F] [NumberField F]
    [IsCMField F] (g : UnitarySimilitudeLevelData F) (n : ℕ) (V : UniformisedComplexVariety₂ g n) (p : ℕ) [Fact p.Prime] (ℓ : ℕ) {ι : Type} [Fintype ι]
    (w : ι → Pl F) (j : ∀ v, GL (Fin 4) (Fv F (w v)) →* UUa F) (C : ι → ℕ → SmallScheme₂) (c₁ c₂ : ∀ v i, C v i ⟶ V.X)
    (hcor : ∀ v i, 1 ≤ i → i ≤ 4 → ∃ δ, IsMinusculeDiagonal₂ (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (c₁ v i) (c₂ v i)) (N₀ : ℕ)
    (hN : ∀ b : ℤ, b < (2 * Module.finrank ℚ F : ℕ) → ∀ (R : Type) [CommRing R]
      (ρ : R →+* Module.End (ZMod p) (EtaleHypercohomology (done (ZMod p) V.X) b)) (t : ι → ℕ → R), (∀ v, t v 0 = 1) →
      (∀ v i, 1 ≤ i → i ≤ 4 → IsHecke (ZMod p) (c₁ v i) (c₂ v i) b (ρ (t v i))) →
      ρ ((∏ v, genericHeckeElement₃ ℓ (t v)) ^ N₀) = 0)
    (hP : ∀ v, ProdAt (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) (g.K n))
    (a : (Level.triv (ZMod p) (g.K n)).Act (MvPolynomial (ι × ℕ) (ZMod p)))
    (ha : ∀ v i δ, 1 ≤ i → i ≤ 4 → IsMinusculeDiagonal₂ (w v) i δ → a.op (MvPolynomial.X (v, i)) -
      dbl (ZMod p) (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) δ ∈ (Level.triv (ZMod p) (g.K n)).ideal) :
    KillsBelow a (ZMod p) g.ι ((∏ v, genericHeckeElement₃ ℓ fun i => if i = 0 then 1 else MvPolynomial.X (v, i)) ^ N₀)
      (2 * Module.finrank ℚ F) := by
  have := IdealConjugateAction.coefZMod p
  obtain ⟨β, hβ⟩ := hM (ZMod p) p (2 * Module.finrank ℚ F) V.X V.Xb V.j V.f g.Γ V.D (g.𝒢 ⧸ g.K n) V.u V.proj
    V.cell V.ori V.unif
  intro b hb
  obtain ⟨e, -, he⟩ := hD (ZMod p) (MvPolynomial (ι × ℕ) (ZMod p)) g.Γ g.𝒢 g.ι (g.K n) a b
  refine IdealConjugateAction.smul_eq_zero_of_conj p e (β b).toAddEquiv (hN b (by exact_mod_cast hb) _ _ _
    (fun v => by simp) fun v i hi1 hi4 => ?_)
  simp only [if_neg (show i ≠ 0 by omega)]
  obtain ⟨δ, hδ, hf1, he1, hf2, he2, h, S', _, m, π₁, π₂, u', hm, hmm, hπ₁, hπ₂, hU, hu1, hu2⟩ := hcor v i hi1 hi4
  have := hf1; have := he1; have := hf2; have := he2
  obtain ⟨P, φ, hφ, -⟩ := exists_push_integral (Λ := ZMod p) (c₂ v i) (done (ZMod p) (C v i))
  obtain ⟨τ, hτ, -⟩ := exists_isTr (c₂ v i) hφ
  have hf₂ := IdealConjugateAction.fib_fin (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) (g.K n) δ (hO F (w v) δ) (hP v) m hm hmm π₁ π₂
    hπ₁ hπ₂
  have hf₁ := IdealConjugateAction.fib_fin_one (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) (g.K n) δ (hO F (w v) δ⁻¹) (hP v) m hm hmm π₁
    π₂ hπ₁ hπ₂
  obtain ⟨σ, hσ⟩ := hS (ZMod p) g.Γ S' (g.𝒢 ⧸ g.K n) π₂ hf₂
  obtain ⟨Cb, jC, _, cb₁, cb₂, hpr, heq, hpb₁, hpb₂⟩ := hCpt ℂ V.X V.Xb (C v i) V.j V.f (c₁ v i) (c₂ v i) V.proj h
  refine ⟨P, φ, hφ, τ, hτ, LinearMap.ext fun x => (β b).injective ?_⟩
  rw [IdealConjugateAction.conj_apply, LinearMap.comp_apply, hβ (C v i) (c₁ v i) (c₂ v i) h S' u' π₁ π₂ hU hu1 hu2 hf₁ hf₂ Cb jC
    cb₁ cb₂ hpr heq hpb₁ hpb₂ P φ hφ τ hτ σ hσ]
  have := he (MvPolynomial.X (v, i)) _ (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) δ S' m π₁ π₂ σ (ha v i δ hi1 hi4 hδ)
    (hO F (w v) δ) (hP v).1 (hP v).2 hm hmm hπ₁ hπ₂ hσ (e.symm (β b x))
  simpa using this

theorem push_dbl {S H₀ L B : Type} [CommRing S] [Group H₀] [Group L] [Group B] (f : L →* B) {K₁ : Subgroup L}
    {K : Subgroup B} (h1 : ∀ k ∈ K₁, f k ∈ K) (i : H₀ →* L) (j₀ : H₀ →* B) (hij : f.comp i = j₀) (KH : Subgroup H₀)
    (δ : H₀) (hO : (MulAction.orbit KH (δ : H₀ ⧸ KH)).Finite) {x : MonoidAlgebra S L} {y : MonoidAlgebra S B}
    (hx : x - dbl S i KH δ ∈ (Level.triv S K₁).ideal) (hy : y = MonoidAlgebra.mapDomain f x) :
    y - dbl S j₀ KH δ ∈ (Level.triv S K).ideal := by
  have := IdealConjugateAction.ideal_map f h1 hx
  rw [map_sub, IdealConjugateAction.dbl_map _ _ _ _ hO, hij] at this
  rw [hy]
  exact this

theorem aeval_gen {R : Type} [CommRing R] {ι : Type} [Fintype ι] (ℓ M : ℕ) (s : ι × Fin 5 → R) (u : ι → ℕ → R)
    (h : ∀ v (i : Fin 5), s (v, i) = u v i) :
    MvPolynomial.aeval s ((∏ v, genericHeckeElement₃ ℓ fun i => if h : i < 5 then MvPolynomial.X (v, ⟨i, h⟩) else 0) ^ M :
      MvPolynomial (ι × Fin 5) ℤ) = (∏ v, genericHeckeElement₃ ℓ (u v)) ^ M := by
  rw [map_pow, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  change (MvPolynomial.aeval s).toRingHom _ = _
  rw [IdealConjugateAction.genericHeckeElement₃_map]
  refine IdealConjugateAction.genEl_congr ℓ fun i hi => ?_
  simp [dif_pos (show i < 5 by omega), h v ⟨i, by omega⟩]

end PushforwardGenericHeckeElement

theorem orbFinAll : OrbFinAll := fun _ _ _ w δ => ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin w δ

theorem vanOf2 : VanOf2 := by
  intro hCpt hO hPk hCoh hM hAP hAL hHs hSK hD hS hCf hPU _ F _ _ _ hIQ hUr p Λ _ _ _ J hJ
  classical
  have : Fact p.Prime := ⟨CharP.char_is_prime Λ p⟩
  obtain ⟨g, hg⟩ := hPk F hIQ hUr
  obtain ⟨m, hm0, hm⟩ := hg p
  obtain ⟨J', n, hJ', hn0, hmn, hle, hnorm, hfin, hle2, hnorm2, hfin2⟩ := g.cof J m hJ hm0
  obtain ⟨V, bad₁, hV⟩ := hm n hn0 hmn
  obtain ⟨bad₂, hbad₂⟩ := g.prd n hn0
  obtain ⟨hKG, hPU2, hPU3⟩ := hPU F
  have hB : ({u | J u ≠ SymplecticTransfer.IntegralGLSubgroup u (Fin 4)} ∪ {u | J' u ≠ SymplecticTransfer.IntegralGLSubgroup u (Fin 4)} : Set (Pl F)).Finite := hJ.2.union hJ'.2
  obtain ⟨bad₃, hbad₃⟩ : ∃ bad₃ : Finset ℕ, ∀ ℓ ∉ bad₃, ∀ u ∈ ({u | J u ≠ SymplecticTransfer.IntegralGLSubgroup u (Fin 4)} ∪
      {u | J' u ≠ SymplecticTransfer.IntegralGLSubgroup u (Fin 4)} : Set (Pl F)),
      Nat.card (𝓞 F ⧸ u.asIdeal) ≠ ℓ ∧ Nat.card (𝓞 F ⧸ (UnitaryLift.cP u).asIdeal) ≠ ℓ :=
    ⟨hB.toFinset.image (fun u => Nat.card (𝓞 F ⧸ u.asIdeal)) ∪
      hB.toFinset.image (fun u => Nat.card (𝓞 F ⧸ (UnitaryLift.cP u).asIdeal)), fun ℓ hℓ u hu =>
      ⟨fun h => hℓ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hB.mem_toFinset.2 hu, h⟩)),
        fun h => hℓ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, hB.mem_toFinset.2 hu, h⟩))⟩⟩
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃, fun ℓ hℓ hbad hsplit ι _ w j hrep hloc T _ _ a t ht0 ht => ?_⟩
  simp only [Finset.mem_union, not_or] at hbad
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hbad
  have hc : ∀ v, Nat.card (𝓞 F ⧸ (w v).asIdeal) = ℓ := fun v => (hsplit (w v) (hrep.1 v).1).1
  have hgood : ∀ v, J (w v) = SymplecticTransfer.IntegralGLSubgroup (w v) (Fin 4) ∧ J (UnitaryLift.cP (w v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin 4) ∧
      J' (w v) = SymplecticTransfer.IntegralGLSubgroup (w v) (Fin 4) ∧ J' (UnitaryLift.cP (w v)) = SymplecticTransfer.IntegralGLSubgroup _ (Fin 4) := fun v =>
    ⟨by_contra fun h => (hbad₃ ℓ hb3 _ (Or.inl h)).1 (hc v),
      by_contra fun h => (hbad₃ ℓ hb3 _ (Or.inl h)).2 (by rw [UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl]; exact hc v),
      by_contra fun h => (hbad₃ ℓ hb3 _ (Or.inr h)).1 (hc v),
      by_contra fun h => (hbad₃ ℓ hb3 _ (Or.inr h)).2 (by rw [UnitaryLift.cP, UnitaryLift.cP, AutomorphyLiftingStatement.cPl_cPl]; exact hc v)⟩
  have hcomm : Pairwise fun v v' => ∀ x y, Commute (j v x) (j v' y) := by
    intro v v' hvv'
    have hu := hrep.2 (w v') (hrep.1 v').1
    exact hPU3 (w v) (w v') (j v) (j v') (hloc v) (hloc v') (fun h => hvv' (hu.unique (Or.inl h) (Or.inl rfl)))
      (fun h => hvv' (hu.unique (Or.inr h) (Or.inl rfl)))
  set jL := MonoidHom.noncommPiCoprod j hcomm
  have hjL : ∀ v h, jL (Pi.mulSingle v h) = j v h := fun v h => MonoidHom.noncommPiCoprod_mulSingle _ _ _
  have hPn : ∀ v, ProdAt (g.ε.comp (j v)) (UnitarySimilitudeShimura.KOs (w v) 4) (g.K n) := fun v =>
    hbad₂ ℓ hℓ hb2 (w v) (j v) (hrep.1 v).1 (hrep.1 v).2 (hloc v)
  have hP' : ∀ v, ProdAt (j v) (UnitarySimilitudeShimura.KOs (w v) 4) (unitaryProductLevel₃ J') := fun v =>
    hPU2 J' (w v) (j v) (hgood v).2.2.1 (hgood v).2.2.2 (hrep.1 v).2 (hloc v)
  have hP : ∀ v, ProdAt (j v) (UnitarySimilitudeShimura.KOs (w v) 4) (unitaryProductLevel₃ J) := fun v =>
    hPU2 J (w v) (j v) (hgood v).1 (hgood v).2.1 (hrep.1 v).2 (hloc v)
  have Xn := IdealConjugateAction.prod_pi (g.ε.comp jL) (fun v => g.ε.comp (j v)) (fun v h => by simp [hjL]) _ _ hPn
  have Xc := IdealConjugateAction.prod_pi jL j hjL _ _ fun v => IdealConjugateAction.prodAt_comap g.ε_inj (hPn v)
  have X' := IdealConjugateAction.prod_pi jL j hjL _ _ hP'
  have X := IdealConjugateAction.prod_pi jL j hjL _ _ hP
  obtain ⟨aL, haL⟩ := hAL (ZMod p) F ι w
  obtain ⟨a₁, ha₁⟩ := hAP (ZMod p) _ _ g.𝒢 _ aL (g.ε.comp jL) (g.K n) Xn.1 Xn.2
  obtain ⟨a₂, ha₂⟩ := hAP (ZMod p) _ _ _ _ aL jL ((g.K n).comap g.ε) Xc.1 Xc.2
  obtain ⟨a₃, ha₃⟩ := hAP (ZMod p) _ _ _ _ aL jL (unitaryProductLevel₃ J') X'.1 X'.2
  obtain ⟨a₄, ha₄⟩ := hAP (ZMod p) _ _ _ _ aL jL (unitaryProductLevel₃ J) X.1 X.2
  obtain ⟨O, K, _, _, _, _, A, G, σ, b', c, hpb, hpu, hst, hinj, hinj2, hcc, hcor⟩ :=
    hV ℓ hℓ hb1 hsplit ι w j hrep hloc
  obtain ⟨N₀, hN₀⟩ := hCoh p O K _ A F ι w G ℂ σ V.X (V.j ≫ V.f) b' c hpb hcc hpu hst hinj hinj2
  have hqw : ∀ v, UnitarySimilitudeShimura.qw (w v) = ℓ := hc
  simp only [hqw] at hN₀
  have s1 := PushforwardGenericHeckeElement.step_one hM hD hS hO hCpt g n V p ℓ w j _ (fun v i => (c v i).c₁) (fun v i => (c v i).c₂) hcor N₀
    hN₀ hPn a₁ fun v i δ hi1 hi4 hδ => PushforwardGenericHeckeElement.push_dbl (g.ε.comp jL) Xn.1 _ _
      (MonoidHom.ext fun h => by simp [hjL]) _ δ (hO F (w v) δ) (haL v i δ hi4 hδ) (ha₁ _)
  have s2 := hSK (ZMod p) _ (UUq F) (UUa F) g.Γ g.𝒢 (unitaryRationalToAdelic F) g.ι g.e g.ε (g.K n) a₂ a₁ _ _ g.e_inj g.ε_inj g.nrm
    g.sq (g.rat n) (fun s => by rw [ha₁, ha₂, IdealConjugateAction.mapDomain_comp]) s1
  have s3 := hHs (ZMod p) _ (UUq F) (UUa F) (unitaryRationalToAdelic F) _ _ a₂ a₃ _ _ hle2 hnorm2 hfin2
    (fun s => by rw [ha₂, ha₃]) (fun s k hk => by rw [ha₂]; exact IdealConjugateAction.comm_mod jL _ _ _ Xc.1 X'.2 (aL.mem s) hk) s2
  have s4 := hHs (ZMod p) _ (UUq F) (UUa F) (unitaryRationalToAdelic F) _ _ a₃ a₄ _ _ hle hnorm hfin
    (fun s => by rw [ha₃, ha₄]) (fun s k hk => by rw [ha₃]; exact IdealConjugateAction.comm_mod jL _ _ _ X'.1 X.2 (aL.mem s) hk) s3
  let _ := ZMod.algebra Λ p
  have : Module.Finite (ZMod p) Λ := Module.Finite.of_finite
  refine ⟨N₀ * (2 * Module.finrank ℚ F) * (2 * Module.finrank ℚ F), ?_⟩
  have key := hCf (ZMod p) Λ _ T (UUq F) (UUa F) (ι × Fin 5) (unitaryRationalToAdelic F) (unitaryProductLevel₃ J) a₄ a
    (fun x => if x.2.val = 0 then 1 else MvPolynomial.X (x.1, x.2.val)) (fun x => t x.1 x.2.val)
    ((∏ v, genericHeckeElement₃ ℓ fun i => if h : i < 5 then MvPolynomial.X (v, ⟨i, h⟩) else 0) ^
      (N₀ * (2 * Module.finrank ℚ F) * (2 * Module.finrank ℚ F))) (2 * Module.finrank ℚ F) ?_ ?_
  · rwa [PushforwardGenericHeckeElement.aeval_gen _ _ _ t fun _ _ => rfl] at key
  · rintro ⟨v, i⟩
    simp only
    by_cases hi : i.val = 0
    · rw [if_pos hi, hi, ht0]
      have h1 : a.op 1 - 1 ∈ (Level.triv Λ (unitaryProductLevel₃ J)).ideal := by simpa [MonoidAlgebra.one_def] using a.alg 1
      have h2 := IdealConjugateAction.ideal_coef (algebraMap (ZMod p) Λ)
        (show a₄.op 1 - 1 ∈ (Level.triv (ZMod p) (unitaryProductLevel₃ J)).ideal by simpa [MonoidAlgebra.one_def] using a₄.alg 1)
      rw [map_sub, map_one] at h2
      have := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    · rw [if_neg hi]
      obtain ⟨δ, hδ, hd⟩ := ht v i.val (by omega) (by omega)
      have h3 := PushforwardGenericHeckeElement.push_dbl jL X.1 _ (j v) (MonoidHom.ext fun h => by simp [hjL]) _ δ (hO F (w v) δ)
        (haL v i.val δ (by omega) hδ) (ha₄ _)
      have h4 := IdealConjugateAction.ideal_coef (algebraMap (ZMod p) Λ) h3
      rw [map_sub, IdealConjugateAction.dbl_coef _ _ _ _ (hO F (w v) δ), hKG] at h4
      have := sub_mem hd h4
      rwa [sub_sub_sub_cancel_right] at this
  · rw [PushforwardGenericHeckeElement.aeval_gen _ _ _ (fun v i => if i = 0 then 1 else MvPolynomial.X (v, i)) fun _ _ => rfl, pow_mul _ (N₀ * _) (2 * Module.finrank ℚ F), pow_mul _ N₀]
    exact s4

end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace GenericFibreSmooth₂
theorem quasiCompactSeparated_genericFibre {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} (A : SmoothAmbientOverTrait O K n) : IsQuasiCompactSeparated A.Xe := by
  have : IsAffineHom (specMapOfRingHom₂ (algebraMap O K)) := inferInstance
  have : IsAffineHom A.g := MorphismProperty.of_isPullback A.sqe.flip this
  have : QuasiCompact A.g := inferInstance
  have : IsSeparated A.g := inferInstance
  have hc : CompactSpace A.X := A.qs.qc
  refine ⟨?_, ?_⟩
  · exact ⟨by simpa using QuasiCompact.isCompact_preimage (f := A.g) Set.univ isOpen_univ isCompact_univ⟩
  · have : IsSeparated (A.g ≫ terminal.from A.X) := inferInstance
    exact ⟨by simpa using this⟩
theorem smooth_e {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ} (A : SmoothAmbientOverTrait O K n) : Smooth A.fe :=
  have : SmoothOfRelativeDimension n A.fe :=
    (smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := n)).of_isPullback A.sqe A.sm
  SmoothOfRelativeDimension.smooth n _
end GenericFibreSmooth₂
open GenericFibreSmooth₂
theorem cohomVanishingAlgClosedBase_of (Λ : Type) [Field Λ] {l k : ℕ} [Coef Λ l k] (hV : GenericFibreCohomologyKilled Λ l) : CohomVanishingAlgClosedBase Λ l := by
  intro O K _ _ _ _ n A E _ _ ι _ w G K' _ _ σ X' f' b' c hsq hov hl hS hi hV4
  obtain ⟨N, hN⟩ := hV O K n A E ι w G hl hS hi hV4
  refine ⟨N, fun b hb R _ ρ t h0 hH => ?_⟩
  haveI : IsAlgClosed K := Trait.cl O
  haveI := quasiCompactSeparated_genericFibre A
  haveI := smooth_e A
  have hlK : (l : K) ≠ 0 := by
    have := (hl.map (algebraMap O K)).ne_zero
    simpa using this
  let e : EtaleHypercohomology (done Λ A.Xe) b ≃ₗ[Λ] EtaleHypercohomology (done Λ X') b := LinearEquiv.ofBijective (puL Λ b' b) (smoothBaseChangeFieldExt_holds Λ σ A.fe f' b' hlK hsq b)
  let ρ0 : R →+* Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b) :=
    { toFun := fun r => e.symm.toLinearMap ∘ₗ ρ r ∘ₗ e.toLinearMap
      map_one' := by ext y; simp
      map_mul' := fun r s => by ext y; simp
      map_zero' := by ext y; simp
      map_add' := fun r s => by ext y; simp }
  have key : ρ0 ((∏ v, genericHeckeElement₃ (UnitarySimilitudeShimura.qw (w v)) (t v)) ^ N) = 0 := by
    refine hN b hb R ρ0 t h0 fun v j h1 h4 => ?_
    obtain ⟨P, φ, hφ, -⟩ := exists_push_n ((G v).T j).d₂ (done Λ _) (bounded_single₂ _) 0
    obtain ⟨τ, hτ, -⟩ := exists_isTr ((G v).T j).d₂ hφ
    have hT : IsHecke Λ ((G v).T j).d₁ ((G v).T j).d₂ b (trL hφ τ b ∘ₗ puL Λ ((G v).T j).d₁ b) := ⟨P, φ, hφ, τ, hτ, rfl⟩
    have hc := heckeBaseChange_holds Λ ((G v).T j).d₁ ((G v).T j).d₂ b' (c v j).bC (c v j).c₁ (c v j).c₂ (c v j).sq₂ (c v j).w₁ b
      _ _ hT (hH v j h1 h4)
    convert hT using 1
    ext y
    show e.symm (ρ (t v j) (e y)) = _
    rw [LinearEquiv.symm_apply_eq]
    exact hc y
  ext y
  have h2 := congrArg (fun T : Module.End Λ (EtaleHypercohomology (done Λ A.Xe) b) => e (T (e.symm y))) key
  simpa [ρ0] using h2
theorem coef_zmod (p : ℕ) [Fact p.Prime] : Coef (ZMod p) p 1 :=
  ⟨Fact.out, one_pos, ⟨ZMod.ringEquivCongr (pow_one p).symm⟩⟩
theorem cohomVanishingAlgClosedBase_zmod (p : ℕ) [Fact p.Prime] (hV : GenericFibreCohomologyKilled (ZMod p) p) : CohomVanishingAlgClosedBase (ZMod p) p :=
  haveI := coef_zmod p
  cohomVanishingAlgClosedBase_of (ZMod p) hV
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def TraitProperBaseChange (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A), IsUnit (l : O) → UniversalPushforwardBaseChange Λ c.c₂
def SpecialFibreWeights (Λ : Type) [CommRing Λ] (l : ℕ) : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  (n : ℕ) (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A), IsUnit (l : O) → ∀ (hp : UniversalPushforwardBaseChange Λ c.c₂) {P : D Λ A.X}
  (φ : DerivedArrowOver c.c₂ 0 (done Λ c.C) P) (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 A.X) 0 (done Λ A.X) P) {Pe : D Λ A.Xe}
  (φe : DerivedArrowOver c.d₂ 0 (done Λ c.Ce) Pe) (χ : DerivedArrowOver A.g 0 Pe P), IsBC φe φ (DerivedArrowOver.u c.gC) χ →
  ∀ τe : DerivedArrowOver (𝟙 A.Xe) 0 (done Λ A.Xe) Pe, IsTr φe τe → τe.comp χ A.g 0 = (DerivedArrowOver.u A.g).comp τ A.g 0 →
  ∀ (p : A.Lifts) (μ : A.Pts →₀ Λ), {x' | c.Rel x' p.red}.Finite →
    (∀ x', μ x' = (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ ∃ r : A.Lifts, r.1 = y ≫ c.c₁ ∧ r.red = x'} : Λ)) →
    (SpecialFibreCorrespondence.specialFibreCorr c φ τ hp hφ).IsCorrespondenceWeight p.red μ
namespace GenericFibrePushforward
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
theorem const_isPush_generic {l k : ℕ} [Coef Λ l k] (A : SmoothAmbientOverTrait O K n) (hl : IsUnit (l : O)) : (DerivedArrowOver.u (Λ := Λ) A.g).IsPush := by
  have : Smooth A.f := SmoothOfRelativeDimension.smooth n A.f
  have hi : Inv l (Sp O) := by
    have := hl.map (Scheme.ΓSpecIso (.of O)).inv.hom
    rwa [map_natCast] at this
  refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap O K)) A.f (DerivedArrowOver.u A.g) (DerivedArrowOver.u _) (DerivedArrowOver.u A.fe) (DerivedArrowOver.u A.f)
    ⟨A.sqe.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
  rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
end GenericFibrePushforward
open GenericFibrePushforward
theorem genLink_of {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hP : TraitProperBaseChange Λ l) (hW : SpecialFibreWeights Λ l) : GenLink Λ l := by
  intro O K _ _ _ _ n A c hl
  have hp := hP O K n A c hl
  obtain ⟨P, φ, -, hφ⟩ := DerivedArrowOver.exists_push c.c₂ (done Λ c.C) 0
  have := GenericFibreSmooth₂.quasiCompactSeparated_genericFibre A
  obtain ⟨φe, hb⟩ := exists_isBC c.sq₂ φ (DerivedArrowOver.u c.gC) (DerivedArrowOver.cartesianArrow A.g P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφe : φe.IsPush := hp.baseChangeAlong_of_properBaseChange A.g _ φ _ _ hb (bounded_single₂ _) hφ
  obtain ⟨τe, hτe, -⟩ := exists_isTr c.d₂ hφe
  obtain ⟨τ, hτ⟩ := (const_isPush_generic (Λ := Λ) A hl 0 0 (add_zero 0) P).2 (τe.comp (DerivedArrowOver.cartesianArrow A.g P) A.g 0)
  refine ⟨SpecialFibreCorrespondence.specialFibreCorr c φ τ hp hφ, SpecialFibreCorrespondence.specialFibreCorr_rel_iff c φ τ hp hφ, SpecialFibreCorrespondence.isProper_specialFibreCorr_fst c φ τ hp hφ,
    ⟨⟨fun _ _ => trivial, fun _ hx => hx⟩, ?_⟩,
    fun p μ hfin hμ => hW O K n A c hl hp φ hφ τ φe _ hb τe hτe hτ.symm p μ hfin hμ⟩
  intro b T hT y
  obtain ⟨P', φ', hφ', τ', htr', rfl⟩ := hT
  obtain ⟨u, hu⟩ := (hφ.acyc b b (zero_add b)).2 (puL Λ c.c₁ b y)
  refine ⟨τ.act u b, ?_, SpecialFibreCorrespondence.specialFibreCorr_op c φ τ hp hφ _ y u hu⟩
  rw [SpecialFibreCorrespondence.generic_tau_eq_trace c φ τ hφe hb hτ.symm y u hu, FullLocalisation.traceMap_eq_of_isTr hφe hφ' hτe htr']
  rfl
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def FinFib : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (n : ℕ) (A : SmoothAmbientOverTrait O K n)
  (c : GenericallyEtaleCorrespondence A) (p : A.Lifts), {x' | c.Rel x' p.red}.Finite → IsFinite (pullback.snd c.c₂ p.1)
namespace SpecialFibreWeightCount
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {n : ℕ}
  {A : SmoothAmbientOverTrait O K n} (c : GenericallyEtaleCorrespondence A)
theorem wtInt (hp : UniversalPushforwardBaseChange Λ c.c₂) {P : D Λ A.X} {φ : DerivedArrowOver c.c₂ 0 (done Λ c.C) P} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 A.X) 0 (done Λ A.X) P} {Pe : D Λ A.Xe} {φe : DerivedArrowOver c.d₂ 0 (done Λ c.Ce) Pe} {χ : DerivedArrowOver A.g 0 Pe P}
    (hb : IsBC φe φ (DerivedArrowOver.u c.gC) χ) {τe : DerivedArrowOver (𝟙 A.Xe) 0 (done Λ A.Xe) Pe} (htr : IsTr φe τe)
    (hτ : τe.comp χ A.g 0 = (DerivedArrowOver.u A.g).comp τ A.g 0) (p : A.Lifts) (hfin : IsFinite (pullback.snd c.c₂ p.1)) :
    IsWt φ τ (specMapOfRingHom₂ (residue O) ≫ p.1) fun z =>
      (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z} : Λ) := by
  have := hO.cl
  have sq1 : IsPullback (pullback.fst c.c₂ p.1) (pullback.snd c.c₂ p.1) c.c₂ p.1 := IsPullback.of_hasPullback _ _
  obtain ⟨φ1, hb1⟩ := exists_isBC sq1 φ (DerivedArrowOver.u _) (DerivedArrowOver.cartesianArrow p.1 P) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ1 : φ1.IsPush := hp.baseChangeAlong_of_properBaseChange p.1 _ φ _ _ hb1 (bounded_single₂ _) hφ
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  let xK : Sp K ⟶ A.Xe := A.sqe.lift (specMapOfRingHom₂ (algebraMap O K) ≫ p.1) (𝟙 _)
    (by rw [Category.assoc, p.2, Category.comp_id, Category.id_comp])
  have hxK : xK ≫ A.g = specMapOfRingHom₂ (algebraMap O K) ≫ p.1 := A.sqe.lift_fst _ _ _
  have h1 : IsWt φ τ (xK ≫ A.g) fun _ => 1 := (IsWt.bc' hb hτ xK fun _ => 1).2 (htr.isWt' xK)
  rw [hxK] at h1
  have h2 : IsWt φ1 τ1 (specMapOfRingHom₂ (algebraMap O K)) fun _ => 1 :=
    (IsWt.bc' hb1 hτ1 (specMapOfRingHom₂ (algebraMap O K)) fun _ => 1).1 h1
  have h3 := isWt_residue_of_section_count (K := K) hφ1 h2 (fun z => (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧
    specMapOfRingHom₂ (residue O) ≫ y = z ≫ pullback.fst c.c₂ p.1} : Λ)) fun z hz => congrArg Nat.cast (card_lifts_eq_card_sections sq1 _ z hz)
  exact (IsWt.bc' hb1 hτ1 (specMapOfRingHom₂ (residue O)) fun z =>
    (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z} : Λ)).2 h3
theorem weight_specialFibre (hp : UniversalPushforwardBaseChange Λ c.c₂) {P : D Λ A.X} {φ : DerivedArrowOver c.c₂ 0 (done Λ c.C) P} (hφ : φ.IsPush)
    {τ : DerivedArrowOver (𝟙 A.X) 0 (done Λ A.X) P} {Pe : D Λ A.Xe} {φe : DerivedArrowOver c.d₂ 0 (done Λ c.Ce) Pe} {χ : DerivedArrowOver A.g 0 Pe P}
    (hb : IsBC φe φ (DerivedArrowOver.u c.gC) χ) {τe : DerivedArrowOver (𝟙 A.Xe) 0 (done Λ A.Xe) Pe} (htr : IsTr φe τe)
    (hτ : τe.comp χ A.g 0 = (DerivedArrowOver.u A.g).comp τ A.g 0) (p : A.Lifts) (hfin : IsFinite (pullback.snd c.c₂ p.1)) :
    IsWt (SpecialFibreCorrespondence.specialBaseChangePhi c φ) (SpecialFibreCorrespondence.specialBaseChangeTau τ) p.red.1 fun z =>
      (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z ≫ pullback.fst c.c₂ A.i} : Λ) := by
  have e : p.red.1 ≫ A.i = specMapOfRingHom₂ (residue O) ≫ p.1 := A.sqs.lift_fst _ _ _
  have h := wtInt c hp hφ hb htr hτ p hfin
  rw [← e] at h
  exact (IsWt.bc' (SpecialFibreCorrespondence.isBC_specialBaseChangePhi c φ) (SpecialFibreCorrespondence.specialBaseChangeTau_spec τ) p.red.1 fun z =>
    (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z} : Λ)).1 h
end SpecialFibreWeightCount
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
def CorrespondenceOperatorWeights (Λ : Type) [CommRing Λ] : Prop := ∀ {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂} {f : X ⟶ Sp κ}
  (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (m : (Sp κ ⟶ c.C) → Λ), IsWt c.φ c.τ x.1 m → {z : Sp κ ⟶ c.C | z ≫ c.c₂ = x.1}.Finite →
  ∀ μ : RationalPointOver₂ f →₀ Λ, (∀ x', μ x' ≠ 0 → c.Rel x' x) →
    (∀ x', μ x' = ∑ᶠ z : {z : Sp κ ⟶ c.C // z ≫ c.c₂ = x.1 ∧ z ≫ c.c₁ = x'.1}, m z.1) → c.IsCorrespondenceWeight x μ
namespace FiniteFibreLiftCount
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {n : ℕ} {A : SmoothAmbientOverTrait O K n} (c : GenericallyEtaleCorrespondence A)
theorem finPts {Ω : Type} [Field Ω] [IsAlgClosed Ω] {C X : SmallScheme₂} (f : C ⟶ X) [IsFinite f] (x : Sp Ω ⟶ X) :
    Finite {b : Sp Ω ⟶ C // b ≫ f = x} := by
  have : IsFinite (pullback.snd f x) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f x) inferInstance
  exact (baseChangeSectionEquiv (IsPullback.of_hasPullback f x)).finite_iff.1 (HH_finite_scheme_bijective_points (Λ := ℤ) (pullback.snd f x) (done ℤ _) 0).1
theorem finite_integralPoints_over_lift (p : A.Lifts) (hf : IsFinite (pullback.snd c.c₂ p.1)) : Finite {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1} := by
  have := hO.cl
  have := finPts (pullback.snd c.c₂ p.1) (specMapOfRingHom₂ (algebraMap O K))
  have : Finite {a : Sp O ⟶ pullback c.c₂ p.1 // a ≫ pullback.snd c.c₂ p.1 = 𝟙 _} :=
    Finite.of_injective _ (bijective_section_to_generic_point (K := K) (pullback.snd c.c₂ p.1)).1
  exact (baseChangeSectionEquiv (IsPullback.of_hasPullback c.c₂ p.1)).finite_iff.1 this
theorem reduction_comp_specialFibreInclusion (p : A.Lifts) : p.red.1 ≫ A.i = specMapOfRingHom₂ (residue O) ≫ p.1 := A.sqs.lift_fst _ _ _
theorem finite_specialFibrePoints_over_reduction (p : A.Lifts) (hf : IsFinite (pullback.snd c.c₂ p.1)) :
    {z : Sp (ResidueField O) ⟶ pullback c.c₂ A.i | z ≫ pullback.snd c.c₂ A.i = p.red.1}.Finite := by
  have := hO.cl'
  have := finPts (pullback.snd c.c₂ p.1) (specMapOfRingHom₂ (residue O))
  refine Set.finite_coe_iff.1 (Finite.of_injective (β := {b : Sp (ResidueField O) ⟶ pullback c.c₂ p.1 //
    b ≫ pullback.snd c.c₂ p.1 = specMapOfRingHom₂ (residue O)}) (fun z => ⟨pullback.lift (z.1 ≫ pullback.fst _ _) (specMapOfRingHom₂ (residue O))
    (by rw [Category.assoc, pullback.condition, ← Category.assoc,
      show z.1 ≫ pullback.snd c.c₂ A.i = p.red.1 from z.2, reduction_comp_specialFibreInclusion]), pullback.lift_snd _ _ _⟩) ?_)
  intro z z' h
  have h1 := congrArg (fun b => b.1 ≫ pullback.fst c.c₂ p.1) h
  simp only [pullback.lift_fst] at h1
  exact Subtype.ext (pullback.hom_ext h1 ((show z.1 ≫ pullback.snd c.c₂ A.i = p.red.1 from z.2).trans z'.2.symm))
theorem redEq (r : A.Lifts) (x' : A.Pts) : r.red = x' ↔ specMapOfRingHom₂ (residue O) ≫ r.1 = x'.1 ≫ A.i := by
  have := SpecialFibreCorrespondence.closedI A
  constructor
  · rintro rfl
    exact (reduction_comp_specialFibreInclusion r).symm
  · intro h
    apply Subtype.ext
    rw [← cancel_mono A.i]
    exact (reduction_comp_specialFibreInclusion r).trans h
def IntegralCorrespondenceLifts (p : A.Lifts) (x' : A.Pts) : Type :=
  {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ ∃ r : A.Lifts, r.1 = y ≫ c.c₁ ∧ r.red = x'}
def SpecialFibrePoints (p : A.Lifts) (x' : A.Pts) : Type :=
  {z : Sp (ResidueField O) ⟶ pullback c.c₂ A.i // z ≫ pullback.snd c.c₂ A.i = p.red.1 ∧ z ≫ SpecialFibreCorrespondence.specialFirstLeg c = x'.1}
def reduceIntegralPoint (p : A.Lifts) (x' : A.Pts) (y : IntegralCorrespondenceLifts c p x') : SpecialFibrePoints c p x' :=
  ⟨pullback.lift (specMapOfRingHom₂ (residue O) ≫ y.1) p.red.1 (by rw [Category.assoc, y.2.1, reduction_comp_specialFibreInclusion]), pullback.lift_snd _ _ _, by
    have := SpecialFibreCorrespondence.closedI A
    obtain ⟨r, hr1, hr2⟩ := y.2.2
    rw [← cancel_mono A.i, Category.assoc, SpecialFibreCorrespondence.specialFirstLeg_i, pullback.lift_fst_assoc, Category.assoc, ← hr1]
    exact (redEq r x').1 hr2⟩
def reductionFibreEquiv (p : A.Lifts) (x' : A.Pts) (z : SpecialFibrePoints c p x') : {y : IntegralCorrespondenceLifts c p x' // reduceIntegralPoint c p x' y = z} ≃
    {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z.1 ≫ pullback.fst c.c₂ A.i} where
  toFun y := ⟨y.1.1, y.1.2.1, by
    have h := congrArg Subtype.val y.2
    rw [← h]
    exact (pullback.lift_fst _ _ _).symm⟩
  invFun y := ⟨⟨y.1, y.2.1, ⟨y.1 ≫ c.c₁, by rw [Category.assoc, c.ov, ← Category.assoc, y.2.1, p.2]⟩, rfl,
    (redEq _ x').2 (by
      show specMapOfRingHom₂ (residue O) ≫ y.1 ≫ c.c₁ = _
      rw [← Category.assoc, y.2.2, Category.assoc, ← SpecialFibreCorrespondence.specialFirstLeg_i, ← Category.assoc, z.2.2])⟩,
    Subtype.ext (pullback.hom_ext (by
      show pullback.lift _ _ _ ≫ pullback.fst _ _ = _
      rw [pullback.lift_fst]
      exact y.2.2) (by
      show pullback.lift _ _ _ ≫ pullback.snd _ _ = _
      rw [pullback.lift_snd]
      exact z.2.1.symm))⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem cntLift {Λ : Type} [CommRing Λ] (p : A.Lifts) (hf : IsFinite (pullback.snd c.c₂ p.1)) (x' : A.Pts) :
    (Nat.card (IntegralCorrespondenceLifts c p x') : Λ) = ∑ᶠ z : SpecialFibrePoints c p x',
      (Nat.card {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1 ∧ specMapOfRingHom₂ (residue O) ≫ y = z.1 ≫ pullback.fst c.c₂ A.i} : Λ) := by
  classical
  have := finite_integralPoints_over_lift c p hf
  have := (finite_specialFibrePoints_over_reduction c p hf).to_subtype
  have : Finite (IntegralCorrespondenceLifts c p x') := Finite.of_injective (β := {y : Sp O ⟶ c.C // y ≫ c.c₂ = p.1})
    (fun y => ⟨y.1, y.2.1⟩) (by intro a b h; apply Subtype.ext; exact congrArg (fun t => t.1) h)
  have : Finite (SpecialFibrePoints c p x') := Finite.of_injective
    (β := {z : Sp (ResidueField O) ⟶ pullback c.c₂ A.i | z ≫ pullback.snd c.c₂ A.i = p.red.1})
    (fun z => ⟨z.1, z.2.1⟩) (by intro a b h; apply Subtype.ext; exact congrArg (fun t => t.1) h)
  have := Fintype.ofFinite (SpecialFibrePoints c p x')
  rw [finsum_eq_sum_of_fintype, ← Nat.cast_sum, ← Nat.card_congr (Equiv.sigmaFiberEquiv (reduceIntegralPoint c p x')),
    Nat.card_sigma]
  exact congrArg Nat.cast (Finset.sum_congr rfl fun z _ => Nat.card_congr (reductionFibreEquiv c p x' z))
end FiniteFibreLiftCount
open FiniteFibreLiftCount
theorem wtSp_of_finFib_of_wtCC {Λ : Type} [CommRing Λ] {l : ℕ} (hF : FinFib) (hC : CorrespondenceOperatorWeights Λ) : SpecialFibreWeights Λ l := by
  intro O K _ _ _ _ n A c hl hp P φ hφ τ Pe φe χ hb τe htr hτ p μ hfin hμ
  have hf := hF O K n A c p hfin
  have := (inferInstance : Trait O K).cl'
  refine hC (SpecialFibreCorrespondence.specialFibreCorr c φ τ hp hφ) p.red _ (SpecialFibreWeightCount.weight_specialFibre c hp hφ hb htr hτ p hf) (finite_specialFibrePoints_over_reduction c p hf) μ ?_
    fun x' => (hμ x').trans (cntLift c p hf x')
  intro x' hx
  have hn' : (Nat.card (IntegralCorrespondenceLifts c p x') : Λ) ≠ 0 := fun h => hx ((hμ x').trans h)
  have hn : Nat.card (IntegralCorrespondenceLifts c p x') ≠ 0 := fun h => hn' (by rw [h, Nat.cast_zero])
  obtain ⟨⟨y, hy1, r, hr1, hr2⟩⟩ := (Nat.card_ne_zero.1 hn).1
  refine (SpecialFibreCorrespondence.specialFibreCorr_rel_iff c φ τ hp hφ x' p.red).2 ⟨specMapOfRingHom₂ (residue O) ≫ y, ?_, ?_⟩
  · rw [Category.assoc, ← hr1]
    exact (redEq r x').1 hr2
  · rw [Category.assoc, hy1]
    exact (reduction_comp_specialFibreInclusion p).symm
theorem genLink_of' {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hP : TraitProperBaseChange Λ l) (hF : FinFib) (hC : CorrespondenceOperatorWeights Λ) :
    GenLink Λ l := genLink_of hP (wtSp_of_finFib_of_wtCC hF hC)
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace CompactificationFiniteMap
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {n : ℕ}
theorem isProper_compactification (A : SmoothAmbientOverTrait O K n) : IsProper A.fb := A.proj.isProper
def hcMap (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A) : c.C ⟶ pullback A.fb A.f :=
  pullback.lift c.c₁ c.c₂ c.ov ≫ pullback.map A.f A.f A.fb A.f A.j (𝟙 _) (𝟙 _) (by rw [Category.comp_id, A.jf])
    (by simp)
theorem hcMap_snd (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A) : hcMap A c ≫ pullback.snd A.fb A.f = c.c₂ := by
  simp only [hcMap, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]
theorem hcMap_finite (A : SmoothAmbientOverTrait O K n) (c : GenericallyEtaleCorrespondence A) : IsFinite (hcMap A c) := by
  have := isProper_compactification A
  have : IsProper (hcMap A c ≫ pullback.snd A.fb A.f) := by rw [hcMap_snd]; infer_instance
  have : IsProper (hcMap A c) := IsProper.of_comp (hcMap A c) (pullback.snd A.fb A.f)
  have : LocallyQuasiFinite (hcMap A c) := by unfold hcMap; infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite (hcMap A c)
end CompactificationFiniteMap
open CompactificationFiniteMap
theorem traitProperBaseChange_holds (Λ : Type) [CommRing Λ] {l k : ℕ} [Coef Λ l k] : TraitProperBaseChange Λ l := by
  intro O K _ _ _ _ n A c hl
  have := isProper_compactification A
  have := hcMap_finite A c
  have hu : IsUnit ((l ^ k : ℕ) : O) := by rw [Nat.cast_pow]; exact hl.pow k
  have h1 : UniversalPushforwardBaseChange Λ A.fb := properBaseChange_of_isProj hu A.proj
  rw [← hcMap_snd A c]
  exact UniversalPushforwardBaseChange.comp (universalPushforwardBaseChange_integral _) (h1.bc (IsPullback.of_hasPullback A.fb A.f))
theorem genLink_holds {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] (hF : FinFib) (hC : CorrespondenceOperatorWeights Λ) :
    GenLink Λ l := genLink_of' (traitProperBaseChange_holds Λ) hF hC
end MiddleDegreeVanishing
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
open FullLocalisation
namespace LocalisedClassEvaluation
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂}
theorem lo_act' {s'' : ClosedPair Z} {s' : ClosedPair Y} {s : ClosedPair X} {g : Z ⟶ Y} {g' : Y ⟶ X}
    (gg : Z ⟶ X) (hg : g ≫ g' = gg) (h : s''.ClosedPairMapsTo g s') (h' : s'.ClosedPairMapsTo g' s) (h'' : s''.ClosedPairMapsTo gg s)
    {K'' : D Λ Z} {K' : D Λ Y} {K : D Λ X} (φ : DerivedArrowOver g 0 K'' K') (ψ : DerivedArrowOver g' 0 K' K) (n : ℤ) (w : EtaleHypercohomology (LocalisedObject s K) n) :
    (lo h φ).act ((lo h' ψ).act w n) n = (lo h'' (φ.comp ψ gg 0)).act w n := by
  rw [DerivedArrowOver.act_act _ _ _ hg (by omega) (by omega) (by omega : (0:ℤ) + 0 = 0)]
  exact congrArg (fun t => DerivedArrowOver.act t w n) (LocalizationCartesian.lo_comp gg hg h h' h'' φ ψ)
theorem exists_isLocalisedClass_of_full {s : ClosedPair X} (hs : Full s) {K : D Λ X} {n : ℤ} (z : EtaleHypercohomology (LocalisedObject s K) n) : ∃ y : EtaleHypercohomology K n, IsLocalisedClass s y z := by
  obtain ⟨y, hy⟩ := (ρ_acyc hs K n n (zero_add n)).2 ((lc s K).ι.act z n)
  exact ⟨y, hy.symm⟩
theorem isLocalisedClass_zero {s : ClosedPair X} {K : D Λ X} {n : ℤ} : IsLocalisedClass s (0 : EtaleHypercohomology K n) (0 : EtaleHypercohomology (LocalisedObject s K) n) :=
  (map_zero ((lc s K).ι.actLinearMap n n (zero_add n))).trans (map_zero ((lc s K).ρ.actLinearMap n n (zero_add n))).symm
theorem isLocalisedClass_add {s : ClosedPair X} {K : D Λ X} {n : ℤ} {y y' : EtaleHypercohomology K n} {z z' : EtaleHypercohomology (LocalisedObject s K) n} (h : IsLocalisedClass s y z)
    (h' : IsLocalisedClass s y' z') : IsLocalisedClass s (y + y') (z + z') :=
  (DerivedArrowOver.act_add _ z z' _).trans ((congrArg₂ (· + ·) h h').trans (DerivedArrowOver.act_add _ y y' _).symm)
theorem isLocalisedClass_smul {s : ClosedPair X} {K : D Λ X} {n : ℤ} {y : EtaleHypercohomology K n} {z : EtaleHypercohomology (LocalisedObject s K) n} (r : Λ) (h : IsLocalisedClass s y z) :
    IsLocalisedClass s (r • y) (r • z) :=
  (DerivedArrowOver.act_smul r _ z _).trans ((congrArg (r • ·) h).trans (DerivedArrowOver.act_smul r _ y _).symm)
theorem isLocalisedClass_sum {s : ClosedPair X} {K : D Λ X} {n : ℤ} {ι : Type*} (t : Finset ι) (r : ι → Λ) (v : ι → EtaleHypercohomology K n)
    (e : ι → EtaleHypercohomology (LocalisedObject s K) n) (h : ∀ a, IsLocalisedClass s (v a) (e a)) : IsLocalisedClass s (∑ a ∈ t, r a • v a) (∑ a ∈ t, r a • e a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isLocalisedClass_zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isLocalisedClass_add (isLocalisedClass_smul _ (h a)) ih
theorem grpSum {Zs α M : Type*} [Fintype Zs] [DecidableEq α] [AddCommMonoid M] [Module Λ M] (π : Zs → α) (mm : Zs → Λ)
    (E : α → M) (μ : α →₀ Λ) (h : ∀ a, μ a = ∑ᶠ z : {z : Zs // π z = a}, mm z.1) :
    ∑ z, mm z • E (π z) = μ.sum fun a r => r • E a := by
  classical
  have hs : μ.support ⊆ Finset.univ.image π := by
    intro a ha
    by_contra hn
    refine Finsupp.mem_support_iff.1 ha ?_
    have : IsEmpty {z : Zs // π z = a} :=
      ⟨fun z => hn (Finset.mem_image.2 ⟨z.1, Finset.mem_univ _, z.2⟩)⟩
    rw [h a]
    exact finsum_of_isEmpty _
  rw [Finsupp.sum_of_support_subset μ hs _ (by simp),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image π) (g := π)
      (fun z _ => Finset.mem_image_of_mem π (Finset.mem_univ z))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h a, finsum_eq_sum_of_fintype,
    ← Finset.sum_subtype (Finset.univ.filter fun z => π z = a) (by simp) mm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(Finset.mem_filter.1 hz).2]
variable {κ : Type} [Field κ] {f : X ⟶ Sp κ}
theorem evalAtPoint_eq_act {s : ClosedPair X} {x : RationalPointOver₂ f} (h : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo x.1 s) (y : LocallyClosedCohomology Λ s 0) :
    evL s x y = (lo h (DerivedArrowOver.u x.1)).act y 0 := by
  unfold evL
  rw [dif_pos h]
  rfl
theorem le_pt (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) : (ClosedPair.univ (Sp κ)).ClosedPairMapsTo x.1 (ClosedPair.pt x hx) :=
  ⟨fun p _ => by
    obtain rfl : p = closedPoint κ := Subsingleton.elim _ _
    exact rfl, Set.empty_subset _⟩
theorem le_z (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) (z : Sp κ ⟶ c.C) (hz : z ≫ c.c₂ = x.1) :
    (ClosedPair.univ (Sp κ)).ClosedPairMapsTo z (ClosedPair.pre c.c₂ (ClosedPair.pt x hx)) :=
  ⟨fun p _ => by
    show c.c₂ (z p) ∈ ({x.pt} : Set X)
    rw [← Scheme.Hom.comp_apply, hz]
    exact (le_pt x hx).1 (Set.mem_univ p), Set.empty_subset _⟩
theorem le_e (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) {S : Set X} {hS : IsClosed S}
    (h : c.Adm (ClosedPair.pt x hx) (ClosedPair.cl S hS)) (z : Sp κ ⟶ c.C) (hz : z ≫ c.c₂ = x.1) :
    (ClosedPair.univ (Sp κ)).ClosedPairMapsTo (z ≫ c.c₁) (ClosedPair.cl S hS) :=
  ⟨fun p _ => by
    show (z ≫ c.c₁) p ∈ S
    rw [Scheme.Hom.comp_apply]
    exact h.1 ((le_z c x hx z hz).1 (Set.mem_univ p)), Set.empty_subset _⟩
theorem eval_phi (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) {S : Set X} {hS : IsClosed S}
    (h : c.Adm (ClosedPair.pt x hx) (ClosedPair.cl S hS)) {y : LocallyClosedCohomology Λ (ClosedPair.cl S hS) 0} {w : EtaleHypercohomology (LocalisedObject (ClosedPair.pt x hx) c.P) 0}
    (hw1 : (lo (s' := ClosedPair.pre c.c₂ (ClosedPair.pt x hx)) (s := ClosedPair.pt x hx) ⟨subset_rfl, subset_rfl⟩ c.φ).act w 0 = localisedCohomologyPullback h 0 y)
    {P1 : D Λ (Sp κ)} {χ : DerivedArrowOver x.1 0 P1 c.P} {w' : EtaleHypercohomology P1 0}
    (hw' : IsLocalisedClass (ClosedPair.univ (Sp κ)) w' ((lo (le_pt x hx) χ).act w 0)) (z : Sp κ ⟶ c.C) (hz : z ≫ c.c₂ = x.1)
    (hxz : (z ≫ c.c₁) ≫ f = 𝟙 _) (β : DerivedArrowOver (𝟙 (Sp κ)) 0 (done Λ (Sp κ)) P1)
    (hβ : β.comp χ x.1 0 = (DerivedArrowOver.u z).comp c.φ x.1 0 hz) :
    IsLocalisedClass (ClosedPair.univ (Sp κ)) (β.act w' 0) (evL (ClosedPair.cl S hS) (⟨z ≫ c.c₁, hxz⟩ : RationalPointOver₂ f) y) := by
  have hZ := le_z c x hx z hz
  have hE := le_e c x hx h z hz
  have e0 := isLocalisedClass_act (s' := ClosedPair.univ (Sp κ)) (s := ClosedPair.univ (Sp κ)) ⟨subset_rfl, subset_rfl⟩ β hw'
  have e1 : (lo (s' := ClosedPair.univ (Sp κ)) (s := ClosedPair.univ (Sp κ)) ⟨subset_rfl, subset_rfl⟩ β).act
      ((lo (le_pt x hx) χ).act w 0) 0 = evL (ClosedPair.cl S hS) (⟨z ≫ c.c₁, hxz⟩ : RationalPointOver₂ f) y := by
    refine (lo_act' x.1 (Category.id_comp _) ⟨subset_rfl, subset_rfl⟩ (le_pt x hx) (le_pt x hx) β χ 0 w).trans ?_
    refine (congrArg (fun t => DerivedArrowOver.act (lo (le_pt x hx) t) w 0) hβ).trans ?_
    refine (lo_act' x.1 hz hZ ⟨subset_rfl, subset_rfl⟩ (le_pt x hx) (DerivedArrowOver.u z) c.φ 0 w).symm.trans ?_
    refine (congrArg (fun t => (lo hZ (DerivedArrowOver.u z)).act t 0) hw1).trans ?_
    refine (lo_act' (z ≫ c.c₁) rfl hZ h hE (DerivedArrowOver.u z) (DerivedArrowOver.u c.c₁) 0 y).trans ?_
    refine Eq.trans ?_ (evalAtPoint_eq_act (x := (⟨z ≫ c.c₁, hxz⟩ : RationalPointOver₂ f)) hE y).symm
    exact congrArg (fun t => DerivedArrowOver.act (lo hE t) y 0) (DerivedArrowOver.cst_comp _ rfl)
  exact e1 ▸ e0
theorem eval_tau (c : CorrespondenceWithTrace Λ f) (x : RationalPointOver₂ f) (hx : IsClosed {x.pt}) {w : EtaleHypercohomology (LocalisedObject (ClosedPair.pt x hx) c.P) 0}
    {z : LocallyClosedCohomology Λ (ClosedPair.pt x hx) 0}
    (hw2 : (lo (s' := ClosedPair.pt x hx) (s := ClosedPair.pt x hx) ⟨subset_rfl, subset_rfl⟩ c.τ).act w 0 = z)
    {P1 : D Λ (Sp κ)} {χ : DerivedArrowOver x.1 0 P1 c.P} {w' : EtaleHypercohomology P1 0}
    (hw' : IsLocalisedClass (ClosedPair.univ (Sp κ)) w' ((lo (le_pt x hx) χ).act w 0)) (τ1 : DerivedArrowOver (𝟙 (Sp κ)) 0 (done Λ (Sp κ)) P1)
    (hτ1 : τ1.comp χ x.1 0 = (DerivedArrowOver.u x.1).comp c.τ x.1 0) :
    IsLocalisedClass (ClosedPair.univ (Sp κ)) (τ1.act w' 0) (evL (ClosedPair.pt x hx) x z) := by
  have e0 := isLocalisedClass_act (s' := ClosedPair.univ (Sp κ)) (s := ClosedPair.univ (Sp κ)) ⟨subset_rfl, subset_rfl⟩ τ1 hw'
  have e1 : (lo (s' := ClosedPair.univ (Sp κ)) (s := ClosedPair.univ (Sp κ)) ⟨subset_rfl, subset_rfl⟩ τ1).act
      ((lo (le_pt x hx) χ).act w 0) 0 = evL (ClosedPair.pt x hx) x z := by
    refine (lo_act' x.1 (Category.id_comp _) ⟨subset_rfl, subset_rfl⟩ (le_pt x hx) (le_pt x hx) τ1 χ 0 w).trans ?_
    refine (congrArg (fun t => DerivedArrowOver.act (lo (le_pt x hx) t) w 0) hτ1).trans ?_
    refine (lo_act' x.1 (Category.comp_id _) (le_pt x hx) ⟨subset_rfl, subset_rfl⟩ (le_pt x hx) (DerivedArrowOver.u x.1) c.τ 0 w).symm.trans ?_
    refine (congrArg (fun t => (lo (le_pt x hx) (DerivedArrowOver.u x.1)).act t 0) hw2).trans ?_
    exact (evalAtPoint_eq_act (le_pt x hx) z).symm
  exact e1 ▸ e0
end LocalisedClassEvaluation
end MiddleDegreeVanishing
end
end
section
namespace MiddleDegreeVanishing
theorem van_of (hP : Pack) (hC : ∀ (p : ℕ) [Fact p.Prime], GenericFibreCohomologyKilled (ZMod p) p) (hB : UniformisedCohomology.Main) : Van :=
  vanOf2 corrCpt orbFinAll hP (fun p _ => by
    have := IdealConjugateAction.coefZMod p
    exact cohomVanishingAlgClosedBase_of _ (hC p)) hB actPush actLoc hsLevel simKer heckeActionOnGroupCohomology_holds sumFib coefCh unitaryLevelProductDecomposition_holds orbFin
end MiddleDegreeVanishing
end
