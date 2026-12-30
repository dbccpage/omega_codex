import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation

structure AutOver (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (D : Set (Ideal Zb)) (π : Cusp K (Fin n)) : Prop where
  rg : Rg π
  w0 : W0 π
  att : IsAttachedIntegerExponent π ι (hf n) r
  sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P
  su : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram K P r → Sph π P

def UnramifiedAtNonsplitPlaces (K : Fld) (l : ℕ) [Fact l.Prime] {n : ℕ} (r : Rep n (Ol l)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ ((l : Zb) ∉ P ∧ Unram K P r)

def RamSpl (K Lp : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal (kp K) ≤ Gal Lp

def Desc : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Odd n → 1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → UnramifiedAtNonsplitPlaces L l r →
  IsSplitPlaceSetAwayFromEll l L D → Two D ∅ → (∀ P ∈ D, loc (kp L) P ≤ Gal Lp) →
  AutOver l n (Lp ⊔ L) ι r D π' → ∃ π : Cusp L (Fin n), AutOver l n L ι r D π

def TowerDescent₂ : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K K' : Fld) [NumberField K] [NumberField K']
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp K' (Fin n)),
  Odd n → 1 < n → FieldTower₃ K K' → IsRep (Gal K) r → Pol (kp K) K (eps l) (gen r) → Irr (Gal K') (gen r) →
  UnramifiedAtNonsplitPlaces K l r → IsSplitPlaceSetAwayFromEll l K D → Two D ∅ → AutOver l n K' ι r D π' → ∃ π : Cusp K (Fin n), AutOver l n K ι r D π ∧ IsWeakBaseChangeOf π π'

def DescentFromBiquadraticCM : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
  Odd n → 1 < n → IsRep (Gal F) r → Pol (kp F) F (eps l) (gen r) → (∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n),
    IsSplitPlaceSetAwayFromEll l Q.k D ∧ Two D ∅ ∧ Irr (Gal Q.k) (gen r) ∧ UnramifiedAtNonsplitPlaces Q.k l r ∧ AutOver l n Q.k ι r D π) →
  ∃ π : Cusp F (Fin n), W0 π ∧ IsAttachedIntegerExponent π ι (hf n) r

def QuadraticStepRamification : Prop := ∀ (L Lp : Fld) (T : Set (Ideal Zb)), Fd L → TR Lp → GalOver (kp L) Lp →
  (∀ P ∈ T, P.IsMaximal) → (∃ B : Finset ℕ, ∀ P ∈ T, ¬ Off B P) →
  ∃ L1 : Fld, Step 2 L L1 ∧ RamSpl L1 (Lp ⊔ kp L1) ∧ GalOver (kp L1) (Lp ⊔ kp L1) ∧ TR (Lp ⊔ kp L1) ∧
    (Lp ⊔ kp L1) ⊔ L1 = Lp ⊔ L1 ∧ ∀ P ∈ T, loc L P ≤ Gal L1

def NilpotentDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp E : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  [NumberField E] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Odd n → 1 < n → Fd L → TR Lp → GalOver (kp L) Lp → RamSpl L Lp →
  IsRep (Gal L) r → Pol (kp L) L (eps l) (gen r) → Irr (Gal (Lp ⊔ L)) (gen r) → UnramifiedAtNonsplitPlaces L l r →
  IsSplitPlaceSetAwayFromEll l L D → Two D ∅ → (∀ P ∈ D, loc (kp L) P ≤ Gal Lp) →
  L ≤ E → E ≤ Lp ⊔ L → (∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
    Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E))) →
  AutOver l n (Lp ⊔ L) ι r D π' → ∃ π : Cusp E (Fin n), AutOver l n E ι r D π ∧ IsWeakBaseChangeOf π π'
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
namespace BrauerDescentCMFields
open PolarisedDeformation

theorem maximalRealSubfield_mono₂ {K K' : Fld} (h : K ≤ K') : kp K ≤ kp K' := inf_le_inf_right _ h

theorem conj_ex : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun _ hx => (IntermediateField.mem_fixedField_iff _ _).1
    (IntermediateField.mem_inf.1 hx).2 c (Subgroup.subset_closure hc)

theorem cm_key {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) : Gal (kp K) ⊓ Gal L ≤ Gal K := by
  intro g hg
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  by_contra gn
  obtain ⟨c, hc⟩ := conj_ex
  have := hK.1.two g g1 c (conj_mem hc) gn (hK.1.cx c hc)
  have m := Gal_anti h this
  exact hL.1.cx c hc (by simpa using mul_mem (inv_mem g2) m)

theorem loc_anti {K K' : Fld} (h : K ≤ K') (P : Ideal Zb) : loc K' P ≤ loc K P :=
  inf_le_inf_left _ (Gal_anti h)

theorem spl_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {P : Ideal Zb} (hs : Spl L P) :
    Spl K P := by
  intro g hg
  exact cm_key hL hK h ⟨hg.2, hs (loc_anti (maximalRealSubfield_mono₂ h) P hg)⟩

theorem pol_mono {L K : Fld} (hL : Fd L) (hK : Fd K) (h : L ≤ K) {n : ℕ} {A : Type} [CommRing A]
    {e : G → A} {r : Rep n A} (hp : Pol (kp L) L e r) : Pol (kp K) K e r := by
  intro s hs sn g hg
  exact hp s (Gal_anti (maximalRealSubfield_mono₂ h) hs) (fun m => sn (cm_key hL hK h ⟨hs, m⟩)) g (Gal_anti h hg)

theorem isRep_mono {l m : ℕ} [Fact l.Prime] {H H' : Subgroup G} (h : H' ≤ H) {ρ : Rep m (Ol l)}
    (hr : IsRep H ρ) : IsRep H' ρ :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono fun _ hx => h hx⟩

theorem irr_mono {A : Type} [Field A] {m : ℕ} {H H' : Subgroup G} (h : H ≤ H') {r : Rep m A}
    (hr : Irr H r) : Irr H' r :=
  fun V hV => hr V fun g hg => hV g (h hg)

theorem unram_mono {A : Type} [CommRing A] {m : ℕ} {K K' : Fld} (h : K ≤ K') {P : Ideal Zb}
    {r : Rep m A} (hu : Unram K P r) : Unram K' P r :=
  fun g hg => hu g ⟨hg.1, Gal_anti h hg.2⟩

theorem le_of_tower₁₃ {K K' : Fld} (h : FieldTower₃ K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.choose_spec.2.2.2.1

theorem far_of_far {Pa Pb P : Ideal Zb} (hf : Far Pa Pb) (hP : P.IsMaximal) : Far P Pa ∨ Far P Pb := by
  by_contra hc
  simp only [Far, not_or, not_forall, not_not] at hc
  obtain ⟨⟨p, hp, hpP, hpa⟩, ⟨q, hq, hqP, hqb⟩⟩ := hc
  by_cases e : p = q
  · subst e
    exact hf p hp hpa hqb
  · have c : IsCoprime (p : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 e)
    obtain ⟨a, b, hab⟩ := c.map (Int.castRingHom Zb)
    have h1 : (1 : Zb) ∈ P := by
      rw [← hab]
      exact P.add_mem (P.mul_mem_left _ (by simpa using hpP)) (P.mul_mem_left _ (by simpa using hqP))
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)

theorem semi_of_irr {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {r : Rep n (Ql l)} (hr : Irr H r) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H r := fun V hV => by
  rcases hr V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by simp [(Submodule.mem_bot _).1 hv], isCompl_top_bot⟩

theorem divisionPlaces_mono {l : ℕ} {L K : Fld} {D : Set (Ideal Zb)} (hL : Fd L) (hK : Fd K) (h : L ≤ K)
    (d : IsSplitPlaceSetAwayFromEll l L D) : IsSplitPlaceSetAwayFromEll l K D :=
  ⟨d.max, fun P hP => spl_mono hL hK h (d.spl P hP), d.ne, d.fin,
    fun P hP g hg => d.inv P hP g (Gal_anti (maximalRealSubfield_mono₂ h) hg)⟩

theorem unramifiedAtNonsplitPlaces_mono {l n : ℕ} [Fact l.Prime] {L K : Fld} {r : Rep n (Ol l)} (hL : Fd L) (hK : Fd K)
    (h : L ≤ K) (u : UnramifiedAtNonsplitPlaces L l r) : UnramifiedAtNonsplitPlaces K l r := fun P hP =>
  (u P hP).imp (spl_mono hL hK h) fun x => ⟨x.1, unram_mono h x.2⟩

theorem step_desc (de : PolarisedDeformation.K.DescentAlongOneStep) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo) (gt : PolarisedDeformation.K.InertialTypeCompatibility)
    {l n d : ℕ} [Fact l.Prime] {K K₁ : Fld} [NumberField K] [NumberField K₁]
    {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π₁ : Cusp K₁ (Fin n)}
    (st : Step d K K₁) (ho : Odd n) (h1 : 1 < n) (rep : IsRep (Gal K) r)
    (pol : Pol (kp K) K (eps l) (gen r)) (irr₁ : Irr (Gal K₁) (gen r))
    (semi : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r)) (unr : UnramifiedAtNonsplitPlaces K l r) (dv : IsSplitPlaceSetAwayFromEll l K D) (two : Two D ∅)
    (a : AutOver l n K₁ ι r D π₁) : ∃ π : Cusp K (Fin n), AutOver l n K ι r D π := by
  have hn : 0 < n := by omega
  have fd : Fd K := st.1
  have fd₁ : Fd K₁ := st.2.1
  have hle : K ≤ K₁ := st.2.2.2.1
  have tw : FieldTower₃ K K₁ := Relation.ReflTransGen.single ⟨d, st⟩
  have un₁ : π₁.Unitary := a.rg.conjSelfDual₂.1
  have dv₁ := divisionPlaces_mono (l := l) fd fd₁ hle dv
  obtain ⟨Pa, hPa, Pb, hPb, far, -, -⟩ := two
  have e2 : 2 * ((n - 1) / 2) = n - 1 := by
    obtain ⟨m, rfl⟩ := ho
    omega
  have pole : IsPolarisedOnTraces₂ (2 * ((n - 1) / 2)) (kp K) K (eps l) (gen r) := by
    intro s hs sn g hg
    rw [e2]
    exact pol s hs sn g hg
  have cond : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph π₁ P := fun P hP => by
    by_cases hs : Spl K P
    · exact Or.inl hs
    · obtain ⟨hl, hu⟩ := (unr P hP).resolve_left hs
      exact Or.inr (a.su P hP (fun hD => hs (dv.spl P hD)) hl (unram_mono hle hu))
  obtain ⟨π, rg, bc, att⟩ := de l n d ((n - 1) / 2) K K₁ ι π₁ r Pa st a.rg (Or.inl a.w0.2) rep pole
    irr₁ a.att (dv.spl Pa hPa) (a.sc Pa hPa) (dv.ne Pa hPa) cond
  have un : π.Unitary := rg.conjSelfDual₂.1
  have u := up n K K₁ π π₁ fd tw un un₁ bc
  have sc : ∀ P ∈ D, IsSupercuspidalAt₂ π P := fun P hP => (u.2.2.2.2.2.2 P).2.2.2.2.2.1 (a.sc P hP)
  refine ⟨π, rg, ?_, att, sc, ?_⟩
  · have ap₁ := ((lo n K₁ π₁ ⊥ hn fd₁ un₁).1.1 a.w0).2
    exact (lo n K π ⊥ hn fd un).1.2 ⟨rg.conjSelfDual₂, (u.2.2.2.2.2.1 1).2 ap₁⟩
  · intro P hP hD hl hu
    have sph₁ : Sph π₁ P := a.su P hP hD hl (unram_mono hle hu)
    have key : ∀ P' ∈ D, Far P P' → Sph π P := fun P' hP' f =>
      (gt l n K ι π r P P' rg att (dv.spl P' hP') (sc P' hP') (dv.ne P' hP') f semi hP hl).2
        K₁ π₁ tw un₁ bc sph₁ hu
    rcases far_of_far far hP with f | f
    · exact key Pa hPa f
    · exact key Pb hPb f

theorem desc_aux (de : PolarisedDeformation.K.DescentAlongOneStep) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo) (gt : PolarisedDeformation.K.InertialTypeCompatibility) (hat : PolarisedDeformation.K.At)
    {l n : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K'] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
    {D : Set (Ideal Zb)} {π' : Cusp K' (Fin n)} (ho : Odd n) (h1 : 1 < n) (tw : FieldTower₃ K K')
    (irr : Irr (Gal K') (gen r)) (two : Two D ∅) (a : AutOver l n K' ι r D π') :
    ∀ [NumberField K], IsRep (Gal K) r → Pol (kp K) K (eps l) (gen r) → UnramifiedAtNonsplitPlaces K l r → IsSplitPlaceSetAwayFromEll l K D →
      ∃ π : Cusp K (Fin n), AutOver l n K ι r D π ∧ IsWeakBaseChangeOf π π' := by
  have hn : 0 < n := by omega
  unfold FieldTower₃ at tw
  induction tw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _ _ _ _
    exact ⟨π', a, (hat l n K' ι π' (hf n) r hn a.rg.conjSelfDual₂.1 a.att).1 K' π' le_rfl |>.2 a.att⟩
  | @head K K₁ s t ih =>
    intro _ rep pol unr dv
    obtain ⟨d, st⟩ := s
    have fd : Fd K := st.1
    have fd₁ : Fd K₁ := st.2.1
    have hle : K ≤ K₁ := st.2.2.2.1
    have hle' : K₁ ≤ K' := le_of_tower₁₃ t
    have : NumberField K₁ := @NumberField.mk _ _ inferInstance fd₁.1.fd
    obtain ⟨π₁, a₁, -⟩ := ih (isRep_mono (Gal_anti hle) rep) (pol_mono fd fd₁ hle pol)
      (unramifiedAtNonsplitPlaces_mono fd fd₁ hle unr) (divisionPlaces_mono fd fd₁ hle dv)
    have irr₁ : Irr (Gal K₁) (gen r) := irr_mono (Gal_anti hle') irr
    have semi : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := semi_of_irr (irr_mono (Gal_anti hle) irr₁)
    obtain ⟨π, aπ⟩ := step_desc de up lo gt st ho h1 rep pol irr₁ semi unr dv two a₁
    exact ⟨π, aπ, (hat l n K ι π (hf n) r hn aπ.rg.conjSelfDual₂.1 aπ.att).1 K' π' (hle.trans hle') |>.2 a.att⟩

end BrauerDescentCMFields

theorem towerDescent_of_steps (de : PolarisedDeformation.K.DescentAlongOneStep) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo) (gt : PolarisedDeformation.K.InertialTypeCompatibility) (hat : PolarisedDeformation.K.At) : TowerDescent₂ := by
  intro l n _ K K' _ _ ι r D π' ho h1 tw rep pol irr unr dv two a
  exact BrauerDescentCMFields.desc_aux de up lo gt hat ho h1 tw irr two a rep pol unr dv

end DworkFamily
end
end
section

open NumberField Filter
open scoped Classical

noncomputable section
namespace DworkFamily
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

def InducedInfinitesimalChar : Prop := ∀ (L E : Fld) [NumberField L] [NumberField E] [IsCMField L] [IsCMField E] (h : L ≤ E)
  (A : Isob L) (B : Isob E), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h B A → ∀ φ : L →+* ℂ,
  isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : E →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter B φ'

def UnrSph : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : AutomorphicTensorProduct.Pl K) (Z : Multiset ℂ), 0 < n →
  supp (localComponentClass π v) = Z.map (fun z => ch (nu _ z)) → (∀ z ∈ Z, |z.re| < 1 / 2) → (π.loc v).Sph
end DworkFamily
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
namespace DworkFamily.BrauerDescentLocalParameters
open AutomorphicRepresentationsGL CharactersWithLocalConditions
def SameRefl : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), RankinSelbergTheory.SameInf π π
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem infinitesimalChar_eq_pPart (π : Cusp K (Fin n)) (φ : K →+* ℂ) : π.inf φ = pz (π.parameterAtEmbedding φ) := by
  unfold Cusp.inf Cusp.parameterAtEmbedding
  split_ifs <;> simp [pz, antiholomorphicExponents, Multiset.map_map, sub_eq_add_neg, neg_div]
end DworkFamily.BrauerDescentLocalParameters
end
section
open Complex
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open DirichletSeriesPositivity
def yv (x : ℤ × ℂ) : ℂ := x.2 + (x.1.natAbs : ℂ) / 2
def gR (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (s + x.2) / RankinSelbergTheory.iC x.1 (1 - s - x.2)).prod
theorem hO_inv (a b t : ℂ) (ha : a ≠ 0) : HasOrd (fun s => (Gammaℂ (a * s + b))⁻¹) t (pole (a * t + b)) := by
  simpa using HasOrd.aff (f := fun s => (Gammaℂ s)⁻¹) ha (hasOrd_GammaC (a * t + b)).inv
theorem hasOrd_invGammaC_add (l : ℤ) (z t : ℂ) : HasOrd (fun s => RankinSelbergTheory.iC l (s + z)) t (pole (t + yv (l, z))) := by
  have e : (fun s => RankinSelbergTheory.iC l (s + z)) = fun s => (Gammaℂ (1 * s + yv (l, z)))⁻¹ := funext fun s => by
    simp only [RankinSelbergTheory.iC, yv, one_mul]; ring_nf
  rw [e]; simpa using hO_inv 1 (yv (l, z)) t one_ne_zero
theorem hasOrd_invGammaC_one_sub (l : ℤ) (z t : ℂ) : HasOrd (fun s => RankinSelbergTheory.iC l (1 - s - z)) t
    (pole (1 - t - z + (l.natAbs : ℂ) / 2)) := by
  have e : (fun s => RankinSelbergTheory.iC l (1 - s - z)) = fun s => (Gammaℂ ((-1) * s + (1 - z + (l.natAbs : ℂ) / 2)))⁻¹ :=
    funext fun s => by simp only [RankinSelbergTheory.iC]; ring_nf
  rw [e]
  have := hO_inv (-1) (1 - z + (l.natAbs : ℂ) / 2) t (by norm_num)
  convert this using 2; ring
theorem hasOrd_gammaRatio (X : Multiset (ℤ × ℂ)) (t : ℂ) : HasOrd (gR X) t
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum :=
  HasOrd.prod X (fun x s => RankinSelbergTheory.iC x.1 (s + x.2) / RankinSelbergTheory.iC x.1 (1 - s - x.2)) _ t fun x =>
    (hasOrd_invGammaC_add x.1 x.2 t).div (hasOrd_invGammaC_one_sub x.1 x.2 t)
def P (X : Multiset (ℤ × ℂ)) (t : ℂ) : ℤ := (X.map fun x => pole (t + yv x)).sum
theorem ord_eq_P {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : t.re < 1 / 2) :
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum = P X t := by
  unfold P
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  have b := abs_lt.1 (hX x hx)
  have : pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = 0 := pole_of_pos (by
    simp; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
  rw [this, sub_zero]
theorem P_eq_zero {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : 1 / 2 ≤ t.re) :
    P X t = 0 := by
  unfold P
  refine Multiset.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := abs_lt.1 (hX x hx)
  exact pole_of_pos (by simp [yv]; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
theorem sum_ite_count (M : Multiset ℂ) (t : ℂ) :
    (M.map fun y => if t + y = 0 then (1 : ℤ) else 0).sum = M.count (-t) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : t + a = 0
    · rw [if_pos h, if_pos (by linear_combination -h)]; push_cast; ring
    · rw [if_neg h, if_neg (fun e => h (by rw [← e]; ring))]; simp
theorem P_succ (X : Multiset (ℤ × ℂ)) (t : ℂ) : P X t = P X (t + 1) + (X.map yv).count (-t) := by
  rw [← sum_ite_count, Multiset.map_map]
  unfold P
  rw [← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp]
  rw [pole_succ (t + yv x)]; ring_nf
theorem core {X Y : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) (hY : ∀ x ∈ Y, |x.2.re| < 1 / 2)
    {C : ℂ} (hC : C ≠ 0) (e : MeromorphicEq (gR X) fun s => C * gR Y s) : X.map yv = Y.map yv := by
  have hP : ∀ t, P X t = P Y t := fun t => by
    by_cases ht : t.re < 1 / 2
    · have o1 := (hasOrd_gammaRatio X t).2
      have o2 := ((hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul (hasOrd_gammaRatio Y t)).2
      rw [e.order t] at o1
      rw [o1, zero_add] at o2
      have := WithTop.coe_injective o2
      rwa [ord_eq_P hX ht, ord_eq_P hY ht] at this
    · rw [P_eq_zero hX (not_lt.1 ht), P_eq_zero hY (not_lt.1 ht)]
  ext y
  have a := P_succ X (-y)
  have b := P_succ Y (-y)
  rw [neg_neg, hP, hP] at a
  rw [neg_neg] at b
  have : ((X.map yv).count y : ℤ) = (Y.map yv).count y := by linarith
  exact_mod_cast this
end DworkFamily.BrauerDescentLocalParameters
end
section
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL
variable {ι : Type} [Fintype ι]
def sh (a : ι → ℤ) (X : ι → Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  ∑ i, (X i).map fun x => (x.1 + 2 * a i, x.2)
theorem gammaShift_add_two_mul (x : ℤ × ℂ) (c : ℕ) (h : x.1.natAbs ≤ 2 * c) :
    yv (x.1 + 2 * (c : ℤ), x.2) = x.2 + (x.1 : ℂ) / 2 + c := by
  have : 0 ≤ x.1 + 2 * (c : ℤ) := by omega
  have e : (((x.1 + 2 * (c : ℤ)).natAbs : ℕ) : ℂ) = ((x.1 + 2 * (c : ℤ) : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg this]
  simp only [yv, e]; push_cast; ring
theorem gammaShift_sub_two_mul (x : ℤ × ℂ) (c : ℕ) (h : x.1.natAbs ≤ 2 * c) :
    yv (x.1 + 2 * (-(c : ℤ)), x.2) = x.2 - (x.1 : ℂ) / 2 + c := by
  have : x.1 + 2 * (-(c : ℤ)) ≤ 0 := by omega
  have e : (((x.1 + 2 * (-(c : ℤ))).natAbs : ℕ) : ℂ) = ((-(x.1 + 2 * (-(c : ℤ))) : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos this]
  simp only [yv, e]; push_cast; ring
theorem filt (F : ι → Multiset ℂ) (c : ι → ℝ) (R : ℝ) (hF : ∀ i, ∀ y ∈ F i, |y.re - c i| < R)
    (hc : ∀ i j, i ≠ j → 2 * R ≤ |c i - c j|) (i : ι) :
    (∑ j, F j).filter (fun y => |y.re - c i| < R) = F i := by
  ext y
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single i (fun j _ hj => Multiset.count_eq_zero.2 fun hy => by
      have := hF j y hy
      have := hc i j (Ne.symm hj)
      have := abs_sub_le (c i) y.re (c j)
      rw [abs_sub_comm] at h
      linarith) (by simp)]
  · exact (Multiset.count_eq_zero.2 fun hy => h (hF i y hy)).symm
theorem map_add_inj {M N : Multiset ℂ} (c : ℂ) (h : M.map (· + c) = N.map (· + c)) : M = N := by
  have := congrArg (Multiset.map (· - c)) h
  simpa [Multiset.map_map, Function.comp] using this
def weightNatAbsBound (X Y : ι → Multiset (ℤ × ℂ)) : ℕ := ∑ i, ((X i + Y i).map fun x => x.1.natAbs).sum
theorem natAbs_le_paramBound {X Y : ι → Multiset (ℤ × ℂ)} {i x} (h : x ∈ X i ∨ x ∈ Y i) : x.1.natAbs ≤ weightNatAbsBound X Y := by
  have h1 : x.1.natAbs ≤ ((X i + Y i).map fun x => x.1.natAbs).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.1.natAbs) (Multiset.mem_add.2 h))
  exact h1.trans (Finset.single_le_sum (f := fun i => ((X i + Y i).map fun x => x.1.natAbs).sum)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem map_sh {a : ι → ℤ} {c : ι → ℝ} {f : ℤ × ℂ → ℂ} (Z : ι → Multiset (ℤ × ℂ))
    (hZ : ∀ j, ∀ x ∈ Z j, yv (x.1 + 2 * a j, x.2) = f x + c j) :
    (sh a Z).map yv = ∑ j, (Z j).map fun x => f x + (c j : ℂ) := by
  simp only [sh]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx => hZ j x hx
theorem helper {X Y : ι → Multiset (ℤ × ℂ)} (a : ι → ℤ) (c : ι → ℝ) (f : ℤ × ℂ → ℂ) (R : ℝ)
    (hyv : ∀ j x, x ∈ X j ∨ x ∈ Y j → yv (x.1 + 2 * a j, x.2) = f x + c j)
    (hR : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(f x).re| < R) (hc : ∀ i j, i ≠ j → 2 * R ≤ |c i - c j|)
    (H : (sh a X).map yv = (sh a Y).map yv) (i : ι) : (X i).map f = (Y i).map f := by
  rw [map_sh X fun j x hx => hyv j x (.inl hx), map_sh Y fun j x hx => hyv j x (.inr hx)] at H
  have w : ∀ Z : ι → Multiset (ℤ × ℂ), (∀ j x, x ∈ Z j → x ∈ X j ∨ x ∈ Y j) →
      ∀ j, ∀ y ∈ (Z j).map (fun x => f x + (c j : ℂ)), |y.re - c j| < R := fun Z hZ j y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simpa using hR j x (hZ j x hx)
  have := congrArg (Multiset.filter fun y => |y.re - c i| < R) H
  rw [filt _ c R (w X fun _ _ h => .inl h) hc, filt _ c R (w Y fun _ _ h => .inr h) hc] at this
  exact map_add_inj (c i) (by simpa [Multiset.map_map, Function.comp] using this)
theorem sep (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1 / 2)
    (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1 / 2) (H : ∀ a : ι → ℤ, (sh a X).map yv = (sh a Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := weightNatAbsBound X Y
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_le_paramBound (i := j) h
    have : L + 2 ≤ c j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 / 2 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_le_paramBound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 1) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  refine ⟨helper (fun j => (c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul x (c j) (hL j x h)) (fun j x h => ?_) hc (H _) i,
    helper (fun j => -(c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul x (c j) (hL j x h)) (fun j x h => ?_) hc (H _) i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions
def Xpc {k : Type} [Field k] [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) : Multiset (ℤ × ℂ) :=
  ∑ w : CP k, (π.parC w).bind fun x => (χ.parC w).map fun y => (x.1 + y.1, x.2 + y.2)
theorem ex_ind {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {n : ℕ} (I : T.LocInf) (π : Cusp k (Fin n)) :
    ∃ A : CP k → Fin n → ℤ × ℂ, RankinSelbergTheory.Ind π 0 0 (fun w i => (A w i).1) (fun w i => (A w i).2) ∧
      ∀ w, π.parC w = Finset.univ.val.map (A w) := by
  have h := fun w => (((I k n π).2 w).1 (π.parC w)).2 rfl
  choose A _ hA hM using h
  exact ⟨A, ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)),
    fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩, hA⟩
theorem prod_sum_map {α : Type} (s : Finset α) (M : α → Multiset (ℤ × ℂ)) (F : ℤ × ℂ → ℂ) :
    ((∑ w ∈ s, M w).map F).prod = ∏ w ∈ s, ((M w).map F).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]
def F1 (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (s + x.2)).prod
def F2 (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (1 - s - x.2)).prod
theorem meromorphic_gammaRatio_denom (X : Multiset (ℤ × ℂ)) : IsMeromorphicNowhereLocallyZero (F2 X) := by
  have ho := fun t => DirichletSeriesPositivity.HasOrd.prod X (fun x s => RankinSelbergTheory.iC x.1 (1 - s - x.2)) _ t fun x => hasOrd_invGammaC_one_sub x.1 x.2 t
  exact ⟨fun t _ => (ho t).1, fun t => by unfold F2; rw [(ho t).2]; exact WithTop.coe_ne_top⟩
theorem gammaRatio_eq_div (X : Multiset (ℤ × ℂ)) (s : ℂ) : gR X s = F1 X s / F2 X s := by
  rw [gR, F1, F2, Multiset.prod_map_div]
theorem exists_gamma_div_eq_const_mul_gammaRatio (I : T.LocInf) (G : RankinSelbergTheory.GodementJacquetGammaFactor) {k : Fld} [NumberField k] [IsTotallyComplex k] {n : ℕ}
    (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) (hn : 0 < n) (u : π.Unitary) (uχ : χ.Unitary) {a b : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π χ a b) : ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (fun s => a s / b s) fun s => C * gR (Xpc π χ) s := by
  obtain ⟨A, hA, eA⟩ := ex_ind I π
  obtain ⟨B, hB, eB⟩ := ex_ind I χ
  obtain ⟨c, hc, hs⟩ := G k n π χ 0 0 _ _ 0 0 _ _ a b hn u uχ hA hB h
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hs
  have eX : Xpc π χ = ∑ w, Finset.univ.val.map fun i => ((A w i).1 + (B w 0).1, (A w i).2 + (B w 0).2) := by
    unfold Xpc
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [eA w, eB w]
    simp [Multiset.bind_singleton]
    exact List.Perm.refl _
  have e1 : ∀ s, F1 (Xpc π χ) s = ∏ w, ∏ i, RankinSelbergTheory.iC ((A w i).1 + (B w 0).1) (s + ((A w i).2 + (B w 0).2)) :=
    fun s => by
      rw [F1, eX, prod_sum_map]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  have e2 : ∀ s, F2 (Xpc π χ) s = ∏ w, ∏ i, RankinSelbergTheory.iC ((A w i).1 + (B w 0).1) (1 - s - ((A w i).2 + (B w 0).2)) :=
    fun s => by
      rw [F2, eX, prod_sum_map]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h.2.2.2.1
  refine ⟨c, hc, ?_⟩
  show ∀ᶠ s in codiscrete ℂ, a s / b s = c * gR (Xpc π χ) s
  filter_upwards [(isMeromorphicNowhereLocallyZero_of_entire h.2.1 hz).ne, (meromorphic_gammaRatio_denom (Xpc π χ)).ne] with s h1 h2
  have := hs s
  rw [← e1, ← e2] at this
  rw [gammaRatio_eq_div, div_eq_iff h1]
  field_simp
  linear_combination this
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem exists_isobaric_gammaFactor (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) (A B : Isob k) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) : ∃ g, IsIsobaricArchimedeanGamma A B g := by
  have : ∀ π π' : CF k, ∃ a b : ℂ → ℂ, π ∈ A → π' ∈ B → RankinSelbergTheory.Gam π.f π'.f a b := fun π π' => by
    by_cases h : π ∈ A ∧ π' ∈ B
    · obtain ⟨a, b, hab⟩ := FE k _ _ π.f π'.f π.2 π'.2 (uA π h.1) (uB π' h.2)
      exact ⟨a, b, fun _ _ => hab _ _ (uA π h.1) (uB π' h.2) (ss _ _ _) (ss _ _ _)⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a b hab using this
  exact ⟨_, a, b, fun π h π' h' => hab π π' h h', rfl⟩
theorem one_unitary : (Hecke.one k).cusp.Unitary :=
  Hecke.unitary_of _ (by simp [Hecke.one])
theorem ex_mu [IsCMField k] (a : CP k → ℤ) : ∃ μ : Hecke k, μ.cusp.Unitary ∧ UH μ ∧
    ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y := by
  obtain ⟨ψ, -, -, h2, -⟩ := exists_cm (K := k) a
  have hco : ∀ w y, ψ.co w y = (y / uC y) ^ a w := by
    intro w y
    simp only [Hecke.co, MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply]
    rw [h2, Finset.prod_eq_single w (fun w' _ hw => by simp [Pi.mulSingle_eq_of_ne hw]) (by simp)]
    simp
  have e1 : ψ.χ (aI 1) = 1 := by
    rw [show aI (K := k) 1 = ((aI (K := k) 1).1, 1) from rfl, h2]
    refine Finset.prod_eq_one fun w _ => ?_
    have : (aI (K := k) 1).1.2 w / uC ((aI (K := k) 1).1.2 w) = 1 := by
      rw [div_eq_one]; ext; simp [aI, unitsConj_val, ← Complex.exp_conj]
    rw [this, one_zpow]
  have u : ψ.cusp.Unitary := Hecke.unitary_of _ (by rw [e1]; simp)
  refine ⟨ψ, u, (Hecke.unitary_iff ψ).1 u, fun w y => ?_⟩
  rw [hco, chC, mul_zero, Complex.cpow_zero, mul_one, zpow_mul]
  push_cast
  congr 1
  have hy : (y : ℂ) ≠ 0 := y.ne_zero
  have hc : (starRingEnd ℂ) (y : ℂ) ≠ 0 := by simpa using hy
  have hn : ((‖(y : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hy
  rw [zpow_two, div_mul_div_comm, unitsConj_val, div_eq_div_iff hc (mul_ne_zero hn hn)]
  have : ((‖(y : ℂ)‖ : ℝ) : ℂ) * ((‖(y : ℂ)‖ : ℝ) : ℂ) = (y : ℂ) * (starRingEnd ℂ) y := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [this]; ring
theorem complexParam_twist (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) (μ : Hecke k) (a : CP k → ℤ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) (w : CP k) :
    (π.tw μ).parC w = (π.parC w).map fun x => (x.1 + 2 * a w, x.2) := by
  rw [((I k n π).2 w).2.2.1 μ (2 * a w) 0 fun y => by rw [hecke_det_complexInclusion, h]]
  simp
theorem complexParam_heckeOne (I : T.LocInf) (w : CP k) : (Hecke.one k).cusp.parC w = {(0, 0)} :=
  Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
theorem Xpc_one (I : T.LocInf) {n : ℕ} (π : Cusp k (Fin n)) : Xpc π (Hecke.one k).cusp = ∑ w, π.parC w := by
  unfold Xpc
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [complexParam_heckeOne I w]
  simp only [Multiset.map_singleton, add_zero, Prod.mk.eta]
  rw [Multiset.bind_singleton, Multiset.map_id']
theorem gammaRatio_add (X Y : Multiset (ℤ × ℂ)) (s : ℂ) : gR (X + Y) s = gR X s * gR Y s := by
  simp [gR, Multiset.map_add, Multiset.prod_add]
theorem gammaRatio_bind {α : Type} (A : Multiset α) (Z : α → Multiset (ℤ × ℂ)) (s : ℂ) :
    gR (A.bind Z) s = (A.map fun π => gR (Z π) s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [gR]
  | cons a A ih => rw [Multiset.cons_bind, gammaRatio_add, ih, Multiset.map_cons, Multiset.prod_cons]
theorem bind_sum {α ι : Type} [Fintype ι] (A : Multiset α) (F : α → ι → Multiset (ℤ × ℂ)) :
    A.bind (fun π => ∑ w, F π w) = ∑ w, A.bind fun π => F π w := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp only [Multiset.cons_bind, ih, Finset.sum_add_distrib]
def isobaricComplexParameters (A : Isob k) (w : CP k) : Multiset (ℤ × ℂ) := A.bind fun π => π.f.parC w
theorem bind_Xpc (I : T.LocInf) (A : Isob k) (μ : Hecke k) (a : CP k → ℤ)
    (h : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) :
    A.bind (fun π => Xpc (π.f.tw μ) (Hecke.one k).cusp) = sh a (isobaricComplexParameters A) := by
  simp only [Xpc_one I, complexParam_twist I _ μ a h, bind_sum, sh, isobaricComplexParameters, Multiset.map_bind]
theorem abs_re_isobaric_complexParam_lt_half (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (w : CP k) :
    ∀ x ∈ isobaricComplexParameters A w, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨π, hπ, hx⟩ := Multiset.mem_bind.1 hx
  exact (MS k _ π.f π.2 (uA π hπ)).2 w _ ((((I k _ π.f).2 w).1 _).2 rfl) x hx
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem gam_sh (I : T.LocInf) (G : RankinSelbergTheory.GodementJacquetGammaFactor) [IsTotallyComplex k] (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (μ : Hecke k)
    (uμ : μ.cusp.Unitary) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y) {g : ℂ → ℂ}
    (hg : IsIsobaricArchimedeanGamma (twI μ A) (oneI k) g) : ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq g fun s => C * gR (sh a (isobaricComplexParameters A)) s := by
  obtain ⟨fa, fb, hab, rfl⟩ := hg
  set o : CF k := cf (Hecke.one k).cusp one_pos
  have h1 : ∀ π : CF k, ∃ C : ℂ, π ∈ A → C ≠ 0 ∧ MeromorphicEq (fun s => fa (cf (π.f.tw μ) π.2) o s / fb (cf (π.f.tw μ) π.2) o s)
      (fun s => C * gR (Xpc (π.f.tw μ) (Hecke.one k).cusp) s) := fun π => by
    by_cases hπ : π ∈ A
    · obtain ⟨C, hC, e⟩ := exists_gamma_div_eq_const_mul_gammaRatio I G (π.f.tw μ) (Hecke.one k).cusp π.2 ((uA π hπ).tw uμ) one_unitary
        (hab _ (Multiset.mem_map_of_mem _ hπ) o (Multiset.mem_singleton_self _))
      exact ⟨C, fun _ => ⟨hC, e⟩⟩
    · exact ⟨1, fun h => absurd h hπ⟩
  choose C hC using h1
  refine ⟨(A.map C).prod, Multiset.prod_ne_zero fun h => ?_, ?_⟩
  · obtain ⟨π, hπ, e⟩ := Multiset.mem_map.1 h
    exact (hC π hπ).1 e
  · have e1 := MeromorphicEq.mprod A (fun π hπ => (hC π hπ).2)
    refine (MeromorphicEq.of_eq fun s => ?_).trans (e1.trans (MeromorphicEq.of_eq fun s => ?_))
    · simp [twI, oneI, o, Multiset.map_map]
    · rw [Multiset.prod_map_mul, ← bind_Xpc I A μ a hμ, gammaRatio_bind]
theorem abs_re_shift_lt_half {X : CP k → Multiset (ℤ × ℂ)} (h : ∀ w, ∀ x ∈ X w, |x.2.re| < 1 / 2) (a : CP k → ℤ) :
    ∀ x ∈ sh a X, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hw
  exact h w y hy
theorem isobaric_infinitesimalChar_eq_ite [IsTotallyComplex k] (A : Isob k) (φ : k →+* ℂ) : isobaricInfinitesimalCharacter A φ =
    if φ = (InfinitePlace.mk φ).embedding then pz (isobaricComplexParameters A ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩)
    else antiholomorphicExponents (isobaricComplexParameters A ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩) := by
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold isobaricInfinitesimalCharacter isobaricComplexParameters Cusp.inf
  simp only [dif_neg hr]
  split_ifs <;> simp [pz, antiholomorphicExponents, Multiset.map_bind]
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter Polynomial
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem localComponentClass_hecke_cusp (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass χ.cusp v = ch (lch χ v) :=
  (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ((LocalHarmonicAnalysis.locAll.1 k 1 χ.cusp v).2.2.1 _ (χ.isLoc v))).symm
theorem localChar_one (v : AutomorphicTensorProduct.Pl k) : lch (Hecke.one k) v = 1 :=
  MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
theorem localClass_one (v : AutomorphicTensorProduct.Pl k) : localComponentClass (Hecke.one k).cusp v = ch 1 := by rw [localComponentClass_hecke_cusp, localChar_one]
theorem sat_one (gl : Glob) (v : AutomorphicTensorProduct.Pl k) : sat ((Hecke.one k).cusp.loc v) = {1} := by
  have := (gl k 1 (Hecke.one k).cusp v one_pos).2.2.2.2.2.2.2.2.2.2.1 {0}
    (by rw [localClass_one, (cuspidal_charClass continuous_const).supp]; simp [nu_zero]) (by simp)
  rw [this.2]; simp
theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  rw [tens]; simp only [Multiset.map_singleton, mul_one]; rw [Multiset.bind_singleton, Multiset.map_id']
theorem eulerPoly_bind_eq_prod {ι : Type*} (A : Multiset ι) (F : ι → Multiset ℂ) :
    eulerPolynomial₂ (A.bind F) = (A.map fun i => eulerPolynomial₂ (F i)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp [eulerPolynomial₂, Multiset.map_add]
def fam (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (i : Fin A.toList.length) : UnitaryCuspFormPair k where
  K := k'
  le := h
  a := A.toList[i.1]
  b := cf (Hecke.one k').cusp one_pos
  ua := uA _ (Multiset.mem_toList.1 (List.getElem_mem _))
  ub := one_unitary
theorem prod_fam {M : Type*} [CommMonoid M] (A : Isob k') (g : CF k' → M) :
    ∏ i : Fin A.toList.length, g A.toList[i.1] = (A.map g).prod := by
  rw [Fin.prod_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.prod_coe]
theorem family_euler_eq_prod_expand (gl : Glob) (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) (i) :
    (fam h A uA i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (sat ((A.toList[i.1]).f.loc w))) := by
  show ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat ((A.toList[i.1]).f.loc w)) (sat ((Hecke.one k').cusp.loc w)))) = _
  simp only [sat_one gl, tens_one]
theorem fam_eul (gl : Glob) (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (fam h A uA i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A w)) := by
  simp only [family_euler_eq_prod_expand gl]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [prod_fam A (fun a => expand ℂ (fd h w) (eulerPolynomial₂ (sat (a.f.loc w)))), satI, eulerPoly_bind_eq_prod, map_multiset_prod,
    Multiset.map_map]; rfl
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
namespace DworkFamily.BrauerDescentLocalParameters
open IsDedekindDomain
open BaseChangeAndInduction AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem below_ex (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') : ∃ v : AutomorphicTensorProduct.Pl k,
    ∀ x : 𝓞 k, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := by
  have hp : (w.asIdeal.comap (RingOfIntegers.mapRingHom f)).IsPrime := Ideal.comap_isPrime _ _
  have hN : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hb : w.asIdeal.comap (RingOfIntegers.mapRingHom f) ≠ ⊥ := by
    intro e
    have : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 k) ∈ w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [e, Ideal.mem_bot] at this
    exact hN (by exact_mod_cast this)
  exact ⟨⟨_, hp, hb⟩, fun x => Iff.rfl⟩
theorem below_spec (f : k →+* k') (w : AutomorphicTensorProduct.Pl k') :
    (below f w).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  have := Classical.epsilon_spec (below_ex f w)
  ext x; exact this x
theorem below_eq {f : k →+* k'} {w : AutomorphicTensorProduct.Pl k'} {v : AutomorphicTensorProduct.Pl k} :
    below f w = v ↔ v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom f) := by
  rw [← below_spec]; exact ⟨fun e => by rw [e], fun e => HeightOneSpectrum.ext e.symm⟩
theorem placeUnder_eq_iff_comap {h : k ≤ k'} {w : AutomorphicTensorProduct.Pl k'} {v : AutomorphicTensorProduct.Pl k} :
    und h w = v ↔ v.asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom (incl h)) := below_eq
theorem mem_placesOver₄ {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} : w ∈ ov h v ↔ und h w = v := by
  letI := (incl h).toAlgebra
  rw [ov, AutomorphicRepresentationsGL.mem_placesOver_iff₃, placeUnder_eq_iff_comap, eq_comm]
  exact Iff.rfl
theorem one_lt_absNorm (v : AutomorphicTensorProduct.Pl k) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter Polynomial
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem placeUnder_refl₂ (w : AutomorphicTensorProduct.Pl k) : und (le_refl k) w = w := by
  have e : RingOfIntegers.mapRingHom (incl (le_refl k)) = RingHom.id _ := by ext x; rfl
  rw [placeUnder_eq_iff_comap, e, Ideal.comap_id]
theorem placesOver_refl₂ (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := by
  ext w; rw [mem_placesOver₄, placeUnder_refl₂, Finset.mem_singleton]
theorem fd_refl (w : AutomorphicTensorProduct.Pl k) : fd (le_refl k) w = 1 := by
  rw [fd, placeUnder_refl₂]; simpa using Nat.log_pow (one_lt_absNorm w) 1
theorem fam_eul_refl (gl : Glob) (B : Isob k) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl k) :
    ∏ j, (fam (le_refl k) B uB j).eul v = eulerPolynomial₂ (satI B v) := by
  rw [fam_eul gl, placesOver_refl₂, Finset.prod_singleton, fd_refl, expand_one]
theorem eventually_prod_euler_eq_of_isWeakInduction (gl : Glob) (h : k ≤ k') {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B)
    (hW : IsWeakAutomorphicInduction h A' B) : ∀ᶠ v in cofinite, ∏ i, (fam h A' uA' i).eul v = ∏ j, (fam (le_refl k) B uB j).eul v := by
  filter_upwards [hW] with v hv
  rw [fam_eul gl, fam_eul_refl gl, hv]
  rw [← finprod_mem_coe_finset]; simp only [Finset.mem_coe, mem_placesOver₄]
theorem finprod_ne {c : AutomorphicTensorProduct.Pl k → ℂ} (h : ∀ v, c v ≠ 0) : ∏ᶠ v, c v ≠ 0 := by
  by_cases hs : (Function.mulSupport c).Finite
  · rw [finprod_eq_prod c hs]; exact Finset.prod_ne_zero_iff.2 fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hs]; exact one_ne_zero
theorem gam_ex (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) {K : Fld} [NumberField K] (a : CF K) (ua : a.f.Unitary) (χ : Hecke K) (uχ : χ.cusp.Unitary) :
    ∃ x y : ℂ → ℂ, RankinSelbergTheory.Gam a.f ((Hecke.one K).cusp.tw χ) x y := by
  rw [Hecke.one_cusp_twist]
  obtain ⟨x, y, h⟩ := FE K _ 1 a.f χ.cusp a.2 one_pos ua uχ
  exact ⟨x, y, h _ _ ua uχ (ss _ _ _) (ss _ _ _)⟩
theorem meromorphic_of_gammaFactor {K : Fld} [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} {x y : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π π' x y) : IsMeromorphicNowhereLocallyZero y := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h.2.2.2.1
  exact isMeromorphicNowhereLocallyZero_of_entire h.2.1 hz
theorem gamma_identity_of_isWeakInduction (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) [IsTotallyComplex k] (h : k ≤ k')
    {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (χ : Hecke k) (uχ : UH χ) :
    ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (gR (A'.bind fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp))
      fun s => C * gR (B.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have I := LocalHarmonicAnalysis.locAll.2.1
  have u1 : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 uχ
  obtain ⟨c, hc0, -, -, hinf⟩ := LG k _ _ (fam h A' uA') (fam (le_refl k) B uB) (eventually_prod_euler_eq_of_isWeakInduction gl h uA' uB hW)
  have ex1 := fun i : Fin A'.toList.length => gam_ex FE ss (A'.toList[i.1]) ((fam h A' uA' i).ua) _ (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u1)
  have ex2 := fun j : Fin B.toList.length => gam_ex FE ss (B.toList[j.1]) ((fam (le_refl k) B uB j).ua) _
    (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) u1)
  choose x y hxy using ex1
  choose x' y' hxy' using ex2
  have id := hinf χ x y x' y' uχ hxy hxy'
  have g1 := fun i => exists_gamma_div_eq_const_mul_gammaRatio I G (k := k') (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (A'.toList[i.1]).2 ((fam h A' uA' i).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u1)
    (by have := hxy i; rwa [Hecke.one_cusp_twist] at this)
  have g2 := fun j => exists_gamma_div_eq_const_mul_gammaRatio I G (k := k) (B.toList[j.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp (B.toList[j.1]).2 ((fam (le_refl k) B uB j).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) u1)
    (by have := hxy' j; rwa [Hecke.one_cusp_twist] at this)
  choose C hC e1 using g1
  choose C' hC' e2 using g2
  have mY : IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i s := IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_of_gammaFactor (hxy i)
  have mY' : IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := IsMeromorphicNowhereLocallyZero.prod _ fun j _ => meromorphic_of_gammaFactor (hxy' j)
  have cf0 := finprod_ne hc0
  have E1 := MeromorphicEq.prod Finset.univ fun i _ => e1 i
  have E2 := MeromorphicEq.prod Finset.univ fun j _ => e2 j
  have key : MeromorphicEq (fun s => ∏ i, x i s / y i s) fun s => (∏ᶠ v, c v)⁻¹ * ∏ j, x' j s / y' j s := by
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [mY.ne, mY'.ne] with s h1 h2
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_iff h1]
    field_simp
    linear_combination id s
  refine ⟨(∏ i, C i)⁻¹ * ((∏ᶠ v, c v)⁻¹ * ∏ j, C' j), mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hC i))
    (mul_ne_zero (inv_ne_zero cf0) (Finset.prod_ne_zero_iff.2 fun j _ => hC' j)), ?_⟩
  have H := (E1.symm.trans key).trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) E2)
  have P1 : ∀ s, (∏ i, C i * gR (Xpc (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s) =
      (∏ i, C i) * gR (A'.bind fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s := fun s => by
    rw [Finset.prod_mul_distrib, gammaRatio_bind, prod_fam A' (fun a => gR (Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s)]
  have P2 : ∀ s, (∏ j, C' j * gR (Xpc (B.toList[j.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s) =
      (∏ j, C' j) * gR (B.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s := fun s => by
    rw [Finset.prod_mul_distrib, gammaRatio_bind, prod_fam B (fun b => gR (Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s)]
  simp only [P1, P2] at H
  have hC0 : (∏ i, C i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC i
  refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ i, C i)⁻¹)) H).trans (MeromorphicEq.of_eq fun s => ?_))
  · field_simp
  · ring
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem embeddingParam_embedding {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (w : CP K) :
    π.parameterAtEmbedding w.1.embedding = π.parC w := by
  have e : InfinitePlace.mk w.1.embedding = w.1 := mk_embedding _
  unfold Cusp.parameterAtEmbedding
  split_ifs with h1 h2
  · exact absurd (e ▸ h1) (not_isReal_iff_isComplex.2 w.2)
  · congr 1; exact Subtype.ext e
  · exact absurd (by rw [e]) h2
def negateWeights₂ (X : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := X.map fun x => (-x.1, x.2)
variable [IsTotallyComplex k] (h : k ≤ k')
def φb (w' : CP k') : k →+* ℂ := w'.1.embedding.comp (incl h)
def wb (w' : CP k') : CP k := ⟨InfinitePlace.mk (φb h w'), IsTotallyComplex.isComplex _⟩
def Pos (w' : CP k') : Prop := φb h w' = (InfinitePlace.mk (φb h w')).embedding
def orientedComplexParameter {n : ℕ} (π : Cusp k' (Fin n)) (w' : CP k') : Multiset (ℤ × ℂ) := if Pos h w' then π.parC w' else negateWeights₂ (π.parC w')
def oP (A' : Isob k') (w' : CP k') : Multiset (ℤ × ℂ) := A'.bind fun a => orientedComplexParameter h a.f w'
def ArchParameterSumOverPlaces (A' : Isob k') (w : CP k) : Multiset (ℤ × ℂ) := ∑ w' ∈ Finset.univ.filter (fun w' => wb h w' = w), oP h A' w'
theorem complexParam_heckeCharCompNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (w' : CP k') : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp.parC w' =
      {(if Pos h w' then 2 * a (wb h w') else -(2 * a (wb h w')), 0)} := by
  rw [← embeddingParam_embedding]
  let _ := (incl h).toAlgebra
  show (μ.nm k').cusp.parameterAtEmbedding _ = _
  rw [Hecke.hecke_norm_embeddingParam I]
  show μ.cusp.parameterAtEmbedding (φb h w') = _
  have hr : ¬ (InfinitePlace.mk (φb h w')).IsReal := not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold Cusp.parameterAtEmbedding
  rw [dif_neg hr]
  have e := Hecke.complexParam_cusp_eq I μ (wb h w') (2 * a (wb h w')) 0 (hμ _)
  by_cases p : Pos h w'
  · rw [if_pos p, if_pos (show φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]; exact e
  · rw [if_neg p, if_neg (show ¬ φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]
    exact (congrArg (Multiset.map _) e).trans (by simp)
theorem map_gammaShift_pairParam_compNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    {n : ℕ} (π : Cusp k' (Fin n)) : (Xpc π (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv =
      (∑ w', (orientedComplexParameter h π w').map fun x => (x.1 + 2 * a (wb h w'), x.2)).map yv := by
  unfold Xpc
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Multiset.coe_mapAddMonoidHom, complexParam_heckeCharCompNorm h I μ a hμ, Multiset.map_singleton, add_zero,
    Multiset.bind_singleton, Multiset.map_map, orientedComplexParameter]
  by_cases p : Pos h w'
  · simp only [if_pos p]
  · simp only [if_neg p, negateWeights₂, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, yv]
    congr 3
    rw [show -x.1 + 2 * a (wb h w') = -(x.1 + -(2 * a (wb h w'))) by ring, Int.natAbs_neg]
theorem map_gammaShift_bind_compNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (A' : Isob k') : (A'.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv = (sh a (ArchParameterSumOverPlaces h A')).map yv := by
  rw [Multiset.map_bind]
  simp only [map_gammaShift_pairParam_compNorm h I μ a hμ]
  rw [← Multiset.map_bind, bind_sum]
  congr 1
  simp only [← Multiset.map_bind]
  rw [sh, ← Finset.sum_fiberwise Finset.univ (wb h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ArchParameterSumOverPlaces, ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  rw [(Finset.mem_filter.1 hw').2]; rfl
omit [IsTotallyComplex k] in
theorem bind_Xpc' (A : Isob k) (χ : Cusp k (Fin 1)) (a : CP k → ℤ) (hχ : ∀ w, χ.parC w = {(2 * a w, 0)}) :
    A.bind (fun π => Xpc π.f χ) = sh a (isobaricComplexParameters A) := by
  simp only [Xpc, hχ, Multiset.map_singleton, add_zero, Multiset.bind_singleton, bind_sum, sh, isobaricComplexParameters, Multiset.map_bind]
theorem complexParam_heckeCharCompNorm_refl (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (w : CP k) : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ).cusp.parC w = {(2 * a w, 0)} := by
  have e1 : φb (le_refl k) w = w.1.embedding := rfl
  have e2 : wb (le_refl k) w = w := Subtype.ext (show InfinitePlace.mk (φb (le_refl k) w) = w.1 by rw [e1, mk_embedding])
  have p : Pos (le_refl k) w := by rw [Pos, e1, mk_embedding]
  rw [complexParam_heckeCharCompNorm (le_refl k) I μ a hμ w, if_pos p, e2]
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem abs_re_pairParam_lt_half {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1))
    (hχ : ∀ w, ∀ c ∈ χ.parC w, c.2 = 0) (hπ : ∀ w, ∀ y ∈ π.parC w, |y.2.re| < 1 / 2) :
    ∀ x ∈ Xpc π χ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hw
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  simpa [hχ w c hc] using hπ w y hy
theorem abs_re_cusp_complexParam_lt_half (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {K : Fld} [NumberField K] (π : CF K) (u : π.f.Unitary) (w : CP K) :
    ∀ y ∈ π.f.parC w, |y.2.re| < 1 / 2 :=
  (MS K _ π.f π.2 u).2 w _ ((((I K _ π.f).2 w).1 _).2 rfl)
theorem abs_re_bind_lt_half {K : Fld} [NumberField K] {A : Isob K} {F : CF K → Multiset (ℤ × ℂ)}
    (h : ∀ π ∈ A, ∀ x ∈ F π, |x.2.re| < 1 / 2) : ∀ x ∈ A.bind F, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨π, hπ, hx⟩ := Multiset.mem_bind.1 hx
  exact h π hπ x hx
variable [IsTotallyComplex k] (h : k ≤ k')
theorem abs_re_archParameterSumOverPlaces_lt_half (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {A' : Isob k'} (uA' : AutomorphicTensorProduct.Unit A') (w : CP k) :
    ∀ x ∈ ArchParameterSumOverPlaces h A' w, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w', -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hw
  unfold orientedComplexParameter at hx
  split_ifs at hx
  · exact abs_re_cusp_complexParam_lt_half I MS a (uA' a ha) w' x hx
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_re_cusp_complexParam_lt_half I MS a (uA' a ha) w' y hy
theorem pPart_qPart_eq_of_isWeakInduction (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField k] {A' : Isob k'} {B : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (w : CP k) :
    pz (ArchParameterSumOverPlaces h A' w) = pz (isobaricComplexParameters B w) ∧ antiholomorphicExponents (ArchParameterSumOverPlaces h A' w) = antiholomorphicExponents (isobaricComplexParameters B w) := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine sep (ArchParameterSumOverPlaces h A') (isobaricComplexParameters B) (abs_re_archParameterSumOverPlaces_lt_half h I MS uA') (abs_re_isobaric_complexParam_lt_half I MS uB) (fun a => ?_) w
  obtain ⟨μ, -, hUH, hμ⟩ := ex_mu a
  obtain ⟨C, hC, e⟩ := gamma_identity_of_isWeakInduction LG gl FE ss G h uA' uB hW μ hUH
  have cr := core (abs_re_bind_lt_half fun b hb => abs_re_pairParam_lt_half _ _ (fun w' c hc => by
      rw [complexParam_heckeCharCompNorm h I μ a hμ, Multiset.mem_singleton] at hc; rw [hc]) (abs_re_cusp_complexParam_lt_half I MS b (uA' b hb)))
    (abs_re_bind_lt_half fun b hb => abs_re_pairParam_lt_half _ _ (fun w' c hc => by
      rw [complexParam_heckeCharCompNorm_refl I μ a hμ, Multiset.mem_singleton] at hc; rw [hc]) (abs_re_cusp_complexParam_lt_half I MS b (uB b hb))) hC e
  rwa [map_gammaShift_bind_compNorm h I μ a hμ A', bind_Xpc' B _ a (complexParam_heckeCharCompNorm_refl I μ a hμ)] at cr
end DworkFamily.BrauerDescentLocalParameters
end
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open NumberField.ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isobaric_infinitesimalChar_eq_pPart {K : Fld} [NumberField K] (A : Isob K) (φ : K →+* ℂ) : isobaricInfinitesimalCharacter A φ = pz (pE A φ) := by
  unfold isobaricInfinitesimalCharacter pE; rw [pz, Multiset.map_bind]; simp only [infinitesimalChar_eq_pPart]; rfl
theorem pPart_negParam (X : Multiset (ℤ × ℂ)) : pz (negateWeights₂ X) = antiholomorphicExponents X := by
  simp [pz, antiholomorphicExponents, negateWeights₂, Multiset.map_map, sub_eq_add_neg, neg_div]
theorem qPart_negParam (X : Multiset (ℤ × ℂ)) : antiholomorphicExponents (negateWeights₂ X) = pz X := by
  simp [pz, antiholomorphicExponents, negateWeights₂, Multiset.map_map, sub_eq_add_neg, neg_div]
theorem negMultiset_negMultiset (X : Multiset (ℤ × ℂ)) : negateWeights₂ (negateWeights₂ X) = X := by simp [negateWeights₂, Multiset.map_map]
theorem embeddingParam_eq_ite {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (φ : K →+* ℂ) (w : CP K)
    (hw : InfinitePlace.mk φ = w.1) : π.parameterAtEmbedding φ = if φ = w.1.embedding then π.parC w else negateWeights₂ (π.parC w) := by
  obtain ⟨w0, hw0⟩ := w
  simp only at hw
  subst hw
  unfold Cusp.parameterAtEmbedding
  rw [dif_neg (not_isReal_iff_isComplex.2 hw0)]; rfl
def wOf {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (φ : K →+* ℂ) : CP K :=
  ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩
theorem conj_ne {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (φ : K →+* ℂ) : conjugate φ ≠ φ := fun e =>
  not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk φ))
    (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
theorem embeddingParam_conjugate {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} (π : Cusp K (Fin n))
    (φ : K →+* ℂ) : π.parameterAtEmbedding (conjugate φ) = negateWeights₂ (π.parameterAtEmbedding φ) := by
  rw [embeddingParam_eq_ite π φ (wOf φ) rfl, embeddingParam_eq_ite π (conjugate φ) (wOf φ) (mk_conjugate_eq φ)]
  have c := conj_ne φ
  rcases embedding_mk_eq φ with e | e
  · have e' : (wOf φ).1.embedding = φ := e
    rw [if_pos (show φ = (wOf φ).1.embedding from e'.symm),
      if_neg (show ¬ conjugate φ = (wOf φ).1.embedding by rw [e']; exact c)]
  · have e' : (wOf φ).1.embedding = conjugate φ := e
    rw [if_pos (show conjugate φ = (wOf φ).1.embedding from e'.symm),
      if_neg (show ¬ φ = (wOf φ).1.embedding by rw [e']; exact fun h => c h.symm), negMultiset_negMultiset]
theorem isobaric_embeddingParam_conjugate {K : Fld} [NumberField K] [IsTotallyComplex K] (A : Isob K) (φ : K →+* ℂ) :
    pE A (conjugate φ) = negateWeights₂ (pE A φ) := by
  unfold pE; simp only [embeddingParam_conjugate]; rw [negateWeights₂, Multiset.map_bind]; rfl
theorem conj_comp (φ : k' →+* ℂ) (f : k →+* k') : (conjugate φ).comp f = conjugate (φ.comp f) := rfl
variable [IsTotallyComplex k] [IsTotallyComplex k'] (h : k ≤ k')
def ψe (w' : CP k') : k' →+* ℂ := if Pos h w' then w'.1.embedding else conjugate w'.1.embedding
theorem isobaric_embeddingParam_of_extends (A' : Isob k') (φ' : k' →+* ℂ) (w : CP k) (hφ : φ'.comp (incl h) = w.1.embedding) :
    wb h (wOf φ') = w ∧ ψe h (wOf φ') = φ' ∧ pE A' φ' = oP h A' (wOf φ') := by
  have mw : InfinitePlace.mk w.1.embedding = w.1 := mk_embedding _
  rcases embedding_mk_eq φ' with e | e
  · have e' : (wOf φ').1.embedding = φ' := e
    have hb : φb h (wOf φ') = w.1.embedding := by rw [φb, e', hφ]
    have p : Pos h (wOf φ') := by rw [Pos, hb, mw]
    refine ⟨Subtype.ext (by simp only [wb, hb, mw]), by rw [ψe, if_pos p, e'], ?_⟩
    unfold pE oP orientedComplexParameter
    refine Multiset.bind_congr fun a _ => ?_
    rw [if_pos p, embeddingParam_eq_ite _ φ' (wOf φ') rfl, if_pos e'.symm]
  · have e' : (wOf φ').1.embedding = conjugate φ' := e
    have hb : φb h (wOf φ') = conjugate w.1.embedding := by rw [φb, e', conj_comp, hφ]
    have p : ¬ Pos h (wOf φ') := by
      rw [Pos, hb, mk_conjugate_eq, mw]; exact conj_ne _
    refine ⟨Subtype.ext (by simp only [wb, hb, mk_conjugate_eq, mw]), by
      rw [ψe, if_neg p, e']; exact ComplexEmbedding.involutive_conjugate k' φ', ?_⟩
    unfold pE oP orientedComplexParameter
    refine Multiset.bind_congr fun a _ => ?_
    rw [if_neg p, embeddingParam_eq_ite _ φ' (wOf φ') rfl, if_neg (by rw [e']; exact fun h => conj_ne φ' h.symm)]
theorem ψe_comp (w' : CP k') : (ψe h w').comp (incl h) = (wb h w').1.embedding := by
  unfold ψe
  split_ifs with p
  · exact p
  · rw [conj_comp]
    show conjugate (φb h w') = (InfinitePlace.mk (φb h w')).embedding
    rcases embedding_mk_eq (φb h w') with e | e
    · exact absurd e.symm p
    · exact e.symm
theorem wOf_ψe (w' : CP k') : wOf (ψe h w') = w' := by
  unfold ψe; apply Subtype.ext
  split_ifs
  · exact mk_embedding _
  · simp only [wOf, mk_conjugate_eq, mk_embedding]
theorem sum_ext {M : Type} [AddCommMonoid M] (F : Multiset (ℤ × ℂ) → M) (A' : Isob k') (w : CP k) :
    ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = w.1.embedding), F (pE A' φ') =
      ∑ w' ∈ Finset.univ.filter (fun w' => wb h w' = w), F (oP h A' w') := by
  refine Finset.sum_nbij' wOf (ψe h) (fun φ' hφ' => ?_) (fun w' hw' => ?_) (fun φ' hφ' => ?_) (fun w' _ => wOf_ψe h w')
    (fun φ' hφ' => ?_)
  · simpa using (isobaric_embeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    rw [ψe_comp, hw']
  · exact (isobaric_embeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).2.1
  · rw [(isobaric_embeddingParam_of_extends h A' φ' w (Finset.mem_filter.1 hφ').2).2.2]
theorem pPart_sum {ι : Type} (s : Finset ι) (X : ι → Multiset (ℤ × ℂ)) : pz (∑ i ∈ s, X i) = ∑ i ∈ s, pz (X i) := by
  unfold pz; rw [← Multiset.coe_mapAddMonoidHom, map_sum]
theorem qPart_sum {ι : Type} (s : Finset ι) (X : ι → Multiset (ℤ × ℂ)) : antiholomorphicExponents (∑ i ∈ s, X i) = ∑ i ∈ s, antiholomorphicExponents (X i) := by
  unfold antiholomorphicExponents; rw [← Multiset.coe_mapAddMonoidHom, map_sum]
end DworkFamily.BrauerDescentLocalParameters
end
section
open NumberField Filter
open scoped Classical
namespace DworkFamily.BrauerDescentLocalParameters
open BaseChangeAndInduction
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
open NumberField.ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem inf_ind (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField k] (h : k ≤ k')
    {A' : Isob k'} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction h A' A) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter A' φ' := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have hw := pPart_qPart_eq_of_isWeakInduction h LG gl FE ss G MS uA' uA hW (wOf φ)
  simp only [isobaric_infinitesimalChar_eq_pPart]
  rw [← isobaric_infinitesimalChar_eq_pPart, isobaric_infinitesimalChar_eq_ite A φ]
  split_ifs with e
  · have e' : φ = (wOf φ).1.embedding := e
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.1, ArchParameterSumOverPlaces, pPart_sum]
    conv_rhs => rw [e']
    exact (sum_ext h (fun X => pz X) A' (wOf φ)).symm
  · have e' : φ = conjugate (wOf φ).1.embedding := by
      rcases embedding_mk_eq φ with e1 | e1
      · exact absurd e1.symm e
      · rw [show (wOf φ).1.embedding = conjugate φ from e1]; exact (ComplexEmbedding.involutive_conjugate k φ).symm
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.2, ArchParameterSumOverPlaces, qPart_sum,
      ← sum_ext h (fun X => antiholomorphicExponents X) A' (wOf φ)]
    refine Finset.sum_nbij' conjugate conjugate (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => ComplexEmbedding.involutive_conjugate k' a) (fun a _ => ComplexEmbedding.involutive_conjugate k' a)
      (fun a _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; exact e'.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; nth_rewrite 1 [e']; exact ComplexEmbedding.involutive_conjugate k _
    · simp only [isobaric_embeddingParam_conjugate, pPart_negParam]
end DworkFamily.BrauerDescentLocalParameters
end
namespace DworkFamily
open BaseChangeAndInduction
theorem inducedInfinitesimalChar_of_functionalEquation (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (ss : BrauerDescentLocalParameters.SameRefl) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) : InducedInfinitesimalChar :=
  fun _ _ _ _ _ _ h _ _ uA uB hW φ => BrauerDescentLocalParameters.inf_ind LG gl FE ss G MS h uB uA hW φ
end DworkFamily
end
end
section

open NumberField Filter
open scoped Classical

noncomputable section
namespace DworkFamily
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem unrSph (glob : BaseChangeAndInduction.Glob) : DworkFamily.UnrSph := by
  intro K _ n π v Z hn hs hZ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := glob K n π v hn
  refine (h Z hs ?_).1
  intro z hz z' hz'
  have h1 := abs_lt.1 (hZ z hz)
  have h2 := abs_lt.1 (hZ z' hz')
  rw [Complex.sub_re, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DworkFamily

end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DworkFamily.BrauerDescentConjugateFields
open PolarisedDeformation

lemma conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)

lemma tr_conj {k : Fld} (hk : TR k) {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal k := by
  obtain ⟨φ, hφ⟩ := hc
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  have hr := hk.2.isReal (InfinitePlace.mk (φ.comp (algebraMap k Qb)))
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hr
  have := RingHom.congr_fun hr ⟨x, hx⟩
  simpa [ComplexEmbedding.conjugate_coe_eq] using this

lemma tr_of {k : Fld} (hk : FiniteDimensional ℚ k) (h : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal k) : TR k := by
  refine ⟨hk, ⟨fun w => ?_⟩⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb w.embedding
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck := h c ⟨φ, hc⟩
  ext a
  simp only [ComplexEmbedding.conjugate_coe_eq, Function.comp_apply]
  rw [← hφ, ← hc, mem_Gal.1 hck a a.2]

lemma fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

lemma totallyReal_maximalRealSubfield (K : Fld) [FiniteDimensional ℚ K] : TR (kp K) :=
  tr_of (fd_le (inf_le_left : kp K ≤ K)) fun _ hc => conj_mem hc

lemma le_maximalRealSubfield_of_conj_mem {Y M : Fld} (h : Y ≤ M) (hc : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal Y) : Y ≤ kp M := fun x hx => by
  refine IntermediateField.mem_inf.2 ⟨h hx, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_⟩
  have : Subgroup.closure {c : G | GreenbergWilesCohomology.Conj c} ≤ MulAction.stabilizer G x :=
    (Subgroup.closure_le _).2 fun c hc' => MulAction.mem_stabilizer_iff.2 (mem_Gal.1 (hc c hc') x hx)
  exact MulAction.mem_stabilizer_iff.1 (this hf)

lemma le_of_Gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := by
  have e : IntermediateField.fixedField (Gal k') = k' :=
    InfiniteGalois.fixedField_fixingSubgroup k'
  intro x hx
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => mem_Gal.1 (h hf) x hx

lemma gal_fix {H : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (h : Gal N ≤ H) :
    Gal (IntermediateField.fixedField H) = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen N)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

def productSubgroupOfNormalised (A H C : Subgroup G) (hH : H ≤ A) (hC : ∀ g ∈ A, ∀ x ∈ C, g * x * g⁻¹ ∈ C) : Subgroup G where
  carrier := {g | ∃ h ∈ H, ∃ c ∈ C, g = h * c}
  one_mem' := ⟨1, H.one_mem, 1, C.one_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, c, hc, rfl⟩ ⟨h', hh', c', hc', rfl⟩
    refine ⟨h * h', H.mul_mem hh hh', h'⁻¹ * c * h' * c', C.mul_mem ?_ hc', by group⟩
    simpa using hC _ (A.inv_mem (hH hh')) c hc
  inv_mem' := by
    rintro _ ⟨h, hh, c, hc, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, h * c⁻¹ * h⁻¹, hC _ (hH hh) _ (C.inv_mem hc), by group⟩

section mid
variable {L Lp M : Fld}

lemma key (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) [FiniteDimensional ℚ (Lp ⊔ L : Fld)]
    (h1 : L ≤ M) (h2 : M ≤ Lp ⊔ L) {g : G} (hgM : g ∈ Gal (kp M)) (hgL : g ∈ Gal L) : g ∈ Gal M := by
  have fM : FiniteDimensional ℚ M := fd_le h2
  have hHA : Gal M ≤ Gal (kp L) := Gal_anti ((inf_le_left : kp L ≤ L).trans h1)
  let S := productSubgroupOfNormalised (Gal (kp L)) (Gal M) (Gal Lp) hHA (fun a ha x hx => hg.2 a ha x hx)
  have hMS : Gal M ≤ S := fun h hh => ⟨h, hh, 1, Subgroup.one_mem _, by simp⟩
  have hCS : Gal Lp ≤ S := fun c hc => ⟨1, Subgroup.one_mem _, c, hc, by simp⟩
  have e : Gal (IntermediateField.fixedField S) = S := gal_fix hMS
  have hYM : IntermediateField.fixedField S ≤ M := le_of_Gal (by rw [e]; exact hMS)
  have hYp : IntermediateField.fixedField S ≤ Lp := le_of_Gal (by rw [e]; exact hCS)
  have hYk : IntermediateField.fixedField S ≤ kp M :=
    le_maximalRealSubfield_of_conj_mem hYM fun c hc => Gal_anti hYp (tr_conj hp hc)
  obtain ⟨h, hh, c, hc, rfl⟩ : g ∈ S := e ▸ Gal_anti hYk hgM
  have hhL : h ∈ Gal L := Gal_anti h1 hh
  have hcL : c ∈ Gal L := by simpa using (Gal L).mul_mem ((Gal L).inv_mem hhL) hgL
  have hcM : c ∈ Gal M := Gal_anti h2 (mem_Gal_sup.2 ⟨hc, hcL⟩)
  exact (Gal M).mul_mem hh hcM

lemma fd_mid (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) [FiniteDimensional ℚ (Lp ⊔ L : Fld)]
    (h1 : L ≤ M) (h2 : M ≤ Lp ⊔ L) : Fd M := by
  have fM : FiniteDimensional ℚ M := fd_le h2
  have hk : Gal (kp M) ≤ Gal (kp L) := Gal_anti (inf_le_inf_right _ h1)
  have k := fun {g} a b => key (M := M) (g := g) hL hp hg h1 h2 a b
  refine ⟨⟨totallyReal_maximalRealSubfield M, inf_le_left, fM, fun g hg' h hh a b => ?_, fun c hc hcM => hL.1.cx c hc (Gal_anti h1 hcM),
    fun P hP g hgP => ?_⟩, ?_, ?_⟩
  · exact k ((Gal (kp M)).mul_mem hg' hh) (hL.1.two g (hk hg') h (hk hh) (fun e => a (k hg' e)) fun e => b (k hh e))
  · exact k hgP.2 (hL.1.unr P hP ⟨hgP.1, hk hgP.2⟩)
  · obtain ⟨E₀, a, b, c⟩ := hL.2.1
    exact ⟨E₀, a, b.trans h1, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hL.2.2
    exact ⟨m, x, a, h1 b, c⟩

lemma spl_mid (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) [FiniteDimensional ℚ (Lp ⊔ L : Fld)]
    (h1 : L ≤ M) (h2 : M ≤ Lp ⊔ L) {P : Ideal Zb} (hP : Spl L P) : Spl M P := fun g hgP =>
  key hL hp hg h1 h2 hgP.2 (hP ⟨hgP.1, Gal_anti (inf_le_inf_right _ h1) hgP.2⟩)

lemma ram_mid (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) [FiniteDimensional ℚ (Lp ⊔ L : Fld)]
    (hR : RamSpl L Lp) {M' : Fld} (h1 : L ≤ M) (h2 : M ≤ Lp ⊔ L) (h3 : M' ≤ Lp ⊔ L) {P : Ideal Zb}
    (hP : P.IsMaximal) : Spl M P ∨ Ine P ⊓ Gal M ≤ Gal M' := by
  rcases hR P hP with h | h
  · exact Or.inl (spl_mid hL hp hg h1 h2 h)
  · refine Or.inr fun g hgP => Gal_anti h3 (mem_Gal_sup.2 ⟨h ⟨hgP.1, ?_⟩, Gal_anti h1 hgP.2⟩)
    exact Gal_anti ((inf_le_left : kp L ≤ L).trans h1) hgP.2
end mid
end DworkFamily.BrauerDescentConjugateFields
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DworkFamily.BrauerDescentConjugateFields
open PolarisedDeformation

lemma exists_xi {H H' : Subgroup G} (hn : (H.subgroupOf H').Normal) (hHH : H ≤ H')
    (hd : (H.relIndex H').Prime) :
    ∃ ξ : G → Multiplicative (ZMod (H.relIndex H')), IsHom H' ξ ∧ (∀ g ∈ H', ξ g = 1 ↔ g ∈ H) ∧
      ∃ s ∈ H', ξ s = Multiplicative.ofAdd 1 := by
  have hc : Nat.card (H' ⧸ H.subgroupOf H') = H.relIndex H' := rfl
  have : Fact (Nat.card (H' ⧸ H.subgroupOf H')).Prime := ⟨hc ▸ hd⟩
  have cy : IsCyclic (H' ⧸ H.subgroupOf H') := isCyclic_of_prime_card rfl
  generalize hdd : H.relIndex H' = d at hc hd ⊢
  subst hc
  let e := zmodCyclicMulEquiv cy
  refine ⟨fun g => if h : g ∈ H' then e.symm (QuotientGroup.mk ⟨g, h⟩) else 1, ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [dif_pos ha, dif_pos hb, dif_pos (H'.mul_mem ha hb)]
    rw [← map_mul]; rfl
  · intro g hg
    simp only [dif_pos hg]
    rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_subgroupOf
  · obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (e (Multiplicative.ofAdd 1))
    refine ⟨q.1, q.2, ?_⟩
    simp only [dif_pos q.2]
    show e.symm (QuotientGroup.mk q) = _
    rw [hq, MulEquiv.symm_apply_apply]

section
variable {L Lp : Fld} [FiniteDimensional ℚ (Lp ⊔ L : Fld)]

lemma step_of (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) (hR : RamSpl L Lp) {H H' : Subgroup G}
    (hN : Gal (Lp ⊔ L) ≤ H) (hHH : H ≤ H') (hB : H' ≤ Gal L) (hn : (H.subgroupOf H').Normal)
    (hd : (H.relIndex H').Prime) :
    Step (H.relIndex H') (IntermediateField.fixedField H') (IntermediateField.fixedField H) := by
  have e : Gal (IntermediateField.fixedField H) = H := gal_fix hN
  have e' : Gal (IntermediateField.fixedField H') = H' := gal_fix (hN.trans hHH)
  have a1 : L ≤ IntermediateField.fixedField H := le_of_Gal (by rw [e]; exact hHH.trans hB)
  have a2 : IntermediateField.fixedField H ≤ Lp ⊔ L := le_of_Gal (by rw [e]; exact hN)
  have b1 : L ≤ IntermediateField.fixedField H' := le_of_Gal (by rw [e']; exact hB)
  have b2 : IntermediateField.fixedField H' ≤ Lp ⊔ L := le_of_Gal (by rw [e']; exact hN.trans hHH)
  refine ⟨fd_mid hL hp hg b1 b2, fd_mid hL hp hg a1 a2, hd, le_of_Gal (by rw [e, e']; exact hHH), ?_,
    fun P hP => ram_mid hL hp hg hR b1 b2 a2 hP⟩
  rw [e, e']
  exact exists_xi hn hHH hd

lemma gal_finite (B : Subgroup G) (N : Fld) [FiniteDimensional ℚ N] :
    Finite (B ⧸ (Gal N).subgroupOf B) := by
  have : Finite (G ⧸ Gal N) :=
    Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen N)
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

theorem tower_of_isNilpotent (hL : Fd L) (hp : TR Lp) (hg : GalOver (kp L) Lp) (hR : RamSpl L Lp) {E : Fld}
    (h1 : L ≤ E) (h2 : E ≤ Lp ⊔ L) (hn : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal)
    (hnil : Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E))) : FieldTower₃ E (Lp ⊔ L) := by
  have hNB : Gal (Lp ⊔ L) ≤ Gal E := Gal_anti h2
  have := gal_finite (Gal E) (Lp ⊔ L)
  let S : Subgroup (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) → Subgroup G := fun K =>
    (K.comap (QuotientGroup.mk' _)).map (Gal E).subtype
  have hS : ∀ K, Gal (Lp ⊔ L) ≤ S K := fun K g hg' => by
    refine ⟨⟨g, hNB hg'⟩, ?_, rfl⟩
    have : QuotientGroup.mk' ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) ⟨g, hNB hg'⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hg')
    show QuotientGroup.mk' _ _ ∈ K
    rw [this]; exact K.one_mem
  have hSB : ∀ K, S K ≤ Gal E := fun K => Subgroup.map_subtype_le _
  have hbot : S ⊥ = Gal (Lp ⊔ L) := by
    refine le_antisymm ?_ (hS _)
    rintro _ ⟨x, hx, rfl⟩
    have : QuotientGroup.mk' ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) x = 1 := hx
    exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 this)
  have htop : S ⊤ = Gal E := by
    refine le_antisymm (hSB _) fun g hg' => ⟨⟨g, hg'⟩, ?_, rfl⟩
    exact Subgroup.mem_top _
  have main := CMBaseChange.nil_chain_up (⊥ : Subgroup (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)))
    (fun K => FieldTower₃ (IntermediateField.fixedField (S K)) (Lp ⊔ L))
    (by
      show FieldTower₃ (IntermediateField.fixedField (S ⊥)) _
      rw [hbot]
      have e : IntermediateField.fixedField (Gal (Lp ⊔ L : Fld)) = Lp ⊔ L :=
        InfiniteGalois.fixedField_fixingSubgroup _
      rw [e]; exact Relation.ReflTransGen.refl)
    (fun K K' _ hlt hnor hd hP => by
      have hle : S K ≤ S K' := Subgroup.map_mono (Subgroup.comap_mono hlt.le)
      have hri : (S K).relIndex (S K') = K.relIndex K' := by
        show ((K.comap _).map _).relIndex ((K'.comap _).map _) = _
        rw [Subgroup.relIndex_map_map_of_injective _ _ (Gal E).subtype_injective,
          Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]
      have hnS : ((S K).subgroupOf (S K')).Normal := by
        refine (Subgroup.normal_subgroupOf_iff hle).2 ?_
        rintro _ _ ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
        refine ⟨k * h * k⁻¹, ?_, by simp⟩
        have := (Subgroup.normal_subgroupOf_iff hlt.le).1 hnor _ _ hh hk
        simpa [Subgroup.mem_comap] using this
      exact Relation.ReflTransGen.head ⟨_, step_of hL hp hg hR (hS K) hle ((hSB K').trans (Gal_anti h1)) hnS
        (hri ▸ hd)⟩ hP)
  have e : IntermediateField.fixedField (Gal E) = E := InfiniteGalois.fixedField_fixingSubgroup _
  have main' : FieldTower₃ (IntermediateField.fixedField (S ⊤)) (Lp ⊔ L) := main
  rwa [htop, e] at main'
end
end DworkFamily.BrauerDescentConjugateFields

namespace DworkFamily
open PolarisedDeformation BrauerDescentConjugateFields

theorem nilpotentDescent_of_towerDescent (dt : TowerDescent₂) : NilpotentDescent := by
  intro l n _ L Lp E _ _ _ ι r D π' ho h1 hL hp hg hR hrep polarization_condition hirr hu hD hT _ hLE hEL ⟨hn, hnil⟩ hA
  have hGE : Gal E ≤ Gal L := Gal_anti hLE
  have hk : Gal (kp E) ≤ Gal (kp L) := Gal_anti (inf_le_inf_right _ hLE)
  refine dt l n E (Lp ⊔ L) ι r D π' ho h1 (tower_of_isNilpotent hL hp hg hR hLE hEL hn hnil) ?_ ?_ hirr ?_ ?_ hT hA
  · exact ⟨fun a ha b hb => hrep.1 a (hGE ha) b (hGE hb), hrep.2.mono hGE⟩
  · exact fun s hs hsE g hg' => polarization_condition s (hk hs) (fun e => hsE (key hL hp hg hLE hEL hs e)) g (hGE hg')
  · exact fun P hP => (hu P hP).imp (spl_mid hL hp hg hLE hEL)
      fun ⟨a, b⟩ => ⟨a, fun g hg' => b g ⟨hg'.1, hGE hg'.2⟩⟩
  · exact ⟨hD.max, fun P hP => spl_mid hL hp hg hLE hEL (hD.spl P hP), hD.ne, hD.fin,
      fun P hP g hg' => hD.inv P hP g (hk hg')⟩

end DworkFamily

end
end
