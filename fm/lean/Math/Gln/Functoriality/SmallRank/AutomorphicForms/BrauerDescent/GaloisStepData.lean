import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.RepresentationTheory.BrauerInduction.NilpotentSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

structure Hy (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
    (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)) : Prop where
  odd : Odd n
  one : 1 < n
  fd : Fd L
  tr : TR Lp
  gal : GalOver (kp L) Lp
  ram : RamSpl L Lp
  rep : IsRep (Gal L) r
  pol : Pol (kp L) L (eps l) (gen r)
  irr : Irr (Gal (Lp ⊔ L)) (gen r)
  unr : UnramifiedAtNonsplitPlaces L l r
  dv : IsSplitPlaceSetAwayFromEll l L D
  two : Two D ∅
  spl : ∀ P ∈ D, loc (kp L) P ≤ Gal Lp
  au : AutOver l n (Lp ⊔ L) ι r D π'

structure Br (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
    (D : Set (Ideal Zb)) where
  pos : 0 < n
  Γ : Type
  [gr : Group Γ]
  [fin : Finite Γ]
  q : Gal L →* Γ
  sur : Function.Surjective q
  ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)
  I : Type
  [ft : Fintype I]
  m : I → ℤ
  H : I → Subgroup Γ
  χ : ∀ i, H i →* ℂˣ
  nil : ∀ i, Group.IsNilpotent (H i)
  bra : ∀ g, ∑ i, (m i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = 1
  E : I → Fld
  [nf : ∀ i, NumberField (E i)]
  le : ∀ i, L ≤ E i
  sub : ∀ i (g : Gal L), (g : G) ∈ Gal (E i) ↔ q g ∈ H i
  f : ∀ i, Cusp (E i) (Fin n)
  au : ∀ i, AutOver l n (E i) ι r D (f i)
  c : ∀ i, Gal (E i) →* ℂˣ
  cc : ∀ i (g : Gal (E i)) (g' : Gal L) (x : H i), (g : G) = g' → q g' = x → c i g = χ i x
  η : ∀ i, Hecke (E i)
  art : ∀ i, AutomorphicRepresentationsGL.IsArt (c i) (η i)
  A : I → Isob L
  un : ∀ i, AutomorphicTensorProduct.Unit (A i)
  wai : ∀ i, IsWeakAutomorphicInduction (le i) {cf ((f i).tw (η i)) pos} (A i)
attribute [instance] Br.gr Br.fin Br.ft Br.nf

section
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
  {D : Set (Ideal Zb)}
def Br.X (b : Br l n L Lp ι r D) : Isob L := ∑ i, (b.m i).toNat • b.A i
def Br.Y (b : Br l n L Lp ι r D) : Isob L := ∑ i, (-b.m i).toNat • b.A i
def Br.ip (b : Br l n L Lp ι r D) (i j : b.I) : ℂ :=
  (Nat.card b.Γ : ℂ)⁻¹ * ∑ᶠ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹
end

def Pair : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Hy l n L Lp ι r D π' → ∀ (b : Br l n L Lp ι r D) (i j : b.I), (ipI (b.A i) (b.A j) : ℂ) = b.ip i j

def SuP : Prop := ∀ (l n : ℕ) [Fact l.Prime] (L Lp : Fld) [NumberField L] [NumberField (Lp ⊔ L : Fld)]
  (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) (D : Set (Ideal Zb)) (π' : Cusp (Lp ⊔ L : Fld) (Fin n)),
  Hy l n L Lp ι r D π' → ∀ (b : Br l n L Lp ι r D) (π : Cusp L (Fin n)), IsUnitaryConjSelfDual π → IsAttachedIntegerExponent π ι (hf n) r →
    b.X = b.Y + {cf π b.pos} → ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram L P r → Sph π P

def SplitInductionSupercuspidal : Prop := ∀ (L E : Fld) [NumberField L] [NumberField E] [IsCMField L] [IsCMField E] (h : L ≤ E)
  (b : CF E) (A : Isob L) (P : Ideal Zb), P.IsMaximal → b.f.Unitary → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h {b} A →
  (∀ g ∈ Gal L, loc L (g • P) ≤ Gal E ∧ IsSupercuspidalAt₂ b.f (g • P)) → ∀ a ∈ A, a.rk = b.rk → IsSupercuspidalAt₂ a.f P

def FiniteLevelCharacterTwist : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (π : Cusp K (Fin n)) (c : Gal K →* ℂˣ)
  (η : Hecke K), 0 < n → π.Unitary → SolubleTowers.HasFiniteLevel₅ c → AutomorphicRepresentationsGL.IsArt c η →
  (π.tw η).Unitary ∧ (∀ φ, (π.tw η).inf φ = π.inf φ) ∧ ∀ P : Ideal Zb, IsSupercuspidalAt₂ π P → IsSupercuspidalAt₂ (π.tw η) P

def MtI : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K) (θ : G → ℂ),
  (∀ u ∈ Gal K, ∀ g, restrictConjCharacter (Gal K) 1 θ (u⁻¹ * g * u) = restrictConjCharacter (Gal K) 1 θ g) → SolubleTowers.MatchesAlmostEverywhere₂ A' θ → AutomorphicTensorProduct.Unit A → IsWeakAutomorphicInduction h A' A →
  SolubleTowers.MatchesAlmostEverywhere₂ A (induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ))
end DworkFamily.BrauerGaloisStep
end
end
section

open NumberField Filter
open scoped Classical Pointwise

noncomputable section
namespace DworkFamily.BrauerSubgroupMaps
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def cH (η : Hecke K) : GA K (Fin n) →* ℂˣ where
  toFun g := η.χ (adelicDet g)
  map_one' := by
    have : adelicDet (1 : GA K (Fin n)) = 1 := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext w; exact map_one _
      · funext w; exact map_one _
      · exact map_one _
    rw [this, map_one]
  map_mul' a b := by
    have : adelicDet (a * b) = adelicDet a * adelicDet b := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · funext w; exact map_mul _ _ _
      · funext w; exact map_mul _ _ _
      · exact map_mul _ _ _
    rw [this, map_mul]

theorem maps_mul {j : GL (Fin n) ℂ →* GA K (Fin n)} {P : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (GA K (Fin n) → ℂ)} {c : GA K (Fin n) →* ℂˣ} (hc : ∀ g, c (j g) = 1)
    (h : Maps j P V) : Maps j P (V.map (mulFn fun g => (c g : ℂ))) := by
  obtain ⟨T, hT, f, hf, ne⟩ := h
  refine ⟨(mulFn fun g => (c g : ℂ)) ∘ₗ T, fun f hf => ?_, f, hf, ?_⟩
  · obtain ⟨a, b, d⟩ := hT f hf
    refine ⟨Submodule.mem_map_of_mem a, fun k hk => ?_, fun X g => ?_⟩
    · funext x
      show (c x : ℂ) * T (SymplecticTransfer.rt k f) x = (c (x * j k) : ℂ) * T f (x * j k)
      rw [b k hk, map_mul, hc, mul_one]; rfl
    · have e : (fun t : ℝ => ((mulFn fun g => (c g : ℂ)) ∘ₗ T) f (g * j (matrixExpGL X t))) =
          fun t : ℝ => (c g : ℂ) * T f (g * j (matrixExpGL X t)) := by
        funext t
        show (c (g * j (matrixExpGL X t)) : ℂ) * _ = _
        rw [map_mul, hc, mul_one]
      rw [e]
      exact (d X g).const_mul _
  · intro e
    refine ne (funext fun x => ?_)
    have := congrFun e x
    exact (mul_eq_zero.1 this).resolve_left (Units.ne_zero _)

theorem map_map_inv (V : Submodule ℂ (GA K (Fin n) → ℂ)) (c : GA K (Fin n) →* ℂˣ) :
    (V.map (mulFn fun g => (c g : ℂ))).map (mulFn fun g => ((c⁻¹) g : ℂ)) = V := by
  rw [← Submodule.map_comp]
  have : (mulFn fun g => ((c⁻¹) g : ℂ)) ∘ₗ (mulFn fun g => (c g : ℂ)) = LinearMap.id := by
    ext f x
    show ((c⁻¹) x : ℂ) * ((c x : ℂ) * _) = _
    rw [← mul_assoc, ← Units.val_mul, MonoidHom.inv_apply, inv_mul_cancel]; simp
  rw [this, Submodule.map_id]

theorem maps_iff {j : GL (Fin n) ℂ →* GA K (Fin n)} {P : Submodule ℂ (GL (Fin n) ℂ → ℂ)}
    {V : Submodule ℂ (GA K (Fin n) → ℂ)} {c : GA K (Fin n) →* ℂˣ} (hc : ∀ g, c (j g) = 1) :
    Maps j P (V.map (mulFn fun g => (c g : ℂ))) ↔ Maps j P V :=
  ⟨fun h => by
    have := maps_mul (c := c⁻¹) (fun g => by rw [MonoidHom.inv_apply, hc, inv_one]) h
    rwa [map_map_inv] at this, maps_mul hc⟩

theorem fin_C (η : Hecke K) {m : ℕ} (hm : m ≠ 0) (hp : η.χ ^ m = 1) (w : CP K) (g : GL (Fin n) ℂ) :
    cH η (jC w g) = 1 := by
  let ι : ℂˣ →* IdeleGroup₃ K := (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => ℂˣ) w))
  have e : adelicDet (jC w g) = ι (Matrix.GeneralLinearGroup.det g) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext u
      show Matrix.GeneralLinearGroup.det (1 : GL (Fin n) ℝ) = 1
      exact map_one _
    · funext u
      by_cases h : u = w
      · subst h
        show Matrix.GeneralLinearGroup.det ((Pi.mulSingle u g : CP K → GL (Fin n) ℂ) u) =
          (Pi.mulSingle u (Matrix.GeneralLinearGroup.det g) : CP K → ℂˣ) u
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · show Matrix.GeneralLinearGroup.det ((Pi.mulSingle w g : CP K → GL (Fin n) ℂ) u) =
          (Pi.mulSingle w (Matrix.GeneralLinearGroup.det g) : CP K → ℂˣ) u
        rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
        exact map_one _
    · exact map_one _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) (Nat.pos_of_ne_zero hm)
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hy
    exact Units.ne_zero _ hy.symm
  have e2 : Matrix.GeneralLinearGroup.det g = (Units.mk0 y y0) ^ m := Units.ext (by simpa using hy.symm)
  show η.χ (adelicDet (jC w g)) = 1
  rw [e, e2, map_pow, map_pow]
  exact congrFun (congrArg DFunLike.coe hp) _

theorem orElse_cases {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp K ι)
    (V : Submodule ℂ (GA K ι → ℂ)) : π.orElse V = π ∨ (π.orElse V).1 = V := by
  by_cases h : IsCusp V
  · exact Or.inr (congrArg Subtype.val (dif_pos h))
  · exact Or.inl (dif_neg h)

theorem tw_cases (π : Cusp K (Fin n)) (η : Hecke K) :
    π.tw η = π ∨ (π.tw η).1 = π.1.map (mulFn fun g => (cH (n := n) η g : ℂ)) :=
  orElse_cases π _

theorem parC_tw (π : Cusp K (Fin n)) (η : Hecke K) (h : ∀ w g, cH (n := n) η (jC w g) = 1) (w : CP K) :
    (π.tw η).parC w = π.parC w := by
  rcases tw_cases π η with e | e
  · rw [e]
  · unfold Cusp.parC
    congr 1
    funext φ
    refine propext ?_
    unfold HasComplexParameter
    rw [e]
    exact exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => maps_iff (h w)

theorem inf_tw [IsTotallyComplex K] (π : Cusp K (Fin n)) (η : Hecke K) (h : ∀ w g, cH (n := n) η (jC w g) = 1)
    (τ : K →+* ℂ) : (π.tw η).inf τ = π.inf τ := by
  have hr : ¬ (InfinitePlace.mk τ).IsReal :=
    InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr, parC_tw π η h]

theorem supercuspidal_twist₂ {x : Pt} {a : Cl x} (χ : BaseChangeAndInduction.Chr x) (c : Continuous χ) (h : Cu a) : Cu (BaseChangeAndInduction.tw χ a) := by
  have ea : cl a.out.2 = a := by rw [LocalHarmonicAnalysis.LinkedSegments.cl_mk]; exact Quotient.out_eq a
  obtain ⟨m, σ, hσ, e⟩ := h
  have e' : cl σ = cl a.out.2 := e.trans ea.symm
  have hs : AutomorphicRepresentationsGL.SC a.out.2 := by
    obtain ⟨f, -⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 e'
    have c0 : Cu (cl a.out.2) := by rw [ea]; exact ⟨m, σ, hσ, e⟩
    refine ⟨?_, LocalHarmonicAnalysis.LinkedSegments.good_cl e' hσ.2.1, LocalHarmonicAnalysis.LinkedSegments.Cu.sc c0⟩
    have := Fintype.card_congr f
    simp only [Fintype.card_fin] at this
    exact this ▸ hσ.1
  exact ⟨_, _, AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist hs c, rfl⟩
end DworkFamily.BrauerSubgroupMaps
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def WeilCharacterOfCharacter : Prop := ∀ (x : Pt) (χ : Chr x), Continuous χ → LocalLanglandsCorrespondence.wc x (BaseChangeAndInduction.ch χ) = chQ x χ
def CuspidalSupportCharacterInjective : Prop := ∀ (x : Pt) (S T : Multiset (Cl x)), AllCuspidal S → AllCuspidal T →
  (S.map (LocalLanglandsCorrespondence.wc x)).sum = (T.map (LocalLanglandsCorrespondence.wc x)).sum → S = T

theorem q_tr (x : Pt) : x.q = (ptV x.k x.v).q :=
  (weil.phi x).2.2.2.trans (weil.phi (ptV x.k x.v)).2.2.2.symm
theorem nu_tr (x : Pt) (z : ℂ) : (nu x z : x.Kˣ →* ℂˣ) = (nu (ptV x.k x.v) z : (ptV x.k x.v).Kˣ →* ℂˣ) := by
  ext a
  simp only [nu, E.om, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  rw [q_tr x]
  rfl
theorem supp_tr (x : Pt) (a : Cl x) : @supp x a = @supp (ptV x.k x.v) a := rfl
theorem charClass_unramified_eq_at_place (x : Pt) (z : ℂ) : (BaseChangeAndInduction.ch (nu x z) : Cl x) = (BaseChangeAndInduction.ch (nu (ptV x.k x.v) z) : Cl (ptV x.k x.v)) := by
  unfold BaseChangeAndInduction.ch
  rw [nu_tr x z]
  rfl
theorem supp_at (x : Pt) {n : ℕ} (π : Cusp x.k (Fin n)) (Z : Multiset ℂ)
    (h : supp (localComponentClass π x.v) = Z.map (fun z => BaseChangeAndInduction.ch (nu (ptV x.k x.v) z))) :
    supp (cl (x := x) (π.loc x.v)) = Z.map (fun z => BaseChangeAndInduction.ch (nu x z)) := by
  rw [supp_tr]
  refine Eq.trans h ?_
  exact Multiset.map_congr rfl fun z _ => (charClass_unramified_eq_at_place x z).symm
theorem supp_back (x : Pt) {n : ℕ} (π : Cusp x.k (Fin n)) (Z : Multiset ℂ)
    (h : supp (cl (x := x) (π.loc x.v)) = Z.map (fun z => BaseChangeAndInduction.ch (nu x z))) :
    supp (localComponentClass π x.v) = Z.map (fun z => BaseChangeAndInduction.ch (nu (ptV x.k x.v) z)) := by
  refine Eq.trans ((supp_tr x _).symm.trans h) ?_
  exact Multiset.map_congr rfl fun z _ => charClass_unramified_eq_at_place x z
theorem weilCharacter_singleton_cuspForm (hs : SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS) (gl : BaseChangeAndInduction.Glob) (y : Pt) {n : ℕ} (f : Cusp y.k (Fin n)) (hn : 0 < n) :
    LocalLanglandsCorrespondence.wI y {cf f hn} = ((supp (cl (x := y) (f.loc y.v))).map (LocalLanglandsCorrespondence.wc y)).sum := by
  have G := gl y.k n f y.v hn
  have e : LocalLanglandsCorrespondence.parI y {cf f hn} = Cusp.par y f := Multiset.singleton_bind _ _
  unfold LocalLanglandsCorrespondence.wI
  rw [e]
  exact (hr hs y).1 n (f.loc y.v) (ψv y.v) hn G.2.2.1 G.1 G.2.1
theorem unramifiedChar_eq_cpow_deg (hR : T.Rec) (x : Pt) (z : ℂ) {g : G} (hg : g ∈ x.W) :
    chQ x (nu x z) g = (x.q : ℂ) ^ ((deg x.k x.P g : ℂ) * z) := by
  have e := congrFun (E.character_mul_normQuasicharacter (x := x) hR 1 z) g
  have e1 : (1 * E.om x z : x.Kˣ →* ℂˣ) = nu x z := MonoidHom.ext fun a => by simp [nu]
  rw [← e1]
  refine e.trans ?_
  simp [chQ, subgroupExtendByZero_of_mem₂ _ hg, nrm]
theorem sum_ap {α : Type*} (M : Multiset α) (F : α → G → ℂ) (g : G) :
    (M.map F).sum g = (M.map fun a => F a g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]
theorem character_unramified_support (hw : WeilCharacterOfCharacter) (hR : T.Rec) (x : Pt) (Z : Multiset ℂ) {g : G} (hg : g ∈ x.W) :
    ((Z.map fun z => BaseChangeAndInduction.ch (nu x z)).map (LocalLanglandsCorrespondence.wc x)).sum g = (Z.map fun z => (x.q : ℂ) ^ ((deg x.k x.P g : ℂ) * z)).sum := by
  rw [Multiset.map_map, sum_ap]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => by
    simp only [Function.comp_apply]
    rw [hw x _ (nu_cont z), unramifiedChar_eq_cpow_deg hR x z hg])
end DworkFamily.WeilCharacterSupport
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Matrix
variable {l n : ℕ} [Fact l.Prime]
theorem roots_pow (A : Mat n ℂ) (k : ℕ) : (A ^ k).charpoly.roots = A.charpoly.roots.map (· ^ k) := by
  rw [GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_polyOf_roots A) k, GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
theorem trace_zpow_eq_sum_charpoly_roots (B : GL (Fin n) ℂ) (m : ℤ) : ((B ^ m).val).trace = (B.val.charpoly.roots.map (· ^ m)).sum := by
  cases m with
  | ofNat k =>
    have := tr_pow B.val k
    simpa using this
  | negSucc k =>
    have e : (B ^ (Int.negSucc k)).val = (B⁻¹.val) ^ (k + 1) := by
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    have i : (B⁻¹.val).charpoly.roots = B.val.charpoly.roots.map (·⁻¹) := by
      rw [GaloisRepresentationBasics.charpoly_inv₂ (charpoly_eq_polyOf_roots B.val) (B := B⁻¹.val) (by simp), GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]
    rw [e, tr_pow, i, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => by
      simp [zpow_negSucc, inv_pow])
def mF (ι : Ql l ≃+* ℂ) (x : Pt) (r : Rep n (Ol l)) : GL (Fin n) ℂ :=
  Matrix.GeneralLinearGroup.map ι.toRingHom (gen r (Phi x.k x.P))
section
variable (x : Pt) {r : Rep n (Ol l)} (hh : IsHom (Gal x.k) r) (hU : Unram x.k x.P r)
include hh
def gH : Gal x.k →* GL (Fin n) (Ql l) :=
  MonoidHom.mk' (fun a => gen r a) fun a b => by
    have := hh a a.2 b b.2
    simp only [gen, Subgroup.coe_mul, this, map_mul]
end
theorem deg_z (x : Pt) {a : G} (ha : a ∈ x.W) (m : ℤ) : deg x.k x.P (a ^ m) = m * deg x.k x.P a := by
  let δ : x.W →* Multiplicative ℤ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (deg x.k x.P a)) fun a b => by
    rw [← ofAdd_add, ← weil.mul x a a.2 b b.2]; rfl
  have := map_zpow δ ⟨a, ha⟩ m
  have e : (δ ⟨a, ha⟩ ^ m) = Multiplicative.ofAdd (m * deg x.k x.P a) := by
    change (Multiplicative.ofAdd (deg x.k x.P a)) ^ m = _
    rw [← ofAdd_zsmul, smul_eq_mul]
  exact Multiplicative.ofAdd.injective (this.trans e)
theorem gen_W (x : Pt) {r : Rep n (Ol l)} (hh : IsHom (Gal x.k) r) (hU : Unram x.k x.P r) {g : G} (hg : g ∈ x.W) :
    gen r g = gen r (Phi x.k x.P) ^ (-deg x.k x.P g) := by
  have hp := weil.phi x
  have gal : ∀ {a : G}, a ∈ x.W → a ∈ Gal x.k := fun m => ((weil.le x).2 m).2
  set F := Phi x.k x.P with hF
  set d := deg x.k x.P g with hd
  have mF' : F ^ d ∈ x.W := zpow_mem hp.1 d
  have u0 : deg x.k x.P (F ^ d * g) = 0 := by
    rw [weil.mul x _ mF' _ hg, deg_z x hp.1, hp.2.1]; ring_nf; omega
  have uI : F ^ d * g ∈ LocalInertiaGroup x.k x.P := ((weil.ker x _ (mul_mem mF' hg)).1).1 u0
  have r1 : gen r (F ^ d * g) = 1 := by
    have := hU _ uI
    simp [gen, this]
  have := map_mul (gH x hh) ⟨F ^ d, gal mF'⟩ ⟨g, gal hg⟩
  have e1 : gH x hh ⟨F ^ d, gal mF'⟩ = (gH x hh ⟨F, gal hp.1⟩) ^ d := by
    rw [← map_zpow]; rfl
  have e2 : gH x hh (⟨F ^ d, gal mF'⟩ * ⟨g, gal hg⟩) = 1 := r1
  rw [e2, e1] at this
  have e3 : gH x hh ⟨g, gal hg⟩ = gen r g := rfl
  have e4 : gH x hh ⟨F, gal hp.1⟩ = gen r F := rfl
  rw [e3, e4] at this
  rw [_root_.zpow_neg]
  exact (eq_inv_of_mul_eq_one_right this.symm)
theorem tr_W (ι : Ql l ≃+* ℂ) (x : Pt) {r : Rep n (Ol l)} (hh : IsHom (Gal x.k) r) (hU : Unram x.k x.P r) {g : G} (hg : g ∈ x.W) :
    ι (gen r g).val.trace = ((mF ι x r).val.charpoly.roots.map (· ^ (-deg x.k x.P g))).sum := by
  rw [← trace_zpow_eq_sum_charpoly_roots, mF, ← map_zpow, ← gen_W x hh hU hg]
  exact (AddMonoidHom.map_trace ι.toRingHom.toAddMonoidHom _).trans rfl
end DworkFamily.WeilCharacterSupport
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open Matrix
variable {l n : ℕ} [Fact l.Prime]
theorem sum_eq (q : ℕ) (q0 : q ≠ 0) (e d : ℤ) (Z : Multiset ℂ) :
    (Z.map fun z => (q : ℂ) ^ ((d : ℂ) * z)).sum =
      (q : ℂ) ^ (e * d) * ((Z.map fun z => (q : ℂ) ^ e * (q : ℂ) ^ (-z)).map (· ^ (-d))).sum := by
  have c0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q0
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply]
  rw [mul_zpow, ← mul_assoc, ← _root_.zpow_mul, ← zpow_add₀ c0]
  have : e * d + e * -d = 0 := by ring
  rw [this, zpow_zero, one_mul, ← Complex.cpow_int_mul]
  congr 1
  push_cast
  ring
theorem charpoly_mF (ι : Ql l ≃+* ℂ) (x : Pt) (r : Rep n (Ol l)) :
    (mF ι x r).val.charpoly = (gen r (Phi x.k x.P)).val.charpoly.map ι.toRingHom := by
  rw [← Matrix.charpoly_map]
  rfl
theorem phi_frob (x : Pt) : IsFrob x.k x.P (Phi x.k x.P)⁻¹ := by
  have hp := weil.phi x
  have m : (Phi x.k x.P)⁻¹ ∈ x.W := inv_mem hp.1
  refine ((weil.ker x _ m).2).1 ?_
  have := deg_z x hp.1 (-1)
  rw [_root_.zpow_neg_one, hp.2.1] at this
  simpa using this
theorem roots_hp {E : Fld} [NumberField E] (ι : Ql l ≃+* ℂ) (P : Ideal Zb) (hP : P.IsMaximal) (f : Cusp E (Fin n))
    (e : ℤ) (r : Rep n (Ol l)) (fr : UnramifiedWithFrobeniusCharpoly ι E P r (hp f e P hP)) :
    (mF ι (pt E P hP) r).val.charpoly.roots =
      (AutomorphicTensorProduct.sat (f.loc (pt E P hP).v)).map fun α => ((GaloisComparison.qq E P : ℂ) ^ e * α) := by
  have c := fr.2 _ (phi_frob (pt E P hP))
  rw [inv_inv] at c
  have c' : (mF ι (pt E P hP) r).val.charpoly = hp f e P hP := (charpoly_mF ι _ r).trans c
  rw [c', hp]
  have : (AutomorphicTensorProduct.sat (f.loc (pt E P hP).v)).map (fun α => Polynomial.X - Polynomial.C ((GaloisComparison.qq E P : ℂ) ^ e * α)) =
      ((AutomorphicTensorProduct.sat (f.loc (pt E P hP).v)).map fun α => ((GaloisComparison.qq E P : ℂ) ^ e * α)).map fun a => Polynomial.X - Polynomial.C a := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]
theorem weilCharacter_spherical_eq_trace (hs : SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS) (gl : BaseChangeAndInduction.Glob) (hw : WeilCharacterOfCharacter) (hR : T.Rec) {E : Fld} [NumberField E]
    (ι : Ql l ≃+* ℂ) (P : Ideal Zb) (hP : P.IsMaximal) (f : Cusp E (Fin n)) (hn : 0 < n) (e : ℤ) (r : Rep n (Ol l))
    (sph : (f.loc (pt E P hP).v).Sph) (fr : UnramifiedWithFrobeniusCharpoly ι E P r (hp f e P hP)) (hh : IsHom (Gal E) r)
    {g : G} (hg : g ∈ (pt E P hP).W) :
    LocalLanglandsCorrespondence.wI (pt E P hP) {cf f hn} g =
      ((pt E P hP).q : ℂ) ^ (e * deg E P g) * ι (gen r g).val.trace := by
  have G' := gl E n f (pt E P hP).v hn
  obtain ⟨Z, a, b⟩ := (G'.2.2.2.2.2.2.2.2.2.1 sph).2
  have b' := supp_at (pt E P hP) f Z b
  have q1 := (weil.phi (pt E P hP)).2.2.1
  have q2 := (weil.phi (pt E P hP)).2.2.2
  have qc : (SymplecticTransfer.qv (pt E P hP).v : ℂ) = ((pt E P hP).q : ℂ) := by
    rw [q2, SymplecticTransfer.qv]; simp
  have e1 : LocalLanglandsCorrespondence.wI (pt E P hP) {cf f hn} g = ((supp (cl (x := pt E P hP) (f.loc (pt E P hP).v))).map (LocalLanglandsCorrespondence.wc _)).sum g :=
    congrFun (weilCharacter_singleton_cuspForm hs hr gl (pt E P hP) f hn) g
  refine (e1.trans ((congrArg (fun S => (S.map (LocalLanglandsCorrespondence.wc (pt E P hP))).sum g) b').trans (character_unramified_support hw hR _ Z hg))).trans ?_
  rw [tr_W ι (pt E P hP) hh fr.1 hg, roots_hp ι P hP f e r fr, a, Multiset.map_map]
  refine (sum_eq _ (by omega) e _ Z).trans ?_
  simp only [Multiset.map_map]
  refine congrArg _ (congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_))
  simp only [Function.comp_apply, qc]
  rfl
end DworkFamily.WeilCharacterSupport
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma le_of_Gal' {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := by
  have e : IntermediateField.fixedField (Gal k') = k' :=
    InfiniteGalois.fixedField_fixingSubgroup k'
  intro x hx
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => mem_Gal.1 (h hf) x hx
lemma gal_fix' {H : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (h : Gal N ≤ H) :
    Gal (IntermediateField.fixedField H) = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen N)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
lemma fd_le' {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective
theorem isNilpotent_zpowers {Γ : Type} [Group Γ] (x : Γ) : Group.IsNilpotent (Subgroup.zpowers x) := by
  letI : CommGroup (Subgroup.zpowers x) :=
    { (inferInstance : Group (Subgroup.zpowers x)) with
      mul_comm := fun a b => by
        obtain ⟨_, i, rfl⟩ := a
        obtain ⟨_, j, rfl⟩ := b
        exact Subtype.ext (zpow_mul_comm x i j) }
  exact CommGroup.isNilpotent
theorem exE (nd : NilpotentDescent) (h : BrauerGaloisStep.Hy l n L Lp ι r D π') {Γ : Type} [Group Γ] (q : Gal L →* Γ)
    (sur : Function.Surjective q) (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (g₀ : Gal L) :
    ∃ (E : Fld) (_ : NumberField E) (_ : L ≤ E) (_ : E ≤ Lp ⊔ L) (f : Cusp E (Fin n)),
      (g₀ : G) ∈ Gal E ∧ AutOver l n E ι r D f := by
  let H : Subgroup Γ := Subgroup.zpowers (q g₀)
  have nil : Group.IsNilpotent H := isNilpotent_zpowers _
  let Hh : Subgroup G := (H.comap q).map (Gal L).subtype
  have memH : ∀ g : Gal L, (g : G) ∈ Hh ↔ q g ∈ H := fun g => by
    change (g : G) ∈ (H.comap q).map (Gal L).subtype ↔ _
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = g := Subtype.ext e
      exact this ▸ hy
    · exact fun m => ⟨g, m, rfl⟩
  have hHL : Hh ≤ Gal L := fun g ⟨y, _, e⟩ => e ▸ y.2
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have hN : Gal (Lp ⊔ L : Fld) ≤ Hh := fun g hg => by
    have e : q ⟨g, hLL hg⟩ = 1 := (ker _).2 hg
    exact (memH ⟨g, hLL hg⟩).2 (e ▸ one_mem _)
  let E : Fld := IntermediateField.fixedField Hh
  have eE : Gal E = Hh := gal_fix' hN
  have le : L ≤ E := le_of_Gal' (by rw [eE]; exact hHL)
  have le2 : E ≤ Lp ⊔ L := le_of_Gal' (by rw [eE]; exact hN)
  have fE : FiniteDimensional ℚ E := fd_le' le2
  have nf : NumberField E := { to_finiteDimensional := fE }
  have sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H := fun g => by rw [eE]; exact memH g
  have hEL : Gal E ≤ Gal L := Gal_anti le
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨z, hz⟩ := sur x
    exact ⟨⟨z, (sub z).2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  have hK : (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · exact fun m => Subtype.ext ((ker _).2 m)
    · exact fun m => (ker ⟨g, hEL g.2⟩).1 (congrArg Subtype.val m)
  have cond : ∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
      Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) := by
    rw [hK]
    exact ⟨inferInstance, Group.nilpotent_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective⟩
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r D π' h.odd h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr h.dv h.two
    h.spl le le2 cond h.au
  exact ⟨E, nf, le, le2, f, (sub g₀).2 (Subgroup.mem_zpowers _), au⟩
theorem far_of (P P₁ P₂ : Ideal Zb) (hP : P.IsMaximal) (h : Far P₁ P₂) : Far P P₁ ∨ Far P P₂ := by
  by_contra c
  simp only [not_or, Far, not_forall] at c
  obtain ⟨⟨p, hp, m, m1⟩, p', hp', m', m2⟩ := c
  rw [not_not] at m1 m2
  have : p = p' := by
    by_contra ne
    have cp : IsCoprime (p : ℤ) (p' : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp').2 ne)
    obtain ⟨a, b, e⟩ := cp
    have e' := congrArg (Int.cast : ℤ → Zb) e
    push_cast at e'
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ P.add_mem (P.mul_mem_left _ m) (P.mul_mem_left _ m')))
  subst this
  exact h p hp m1 m2
theorem spherical_and_frobenius_polynomial (at' : K.At) (h : BrauerGaloisStep.Hy l n L Lp ι r D π') {E : Fld} [NumberField E] (le : L ≤ E) (le2 : E ≤ Lp ⊔ L)
    (f : Cusp E (Fin n)) (au : AutOver l n E ι r D f) (P : Ideal Zb) (hP : P.IsMaximal) (hD : P ∉ D) (hl : (l : Zb) ∉ P)
    (hU : Unram L P r) : Sph f P ∧ UnramifiedWithFrobeniusCharpoly ι E P r (hp f (hf n) P hP) := by
  have hn : 0 < n := by have := h.one; omega
  have hUE : Unram E P r := fun g hg => hU g ⟨hg.1, Gal_anti le hg.2⟩
  have s := au.su P hP hD hl hUE
  obtain ⟨P₁, m₁, P₂, m₂, fr, -, -⟩ := h.two
  have spl : ∀ Q ∈ D, Spl E Q := fun Q m g hg => by
    have g1 : g ∈ loc (kp L) Q := ⟨hg.1, Gal_anti (inf_le_inf_right _ le) hg.2⟩
    have a1 : g ∈ Gal Lp := h.spl Q m g1
    have a2 : g ∈ Gal L := h.dv.spl Q m g1
    have : g ∈ Gal (Lp ⊔ L : Fld) := by
      rw [Gal, IntermediateField.fixingSubgroup_sup]
      exact ⟨a1, a2⟩
    exact Gal_anti le2 this
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal E) (gen r) := fun V hV => by
    rcases h.irr V fun g hg v hv => hV g (Gal_anti le2 hg) v hv with rfl | rfl
    · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
    · exact ⟨⊥, fun g _ v hv => by
        rw [(Submodule.mem_bot _).1 hv]; simp, isCompl_top_bot⟩
  have cm := ((at' l n E ι f (hf n) r hn au.w0.1.1 au.att).2.2.2.2.2.2.2) P₁ au.rg (Or.inl au.w0.2) rfl (spl _ m₁)
    (au.sc _ m₁) (h.dv.ne _ m₁) ss
  have ot : HasOtherSupercuspidalPlace l f P := by
    rcases far_of P P₁ P₂ hP fr with c | c
    · exact ⟨P₁, spl _ m₁, au.sc _ m₁, h.dv.ne _ m₁, c⟩
    · exact ⟨P₂, spl _ m₂, au.sc _ m₂, h.dv.ne _ m₂, c⟩
  exact ⟨s, ((cm.2 P hP ot).1 hl).1 s⟩
end DworkFamily.WeilCharacterSupport
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.WeilCharacterSupport
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}
def zf (q : ℕ) (β : ℂ) : ℂ := -(Complex.log β / (Real.log q : ℂ))
theorem cpow_neg_exponent_eq {q : ℕ} (h1 : 1 < q) {β : ℂ} (b0 : β ≠ 0) : (q : ℂ) ^ (-zf q β) = β := by
  have c0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have l0 : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast h1)).ne'
  have l0' : (Real.log q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 l0
  rw [zf, neg_neg, Complex.cpow_def_of_ne_zero c0, ← Complex.natCast_log, mul_div_cancel₀ _ l0', Complex.exp_log b0]
theorem abs_re_exponent_lt_half {q : ℕ} (h1 : 1 < q) {β : ℂ} (b0 : β ≠ 0) (a : ‖β‖ ^ 2 < q) (b : ‖β⁻¹‖ ^ 2 < q) : |(zf q β).re| < 1 / 2 := by
  have lp : 0 < Real.log q := Real.log_pos (by exact_mod_cast h1)
  have n0 : 0 < ‖β‖ := norm_pos_iff.2 b0
  have e : (zf q β).re = -(Real.log ‖β‖ / Real.log q) := by
    rw [zf, Complex.neg_re, Complex.div_ofReal_re, Complex.log_re]
  have a1 : 2 * Real.log ‖β‖ < Real.log q := by
    have := Real.log_lt_log (by positivity) a
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have a2 : -(2 * Real.log ‖β‖) < Real.log q := by
    have := Real.log_lt_log (pow_pos (norm_pos_iff.2 (inv_ne_zero b0)) 2) b
    rwa [norm_inv, Real.log_pow, Real.log_inv, Nat.cast_ofNat, mul_neg] at this
  rw [e, abs_neg, abs_lt]
  constructor
  · rw [lt_div_iff₀ lp]; linarith
  · rw [div_lt_iff₀ lp]; linarith
theorem roots_ne (B : GL (Fin n) ℂ) {a : ℂ} (h : a ∈ B.val.charpoly.roots) : a ≠ 0 := by
  rintro rfl
  have d := Matrix.det_eq_prod_roots_charpoly B.val
  rw [Multiset.prod_eq_zero h] at d
  exact (Matrix.isUnits_det_units B).ne_zero d
theorem bd (ef : BaseChangeAndInduction.LocalExponentBounds) (at' : K.At) (h : BrauerGaloisStep.Hy l n L Lp ι r D π') (P : Ideal Zb) (hP : P.IsMaximal) (hD : P ∉ D)
    (hl : (l : Zb) ∉ P) (hU : Unram L P r) {a : ℂ} (ha : a ∈ (mF ι (pt L P hP) r).val.charpoly.roots) :
    ‖a * ((pt L P hP).q : ℂ) ^ (-hf n)‖ ^ 2 < (pt L P hP).q ∧ ‖(a * ((pt L P hP).q : ℂ) ^ (-hf n))⁻¹‖ ^ 2 < (pt L P hP).q := by
  have hn : 0 < n := by have := h.one; omega
  have hle : (pt L P hP).IsLocalExtension (pt (Lp ⊔ L : Fld) P hP) := ⟨le_sup_right, rfl⟩
  obtain ⟨hW, f, f0, hq, hd, -⟩ := weil.sub _ _ hle
  have hy := weil.phi (pt (Lp ⊔ L : Fld) P hP)
  have m : Phi (Lp ⊔ L : Fld) P ∈ (pt L P hP).W := by
    have : Phi (Lp ⊔ L : Fld) P ∈ (pt (Lp ⊔ L : Fld) P hP).W := hy.1
    rw [hW] at this
    exact this.1
  have gw := gen_W (pt L P hP) h.rep.1 hU m
  have dd : deg L P (Phi (Lp ⊔ L : Fld) P) = -f := by
    have := hd _ hy.1
    have e2 : deg (Lp ⊔ L : Fld) P (Phi (Lp ⊔ L : Fld) P) = -1 := hy.2.1
    have e3 : deg L P (Phi (Lp ⊔ L : Fld) P) = f * deg (Lp ⊔ L : Fld) P (Phi (Lp ⊔ L : Fld) P) := this
    rw [e3, e2]; ring
  have mf : mF ι (pt (Lp ⊔ L : Fld) P hP) r = mF ι (pt L P hP) r ^ f := by
    have g2 : gen r (Phi (Lp ⊔ L : Fld) P) = gen r (Phi L P) ^ f := by
      have : gen r (Phi (Lp ⊔ L : Fld) P) = gen r (Phi L P) ^ (-deg L P (Phi (Lp ⊔ L : Fld) P)) := gw
      rw [this, dd, neg_neg, zpow_natCast]
    show Matrix.GeneralLinearGroup.map ι.toRingHom (gen r (Phi (Lp ⊔ L : Fld) P)) = (Matrix.GeneralLinearGroup.map ι.toRingHom (gen r (Phi L P))) ^ f
    rw [g2, map_pow]
  obtain ⟨s, fr⟩ := spherical_and_frobenius_polynomial at' h le_sup_right le_rfl π' h.au P hP hD hl hU
  obtain ⟨_, s'⟩ := s
  have rt := roots_hp ι P hP π' (hf n) r fr
  rw [mf, Units.val_pow_eq_pow_val, roots_pow] at rt
  have am : a ^ f ∈ (AutomorphicTensorProduct.sat (π'.loc (pt (Lp ⊔ L : Fld) P hP).v)).map fun α => ((GaloisComparison.qq (Lp ⊔ L : Fld) P : ℂ) ^ (hf n) * α) := by
    rw [← rt]; exact Multiset.mem_map_of_mem _ ha
  obtain ⟨α, mα, eα⟩ := Multiset.mem_map.1 am
  have E := ((ef (Lp ⊔ L : Fld) n π' (pt (Lp ⊔ L : Fld) P hP).v hn h.au.w0.1.1).1 s').1 α mα
  have qv : SymplecticTransfer.qv (pt (Lp ⊔ L : Fld) P hP).v = ((pt L P hP).q : ℝ) ^ f := by
    have := hy.2.2.2
    rw [SymplecticTransfer.qv, ← this, hq]; push_cast; rfl
  rw [qv] at E
  set c : ℂ := ((pt L P hP).q : ℂ) with hc
  have c0 : c ≠ 0 := Nat.cast_ne_zero.2 (by have := (weil.phi (pt L P hP)).2.2.1; omega)
  have qq : (GaloisComparison.qq (Lp ⊔ L : Fld) P : ℂ) = c ^ f := by
    have : GaloisComparison.qq (Lp ⊔ L : Fld) P = (pt L P hP).q ^ f := hq
    rw [this]; push_cast; rfl
  have bf : (a * c ^ (-hf n)) ^ f = α := by
    rw [mul_pow, ← eα, qq, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_right_comm,
      ← zpow_add₀ c0]
    have : (f : ℤ) * hf n + -hf n * f = 0 := by ring
    rw [this, zpow_zero, one_mul]
  have q0 : (0 : ℝ) ≤ ((pt L P hP).q : ℝ) := Nat.cast_nonneg _
  constructor
  · refine lt_of_pow_lt_pow_left₀ f q0 ?_
    rw [← pow_mul, mul_comm 2 f, pow_mul, ← norm_pow, bf]
    exact E.1
  · refine lt_of_pow_lt_pow_left₀ f q0 ?_
    rw [← pow_mul, mul_comm 2 f, pow_mul, ← norm_pow, inv_pow, bf]
    exact E.2
end DworkFamily.WeilCharacterSupport
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction WeilCharacterSupport
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem suP (us : UnrSph) (x2 : TotallyRealFunctoriality.X2) (at' : K.At) (gl : BaseChangeAndInduction.Glob) (ef : BaseChangeAndInduction.LocalExponentBounds) (nd : NilpotentDescent) (hs : SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS)
    (hw : WeilCharacterOfCharacter) (hi : CuspidalSupportCharacterInjective) (hR : T.Rec) : SuP := by
  intro l n _ L Lp _ _ ι r D π' h b π cs att he P hP hD hl hU
  have hn := b.pos
  obtain ⟨un, cmL, -⟩ := cs
  have key : ∀ g ∈ (pt L P hP).W, LocalLanglandsCorrespondence.wI (pt L P hP) {cf π hn} g =
      ((pt L P hP).q : ℂ) ^ (hf n * deg L P g) * ι (gen r g).val.trace := fun g hg => by
    have gL : g ∈ Gal L := ((weil.le (pt L P hP)).2 hg).2
    obtain ⟨E, nf, le, le2, f, gE, au⟩ := exE nd h b.q b.sur b.ker ⟨g, gL⟩
    obtain ⟨hle, hn', W⟩ : IsWeakBaseChangeOf π f := ((at' l n L ι π (hf n) r hn un att).1 E f le).2 au.att
    obtain ⟨cmE, -⟩ := au.w0.1.2
    have uπ : AutomorphicTensorProduct.Unit ({cf π hn'} : Isob L) := fun a m => by rw [Multiset.mem_singleton.1 m]; exact un
    have uf : AutomorphicTensorProduct.Unit ({cf f hn'} : Isob E) := fun a m => by rw [Multiset.mem_singleton.1 m]; exact au.w0.1.1
    have rs := ((x2 L E hle (.inr cmL) (.inr cmE) {cf π hn'} {cf f hn'} uπ uf).1 W) P hP
    have hxy : (pt L P hP).IsLocalExtension (pt E P hP) := ⟨hle, rfl⟩
    obtain ⟨hW, fd, f0, hq, hd, -⟩ := weil.sub _ _ hxy
    have gy : g ∈ (pt E P hP).W := by rw [hW]; exact ⟨hg, gE⟩
    have e1 : LocalLanglandsCorrespondence.wI (pt E P hP) {cf f hn'} g = LocalLanglandsCorrespondence.wI (pt L P hP) {cf π hn'} g := by
      rw [congrFun rs g]
      simp [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ gy]
    obtain ⟨s, fr⟩ := spherical_and_frobenius_polynomial at' h le le2 f au P hP hD hl hU
    obtain ⟨_, s'⟩ := s
    have e2 := weilCharacter_spherical_eq_trace hs hr gl hw hR ι P hP f hn' (hf n) r s' fr
      (fun a ha c hc => h.rep.1 a (Gal_anti le ha) c (Gal_anti le hc)) gy
    refine e1.symm.trans (e2.trans ?_)
    congr 1
    have d1 : deg L P g = fd * deg E P g := hd g gy
    have q1 : (((pt E P hP).q : ℕ) : ℂ) = ((pt L P hP).q : ℂ) ^ fd := by rw [hq]; push_cast; rfl
    rw [q1, d1, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    ring
  set x := pt L P hP with hx
  have q1 : 1 < x.q := (weil.phi x).2.2.1
  set c : ℂ := (x.q : ℂ) with hc
  have c0 : c ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set R := (mF ι x r).val.charpoly.roots with hRd
  let Zx : Multiset ℂ := R.map fun a => zf x.q (a * c ^ (-hf n))
  have ne : ∀ a ∈ R, a * c ^ (-hf n) ≠ 0 := fun a m => mul_ne_zero (roots_ne _ m) (zpow_ne_zero _ c0)
  have hZ : (Zx.map fun z => c ^ hf n * c ^ (-z)) = R := by
    rw [Multiset.map_map]
    refine Eq.trans (Multiset.map_congr rfl fun a m => ?_) (Multiset.map_id R)
    simp only [Function.comp_apply, id]
    rw [cpow_neg_exponent_eq q1 (ne a m), mul_comm a, ← mul_assoc, ← zpow_add₀ c0]
    simp
  have wz : ∀ g ∈ x.W, ((Zx.map fun z => BaseChangeAndInduction.ch (nu x z)).map (LocalLanglandsCorrespondence.wc x)).sum g =
      c ^ (hf n * deg L P g) * ι (gen r g).val.trace := fun g hg => by
    rw [character_unramified_support hw hR x Zx hg, sum_eq x.q (by omega) (hf n) _ Zx, hZ, tr_W ι x h.rep.1 hU hg]
    rfl
  have eq : LocalLanglandsCorrespondence.wI x {cf π hn} = ((Zx.map fun z => BaseChangeAndInduction.ch (nu x z)).map (LocalLanglandsCorrespondence.wc x)).sum := by
    funext g
    by_cases hg : g ∈ x.W
    · exact (key g hg).trans (wz g hg).symm
    · have a1 : LocalLanglandsCorrespondence.wI x {cf π hn} g = 0 := by
        obtain ⟨ρ, -, e⟩ := ((hr hs x).2 (LocalLanglandsCorrespondence.parI x {cf π hn}) 0).2.2.2
        have := congrFun e g
        simpa [LocalLanglandsCorrespondence.wI, WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg] using this
      have a2 : ((Zx.map fun z => BaseChangeAndInduction.ch (nu x z)).map (LocalLanglandsCorrespondence.wc x)).sum g = 0 := by
        rw [Multiset.map_map, sum_ap]
        refine Multiset.sum_eq_zero fun t m => ?_
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
        simp only [Function.comp_apply]
        rw [hw x _ (nu_cont z)]
        simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
      rw [a1, a2]
  have G' := gl L n π x.v hn
  have dmn : 0 < dm (cl (x := x) (π.loc x.v)) := by
    have : dm (cl (x := x) (π.loc x.v)) = n := G'.2.2.2.1
    omega
  have sp : supp (cl (x := x) (π.loc x.v)) = Zx.map fun z => BaseChangeAndInduction.ch (nu x z) :=
    hi x _ _ (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp dmn) (fun a m => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      exact cuspidal_charClass (nu_cont z)) ((weilCharacter_singleton_cuspForm hs hr gl x π hn).symm.trans eq)
  have bdz : ∀ z ∈ Zx, |z.re| < 1 / 2 := fun z m => by
    obtain ⟨a, ma, rfl⟩ := Multiset.mem_map.1 m
    have B := bd ef at' h P hP hD hl hU ma
    exact abs_re_exponent_lt_half q1 (ne a ma) B.1 B.2
  exact ⟨hP, us L n π x.v Zx hn (supp_back x π Zx sp) bdz⟩
end DworkFamily.BrauerGaloisStep
end
end
