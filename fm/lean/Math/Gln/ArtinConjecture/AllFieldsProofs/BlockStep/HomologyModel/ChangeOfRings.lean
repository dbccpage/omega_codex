import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.ScalarExtension
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.FreeTorusInduction
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.InducedTestBaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {𝔯' : Rings p W} {k : Type} [Field k] (f' : 𝔯'.Λ →+* k) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

abbrev stageComplex₂ (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (i : StageIndex₂) : CyclicPatchedModules.Cx (𝔯.R i.1) :=
  (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)).obj (V₀ C 𝔯 𝔫 i)

abbrev stKatz (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (T : F.Lev) (la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1) (i : StageIndex₂) :
    stageComplex₂ C 𝔫 𝔯 δ i ⟶ stageComplex₂ C 𝔫 𝔯 δ i :=
  ((C.D.katz n C.S (C.D.kr C.th) T la i).nat _ _).app (V₀ C 𝔯 𝔫 i)

theorem isBaseChange_of_universal_of_basis {R R' M M' ι : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    {f : M →ₛₗ[φ] M'} (U : PatchedBaseChange.Univ f) (b : Module.Basis ι R M) : IsBC f := by
  let g : M →ₛₗ[φ] (ι →₀ R') :=
    { toFun := fun v => (b.repr v).mapRange φ φ.map_zero
      map_add' := fun v w => by ext k; simp
      map_smul' := fun r v => by ext k; simp }
  obtain ⟨g', hg⟩ := U.lift g
  let e : (ι →₀ R') →ₗ[R'] M' := Finsupp.linearCombination R' (fun k => f (b k))
  have h1 : g' ∘ₗ e = LinearMap.id := by
    refine Finsupp.lhom_ext' fun k => LinearMap.ext_ring ?_
    simp [e, hg, g]
  have h2 : ∀ v, e (g' v) = v := by
    refine U.ext (e ∘ₗ g') LinearMap.id fun v => ?_
    simp only [LinearMap.comp_apply, hg, LinearMap.id_apply]
    conv_rhs => rw [← b.linearCombination_repr v]
    simp only [e, g, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
    simp
  let E : M' ≃ₗ[R'] (ι →₀ R') := LinearEquiv.ofLinear g' e (by
      ext k : 2; exact congrArg (fun F => F (Finsupp.single k 1)) h1 |>.trans rfl) (LinearMap.ext h2)
  exact ⟨ι, b, Module.Basis.ofRepr E, fun k => by simp [E, e]⟩

theorem chg_on_lin {K R Wm : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup Wm] [Module R Wm] {N : ℕ} {X : Side p K}
    {S : Set (Pl K)} (π : Submodule R (GA K N → Wm)) (A : Set (Pos K)) (r : R) (T T' : Oper N R X S) :
    (r • T + T').on π A = r • T.on π A + T'.on π A := by
  unfold Oper.on
  split_ifs with h
  · rfl
  · simp

theorem chg_nat_app_lin {K H R : Type} [Field K] [NumberField K] [Group H] [TopologicalSpace H] [CommRing R] [Algebra ℤ_[p] R] {N : ℕ} {X : Side p K} {S : Set (Pl K)}
    (𝔅 : Set (GA K N × H × R)) (A : Set (Pos K)) (V : Rep.{0} R H) (r : R) (T T' : Oper N R X S) :
    ((r • T + T').nat 𝔅 A).app V = r • (T.nat 𝔅 A).app V + (T'.nat 𝔅 A).app V :=
  chg_on_lin (indSub 𝔅 V) A r T T'

theorem isBaseChange_of_universal_of_free {R R' M M' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    {f : M →ₛₗ[φ] M'} (U : PatchedBaseChange.Univ f) (fr : Module.Free R M) : IsBC f :=
  isBaseChange_of_universal_of_basis U (Module.Free.chooseBasis R M)

theorem chrs_eq_unitsMap_comp {𝔯 : Rings p W} (φ : 𝔯'.Hom 𝔯) {y : Datum n (StageRingProduct 𝔯'.R) C.S} (i : StageIndex₂)
    (hi : ∀ k, C.D.IsChr ((y.at_ i).δ k) i.2 (C.D.stageCharacter₂ y i k)) :
    C.D.stageCharacter₂ (⟨(y.map φ.sq).δ, 0, 0⟩ : Datum n (StageRingProduct 𝔯.R) C.S) i =
      fun k => (Units.map (φ.φ i).toRingHom.toMonoidHom).comp (C.D.stageCharacter₂ (⟨y.δ, 0, 0⟩ : Datum n (StageRingProduct 𝔯'.R) C.S) i k) := by
  funext k
  have h : C.D.IsChr ((y.at_ i).δ k) i.2 (C.D.stageCharacter₂ (⟨y.δ, 0, 0⟩ : Datum n (StageRingProduct 𝔯'.R) C.S) i k) := hi k
  rw [Num.stageCharacter₂, FixedFieldPlaces.chr_eq (χ := (Units.map (φ.φ i).toRingHom.toMonoidHom).comp (C.D.stageCharacter₂ (⟨y.δ, 0, 0⟩ : Datum n (StageRingProduct 𝔯'.R) C.S) i k))]
  exact ⟨fun a => congrArg (Units.map _) (h.at_ a),
    h.order.imp fun m e => MonoidHom.ext fun a => by simpa using congr(Units.map (φ.φ i).toRingHom.toMonoidHom ($e a)),
    fun a => congrArg (Units.map _) (h.wild a), fun v => congrArg (Units.map _) (h.ϖ v),
    fun v => congrArg (Units.map _) (h.τ v)⟩

omit [Fact p.Prime] in
theorem basicMap_mem {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {N M' : ℕ} {B : Blk N M' K} (𝔫 : NeatLevel p B)
    (S : Set (Pl K)) (ψ : R →+* R') (h : 𝔫.basic R S (Unit →₀ R)) :
    (Finsupp.mapRange ψ ψ.map_zero ∘ h.1 : GroupTimesTorus N M' K → Unit →₀ R') ∈
      indSub {b : GroupTimesTorus N M' K × Unit × R' | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} (Rep.trivial R' Unit (Unit →₀ R')) := by
  obtain ⟨a, s, C, k, e⟩ := h.2
  refine ⟨fun b m g => ?_, s.mono fun x hx g => by simp [hx g], C, k, fun g hg => ?_⟩
  · have := a (b.1, b.2.1, 1) ⟨m.1, rfl⟩ g
    change (1 : R) • h.1 (g * b.1) = h.1 g at this
    change b.2.2 • Finsupp.mapRange ψ ψ.map_zero (h.1 (g * b.1)) = Finsupp.mapRange ψ ψ.map_zero (h.1 g)
    rw [m.2, one_smul, ← this, one_smul]
  · have := e g fun b m => hg (b.1, b.2.1, 1) ⟨m.1, rfl⟩
    simp [this]

def basicMap {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {N M' : ℕ} {B : Blk N M' K} (𝔫 : NeatLevel p B)
    (S : Set (Pl K)) (ψ : R →+* R') : 𝔫.basic R S (Unit →₀ R) →ₛₗ[ψ] 𝔫.basic R' S (Unit →₀ R') where
  toFun h := ⟨_, basicMap_mem 𝔫 S ψ h⟩
  map_add' h h' := Subtype.ext (funext fun g => by ext; simp)
  map_smul' r h := Subtype.ext (funext fun g => by ext; simp)

omit [Fact p.Prime] in
theorem basicMap_apply {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {N M' : ℕ} {B : Blk N M' K} (𝔫 : NeatLevel p B)
    (S : Set (Pl K)) (ψ : R →+* R') (h : 𝔫.basic R S (Unit →₀ R)) (g : GroupTimesTorus N M' K) :
    (basicMap 𝔫 S ψ h).1 g = Finsupp.mapRange ψ ψ.map_zero (h.1 g) := rfl

omit [Fact p.Prime] in
theorem basicMap_eqv {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {N M' : ℕ} {B : Blk N M' K} (𝔫 : NeatLevel p B)
    (S : Set (Pl K)) (ψ : R →+* R') (x : GroupTimesTorus N M' K) (h : 𝔫.basic R S (Unit →₀ R)) :
    basicMap 𝔫 S ψ ((𝔫.basic R S (Unit →₀ R)).ρ x h) = (𝔫.basic R' S (Unit →₀ R')).ρ x (basicMap 𝔫 S ψ h) := rfl

omit [Fact p.Prime] in
theorem indMap_mem {G H R R' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [CommRing R] [CommRing R'] {ψ : R →+* R'}
    {V : Rep.{0} R H} {V' : Rep.{0} R' H} (w : V →ₛₗ[ψ] V') (eqv : ∀ x v, w (V.ρ x v) = V'.ρ x (w v)) (𝔅 : Set (G × H × R))
    (f : indSub 𝔅 V) : (w ∘ f.1 : G → V') ∈ indSub ((fun b => (b.1, b.2.1, ψ b.2.2)) '' 𝔅) V' := by
  obtain ⟨a, s, C, k, e⟩ := f.2
  refine ⟨?_, s.mono fun x hx g => by simp [hx g], C, k, fun g hg => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩ g
    simp only [Function.comp_apply]
    rw [← eqv, ← w.map_smulₛₗ, a b hb g]
  · have := e g fun b hb => hg _ ⟨b, hb, rfl⟩
    simp [this]

def indMapS {G H R R' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [CommRing R] [CommRing R'] {ψ : R →+* R'}
    {V : Rep.{0} R H} {V' : Rep.{0} R' H} (w : V →ₛₗ[ψ] V') (eqv : ∀ x v, w (V.ρ x v) = V'.ρ x (w v)) (𝔅 : Set (G × H × R)) :
    indSub 𝔅 V →ₛₗ[ψ] indSub ((fun b => (b.1, b.2.1, ψ b.2.2)) '' 𝔅) V' where
  toFun f := ⟨_, indMap_mem w eqv 𝔅 f⟩
  map_add' f f' := Subtype.ext (funext fun g => by simp)
  map_smul' r f := Subtype.ext (funext fun g => by simp)

theorem chg_off_tor {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {N M' : ℕ} (X : Side p K) (S : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M' K) (b : GA K N) : (part Sᶜ b, (1 : GroupTimesTorus N M' K), (1 : R)) ∈ torRel X S δ B id :=
  ⟨ExactFreeChains.off_par X δ B b, 1, ⟨by simp, by simp [part_part, Lc.part_empty, Matrix.one_apply, Blk.idx, Fin.val_inj], by simp, by simp [part_part, Lc.part_empty]⟩, rfl⟩

theorem isUnit_of_mem_torusRelation {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {N M' : ℕ} (X : Side p K) (S : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M' K) : ∀ b ∈ torRel X S δ B id, IsUnit b.2.2 :=
  fun _ ⟨⟨_, _, e⟩, _⟩ => ⟨_, e.symm⟩

theorem chg_free_basic {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [IsSt p R] (X : Side p K) (S : Set (Pl K))
    (lev : IsLev p S) {N M' : ℕ} {B : Blk N M' K} (hB : B.V ⊆ S) (𝔫 : NeatLevel p B) (δ : Fin N → (Af K)ˣ →* Rˣ)
    (at_ : ∀ k a, δ k (part S a) = δ k a) (ord : ∀ k, ∃ m, δ k ^ p ^ m = 1) :
    Module.Free R (indSub (torRel X S δ B id) (𝔫.basic R S (Unit →₀ R))) := by
  have st : IsSt p R := inferInstance
  have : Module.Free R (𝔫.basic R S (Unit →₀ R)) := FreeTor.free_basic S 𝔫 lev.finite (Unit →₀ R)
  exact FreeTor.tor_free X lev.finite st.nil (fun k => (ord k).elim fun _ h => FreeTor.delta_lc lev.finite h) hB
    (FreeTor.isSmooth_basicTest S 𝔫 _)

theorem chg_univ_basic {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
    [IsSt p R] [IsSt p R'] (X : Side p K) (S : Set (Pl K)) (lev : IsLev p S) {N M' : ℕ} {B : Blk N M' K} (hB : B.V ⊆ S) (𝔫 : NeatLevel p B)
    (ψ : R →+* R') (δ : Fin N → (Af K)ˣ →* Rˣ) (at_ : ∀ k a, δ k (part S a) = δ k a) (ord : ∀ k, ∃ m, δ k ^ p ^ m = 1) :
    PatchedBaseChange.Univ (indMapS (basicMap 𝔫 S ψ) (basicMap_eqv 𝔫 S ψ) (torRel X S δ B id)) :=
  univ_ind_basic X S lev hB 𝔫 ψ δ ord (basicMap 𝔫 S ψ) (fun _ _ => rfl) _ (fun _ _ => rfl)

theorem basicTest_induced_isBaseChange {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
    [IsSt p R] [IsSt p R'] (X : Side p K) (S : Set (Pl K)) (lev : IsLev p S) {N M' : ℕ} {B : Blk N M' K} (hB : B.V ⊆ S) (𝔫 : NeatLevel p B)
    (ψ : R →+* R') (δ : Fin N → (Af K)ˣ →* Rˣ) (at_ : ∀ k a, δ k (part S a) = δ k a) (ord : ∀ k, ∃ m, δ k ^ p ^ m = 1) :
    ∃ w : 𝔫.basic R S (Unit →₀ R) →ₛₗ[ψ] 𝔫.basic R' S (Unit →₀ R'),
      PatchedBaseChange.IsInducedBaseChange (torRel X S δ B id) (torRel X S (fun k => (Units.map ψ.toMonoidHom).comp (δ k)) B id) _ _ w := by
  have st : IsSt p R := inferInstance
  rw [PatchedFunctors.torRel_map X S ψ st.nil δ B (lev.1.subset hB) id]
  exact ⟨basicMap 𝔫 S ψ, indMapS (basicMap 𝔫 S ψ) (basicMap_eqv 𝔫 S ψ) _,
    isBaseChange_of_universal_of_free (chg_univ_basic X S lev hB 𝔫 ψ δ at_ ord) (chg_free_basic X S lev hB 𝔫 δ at_ ord), fun _ _ => rfl⟩

theorem chg_katz_push [NeZero n] {𝔯 : Rings p W} (φ : 𝔯'.Hom 𝔯) (T : F.Lev) (hT : IsDeepModulus C.S T) (la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯'.R i.1)
    (i : StageIndex₂) (h : IsClassFn (C.D.lev T i.2) (la i)) :
    (C.D.katz n C.S (C.D.kr C.th) T la i).push (φ.φ i).toRingHom (C.D.lev C.S i.2) =
      C.D.katz n C.S (C.D.kr C.th) T (fun i' => φ.φ i' ∘ la i') i := by
  have st := 𝔯'.st i.1
  have le : C.D.lev C.S i.2 ⊆ C.D.lev T i.2 := Num.lev_mono C.D C.S hT.le i.2
  have ker := StageRingComparison.isKernel (N := n) (B := 𝔯'.R i.1) (C.D.kr C.th i.2) st.nil
  have z := Side.isStdZ (C.D.isLev T i.2) st.nil ker h
  show (Oper.zeta _ _ _ (StageRingComparison.ker n (𝔯'.R i.1) (C.D.kr C.th i.2)) (la i)).push _ _ = Oper.zeta _ _ _ (StageRingComparison.ker n (𝔯.R i.1) (C.D.kr C.th i.2)) _
  rw [Oper.zeta_push z le _ subset_rfl]
  congr 1
  funext s U
  exact (φ.φ i).commutes _

theorem exists_baseChange_comm_push {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] [IsSt p R]
    (X : Side p K) (S : Set (Pl K)) {N M' : ℕ} (B : Blk N M' K) (V : Rep.{0} R (GroupTimesTorus N M' K)) (V' : Rep.{0} R' (GroupTimesTorus N M' K)) (ψ : R →+* R')
    (δ : Fin N → (Af K)ˣ →* Rˣ) (w : V →ₛₗ[ψ] V')
    (hw : PatchedBaseChange.IsInducedBaseChange (torRel X S δ B id) (torRel X S (fun k => (Units.map ψ.toMonoidHom).comp (δ k)) B id) V V' w)
    (δ' : Fin N → (Af K)ˣ →* R'ˣ) (e : δ' = fun k => (Units.map ψ.toMonoidHom).comp (δ k)) :
    ∃ β : ∀ j, ((lowChainFunctor X S B δ).obj V).X j →ₛₗ[ψ] ((lowChainFunctor X S B δ').obj V').X j, (∀ j, IsBC (β j)) ∧
      (∀ j j' v, β j' ((((lowChainFunctor X S B δ).obj V).d j j').hom v) = (((lowChainFunctor X S B δ').obj V').d j j').hom (β j v)) ∧
      ∀ (T : Oper N R X S) j v, β j ((((T.nat (torRel X S δ B id) ∅).app V).f j).hom v) =
        ((((T.push ψ S).nat (torRel X S δ' B id) ∅).app V').f j).hom (β j v) := by
  subst e
  obtain ⟨m, U, sq, -, -⟩ := hw.exists_chains X (A := ∅) (Or.inl rfl) (chg_off_tor X _ _ B) (chg_off_tor X _ _ B)
  exact ⟨m.f, fun j => isBaseChange_of_universal_of_free (U.univ j) (ExactFreeChains.free_chains X (A := ∅) (chg_off_tor X _ _ B) (isUnit_of_mem_torusRelation X _ _ B) hw.free j),
    fun j j' v => (m.d j j' v).symm, fun T j v => (sq T j v).symm⟩

theorem exists_baseChange_comm_katz [NeZero n] {y : Datum n (StageRingProduct 𝔯'.R) C.S} (ok : y.Ok) : ∃ G ∈ (StageUltrafilter₃ : Filter StageIndex₂), ∀ (𝔯 : Rings p W) (φ : 𝔯'.Hom 𝔯), ∀ i ∈ G,
    ∃ β : ∀ j, (stageComplex₂ C 𝔫 𝔯' y.δ i).X j →ₛₗ[(φ.φ i).toRingHom] (stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).X j,
      (∀ j, ArtinAllFields.EF.Sh.IsBC (β j)) ∧
      (∀ j j' v, β j' (((stageComplex₂ C 𝔫 𝔯' y.δ i).d j j').hom v) = ((stageComplex₂ C 𝔫 𝔯 (y.map φ.sq).δ i).d j j').hom (β j v)) ∧
      ∀ (T : F.Lev), IsDeepModulus C.S T → ∀ la : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯'.R i.1, IsClassFn (C.D.lev T i.2) (la i) → ∀ j v,
        β j (((stKatz C 𝔫 𝔯' y.δ T la i).f j).hom v) =
          ((stKatz C 𝔫 𝔯 (y.map φ.sq).δ T (fun i' => φ.φ i' ∘ la i') i).f j).hom (β j v) := by
  refine ⟨{i | ∀ k, C.D.IsChr ((y.at_ i).δ k) i.2 (C.D.stageCharacter₂ y i k)}, C.D.isChr ok, fun 𝔯 φ i hi => ?_⟩
  have st := 𝔯'.st i.1
  have lev := C.D.isLev C.S i.2
  obtain ⟨w, hw⟩ := basicTest_induced_isBaseChange C.D.X (C.D.lev C.S i.2) lev (𝔫.wild.trans lev.wild) 𝔫 (φ.φ i).toRingHom
    (C.D.stageCharacter₂ (⟨y.δ, 0, 0⟩ : Datum n (StageRingProduct 𝔯'.R) C.S) i) (fun k a => (hi k).at_ a) (fun k => (hi k).order)
  obtain ⟨β, bc, d, op⟩ := exists_baseChange_comm_push C.D.X (C.D.lev C.S i.2) B _ _ _ _ w hw _ (chrs_eq_unitsMap_comp C φ i hi)
  refine ⟨β, bc, d, fun T hT la hla j v => ?_⟩
  have := op (C.D.katz n C.S (C.D.kr C.th) T la i) j v
  rw [chg_katz_push C φ T hT la i hla] at this
  exact this

theorem stKatz_linear [NeZero n] (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (T : F.Lev) (hT : IsDeepModulus C.S T)
    (la la' : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1) (c : StageRingProduct 𝔯.R) (i : StageIndex₂) (h : IsClassFn (C.D.lev T i.2) (la i))
    (h' : IsClassFn (C.D.lev T i.2) (la' i)) :
    stKatz C 𝔫 𝔯 δ T (fun i' => c i' • la i' + la' i') i = c i • stKatz C 𝔫 𝔯 δ T la i + stKatz C 𝔫 𝔯 δ T la' i := by
  have st := 𝔯.st i.1
  have le : C.D.lev C.S i.2 ⊆ C.D.lev T i.2 := Num.lev_mono C.D C.S hT.le i.2
  have ker := StageRingComparison.isKernel (N := n) (B := 𝔯.R i.1) (C.D.kr C.th i.2) st.nil
  have z := Side.isStdZ (C.D.isLev T i.2) st.nil ker h
  have z' := Side.isStdZ (C.D.isLev T i.2) st.nil ker h'
  have e := Oper.zeta_linear z z' le (c i)
  unfold stKatz
  show ((Oper.zeta _ _ _ (StageRingComparison.ker n (𝔯.R i.1) (C.D.kr C.th i.2)) (c i • la i + la' i)).nat _ _).app _ = _
  rw [e]
  exact chg_nat_app_lin _ _ _ _ _ _

end ArtinAllFieldsProofs.StageRingChange
