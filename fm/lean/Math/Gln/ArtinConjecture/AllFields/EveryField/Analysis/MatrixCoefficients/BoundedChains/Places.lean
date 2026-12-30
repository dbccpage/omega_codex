import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.InducedModule
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Retraction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.CompactInduction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Dual
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.WildIdeles
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Core
open ArtinSoluble.L (HasQuad)
open CategoryTheory MonoidalCategory Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Filter Topology
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At)
variable {p N n h : ℕ} [Fact p.Prime] [NeZero N]

section
variable {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {V : An.Places p K} {u : V.ι}

theorem set_wild : V.set ⊆ wild p K := Set.range_subset_iff.2 fun u => (BlockExistence.isCpl V u).wild p

theorem J_le : V.J N ≤ cong 1 K N := by
  suffices ∀ g : V.J N, ∀ i j, g.1.val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K from fun g m => mem_cong_one.2 ⟨this ⟨g, m⟩, this ⟨g, m⟩⁻¹⟩
  refine fun g i j => fun v => show ArtinSoluble.Z.K.Ad.val v (g.1.val i j) ≤ 1 from ?_
  by_cases m : v ∈ V.set
  · obtain ⟨u, rfl⟩ := m
    have := (BlockExistence.isCpl V u).le_iff p (g.1.val i j) 1
    rw [map_one, map_one, norm_one] at this
    exact this.1 ((mem_iwahori_iff₆.1 (V.loc_J g u)).1.1 i j)
  · have : evG v g.1 = 1 := by rw [← V.part_J g, evalGL_part, if_neg m]
    change Valued.v ((evG v g.1).val i j) ≤ 1
    rw [this, Units.val_one, Matrix.one_apply]; split_ifs <;> simp

set_option maxHeartbeats 1600000 in
theorem exists_par {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (good : V.Good M) {o} (L : At N (GL (Fin N) (V.𝒦 u)) {V.pl u}) (hL : ∀ a, idOrInverseTranspose o (L.loc a) = V.loc u a)
    (fin : (wild p K).Finite) (nil : IsNilpotent (p : R)) {δ : Fin N → (Af K)ˣ →* Rˣ} (sm : ∀ i, IsLocallyConstant (δ i ∘ part (wild p K))) :
    ∃ (I : EF.Op.TestVectors₂.Ind R L ((iwahoriSubgroup₈ _ N).comap (idOrInverseTranspose o)) (hkA (M u) o 1)) (e : I.V ≅ (par X (wild p K) δ ⟨V.set, fun _ => 0, by simp⟩).obj (V.ind M)), ∀ y ∈ mon _ N,
      IsHeckeEndomorphism (hkA (M u) o y) (ofIso I e) ((par X (wild p K) δ _).map (V.hecke M u (.T y))) ∧ (Function.support fun q : _ ⧸ (iwahoriSubgroup₈ _ N).comap (idOrInverseTranspose o) => hkA (M u) o y q.out).Finite := by
  obtain ⟨I, e, k⟩ := exists_ind good rfl L hL
  have at_ : Sh.IsAt V.set (V.ind M) := ⟨isSmoothRep_ind _ _, fun g => LinearMap.ext fun f => Subtype.ext <| funext fun a => by
    simpa [mul_assoc] using f.2.1 ((g⁻¹ * a)⁻¹ * ((part V.set g)⁻¹ * a), 1, 1) ⟨by simp [part_part], rfl⟩ (g⁻¹ * a)⟩
  obtain ⟨ε, hε⟩ := par_whole X fin nil sm (B := ⟨V.set, fun _ => 0, by simp⟩) set_wild at_
  have m := isMod_ps X (δ := δ) (fin.diff (t := V.set)) nil fun i => by
    convert (sm i).comp_continuous (continuous_part V.setᶜ) using 1
    exact funext fun a => congrArg (δ i) (by rw [part_part]; rfl)
  refine ⟨tensor (ofIso I e) m.smooth (triv m (Set.disjoint_singleton_right.2 fun h => h.2 ⟨u, rfl⟩)), ε, fun y my =>
    ⟨(((k y my).1.ofIso I e (T' := V.hecke M u (.T y)) (by simp)).tensor _ (k y my).2 _ _).ofIso _ ε ?_, (k y my).2⟩⟩
  generalize V.hecke M u (.T y) = T
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun v g => Subtype.ext (funext fun a =>
    (hε (T.hom v) g a).trans (.trans ?_ (congrArg T.hom (hε v g a)).symm))))
  rw [map_smul]; exact congrArg _ (Rep.hom_comm_apply T _ _).symm

include X in
theorem heckeAction_eq_eps_pow_smul [HasQuad (V.𝒦 u)] {B : Type} [Ring B] [Algebra (NormalClosureIntegers (V.𝒦 u))[X] B] (nil : IsNilpotent (p : R)) {M : LocalMonoidModule N R (V.𝒦 u)} {β : B →+* Module.End R M.M} {j w ρ} {k : ℤ}
    (hβ : (∀ Q : (NormalClosureIntegers (V.𝒦 u))[X], β (algebraMap _ B Q) = Q.eval₂ j (w : R) • 1) ∧ ∀ x ∈ mon _ N, M.A x = j (normUnitPart (x.val.det ^ k)) • β ((ρ : GL (Fin N) (V.𝒦 u) → B) x))
    {L : At N (GL (Fin N) (V.𝒦 u)) {V.pl u}} (hL : L.loc = V.loc u) (P : An.Par N) {e : ℕ} (he : cond P.o k (-k) = e + P.k) {y} (my : y ∈ mon (V.𝒦 u) N) (g) :
    hkA M P.o y g = (eps p .univ R (L.inc g).det).val ^ e • β (P.hk ρ y g) := by
  have := ArtinSoluble.PComplete.of_isNilpotent nil
  have pt : part {V.pl u} (L.inc g).det = (L.inc g).det := by rw [← det_part, L.part_inc]
  have dt : V.π u (L.inc g).det.val = g.val.det := ((V.π u).map_det _).trans (congrArg (·.val.det) (hL ▸ L.loc_inc g))
  have a (k) := (BlockExistence.isCpl V u).eps_eq' X pt k
  have b := cyc_eps (BlockExistence.isCpl V u) X pt P.k
  rw [dt] at a b
  have c (k : ℤ) : j (normUnitPart (g.val.det ^ k)) = (eps p .univ R (L.inc g).det ^ k).val := by rw [BlockExistence.map_normUnitPart j (a k), ← map_zpow, ← map_zpow (eps p .univ R)]; rfl
  have d : algebraMap _ (NormalClosureIntegers (V.𝒦 u)) (cycPow P.k g.val.det) = normUnitPart (g.val.det ^ P.k) := Subtype.ext (by rw [coe_normUnitPart, a, cycPow, b]; rfl)
  have o : (idOrInverseTranspose P.o g).val.det ^ k = g.val.det ^ cond P.o k (-k) := by
    cases P.o
    exacts [by simp [idOrInverseTranspose], rfl]
  rw [hkA, An.Par.hk]
  split_ifs with m
  swap; · simp
  obtain ⟨s, ms, t, mt, q⟩ := m
  rw [hβ.2 _ (q ▸ mul_mem (mul_mem (iwahori_le_monoid (K := V.𝒦 u) (N := N) ms) my) (iwahori_le_monoid (K := V.𝒦 u) (N := N) mt)), o, c, map_mul, integersToAlgebraHom, RingHom.comp_apply, hβ.1,
    RingHom.comp_apply, Polynomial.eval₂_C, d, c, smul_one_mul, smul_smul, he, zpow_add, zpow_natCast]; rfl
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {V : An.Places p D.K} {y : Datum (n + 1) (StageRingProduct R) S} {x : StageRingProduct R →+* A} {M : Find.LocalModuleFamily (n + 1) R V} {u : V.ι} (odd : p ≠ 2) (ok : y.Ok) (ae : FactorsThroughGerm x) (good : ∀ i, V.Good (M i))
  (nil : ∀ j, (p : R j) ^ h = 0) (ord : ∀ l a, y.δ l a ^ p ^ h = 1) (lv : ∀ i u, ∀ g ∈ An.lev _ (n + 1) h, (M i u).A g = 1)
  {d : ℤ} (v : ((Find.cx V y x).obj (Find.ind M)).homology d) (φ : ((Find.cx V y x).obj (Find.ind M)).homology d →ₗ[A] A)

theorem IsVal.cast {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] {X : Side p K} {𝔲 : Set (Pl K)} {L : At N G 𝔲} {B : StageIndex₂ → Type} [∀ i, Ring (B i)]
    [∀ i : StageIndex₂, Algebra (R i.1) (B i)] {J S c} {σ σ' : ∀ i, G → B i} {θ eig Val} (v : IsVal (X := X) (S := S) (L := L) (J := J) (σ := σ) c x θ eig Val) (e : σ = σ') :
    ∃ Val, IsVal (X := X) (S := S) (L := L) (J := J) (σ := σ') c x θ eig Val := by subst e; exact ⟨_, v⟩

theorem exists_heq_isHk_ofIso {K G B : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {𝔲 : Set (Pl K)} {L : At N G 𝔲} [Ring B] [Algebra A B] {J}
    {σ H : G → B} {I : EF.Op.TestVectors₂.Ind A L J σ} {W} {e : I.V ≅ W} {T : W ⟶ W} {f : Prop} {P : (W ⟶ W) → Prop} (h : IsHeckeEndomorphism H (ofIso I e) T ∧ f) (k : P T) :
    ∃ (T : (ofIso I e).V ⟶ (ofIso I e).V) (T' : W ⟶ W), HEq T T' ∧ (IsHeckeEndomorphism H (ofIso I e) T ∧ f) ∧ P T' := ⟨T, T, .rfl, h, k⟩

variable (y) in
theorem exists_one (B : Sh.Blk (n + 1) (n + 1) D.K) (π : ∀ i : StageIndex₂, Rep.{0} (R i.1) (GA D.K (n + 1))) (i : StageIndex₂) :
    ∃ η : one.obj ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj (π i)) ≅ (D.blkWild y B).obj (fun i => one.obj (π i)) i, ∀ T : ∀ i, π i ⟶ π i,
      one.map ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map (T i)) ≫ η.hom =
        η.hom ≫ (D.blkWild y B).map (X := fun i => one.obj (π i)) (Y := fun i => one.obj (π i)) (fun i => one.map (T i)) i :=
  let s := HomologicalComplex.singleMapHomologicalComplex (par D.X (wild p D.K) (D.stageCharacter₂ y i) B) (.up ℤ) 0
  ⟨s.symm.app (π i), fun T => s.inv.naturality (T i)⟩

variable (u) in
def IsEig (g : GL (Fin (n + 1)) (V.𝒦 u)) (m : ℕ) (b : A) : Prop :=
  g ∈ mon _ (n + 1) ∧ ∀ h, m * φ (Find.onInd y x M d (fun i => V.hecke (M i) u (.T g)) h) = b * φ h

def inductionMatrixCoefficient (T : D.Ops (n + 1) S R) : A := φ (Find.hmap ((Find.op V y x T).app (Find.ind M)) d v)

include odd ok ae good nil ord lv

set_option maxHeartbeats 800000 in
theorem val_ind {o} (L : At (n + 1) (GL (Fin (n + 1)) (V.𝒦 u)) {V.pl u}) (hL : ∀ a, idOrInverseTranspose o (L.loc a) = V.loc u a) : ∃ c ≠ 0, ∀ c', c ∣ c' → ∃ Val,
    IsVal (X := D.X) (S := D.lev S) (L := L) (J := (iwahoriSubgroup₈ _ (n + 1)).comap (idOrInverseTranspose o)) (σ := fun i => hkA (M i u) o 1) c' x (inductionMatrixCoefficient v φ)
      (fun H m b => ∃ g, IsEig u φ g m b ∧ H = fun i => hkA (M i u) o g) Val := by
  have fin := (D.isLev S 0).finite.subset (D.isLev S 0).wild
  have ord (i l a) : D.stageCharacter₂ y i l (part (wild p D.K) a) ^ p ^ h = 1 := by rw [D.stageCharacter_part_wild ok]; exact Units.ext congr($(ord l (D.toH S a)).val i)
  obtain ⟨c, ne, ret⟩ := exists_hasRet D.X (B := Find.blk (n + 1) V) fin set_wild (J_le (V := V)) (U := {g | ∀ u, V.loc u g ∈ An.lev _ _ h})
    (((V.isCompactOpenSubgroupAt_J (N := n + 1)).isOpen.eventually_mem (by simp)).and
      (eventually_all.2 fun u => ((V.continuous_loc u).tendsto' 1 1 (map_one _)).eventually_mem (basis_lev.mem h))) h
  refine ⟨c, ne, fun c' dv => ?_⟩
  choose I e hk using fun i : StageIndex₂ => exists_par D.X (good i) L hL fin ⟨h, nil i.1⟩ (δ := D.stageCharacter₂ y i) fun l => by
    simpa [Function.comp_def, part_part] using FixedFieldPlaces.smooth_part fin (χ := (D.stageCharacter₂ y i l).comp (part (wild p D.K))) (ord i l)
  choose η nat using exists_one y (Find.blk (n + 1) V) fun i => V.ind (M i)
  have ret (i : StageIndex₂) : HasRet D.X (D.lev S i.2) c' ((par D.X (wild p D.K) (D.stageCharacter₂ y i) (Find.blk (n + 1) V)).obj (V.ind (M i))) := by
    refine ret (R i.1) (V.rep (M i)) (D.stageCharacter₂ y i) _ _ (nil _) (ord i) (fun j m => ?_) (D.isLev S _).wild dv
    rw [(good i).rep_apply]; simp only [map_inv, lv i _ _ (inv_mem (m _))]; exact PiTensorProduct.map_one
  have key := val_sharp D odd ok ae (Set.singleton_subset_iff.2 (set_wild (V := V) ⟨u, rfl⟩)) (fun i => ofIso (I i) (e i)) 
    (V := fun i => (par D.X (wild p D.K) (D.stageCharacter₂ y i) (Find.blk (n + 1) V)).obj (V.ind (M i)))
    (fun _ => rfl) ret (D.blkWild y (Find.blk _ V)) (Find.ind M) η (D.sharp y) rfl (D.cx S x ⊥) (D.op x ⊥) rfl .rfl d
  revert v φ
  unfold inductionMatrixCoefficient IsEig Find.onInd Find.hmap Find.op Find.cx
  intro v φ
  obtain ⟨Val, k⟩ := key v φ
  refine ⟨Val, k.1, k.2, k.3, k.4, ?_, ?_⟩
  · exact k.5
  rintro _ m b a Z Z' ⟨g, eig, rfl⟩
  refine k.6 (H := fun i => hkA (M i u) o g) ⟨_, eig.2, fun i => ?_⟩
  apply exists_heq_isHk_ofIso (hk i g eig.1)
  unfold Find.ind
  exact nat i fun i => V.hecke (M i) u (.T g)

theorem val_par [HasQuad (V.𝒦 u)] {B : Type} [Ring B] [Algebra (NormalClosureIntegers (V.𝒦 u))[X] B] {β : ∀ i : StageIndex₂, B →+* Module.End (R i.1) (M i u).M} {j : ∀ i : StageIndex₂, NormalClosureIntegers (V.𝒦 u) →+* R i.1}
    {w : StageRingProduct R} {ρ : GL (Fin (n + 1)) (V.𝒦 u) → B} {P : An.Par (n + 1)} {s dual : Bool} (hs : V.pl u ∈ D.X.P ↔ s) (ho : P.o = (s == dual)) (hk : P.k = cond P.o P.𝒱.low (-P.𝒱.shift))
    (hβ : ∀ i, (∀ Q : (NormalClosureIntegers (V.𝒦 u))[X], β i (algebraMap _ B Q) = Q.eval₂ (j i) (w i) • 1) ∧
      ∀ x ∈ mon _ (n + 1), (M i u).A x = j i (normUnitPart (x.val.det ^ cond s P.𝒱.shift P.𝒱.low)) • β i (ρ x))
    {𝔲} (h𝔲 : 𝔲 = {V.pl u}) (L : At (n + 1) (GL (Fin (n + 1)) (V.𝒦 u)) 𝔲) (hL : L.loc = V.loc u) : ∃ c ≠ 0, ∃ eig Val,
    IsVal (X := D.X) (S := D.lev S) (L := L.nat D.X) (J := P.J (V.𝒦 u)) (σ := fun i g => β i (P.hk ρ 1 g)) c x (fun T => inductionMatrixCoefficient v φ fun i => cond dual (MC.dualOp (T i)) (T i)) eig Val ∧
      ∀ y m b, IsEig u φ y m b → eig (fun i g => β i (P.hk ρ y g)) m b := by
  subst h𝔲
  have loc (a) : (L.nat D.X).loc a = idOrInverseTranspose (!s) (V.loc u a) := by
    change L.loc (D.X.nat a) = _
    rw [hL]
    cases s
    exacts [(V.loc_eq u _ a).2 (by simp [hs]), (V.loc_eq u _ (contra a)).2 (by simp [hs])]
  have rel (y) (m : y ∈ mon _ (n + 1)) (i : StageIndex₂) (g) := (heckeAction_eq_eps_pow_smul D.X ⟨h, nil i.1⟩ (hβ i) hL P (e := cond dual n 0)
    (by rw [hk, ho]; cases s <;> cases dual <;> simp [ArtinSoluble.L.Loc.Weight.shift] <;> omega) m g)
  cases dual
  · obtain ⟨c, ne, k⟩ := val_ind odd ok ae good nil ord lv v φ (o := P.o) (L.nat D.X) fun a => by rw [loc, ho]; cases s <;> rfl
    simp only [cond_false, pow_zero, one_smul] at rel
    obtain ⟨_, k⟩ := k c dvd_rfl
    replace k := k.cast (σ' := fun i g => β i (P.hk ρ 1 g)) (funext₂ (rel 1 (one_mem _)))
    exact ⟨c, ne, _, k.imp fun _ k => ⟨k, fun y m b e => ⟨y, e, (funext₂ (rel y e.1)).symm⟩⟩⟩
  have cc : Continuous (contra (K := D.K) (N := n + 1)) := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  let L' : At (n + 1) (GL (Fin (n + 1)) (V.𝒦 u)) {V.pl u} := ⟨(L.nat D.X).loc.comp contra, contra.comp (L.nat D.X).inc, (L.nat D.X).cont_loc.comp cc, cc.comp (L.nat D.X).cont_inc,
    (L.nat D.X).loc_inc, fun a => (congrArg contra ((L.nat D.X).inc_loc _)).trans (ga_ext fun v => by by_cases e : v = V.pl u <;> simp [e])⟩
  obtain ⟨c, ne, k⟩ := val_ind odd ok ae good nil ord lv v φ (o := P.o) L' fun a => (congrArg _ (loc (contra a))).trans (by rw [ho]; cases s <;> rfl)
  obtain ⟨c', ne', ε⟩ := exists_eps n D.X h
  obtain ⟨_, k⟩ := k (c * c') (dvd_mul_right _ _)
  have cl (g) : D.X.cls ((L.nat D.X).inc g) = (L.inc g).det := congrArg Matrix.GeneralLinearGroup.det (D.X.nat_nat _)
  simp only [← cl] at rel
  obtain ⟨Val, k⟩ := k.dual (L' := L.nat D.X) (D.isLev S) (fun j => ⟨h, nil j⟩) (fun j u m => ε _ (nil j) u (cong_anti (dvd_mul_left _ _) m)) (fun _ => rfl) (rel 1 (one_mem _))
  exact ⟨_, mul_ne_zero ne ne', _, Val, k, fun y m b e => ⟨y, e, (funext₂ (rel y e.1)).symm⟩⟩

end ArtinAllFields.EF.An.Core
