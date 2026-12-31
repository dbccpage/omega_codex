import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.FiniteComplex
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Intertwiners
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Riesz
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory HomologicalComplex Sh

open CochainComplex in
theorem cones_lin {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Limits.HasBinaryBiproducts 𝒞] {ι B : Type} [CommRing B] [Linear B 𝒞] {Z Z' : Kos ι 𝒞} {f g h : Z ⟶ Z'} {a b : B}
    (e : h.1 = a • f.1 + b • g.1) : ∀ l, ((Kos.cones l).map h).1 = a • ((Kos.cones l).map f).1 + b • ((Kos.cones l).map g).1
  | [] => e
  | k :: l =>
    have key {C C' : CochainComplex 𝒞 ℤ} {u : C ⟶ C} {u' : C' ⟶ C'} {f g h : C ⟶ C'} (e : h = a • f + b • g) (x y z) :
        mappingCone.map u u' h h x = a • mappingCone.map u u' f f y + b • mappingCone.map u u' g g z := by
      subst e; ext i; simp [PatchedBaseChange.ext_to', PatchedBaseChange.map_fst, PatchedBaseChange.map_snd]
    key (cones_lin e l) (((Kos.cones l).map h).2 k) (((Kos.cones l).map f).2 k) (((Kos.cones l).map g).2 k)

theorem ofNat_lin {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Limits.HasBinaryBiproducts 𝒞] [Category 𝒟] [Preadditive 𝒟] {ι B : Type} [Fintype ι] [CommRing B] [Linear B 𝒞] [Linear B 𝒟]
    {Φ : 𝒟 ⥤ CochainComplex 𝒞 ℤ} [Φ.Additive] [Φ.Linear B] (U : ι → (Φ ⟶ Φ)) (c) (s : ι → B) {Z Z' : 𝒟} {f g h : Z ⟶ Z'} {a b : B} (e : h = a • f + b • g) :
    (Kos.ofNat U c s ⋙ kos).map h = a • (Kos.ofNat U c s ⋙ kos).map f + b • (Kos.ofNat U c s ⋙ kos).map g :=
  cones_lin (f := (Kos.ofNat U c s).map f) (g := (Kos.ofNat U c s).map g) (h := (Kos.ofNat U c s).map h) (show Φ.map h = a • Φ.map f + b • Φ.map g by simp [e]) _

theorem comp_lin {𝒞 : Type*} [Category 𝒞] {A : Type} [CommRing A] (F G : 𝒞 ⥤ 𝒞) (H : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx A) {Z Z' : 𝒞} {f g h : Z ⟶ Z'} {a b : A}
    (e : H.map (G.map (F.map h)) = a • H.map (G.map (F.map f)) + b • H.map (G.map (F.map g))) : (F ⋙ G ⋙ H).map h = a • (F ⋙ G ⋙ H).map f + b • (F ⋙ G ⋙ H).map g := e

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {D : Sh.Num F} {S : F.Lev} {A Q : Type} [CommRing A] [CommRing Q]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {V : An.Places p D.K} (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A) (M : LocalModuleFamily N R V) {d : ℤ}

section
variable {π π' : Sh.Tower N D.K R} {f g h : π ⟶ π'} (a b : StageRingProduct R) (e : ∀ i, h i = a i • f i + b i • g i)
include e

theorem blk_lin (B : Sh.Blk N N D.K) (i) : (D.blkWild y B).map h i = a i • (D.blkWild y B).map f i + b i • (D.blkWild y B).map g i := by
  have : (Sh.par D.X (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ y i) B).Linear (R i.1) := ⟨fun _ _ => rfl⟩
  have := congrArg (onComplexes (Sh.par D.X (ArtinAllFields.Cx.wild p _) (D.stageCharacter₂ y i) B)).map (e i)
  rwa [Functor.map_add, Functor.map_smul, Functor.map_smul] at this

theorem sharp_lin (i) : (D.sharp y).map h i = a i • (D.sharp y).map f i + b i • (D.sharp y).map g i :=
  ofNat_lin (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) (e i)

attribute [local irreducible] patch Num.sharp Num.blkWild in
variable (V) in
theorem cx_map_eq_smul_add_smul : (cx V y x).map h = x a • (cx V y x).map f + x b • (cx V y x).map g := by
  have k {π π' : Sh.Tower N D.K R} {f g h : π ⟶ π'} (e : ∀ i, h i = a i • f i + b i • g i) : (D.cx S x ⊥).map h = x a • (D.cx S x ⊥).map f + x b • (D.cx S x ⊥).map g := by
    obtain rfl : h = _ := funext e
    unfold Num.cx; exact patch_linear ..
  exact comp_lin _ _ _ (k (sharp_lin y a b (blk_lin y a b e (blk N V))))
end

attribute [local irreducible] Sh.patchingFunctor Sh.tot Sh.Num.sharp Sh.Num.blkWild

variable (V) in
def stages := D.blkWild y (blk N V) ⋙ D.sharp y ⋙ Functor.pi fun i : StageIndex₂ => tot (chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) ∅)

variable (V) in
def stageOp (T : D.Ops N S R) (π) : (stages V y).obj π ⟶ (stages V y).obj π := fun i => (totMap ((T i).nat (idRel N (R i.1) (D.lev S i.2)) ∅)).app _

theorem Weak.point {L : Type} [Field L] [Nontrivial A] {ι : Type*} (x : StageRingProduct R →+* L) (f : L →+* A) {𝒵} {θ : ι → L} {Y} (a : ι → (Y ⟶ Y))
    (h : Weak 𝒵 (f ∘ θ) fun T => (patchingFunctor (f.comp x)).map (a T)) : Weak 𝒵 θ fun T => (patchingFunctor x).map (a T) :=
  let ⟨e⟩ := nonempty_patF_comp_tens_iso x f
  Weak.down (ArtinAllFields.OperatorCalculus.tens f) (h.map (.ofIso (e.symm.app Y)) fun T => ⟨.ofEq (e.inv.naturality (a T))⟩)

def onCo (f : ∀ i, V.ind (M i) ⟶ V.ind (M i)) := DualCohomology₂.map (d := d) ((cx V y x).map (X := ind M) (Y := ind M) fun i => one.map (f i))

variable {y x M}

def Gives (𝒵 : Set (D.Ops N S R)) (θ : D.Ops N S R → A) (L : DualCohomology₂ ((cx V y x).obj (ind M)) d) : Prop := ∃ v, ∀ T ∈ 𝒵, DualCohomology₂.ev v (DualCohomology₂.map ((op V y x T).app (ind M)) L) = θ T

theorem onCo_lin {f g h : ∀ i, V.ind (M i) ⟶ V.ind (M i)} (a b : StageRingProduct R) (e : ∀ i, h i = a i • f i + b i • g i) (L : DualCohomology₂ _ d) :
    onCo y x M h L = x a • onCo y x M f L + x b • onCo y x M g L := by
  refine .trans (congrArg (DualCohomology₂.map · L) (cx_map_eq_smul_add_smul V y x a b fun i => ?_)) (DualCohomology₂.map_lin ..)
  have : (one : Rep.{0} (R i.1) (ArtinAllFields.Cx.GA D.K N) ⥤ _).Linear (R i.1) := inferInstanceAs ((CochainComplex.singleFunctor _ 0).Linear (R i.1))
  have := congrArg one.map (e i)
  rwa [Functor.map_add, Functor.map_smul, Functor.map_smul] at this

theorem isHeckeRingAction_on_cohomology (good : ∀ i, V.Good (M i)) {u Δ} (act : ∀ i, IsAct Δ fun g => (M i u).A g) : IsHeckeRingAction Δ fun a => onCo (d := d) y x M fun i => V.hecke (M i) u a where
  add a ha b hb := LinearMap.ext fun L => by
    rw [onCo_lin 1 1 fun i => ((good i).hecke_add (act i) ha hb).trans (congrArg₂ _ (one_smul (R i.1) _).symm (one_smul (R i.1) _).symm), x.map_one, one_smul, one_smul]; rfl
  mul a ha b hb L := by
    simp only [onCo, ← DualCohomology₂.map_comp, (good _).hecke_mul (act _) ha hb, one.map_comp]
    exact congrArg (DualCohomology₂.map · L) ((cx V y x).map_comp (X := ind M) (Y := ind M) (Z := ind M) (fun i => one.map (V.hecke (M i) u a)) fun i => one.map (V.hecke (M i) u b))

variable {r : V.ι → Fin N → StageRingProduct R} {c : ℕ} {𝒵 : Set (D.Ops N S R)}

theorem roots_incl (good : ∀ i, V.Good (M i)) (u) (L : DualCohomology₂ _ d) :
    Roots (V.ϖ u) (V.q u) (fun a => onCo y x M fun i => V.hecke (M i) u a) (x ∘ r u) (DualCohomology₂.map ((cx V y x).map (incl M r)) L) := fun j l => by
  obtain rfl | l := l.eq_or_lt
  · have (L : DualCohomology₂ _ d) : onCo y x M (fun i => V.hecke (M i) u (.U j (V.ϖ u) j)) L = L := by
      simp only [onCo, IwahoriModuleEnd.U_top le_rfl, (good _).hecke_one, one.map_id]
      exact (congrArg (DualCohomology₂.map · L) ((cx V y x).map_id (ind M))).trans (DualCohomology₂.map_id L)
    rw [this, Finset.filter_false_of_mem fun i _ => i.2.not_ge, Nat.sub_self]; exact congrArg (· • _) (pow_zero _)
  have z := DualCohomology₂.map_null (incl_op (r := r) good (u, ⟨j, l⟩)) L
  rw [DualCohomology₂.map_comp] at z
  generalize DualCohomology₂.map ((cx V y x).map (incl M r)) L = L at z
  replace z := (onCo_lin (f := fun i => V.hecke (M i) u (.U N (V.ϖ u) j)) (g := fun _ => 𝟙 _) (h := fun i => V.op (M i) 0 (r · · i) (u, ⟨j, l⟩))
    (V.q u ^ (N - j).choose 2 : ℕ) (-∏ i ∈ .Ici ⟨j, l⟩, r u i) (fun i => by
      rw [Pi.natCast_apply, Nat.cast_smul_eq_nsmul, Pi.neg_apply, neg_smul, Finset.prod_apply, An.Places.op, zero_mul, pow_zero, one_mul]; exact sub_eq_add_neg ..) L).symm.trans z
  have : onCo y x M (fun _ => 𝟙 _) L = L := by
    simp only [onCo, one.map_id]; exact (congrArg (DualCohomology₂.map · L) ((cx V y x).map_id (ind M))).trans (DualCohomology₂.map_id L)
  rwa [this, x.map_neg, neg_smul, add_neg_eq_zero, map_natCast x, Nat.cast_pow, map_prod x, ← Finset.filter_le_eq_Ici] at z

variable (hp : 2 < p) (ok : y.Ok) (rz : IsRieszModule V M) (hr : ∀ u a, r u a ∣ p ^ c)
include hp ok rz hr

theorem Weak.top_test {L : Type} [Field L] {x : StageRingProduct R →+* L} (ae : FactorsThroughGerm x) (un : IsUnit (p : L)) {θ} (ch : IsChr 𝒵 θ) (h : Weak 𝒵 θ fun T => (op V y x T).app (test M r)) :
    Top 𝒵 θ fun T => (op V y x T).app (test M r) := by
  have a : D.op x ⊥ (1 : D.Ops N S R) = 1 := patchOp_one _ _ _ _ _ fun _ _ m _ _ => m
  have b (T T' : D.Ops N S R) : D.op x ⊥ (T * T') = D.op x ⊥ T * D.op x ⊥ T' := patchOp_mul ..
  exact h.top ch (by simp only [op, a]; rfl) (fun _ _ => by simp only [op, b]; rfl) un ((rz.isFin hp ok hr).choose_spec.perf ok ae (.inl rfl))

theorem Top.gives (ae : FactorsThroughGerm x) [IsLocalRing A] [IsNoetherianRing A] [ArtinSoluble.PComplete p A] [Algebra A Q] [IsFractionRing A Q] [IsLocalRing Q] [IsArtinianRing Q] (un : IsUnit (p : Q))
    {θ : _ → A} (top : Top 𝒵 (algebraMap A Q ∘ θ) fun T => (op V y ((algebraMap A Q).comp x) T).app (test M r)) (good : ∀ i, V.Good (M i)) {u Δ} (le : An.mon _ N ≤ Δ)
    (act : ∀ i, IsAct Δ fun g => (M i u).A g) {z} (hz : x ∘ r u = z) (reg : ∀ i, IsRegular (z i)) (gap : ∀ i j, IsRegular (V.q u * z i - z j)) :
    ∃ c : A, IsRegular c ∧ ∀ i j : Fin N, i = j ∨ i ≠ 0 ∧ j ≠ 0 ∨ Δ = An.intg _ N → ∃ (π : Equiv.Perm (Fin N)) (d : ℤ) (L : DualCohomology₂ ((cx V y x).obj (ind M)) d), π j = i ∧ Gives 𝒵 (c • θ) L ∧
      ∀ g n b, Rooted (V.ϖ u) (V.q u) (z ∘ π) g n b → IwahoriModuleEnd.T g ∈ IwahoriModuleEnd.ring (An.mon _ N) ∧ (n : A) • onCo y x M (fun i => V.hecke (M i) u (.T g)) L = b • L := by
  subst hz
  obtain ⟨d, e, v, ℓ, ex, up, val⟩ := top
  obtain ⟨k, w, hw⟩ := rz.lift hp ok hr ae (algebraMap A Q) un e d up v
  obtain ⟨b, fin⟩ := rz.isFin hp ok hr
  obtain ⟨_, bt⟩ := fin.betti ok ae (.inl rfl)
  obtain ⟨c, v, L, h⟩ := descend_iso (nonempty_patF_comp_tens_iso x (algebraMap A Q)).some (X := (stages V y).obj (ind M)) (X' := (stages V y).obj (test M r)) bt
    (by rw [map_natCast, Nat.cast_pow]; exact un.pow _) w ex
  refine ((roots_incl good u L).move (isHeckeRingAction_on_cohomology good act) (V.unif u) le reg gap (fun L c => Gives 𝒵 (c • θ) L) (isRegular_iff_mem_nonZeroDivisors.2 c.2) ⟨v, fun T m => ?_⟩
    (fun b _ _ ⟨v, h⟩ => ⟨v, fun T m => by simp only [LinearMap.map_smul, h T m, Pi.smul_apply, mul_smul]⟩) fun τ L _ ⟨v, h⟩ => ?_).imp fun c h => ⟨h.1, fun i j ok => ?_⟩
  · replace val := val k T m
    replace h := h (stageOp V y T _ ≫ (stages V y).map (incl M r))
    rw [Functor.map_comp, Functor.map_comp, DualCohomology₂.map_comp] at h
    rw [word, ← hw, ← homologyMap_comp_apply₂, NatTrans.naturality] at val
    exact IsFractionRing.injective A Q (h.trans ((congrArg _ val).trans (RingHom.map_mul ..).symm))
  · refine ⟨⟨_, map_mem ((cx V y x).map (X := ind M) (Y := ind M) fun i => one.map (V.hecke (M i) u τ)) v⟩, fun T m => ?_⟩
    rw [← h T m, ← DualCohomology₂.ev_map, onCo, ← DualCohomology₂.map_comp, ← DualCohomology₂.map_comp]
    exact congrArg (fun f => DualCohomology₂.ev v (DualCohomology₂.map f L)) ((op V y x T).naturality (X := ind M) (Y := ind M) _)
  · obtain ⟨π, L, a, b, c⟩ := h.2 i j ok
    exact ⟨π, d, L, a, c, fun _ _ _ => b.rooted (isHeckeRingAction_on_cohomology good act) (V.unif u) le⟩

end ArtinAllFields.EF.An.Find
