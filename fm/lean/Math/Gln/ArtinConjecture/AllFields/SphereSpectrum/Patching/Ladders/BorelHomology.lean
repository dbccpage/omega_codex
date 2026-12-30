import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.TateDefs
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.FreeDiagrams
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
open Ch GammaSpaceModel
variable {p : ℕ} {J R M N : Type} [SmallCategory J] [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N)

def nd (a b : ℕ) : h.piece a →ₗ[R] h.piece b := SphericalLifts.pr h _ ∘ₗ { d (M := M) with map_smul' := h.d_smul } ∘ₗ Submodule.subtype _

lemma nd_val_eq_d {a b : ℕ} (e : b + 1 = a) (x) : (nd h a b x).1 = d x.1 := (h.part_apply _ (h.d_mem x.2)).trans (if_pos (by omega))

abbrev nc : ChainComplex (ModuleCat.{0} R) ℕ where
  X n := .of R (h.piece n)
  d a b := ModuleCat.ofHom (nd h a b)
  shape a b (e : ¬b + 1 = a) := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ((h.part_apply _ (h.d_mem x.2)).trans (if_neg (by omega)))
  d_comp_d' a b c e e' := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    show (nd h b c (nd h a b x)).1 = 0 by rw [nd_val_eq_d h e', nd_val_eq_d h e, h.dd]

def natChainComplexMap {f : M →ₗ[R] N} (hf : IsHom 0 f) : nc h ⟶ nc k where
  f n := ModuleCat.ofHom (f.restrict fun x m => by have := hf.deg m; rwa [add_zero] at this)
  comm' a b e := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    (nd_val_eq_d k e _).trans ((hf.comm x.1).trans (congrArg f (nd_val_eq_d h e x).symm))

def sumUp : Tot (nc h) →ₗ[R] M := Tot.desc fun n : ℕ => (h.piece n).subtype
@[simp] lemma sumUp_of (n x) : sumUp h (Tot.of (nc h) n x) = x.1 := Tot.desc_of _ _ _

include h in
lemma neg_zero' {n : ℤ} {x : M} (m : x ∈ DifferentialGrading.X n) (l : n < 0) : x = 0 := by simpa [h.neg n l] using m

lemma isHom_sumUp : IsHom 0 (sumUp h) where
  deg n x m := by
    obtain rfl | ⟨k, y, rfl, rfl⟩ := Tot.mem_cases m
    · simp
    · rw [sumUp_of, add_zero]; exact y.2
  comm x := by
    induction x using Tot.induct with
    | add x y a b => simp only [map_add, a, b]
    | of n x =>
      cases n with
      | zero => rw [sumUp_of, Tot.d_of_zero, map_zero]; exact neg_zero' h (h.d_mem x.2) (by omega)
      | succ n => rw [sumUp_of, Tot.d_of_succ, sumUp_of]; exact (nd_val_eq_d h rfl x).symm

lemma sumUp_map {f : M →ₗ[R] N} (hf : IsHom 0 f) (x) : sumUp k (Tot.map (natChainComplexMap h k hf) x) = f (sumUp h x) := by
  induction x using Tot.induct with
  | add x y a b => simp only [map_add, a, b]
  | of n x => rw [Tot.map_of, sumUp_of, sumUp_of]; rfl

lemma quasiIso_sumUp : IsQuasiIsomorphism (sumUp h) := by
  have g (n : ℕ) (x) : (Tot.get (nc h) n x).1 = h.part n (sumUp h x) := by
    induction x using Tot.induct with
    | add x y a b => rw [map_add, map_add, map_add, ← a, ← b]; rfl
    | of i x =>
      rw [sumUp_of, h.part_apply _ x.2]
      obtain rfl | e := eq_or_ne n i
      · rw [Tot.get_of, if_pos rfl]
      · rw [Tot.get_of_ne e, if_neg (by omega)]; rfl
  have inj : Function.Injective (sumUp h) := fun x y e => Tot.ext fun n => Subtype.ext (by rw [g, g, e])
  have sur : Function.Surjective (sumUp h) := fun x =>
    SphericalLifts.of_parts h (P := (· ∈ LinearMap.range (sumUp h))) x (zero_mem _) (fun _ _ => add_mem) fun n => by
      rcases n with n | n
      · exact ⟨_, sumUp_of h n ⟨_, h.part_mem n x⟩⟩
      · rw [neg_zero' h (h.part_mem _ x) (Int.negSucc_lt_zero n)]; exact zero_mem _
  have c := (isHom_sumUp h).comm
  exact ⟨fun x => sur.forall.2 fun y _ e => ⟨y, inj (by rw [← c, e])⟩, sur.forall.2 fun y e => ⟨y, 0, inj (by rw [← c, e, map_zero]), by simp⟩⟩

def rev (n : ℕ) (x : ∀ i : ℕ, h.piece i) (a : ℕ) : M := if a ≤ n then x (n - a) else 0

lemma rev_apply {n a i : ℕ} (e : a + i = n) (x) : rev h n x a = x i := by
  obtain rfl : i = n - a := by omega
  exact if_pos (by omega)
lemma rev_high {n a : ℕ} (e : n < a) (x) : rev h n x a = 0 := if_neg (by omega)

lemma bDeg_rev_apply (n : ℕ) (x) : HasTotalDegree n (rev h n x) := fun a => by
  unfold rev; split_ifs with l
  · rw [← Nat.cast_sub l]; exact (x _).2
  · exact zero_mem _

lemma exists_rev (n : ℕ) {y : ℕ → M} (b : HasTotalDegree n y) : ∃ x, rev h n x = y := by
  refine ⟨fun i => ⟨_, h.part_mem i (y (n - i))⟩, funext fun a => ?_⟩
  unfold rev; split_ifs with l
  · dsimp only
    rw [Nat.sub_sub_self l, Nat.cast_sub l, h.part_self (b a)]
  · exact (neg_zero' h (b a) (by omega)).symm

lemma rev_inj (n x y) : rev h n x = rev h n y ↔ ∀ i ≤ n, x i = y i :=
  ⟨fun e i l => Subtype.ext (by rw [← rev_apply h (Nat.sub_add_cancel l), e, rev_apply h (Nat.sub_add_cancel l)]),
    fun e => funext fun a => by rw [rev, rev, e _ (Nat.sub_le _ _)]⟩

lemma rev_eq_zero (n x) : rev h n x = 0 ↔ ∀ i ≤ n, x i = 0 := by
  rw [show 0 = rev h n 0 from funext fun a => by simp [rev]]; exact rev_inj h n x 0

lemma rev_add (n x y) : rev h n x + rev h n y = rev h n (x + y) := funext fun a => by by_cases l : a ≤ n <;> simp [rev, l]

lemma rev_map {f : M →ₗ[R] N} (hf : IsHom 0 f) (n x) : f ∘ rev h n x = rev k n fun i => (natChainComplexMap h k hf).f i (x i) := funext fun a => by
  simp only [Function.comp, rev]; split_ifs
  exacts [rfl, map_zero f]

lemma borel_rev {g : M →ₗ[R] M} (hg : IsHom 0 g) (n x) : Pat.borel p g (rev h (n + 1) x) = rev h n (FiniteProjectiveDimension₂.borel₂ p (natChainComplexMap h h hg) n x) := by
  funext a
  obtain l | l := le_or_gt a n
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Pat.borel, rev_apply h (i := i + 1) (a := a) (n := a + i + 1) rfl, rev_apply h (Nat.add_right_comm a 1 i), rev_apply h rfl]
    have ev : Even (a + i + i) ↔ Even a := by simp only [Nat.even_iff]; omega
    let s : Module.End R (h.piece i) := ((natChainComplexMap h h hg).f i).hom
    have hs (j : ℕ) (y) : ((s ^ j) y).1 = g^[j] y.1 := by
      induction j generalizing y with
      | zero => rfl
      | succ j ih => exact ih (s y)
    show _ = (-1 : ℤ) ^ (a + i + i) • (nd h (i + 1) i (x (i + 1))).1 + (FiniteProjectiveDimension₂.per p s (a + i + i) (x i)).1
    rw [nd_val_eq_d h rfl, neg_one_pow_congr ev]
    simp only [FiniteProjectiveDimension₂.per, Pat.del, ev]
    split_ifs
    · rfl
    · simp only [LinearMap.sum_apply, Submodule.coe_sum, hs]
  · rw [Pat.borel, rev_high h l, rev_high h (Nat.succ_lt_succ l), neg_zero' h (h.d_mem (bDeg_rev_apply h (n + 1) x a)) (by omega)]
    simp [Pat.del, iterate_map_zero]

lemma borelHomology_bijective_of_borel {g : M →ₗ[R] M} {g' : N →ₗ[R] N} {f : M →ₗ[R] N} (hg : IsHom 0 g) (hg' : IsHom 0 g') (hf : IsHom 0 f) (n : ℕ)
    (b : BorelIso p g g' (n + 1 : ℕ) f) : FiniteProjectiveDimension₂.BorelHomologyInjective p (natChainComplexMap h h hg) (natChainComplexMap k k hg') n (natChainComplexMap h k hf) ∧
      FiniteProjectiveDimension₂.BorelHomologySurjective p (natChainComplexMap h h hg) (natChainComplexMap k k hg') n (natChainComplexMap h k hf) := by
  refine ⟨fun x y hx hy => ?_, fun y hy => ?_⟩
  · obtain ⟨w, dw, e⟩ := b.inj _ _ (bDeg_rev_apply h (n + 1) x) (by rwa [borel_rev h hg, rev_eq_zero]) (bDeg_rev_apply k (n + 1 + 1) y)
      (by rwa [borel_rev k hg', rev_map h k hf, rev_inj])
    obtain ⟨w, rfl⟩ := exists_rev h (n + 1 + 1) dw
    exact ⟨w, by rwa [borel_rev h hg, rev_inj] at e⟩
  · obtain ⟨x, w, dx, c, dw, e⟩ := b.surj _ (bDeg_rev_apply k (n + 1) y) (by rwa [borel_rev k hg', rev_eq_zero])
    obtain ⟨w, rfl⟩ := exists_rev k (n + 1 + 1) dw
    obtain ⟨x, rfl⟩ := exists_rev h (n + 1) dx
    exact ⟨x, w, by rwa [borel_rev h hg, rev_eq_zero] at c, by rwa [borel_rev k hg', rev_map h k hf, rev_add, rev_inj] at e⟩

def natChainComplexObj (X : Cx p J) : J ⥤ ChainComplex (ModuleCat.{0} (ZMod p)) ℕ where
  obj i := nc (X.isDG i)
  map φ := natChainComplexMap _ _ (f := (X.map φ).toZModLinearMap p) (X.isHom φ)
  map_id i := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_id i x.1)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (X.map_comp φ ψ x.1)

def natChainComplexHom {X Y : Cx p J} (f : X ⟶ Y) : natChainComplexObj X ⟶ natChainComplexObj Y where
  app i := natChainComplexMap _ _ (SphericalLifts.isHom f.2 i)
  naturality _ _ φ := HomologicalComplex.hom_ext _ _ fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (f.2.nat φ x.1)

lemma isDiagramQuasiIso_naturalChainComplexObj (X : Cx p J) : IsDiagramQuasiIso (totalComplexDiagram (natChainComplexObj X)) X fun i => sumUp (X.isDG i) :=
  ⟨⟨⟨fun i => map_add (sumUp (X.isDG i)), fun i => (isHom_sumUp (X.isDG i)).deg,
    fun φ => sumUp_map _ _ (f := (X.map φ).toZModLinearMap p) (X.isHom φ)⟩, fun i => (isHom_sumUp (X.isDG i)).comm⟩, fun _ => quasiIso_sumUp _⟩

lemma coneFiniteProjDim_naturalChainComplexHom_iff {X Y : Cx p J} (f : X ⟶ Y) : ConeFiniteProjDim (natChainComplexHom f) ↔ DerivedConeFiniteProjDim ((cxD p J).map f) := by
  rw [finPd_iff_D, ← derivedConeFiniteProjDim_congr ((complexOfIso p J).app _) ((complexOfIso p J).app _) ((complexOfIso p J).hom.naturality (natChainComplexHom f))]
  refine derivedConeFiniteProjDim_congr (isDiagramQuasiIso_naturalChainComplexObj X).iso (isDiagramQuasiIso_naturalChainComplexObj Y).iso ?_
  rw [IsDiagramQuasiIso.iso_hom, IsDiagramQuasiIso.iso_hom, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (complexHomMk_ext fun i => sumUp_map _ _ (SphericalLifts.isHom f.2 i))

lemma exactAt_of_isDiagramQuasiIso {X Y : Cx p J} {f} (q : IsDiagramQuasiIso X Y f) {j n} (e : ExactAt (Y.M j) n) : ExactAt (X.M j) n := fun x m c => by
  obtain ⟨y, hy⟩ := e (f j x) (by have := q.1.deg j m; rwa [add_zero] at this) ((q.1.comm j x).trans (c ▸ map_zero (SphericalLifts.lm q.1.1 j)))
  exact (q.2 j).inj x y c hy

theorem derivedConeFiniteProjDim_of_borel [Fact p.Prime] {Γ : Type} [Group Γ] (g : Γ) (hg : orderOf g = p) (gen : ∀ x, x ∈ Subgroup.zpowers g)
    {X Y : Cx p (SingleObj Γ)} (f : X ⟶ Y) (b : ℕ) (H : ∀ n : ℕ, b < n → ExactAt (X.M (.star _)) n ∧ ExactAt (Y.M (.star _)) n ∧
      BorelIso p (X.map (i := .star _) (j := .star _) g) (Y.map (i := .star _) (j := .star _) g) n (f.fn (.star _))) :
    DerivedConeFiniteProjDim ((cxD p _).map f) := by
  have ex (X : Cx p (SingleObj Γ)) (n : ℕ) (e : ExactAt (X.M (.star _)) n) : ((natChainComplexObj X).obj (.star _)).ExactAt n :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ((Tot.exactAt_iff _ n).2 (exactAt_of_isDiagramQuasiIso (isDiagramQuasiIso_naturalChainComplexObj X) e))
  rw [← coneFiniteProjDim_naturalChainComplexHom_iff, finPd_iff_borel g hg gen _ (d := b) fun n l => (quasiIsoAt_iff_exactAt _ n (ex X n (H n l).1)).2 (ex Y n (H n l).2.1)]
  have := borelHomology_bijective_of_borel (p := p) (X.isDG (.star _)) (Y.isDG (.star _)) (g := (X.map (i := .star _) (j := .star _) g).toZModLinearMap p)
    (g' := (Y.map (i := .star _) (j := .star _) g).toZModLinearMap p) (X.isHom _) (Y.isHom _) (SphericalLifts.isHom f.2 _)
  exact ⟨(this b (H _ (by omega)).2.2).1, (this (b + 1) (H _ (by omega)).2.2).2⟩

end ArtinAllFields.SphereSpectrum.Pat.PatchedLadders
