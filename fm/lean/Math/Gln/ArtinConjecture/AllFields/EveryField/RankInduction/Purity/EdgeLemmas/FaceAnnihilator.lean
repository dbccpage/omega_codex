import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.SiteDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FactorLetters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.GradedKunneth
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
open CategoryTheory IsLocalRing Gal FaceLemmas FaceLemmas.ProductConstituents HomologicalComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n c a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' : Bool} {f : OO ν.Λ →+* k} {j j' : ℤ}
open ArtinAllFields.OperatorCalculus (tens)
set_option maxHeartbeats 600000

section
variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct R →+* A) (f : A →+* k) (y : Sh.Datum n (Sh.StageRingProduct R) S)

theorem patchFunctor_baseChange_iso_natural : ∃ e : ∀ Y, (tens f).cx.obj ((Sh.patchingFunctor x).obj Y) ≅ (Sh.patchingFunctor (f.comp x)).obj Y,
    ∀ {Y Z} (φ : Y ⟶ Z), (tens f).cx.map ((Sh.patchingFunctor x).map φ) ≫ (e Z).hom = (e Y).hom ≫ (Sh.patchingFunctor (f.comp x)).map φ :=
  (Sh.nonempty_patF_comp_tens_iso x f).elim fun e => ⟨e.app, fun φ => e.hom.naturality φ⟩

theorem ordinaryComplex_baseChange_iso_compatible : ∃ e : ∀ 𝒜, (tens f).cx.obj (𝔫.patchedFlagComplex x 𝒜 y) ≅ 𝔫.patchedFlagComplex (f.comp x) 𝒜 y,
    (∀ 𝒜, Sh.Carries (e 𝒜).hom (fun T => (tens f).cx.map (𝔫.patchedOperatorEnd x 𝒜 T y)) fun T => 𝔫.patchedOperatorEnd (f.comp x) 𝒜 T y) ∧
    ∀ 𝒜 𝒜', (tens f).cx.map (𝔫.ordinaryRestriction x y 𝒜 𝒜') ≫ (e 𝒜').hom = (e 𝒜).hom ≫ 𝔫.ordinaryRestriction (f.comp x) y 𝒜 𝒜' := by
  obtain ⟨e, h⟩ := patchFunctor_baseChange_iso_natural x f
  unfold Sh.Num.ordinaryRestriction Sh.Num.patchedOperatorEnd Sh.Num.patchedFlagComplex
  exact ⟨fun _ => e _, fun _ _ => h _, fun _ _ => h _⟩

theorem subsingleton_ocx_homology_of_pos (l : j > 0) : Subsingleton ((𝔫.patchedFlagComplex x ⊥ y).homology j) :=
  have : Subsingleton ((𝔫.patchedFlagComplex x ⊥ y).X j) := by
    unfold Sh.Num.patchedFlagComplex; apply ArtinAllFields.EF.Sh.Tot.subsingleton_patF_obj_X_of_isZero
    exact fun _ => ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x => Subtype.ext ((𝔫.X.valid_sys.isDifferentialGraded₂.neg (-j) (by omega)).le x.2))
  ModuleCat.subsingleton_of_isZero (ExactAt.of_isZero (ModuleCat.isZero_iff_subsingleton.2 this)).isZero_homology

theorem top_add (a a' : ℕ) : Sh.top a 𝔫.K + Sh.top a' 𝔫.K = ArtinAllFields.Cx.deg 𝔫.K * (a * a') + Sh.top (a + a') 𝔫.K := by
  simp [Sh.top, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_succ]; ring

seal Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd Sh.Num.ordinaryRestriction Kill

def Low (x : Sh.StageRingProduct R →+* k) (θ : HIx S → k) (y : Sh.Datum a (Sh.StageRingProduct R) S) (y' : Sh.Datum a' (Sh.StageRingProduct R) S) : Prop := ∀ j j',
  (IsConstituentOf k θ fun h => ∑ i ∈ .range (h.2 + 1), hm j (𝔫.patchedOperatorEnd x ⊥ (𝔫.hecke a S R h.1.1.1 i) y) ⊗ₜ[k] hm j' (𝔫.patchedOperatorEnd x ⊥ (𝔫.hecke a' S R h.1.1.1 (h.2 - i)) y')) → j ≤ Sh.top a 𝔫.K ∧ j' ≤ Sh.top a' 𝔫.K

theorem uniform {L : Type} {E : ℤ → ℤ → Type} [∀ i j, Ring (E i j)] [∀ i j, Algebra k (E i j)] {θ : L → k} {z : ∀ i j, L → E i j} {t t'} (h : ∀ i j, IsConstituentOf k θ (z i j) → i ≤ t ∧ j ≤ t')
    (s : ∀ i j, i > 0 ∨ j > 0 → Subsingleton (E i j)) : ∃ q, FreeAlgebra.lift k θ q = 1 ∧ ∀ i j, t + t' < i + j → FreeAlgebra.lift k (z i j) q = 0 := by
  have key (s : Finset (ℤ × ℤ)) : ∃ q, FreeAlgebra.lift k θ q = 1 ∧ ∀ i ∈ s, t + t' < i.1 + i.2 → FreeAlgebra.lift k (z i.1 i.2) q = 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert i s _ ih =>
      obtain ⟨q, a, b⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_contra no
      have := h i.1 i.2 fun r c d => no ⟨q * r, by simp [a, c], by simp [d], fun i m l => by simp [b i m l]⟩
      exact no ⟨q, a, fun _ => by omega, b⟩
  refine (key (Finset.Icc (t + t') 0 ×ˢ Finset.Icc (t + t') 0)).imp fun q h => ⟨h.1, fun i j l => ?_⟩
  by_cases o : i > 0 ∨ j > 0
  exacts [(s i j o).elim _ _, h.2 (i, j) (by simp only [Finset.mem_product, Finset.mem_Icc]; omega) l]

theorem kill_ord [ArtinSoluble.CA.IsCNL A] (lim : Pat.IsLim Pat.StageUltrafilter₃ x) [NeZero a] [NeZero a'] {y : Sh.Datum (a + a') (Sh.StageRingProduct R) S} {y₁ y₂} (sum : y.IsSum y₁ y₂) (ok : y.Ok) (ok₁ : y₁.Ok) (ok₂ : y₂.Ok)
    (un : p * f (x y.disc) ≠ 0) {op : 𝔫.Ops a S R → (𝔫.patchedFlagComplex (f.comp x) ⊥ y₁ ⟶ 𝔫.patchedFlagComplex (f.comp x) ⊥ y₁)}
    (lin : ∀ (s : Finset ℕ) (c : ℕ → Sh.StageRingProduct R) (X : ℕ → 𝔫.Ops a S R), op (fun i => ∑ m ∈ s, c m i • X m i) = ∑ m ∈ s, f.comp x (c m) • op (X m))
    (e : op = fun T => 𝔫.patchedOperatorEnd (f.comp x) ⊥ T y₁) {θ} (H : Low 𝔫 (f.comp x) θ y₁ y₂) (s) : ∃ q, FreeAlgebra.lift k θ q = 1 ∧
      ∀ i > Sh.top (a + a') 𝔫.K, Kill q i fun h => (tens f).cx.map (faceOp 𝔫 x y a a' s (𝔫.hecke _ S _ h.1.1.1 h.2)) := by
  obtain ⟨q, one, z⟩ := uniform H fun i j o => by
    obtain l | l := o
    · have := subsingleton_ocx_homology_of_pos 𝔫 (f.comp x) y₁ l; infer_instance
    · have := subsingleton_ocx_homology_of_pos 𝔫 (f.comp x) y₂ l; infer_instance
  obtain ⟨ε, fa⟩ := 𝔫.face_ord lim ok ok₁ ok₂ sum s
  obtain ⟨e₁, c₁, -⟩ := ordinaryComplex_baseChange_iso_compatible 𝔫 x f y₁
  obtain ⟨e₂, c₂, -⟩ := ordinaryComplex_baseChange_iso_compatible 𝔫 x f y₂
  refine ⟨q, one, fun i l => ?_⟩
  refine kill_face fa un (fun h : HIx S => 𝔫.isBd_hecke h.1.2 h.2 _ _ _) (e₁ ⊥) (e₂ ⊥) (c₁ ⊥) (c₂ ⊥) (fun h => faceOp 𝔫 x y a a' s (𝔫.hecke _ S _ h.1.1.1 h.2)) (fun _ => Limits.kernel.lift_ι ..) fun j j' d r c v ex => ?_
  have := funext fun l => FactorLetters.sum_fixed (op := op) (ex l) rfl lin j
  subst e
  exact (congrArg (FreeAlgebra.lift k · q) this).trans (z j j' (by rw [top_add]; omega))
end

seal Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd Sh.Num.ordinaryRestriction Kill Low faceOp ArtinAllFields.OperatorCalculus.tens in
theorem exists_annihilator_faceOp_above_top (dp : S.IsDeep) (ω : NumberedSubdatum ν 0 a w) (ω' : NumberedSubdatum ν (a + 1) a' w') {m m'} (e : n = a + 1 + a' ∧ m = a + 1 ∧ m' = a' + 1) (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (s) {θ}
    (H : Low 𝔱.𝔫 (f.comp (Sh.lim _)) θ ω.y.st ω'.y.st) : ∃ q, FreeAlgebra.lift k θ q = 1 ∧
      ∀ i > Sh.top (n + 1) 𝔱.𝔫.K, Kill q i fun h => (tens f).cx.map (faceOp 𝔱.𝔫 (Sh.lim ν.Λ) ν.y.st m m' s (𝔱.𝔫.hecke _ S _ h.1.1.1 h.2)) := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  have sum : Sh.Datum.IsSum (n := a + 1) (n' := a' + 1) ν.y.st ω.y.st ω'.y.st := by
    refine ⟨funext (Fin.addCases (m := a + 1) (n := a' + 1) (fun i => ?_) fun i => ?_), NumberedRootTwist.numbered_map ν.nb _, ω.nb, ω'.nb⟩
    · rw [Fin.append_left]
      exact congrArg (MonoidHom.comp _) ((ω.δ i).trans (congrArg ν.y.δ (Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans (zero_add _))))).symm
    · rw [Fin.append_right]
      exact congrArg (MonoidHom.comp _) ((ω'.δ i).trans (congrArg ν.y.δ (a₂ := Fin.natAdd (a + 1) i) (Fin.ext (Nat.mod_eq_of_lt (Fin.natAdd (a + 1) i).2)))).symm
  exact (kill_ord (A := OO ν.Λ) (a := a + 1) (a' := a' + 1) 𝔱.𝔫 (Sh.lim ν.Λ) f (Sh.isLim_lim _) sum (ν.ok dp).1 ω.ok ω'.ok un (op := fun T => 𝔱.𝔫.patchedOperatorEnd (f.comp (Sh.lim _)) ⊥ T ω.y.st) (FactorLetters.fac_comb (ω := ω) (f := f) (b := 0) .ord) rfl H s :)

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.AnnihilatorDescent
