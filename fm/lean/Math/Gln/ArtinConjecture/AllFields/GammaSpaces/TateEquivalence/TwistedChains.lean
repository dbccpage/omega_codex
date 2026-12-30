import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.SuspensionSpectrum
import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.Projection
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import Gln.ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Criteria
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {I J : Type} [SmallCategory I] [SmallCategory J]
  {Γ Λ : Type} [Group Γ] [CommGroup Λ]

theorem Twist.finPd_square {R : Type} [CommRing R] {P Q P' Q' : I ⥤ Twist.ModuleChainComplex R} {f : P ⟶ Q} {f' : P' ⟶ Q'} {a : P ⟶ P'} {b : Q ⟶ Q'}
    (w : f ≫ b = a ≫ f') (ha : ∀ i, QuasiIso (a.app i)) (hb : ∀ i, QuasiIso (b.app i)) : ConeFiniteProjDim f ↔ ConeFiniteProjDim f' := by
  rw [← (finPd_of_quasiIso hb).comp_iff_left, w, (finPd_of_quasiIso ha).comp_iff_right]

theorem quasiIso_twistedChainDiagram_map {X Y : KSp κ I} {f : X ⟶ Y} (h : stableHomologyEquivalences p _ f) (i : I) : QuasiIso (((diagramTwistedChains (Units.coeHom κ) I).map f).app i) := by
  have q {X Y : SingleObj κˣ ⥤ GSp} (f : X ⟶ Y) := Twist.quasiIso_twistedChains_map (f := f) (ZMod.castHom (dvd_refl p) κ) (Twist.faithful_coe κ)
  unfold diagramTwistedChains
  generalize tch (Units.coeHom κ) = F at *
  exact q ((Functor.curry.map f).app i) (h _)

theorem isMod_iff_of_weakEquiv {X Y : KSp κ I} {f : X ⟶ Y} (h : stableHomologyEquivalences p _ f) : IsMod p X ↔ IsMod p Y := by
  have e (j n) : IsIso ((H (ZMod p) n).map (f.app j)) := (isEqv_iff_isIso _ _).1 (h j) n
  have w (F : GSp ⥤ ModuleCat.{0} (ZMod p)) (i) (_ : IsIso (F.map (f.app (i, .star _)))) (a b c) :
      F.map (scal X i a) + F.map (scal X i b) = F.map (scal X i c) ↔ F.map (scal Y i a) + F.map (scal Y i b) = F.map (scal Y i c) := by
    have n (a) : F.map (scal X i a) ≫ F.map (f.app _) = F.map (f.app _) ≫ F.map (scal Y i a) := (Functor.whiskerRight f F).naturality _
    rw [← cancel_mono (F.map (f.app (i, .star _))), Preadditive.add_comp, n, n, n, ← Preadditive.comp_add, cancel_epi]
  have z (j n) := (asIso ((H (ZMod p) n).map (f.app j))).isZero_iff
  exact ⟨fun m => ⟨fun i n a b c s => (w _ i (e _ n) a b c).1 (m.add i n a b c s), m.bounded.imp fun _ b n hn j => (z j n).1 (b n hn j)⟩,
    fun m => ⟨fun i n a b c s => (w _ i (e _ n) a b c).2 (m.add i n a b c s), m.bounded.imp fun _ b n hn j => (z j n).2 (b n hn j)⟩⟩

theorem IsMod.exactAt {X : KSp κ I} (h : IsMod p X) : ∃ d, ∀ n, d < n → ∀ i, (((diagramTwistedChains (Units.coeHom κ) I).obj X).obj i).ExactAt n :=
  h.bounded.imp fun _ b n hn i => Twist.Coinv.exactAt _ X (Twist.of_isMod h (ZMod.castHom (dvd_refl p) κ) i) (b n hn _)

theorem tateEqv_iff (u : SingleObj Γ ⥤ I) [Finite Γ] (hΓ : IsPGroup p Γ) {X Y : KSp κ I} (hX : IsMod p X) (hY : IsMod p Y) (f : X ⟶ Y) :
    TateEqv p u f ↔ ConeFiniteProjDim (Functor.whiskerLeft u ((diagramTwistedChains (Units.coeHom κ) I).map f)) := by
  obtain ⟨α, q, w⟩ := (Twist.twistedChainsMk (ZMod.castHom (dvd_refl p) κ) (Units.coeHom κ)).exists_forget u
  exact (Twist.finPd_square (w f) (q X (Twist.of_isMod hX _)) (q Y (Twist.of_isMod hY _))).trans (finPd_restrictScalars p hΓ _ _)

theorem exists_quasiIso_twistedChains_free_of_isUnit {R : Type} [CommRing R] (χ : κˣ →* R) (hχ : ∀ a, a ≠ 1 → IsUnit (χ a - 1)) :
    ∃ α : each _ free ⋙ tch χ ⟶ Action.FunctorCategoryEquivalence.inverse ⋙ Tr.chains χ, ∀ Y, QuasiIso (α.app Y) :=
  Twist.exists_quasiIso_twistedChains_free hχ

variable {R : Type} [CommRing R] {χ : κˣ →* R}

theorem IsTeich.faithful (hχ : IsTeich p χ) (a : κˣ) (ha : a ≠ 1) : IsUnit (χ a - 1) :=
  hχ.2.elim fun φ e => Twist.faithful_map Tr.faithful_teich φ (fun a => (e a).symm) a ha

theorem IsTeich.quasiIso (hχ : IsTeich p χ) {X Y : SingleObj κˣ ⥤ GSp} {f : X ⟶ Y} (h : QuasiIso ((tch (Units.coeHom κ)).map f)) :
    QuasiIso ((tch χ).map f) := Twist.quasiIso_teich hχ h

theorem Models.fixedLocusHomology_iso {Y : UnitsActionSSetDiagram κ (SingleObj Γ)} {X : KSp κ (SingleObj Γ)} (h : Models p Y X) (hχ : IsTeich p χ) (ρ : Λ →* Γ)
    (i : ℕ) : Nonempty (fixedLocusHomology χ Y 1 ρ i ≅ ρ.toFunctor ⋙ homologyDiagram ((diagramTwistedChains χ _).obj X) i) := by
  obtain ⟨Z, f, s, hs, hf⟩ := h
  obtain ⟨α, hα, -⟩ := Twist.exists_twistedChainsDiagram hχ.faithful (SingleObj Γ)
  have q {A B : KSp κ (SingleObj Γ)} (f : A ⟶ B) : (∀ j, QuasiIso (((diagramTwistedChains (Units.coeHom κ) _).map f).app j)) →
      ∀ j, QuasiIso (((diagramTwistedChains χ _).map f).app j) := by
    have q {X Y : SingleObj κˣ ⥤ GSp} (f : X ⟶ Y) := hχ.quasiIso (f := f)
    revert q
    unfold diagramTwistedChains
    generalize tch (Units.coeHom κ) = F, tch χ = G
    exact fun q h j => q ((Functor.curry.map f).app j) (h j)
  exact ⟨(Twist.fixedLocusHomology_one χ Y ρ i).some ≪≫ Functor.isoWhiskerLeft _ ((Twist.homologyDiagramIso _ (hα Y) i).symm ≪≫ Twist.homologyDiagramIso _ (q f hf) i ≪≫
    (Twist.homologyDiagramIso _ (q s (quasiIso_twistedChainDiagram_map hs)) i).symm)⟩

theorem IsMod.exists_addEquiv {X : KSp κ I} (h : IsMod p X) (j : ℕ) (φ : WittVector p κ →+* R) (hφ : Function.Surjective φ)
    (hk : RingHom.ker φ = Ideal.span {(p : WittVector p κ) ^ j}) (hχ : ∀ a, χ a = φ (Tr.teich p κ a)) (n : ℕ) :
    ∃ e : ∀ i, (H (ZMod (p ^ j)) n).obj (X.obj (i, .star _)) ≃+ (homologyDiagram ((diagramTwistedChains χ I).obj X) n).obj i,
      ∀ {i i' : I} (t : i ⟶ i') (a : κˣ) x, e i' ((H _ n).map (X.map (X := (i, .star _)) (Y := (i', .star _)) (t, a)) x) =
        χ a • (homologyDiagram ((diagramTwistedChains χ I).obj X) n).map t (e i x) := by
  have s : ZMod (p ^ j) →+* R := ZMod.castHom (ringChar.dvd (R := R) (by simpa using hk.ge (Ideal.mem_span_singleton_self _))) R
  exact (Twist.twistedChainsMk s χ).exists_addEquiv X (Twist.of_isMod_pow h j φ hφ hk (fun a => (hχ a).symm) s) n

end ArtinAllFields.GammaSpaceModel
