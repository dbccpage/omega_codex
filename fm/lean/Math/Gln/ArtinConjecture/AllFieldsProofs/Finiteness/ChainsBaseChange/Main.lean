import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.ChainsBaseChange
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.EF.Sh.PatchedBaseChange _root_.ArtinAllFields.Ch _root_.ArtinAllFields.Cx

section
variable {B B' : Type} [CommRing B] [CommRing B'] (φ : B →+* B')

theorem exists_unit : ∃ m : ∀ Y : ArtinAllFields.OperatorCalculus.Cx B, SemilinearChainMap₂ φ Y ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y), (∀ Y n, Univ ((m Y).f n)) ∧
    ∀ Y Z (t : Y ⟶ Z), (m Y).IsCommutingSemilinearSquare (m Z) t ((ArtinAllFields.OperatorCalculus.tens φ).cx.map t) := by
  let _ := φ.toAlgebra
  let f (Y : ArtinAllFields.OperatorCalculus.Cx B) (n : ℤ) : Y.X n →ₛₗ[algebraMap B B'] TensorProduct B B' (Y.X n) := ⟨⟨(1 ⊗ₜ ·), TensorProduct.tmul_add _⟩, by simp⟩
  exact ⟨fun Y => ⟨f Y, fun _ _ _ => rfl⟩, fun Y n => univ_of_tensor (f := f Y n) (.refl _ _) fun _ => rfl, fun _ _ _ _ _ => rfl⟩

variable {φ}

theorem exists_iso {Y : ArtinAllFields.OperatorCalculus.Cx B} {Z Z' : ArtinAllFields.OperatorCalculus.Cx B'} (a : SemilinearChainMap₂ φ Y Z) (b : SemilinearChainMap₂ φ Y Z') (ha : ∀ n, Univ (a.f n)) (hb : ∀ n, Univ (b.f n)) :
    ∃ e : Z ≅ Z', ∀ n v, (e.hom.f n).hom (a.f n v) = b.f n v := by
  choose g hg using fun n => (ha n).lift (b.f n)
  choose g' hg' using fun n => (hb n).lift (a.f n)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => (LinearEquiv.ofLinearMap (g n) (g' n)
    (LinearMap.ext ((hb n).ext _ _ fun v => by simp [hg, hg'])) (LinearMap.ext ((ha n).ext _ _ fun v => by simp [hg, hg']))).toModuleIso)
    fun i j _ => ?_, fun n v => hg n v⟩
  ext x
  exact (ha i).ext ((Z'.d i j).hom ∘ₗ g i) (g j ∘ₗ (Z.d i j).hom) (fun v => by simp [hg, a.d, b.d]) x

end

variable {p N : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {φ : R →+* R'}
  (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)}

theorem chains_sq (hA : A = ∅ ∨ A = .univ) {U U₁ : Rep.{0} R (GA K N)} {U' U₁' : Rep.{0} R' (GA K N)}
    (u : Semi φ U U') (u₁ : Semi φ U₁ U₁') (hu : IsBC u.f) (hu₁ : IsBC u₁.f) (au : IsAt S U) (au₁ : IsAt S U₁)
    (g : U ⟶ U₁) (g' : U' ⟶ U₁') (k : ∀ v, u₁.f (g.hom v) = g'.hom (u.f v))
    {m : SemilinearChainMap₂ φ ((chains X S (idRel N R S) A).obj U) ((chains X S (idRel N R' S) A).obj U')}
    {m₁ : SemilinearChainMap₂ φ ((chains X S (idRel N R S) A).obj U₁) ((chains X S (idRel N R' S) A).obj U₁')}
    (e : Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change u.f (sysOf X S (idRel N R S) U A) (sysOf X S (idRel N R' S) U' A)) m)
    (e₁ : Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change u₁.f (sysOf X S (idRel N R S) U₁ A) (sysOf X S (idRel N R' S) U₁' A)) m₁) :
    m.IsCommutingSemilinearSquare m₁ ((chains X S (idRel N R S) A).map g) ((chains X S (idRel N R' S) A).map g') := by
  have ch := ((isInducedBaseChange_idRel u hu au).isChange X hA ExactFreeChains.off_id ExactFreeChains.off_id (A := A)).1
  have ch₁ := ((isInducedBaseChange_idRel u₁ hu₁ au₁).isChange X hA ExactFreeChains.off_id ExactFreeChains.off_id (A := A)).1
  have G := isMap_sysOf X S (idRel N R S) g (le_refl A)
  have G' := isMap_sysOf X S (idRel N R' S) g' (le_refl A)
  have key (x) : (sysOf X S (idRel N R' S) _ A).map (sysOf X S (idRel N R' S) _ A) id (g'.hom ∘ ·) (change u.f (sysOf X S (idRel N R S) _ A) _ x) =
      change u₁.f (sysOf X S (idRel N R S) _ A) _ (Sys.map _ _ id (g.hom ∘ ·) x) := by
    induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add x y a b => simp only [map_add, a, b]
    | of s ne f h =>
      rw [ch.of h, G.map_of h, G'.map_of (ch.sub s f h), ch₁.of (G.sub s ne f h)]
      exact congrArg _ (funext fun a => (k (f a)).symm)
  exact e.sq e₁ (isHom_sysOf X S (idRel N R S) g le_rfl) (isHom_sysOf X S (idRel N R' S) g' le_rfl) key

section
variable {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {Ψ : 𝒟 ⥤ ArtinAllFields.OperatorCalculus.Cx R'} [Φ.Additive] [Ψ.Additive]

theorem ap {Q : Type} [CommRing Q] {A B C : ModuleCat.{0} Q} {f : A ⟶ B} {g : B ⟶ C} {k} (h : f ≫ g = k) (y) : g.hom (f.hom y) = k.hom y := h ▸ rfl

theorem exists_tot {V : CochainComplex 𝒞 ℤ} {V' : CochainComplex 𝒟 ℤ} (m : ∀ a, SemilinearChainMap₂ φ (Φ.obj (V.X a)) (Ψ.obj (V'.X a))) (U : ∀ a n, Univ ((m a).f n))
    (d : ∀ a b, (m a).IsCommutingSemilinearSquare (m b) (Φ.map (V.d a b)) (Ψ.map (V'.d a b))) : ∃ M : SemilinearChainMap₂ φ ((tot Φ).obj V) ((tot Ψ).obj V'), (∀ n, Univ (M.f n)) ∧
      (∀ a b n, a + b = n → ∀ y, M.f n ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y)) ∧
      ∀ (T : Φ ⟶ Φ) (T' : Ψ ⟶ Ψ), (∀ a, (m a).IsCommutingSemilinearSquare (m a) (T.app _) (T'.app _)) → M.IsCommutingSemilinearSquare M ((totMap T).app V) ((totMap T').app V') := by
  have (n : ℤ) : ∃ M : ((tot Φ).obj V).X n →ₛₗ[φ] ((tot Ψ).obj V').X n, ∀ a b, a + b = n → ∀ y,
      M ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y) := by
    let _ := Module.compHom (((tot Ψ).obj V').X n) φ
    let g (a b) := (totOf Ψ V' a b n).hom.comp ((m a).f b)
    let F (a b) : (Φ.obj (V.X a)).X b ⟶ .of R (((tot Ψ).obj V').X n) := ModuleCat.ofHom ⟨(g a b).1, (g a b).2⟩
    exact ⟨⟨(totDesc Φ n F).hom.1, (totDesc Φ n F).hom.2⟩, fun a b h y => congr($(totOf_desc h F).hom y)⟩
  choose M e using this
  refine ⟨⟨M, fun i j v => ?_⟩, fun n => ⟨fun g => ?_, fun g g' k v => ?_⟩, fun a b n h y => e n a b h y, fun T T' k n v => ?_⟩
  swap
  · choose G k using fun a b => (U a b).lift (g.comp (totOf Φ V a b n).hom)
    refine ⟨(totDesc Ψ n fun a b => ModuleCat.ofHom (G a b)).hom, fun v => tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]⟩
    rw [e n a b h, ap (totOf_desc h _)]; exact k a b y
  all_goals refine tot_induction v (fun a b h y => ?_) fun _ _ a b => by simp only [map_add, a, b]
  · by_cases r : i + 1 = j
    · rw [e i a b h, ap (totOf_d h rfl rfl r), ap (totOf_d h rfl rfl r)]
      simp [Units.smul_def, e j (a + 1) b (by omega), e j a (b + 1) (by omega), d a _ b, SemilinearChainMap₂.d]
    · simp [((tot Φ).obj V).shape i j r, ((tot Ψ).obj V').shape i j r]
  · exact (U a b).ext (g ∘ₗ (totOf Ψ V' a b n).hom) (g' ∘ₗ (totOf Ψ V' a b n).hom) (fun y => by simp only [LinearMap.comp_apply, ← e n a b h]; exact k _) y
  · simp [e n a b h, ap (totOf_totMap _), k a b]

theorem tot_sq {V W : CochainComplex 𝒞 ℤ} {V' W' : CochainComplex 𝒟 ℤ} {m : ∀ a, SemilinearChainMap₂ φ (Φ.obj (V.X a)) (Ψ.obj (V'.X a))}
    {m₁ : ∀ a, SemilinearChainMap₂ φ (Φ.obj (W.X a)) (Ψ.obj (W'.X a))} {M : SemilinearChainMap₂ φ ((tot Φ).obj V) ((tot Ψ).obj V')} {M₁ : SemilinearChainMap₂ φ ((tot Φ).obj W) ((tot Ψ).obj W')}
    (h : ∀ a b n, a + b = n → ∀ y, M.f n ((totOf Φ V a b n).hom y) = (totOf Ψ V' a b n).hom ((m a).f b y))
    (h₁ : ∀ a b n, a + b = n → ∀ y, M₁.f n ((totOf Φ W a b n).hom y) = (totOf Ψ W' a b n).hom ((m₁ a).f b y))
    (f : V ⟶ W) (f' : V' ⟶ W') (k : ∀ a, (m a).IsCommutingSemilinearSquare (m₁ a) (Φ.map (f.f a)) (Ψ.map (f'.f a))) : M.IsCommutingSemilinearSquare M₁ ((tot Φ).map f) ((tot Ψ).map f') := fun n v =>
  tot_induction v (fun a b s y => by simp [h a b n s, h₁ a b n s, ap (totOf_map _), k a b]) fun _ _ a b => by simp only [map_add, a, b]

end

theorem exists_total_semilinear_chainMap (hA : A = ∅ ∨ A = .univ) {V : RepCochainComplex R (GA K N)} {V' : RepCochainComplex R' (GA K N)} (b : ComplexBaseChangeData φ V V') (hV : ∀ n, IsAt S (V.X n)) :
    ∃ (m : ∀ a, SemilinearChainMap₂ φ ((chains X S (idRel N R S) A).obj (V.X a)) ((chains X S (idRel N R' S) A).obj (V'.X a)))
      (M : SemilinearChainMap₂ φ ((tot (chains X S (idRel N R S) A)).obj V) ((tot (chains X S (idRel N R' S) A)).obj V')),
      (∀ a, Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change (b.η a).f (sysOf X S (idRel N R S) (V.X a) A) (sysOf X S (idRel N R' S) (V'.X a) A)) (m a)) ∧
      (∀ a c n, a + c = n → ∀ y, M.f n ((totOf (chains X S (idRel N R S) A) V a c n).hom y) =
        (totOf (chains X S (idRel N R' S) A) V' a c n).hom ((m a).f c y)) ∧
      (∀ n, Univ (M.f n)) ∧
      ∀ T : Oper N R X S, M.IsCommutingSemilinearSquare M ((totMap (T.nat (idRel N R S) A)).app V) ((totMap ((T.push φ S).nat (idRel N R' S) A)).app V') := by
  choose m U op ch e using fun a => (isInducedBaseChange_idRel (b.η a) (b.bc a) (hV a)).exists_chains X hA ExactFreeChains.off_id ExactFreeChains.off_id (A := A)
  have d (i j) : (m i).IsCommutingSemilinearSquare (m j) ((chains X S (idRel N R S) A).map (V.d i j)) ((chains X S (idRel N R' S) A).map (V'.d i j)) :=
    chains_sq X hA _ _ (b.bc i) (b.bc j) (hV i) (hV j) _ _ (b.d i j) (e i) (e j)
  obtain ⟨M, hU, he, hT⟩ := exists_tot (V := V) (V' := V') m (fun a => (U a).univ) d
  exact ⟨m, M, e, he, hU, fun T => hT _ _ (op · T)⟩

theorem exists_baseChange_totalMap (hA : A = ∅ ∨ A = .univ) :
    ∃ e : ∀ (V : RepCochainComplex R (GA K N)) (V' : RepCochainComplex R' (GA K N)), ComplexBaseChangeData φ V V' → (∀ n, IsAt S (V.X n)) →
      ((ArtinAllFields.OperatorCalculus.tens φ).cx.obj ((tot (chains X S (idRel N R S) A)).obj V) ≅ (tot (chains X S (idRel N R' S) A)).obj V'),
      (∀ (V W : RepCochainComplex R (GA K N)) (V' W' : RepCochainComplex R' (GA K N)) (b : ComplexBaseChangeData φ V V') (c : ComplexBaseChangeData φ W W') hV hW (f : V ⟶ W) (f' : V' ⟶ W'),
        (∀ n v, (c.η n).f ((f.f n).hom v) = (f'.f n).hom ((b.η n).f v)) →
        (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((tot (chains X S (idRel N R S) A)).map f) ≫ (e W W' c hW).hom =
          (e V V' b hV).hom ≫ (tot (chains X S (idRel N R' S) A)).map f') ∧
      ∀ V V' b h, Carries (e V V' b h).hom
        (fun Z : Oper N R X S => (ArtinAllFields.OperatorCalculus.tens φ).cx.map ((totMap (Z.nat (idRel N R S) A)).app V))
        fun Z => (totMap ((Z.push φ S).nat (idRel N R' S) A)).app V' := by
  choose m M he hM U op using fun V V' (b : ComplexBaseChangeData φ V V') (h : ∀ n, IsAt S (V.X n)) => exists_total_semilinear_chainMap X hA b h (A := A)
  obtain ⟨u, hu, hu'⟩ := exists_unit φ
  choose e hE using fun V V' b h => exists_iso (u _) (M V V' b h) (hu _) (U V V' b h)
  refine ⟨e, fun V W V' W' b c hV hW f f' k => ?_, fun V V' b h Z => ?_⟩
  · ext n x
    refine (hu _ n).ext (((e W W' c hW).hom.f n).hom ∘ₗ ((ArtinAllFields.OperatorCalculus.tens φ).cx.map ((tot _).map f) |>.f n).hom)
      ((((tot _).map f').f n).hom ∘ₗ ((e V V' b hV).hom.f n).hom) (fun v => ?_) x
    simp only [LinearMap.comp_apply, hu' _ _ _ n v, hE]
    exact (tot_sq (hM V V' b hV) (hM W W' c hW) f f' (fun a => chains_sq X hA (b.η a) (c.η a) (b.bc a) (c.bc a) (hV a) (hW a) _ _ (k a) (he V V' b hV a) (he W W' c hW a)) n v).symm
  · ext n x
    refine (hu _ n).ext (((e V V' b h).hom.f n).hom ∘ₗ ((ArtinAllFields.OperatorCalculus.tens φ).cx.map ((totMap (Z.nat _ A)).app V) |>.f n).hom)
      ((((totMap ((Z.push φ S).nat _ A)).app V').f n).hom ∘ₗ ((e V V' b h).hom.f n).hom) (fun v => ?_) x
    simp only [LinearMap.comp_apply, hu' _ _ _ n v, hE]
    exact (op V V' b h Z n v).symm

end ArtinAllFieldsProofs.ChainsBaseChange
