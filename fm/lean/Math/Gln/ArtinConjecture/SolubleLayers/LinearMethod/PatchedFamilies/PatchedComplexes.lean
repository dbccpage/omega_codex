import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedRing
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open Filter NumberField Matrix
namespace ArtinSoluble.L.PatchedFamilies.PatchedComplexes
open ArtinGalois.Fam (Datum Arith IsForm LevelWeightDiamondAlgebra Sbr toBreveLevelRing extendedDifferential ActsBy)
open ArtinGalois.Z (Geo Lev Under)
open ArtinGalois.ZZ (complexGeometryAtModulus)
open Main.LayerFamilies (AuxiliaryFamilyStatements Arch)

variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {B : Z.Base J.p}
variable (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements) (hV : ArtinGalois.ZZ.TensoredComplexIsLevel) (fits : B.Fits) {W : ArtinGalois.Fam.BasicWeightData D} {C : ArtinGalois.Fam.Cx D c (ArtinGalois.Fam.RamifiedHeckeFunction D c W)} (sp : C.Spec2 W)
  (Λ : ArtinGalois.ZZ.WeightsAndLatticeBasis B c W) {star : Bool} {Mx : Set QPlace} (mx : ArtinGalois.ZZ.IsMixedPlaceSet D Mx)

abbrev geo (Mx) (rk : ℕ → ℕ) {S T} (mod : B.IsModulus star D.K.fixingSubgroup S T) : Geo B star Mx :=
  ⟨D.K, (IntermediateField.fixingSubgroup_antitone D.hEK).trans fits.E.ge, D.N, ⟨_, J.hp⟩, S, T, mod, Λ.k, _, isO c, Λ.nd, Λ.V, Λ.lat, rk⟩

include hF hM hV sp mx

set_option maxHeartbeats 2000000 in
theorem level {𝔊 : ArtinGalois.Fam.Loci D c} (eq : 𝔊 = C.loci) (ok : D.SatisfiesStandingConditions) {m n S T} (hq : D.β = m + 1 ∧ ArtinGalois.Z.deg D.K D.N = m + 1)
    (mod : B.IsModulus star D.K.fixingSubgroup S T) (off : ∀ v ∉ S, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ∃ (Lv : Lev (geo fits Λ Mx (𝔊.rk n) mod)) (y : Arith D → Lv.R →+* ℂ_[J.p]), ∀ n', n = n' → ∃ u : Lv.GradedEndomorphismCoordinates ℂ_[J.p] → Matrix (Fin (𝔊.rk n' (m + 1))) (Fin (𝔊.rk n' (m + 1))) (Sbr D c n'),
      (∀ e, Lv.Scal e → ArtinGalois.FA.IsMid (extendedDifferential 𝔊 n' m) (extendedDifferential 𝔊 n' (m + 1)) (u e)) ∧
      ∀ (χ : Arith D) φ (π : Z.Form), IsForm n' χ φ → χ.μ ^ J.p ^ n' = 1 ∧ χ.δ ^ J.p ^ n' = 1 → π.IsUnitaryFormOf φ →
        Lv.OccursInComplex (.id _) (y χ) π ∧ ∀ e s, Lv.Scal e → Lv.Acts (.id _) e (y χ) π s → ActsBy 𝔊 m n' (u e) χ φ s := by
  have ex : ∃ (Lv : Lev (geo fits Λ Mx (𝔊.rk n) mod)) (ι : Lv.R →+* Sbr D c n), (∀ r, ∃ s, toBreveLevelRing D c n s = ι r) ∧
      (∀ o : (geo fits Λ Mx (𝔊.rk n) mod).O, ∃ b : c.Br, b.1 = o ∧ ι (Lv.alg.algebraMap o) = algebraMap _ _ b) ∧ (∀ i, (Lv.C.d i).map ι = extendedDifferential 𝔊 n i) ∧
      ∀ w ∉ ArtinGalois.Z.auxiliaryObject₂ D.K S, ∀ k ≤ D.N, ∀ i, (Lv.Tm w k i).map ι = (𝔊.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w k)) i).map (toBreveLevelRing D c n) := by
    subst eq
    choose Lv e sur ker alg hd hT using hV J B D c W C Λ n n star Mx S T (geo fits Λ Mx 0 mod).le ⟨_, J.hp⟩ mod (isO c) ⟨fits.1, fits.2⟩ ok sp mx
      (by rwa [Set.union_eq_left.2 P_sub])
    choose b hb le bo using exists_ringHom_extending_completedUnramified D c n
    have ex : ∃ ι : Lv.R →+* Sbr D c n, ι.comp e = b := ⟨_, e.liftOfSurjective_comp sur ⟨b, ker.trans_le le⟩⟩
    choose ι hι using ex
    replace hb := hb.trans (congrArg DFunLike.coe hι.symm)
    exact ⟨Lv, ι, sur.forall.2 fun s => ⟨s, congrFun hb s⟩, fun o => let ⟨a, m, k⟩ := o.2; ⟨ArtinGalois.Fam.integersToCompletedUnramified c ⟨a, m⟩, k, (congrArg ι (alg ⟨a, m⟩ o k.symm)).symm.trans ((RingHom.congr_fun hι _).trans (bo _))⟩,
      fun i => (congrArg (Matrix.map · ι) (hd i)).trans (congrArg (C.d n i).map hb.symm),
      fun w a k b i => (congrArg (Matrix.map · ι) (hT w a k b i)).trans (congrArg (C.opT n _ i).map hb.symm)⟩
  choose Lv ι onto alg hd hT using ex
  choose u ch hu using exists_matrix Lv coefficientRing_le ι alg
  have iso := (hM.weights J D c).1.choose_spec.some
  choose ξ a b _ using (hM.weights J D c).2.2.2.1 1 1 .one .one
  have := (ArtinGaloisProofs.UnramifiedCoeffCharacters.exists_isEvalByCharacter (χ := ξ) (n := n) c iso (by rw [a]; exact one_pow _) (by rw [b]; exact one_pow _)).nonempty
  choose! g hg using fun χ : Arith D => ArtinGaloisProofs.UnramifiedCoeffCharacters.exists_isEvalByCharacter (χ := χ) (n := n) c iso
  refine ⟨Lv, fun χ => (g χ).comp ι, forall_eq'.2 ⟨(u · (m + 1)), fun e s => ?_, fun χ φ π fo ord is => ?_⟩⟩
  · rw [← hd, ← hd]; exact ⟨⟨_, (ch e s m).symm⟩, _, ch e s _⟩
  replace hg := hg χ ord.1 ord.2
  have fin : IsOfFinOrder χ.μ := isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos J.fp.out.pos n, ord.1⟩
  have wt := Λ.wts n χ φ π fo (m_zero hM c fin) is
  have hd' (g : Sbr D c n →+* ℂ_[J.p]) i : (Lv.C.d i).map (g.comp ι) = (extendedDifferential 𝔊 n i).map g := congrArg (Matrix.map · g) (hd i)
  have eig (g : Sbr D c n →+* ℂ_[J.p]) {f x} (ev : ArtinGalois.Fam.EvF (c := c) n χ φ f) (z : (extendedDifferential 𝔊 n (m + 1)).map g *ᵥ x = 0)
      (h : ∀ t, ∃ (k : ℕ) (y : _), (((𝔊.opT n t (m + 1)).map (toBreveLevelRing D c n)).map g - algebraMap _ ℂ_[J.p] (f t) • 1) ^ k *ᵥ x = (extendedDifferential 𝔊 n m).map g *ᵥ y) :
      x ∈ ArtinGalois.Z.Eig B.ι (.id _) S Lv.C Lv.Tm (m + 1) (g.comp ι) π := by
    refine ⟨by rwa [hd'], fun v hv w un j le => ?_⟩
    rw [wt.2.1] at le ⊢
    choose k y e using h (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))
    rw [← (eigen hM fits fo is ev un (off v hv w un)).2 j le, ← hT w (notMem_placeSet_of_under mod.finS hv un) j le (m + 1)] at e
    exact ⟨k, y, (congrArg (· *ᵥ y) (hd' g m)).trans e.symm⟩
  unfold Lev.OccursInComplex Lev.Acts Lev.E
  rw [show (geo fits Λ Mx (𝔊.rk n) mod).q = m + 1 from hq.2]
  constructor
  · choose f ev using ArtinGaloisProofs.f2_21pt.exists_evF (c := c) hM.ins.smo hM.weights fo (sph fo)
    refine ⟨(hu _ hg.1).1, ⟨wt, fun v hv => (eigen hM fits fo is ev (v := v) (w := Main.LayerFamilies.pl D.K v) rfl (off v hv (Main.LayerFamilies.pl D.K v) rfl)).1⟩, ?_⟩
    choose H C' e h0 _ using hF.up.spec J D c 𝔊 ok ⟨W, C, sp, eq⟩
    subst e
    choose x k using extend ℂ_[J.p] (ArtinGaloisProofs.F8E_7c.exists_generalizedEigenvector_of_occurs f C' (m + 1) (hq.1 ▸ (h0.form n χ φ f _ fin fo (sph fo) ev rfl).2.1))
    have {a b : ℕ} (M : Matrix (Fin a) (Fin b) (LevelWeightDiamondAlgebra D c n)) : (M.map (f.comp (algebraMap _ _))).map (algebraMap _ ℂ_[J.p]) = (M.map (toBreveLevelRing D c n)).map (g χ) :=
      Matrix.ext fun _ _ => (ArtinGaloisProofs.UnramifiedCoeffCharacters.evalByCharacter_toBr iso hg ev.1 _).symm
    simp only [this] at k
    exact ⟨x, eig _ ev k.1 k.2.2, by rw [ArtinGalois.Z.MatrixComplex₂.Bd, hd']; exact k.2.1⟩
  intro e s sc act g' f hg' ev x z h
  have : (g χ).comp ι = g'.comp ι := RingHom.ext fun r => by
    choose s e using onto r
    rw [RingHom.comp_apply, RingHom.comp_apply, ← e, ArtinGaloisProofs.UnramifiedCoeffCharacters.evalByCharacter_toBr iso hg ev.1, ArtinGaloisProofs.UnramifiedCoeffCharacters.evalByCharacter_toBr iso hg' ev.1]
  beta_reduce at act
  rw [this] at act
  choose y k using act x (eig g' ev z h)
  rw [hd', ← (hu g' hg'.1).2 e sc] at k
  exact ⟨y, k.symm⟩

theorem complexes (hA : Arch) {φ0} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor C.loci φ0} {L : LimitField J.p} {X : Z.Family B L 𝓕.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕) {S T : ℕ → Set QPlace}
    (mod : ∀ᶠ m in NatHyperfilter, B.IsModulus star D.K.fixingSubgroup (S m) (T m)) (sub : ∀ v, Place.ofSeq J.p v ∈ X.S₀ → ∀ᶠ m in NatHyperfilter, v m ∈ S m) :
    ∃ (j : ℕ → ℕ) (h : ∀ m, B.IsModulus star D.K.fixingSubgroup (S (j m)) (T (j m))) (Lv : ∀ m, Lev (geo fits Λ Mx (C.loci.rk (j m)) (h m)))
      (y : (𝓕.HeckeRingScalarExtension →+* Ultra ℂ_[J.p]) → ∀ m, (Lv m).R →+* ℂ_[J.p]), (∀ᶠ m in NatHyperfilter, j m = m) ∧
      (∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (Lv m).OccursInComplex (.id _) (y x m) (X.π x m)) ∧
      ∀ e : ∀ m, (Lv m).GradedEndomorphismCoordinates ℂ_[J.p], (∀ᶠ m in NatHyperfilter, (Lv m).Scal (e m)) → ∃ a, ∀ x ∈ X.pts, ∀ s : ℕ → ℂ_[J.p],
        (∀ᶠ m in NatHyperfilter, (Lv m).Acts (.id _) (e m) (y x m) (X.π x m) (s m)) → Ultra.HasLim s (x a) := by
  classical
  have off : ∀ᶠ n in NatHyperfilter, ∀ v ∉ S n, ∀ w, Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
    refine Ultrafilter.frequently_iff_eventually.1 fun h => ?_
    have : Nonempty QPlace := ⟨B.inducedPlace 1⟩
    choose v h using skolem.1 (h.mono fun _ => not_forall.1)
    by_cases m : Place.ofSeq J.p v ∈ X.S₀
    · choose n a b using (h.and (sub v m)).exists
      exact a fun k => (k b).elim
    choose n a b using (h.and ((hX.level v (fun n => Main.LayerFamilies.pl D.K (v n)) fun _ => rfl).1.1 m)).exists
    exact a fun _ w u => by rwa [show w = Main.LayerFamilies.pl D.K (v n) from IsDedekindDomain.HeightOneSpectrum.ext u]
  have pick {P : ℕ → Prop} (h : ∀ᶠ n in NatHyperfilter, P n) : ∃ j : ℕ → ℕ, (∀ n, P (j n)) ∧ ∀ᶠ n in NatHyperfilter, j n = n :=
    let ⟨k, _⟩ := h.exists; ⟨fun n => if P n then n else k, fun n => by dsimp only; split_ifs <;> assumption, h.mono fun _ h => if_pos h⟩
  choose j hj ej using pick (mod.and off)
  choose m hq using deg_eq D
  choose Lv y H using fun n => level hF hM hV fits sp Λ mx rfl 𝓕.ok.1 hq (hj n).1 (hj n).2
  have : Nonempty (Arith D) := ⟨𝓕.χ0⟩
  choose! χ hχ using hX.forms
  choose x' Fs ext app is using hχ
  choose! u mid act using fun n => H n n
  have ev x (h : x ∈ X.pts) := ej.and (((app x h).2.1.choose_spec.1.mono fun _ => And.left).and ((orders hM c (app x h).1.2.1).and (is x h)))
  refine ⟨j, fun n => (hj n).1, Lv, fun x n => y n (χ x), ej, fun x h => (ev x h).mono fun n k => (act n k.1 _ _ _ k.2.1 k.2.2.1 k.2.2.2).1, fun e sc => ?_⟩
  choose a ha _ using (hF.f8_1 J D c _ φ0 𝓕 m hq.1 (fun n => u n (e n)) ((ej.and sc).mono fun n k => ⟨mid n k.1 _ k.2, fun χ φ fo a b => by
    choose π is using exists_is hA fo
    choose o h using act n k.1 χ φ π fo ⟨a, b⟩ is
    exact (k.2.2.2 _ _ o).imp fun s => h _ s k.2⟩)).1
  refine ⟨a, fun x h s ac => ha _ _ _ x s (app x h) (ext x h) ?_⟩
  filter_upwards [ev x h, sc, ac] with n k
  exact (act n k.1 _ _ _ k.2.1 k.2.2.1 k.2.2.2).2 _ _

end ArtinSoluble.L.PatchedFamilies.PatchedComplexes
