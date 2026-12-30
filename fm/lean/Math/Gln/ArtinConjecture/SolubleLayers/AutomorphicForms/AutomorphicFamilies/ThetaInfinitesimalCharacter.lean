import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.UniformThetaBounds
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.CapelliIntegral
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.AdelicModel

noncomputable section
open MeasureTheory Matrix NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sp ArtinGalois.FieldTowers

namespace ArtinSoluble.X.Fr.InfP
open RamanujanSelberg.AdelicModelIsomorphism (co sn)
open A12.DefiniteUnitaryTraceFormula (ad_ext co_conj sn_conj_eq_star)

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ} (g : GlobalChoices k) (w : InfinitePlace k) {s x y : RamanujanSelberg.G k N}

def pr : RamanujanSelberg.G k N →* GL (Fin N) ℂ := GeneralLinearGroup.map (co ⟨w, IsTotallyComplex.isComplex w⟩)
def fp : RamanujanSelberg.G k N →* GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := GeneralLinearGroup.map sn

theorem gl_ext (a : ∀ w, pr w x = pr w y) (b : fp x = fp y) : x = y :=
  Units.ext (Matrix.ext fun i j => ad_ext (fun w => congrArg (·.val i j) (a w.1)) (congrArg (·.val i j) b))

theorem map_emb {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ι : A →ₙ+* B) (f : B →+* C) (h : GL (Fin N) A) (i j) :
    ((RamanujanSelberg.emb ι h).map f).val i j = (1 : Matrix _ _ C) i j + f (ι ((h.val - 1) i j)) := (f.map_add _ _).trans (by simp [one_apply])

theorem pr_jC_eq_ite (v) (h : GL (Fin N) ℂ) : pr v (complexPlaceInclusion₂ w h) = if v = w then h else 1 := Units.ext (Matrix.ext fun i j => (map_emb _ _ h i j).trans (by
  change _ + ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v) (Pi.single (M := fun w : InfinitePlace k => w.Completion) w _ v) = _
  split_ifs with e
  · subst e; rw [Pi.single_eq_same, RingEquiv.apply_symm_apply]; simp
  · simp [e]))

theorem finitePart_complexPlaceEmbed (h : GL (Fin N) ℂ) : fp (complexPlaceInclusion₂ w h) = 1 := Units.ext (Matrix.ext fun i j => (map_emb _ _ h i j).trans (add_zero _))
theorem pr_bar_eq_conj : pr w (g.bar x) = RamanujanSelberg.cj N (pr w x) := Units.ext (Matrix.ext fun _ _ => co_conj g.hc _ _)
theorem fp_bar : fp (g.bar x) = (fp x).map (starRingEnd _) := Units.ext (Matrix.ext fun _ _ => sn_conj_eq_star g.hc _)

theorem bar_bar : g.bar (g.bar x) = x := Units.ext (Matrix.ext fun i j => show g.c (g.c (x.val i j)) = _ from
  ad_ext (fun _ => by simp only [co_conj g.hc, star_star]) (by simp only [sn_conj_eq_star g.hc, star_star]))

theorem act_mul : g.act s (x * y) = g.act (g.act s x) y := by simp only [GlobalChoices.act, GlobalChoices.bar, map_mul]; group

theorem mem_symmetricSpace_act₂ (h : g.InAdelicSymmetricSpace s) (x) : g.InAdelicSymmetricSpace (g.act s x) := by
  have a := bar_bar g (x := x)
  have b := eq_inv_of_mul_eq_one_right h
  unfold GlobalChoices.bar at a b
  simp only [GlobalChoices.InAdelicSymmetricSpace, GlobalChoices.act, GlobalChoices.bar, map_mul, map_inv, a, b]; group

def Side (τ : k →+* ℂ) (c : GL (Fin N) ℂ →* GL (Fin N) ℂ) : Prop := c = .id _ ∧ τ = w.embedding ∨ c = RamanujanSelberg.cj N ∧ τ = (starRingEnd ℂ).comp w.embedding

theorem exists_side {τ : k →+* ℂ} (e : w.Completion ≃+* ℂ) (ct : Continuous e) (h : ∀ x : k, e (algebraMap k _ x) = τ x) :
    ∃ c, Side (N := N) w τ c ∧ ∀ h, RamanujanSelberg.infinitePlaceEmbedding w e h = complexPlaceInclusion₂ w (c h) := by
  let f := ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
  have b : ∀ x : k, f (algebraMap k _ x) = w.embedding x := fun x => extensionEmbedding_coe w _
  obtain a | a := Complex.ringHom_eq_id_or_conj_of_continuous (f := (f.symm.trans e).toRingHom)
    (ct.comp (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous)
  · obtain rfl : e = f := RingEquiv.ext fun x => by simpa using RingHom.congr_fun a (f x)
    exact ⟨_, .inl ⟨rfl, RingHom.ext fun x => by rw [← h, b]⟩, fun _ => rfl⟩
  obtain rfl : e = f.trans starRingAut := RingEquiv.ext fun x => by simpa using RingHom.congr_fun a (f x)
  refine ⟨_, .inr ⟨rfl, RingHom.ext fun x => (h x).symm.trans (congrArg star (b x))⟩, fun h => Units.ext (Matrix.ext fun i j => ?_)⟩
  have : star ((h.val - 1) i j) = ((RamanujanSelberg.cj N h).val - 1) i j := by simp [RamanujanSelberg.cj, one_apply]
  let ι : ℂ → RamanujanSelberg.Ad k := fun z => (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (f.symm z), 0)
  exact congrArg ((1 : Matrix _ _ (RamanujanSelberg.Ad k)) i j + ι ·) this

theorem eig_arch {l κ} {Φa : RamanujanSelberg.G k N → ℂ} (a : ArtinGalois.SliceCentralCharacter.Arch l κ Φa) (cj : ∀ τ, l ((starRingEnd ℂ).comp τ) = (l τ).map Neg.neg) {τ c} (sd : Side w τ c)
    (hs : g.InAdelicSymmetricSpace s) (z : ℂ) : Eig c ((l τ).map Int.cast) fun h => Φa (g.act s (complexPlaceInclusion₂ w h)) * z := by
  obtain ⟨x, Φ, v, e, H⟩ := a
  replace e : ∀ s, Φa s = x * ∏ w, Φ w (pr w s).val := e
  obtain ⟨⟨m, -, em, ps⟩, -, sm, ⟨μ, _, -, int⟩, -⟩ := H w
  obtain ⟨a, ha⟩ := hilbert90 (s := (pr w s).val) (show (pr w s * RamanujanSelberg.cj N (pr w s)).val = 1 by rw [← pr_bar_eq_conj g, ← map_mul, hs, map_one]; rfl)
  replace ha : a * pr w s = RamanujanSelberg.cj N a := Units.ext ha
  have ev : ∀ z, Eig c ((l τ).map Int.cast) fun h => z * v w h.val := fun z => by
    have := eig_id_and_eig_conj (f := fun h => z * v w h.val) m (AutomorphicRepresentationsGL.Loc.smoothG_smul z ⟨v w, by simp only [isUnit_iff_ne_zero] at sm; exact sm, fun _ => rfl⟩) fun b h t =>
      (congrArg (z * ·) (ps b.val h.val t (isUnits_det_units b) (isUnits_det_units h))).trans (mul_left_comm _ _ _)
    rw [em, ← cj] at this
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := sd
    exacts [this.1, this.2]
  have : BorelSpace (orthogonalGroup (Fin N) ℝ) := ⟨rfl⟩
  have : CompactSpace (orthogonalGroup (Fin N) ℝ) := isCompact_iff_compactSpace.1 ((isCompact_closedBall (0 : ℝ) 1).matrix.of_isClosed_subset
    isClosed_unitary fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j))
  have := ((ev (z * x * ∏ u ∈ {w}ᶜ, Φ u (pr u s).val)).compact (μ := μ) (sd.imp And.left And.left)
    (o := fun o => GeneralLinearGroup.map (algebraMap ℝ ℂ) (Unitary.toUnits o)) (continuous_subtype_val.matrix_map Complex.continuous_ofReal)).left a
  refine (congrArg (Eig c _) (funext fun h => ?_)).mp this
  have e₁ : pr w (g.act s (complexPlaceInclusion₂ w h)) = (a * h)⁻¹ * RamanujanSelberg.cj N (a * h) := by simp only [GlobalChoices.act, map_mul, map_inv, pr_bar_eq_conj, pr_jC_eq_ite, if_true, ← ha]; group
  have e₂ : ∀ u ∈ ({w}ᶜ : Finset _), Φ u (pr u (g.act s (complexPlaceInclusion₂ w h))).val = Φ u (pr u s).val := by simp +contextual [GlobalChoices.act, pr_bar_eq_conj, pr_jC_eq_ite]
  rw [integral_const_mul, e, Fintype.prod_eq_prod_compl_mul w, Finset.prod_congr rfl e₂, e₁, mul_comm _ z, ← mul_assoc, ← mul_assoc]
  exact congrArg (_ * ·) ((int _ (isUnits_det_units (a * h))).symm.trans (by rw [← coe_units_inv]; rfl))

theorem eig_tsum {T : Type} [Countable T] {f : T → RamanujanSelberg.G k N → ℂ} {c l} (hc : c = .id _ ∨ c = RamanujanSelberg.cj N) (y) (e : ∀ s, Eig c l fun h => f s (y * complexPlaceInclusion₂ w h))
    (b : ∀ l C, IsCompact C → ∃ u : T → ℝ, Summable u ∧ ∀ s y, y ∈ C → ‖der l (f s) y‖ ≤ u s) : Eig c l fun h => ∑' s, f s (y * complexPlaceInclusion₂ w h) := by
  let _ : MeasurableSpace T := ⊤
  have ct : Continuous (complexPlaceInclusion₂ (r := N) w) := Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map
    (((continuous_single (A := fun w : InfinitePlace k => w.Completion) w).comp
      (isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.continuous).prodMk continuous_const)))
  have m : (fun s => ⟨_, (e s).1⟩) ∈ nice (n := N) (.count : Measure T) := mem_nice.2 fun L => ⟨fun _ => .of_discrete, fun C cp => by
    have d : ∀ s, (word L ⟨_, (e s).1⟩).1 = fun h => der (L.map (w, ·)) (f s) (y * complexPlaceInclusion₂ w h) := fun s => by
      induction L with
      | nil => rfl
      | cons a L ih =>
        refine (congrArg (AutomorphicRepresentationsGL.Loc.lD (basisMatrix₂ a)) ih).trans (funext fun h => congrArg (deriv · 0) (funext fun t : ℝ => ?_))
        simp only [map_mul, mul_assoc]; rfl
    obtain ⟨u, su, h⟩ := b (L.map (w, ·)) _ (cp.image (ct.const_mul y))
    simp only [d]
    exact ⟨u, integrable_count_iff.2 su.abs, fun s x m => h s _ ⟨x, m, rfl⟩⟩⟩
  exact (congrArg (Eig c l) (funext fun h => by rw [av, integral_countable (integ _ h)]; simp)).mp (capelliEigenfunction_familyIntegral ⟨_, m⟩ hc e)

end InfP
open InfP

theorem infExact (th : ArtinGalois.AutomorphicHeckeAnalysis.Sq.ThU) : ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
    ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
      ∀ (S : Sys T Tw n gc g κ O) t, TOk S t → ∀ i, ∀ τ : k →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ (fun z => g.θ (S.Φ i 0) (z * t⁻¹)) ((Tw.l τ).map Int.cast) := by
  intro a b c d k _ _ k' L K _ _ hS T gc bf g n O n1
  refine (th a b c d k k' L K hS T gc bf g n O n1).imp fun _ H κ le Tw eN S t ok i τ => ?_
  let w := InfinitePlace.mk τ
  refine ⟨fun e => ?_, fun e ct he => ?_⟩
  · have := mul_self_nonneg ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm.trans e .I)
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one] at this; linarith
  obtain ⟨c, sd, ej⟩ := exists_side (N := 2 * n + 1) w e ct he
  have : Countable k := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (GL (Fin (2 * n + 1)) k) := (Matrix.of.symm.injective.comp Units.val_injective).countable
  have : Countable (RationalGeneralLinear k (2 * n + 1)) := (MonoidHom.rangeRestrict_surjective _).countable
  have : Countable (g.RationalSymmetricSpaceModCenter (2 * n + 1)) := Quot.mk_surjective.countable
  have comm : ∀ z h, z * complexPlaceInclusion₂ w h * t⁻¹ = z * t⁻¹ * complexPlaceInclusion₂ w h := fun z h => by
    have : ∀ v, pr v t = 1 := fun v => Units.ext (Matrix.ext fun a b => by
      change ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v) ((t.val a b).1 v) = if a = b then 1 else 0
      rw [ok.2.1]; split_ifs
      exacts [map_one _, map_zero _])
    exact gl_ext (by simp [this]) (by simp [finitePart_complexPlaceEmbed])
  have key : ∀ y, Eig c ((Tw.l τ).map Int.cast) fun h => g.θ (S.Φ i 0) (y * complexPlaceInclusion₂ w h) := fun y => by
    refine eig_tsum w (f := fun (s : g.RationalSymmetricSpaceModCenter _) y => S.Φ i 0 (g.act s.out.1.1 y)) (sd.imp And.left And.left) y (fun s => ?_) (H κ le Tw eN S i 0 (by simp [IsSupportedOffS])).2
    have hs := mem_symmetricSpace_act₂ g s.out.2 y
    simp only [act_mul]
    generalize g.act s.out.1.1 y = s at hs
    obtain ⟨_, -, -, _, _, e, -⟩ := S.pure i 0 (by simp)
    have : ∀ h v, ArtinGalois.AutomorphicAnalyticInputs.cpt v (g.act s (complexPlaceInclusion₂ w h)) = ArtinGalois.AutomorphicAnalyticInputs.cpt v s := fun h v => Units.ext (Matrix.ext fun a b =>
      congrArg (·.val a b v) (show fp (g.act s (complexPlaceInclusion₂ w h)) = fp s by simp [GlobalChoices.act, fp_bar, finitePart_complexPlaceEmbed]))
    have : ∀ h, S.Φf i 0 (g.act s (complexPlaceInclusion₂ w h)) = S.Φf i 0 s := fun h => by
      refine (e _ (mem_symmetricSpace_act₂ g hs (complexPlaceInclusion₂ w h))).trans (.trans ?_ (e s hs).symm); simp only [this]
    exact (congrArg (Eig c _) (funext fun h => congrArg (S.Φa (g.act s (complexPlaceInclusion₂ w h)) * ·) (this h))).mpr (eig_arch g w S.arch Tw.conj sd hs _)
  change RamanujanSelberg.InfAt (RamanujanSelberg.infinitePlaceEmbedding w e) _ _
  refine ⟨by rw [Multiset.card_map, Tw.card, eN], fun z => ?_, fun u z => ?_⟩
  · simp only [ej, comm]
    obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := sd
    exacts [(key _).1, RamanujanSelberg.CapelliConjugation.smooth_comp_conjGL (key (z * t⁻¹)).1]
  have := (key (z * t⁻¹)).2 u 1
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_one] at this ⊢
  simpa only [ej, comm, one_mul, map_one, mul_one] using this

theorem theta_infinitesimalCharacter : ArtinGalois.AutomorphicHeckeAnalysis.Sq.InfinitesimalCharacterOfUniformTheta := fun th a b c d k _ _ k' L K _ _ hS T gc bf g n O n1 =>
  (infExact th a b c d k k' L K hS T gc bf g n O n1).imp fun _ H κ le Tw eN S t ok i τ => ⟨_, H κ le Tw eN S t ok i τ⟩

end ArtinSoluble.X.Fr
