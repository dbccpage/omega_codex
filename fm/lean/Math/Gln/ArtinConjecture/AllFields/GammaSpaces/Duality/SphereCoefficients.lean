import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.ZigzagDegree
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalWittVectors.Defs
open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicTopology AlgebraicTopology.DoldKan ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A 𝕜 Λ : Type} [CommGroup A] [CommRing 𝕜] [CommRing Λ] {N i : ℕ} {χ : A →* Λ}

variable (A N) in
def ball : Space A :=
  quot (cells A A N) (fun _ x y => dm _ x < N ∧ dm _ y < N) (fun θ _ _ h => ⟨(simplexDim_map_le θ _).trans_lt h.1, (simplexDim_map_le θ _).trans_lt h.2⟩)
    fun _ a x y h => ⟨(simplexDim_smul (X := cells A A N) a x).trans_lt h.1, (simplexDim_smul (X := cells A A N) a y).trans_lt h.2⟩

lemma ball_stuck [Nontrivial A] (h : i < N) (y : (ball A N).V _⦋i⦌) : Stuck A y := by
  obtain ⟨y⟩ := y
  have {Z : SSet.{0}} (y : Z _⦋i⦌) : dm Z y < N := lt_of_le_of_lt (Nat.sInf_le ⟨𝟙 _, y, by simp⟩) h
  exact (exists_ne 1).imp fun a ha => ⟨ha, Quot.sound ⟨this _, this _⟩⟩

lemma ball_PInfty (χ : A →* Λ) (h : N < i) : (PInfty (X := (linearize χ).obj (ball A N))).f i = 0 := by
  refine ModuleCat.hom_ext (gen_ext (n := op ⦋i⦌) fun y => ?_)
  obtain ⟨α, x, rfl⟩ : ∃ (α : op ⦋N⦌ ⟶ op ⦋i⦌) (x : _), (ball A N).V.map α x = y := by
    obtain ⟨a, α⟩ := y
    exact ⟨α, Quot.mk _ (a, 𝟙 _), congrArg (Quot.mk _) (Prod.ext rfl (Category.id_comp α))⟩
  rw [← map_gen]
  exact ConcreteCategory.congr_hom (degeneracy_comp_PInfty ((linearize χ).obj (ball A N)) i α.unop
    fun _ => h.not_ge (SimplexCategory.len_le_of_mono α.unop :)) _

lemma ball_differential_eq_zero [Nontrivial A] (hχ : Faithful χ) : dd ((linearize χ).obj (ball A N)) (N + 1) N = 0 := by
  have : (PInfty (X := (linearize χ).obj (ball A N))).f N = 𝟙 _ := by
    rcases N with _ | N
    · rfl
    have z : IsZero ((linearize χ).obj (ball A (N + 1)) _⦋N⦌) :=
      (IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (gen_ext fun y => gen_stuck hχ (ball_stuck N.lt_succ_self y)))
    exact (Category.id_comp _).symm.trans 
      (HigherFacesVanish.comp_P_eq_self (X := (linearize χ).obj (ball A (N + 1))) (n := N) (q := N + 1) (φ := 𝟙 _) fun _ _ => z.eq_of_tgt _ _)
  have c := (PInfty (X := (linearize χ).obj (ball A N))).comm (N + 1) N
  rw [this, ball_PInfty χ N.lt_succ_self, zero_comp, Category.comp_id] at c
  exact c.symm

lemma ball_top (χ : A →* Λ) (N : ℕ) : ∃ (φ : (linearize χ).obj (ball A N) _⦋N⦌ →ₗ[Λ] Λ) (y : _), φ (gen χ y) = 1 := by
  classical
  obtain ⟨φ, h⟩ := exists_gen χ (Y := ball A N) (n := op ⦋N⦌) (V := Λ) (Quot.lift (fun x => if Epi x.2.unop then χ x.1 else 0)
    fun x y h => (if_neg ((dm_cells_lt_iff_not_epi x).1 h.1)).trans (if_neg ((dm_cells_lt_iff_not_epi y).1 h.2)).symm) <| by
      rintro a ⟨b, α⟩
      change (if Epi α.unop then χ (a * b) else 0) = χ a • if Epi α.unop then χ b else 0
      simp
  exact ⟨φ, Quot.mk _ (1, 𝟙 _), (h _).trans ((if_pos (inferInstanceAs (Epi (𝟙 ⦋N⦌)))).trans (map_one χ))⟩

lemma isZero_of_PInfty (σ : 𝕜 →+* Λ) {L : SimplicialModule₂ Λ} (h : (PInfty (X := L)).f i = 0) {P} {f : P ⟶ (Res σ).obj L} (hf : IsSimplicialQuasiIso f) :
    IsZero ((hg i).obj P) := by
  have z : IsZero ((AlternatingFaceMapComplex.obj L).homology i) := by
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id, ← (homotopyPInftyToId L).homologyMap_eq, homologyMap_congr _ 0 h,
      HomologicalComplex.homologyMap_zero]
  have := (ConcreteCategory.isIso_iff_bijective _).2 ((quasiIso_iff_bijective_homology f).1 hf i)
  exact ((ModuleCat.restrictScalars σ).map_isZero z).of_iso (asIso ((hg i).map f) ≪≫
    (HomologicalComplex.homologyFunctor _ _ i).mapIso ((alternatingFaceMapComplexMapIso (ModuleCat.restrictScalars σ)).app L).symm ≪≫
    (homologyExactIso (ModuleCat.restrictScalars σ) _ i).app (AlternatingFaceComplex.obj L))

variable (𝕜) in
lemma exists_bottom {E E' : GSp} (h : ∀ i < N, ∀ K (x : GammaElement E (op ⦋i⦌) K), basePointUnder x = x) (f : E ⟶ E') (x : GammaElement E (op ⦋N⦌) .one) :
    ∃ c r, Cls c r ∧ ((toLin 𝕜).app E').app _ c = lm 𝕜 (ap f x) := by
  obtain ⟨c, hc⟩ : ∃ c, ((toLin 𝕜).app E).app _ c = lm 𝕜 x := by
    obtain ⟨n, z, a, rfl⟩ := GammaSet₂.exists_gam (E _⦋N⦌) x
    exact ⟨stableChainGenerator 𝕜 ⟨(Functor.const _).obj n, z, a⟩, (lin_map_mk 𝕜 _ _).trans (congrArg (fun z => lm 𝕜 (gm a z)) (gm_id (E := E) z))⟩
  have nat {E'} (f : E ⟶ E') (c) : ((toLin 𝕜).app E').app (op ⦋N⦌) (((stableSimplicialChains 𝕜).map f).app _ c) = ((sl 𝕜).map f).app _ (((toLin 𝕜).app E).app _ c) :=
    congrArg (·.app (op ⦋N⦌) c) ((toLin 𝕜).naturality f)
  obtain ⟨r, hr⟩ := exists_cls (x := c - ((stableSimplicialChains 𝕜).map (nullEndomorphism E)).app _ c) fun j hj => by
    have : ((stableSimplicialChains 𝕜).map (nullEndomorphism E)).app (op ⦋j⦌) = 𝟙 _ := stableChain_hom_ext_mk fun c =>
      (map_app_stableChainMk 𝕜 _ c).trans (congrArg (fun x => stableChainMk 𝕜 (X := E) (n := op ⦋j⦌) ⟨c.1, x, c.2.2⟩) (h j (by omega) _ c.2.1))
    rw [map_sub, dd_app_comm, this]; exact sub_self _
  refine ⟨_, _, hr.map ((stableSimplicialChains 𝕜).map f), ?_⟩
  rw [nat, map_sub, nat, hc, app_lm, show ap (nullEndomorphism E) x = basePointUnder x from rfl, lm_nul_eq_zero, sub_zero, app_lm]

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] (S : WittSphere p κ) (Q : Fib)

local notation "𝕎" => WittVector p κ

def wittAct : Action GSp κˣ := Action.FunctorCategoryEquivalence.inverse.obj S.X

lemma exists_wittForm (q : 𝕎 →+* Λ) : ∃ w : (sl Λ).obj (wittAct S).V ⟶ 𝟙_ (SimplicialModule₂ Λ), IsEquivariantForm₄ ((q : 𝕎 →* Λ).comp (teich p κ)) w ∧
    ∀ n x, w.app n (lm Λ x) = q (S.w n x) := by
  choose g hg using fun n => exists_lm Λ (E := (wittAct S).V) (n := n) (fun x => q (S.w n x))
    fun x => (congrArg q (S.w_add n x)).trans (map_add _ _ _)
  exact ⟨mkForm g fun m n θ x => (hg n _).trans ((congrArg q (S.w_map θ x)).trans (hg m x).symm),
    fun n a x => (hg n _).trans ((congrArg q (S.w_act a n x)).trans ((map_mul q _ _).trans (congrArg (_ * ·) (hg n x).symm))), hg⟩

lemma quasiIso_hurewicz_witt {m : ℕ} (hm : m = p ^ 1) (σ : ZMod m →+* κ) {w : (sl κ).obj (wittAct S).V ⟶ 𝟙_ (SimplicialModule₂ κ)}
    (h : ∀ n x, w.app n (lm κ x) = WittVector.constantCoeff (S.w n x)) : IsSimplicialQuasiIso (hur σ w) := by
  subst hm
  obtain ⟨ε, h1, h2⟩ := S.quasiIso 1 ((ModuleCat.restrictScalars σ).obj (.of κ κ)) (WittVector.constantCoeff : 𝕎 →+* κ).toAddMonoidHom
    (fun x => ⟨WittVector.teichmuller p (R := κ) x, rfl⟩) fun x => by
      rw [pow_one (p : 𝕎), ← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff]; rfl
  have := quasiIso_resolvedToUnderivedChains (ZMod (p ^ 1)) S.flat
  have : IsSimplicialQuasiIso ((resolvedToUnderivedChains _).app _ ≫ ε) := by unfold IsSimplicialQuasiIso; rw [Functor.map_comp]; infer_instance
  obtain rfl : ε = Functor.whiskerLeft _ (linRestrict σ) ≫ (Res σ).map w := NatTrans.ext <| funext fun n => lin_hom_ext fun x =>
    (h2 n x).trans ((h n x).symm.trans (congrArg (w.app n) (linRestrict_mk σ x).symm))
  exact this

lemma exists_unit (n) : ∃ x, IsUnit (S.w n x) := by
  by_contra! H
  let σ := ZMod.castHom (dvd_refl p) κ
  obtain ⟨w, -, h⟩ := exists_wittForm S WittVector.constantCoeff
  have z : w.app (op ⦋0⦌) = 0 := ModuleCat.hom_ext <| lm_ext fun x => (h _ x).trans <| by_contra fun e =>
    H _ ((congrArg IsUnit (S.w_map (SimplexCategory.const n.unop ⦋0⦌ 0).op x)).mpr (WittVector.isUnit_of_coeff_zero_ne_zero (k := κ) (S.w _ x) e))
  obtain ⟨r, hr⟩ := exists_cls (P := (Res σ).obj (𝟙_ (SimplicialModule₂ κ))) (N := 0) (x := (1 : κ)) (by simp)
  obtain ⟨r, rfl⟩ := ((quasiIso_iff_bijective_homology _).1 (quasiIso_hurewicz_witt S (pow_one p).symm σ h) 0).2 r
  obtain ⟨x, hx⟩ := exists_cycle r
  obtain ⟨y, e⟩ := hr.unique (hx.map _)
  have h1 : (hur σ w).app _ x = 0 := ConcreteCategory.congr_hom z _
  have h2 (y : κ) : ∑ i : Fin 2, (-1 : ℤ) ^ i.1 • y = 0 := by simp
  rw [h1, add_zero] at e
  exact one_ne_zero (α := κ) (e.trans ((differential_eq_alternating_sum y).trans (h2 y)))

variable (N) in
abbrev coef : Action SimplicialGammaGroup κˣ := Q.on.obj (smash (ball κˣ N) (wittAct S))

lemma Faithful.map {W : Type} [CommRing W] {χ : A →* W} (h : Faithful χ) (q : W →+* Λ) : Faithful ((q : W →* Λ).comp χ) :=
  fun a ha => by simpa using (h a ha).map q

lemma exists_coefForm (hχ : Faithful χ) {E : Action GSp A} {w : (sl Λ).obj E.V ⟶ 𝟙_ (SimplicialModule₂ Λ)} (hw : IsEquivariantForm₄ χ w) (Y : Space A) :
    ∃ w' : (sl Λ).obj (un.obj (Q.on.obj (smash Y E))).V ⟶ (linearize χ).obj Y, IsEquivariantForm₄ χ w' ∧
      (∀ n y x (t : Λ), w.app n (lm Λ x) = t → w'.app n (lm Λ (ap (Q.into _).hom (pair y x))) = t • gen χ y) ∧
      ∀ (𝕜 : Type) [CommRing 𝕜] (σ : 𝕜 →+* Λ), IsSimplicialQuasiIso (hur σ w) → IsSimplicialQuasiIso (hur σ w') := by
  obtain ⟨w', h1, h2⟩ := Q.extends χ _ _ _ ((hw.smash hχ Y).comp (ρ_ _).hom)
  refine ⟨w', h1, fun n y x t e => ?_, fun 𝕜 _ σ h =>
    (IsSimplicialQuasiIso.square (hurewicz_naturality σ h2).symm (Q.isEqv 𝕜 _) (.iso ((Res σ).mapIso (ρ_ _)))).1 (quasiIso_hurewicz_smashForm σ hχ hw h Y)⟩
  rw [← app_lm, ← ModuleCat.comp_apply, ← NatTrans.comp_app, h2, NatTrans.comp_app, ModuleCat.comp_apply, smashForm_pair, e]; rfl

lemma coef_high (h : N < i) : IsZero ((H (ZMod p) i).obj (un.obj (coef N S Q)).V) := by
  obtain ⟨w, h1, h2⟩ := exists_wittForm S WittVector.constantCoeff
  obtain ⟨w', -, -, h3⟩ := exists_coefForm Q (Faithful.map faithful_teich _) h1 (ball κˣ N)
  exact isZero_of_PInfty _ (ball_PInfty _ h) (h3 _ _ (quasiIso_hurewicz_witt S (pow_one p).symm (ZMod.castHom dvd_rfl κ) h2))

local instance wittComplete : IsAdicComplete (IsLocalRing.maximalIdeal 𝕎) 𝕎 := by
  rw [(WittVector.irreducible p).maximalIdeal_eq]; infer_instance

variable [Nontrivial κˣ]

lemma nul_eq_self_smash_ball {E : Action GSp κˣ} (h : i < N) (K) : ∀ x : GammaElement (smash (ball κˣ N) E).V (op ⦋i⦌) K, basePointUnder x = x :=
  pair_ind fun y e => pair_stuck (ball_stuck h y) e

lemma coef_low (h : i < N) : IsZero ((H ℤ i).obj (un.obj (coef N S Q)).V) := isZero_of_eqv (Q.isEqv ℤ _) (isZero_homology_of_forall_nul_eq ℤ (nul_eq_self_smash_ball h))

theorem coef_mu {X Y : Space κˣ} (hX : X.V.HasDimensionLT N) (hY : FiniteCoh ((chains (teich p κ)).obj Y)) :
    IsEqv (ZMod p) (mu X Y (coef N S Q) Q) := by
  obtain ⟨w, h1, h2⟩ := exists_wittForm S WittVector.constantCoeff
  obtain ⟨w', hw, -, h3⟩ := exists_coefForm Q (Faithful.map faithful_teich _) h1 (ball κˣ N)
  have d := dom_of_finiteCoh faithful_teich hY (𝟙 _) (WittVector.irreducible p) 0 WittVector.constantCoeff
    (fun x => ⟨WittVector.teichmuller p x, rfl⟩) (by simp [WittVector.ker_constantCoeff])
  exact isEqv_mu Q (Q.special _) (d.small _ (Faithful.map faithful_teich _) hw (h3 _ _ (quasiIso_hurewicz_witt S (pow_one p).symm (ZMod.castHom dvd_rfl κ) h2)))
    (fun i h => ⟨coef_low S Q h, isZero_of_eqv (isEqv_smash Y (Q.isEqv ℤ _))
      (isZero_homology_of_forall_nul_eq ℤ fun K => pair_ind fun y x => congrArg (pair y) (nul_eq_self_smash_ball h K x))⟩) fun _ => simplexDim_lt_of_hasDimensionLT hX

variable (N) in
theorem coef_degree : ∃ (r : (H ℤ N).obj (un.obj (coef N S Q)).V) (l : (H ℤ N).obj (un.obj (coef N S Q)).V →+ 𝕎),
    ∀ (X : Space κˣ) (F : X ⟶ X), X.V.HasDimensionLT N → FiniteCoh ((chains (teich p κ)).obj X) → ∀ (Z : GSp) (g : _ ⟶ Z) s, IsEqv (ZMod p) s →
      (∀ k : GSp ⥤ ModuleCat.{0} ℤ, (∀ X Y (f : X ⟶ Y), IsEqv ℤ f → IsIso (k.map f)) → k.map (mu X X (coef N S Q) Q ≫ g) = k.map (eval _ F ≫ s)) →
      ∀ a r' y, (H ℤ N).map (unit X _ Q ≫ g) r = (H ℤ N).map s r' + p ^ (a + 1) • y → (p : 𝕎) ^ (a + 1) ∣ l r' - lefschetzNumber ((chains (teich p κ)).map F) := by
  obtain ⟨w, h1, h2⟩ := exists_wittForm S (.id _)
  obtain ⟨w', hw, h3, -⟩ := exists_coefForm Q faithful_teich h1 (ball κˣ N)
  obtain ⟨φ, y, hy⟩ := ball_top (teich p κ) N
  obtain ⟨(x : GammaElement (wittAct S).V _ _), u, hu⟩ := exists_unit S (op ⦋N⦌)
  obtain ⟨c, c1, c2⟩ := exists_cocycle ℤ ((u⁻¹).1 • φ ∘ₗ (w'.app _).hom).toAddMonoidHom fun y => by
    simp [← dd_app_comm, ball_differential_eq_zero (faithful_teich (p := p) (κ := κ))]
  obtain ⟨l, hl⟩ := exists_onCls (.mk' (fun x => c (((toLin ℤ).app _).app _ x)) (by simp)) fun y => (congrArg c (dd_app_comm _ _ _ y).symm).trans (c2 _)
  obtain ⟨z, r, hr, e⟩ := exists_bottom ℤ (fun _ => nul_eq_self_smash_ball) (Q.into _).hom (pair y x)
  have one : l r = 1 := (hl z r hr).trans <| (congrArg c e).trans <| by simp [c1, h3 _ y x u ((h2 _ x).trans hu.symm), hy]
  refine ⟨r, l, fun X F hX hf Z g s hs sq a r' y h => ?_⟩
  obtain ⟨Λ, _, q, hq, hk⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (q : 𝕎 →+* Λ), Function.Surjective q ∧ RingHom.ker q = .span {(p : 𝕎) ^ (a + 1)} :=
    ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have h0 : (p : Λ) ^ (a + 1) = 0 := by simpa using hk.ge (Ideal.mem_span_singleton_self _)
  have := degree_eq (Int.castRingHom Λ) q (by simp) (pow_pos (Fact.out : p.Prime).pos _) (by simpa using h0) faithful_teich Q
    (dom_of_finiteCoh faithful_teich hf F (WittVector.irreducible p) a q hq hk) c c2 (fun a x => by simp [c1, hw _ a x, mul_left_comm])
    ((coef_mu S Q hX hf).of_nilpotent Λ ⟨_, h0⟩) (hs.of_nilpotent Λ ⟨_, h0⟩) sq l hl h
  rw [← Ideal.mem_span_singleton, ← hk, RingHom.sub_mem_ker_iff]
  exact this.trans (by rw [one, map_one, mul_one])

end ArtinAllFields.GammaSpaceModel.Dual
