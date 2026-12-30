import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ClopenPoints
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y Z : SmallScheme₂}
theorem DerivedArrowOver.comp_eq_comp_iff_of_base_congr {X Y Y' Z : SmallScheme₂} {n m n' m' k : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Y' ⟶ Z}
    {K : D Λ X} {L : D Λ Y} {L' : D Λ Y'} {M : D Λ Z} {φ : DerivedArrowOver f n K L} {ψ : DerivedArrowOver g m L M} {φ' : DerivedArrowOver f' n' K L'}
    {ψ' : DerivedArrowOver g' m' L' M} {fg₁ fg₂ : X ⟶ Z} (E : fg₁ = fg₂) (h₁ : f ≫ g = fg₁) (h₂ : f ≫ g = fg₂)
    (h₁' : f' ≫ g' = fg₁) (h₂' : f' ≫ g' = fg₂) (k₁ : n + m = k) (k₂ : n' + m' = k) :
    φ.comp ψ fg₁ k h₁ k₁ = φ'.comp ψ' fg₁ k h₁' k₂ ↔ φ.comp ψ fg₂ k h₂ k₁ = φ'.comp ψ' fg₂ k h₂' k₂ := by
  subst E; rfl
theorem bijective_restrict_of_isExt0 {j : U ⟶ X} [IsOpenImmersion j] {B₁' B₂' : D Λ U} {B₁ B₂ : D Λ X} {ε₁ : DerivedArrowOver j 0 B₁' B₁}
    {ε₂ : DerivedArrowOver j 0 B₂' B₂} (h₁ : ε₁.IsCartesianOfDegree) (h₂ : ε₂.IsExt0) {m : ℤ} (R : DerivedArrowOver (𝟙 X) m B₁ B₂ → DerivedArrowOver (𝟙 U) m B₁' B₂')
    (hR : ∀ v, (R v).comp ε₂ j m = ε₁.comp v j m) : Function.Bijective R := by
  constructor
  · intro v v' hvv'
    obtain ⟨a, -, hu⟩ := h₂.bij IsPullback.of_id_snd ε₁ h₁ m (R v)
    have e1 := hu v ((DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id j) _ _ _ _ _ _).2 (hR v).symm)
    have e2 := hu v' ((DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id j) _ _ _ _ _ _).2 (by rw [hvv']; exact (hR v').symm))
    exact e1.trans e2.symm
  · intro b
    obtain ⟨a, ha, -⟩ := h₂.bij IsPullback.of_id_snd ε₁ h₁ m b
    refine ⟨a, (h₂.1.bij (𝟙 U) j (by simp) m m (by simp) B₁').1 ?_⟩
    show (R a).comp ε₂ j m _ _ = b.comp ε₂ j m _ _
    rw [hR a]
    exact (DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id j) _ _ _ _ _ _).1 ha
def transferredTrace {j : U ⟶ X} {j' : U ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y} {hjp : j' ≫ p = j} {J : D Λ X}
    {e : DerivedArrowOver j 0 (done Λ U) J} (dJ : extensionByZeroPushData j j' p q hjp e) {Jd : D Λ Y} (ε : DerivedArrowOver (𝟙 Y) 0 Jd dJ.L) {N : ℤ}
    (trd : EtaleHypercohomology Jd N →ₗ[Λ] Λ) : EtaleHypercohomology J N →ₗ[Λ] Λ :=
  trd ∘ₗ ε.actLinearMap N N (by simp) ∘ₗ
    (LinearEquiv.ofBijective (dJ.φ.actLinearMap N N (by simp)) (dJ.hφ.acyc N N (by simp))).symm.toLinearMap ∘ₗ
    dJ.π.actLinearMap N N (by simp)
theorem transferredTrace_apply {j : U ⟶ X} {j' : U ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y} {hjp : j' ≫ p = j} {J : D Λ X}
    {e : DerivedArrowOver j 0 (done Λ U) J} (dJ : extensionByZeroPushData j j' p q hjp e) {Jd : D Λ Y} (ε : DerivedArrowOver (𝟙 Y) 0 Jd dJ.L) {N : ℤ}
    (trd : EtaleHypercohomology Jd N →ₗ[Λ] Λ) (w : EtaleHypercohomology J N) (wd : EtaleHypercohomology dJ.L N) (h : dJ.π.act w N = dJ.φ.act wd N) :
    transferredTrace dJ ε trd w = trd (ε.act wd N) := by
  have key : (LinearEquiv.ofBijective (dJ.φ.actLinearMap N N (by simp)) (dJ.hφ.acyc N N (by simp))).symm
      (dJ.π.actLinearMap N N (by simp) w) = wd := by
    rw [LinearEquiv.symm_apply_eq]; exact h
  simp only [transferredTrace, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, key]; rfl
theorem perfOn_transferredTrace [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    [QuasiCompact j'] {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q]
    (hq : UniversalPushforwardBaseChange Λ q) [Etale (j' ≫ q)] (hjp : j' ≫ p = j) {A : SmallScheme₂} {jd : A ⟶ Y} (c : U ⟶ A) (hc : c ≫ jd = j' ≫ q)
    {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0) {Jd : D Λ Y} {ed : DerivedArrowOver jd 0 (done Λ A) Jd}
    (hed : ed.IsExt0) {N : ℤ} (trd : EtaleHypercohomology Jd N →ₗ[Λ] Λ) (hperf : PerfOn (Set.range jd) trd)
    (dJ : extensionByZeroPushData j j' p q hjp e) (ε : DerivedArrowOver (𝟙 Y) 0 Jd dJ.L)
    (hε : DerivedArrowOver.viaEta dJ.η (((DerivedArrowOver.u c).comp ed (j' ≫ q) 0 hc).comp ε (j' ≫ q) 0) = DerivedArrowOver.id _) :
    PerfOn (Set.range j) (transferredTrace dJ ε trd) := by
  intro B a b _ _ hv i m hmi
  have hε₂ : (DerivedArrowOver.cartesianArrow j B).IsExt0 := ⟨DerivedArrowOver.cart_isCartesianOfDegree j B, hv⟩
  have : ((derivedEtalePullback Λ j).obj B).IsGE a := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree j B) a a (by simp)
  have : ((derivedEtalePullback Λ j).obj B).IsLE b := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree j B) b b (by simp)
  obtain ⟨d₂, hLa, hLb⟩ := exists_extensionByZeroPushData_isGE_isLE hp sq hq hjp a b hε₂
  have hvd : VanOn d₂.L (Set.range jd)ᶜ := by
    refine vanOn_of_isPush_of_vanOn_preimage hq d₂.hφ d₂.hB fun x hx => d₂.he.2 x ?_
    rintro ⟨u, hu⟩
    apply hx
    refine ⟨c u, ?_⟩
    rw [← hu, ← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply]
  have hP := hperf d₂.L a b hvd i m hmi
  let σ : EtaleHypercohomology B i ≃ₗ[Λ] EtaleHypercohomology d₂.L i := (LinearEquiv.ofBijective (d₂.π.actLinearMap i i (by simp))
    (d₂.hπ.acyc i i (by simp))).trans (LinearEquiv.ofBijective (d₂.φ.actLinearMap i i (by simp))
    (d₂.hφ.acyc i i (by simp))).symm
  have hσ : ∀ c : EtaleHypercohomology B i, d₂.π.act c i = d₂.φ.act (σ c) i := by
    intro c
    have := (LinearEquiv.ofBijective (d₂.φ.actLinearMap i i (by simp)) (d₂.hφ.acyc i i (by simp))).apply_symm_apply
      (d₂.π.act c i)
    exact this.symm
  choose R W hRW hact heta using fun v : DerivedArrowOver (𝟙 X) m J B => exists_arrow_between_pushforwards sq hjp he hε₂ dJ d₂ v
  let Φ : DerivedArrowOver (𝟙 X) m J B → DerivedArrowOver (𝟙 Y) m Jd d₂.L := fun v => ε.comp (W v) (𝟙 Y) m (by simp) (by simp)
  have F1 : ∀ v, transferredTrace dJ ε trd ∘ₗ v.actLinearMap i N hmi = (trd ∘ₗ (Φ v).actLinearMap i N hmi) ∘ₗ σ.toLinearMap := by
    intro v; ext c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [transferredTrace_apply dJ ε trd ((v.actLinearMap i N hmi) c) _ (hact v i N hmi c (σ c) (hσ c))]
    show trd (ε.act ((W v).act (σ c) N) N) = trd ((Φ v).act (σ c) N)
    rw [DerivedArrowOver.act_act (ef := 𝟙 Y) (a := N) (b := N) (d := m) ε (W v) (σ c) (by simp) hmi (by simp) (by simp)]
  have F2 : Function.Bijective Φ := by
    have hχ : ((DerivedArrowOver.u c).comp ed (j' ≫ q) 0 hc).IsCartesianOfDegree := (DerivedArrowOver.cst_isCartesianOfDegree _).comp hed.1 _ _
    have hΨ := IsEtaleShriek.bij d₂.hη hχ m
    rw [← Function.Bijective.of_comp_iff' hΨ]
    have : (fun a => DerivedArrowOver.viaEta d₂.η (((DerivedArrowOver.u c).comp ed (j' ≫ q) 0 hc).comp a (j' ≫ q) m)) ∘ Φ = R := by
      funext v
      simp only [Function.comp_apply, Φ]
      rw [← DerivedArrowOver.comp_assoc (ef := j' ≫ q) (fg := 𝟙 Y) (efg := j' ≫ q) (a := 0) (b := m) (c := m) _ ε (W v) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp), heta v _ 0 m (by simp), hε, DerivedArrowOver.id_comp]
    rw [this]
    exact bijective_restrict_of_isExt0 he.1 hε₂ R fun v => (hRW v).symm
  have e3 : (fun v : DerivedArrowOver (𝟙 X) m J B => (transferredTrace dJ ε trd ∘ₗ v.actLinearMap i N hmi : Module.Dual Λ (EtaleHypercohomology B i))) =
      (fun ℓ : Module.Dual Λ (EtaleHypercohomology d₂.L i) => ℓ ∘ₗ σ.toLinearMap) ∘
        (fun vd : DerivedArrowOver (𝟙 Y) m Jd d₂.L => (trd ∘ₗ vd.actLinearMap i N hmi : Module.Dual Λ (EtaleHypercohomology d₂.L i))) ∘ Φ := by
    funext v; exact F1 v
  rw [e3]
  refine Function.Bijective.comp ?_ (hP.comp F2)
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun ℓ => ℓ ∘ₗ σ.symm.toLinearMap, fun ℓ => ?_, fun ℓ => ?_⟩ <;> ext x <;> simp
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {U X Y Z : SmallScheme₂}
theorem pd1_norm_core [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {j : U ⟶ X} [IsOpenImmersion j] {j' : U ⟶ Z} [IsOpenImmersion j']
    [QuasiCompact j'] {p : Z ⟶ X} (hp : UniversalPushforwardBaseChange Λ p) (sq : IsPullback j' (𝟙 U) p j) {q : Z ⟶ Y} [IsProper q]
    (hq : UniversalPushforwardBaseChange Λ q) [Etale (j' ≫ q)] (hjp : j' ≫ p = j) {J : D Λ X} {e : DerivedArrowOver j 0 (done Λ U) J} (he : e.IsExt0)
    {Jd : D Λ Y} {χ : DerivedArrowOver (j' ≫ q) 0 (done Λ U) Jd} (hχ : χ.IsCartesianOfDegree) {N : ℤ} (trd : EtaleHypercohomology Jd N →ₗ[Λ] Λ)
    (dJ : extensionByZeroPushData j j' p q hjp e) (ε : DerivedArrowOver (𝟙 Y) 0 Jd dJ.L) (hε : DerivedArrowOver.viaEta dJ.η (χ.comp ε (j' ≫ q) 0) = DerivedArrowOver.id _)
    {V S : SmallScheme₂} (v : V ⟶ U) [IsOpenImmersion v] (y₀ : S ⟶ V) (y : S ⟶ U) (hy : y₀ ≫ v = y)
    [IsClosedImmersion (y ≫ j)] [IsClosedImmersion (y ≫ j')] [IsClosedImmersion (y ≫ j' ≫ q)]
    {P : D Λ V} (hP : Bdd P) {P' : D Λ X} {e' : DerivedArrowOver (v ≫ j) 0 P P'} (he' : e'.IsCartesianOfDegree)
    (hv' : VanOn P' (Set.range (y ≫ j))ᶜ) (b : DerivedArrowOver (𝟙 X) N J P') (c : EtaleHypercohomology P' 0)
    {Pd : D Λ Y} {θ : DerivedArrowOver (v ≫ j' ≫ q) 0 P Pd} (hθ : θ.IsCartesianOfDegree) (hvd : VanOn Pd (Set.range (y ≫ j' ≫ q))ᶜ)
    (bd : DerivedArrowOver (𝟙 Y) N Jd Pd) (cd : EtaleHypercohomology Pd 0) (th : DerivedArrowOver (𝟙 V) N (done Λ V) P)
    (E1 : ((DerivedArrowOver.u v).comp e (v ≫ j) 0).comp b (v ≫ j) N = th.comp e' (v ≫ j) N)
    (E2 : ((DerivedArrowOver.u v).comp χ (v ≫ j' ≫ q) 0).comp bd (v ≫ j' ≫ q) N = th.comp θ (v ≫ j' ≫ q) N)
    (E3 : e'.act c 0 = θ.act cd 0) : transferredTrace dJ ε trd (b.act c N) = trd (bd.act cd N) := by
  have w1 : y₀ ≫ v ≫ j = y ≫ j := by rw [← hy, Category.assoc]
  have w2 : y₀ ≫ v ≫ j' ≫ q = y ≫ j' ≫ q := by rw [← hy, Category.assoc]
  have c0 := DerivedArrowOver.cart_isCartesianOfDegree y₀ P
  have cj := DerivedArrowOver.cart_isCartesianOfDegree j P'
  have ch := DerivedArrowOver.cart_isCartesianOfDegree (j' ≫ q) Pd
  have hP' : Bdd P' := ((c0.comp he' (fg := y ≫ j) (k := 0) w1 (by simp)).isPush_closed hv').bdd (c0.bdd hP)
  have hε₂ : (DerivedArrowOver.cartesianArrow j P').IsExt0 := ⟨cj, fun x hx => hv' x fun ⟨s, hs⟩ => hx ⟨y s, by
    rw [← hs, Scheme.Hom.comp_apply]⟩⟩
  obtain ⟨d₂⟩ := nonempty_extensionByZeroPushData hp sq hq hjp (cj.bdd hP') hε₂
  have hvB : VanOn ((derivedEtalePullback Λ j).obj P') (Set.range y)ᶜ := fun x hx => VanOn.pull cj hv' x fun ⟨s, hs⟩ =>
    hx ⟨s, j.isOpenEmbedding.injective (by rw [← hs, Scheme.Hom.comp_apply])⟩
  obtain ⟨κ₁, hκ₁⟩ := exists_comp_eq_of_isCartesianOfDegree cj v rfl e'
  have xκ₁ : κ₁.IsExt0 := ⟨DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hκ₁ ▸ he') cj, fun x hx => hvB x fun ⟨s, hs⟩ => hx ⟨y₀ s, by
    rw [← hs, ← hy, Scheme.Hom.comp_apply]⟩⟩
  obtain ⟨β, hβ⟩ := exists_comp_eq_of_isCartesianOfDegree ch v rfl θ
  have cβ : β.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hβ ▸ hθ) ch
  obtain ⟨κU, hκU, -⟩ := xκ₁.bij IsPullback.of_id_snd β cβ 0 (DerivedArrowOver.id P)
  have hκU' : β.comp κU v 0 = κ₁ :=
    ((DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id v) _ _ _ (Category.id_comp v) _ _).1 hκU).trans (DerivedArrowOver.id_comp _)
  obtain ⟨κ, hκ⟩ := (IsEtaleShriek.bij d₂.hη ch 0).2 κU
  beta_reduce at hκ
  obtain ⟨r, w, hr, hact, heta⟩ := exists_arrow_between_pushforwards sq hjp he hε₂ dJ d₂ b
  obtain ⟨cL, hcL⟩ := (d₂.hφ.acyc 0 0 (by simp)).2 (d₂.π.act c 0)
  beta_reduce at hcL
  have K1 : ε.comp w (𝟙 Y) N = bd.comp κ (𝟙 Y) N := by
    apply (IsEtaleShriek.bij d₂.hη hχ N).1
    beta_reduce
    obtain ⟨α, hα⟩ := exists_comp_eq_of_isCartesianOfDegree ch (𝟙 U) (Category.id_comp _) (χ.comp bd (j' ≫ q) N)
    rw [derivedArrow_comp_comp_assoc_symm χ ε w (j' ≫ q) 0, heta _ 0 N (by simp), hε, DerivedArrowOver.id_comp, derivedArrow_comp_comp_assoc_symm χ bd κ (j' ≫ q) N, ← hα,
      derivedArrow_comp_comp_assoc α _ κ (j' ≫ q) 0, viaEta_comp, hκ]
    obtain ⟨a, -, hu⟩ := xκ₁.bij IsPullback.of_id_snd (DerivedArrowOver.u v) (DerivedArrowOver.cst_isCartesianOfDegree _) N th
    refine (hu _ ((DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id v) _ (Category.comp_id v) _ (Category.id_comp v) _ _).2
      ?_)).trans (hu _ ((DerivedArrowOver.comp_eq_comp_iff_of_base_congr (Category.comp_id v) _ (Category.comp_id v) _ (Category.id_comp v)
        _ _).2 ?_)).symm
    · apply comp_cancel_of_isCartesianOfDegree cj (v ≫ j) rfl
      rw [derivedArrow_comp_comp_assoc (DerivedArrowOver.u v) r _ j N, ← hr, derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u v) e b (v ≫ j) 0, E1, derivedArrow_comp_comp_assoc th κ₁ _ (v ≫ j) 0, hκ₁]
    · have : (DerivedArrowOver.u v).comp α v N = th.comp β v N := by
        apply comp_cancel_of_isCartesianOfDegree ch (v ≫ j' ≫ q) rfl
        rw [derivedArrow_comp_comp_assoc (DerivedArrowOver.u v) α _ (j' ≫ q) N, hα, derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u v) χ bd (v ≫ j' ≫ q) 0, E2,
          derivedArrow_comp_comp_assoc th β _ (v ≫ j' ≫ q) 0, hβ]
      rw [derivedArrow_comp_comp_assoc_symm (DerivedArrowOver.u v) α κU v N, this, derivedArrow_comp_comp_assoc th β κU v 0, hκU']
  have K2 : κ.act cL 0 = cd := by
    have cy := DerivedArrowOver.cart_isCartesianOfDegree y ((derivedEtalePullback Λ j).obj P')
    have pZ := (cy.comp d₂.he.1 (fg := y ≫ j') (k := 0) rfl (by simp)).isPush_closed (vanOn_extensionByZero_compl_range d₂.he y hvB)
    have hE := (pZ.comp d₂.hφ (fg := y ≫ j' ≫ q) (k := 0) (Category.assoc _ _ _) (by simp)).isCartesianOfDegree_closed
    rw [derivedArrow_comp_comp_assoc _ d₂.e d₂.φ (j' ≫ q) 0] at hE
    have pθ := (c0.comp hθ (fg := y ≫ j' ≫ q) (k := 0) w2 (by simp)).isPush_closed hvd
    apply (pθ.acyc 0 0 (by simp)).1
    beta_reduce
    have key := comp_eq_comp_viaEta_comp d₂.hd hE ((DerivedArrowOver.cartesianArrow (j' ≫ q) Pd).comp κ (j' ≫ q) 0) ((DerivedArrowOver.cartesianArrow y₀ P).comp β y 0)
    rw [hκ, derivedArrow_comp_comp_assoc _ β κU v 0, hκU', derivedArrow_comp_comp_assoc_symm _ (DerivedArrowOver.cartesianArrow (j' ≫ q) Pd) κ (y ≫ j' ≫ q) 0,
      derivedArrow_comp_comp_assoc _ β (DerivedArrowOver.cartesianArrow (j' ≫ q) Pd) (v ≫ j' ≫ q) 0, hβ] at key
    rw [derivedArrow_act_act_eq_comp_act _ κ cL (y ≫ j' ≫ q) 0, key, derivedArrow_comp_act_eq_act_act _ _ cL 0, derivedArrow_comp_act_eq_act_act d₂.e d₂.φ cL 0, hcL, derivedArrow_act_act_eq_comp_act d₂.e d₂.π c j 0,
      d₂.hπe, derivedArrow_comp_act_eq_act_act _ κ₁ _ 0, derivedArrow_act_act_eq_comp_act κ₁ _ c (v ≫ j) 0, hκ₁, E3, derivedArrow_comp_act_eq_act_act _ θ cd 0]
  rw [transferredTrace_apply dJ ε trd _ _ (hact 0 N (by simp) c cL hcL.symm), derivedArrow_act_act_eq_comp_act ε w cL (𝟙 Y) N, K1, derivedArrow_comp_act_eq_act_act bd κ cL 0, K2]
end EtaleCohomologyTheory
end
end
