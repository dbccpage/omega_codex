import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.StageRingsDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PartBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Twist
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Ex.SimpleTransformLemmas
open CategoryTheory IsLocalRing Function
open ArtinAllFields.OperatorCalculus (tens)
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

section
open ArtinAllFields.CyclicPatchedModules OrdinaryComplexParts
variable {Ω : Type*} {X Y Z : OrdinaryComplexParts A Ω} {𝔐 : Set Ω} {I : Ideal A} {ψ : A →+* B}

theorem isIso_red {P Q : CyclicPatchedModules.Cx A} {q : P ⟶ Q} (h : ∀ k, UnipotentRadical₂.Red I (q.f k).hom) (le : I ≤ RingHom.ker ψ) : IsIso ((tens ψ).cx.map q) := by
  suffices ∀ k, IsIso (((tens ψ).cx.map q).f k) from HomologicalComplex.Hom.isIso_of_components _
  let := ψ.toAlgebra
  refine fun k => (ConcreteCategory.isIso_iff_bijective _).2 (show Bijective ((q.f k).hom.lTensor B) from ⟨?_, LinearMap.lTensor_surjective B (h k).surj⟩)
  have := lTensor_exact B (q.f k).hom.exact_subtype_ker_map (h k).surj
  rwa [show (LinearMap.ker (q.f k).hom).subtype.lTensor B = 0 from TensorProduct.ext' fun b x => by
    have : (1 : B) ⊗ₜ[A] x.1 = 0 := up_small le ((h k).ker.le x.2)
    simpa [TensorProduct.smul_tmul'] using congrArg (b • ·) this, LinearMap.exact_zero_iff_injective] at this

theorem sees_iso (e : X.X ≅ Y.X) (cm : ∀ T ∈ 𝔐, X.op T ≫ e.hom = e.hom ≫ Y.op T) {u : A} (un : IsUnit u) {γ : CyclicPatchedModules.Mat X.X Y.X} (h : ∀ r, γ r r = u • (e.hom.f r).hom)
    {i} (c : Vec X.X i) : X.Sees Y 𝔐 (fun T => c.val (X.op T)) i 0 γ := by
  have co {P Q R : CyclicPatchedModules.Cx A} (g : CyclicPatchedModules.Mat Q R) (f : CyclicPatchedModules.Mat P Q) (n i k j) (e : i + n = k) : CyclicPatchedModules.comp n g f i j = g k j ∘ₗ f i k := e ▸ rfl
  have d {P Q : CyclicPatchedModules.Cx A} (f : P ⟶ Q) (i j x) : dif Q i j ((f.f i).hom x) = (f.f j).hom (dif P i j x) := congrArg (·.hom x) (f.comm i j)
  replace cm {T} (m : T ∈ 𝔐) (i x) : ((Y.op T).f i).hom ((e.hom.f i).hom x) = (e.hom.f i).hom (((X.op T).f i).hom x) := congrArg (fun f => (f.f i).hom x) (cm T m).symm
  obtain ⟨u, rfl⟩ := un
  refine ⟨⟨fun i j k => ?_, fun T m i j k => ⟨0, 0, ?_⟩⟩, i, add_zero _, c.v, OrdinaryComplexParts.cyc_bot.2 c.cyc, u⁻¹.val • c.ℓ ∘ₗ (e.inv.f i).hom, fun z m => ?_, fun T m => ?_⟩
  · simp [CyclicPatchedModules.comm, co _ _ 1 i j j (by omega), co _ _ 0 i i j (add_zero _), h, LinearMap.ext_iff, d]
  · obtain rfl : i = j := by omega
    simp [co _ _ 0 i i i (add_zero _), h, LinearMap.ext_iff, cm m]
  · obtain ⟨z, rfl⟩ := OrdinaryComplexParts.mem_boundaries_bot_iff₄.1 m
    rw [LinearMap.smul_apply, LinearMap.comp_apply, ← d]; exact smul_eq_zero_of_right _ (LinearMap.congr_fun c.cocyc _)
  · simp [h, cm m, inv_hom, Vec.val]

variable (Z) in
theorem sees_red (a : X.X ⟶ Z.X) (b : Y.X ⟶ Z.X) (ra : ∀ k, UnipotentRadical₂.Red I (a.f k).hom) (rb : ∀ k, UnipotentRadical₂.Red I (b.f k).hom) (le : I ≤ RingHom.ker ψ)
    (ca : ∀ T, X.op T ≫ a = a ≫ Z.op T) (cb : ∀ T ∈ 𝔐, Y.op T ≫ b = b ≫ Z.op T) {u : A} (un : IsUnit (ψ u)) {γ : CyclicPatchedModules.Mat X.X Y.X}
    (h : ∀ r z, (b.f r).hom (γ r r z) = u • (a.f r).hom z) (i) (c : Vec (X.bc ψ).X i) : X.SeesAt Y 𝔐 ψ (fun T => c.val ((X.bc ψ).op T)) i 0 γ := by
  have := isIso_red ra le
  have := isIso_red rb le
  refine sees_iso (asIso ((tens ψ).cx.map a) ≪≫ (asIso ((tens ψ).cx.map b)).symm) (fun T m => ?_) un (fun r => LinearMap.ext fun x => ?_) c
  · exact (((CommSq.mk (ca T)).map (tens ψ).cx).vert_comp (CommSq.vert_inv (g := asIso ((tens ψ).cx.map b)) (h := asIso ((tens ψ).cx.map b)) ((CommSq.mk (cb T m)).map (tens ψ).cx))).w
  · have e := congrArg (coefficientEntry (tens ψ)) (show (b.f r).hom ∘ₗ γ r r = u • (a.f r).hom from LinearMap.ext (h r))
    rw [cent_map_comp, map_smulₛₗ] at e
    exact (inv_hom (asIso ((tens ψ).cx.map b)) r _).symm.trans ((congrArg _ (LinearMap.congr_fun e x)).trans (((asIso ((tens ψ).cx.map b)).inv.f r).hom.map_smul (ψ u) _))
end

open Sh _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime]

open ExactFreeChains Ch in
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr in
theorem push_push {K : Type} [Field K] [NumberField K] {X : Side p K} {S} (Z : Oper N A X S) (f : A →+* B) (g : B →+* C) : Z.push (g.comp f) S = (Z.push f S).push g S := by
  refine Oper.injective_operator_ch (funext fun C₃ => LinearMap.ext fun x => ?_)
  obtain ⟨C₂, v, b⟩ := exists_res g subset_rfl C₃
  obtain ⟨C₁, u, a⟩ := exists_res f subset_rfl C₂
  obtain ⟨x, rfl⟩ := b.bijective.2 x
  obtain ⟨x, rfl⟩ := a.bijective.2 x
  replace a := a.isChange
  replace b := b.isChange
  have : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have c : IsChange (v.comp u) (sy C₁) (sy C₃) := ⟨a.act.trans b.act, fun γ f => (congrArg (v ∘ ·) (a.eqv γ f)).trans (b.eqv γ _),
    fun s f m => b.sub s _ (a.sub s f m), fun s f m => b.null s _ (a.null s f m)⟩
  have e (x) : change v (sy C₂) (sy C₃) (change u (sy C₁) (sy C₂) x) = change (v.comp u) (sy C₁) (sy C₃) x := by
    induction x using Sys.Ch.ind with
    | of s f m => rw [a.of m, b.of (a.sub _ _ m), c.of m]; rfl
    | _ => simp only [map_zero, map_add, *]
  rw [Oper.ov_ch_push_ch g subset_rfl _ _ _ _ b, Oper.ov_ch_push_ch f subset_rfl _ _ _ _ a, e, e, Oper.ov_ch_push_ch _ subset_rfl _ _ _ _ c]

theorem exists_stages {W Λ O G : Type} [CommRing W] [CommRing Λ] [CommRing O] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra W Λ] [Algebra ℤ_[p] W] [Algebra ℤ_[p] Λ]
    [IsScalarTower ℤ_[p] W Λ] [Nontrivial A] (st : ∀ j, IsSt p (TruncatedStageRing Λ j)) {l : StageRingProduct (TruncatedStageRing Λ) →+* O} (ae : FactorsThroughGerm l) {L : (StageIndex₂ → Λ) →+* O} (hl : ∀ a, l (red Λ a) = L a) (ρ : O →+* A)
    (π : G → O →+* O) (o : G) (one : π o = .id _) (ex : ∀ σ, ∃ φ : Λ →ₐ[W] Λ, IsLocalHom φ ∧ ∀ a, π σ (L a) = L (φ ∘ a)) :
    ∃ (R : ℕ → Type) (_ : ∀ j, CommRing (R j)) (_ : ∀ j, Algebra ℤ_[p] (R j)) (_ : ∀ j, IsSt p (R j)) (φ : G → ∀ j, TruncatedStageRing Λ j →+* R j) (x : StageRingProduct R →+* A), FactorsThroughGerm x ∧
      (∀ σ, (ρ.comp (π σ)).comp l = x.comp (sqMap (R := TruncatedStageRing Λ) fun i => φ σ i.1)) ∧ (∀ σ j, ∃ s : TruncatedStageRing Λ j →ₐ[W] TruncatedStageRing Λ j, φ σ j = (φ o j).comp s.toRingHom) ∧
      (∀ σ j z, φ σ j (algebraMap ℤ_[p] _ z) = algebraMap _ _ z) ∧
      ∀ σ τ (a a' : Λ), ρ (π σ (L fun _ => a)) = ρ (π τ (L fun _ => a')) → ∀ j, φ σ j (algebraMap _ _ a) = φ τ j (algebraMap _ _ a') := by
  obtain ⟨R, _, t, φ, x, ae, e, k⟩ := InductionComplexes.exists_quot Λ (ae.comp ρ) st
  choose f lo hf using ex
  have ex (σ j) : ∃ s : TruncatedStageRing Λ j →ₐ[W] TruncatedStageRing Λ j, ∀ a, s (algebraMap Λ _ a) = algebraMap Λ _ (f σ a) :=
    ⟨Ideal.quotientMapₐ (maximalIdeal Λ ^ (j + 1)) (f σ) ((Ideal.pow_right_mono (show maximalIdeal Λ ≤ (maximalIdeal Λ).comap (f σ) from fun a => mt ((lo σ).1 a)) _).trans (Ideal.le_comap_pow _ _)), fun _ => rfl⟩
  choose s hs using ex
  have c (a) : l (algebraMap Λ _ a) = L fun _ => a := hl fun _ => a
  simp only [RingHom.comp_apply, c] at k
  refine ⟨R, _, fun j => ((φ j).comp (algebraMap ℤ_[p] _)).toAlgebra, t, fun σ j => (φ j).comp (s σ j).toRingHom, x, ae,
    fun σ => RingHom.ext ((red_surjective Λ).forall.2 fun a => ?_), fun σ j => ⟨s σ j, congrArg (RingHom.comp · _) (RingHom.ext fun a => ?_)⟩, fun σ j z => congrArg (φ j) ?_, fun σ τ a a' h j => ?_⟩
  · simp only [RingHom.comp_apply]
    rw [hl, hf, ← hl]; exact (RingHom.congr_fun e _).trans (congrArg x (funext fun i => congrArg (φ i.1) (hs σ i.1 (a i)).symm))
  · obtain ⟨a, rfl⟩ : ∃ b, algebraMap Λ _ b = a := Ideal.Quotient.mk_surjective a
    exact (k a (f o a) (congrArg ρ ((RingHom.congr_fun one _).symm.trans (hf o _))) j).trans (congrArg (φ j) (hs o j a).symm)
  · exact (hs σ j (algebraMap _ _ z)).trans (congrArg (algebraMap Λ _) (((f σ).restrictScalars ℤ_[p]).commutes z))
  · rw [hf, hf] at h; simpa [hs] using k (f σ a) (f τ a') h j

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (𝔫 : Sh.Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)] {y z : Datum N (StageRingProduct R) S}

theorem sharp_congr (a : y.η = z.η) (b : y.s = z.s) : 𝔫.sharp y = 𝔫.sharp z := by cases y; cases z; cases a; cases b; rfl

theorem baseChange_opW_eqv {Ω : Type*} (e : 𝔫.sharp z = 𝔫.sharp y) (x : StageRingProduct R →+* A) (ψ : A →+* B) (T : Ω → 𝔫.Ops N S R) (V) :
    (OrdinaryComplexParts.bc ⟨_, fun a => UnipotentRadical₂.opW 𝔫 x y (T a) V⟩ ψ).Eqv ⟨_, InductionComplexes.ops (ψ.comp x) z T V⟩ := by
  unfold InductionComplexes.ops
  rw [e]
  obtain ⟨i⟩ := nonempty_patF_comp_tens_iso x ψ
  exact InductionComplexes.Eqv.iso (i.app _) fun a => i.hom.naturality _

theorem wildPrime_eq_of_place_eq {v u : WildPrime F} (e : 𝔫.pl v.1 0 = 𝔫.pl u.1 0) : v = u :=
  Subtype.ext ((𝔫.existsUnique_prime _).unique (.of_forall fun m => ((𝔫.stagePlace_wild _ m).2.2 v.2).trans e) (.of_forall fun m => (𝔫.stagePlace_wild _ m).2.2 u.2))

theorem locDeg_eq (v : WildPrime F) : locDeg p (𝔫.pl v.1 0) = v.1.place.locDeg F.G := by
  obtain ⟨m, s, e, -, -, k⟩ := ((FixedFieldPlaces.ae_same 𝔫).and ((FixedFieldPlaces.eventually_placeToStage_pl_eq_st 𝔫 v.1).and v.1.st_spec)).exists
  have same {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {f f'} {g : Pl K → Pl L} (h : FixedFieldPlaces.Same f f' g) (w) : locDeg p (g w) = locDeg p w := by cases h; rfl
  rw [← (𝔫.stagePlace_wild _ m).2.2 v.2, ← same s, e, k]; exact if_pos v.2

theorem chr_ext (δ δ' : S.H →* Aˣ) (f f' : A →+* B) (V : Set (Pl 𝔫.K))
    (h : ∀ v : WildPrime F, 𝔫.pl v.1 0 ∈ V → ∀ g : Gal.Dec v.1, f (δ (S.loc v.1.place g.1)) = f' (δ' (S.loc v.1.place g.1))) (a) :
    f (δ (𝔫.toH S (part V a))) = f' (δ' (𝔫.toH S (part V a))) := by
  have := ChartTwist.wildPartLimit_ext (D := 𝔫) ((Units.map f.toMonoidHom).comp δ) ((Units.map f'.toMonoidHom).comp δ') V
  simp only [MonoidHom.comp_apply, Units.ext_iff, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe] at this
  exact this (fun v _ w m g d => h ⟨v, w⟩ m ⟨g, d⟩) a

end ArtinAllFields.EF.RankInduction₂.Ex.SimpleTransformLemmas
