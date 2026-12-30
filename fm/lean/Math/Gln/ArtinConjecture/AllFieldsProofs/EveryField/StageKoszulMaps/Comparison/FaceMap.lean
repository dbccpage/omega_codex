import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FaceComparison
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.SignAndUnit
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.EndMapHomotopy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch _root_.ArtinAllFields.Cx Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face

section
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
variable {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] {μ : W₁ →ₗ[R] W₂ →ₗ[R] W}
  {π₁ : Submodule R (GA K n → W₁)} {π₂ : Submodule R (GA K n' → W₂)}

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem isChange_sys' {N : ℕ} {W₀ : Type} [AddCommGroup W₀] [Module R W₀] {π₀ : Submodule R (GA K N → W₀)}
    {R' W' : Type} [CommRing R'] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'} (w : W₀ →ₛₗ[φ] W') {π' : Submodule R' (GA K N → W')}
    (h : ∀ f ∈ coef S (cong p K N) π₀, w ∘ f ∈ coef S (cong p K N) π') (A) :
    IsChange w (X.sys (coef S (cong p K N) π₀) A) (X.sys (coef S (cong p K N) π') A) :=
  ⟨rfl, fun _ _ => rfl, fun _ => h, fun _ _ m y k => (congrArg w (m y k)).trans w.map_zero⟩

theorem endMap_change' (h : IsStep X S π σ) (k : IsProd p S σ μ π₁ π₂) {R' W' W₁' W₂' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] [AddCommGroup W₁'] [Module R' W₁']
    [AddCommGroup W₂'] [Module R' W₂'] {σ' : Submodule R' (LeviGroup n n' (Af K) → W')} {μ' : W₁' →ₗ[R'] W₂' →ₗ[R'] W'} {π' π₁' π₂'} (h' : IsStep X S π' σ')
    (k' : IsProd p S σ' μ' π₁' π₂') (hb : b ∈ E) {φ : R →+* R'} (w : W →ₛₗ[φ] W') (w₁ : W₁ →ₛₗ[φ] W₁') (w₂ : W₂ →ₛₗ[φ] W₂')
    (hμ : ∀ x y, w (μ x y) = μ' (w₁ x) (w₂ y)) (hπ : ∀ f ∈ coef S (cong p K (n + n')) π, w ∘ f ∈ coef S (cong p K (n + n')) π')
    (h₁ : ∀ f ∈ coef S (cong p K n) π₁, w₁ ∘ f ∈ coef S (cong p K n) π₁') (h₂ : ∀ f ∈ coef S (cong p K n') π₂, w₂ ∘ f ∈ coef S (cong p K n') π₂') (x) :
    endMap X S b π' σ' μ' π₁' π₂' E (change w _ _ x) = TensorProduct.map (change w₁ _ _) (change w₂ _ _) (endMap X S b π σ μ π₁ π₂ E x) := by
  have c₀ := isChange_sys' (X := X) (S := S) w hπ
  have c : IsChange w (ends X S π E) (ends X S π' E) := ⟨rfl, fun _ _ => rfl, fun s f m => ⟨(c₀ ∅).sub s f m.1, (c₀ _).null s f m.2⟩, (c₀ _).null⟩
  have c₁ := isChange_sys' (X := X) (S := S) w₁ h₁ ∅
  have c₂ := isChange_sys' (X := X) (S := S) w₂ h₂ ∅
  have aw (r) : ∀ f ∈ lcoef p S σ, w ∘ f ∈ lcoef p S σ' ∧ leviAlexanderWhitney X S σ' μ' π₁' π₂' (Sys.of _ r (w ∘ f)) =
      TensorProduct.map (change w₁ _ _) (change w₂ _ _) (leviAlexanderWhitney X S σ μ π₁ π₂ (Sys.of _ r f)) := by
    refine k.induct (fun f hf g hg => ?_) fun f hf g hg a a' => ?_
    · rw [show w ∘ box μ f g = box μ' (w₁ ∘ f) (w₂ ∘ g) from funext fun _ => hμ _ _, (k.kunneth X).1 r f hf g hg,
        (k'.kunneth X).1 r _ (c₁.sub [] f hf) _ (c₂.sub [] g hg), map_sum]
      exact ⟨k'.mem (c₁.sub [] f hf) (c₂.sub [] g hg), Finset.sum_congr rfl fun i _ => by rw [TensorProduct.map_tmul, c₁.of hf, c₂.of hg]⟩
    · rw [map_comp_add, of_add hf hg, of_add a.1 a'.1]
      exact ⟨add_mem a.1 a'.1, by simp only [map_add, a.2, a'.2]⟩
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | of s ne f m =>
    simp only [endMap, LinearMap.comp_apply, toLevi]
    rw [c.of m, (h.isCo_endCo hb).desc_of m, (h'.isCo_endCo hb).desc_of (c.sub s f m), endCo, endCo]
    split_ifs with ex
    swap; simp only [map_zero]
    have sh := ex.choose_spec
    generalize ex.choose = γ at sh ⊢
    by_cases inn : Inner₂ ((s.map (γ • ·)).map (Face.leviVertex b))
    swap; simp only [cup, of_take inn, map_zero]
    have m' := mem_parCoef (f := fun a => f ((X.emb γ)⁻¹ * a)) (E := E) h (by simpa) sh (X.valid_rel.sub_act γ s f m) inn
    have T : IsCellTrace X S b (cellTr n n' R X S b) := isCellTrace h.lev
    rw [cup, cup, ← (aw _ _ (endCap_mem h T.cocycle _ m')).2]
    refine congrArg _ (congrArg _ (funext fun y => ?_))
    have he : φ (cellWt R X S b y) = cellWt R' X S b y := EndMap.map_padic h'.nil φ _
    simp only [endCap, Function.comp_apply, map_smulₛₗ, he]
    rw [← integ_mapₛₗ (T.cocycle.dist _ trivial) (isSch_cell h m' y) w]
    simp only [cellTr, EndMap.map_padic h'.nil]; rfl
end

section
open ArtinAllFields.EF.Rat.CompressionRigidity ArtinAllFields.EF.Op.DualOperator ArtinAllFields.Zeta
variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {S : Set (Pl K)}

variable (X S) in
def faceEndMap {R' W' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] (π' : Submodule R' (GA K n → W')) (b : Bool) :
    ((hyp X S π').edge 1 b).Ch →ₗ[R'] (hyp X S π').low.Ch ⊗[R'] (X.one S (1 : (Af K)ˣ →* R'ˣ)).Ch :=
  TensorProduct.map (inc (Face.low X S π') (hyp X S π').low) (inc (Face.low X S (unit R' X S R')) (X.one S (1 : (Af K)ˣ →* R'ˣ))) ∘ₗ
    Face.endMap X S b (X.ind S π' 1) (Face.pair π' (unit R' X S W')) (LinearMap.lsmul R' W').flip π' (unit R' X S R') {b} ∘ₗ
    inc ((hyp X S π').edge 1 b) (Face.ends X S (X.ind S π' 1) {b})

theorem faceEndMap_sim_smul_endMap {R' W' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] {π' : Submodule R' (GA K n → W')}
    (ok : (hyp X S π').Ok 1) (b : Bool) : ∃ r : R', FrameConstruction.Sim R' (faceEndMap X S π' b) (fun x => r • (hyp X S π').endMap 1 b x) := by
  obtain ⟨r, H⟩ := end_cmp ok b
  exact ⟨r, (H.right (hom_inc (ends_eq ok b).symm X.valid_rel)).congr (fun _ => rfl) (fun x => by rw [inc_inc (ends_eq ok b).symm])⟩

theorem equiv_inc {N : ℕ} {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {Φ Ψ : OrdinaryCoefficientSystem N K R W} (e : Φ = Ψ) (v : Φ.Valid) :
    ArtinAllFields.Ch.IsEquiv R 0 (inc Φ Ψ) :=
  { toIsHom := hom_inc e v
    inv := ⟨inc Ψ Φ, by rw [neg_zero]; exact hom_inc e.symm (e ▸ v), Htpy.of_eq fun x => inc_inc e x, Htpy.of_eq fun x => inc_inc e.symm x⟩ }

theorem isEquiv_faceEndMap {R' W' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] {π' : Submodule R' (GA K n → W')}
    (ok : (hyp X S π').Ok 1) (b : Bool) : ArtinAllFields.Ch.IsEquiv R' (-(deg K * n : ℕ)) (faceEndMap X S π' b) := by
  have st := isStep ok
  have k := Face.isProd_left (X := X) π' ok.toIsChar
  have e₁ := equiv_inc (low_eq X S π') X.valid_sys
  have e₂ := equiv_inc (one_eq R' X S) X.valid_sys
  have a₁ : inc (hyp X S π').low (Face.low X S π') ∘ₗ inc (Face.low X S π') (hyp X S π').low = LinearMap.id := LinearMap.ext (inc_inc (low_eq X S π'))
  have a₂ : inc (X.one S (1 : (Af K)ˣ →* R'ˣ)) (Face.low X S (unit R' X S R')) ∘ₗ inc (Face.low X S (unit R' X S R')) (X.one S 1) = LinearMap.id :=
    LinearMap.ext (inc_inc (one_eq R' X S))
  have a₁' : inc (Face.low X S π') (hyp X S π').low ∘ₗ inc (hyp X S π').low (Face.low X S π') = LinearMap.id := LinearMap.ext (inc_inc (low_eq X S π').symm)
  have a₂' : inc (Face.low X S (unit R' X S R')) (X.one S (1 : (Af K)ˣ →* R'ˣ)) ∘ₗ inc (X.one S 1) (Face.low X S (unit R' X S R')) = LinearMap.id :=
    LinearMap.ext (inc_inc (one_eq R' X S).symm)
  have eΞ : ArtinAllFields.Ch.IsEquiv R' 0 (TensorProduct.map (inc (Face.low X S π') (hyp X S π').low) (inc (Face.low X S (unit R' X S R')) (X.one S (1 : (Af K)ˣ →* R'ˣ)))) :=
    { toIsHom := ArtinAllFields.EF.Op.DualOperator.isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ e₁.toIsHom e₂.toIsHom
      inv := ⟨TensorProduct.map (inc (hyp X S π').low (Face.low X S π')) (inc (X.one S 1) (Face.low X S (unit R' X S R'))), by
          rw [neg_zero]; exact ArtinAllFields.EF.Op.DualOperator.isHom_map X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂
            (hom_inc (low_eq X S π').symm X.valid_sys) (hom_inc (one_eq R' X S).symm X.valid_sys),
        Htpy.of_eq fun x => by
          change (TensorProduct.map _ _ ∘ₗ TensorProduct.map _ _) x = x
          rw [← TensorProduct.map_comp, a₁, a₂, TensorProduct.map_id]; rfl,
        Htpy.of_eq fun x => by
          change (TensorProduct.map _ _ ∘ₗ TensorProduct.map _ _) x = x
          rw [← TensorProduct.map_comp, a₁', a₂', TensorProduct.map_id]; rfl⟩ }
  exact (eΞ.comp ((st.isEquiv k b).comp (equiv_inc (ends_eq ok b).symm X.valid_rel))).cast (by simp)

variable (X S) in
def faceTwistMap {R R' W W' : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] (π : Submodule R (GA K (n + 1) → W)) (π' : Submodule R' (GA K n → W'))
    {φ : R →+* R'} (w : W →ₛₗ[φ] W') (ξ : (Af K)ˣ →* R'ˣ) (b : Bool) :
    (Face.ends X S π {b}).Ch →ₛₗ[φ] ((hyp X S π').edge 1 b).Ch :=
  (inc (Face.ends X S (X.ind S π' 1) {b}) ((hyp X S π').edge 1 b) ∘ₗ
      (Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ)) ∘ₛₗ
    change w (Face.ends X S π {b}) (Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b})

theorem part_eq {R' W' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] {π' : Submodule R' (GA K n → W')}
    (ok : (hyp X S π').Ok 1) (b : Bool) : Face.endPart (n' := 1) X S b (X.ind S π' 1) = X.endPart S b π' 1 (hyp X S π').𝓘 := by
  simp only [Face.endPart, Side.endPart, Side.rel, Side.sys, Side.alive, allows_eq ok]

theorem face_high_square {R R' W W' : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W']
    {π : Submodule R (GA K (n + 1) → W)} {σ : Submodule R (LeviGroup n 1 (Af K) → W)} {π₁ : Submodule R (GA K n → W)} {π₂ : Submodule R (GA K 1 → R)}
    (h : Face.IsStep X S π σ) (k : IsProd p S σ (LinearMap.lsmul R W).flip π₁ π₂) {π' : Submodule R' (GA K n → W')} (ok : (hyp X S π').Ok 1)
    {φ : R →+* R'} (w : W →ₛₗ[φ] W') {ξ : (Af K)ˣ →* R'ˣ} (c : IsClassFn S ξ)
    (M0 : ∀ f ∈ coef S (cong p K _) π, tf X ξ (w ∘ f) ∈ coef S (cong p K _) (X.ind S π' 1))
    (M1 : ∀ f ∈ coef S (cong p K n) π₁, tf X ξ (w ∘ f) ∈ coef S (cong p K n) π')
    (M2 : ∀ g ∈ coef S (cong p K 1) π₂, tf X ξ (φ ∘ g) ∈ coef S (cong p K 1) (unit R' X S R')) (b : Bool) :
    ∀ T : (Face.high X S π .univ).Ch →ₛₗ[φ] ((hyp X S π').high 1 .univ).Ch,
        (∀ s, ∀ f ∈ coef S (cong p K _) π, T (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        ∀ y, T (Face.endIn X S b π _ y) = FrameConstruction.endIn _ 1 b (faceTwistMap X S π π' w ξ b y)  := by
  intro T hT y
  have cinv : IsClassFn S (ξ⁻¹ : (Af K)ˣ →* R'ˣ) := (tw_tsub X (X.ind S π' 1) c).symm.cls
  have t' : IsCoeffTwist X S ξ (tsub X S ξ⁻¹ (X.ind S π' 1)) (X.ind S π' 1) := by simpa only [inv_inv] using (tw_tsub X (X.ind S π' 1) cinv).symm
  have hπ : ∀ f ∈ coef S (cong p K (n + 1)) π, w ∘ f ∈ coef S (cong p K (n + 1)) (tsub X S ξ⁻¹ (X.ind S π' 1)) := fun f m => by
    rw [← t'.mem]; exact M0 f m
  have c₀ := isChange_sys' (X := X) (S := S) w hπ
  have cE : IsChange w (Face.ends X S π {b}) (Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}) :=
    ⟨rfl, fun _ _ => rfl, fun s f m => ⟨(c₀ ∅).sub s f m.1, (c₀ _).null s f m.2⟩, (c₀ _).null⟩
  have cP : IsChange w (Face.endPart X S b π) (Face.endPart X S b (tsub X S ξ⁻¹ (X.ind S π' 1))) :=
    ⟨rfl, fun _ _ => rfl, fun s f m => ⟨(c₀ ∅).sub s f m.1, (c₀ _).null s f m.2⟩, (c₀ _).null⟩
  have kT := t'.rel (X.allow S (Face.types n 1 ∅)) (X.allow S (Face.types n 1 {b}))
  have kP := t'.rel (X.allow S (Face.types n 1 {!b})) (X.allow S (Face.types n 1 .univ))
  obtain ⟨y', rfl⟩ := (h.bijective_endPart b).2 y
  induction y' using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add x₁ x₂ a₁ a₂ => simp only [map_add, a₁, a₂]
  | of s ne f m =>
    have mE : f ∈ (Face.ends X S π {b}).sub s := by simpa only [List.map_id, id] using (Face.isMap_ends (E := {b})).sub s ne f m
    have e1 : (Face.endPart X S b π).map (Face.ends X S π {b}) id id (Sys.of _ s f) = Sys.of _ s f := by
      simpa only [List.map_id, id] using (Face.isMap_ends (E := {b})).map_of m
    have mI : tf X ξ (w ∘ f) ∈ (Face.ends X S (X.ind S π' 1) {b}).sub s := by simpa only [List.map_id, id] using kT.sub s ne _ (cE.sub s f mE)
    have mP0 : tf X ξ (w ∘ f) ∈ (Face.endPart X S b (X.ind S π' 1)).sub s := by simpa only [List.map_id, id] using kP.sub s ne _ (cP.sub s f m)
    have mP : tf X ξ (w ∘ f) ∈ (X.endPart S b π' 1 (hyp X S π').𝓘).sub s := by rw [← part_eq ok b]; exact mP0
    have e2 : faceTwistMap X S π π' w ξ b (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f)) := by
      simp only [faceTwistMap, LinearMap.comp_apply]
      rw [cE.of mE]
      rw [show (Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ) (Sys.of _ s (w ∘ f)) =
        Sys.of _ s (tf X ξ (w ∘ f)) by simpa only [List.map_id, id] using kT.map_of (cE.sub s f mE)]
      exact inc_of (ends_eq ok b) mI
    rw [e1, h.endIn_of Face.isMap_high m, hT s f mE.1, e2]
    exact (ArtinAllFields.Cx.Side.IsStep.endIn_of ok ArtinAllFields.Cx.End.isMap_high mP).symm

theorem face_low_square {R R' W W' : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W']
    {π : Submodule R (GA K (n + 1) → W)} {σ : Submodule R (LeviGroup n 1 (Af K) → W)} {π₁ : Submodule R (GA K n → W)} {π₂ : Submodule R (GA K 1 → R)}
    (h : Face.IsStep X S π σ) (k : IsProd p S σ (LinearMap.lsmul R W).flip π₁ π₂) {π' : Submodule R' (GA K n → W')} (ok : (hyp X S π').Ok 1)
    {φ : R →+* R'} (w : W →ₛₗ[φ] W') {ξ : (Af K)ˣ →* R'ˣ} (c : IsClassFn S ξ)
    (M0 : ∀ f ∈ coef S (cong p K _) π, tf X ξ (w ∘ f) ∈ coef S (cong p K _) (X.ind S π' 1))
    (M1 : ∀ f ∈ coef S (cong p K n) π₁, tf X ξ (w ∘ f) ∈ coef S (cong p K n) π')
    (M2 : ∀ g ∈ coef S (cong p K 1) π₂, tf X ξ (φ ∘ g) ∈ coef S (cong p K 1) (unit R' X S R')) (b : Bool) :
    ∀ (T₁ : (Face.low X S π₁).Ch →ₛₗ[φ] (hyp X S π').low.Ch) (T₂ : (Face.low X S π₂).Ch →ₛₗ[φ] (X.one S 1).Ch),
        (∀ s, ∀ f ∈ coef S (cong p K n) π₁, T₁ (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        (∀ s, ∀ g ∈ coef S (cong p K 1) π₂, T₂ (Sys.of _ s g) = Sys.of _ s (tf X ξ (φ ∘ g))) →
        ∀ y, TensorProduct.map T₁ T₂ (Face.endMap X S b π σ (LinearMap.lsmul R W).flip π₁ π₂ {b} y) = faceEndMap X S π' b (faceTwistMap X S π π' w ξ b y)  := by
  intro T₁ T₂ hT₁ hT₂ y
  have cinv : IsClassFn S (ξ⁻¹ : (Af K)ˣ →* R'ˣ) := (tw_tsub X (X.ind S π' 1) c).symm.cls
  have t₀ := tw_tsub X (X.ind S π' 1) cinv
  have t₁ := tw_tsub X π' cinv
  have t₂ := tw_tsub X (unit R' X S R') cinv
  have t₀' : IsCoeffTwist X S ξ (tsub X S ξ⁻¹ (X.ind S π' 1)) (X.ind S π' 1) := by simpa only [inv_inv] using t₀.symm
  have t₁' : IsCoeffTwist X S ξ (tsub X S ξ⁻¹ π') π' := by simpa only [inv_inv] using t₁.symm
  have t₂' : IsCoeffTwist X S ξ (tsub X S ξ⁻¹ (unit R' X S R')) (unit R' X S R') := by simpa only [inv_inv] using t₂.symm
  have st := isStep ok
  have kp : IsProd p S (Face.pair π' (unit R' X S W')) (LinearMap.lsmul R' W').flip π' (unit R' X S R') := Face.isProd_left (X := X) π' ok.toIsChar
  have hπ : ∀ f ∈ coef S (cong p K (n + 1)) π, w ∘ f ∈ coef S (cong p K (n + 1)) (tsub X S ξ⁻¹ (X.ind S π' 1)) := fun f m => by
    rw [← t₀'.mem]; exact M0 f m
  have h₁ : ∀ f ∈ coef S (cong p K n) π₁, w ∘ f ∈ coef S (cong p K n) (tsub X S ξ⁻¹ π') := fun f m => by
    rw [← t₁'.mem]; exact M1 f m
  have h₂ : ∀ g ∈ coef S (cong p K 1) π₂, φ.toSemilinearMap ∘ g ∈ coef S (cong p K 1) (tsub X S ξ⁻¹ (unit R' X S R')) := fun g m => by
    rw [← t₂'.mem]; exact M2 g m
  have hμ : ∀ x (r : R), w ((LinearMap.lsmul R W).flip x r) = (LinearMap.lsmul R' W').flip (w x) (φ.toSemilinearMap r) := fun x r => by
    simp [map_smulₛₗ]
  have E1 := endMap_change' h k (isStep_tw st t₀) (isProd_tw t₁ t₂ kp) (Set.mem_singleton b) w w φ.toSemilinearMap hμ hπ h₁ h₂ y
  have hY : (Face.ends X S (X.ind S π' 1) {b}).map (Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}) id (tf X ξ⁻¹) ((Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ) (change w _ _ y)) = change w _ _ y :=
    map_twistFun_inv_map_twistFun X.valid_rel (t₀'.rel _ _) (t₀.rel _ _) _
  have E2 := LinearMap.congr_fun (endMap_twist (b := b) st kp t₀ t₁ t₂) ((Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ) (change w _ _ y))
  simp only [LinearMap.comp_apply] at E2
  rw [hY, E1] at E2
  have b₁ : ∀ x, (Face.low X S (tsub X S ξ⁻¹ π')).map (Face.low X S π') id (tf X ξ) ((Face.low X S π').map (Face.low X S (tsub X S ξ⁻¹ π')) id (tf X ξ⁻¹) x) = x := fun x => by
    simpa only [inv_inv] using map_twistFun_inv_map_twistFun X.valid_sys (t₁.sys ∅) (t₁.symm.sys ∅) x
  have b₂ : ∀ x, (Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))).map (Face.low X S (unit R' X S R')) id (tf X ξ) ((Face.low X S (unit R' X S R')).map (Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))) id (tf X ξ⁻¹) x) = x := fun x => by
    simpa only [inv_inv] using map_twistFun_inv_map_twistFun X.valid_sys (t₂.sys ∅) (t₂.symm.sys ∅) x
  have hz : ∀ z, TensorProduct.map ((Face.low X S (tsub X S ξ⁻¹ π')).map (Face.low X S π') id (tf X ξ)) ((Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))).map (Face.low X S (unit R' X S R')) id (tf X ξ))
      (TensorProduct.map ((Face.low X S π').map (Face.low X S (tsub X S ξ⁻¹ π')) id (tf X ξ⁻¹)) ((Face.low X S (unit R' X S R')).map (Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))) id (tf X ξ⁻¹)) z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a a' => simp only [TensorProduct.map_tmul, b₁, b₂]
    | add z z' e e' => simp only [map_add, e, e']
  have eY : (Face.endMap X S b (X.ind S π' 1) (Face.pair π' (unit R' X S W')) (LinearMap.lsmul R' W').flip π' (unit R' X S R') {b}) ((Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ) (change w _ _ y)) = TensorProduct.map ((Face.low X S (tsub X S ξ⁻¹ π')).map (Face.low X S π') id (tf X ξ)) ((Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))).map (Face.low X S (unit R' X S R')) id (tf X ξ))
      (TensorProduct.map (change w _ _) (change φ.toSemilinearMap _ _) (Face.endMap X S b π σ (LinearMap.lsmul R W).flip π₁ π₂ {b} y)) := by
    rw [E2, hz]
  have c₁ := isChange_sys' (X := X) (S := S) w h₁ ∅
  have c₂ := isChange_sys' (X := X) (S := S) φ.toSemilinearMap h₂ ∅
  have eT₁ : ∀ x, T₁ x = inc (Face.low X S π') (hyp X S π').low ((Face.low X S (tsub X S ξ⁻¹ π')).map (Face.low X S π') id (tf X ξ) (change w _ _ x)) := fun x => by
    induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add x₁ x₂ a₁ a₂ => simp only [map_add, a₁, a₂]
    | of s ne f m =>
      have m' : tf X ξ (w ∘ f) ∈ (Face.low X S π').sub s := by simpa only [List.map_id, id] using (t₁'.sys ∅).sub s ne _ (c₁.sub s f m)
      rw [hT₁ s f m, c₁.of m, show (Face.low X S (tsub X S ξ⁻¹ π')).map (Face.low X S π') id (tf X ξ) (Sys.of _ s (w ∘ f)) = Sys.of _ s (tf X ξ (w ∘ f)) by
        simpa only [List.map_id] using (t₁'.sys ∅).map_of (c₁.sub s f m), inc_of (low_eq X S π') m']
  have eT₂ : ∀ x, T₂ x = inc (Face.low X S (unit R' X S R')) (X.one S 1) ((Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))).map (Face.low X S (unit R' X S R')) id (tf X ξ) (change φ.toSemilinearMap _ _ x)) := fun x => by
    induction x using Sys.Ch.ind' with
    | zero => simp only [map_zero]
    | add x₁ x₂ a₁ a₂ => simp only [map_add, a₁, a₂]
    | of s ne g m =>
      have m' : tf X ξ (φ.toSemilinearMap ∘ g) ∈ (Face.low X S (unit R' X S R')).sub s := by simpa only [List.map_id, id] using (t₂'.sys ∅).sub s ne _ (c₂.sub s g m)
      rw [hT₂ s g m, c₂.of m, show (Face.low X S (tsub X S ξ⁻¹ (unit R' X S R'))).map (Face.low X S (unit R' X S R')) id (tf X ξ) (Sys.of _ s (φ.toSemilinearMap ∘ g)) = Sys.of _ s (tf X ξ (φ.toSemilinearMap ∘ g)) by
        simpa only [List.map_id] using (t₂'.sys ∅).map_of (c₂.sub s g m), inc_of (one_eq R' X S) m']
      rfl
  have eA : faceEndMap X S π' b (faceTwistMap X S π π' w ξ b y) = TensorProduct.map (inc (Face.low X S π') (hyp X S π').low) (inc (Face.low X S (unit R' X S R')) (X.one S (1 : (Af K)ˣ →* R'ˣ)))
      ((Face.endMap X S b (X.ind S π' 1) (Face.pair π' (unit R' X S W')) (LinearMap.lsmul R' W').flip π' (unit R' X S R') {b}) ((Face.ends X S (tsub X S ξ⁻¹ (X.ind S π' 1)) {b}).map (Face.ends X S (X.ind S π' 1) {b}) id (tf X ξ) (change w _ _ y))) := by
    simp only [faceEndMap, faceTwistMap, LinearMap.comp_apply, inc_inc (ends_eq ok b)]
  rw [eA, eY]
  generalize Face.endMap X S b π σ (LinearMap.lsmul R W).flip π₁ π₂ {b} y = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a a' => simp only [TensorProduct.map_tmul, eT₁, eT₂]
  | add z z' e e' => simp only [map_add, e, e']

theorem face_squares {R R' W W' : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W']
    {π : Submodule R (GA K (n + 1) → W)} {σ : Submodule R (LeviGroup n 1 (Af K) → W)} {π₁ : Submodule R (GA K n → W)} {π₂ : Submodule R (GA K 1 → R)}
    (h : Face.IsStep X S π σ) (k : IsProd p S σ (LinearMap.lsmul R W).flip π₁ π₂) {π' : Submodule R' (GA K n → W')} (ok : (hyp X S π').Ok 1)
    {φ : R →+* R'} (w : W →ₛₗ[φ] W') {ξ : (Af K)ˣ →* R'ˣ} (c : IsClassFn S ξ)
    (M0 : ∀ f ∈ coef S (cong p K _) π, tf X ξ (w ∘ f) ∈ coef S (cong p K _) (X.ind S π' 1))
    (M1 : ∀ f ∈ coef S (cong p K n) π₁, tf X ξ (w ∘ f) ∈ coef S (cong p K n) π')
    (M2 : ∀ g ∈ coef S (cong p K 1) π₂, tf X ξ (φ ∘ g) ∈ coef S (cong p K 1) (unit R' X S R')) (b : Bool) :
    ∃ TB : (Face.ends X S π {b}).Ch →ₛₗ[φ] ((hyp X S π').edge 1 b).Ch,
      (∀ T : (Face.high X S π .univ).Ch →ₛₗ[φ] ((hyp X S π').high 1 .univ).Ch,
        (∀ s, ∀ f ∈ coef S (cong p K _) π, T (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        ∀ y, T (Face.endIn X S b π _ y) = FrameConstruction.endIn _ 1 b (TB y)) ∧
      ∀ (T₁ : (Face.low X S π₁).Ch →ₛₗ[φ] (hyp X S π').low.Ch) (T₂ : (Face.low X S π₂).Ch →ₛₗ[φ] (X.one S 1).Ch),
        (∀ s, ∀ f ∈ coef S (cong p K n) π₁, T₁ (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        (∀ s, ∀ g ∈ coef S (cong p K 1) π₂, T₂ (Sys.of _ s g) = Sys.of _ s (tf X ξ (φ ∘ g))) →
        ∀ y, TensorProduct.map T₁ T₂ (Face.endMap X S b π σ (LinearMap.lsmul R W).flip π₁ π₂ {b} y) = faceEndMap X S π' b (TB y) :=
  ⟨faceTwistMap X S π π' w ξ b, face_high_square h k ok w c M0 M1 M2 b, face_low_square h k ok w c M0 M1 M2 b⟩

theorem end_unit {R' W' : Type} [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] [IsLocalRing R'] [IsArtinianRing R']
    {π' : Submodule R' (GA K n → W')} (ok : (hyp X S π').Ok 1) (b : Bool)
    {A : ((hyp X S π').edge 1 b).Ch →ₗ[R'] (hyp X S π').low.Ch ⊗[R'] (X.one S 1).Ch} (hE : ArtinAllFields.Ch.IsEquiv R' (-(deg K * n : ℕ)) A) {r : R'}
    (hr : FrameConstruction.Sim R' A (fun x => r • (hyp X S π').endMap 1 b x)) :
    ∃ c₀ : R'ˣ, FrameConstruction.Sim R' A (fun x => c₀.val • (hyp X S π').endMap 1 b x) := by
  obtain ⟨G, hG, hGA, -⟩ := hE.inv
  have hB := FrameConstruction.hom_end ok b
  have hu : IsHom 0 (G ∘ₗ (hyp X S π').endMap 1 b) := FrameConstruction.hom_comp hG hB
  have H1 : FrameConstruction.Sim R' (fun x => x) (fun x => G (A x)) := (FrameConstruction.Sim.of hGA).symm.congr (fun _ => rfl) (fun _ => rfl)
  have H2 : FrameConstruction.Sim R' (fun x => G (A x)) (fun x => G (r • (hyp X S π').endMap 1 b x)) := hr.left hG
  have H3 : FrameConstruction.Sim R' (fun x => x) (fun x => r • (G ∘ₗ (hyp X S π').endMap 1 b) x) :=
    (H1.trans H2).congr (fun _ => rfl) (fun x => by simp only [LinearMap.comp_apply, map_smul])
  have hM := (FrameConstruction.ord_edge ok b).dg
  have hL := (FrameConstruction.ord_low ok).dg.tensor (FrameConstruction.ord_one (χ := 1) ok).dg
  obtain ⟨c₀, hc⟩ := unit_fix hM hL hu H3 hB
  exact ⟨c₀, hr.trans hc⟩

theorem exists_face {R R' W W' : Type} [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    [CommRing R'] [Algebra ℤ_[p] R'] [AddCommGroup W'] [Module R' W'] [IsLocalRing R'] [IsArtinianRing R']
    {π : Submodule R (GA K (n + 1) → W)} {σ : Submodule R (LeviGroup n 1 (Af K) → W)} {π₁ : Submodule R (GA K n → W)} {π₂ : Submodule R (GA K 1 → R)}
    (h : Face.IsStep X S π σ) (k : IsProd p S σ (LinearMap.lsmul R W).flip π₁ π₂) {π' : Submodule R' (GA K n → W')} (ok : (hyp X S π').Ok 1)
    {φ : R →+* R'} (w : W →ₛₗ[φ] W') {ξ : (Af K)ˣ →* R'ˣ} (c : IsClassFn S ξ)
    (M0 : ∀ f ∈ coef S (cong p K _) π, tf X ξ (w ∘ f) ∈ coef S (cong p K _) (X.ind S π' 1))
    (M1 : ∀ f ∈ coef S (cong p K n) π₁, tf X ξ (w ∘ f) ∈ coef S (cong p K n) π')
    (M2 : ∀ g ∈ coef S (cong p K 1) π₂, tf X ξ (φ ∘ g) ∈ coef S (cong p K 1) (unit R' X S R')) (b : Bool) :
    ∃ (TB : (Face.ends X S π {b}).Ch →ₛₗ[φ] ((hyp X S π').edge 1 b).Ch)
      (A : ((hyp X S π').edge 1 b).Ch →ₗ[R'] (hyp X S π').low.Ch ⊗[R'] (X.one S 1).Ch) (c₀ : R'ˣ),
      IsHom (-(deg K * n : ℕ)) A ∧ FrameConstruction.Sim R' A (fun x => c₀.val • (hyp X S π').endMap 1 b x) ∧
      (∀ T : (Face.high X S π .univ).Ch →ₛₗ[φ] ((hyp X S π').high 1 .univ).Ch,
        (∀ s, ∀ f ∈ coef S (cong p K _) π, T (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        ∀ y, T (Face.endIn X S b π _ y) = FrameConstruction.endIn _ 1 b (TB y)) ∧
      ∀ (T₁ : (Face.low X S π₁).Ch →ₛₗ[φ] (hyp X S π').low.Ch) (T₂ : (Face.low X S π₂).Ch →ₛₗ[φ] (X.one S 1).Ch),
        (∀ s, ∀ f ∈ coef S (cong p K n) π₁, T₁ (Sys.of _ s f) = Sys.of _ s (tf X ξ (w ∘ f))) →
        (∀ s, ∀ g ∈ coef S (cong p K 1) π₂, T₂ (Sys.of _ s g) = Sys.of _ s (tf X ξ (φ ∘ g))) →
        ∀ y, TensorProduct.map T₁ T₂ (Face.endMap X S b π σ (LinearMap.lsmul R W).flip π₁ π₂ {b} y) = A (TB y) := by
  obtain ⟨TB, h3, h4⟩ := face_squares h k ok w c M0 M1 M2 b
  obtain ⟨r, hr⟩ := faceEndMap_sim_smul_endMap ok b
  have hE := isEquiv_faceEndMap ok b
  obtain ⟨c₀, hc⟩ := end_unit ok b hE hr
  exact ⟨TB, faceEndMap X S π' b, c₀, hE.toIsHom, hc, h3, h4⟩
end

end ArtinAllFieldsProofs.StageKoszulMapReduction
