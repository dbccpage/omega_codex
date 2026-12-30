import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Koszul.TorusRepresentation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.RankOneKoszul
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.PrincipalSeriesProduct
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open ArtinAllFields.Ch
section grade
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]

theorem exists_gammaGroupProj (h : IsDifferentialGraded R M) (m : ℤ) : ∃ P : M →ₗ[R] M, (∀ x, P x ∈ DifferentialGrading.X m) ∧ ∀ {k : ℤ} {x : M}, x ∈ DifferentialGrading.X k → P x = if k = m then x else 0 := by
  obtain ⟨F, hF⟩ := KunnethModels.exists_map h fun k => if k = m then (LinearMap.id : M →ₗ[R] M) else 0
  have e : ∀ {k : ℤ} {x : M}, x ∈ DifferentialGrading.X k → F x = if k = m then x else 0 := fun {k x} hx => by
    rw [hF hx]; split_ifs <;> rfl
  refine ⟨F, fun x => KunnethModels.ind h (Q := fun x => F x ∈ DifferentialGrading.X m) (fun k x hx => ?_) (fun x y a b => by rw [map_add]; exact add_mem a b) x, e⟩
  rw [e hx]; split_ifs with hk
  · exact hk ▸ hx
  · exact zero_mem _

theorem mem_of_injective (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {f : M →ₗ[R] N} (hf : Deg 0 f) (inj : Function.Injective f) {y : M} {n : ℤ}
    (hy : f y ∈ DifferentialGrading.X n) : y ∈ DifferentialGrading.X n := by
  obtain ⟨P, Pm, Pe⟩ := exists_gammaGroupProj hM n
  obtain ⟨Q, -, Qe⟩ := exists_gammaGroupProj hN n
  have c : Q (f y) = f (P y) := KunnethModels.ind hM (Q := fun y => Q (f y) = f (P y)) (fun k x hx => by
      have hfx : f x ∈ DifferentialGrading.X (k : ℤ) := by simpa using hf hx
      rw [Qe hfx, Pe hx]; split_ifs <;> simp) (fun x y a b => by simp only [map_add, a, b]) y
  rw [Qe hy, if_pos rfl] at c
  have : P y = y := inj c.symm
  exact this ▸ Pm y
end grade
section pre
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}

omit [Algebra ℤ_[p] R] in
theorem isMap_high_restrict {E E' : Set Bool} (le : E ⊆ E') : (high X S π E').IsMap (high X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s _ f m => by rw [List.map_id]; exact m,
    fun s _ f _ m => by rw [List.map_id]; exact mem_vanish.2 fun a ha => mem_vanish.1 m a (survivingSet_mono le ha)⟩

variable (X S π) in
abbrev resT : (X.valid_sys (S := S) (U := cong p K (n + n')) (π := π) (A := X.allow S (types n n' .univ))).isDifferentialGraded₂.cx ⟶
    (X.valid_sys (S := S) (U := cong p K (n + n')) (π := π) (A := X.allow S (types n n' {true}))).isDifferentialGraded₂.cx :=
  IsDifferentialGraded.toHom _ _ ((high X S π .univ).map (high X S π {true}) id id)

omit [Algebra ℤ_[p] R] in
theorem isHom_resT : IsHom 0 ((high X S π .univ).map (high X S π {true}) id id) :=
  (isMap_high_restrict (Set.subset_univ _)).isHom X.valid_sys X.valid_sys


omit [Algebra ℤ_[p] R] in
theorem val_resT (i : ℤ) (x) : IsDifferentialGraded.val _ i (((resT X S π).f i).hom x) = (high X S π .univ).map (high X S π {true}) id id (IsDifferentialGraded.val _ i x) :=
  IsDifferentialGraded.val_toHom _ _ isHom_resT x

def endK (h : IsStep X S π σ) (i : ℤ) : (X.valid_rel (S := S) (U := cong p K (n + n')) (π := π) (A₀ := X.allow S (types n n' ∅)) (A := X.allow S (types n n' {false}))).isDifferentialGraded₂.cx.X i →ₗ[R]
    (kernelComplex₃ (resT X S π)).X i where
  toFun y := ⟨⟨endIn X S false π (high X S π .univ) y.1, show _ ∈ DifferentialGrading.X (-i) by simpa using (h.exact_end false).1.deg y.2⟩, by
    exact IsDifferentialGraded.val_injective _ ((val_resT i _).trans (((h.exact_end false).2.2.apply_apply_eq_zero y.1).trans (map_zero _).symm))⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul _ _ _))

theorem endKernel_coe (h : IsStep X S π σ) (i : ℤ) (y) : ((endK h i y).1.1 : (high X S π .univ).Ch) = endIn X S false π (high X S π .univ) y.1 := rfl

theorem endKernel_bijective (h : IsStep X S π σ) (i : ℤ) : Function.Bijective (endK h i) := by
  refine ⟨fun y y' e => Subtype.ext ((h.exact_end false).2.1 (congrArg (fun z => z.1.1) e)), fun x => ?_⟩
  obtain ⟨⟨c, hc⟩, hk⟩ := x
  have hk' : (high X S π .univ).map (high X S π {true}) id id c = 0 := by
    have := congrArg (IsDifferentialGraded.val _ i) hk
    exact (val_resT i ⟨c, hc⟩).symm.trans (this.trans (map_zero _))
  obtain ⟨y, rfl⟩ := ((h.exact_end false).2.2 c).1 hk'
  have hy : y ∈ DifferentialGrading.X (-i) := mem_of_injective X.valid_rel.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (by simpa using (h.exact_end false).1.deg) (h.exact_end false).2.1 hc
  exact ⟨⟨y, hy⟩, rfl⟩

def pre (h : IsStep X S π σ) (i : ℤ) : (kernelComplex₃ (resT X S π)).X i ≃ₗ[R]
    (X.valid_rel (S := S) (U := cong p K (n + n')) (π := π) (A₀ := X.allow S (types n n' ∅)) (A := X.allow S (types n n' {false}))).isDifferentialGraded₂.cx.X i :=
  (LinearEquiv.ofBijective (endK h i) (endKernel_bijective h i)).symm

theorem endIn_pre (h : IsStep X S π σ) (i : ℤ) (x) : endIn X S false π (high X S π .univ) (pre h i x).1 = x.1.1 := by
  rw [← endKernel_coe h i]; exact congrArg (fun z => z.1.1) ((LinearEquiv.ofBijective (endK h i) (endKernel_bijective h i)).apply_symm_apply x)
end pre
section two
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂
variable {p : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem alive_rank_one_eq_univ (A : Set (Pos K)) (s : List (SubspaceFlagVertex K 1)) : X.alive A s = Set.univ :=
  Set.eq_univ_of_forall fun _ F _ => (ArtinAllFields.Zeta.RankOneMeasure.bot_or_top F).elim .inl fun e => .inr (.inl e)

theorem isMap_twTwo {δ₁ χ' χ : (Af K)ˣ →* Rˣ} (h : IsClassFn S χ) (e : χ' * χ = δ₁) (δ : Fin 1 → (Af K)ˣ →* Rˣ) (hδ : ∀ i, δ i = δ₁) :
    (Face.low X S (X.principalSeriesAt R S δ)).IsMap (X.one S χ') id id (X.twist fun x => (χ x : R)) := by
  have hδ' : δ = fun _ => χ' * χ := funext fun i => (hδ i).trans e.symm
  subst hδ'
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun r f _ => funext fun a => smul_comm (χ (X.cls a) : R) r (f a)⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ _ m => BorelIwasawa.twist_mem X h m, fun s _ f _ z => ?_⟩
  · change (χ _ : R) • f _ = (χ _ : R) • f _
    rw [id_eq, map_mul X.cls, ← map_inv, X.cls_emb, mul_comm (princ _), h.princ]
  · rw [List.map_id]
    exact mem_vanish.2 fun a _ => smul_eq_zero_of_right _ (mem_vanish.1 z a (by rw [alive_rank_one_eq_univ]; trivial))
end two
section kos
variable {R M N N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] [AddCommGroup N'] [Module R N'] [DifferentialGrading N'] {r : ℕ}

theorem negOnePow_nat (i : ℕ) : ((i : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, ih, pow_succ]; ring

def kMap (k : N →ₗ[R] R) : M ⊗[R] N →ₗ[R] M := (TensorProduct.rid R M).toLinearMap ∘ₗ k.lTensor M

omit [DifferentialGrading M] [DifferentialGrading N] in
@[simp] theorem kMap_tmul (k : N →ₗ[R] R) (x : M) (y : N) : kMap k (x ⊗ₜ y) = k y • x := by simp [kMap]

def IsKosFam (k : Finset (Fin r) → N →ₗ[R] R) (t : Fin r → R) : Prop :=
  (∀ J (i : ℤ), i ≠ J.card → ∀ x ∈ DifferentialGrading.X i, k J x = 0) ∧ ∀ J x, k J (d x) = ∑ a ∈ Jᶜ, (-1) ^ {b ∈ J | b < a}.card * t a * k (insert a J) x

theorem IsKosFam.comp {k : Finset (Fin r) → N →ₗ[R] R} {t : Fin r → R} (h : IsKosFam k t) {g : N' →ₗ[R] N} (hg : IsHom 0 g) :
    IsKosFam (fun J => k J ∘ₗ g) t :=
  ⟨fun J i hi x hx => h.1 J i hi _ (by simpa using hg.deg hx), fun J x => by simp only [LinearMap.comp_apply, ← hg.comm, h.2]⟩

variable (hM : IsDifferentialGraded R M) (hN : IsDifferentialGraded R N) {k : Finset (Fin r) → N →ₗ[R] R} {t : Fin r → R} (hk : IsKosFam k t)
include hM hN hk

theorem kMap_deg (J : Finset (Fin r)) : Deg (-(J.card : ℤ)) (kMap (M := M) (k J)) := by
  intro n w hw
  refine KunnethModels.X_le hM hN ((DifferentialGrading.X (n + -(J.card : ℤ))).comap (kMap (M := M) (k J)).toAddMonoidHom) (fun i j e x hx y hy => ?_) hw
  change kMap (k J) (x ⊗ₜ y) ∈ DifferentialGrading.X (n + -(J.card : ℤ))
  rw [kMap_tmul]
  by_cases hj : (j : ℤ) = J.card
  · have : n + -(J.card : ℤ) = i := by omega
    rw [this]; exact hM.smul_mem _ hx
  · rw [hk.1 J j hj y hy, zero_smul]; exact zero_mem _

theorem kMap_d (J : Finset (Fin r)) {n : ℤ} {w : M ⊗[R] N} (hw : w ∈ DifferentialGrading.X n) :
    kMap (k J) (d w) = d (kMap (k J) w) + (n - J.card - 1).negOnePow • ∑ a ∈ Jᶜ, ((-1) ^ {b ∈ J | b < a}.card * t a) • kMap (k (insert a J)) w := by
  let F : M ⊗[R] N →+ M := (kMap (k J)).toAddMonoidHom.comp DifferentialGrading.d - (DifferentialGrading.d (M := M)).comp (kMap (k J)).toAddMonoidHom -
    (n - J.card - 1).negOnePow • ∑ a ∈ Jᶜ, ((-1) ^ {b ∈ J | b < a}.card * t a) • (kMap (M := M) (k (insert a J))).toAddMonoidHom
  suffices w ∈ F.ker by
    have e : F w = 0 := this
    simp only [F, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
      LinearMap.toAddMonoidHom_coe] at e
    rw [sub_sub, sub_eq_zero] at e
    exact e
  refine KunnethModels.X_le hM hN F.ker (fun i j e x hx y hy => ?_) hw
  show F (x ⊗ₜ y) = 0
  simp only [F, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,
    LinearMap.toAddMonoidHom_coe]
  rw [d_tmul hM hN hx y, map_add, map_zsmul, kMap_tmul, kMap_tmul, kMap_tmul, hM.d_smul, hk.2 J y]
  simp only [kMap_tmul]
  by_cases hj : (j : ℤ) = J.card + 1
  · have ei : n - J.card - 1 = (i : ℤ) := by omega
    rw [ei, Units.smul_def, negOnePow_nat, Finset.sum_smul]
    simp only [mul_smul]
    abel
  · have z : ∀ a ∈ Jᶜ, k (insert a J) y = 0 := fun a ha => hk.1 _ j (by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ha)]; push_cast; exact hj) y hy
    rw [Finset.sum_eq_zero fun a ha => by rw [z a ha, mul_zero], Finset.sum_eq_zero fun a ha => by rw [z a ha, zero_smul, smul_zero]]
    simp
end kos
section L
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂
variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  (S : Set (Pl K)) (B : Blk n M K) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) (V : Rep.{0} R (GroupTimesTorus n M K))

abbrev up : Blk (n + 1) M K := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩
abbrev πH : Submodule R (GA K (n + 1) → V) := indSub (torRel X S δ (up B) Fin.castSucc) V
abbrev π0 : Submodule R (GA K n → V) := indSub (torRel X S (Fin.init δ) B id) V
abbrev σH : Submodule R (LeviGroup n 1 (Af K) → V) := pair (twSub X S 1 (π0 X S B δ V)) (X.principalSeriesAt V S (δ ∘ Fin.natAdd n))
abbrev π2 : Submodule R (GA K 1 → R) := X.principalSeriesAt R S (δ ∘ Fin.natAdd n)

abbrev face : (ends X S (πH X S B δ V) {false}).Ch →ₗ[R] (Face.low X S (π0 X S B δ V)).Ch ⊗[R] (Face.low X S (π2 X S δ)).Ch :=
  faceMap X S false (πH X S B δ V) (σH X S B δ V) (LinearMap.lsmul R V).flip (twSub X S 1 (π0 X S B δ V)) (π2 X S δ) (π0 X S B δ V) {false}

abbrev twTwo (χ χ' : (Af K)ˣ →* Rˣ) : (Face.low X S (π2 X S δ)).Ch →ₗ[R] (X.one S χ').Ch :=
  (Face.low X S (π2 X S δ)).map (X.one S χ') id (X.twist fun x => (χ x : R))

def TwistedKoszulComposite (χ χ' : (Af K)ˣ →* Rˣ) (k : (X.one S χ').Ch →ₗ[R] R) : (ends X S (πH X S B δ V) {false}).Ch →ₗ[R] (Face.low X S (π0 X S B δ V)).Ch :=
  kMap (k ∘ₗ twTwo X S δ χ χ') ∘ₗ face X S B δ V

theorem koszulMap_apply₂ (χ χ' : (Af K)ˣ →* Rˣ) (k : (X.one S χ').Ch →ₗ[R] R) (y) :
    TwistedKoszulComposite X S B δ V χ χ' k y = kMap (k ∘ₗ twTwo X S δ χ χ') (face X S B δ V y) := rfl

example : (chainBoundarySequence X S B δ V).B = kernelComplex₃ (resT X S (πH X S B δ V)) := rfl
example : (chainBoundarySequence X S B δ V).E = (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂.cx := rfl
end L
section phi
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Face ArtinAllFields.EF.BlockStep₂
variable {p n M r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  (S : Set (Pl K)) (B : Blk n M K) (δ : Fin (n + 1) → (Af K)ˣ →* Rˣ) [NeZero n]

omit [Fact p.Prime] [Algebra ℤ_[p] R] [NeZero n] in
theorem isChar_last (c : IsChar p S δ) : IsChar p S (δ ∘ Fin.natAdd n) := ⟨c.lev, c.nil, fun _ => c.smooth _⟩

theorem isStepH (c : IsChar p S δ) (le : B.V ⊆ S) (V : Rep.{0} R (GroupTimesTorus n M K)) : IsStep X S (πH X S B δ V) (σH X S B δ V) :=
  isStep_left_tor (B := up B) (B' := B) c rfl (fun _ _ => rfl) le V

omit [NeZero n] in
theorem isProdH (c : IsChar p S δ) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    IsProd p S (σH X S B δ V) (LinearMap.lsmul R V).flip (twSub X S 1 (π0 X S B δ V)) (π2 X S δ) :=
  isProd_left (X := X) _ (isChar_last S δ c)

omit [NeZero n] in
theorem bijOn_twist_coef (c : IsChar p S δ) (V : Rep.{0} R (GroupTimesTorus n M K)) :
    Set.BijOn (tw 1 R X) (coef S (cong p K n) (twSub X S 1 (π0 X S B δ V))) (coef S (cong p K n) (π0 X S B δ V) : Set (GA K n → V)) :=
  bijOn_twSub c.lev c.nil

theorem face_hom (c : IsChar p S δ) (le : B.V ⊆ S) (V : Rep.{0} R (GroupTimesTorus n M K)) : IsHom (-(deg K * n : ℕ)) (face X S B δ V) := by
  have := ((isStepH X S B δ c le V).isEquiv_faceMap (isProdH X S B δ c V) (bijOn_twist_coef X S B δ c V) false).toIsHom
  simpa only [Nat.mul_one] using this

omit [NeZero n] in
theorem twTwo_hom {χ χ' : (Af K)ˣ →* Rˣ} (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) : IsHom 0 (twTwo X S δ χ χ') :=
  (isMap_twTwo (X := X) cl e (δ ∘ Fin.natAdd n) fun i => by
    simp only [Function.comp_apply]; congr 1; exact Fin.ext (by simp [Fin.natAdd, Subsingleton.elim i 0])).isHom X.valid_sys X.valid_sys

variable (c : IsChar p S δ) (le : B.V ⊆ S) (χ χ' : (Af K)ˣ →* Rˣ) (k : Finset (Fin r) → (X.one S χ').Ch →ₗ[R] R)

def phi (V : Rep.{0} R (GroupTimesTorus n M K)) : Finset (Fin r) → ArtinAllFields.CyclicPatchedModules.Mat (chainBoundarySequence X S B δ V).B (chainBoundarySequence X S B δ V).E := fun J i j =>
  ((((deg K * n : ℕ) : ℤ) + J.card) * i + J.card).negOnePow •
    ((X.valid_rel (S := S) (U := cong p K (n + 1)) (π := πH X S B δ V) (A₀ := X.allow S (types n 1 ∅)) (A := X.allow S (types n 1 {false}))).isDifferentialGraded₂.entry
      (X.valid_sys (S := S) (U := cong p K n) (π := π0 X S B δ V) (A := ∅)).isDifferentialGraded₂ (TwistedKoszulComposite X S B δ V χ χ' (k J)) i j ∘ₗ (pre (isStepH X S B δ c le V) i).toLinearMap)

variable {X S B δ χ χ' k}
variable (cl : IsClassFn S χ) (e : χ' * χ = δ (Fin.last n)) {t : Fin r → R} (hk : IsKosFam k t)
include c le cl e hk

theorem koszulMap_degree (V : Rep.{0} R (GroupTimesTorus n M K)) (J : Finset (Fin r)) : Deg (-((deg K * n : ℕ) + J.card : ℤ)) (TwistedKoszulComposite X S B δ V χ χ' (k J)) := by
  intro m y hy
  have h1 := (face_hom X S B δ c le V).deg hy
  have h2 := kMap_deg X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (hk.comp (twTwo_hom X S δ cl e)) J h1
  rw [koszulMap_apply₂]; convert h2 using 2; ring
end phi
end ArtinAllFieldsProofs.StageKoszulMapReduction
