import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory Ch _root_.ArtinAllFields.Cx Sh
open ArtinAllFields.OperatorCalculus (tens)
variable {R R' : Type} [CommRing R] [CommRing R']

section
variable (φ : R →+* R') {M N : ModuleCat.{0} R} {M' N' : ModuleCat.{0} R'}

def tm (v : M) : (tens φ).F.obj M := letI := φ.toAlgebra; TensorProduct.tmul R (1 : R') v

theorem oneTensor_smul (r : R') (v : M) : r • tm φ v = letI := φ.toAlgebra; TensorProduct.tmul R r v :=
  letI := φ.toAlgebra; congrArg (TensorProduct.tmul R · v) (mul_one r)

variable {φ}

theorem tm_induction {P : (tens φ).F.obj M → Prop} (of : ∀ (r : R') v, P (r • tm φ v)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  letI := φ.toAlgebra; TensorProduct.induction_on (motive := P) x (show P 0 by simpa using of 0 0) (fun r v => (congrArg P (oneTensor_smul φ r v)).mp (of r v)) add

theorem exists_ext (f : M →ₛₗ[φ] M') : ∃ e : (tens φ).F.obj M ⟶ M', ∀ v, e.hom (tm φ v) = f v := by
  let := φ.toAlgebra
  let := Module.compHom M' φ
  have : IsScalarTower R R' M' := ⟨fun _ _ _ => mul_smul (φ _) _ _⟩
  exact ⟨ModuleCat.ofHom (LinearMap.liftBaseChange R' (⟨f.1, f.2⟩ : M →ₗ[R] M')), fun v => one_smul R' (f v)⟩

def ext (f : M →ₛₗ[φ] M') : (tens φ).F.obj M ⟶ M' := (exists_ext f).choose
@[simp] theorem extend_oneTensor (f : M →ₛₗ[φ] M') (v) : (ext f).hom (tm φ v) = f v := (exists_ext f).choose_spec v

theorem ext_sq {f : M →ₛₗ[φ] M'} {g : N →ₛₗ[φ] N'} {a : M ⟶ N} {b : M' ⟶ N'} (h : ∀ v, g (a.hom v) = b.hom (f v)) : (tens φ).F.map a ≫ ext g = ext f ≫ b := by
  refine ModuleCat.hom_ext (LinearMap.ext (tm_induction (fun r v => ?_) (by simp +contextual only [map_add, implies_true])))
  simp [show ((tens φ).F.map a).hom (tm φ v) = tm φ (a.hom v) from rfl, h]

theorem isIso_ext {ι : Type} [Fintype ι] {f : M →ₛₗ[φ] M'} (b : ι → R') (l : ι → R' → R) (F : ι → M' →+ M) (sum : ∀ r, ∑ k, φ (l k r) * b k = r)
    (left : ∀ k (r : R') v, F k (r • f v) = l k r • v) (right : ∀ y, ∑ k, b k • f (F k y) = y) : IsIso (ext f) := by
  have ad (v w : M) : tm φ (v + w) = tm φ v + tm φ w := letI := φ.toAlgebra; TensorProduct.tmul_add ..
  have sm (c : R) (v : M) : tm φ (c • v) = φ c • tm φ v := letI := φ.toAlgebra; (TensorProduct.smul_tmul c (1 : R') v).symm
  refine (ConcreteCategory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2 ⟨fun y => ∑ k, b k • tm φ (F k y), tm_induction (fun r v => ?_) ?_, fun y => ?_⟩)
  · simp [left, sm, smul_smul, ← Finset.sum_smul, mul_comm (b _), sum]
  · simp +contextual [ad, Finset.sum_add_distrib]
  · simp [right]
end

variable {p n N M : ℕ} [Fact p.Prime] {K H : Type} [Group H] [Field K] [NumberField K] (X : Side p K) (S : Set (Pl K))
  {𝔅 : Set (GA K N × H × R)} {𝔅' : Set (GA K N × H × R')}

theorem coef_map {V : Rep.{0} R H} {V' : Rep.{0} R' H} (w : V → V') (z : w 0 = 0) (a : ∀ b ∈ 𝔅, ∃ b' ∈ 𝔅', b'.1 = b.1)
    (c : ∀ b' ∈ 𝔅', ∃ b ∈ 𝔅, b'.1 = b.1 ∧ ∀ v, b'.2.2 • V'.ρ b'.2.1 (w v) = w (b.2.2 • V.ρ b.2.1 v)) (f) (m : f ∈ coef S (cong p K N) (indSub 𝔅 V)) :
    w ∘ f ∈ coef S (cong p K N) (indSub 𝔅' V') := by
  obtain ⟨m, u, s, C, k, e⟩ := m
  refine ⟨fun x => ?_, fun x h y => congrArg w (u x h y), s.mono fun x h y => congrArg w (h y), C, k, fun x h => (congrArg w (e x h)).trans z⟩
  obtain ⟨u, s, C, k, e⟩ := m x
  refine ⟨fun b' h g => ?_, s.mono fun x h y => congrArg w (h y), C, k, fun x h => (congrArg w (e x fun b m => ?_)).trans z⟩
  · obtain ⟨b, m, e, q⟩ := c b' h
    rw [e]; exact (q _).trans (congrArg w (u b m g))
  · obtain ⟨b', m, e⟩ := a b m
    exact e ▸ h b' m

theorem exists_chains_baseChange [Algebra R R'] [Module.Free R R'] [Module.Finite R R'] (h : 𝔅' = (fun b => (b.1, b.2.1, algebraMap R R' b.2.2)) '' 𝔅) {A} (su : X.IsSupp S A) :
    ∃ η : chains X S 𝔅 A ⋙ (tens (algebraMap R R')).cx ⟶ baseChangeRep R' ⋙ chains X S 𝔅' A, (∀ V k, IsIso ((η.app V).f k)) ∧
      ∀ (T : Oper N R X S) V, (tens _).cx.map ((T.nat 𝔅 A).app V) ≫ η.app V = η.app V ≫ ((T.push (algebraMap R R') S).nat 𝔅' A).app _ := by
  let w (V : Rep.{0} R H) : V →ₛₗ[algebraMap R R'] (baseChangeRep R').obj V := ⟨⟨TensorProduct.tmul R (1 : R'), TensorProduct.tmul_add _⟩,
    fun r v => (TensorProduct.tmul_smul r (1 : R') v).trans (algebraMap_smul R' r _).symm⟩
  have ch (V) : IsChange (w V) (sysOf X S 𝔅 V A) (sysOf X S 𝔅' _ A) := ⟨rfl, fun _ _ => rfl,
    fun _ => coef_map S (w V) (map_zero _) (fun b m => ⟨_, h.ge ⟨b, m, rfl⟩, rfl⟩) (by rw [h]; rintro _ ⟨b, m, rfl⟩; exact ⟨b, m, rfl, fun v => ((w V).map_smulₛₗ _ _).symm⟩),
    fun s f m a k => (congrArg (w V) (m a k)).trans (map_zero _)⟩
  have hom (V) := (ch V).isHom X.valid_sys X.valid_sys
  have ex (V k) : ∃ f : (functionChainComplex X S (indSub 𝔅 V) A).X k →ₛₗ[algebraMap R R'] (functionChainComplex X S (indSub 𝔅' ((baseChangeRep R').obj V)) A).X k,
      ∀ v, IsDifferentialGraded.val _ k (f v) = change (w V) (sysOf X S 𝔅 V A) (sysOf X S 𝔅' _ A) (IsDifferentialGraded.val _ k v) :=
    ⟨⟨⟨fun v => ⟨change (w V) _ _ v.1, show _ ∈ DifferentialGrading.X (-k) by simpa only [add_zero] using (hom V).deg v.2⟩, fun _ _ => Subtype.ext (map_add ..)⟩,
      fun _ _ => Subtype.ext (LinearMap.map_smulₛₗ ..)⟩, fun _ => rfl⟩
  choose f hf using ex
  have nat {V V'} (a : V ⟶ V') (k v) : f V' k (((chMap X S 𝔅 a le_rfl).f k).hom v) = ((chMap X S 𝔅' ((baseChangeRep R').map a) le_rfl).f k).hom (f V k v) := by
    refine IsDifferentialGraded.val_injective _ ?_
    rw [hf, chMap, chMap, IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ _ le_rfl), IsDifferentialGraded.val_toHom _ _ (isHom_sysOf X S _ _ le_rfl), hf]
    generalize IsDifferentialGraded.val _ k v = x
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s g m =>
      by_cases ne : s = []
      · simp only [ne, Sys.of_nil, map_zero]
      have k := isMap_sysOf X S 𝔅 a (le_refl A)
      rw [k.map_of m, (ch V).of m, (ch V').of (k.sub s ne g m), (isMap_sysOf X S _ _ le_rfl).map_of ((ch V).sub s g m)]; rfl
  have dd (V i j) (e : i + 1 = j) (v) : f V j (((functionChainComplex X S _ A).d i j).hom v) = ((functionChainComplex X S _ A).d i j).hom (f V i v) :=
    IsDifferentialGraded.val_injective _ (by rw [hf, IsDifferentialGraded.val_d _ e, IsDifferentialGraded.val_d _ e, hf, (hom V).2])
  have op (T : Oper N R X S) (V k v) : f V k (((T.on _ A).f k).hom v) = (((T.push (algebraMap R R') S).on _ A).f k).hom (f V k v) := by
    simp only [Oper.on, dif_pos su]
    exact IsDifferentialGraded.val_injective _ ((hf ..).trans ((T.over_iff_chainMap_over _).2 (T.ov_ch_push_ch _ le_rfl) ⟨_, _, A, su⟩ ⟨_, _, A, su⟩ (w V) (ch V) k v _ (hf ..)).symm)
  refine ⟨⟨fun V => ⟨fun k => ext (f V k), fun i j e => (ext_sq (dd V i j e)).symm⟩, fun V V' a => HomologicalComplex.hom_ext _ _ fun k => ext_sq (nat a k)⟩,
    fun V k => ?_, fun T V => HomologicalComplex.hom_ext _ _ fun k => ext_sq (op T V k)⟩
  have b := Module.Free.chooseBasis R R'
  obtain ⟨l, l₁, l₂, l₃⟩ : ∃ l : _ → (baseChangeRep R').obj V →+ V, (∀ j (r : R') v, l j (r • w V v) = b.repr r j • v) ∧ (∀ y, ∑ j, b j • w V (l j y) = y) ∧
      ∀ j (c : R) g y, c • V.ρ g (l j y) = l j (algebraMap R R' c • ((baseChangeRep R').obj V).ρ g y) := by
    show ∃ l : _ → TensorProduct R R' V →+ V, (∀ j (r : R') v, l j (r • .tmul R 1 v) = b.repr r j • v) ∧ (∀ y, ∑ j, b j • TensorProduct.tmul R (1 : R') (l j y) = y) ∧
      ∀ j (c : R) g y, c • V.ρ g (l j y) = l j (algebraMap R R' c • (V.ρ g).baseChange R' y)
    refine ⟨fun j => (TensorProduct.lift (LinearMap.lsmul R V ∘ₗ b.coord j)).toAddMonoidHom, by simp [TensorProduct.smul_tmul'], fun y => ?_, fun j c g y => ?_⟩
    · induction y with
      | zero => simp
      | add x y a b => simp only [map_add, TensorProduct.tmul_add, smul_add, Finset.sum_add_distrib, a, b]
      | tmul r v => simp [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    · induction y with
      | add x y a b => simp only [map_add, smul_add, a, b]
      | _ => simp
  have mem (j) := coef_map (p := p) (𝔅 := 𝔅') (𝔅' := 𝔅) S (l j) (map_zero _) (by rw [h]; rintro _ ⟨b, m, rfl⟩; exact ⟨b, m, rfl⟩) fun b m => ⟨_, h.ge ⟨b, m, rfl⟩, rfl, l₃ j _ _⟩
  have co := (sysOf X S 𝔅 V A).isCo_of
  have co' := (sysOf X S 𝔅' ((baseChangeRep R').obj V) A).isCo_of
  choose F hF using fun j => ExactFreeChains.exists_addHom (Φ := sysOf X S 𝔅' ((baseChangeRep R').obj V) A) X.valid_sys (fun s g => (sysOf X S 𝔅 V A).of s (l j ∘ g)) (fun _ => Sys.of_nil)
    (fun s x m y k => .trans (congrArg _ (funext fun _ => (l j).map_add ..)) ((co.lin s).add _ (mem j x m) _ (mem j y k)))
    (fun s x m => Sys.of_null fun a k => (congrArg (l j) (m a k)).trans (map_zero _))
    fun γ s x m => co.inv γ s _ (mem j x m) ((X.valid_sys (A := A)).sub_act γ s _ (mem j x m))
  have ex (j) : ∃ G : (functionChainComplex X S (indSub 𝔅' ((baseChangeRep R').obj V)) A).X k →+ (functionChainComplex X S (indSub 𝔅 V) A).X k, ∀ v, IsDifferentialGraded.val _ k (G v) = F j (IsDifferentialGraded.val _ k v) :=
    ⟨.mk' (fun v => ⟨F j v.1, Sys.mem_of_deg (F j) (S := DifferentialGrading.X (-k)) (fun s a m e => by rw [hF j s a m]; exact Sys.of_mem e) v.2⟩) fun _ _ => Subtype.ext (map_add ..), fun _ => rfl⟩
  choose G hG using ex
  refine isIso_ext (f := f V k) b (fun j r => b.repr r j) G (by simp [← Algebra.smul_def]) (fun j r v => IsDifferentialGraded.val_injective _ ?_) fun v => IsDifferentialGraded.val_injective _ ?_
  all_goals simp only [hG, hf, map_smul, map_sum]; generalize IsDifferentialGraded.val _ k v = x
  · induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, smul_add, a, b]
    | of s g m =>
      have m' := (ch V).sub s g m
      rw [(ch V).of m, ← (co'.lin s).smul _ _ m', hF _ _ _ (Submodule.smul_mem _ _ m'), ← (co.lin s).smul _ _ m]
      exact congrArg _ (funext fun _ => l₁ ..)
  · induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, smul_add, Finset.sum_add_distrib, a, b]
    | of s g m =>
      let o : (sysOf X S 𝔅' ((baseChangeRep R').obj V) A).sub s →ₗ[R'] _ := ⟨⟨fun a => (sysOf X S 𝔅' _ A).of s a.1, fun a b => (co'.lin s).add _ a.2 _ b.2⟩, fun r a => (co'.lin s).smul r _ a.2⟩
      have := congrArg o (show ∑ j, b j • ⟨_, (ch V).sub s _ (mem j g m)⟩ = ⟨g, m⟩ from Subtype.ext (funext fun a => by rw [Submodule.coe_sum, Finset.sum_apply]; exact l₂ _))
      simp only [map_sum, map_smul] at this
      simp only [hF _ _ _ m, (ch V).of (s := s) (mem _ g m)]
      exact this

open scoped Classical in
theorem torRel_map [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] (φ : R →+* R') (nil : IsNilpotent (p : R)) (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (fin : B.V.Finite) (ι : Fin n → Fin N) :
    torRel X S (fun i => (Units.map φ.toMonoidHom).comp (δ i)) B ι = (fun b => (b.1, b.2.1, φ b.2.2)) '' torRel X S δ B ι := by
  have ch (g t) (e : Pl K → ℕ) : Units.map φ.toMonoidHom ((X.wt S δ t)⁻¹ * ∏ᶠ v ∈ B.V, eps p {v} R g ^ e v) =
      (X.wt S (fun i => (Units.map φ.toMonoidHom).comp (δ i)) t)⁻¹ * ∏ᶠ v ∈ B.V, eps p {v} R' g ^ e v := by
    simp only [finprod_mem_eq_finite_toFinset_prod _ fin, Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply,
      MonoidHom.pow_apply, map_mul, map_inv, map_prod, map_pow, Par.map_eps nil]
  ext ⟨a, g, c⟩
  constructor
  · rintro ⟨⟨t, h, e⟩, k⟩
    dsimp only at e; subst e
    exact ⟨(a, g, ↑((X.wt S δ t)⁻¹ * ∏ᶠ v ∈ B.V, eps p {v} R (X.cls g.1) ^ if v ∈ X.P then B.o v else N - M - B.o v)), ⟨⟨t, h, rfl⟩, k⟩, congr((a, g, $(ch ..).val))⟩
  · rintro ⟨b, ⟨⟨t, h, e⟩, k⟩, ⟨⟩⟩
    exact ⟨⟨t, h, (congrArg φ e).trans congr($(ch ..).val)⟩, k⟩

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
