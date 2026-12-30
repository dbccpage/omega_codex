import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplex
noncomputable section
namespace ArtinAllFields.EF.Sh.Tot
open CategoryTheory IsLocalRing Ch _root_.ArtinAllFields.Cx
open ArtinSoluble (UltraRing)

section
variable {p N : ℕ} [Fact p.Prime] {K R H : Type} [Group H] [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)}
  (𝔅 : Set (GA K N × H × R)) (A : Set (Pos K)) (T T' : Oper N R X S)

instance chains_linear : (chains X S 𝔅 A).Linear R where
  map_smul {V V'} f r := by
    have k := fun f : V ⟶ V' => isMap_sysOf X S 𝔅 f (le_refl A)
    refine .trans (congrArg (IsDifferentialGraded.toHom _ _) (Sys.hom_ext fun s n a m => ?_)) (IsDifferentialGraded.toHom_smul _ _ (isHom_sysOf X S 𝔅 f le_rfl) r)
    rw [(k (r • f)).map_of m, LinearMap.smul_apply, (k f).map_of m]
    exact ((Sys.isCo_of _).lin _).smul r _ ((k f).sub s n a m)

theorem isZero_cx_X_of_pos {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) {i : ℤ} (l : 0 < i) : Limits.IsZero (h.cx.X i) :=
  have : Subsingleton (h.cx.X i) := subsingleton_of_forall_eq 0 fun y => Subtype.ext ((h.neg (-i) (by omega)).le y.2)
  ModuleCat.isZero_of_subsingleton _

theorem nat_one (h : X.IsSupp S A) : (1 : Oper N R X S).nat 𝔅 A = 𝟙 _ := NatTrans.ext (funext fun _ => dif_pos h)

theorem nat_mul : (T * T').nat 𝔅 A = T'.nat 𝔅 A ≫ T.nat 𝔅 A := NatTrans.ext <| funext fun V =>
  show (T * T').on (indSub 𝔅 V) A = T'.on _ A ≫ T.on _ A by unfold Oper.on; split_ifs; exacts [rfl, Limits.comp_zero.symm]

theorem nat_add : (T + T').nat 𝔅 A = T.nat 𝔅 A + T'.nat 𝔅 A := NatTrans.ext <| funext fun V =>
  show (T + T').on (indSub 𝔅 V) A = T.on _ A + T'.on _ A by unfold Oper.on; split_ifs; exacts [rfl, (add_zero _).symm]

theorem nat_smul (r : R) : (r • T).nat 𝔅 A = r • T.nat 𝔅 A := NatTrans.ext <| funext fun V =>
  show (r • T).on (indSub 𝔅 V) A = r • T.on (indSub 𝔅 V) A by unfold Oper.on; split_ifs; exacts [rfl, (smul_zero _).symm]

theorem naturallyHomotopic_add_of_nullHomotopic {𝒞 : Type*} [Category 𝒞] {Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} {T T' : Φ ⟶ Φ} (u : ∀ V, Φ.obj V ⟶ Φ.obj V) (e : ∀ V, T.app V = u V)
    (h : ∀ V, Homotopy (u V) 0) (n : ∀ V V' (f : V ⟶ V') i j, (Φ.map f).f i ≫ (h V').hom i j = (h V).hom i j ≫ (Φ.map f).f j) : NaturallyHomotopic (T + T') T' :=
  ⟨fun V => ⟨(h V).hom, (h V).zero, fun i => by simp [e, (h V).comm]⟩, n⟩

theorem naturallyHomotopic_of_null_sub (h : (T - T').Null) : NaturallyHomotopic (T.nat 𝔅 A) (T'.nat 𝔅 A) := by
  rw [← sub_add_cancel T T', nat_add]
  generalize T - T' = T at h
  obtain ⟨h, n⟩ := h
  by_cases s : X.IsSupp S A
  swap
  · exact naturallyHomotopic_add_of_nullHomotopic (fun _ => 0) (fun _ => dif_neg s) (fun _ => .refl _) (by simp)
  refine naturallyHomotopic_add_of_nullHomotopic (fun V => T.1 ⟨V, indSub 𝔅 V, A, s⟩) (fun _ => dif_pos s) (fun V => h ⟨V, indSub 𝔅 V, A, s⟩) fun V V' φ i j => ?_
  have e : locOp (N := N) S (fun f => φ.hom (f 1)) = (φ.hom ∘ ·) := by ext; simp [locOp]
  have := n ⟨V, indSub 𝔅 V, A, s⟩ ⟨V', indSub 𝔅 V', A, s⟩ (fun f => φ.hom (f 1)) (e ▸ isMap_sysOf X S 𝔅 φ le_rfl) i j
  simp only [locMap, e] at this
  exact this
end

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

section
variable {H : Type} [Group H] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) (Φ : ∀ i : StageIndex₂, Rep.{0} (R i.1) H ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1))
  {Ψ Θ : ∀ i : StageIndex₂, Rep.{0} (R i.1) H ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)} [∀ i, (Φ i).Additive] [∀ i, (Ψ i).Additive] [∀ i, (Θ i).Additive]

theorem subsingleton_patF_obj_X_of_isZero (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (k) (h : ∀ i, Limits.IsZero ((Y i).X k)) : Subsingleton (((patchingFunctor x).obj Y).X k) :=
  have := fun i => ModuleCat.subsingleton_of_isZero (h i)
  have : Subsingleton ((ArtinAllFields.OperatorCalculus.pi Y).X k) := inferInstanceAs (Subsingleton (∀ i, (Y i).X k))
  ModuleCat.subsingleton_of_isZero ((ArtinAllFields.OperatorCalculus.tens x).F.map_isZero (ModuleCat.isZero_of_subsingleton ((ArtinAllFields.OperatorCalculus.pi Y).X k)))

abbrev pt := Functor.pi (fun i => tot (Φ i)) ⋙ patchingFunctor x

abbrev op (T : ∀ i, Φ i ⟶ Ψ i) : pt x Φ ⟶ pt x Ψ := Functor.whiskerRight (NatTrans.pi fun i => totMap (T i)) _

theorem pt_linear [∀ i : StageIndex₂, (Φ i).Linear (R i.1)] {V V' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) H} (f g : V ⟶ V') (a b : StageRingProduct R) :
    (pt x Φ).map (X := V) (Y := V') (fun i => a i • f i + b i • g i) = x a • (pt x Φ).map f + x b • (pt x Φ).map g := by
  refine .trans ?_ ((patF_map_add x _ _).trans (congrArg₂ _ (patF_map_smul x a _) (patF_map_smul x b _)))
  exact congrArg (patchingFunctor x).map (funext fun i => (tot (Φ i)).map_add.trans (congrArg₂ _ ((tot (Φ i)).map_smul _ _) ((tot (Φ i)).map_smul _ _)))

theorem op_id : op x Φ (fun _ => 𝟙 _) = 𝟙 _ := by
  simp only [op, totMap_id]; exact NatTrans.ext (funext fun _ => (patchingFunctor x).map_id _)

theorem op_comp (T : ∀ i, Φ i ⟶ Ψ i) (T' : ∀ i, Ψ i ⟶ Θ i) : op x Φ (fun i => T i ≫ T' i) = op x Φ T ≫ op x Ψ T' := by
  simp only [op, totMap_comp, ← Functor.whiskerRight_comp]; rfl

theorem op_add (T T' : ∀ i, Φ i ⟶ Ψ i) : op x Φ (fun i => T i + T' i) = op x Φ T + op x Φ T' := by
  simp only [op, totMap_add]
  exact NatTrans.ext (funext fun V => patF_map_add x ((NatTrans.pi fun i => totMap (T i)).app V) ((NatTrans.pi fun i => totMap (T' i)).app V))

theorem op_smul (a : StageRingProduct R) (T : ∀ i, Φ i ⟶ Ψ i) : op x Φ (fun i => a i • T i) = x a • op x Φ T := by
  simp only [op, totMap_smul]; exact NatTrans.ext (funext fun V => patF_map_smul x a ((NatTrans.pi fun i => totMap (T i)).app V))
end

open TensorProduct in
theorem tens_comp (x : A →+* B) (φ : B →+* C) : Nonempty ((ArtinAllFields.OperatorCalculus.tens x).cx ⋙ (ArtinAllFields.OperatorCalculus.tens φ).cx ≅ (ArtinAllFields.OperatorCalculus.tens (φ.comp x)).cx) := by
  algebraize [x, φ, φ.comp x]
  have k {M N : ModuleCat.{0} A} (f : M →ₗ[A] N) : (AlgebraTensorModule.cancelBaseChange A B C C N).toLinearMap ∘ₗ (f.baseChange B).baseChange C =
      f.baseChange C ∘ₗ (AlgebraTensorModule.cancelBaseChange A B C C M).toLinearMap := by ext; simp
  have e : (ArtinAllFields.OperatorCalculus.tens x).F ⋙ (ArtinAllFields.OperatorCalculus.tens φ).F ≅ (ArtinAllFields.OperatorCalculus.tens (φ.comp x)).F :=
    NatIso.ofComponents (fun M => (AlgebraTensorModule.cancelBaseChange A B C C M).toModuleIso) fun f => ModuleCat.hom_ext (k f.hom)
  exact ⟨NatIso.mapHomologicalComplex e _⟩

variable [IsLocalRing A]

theorem ultralimit_surjective : Function.Surjective (Pat.ultraLimitHom A) := fun z => by
  obtain ⟨a, e⟩ := (UltraRing.mk_surjective (A := UltraRing A)).comp UltraRing.mk_surjective.comp_left z
  exact ⟨fun i => a i.1 i.2, e⟩

variable [IsNoetherianRing A]

theorem ultralimit_eq_zero_iff₂ {a : StageIndex₂ → A} : Pat.ultraLimitHom A a = 0 ↔ ∀ n : ℕ, ∀ᶠ i in StageUltrafilter₃, a i ∈ maximalIdeal A ^ n :=
  UltraRing.mk_eq_zero.trans (forall_congr' fun n => (Filter.eventually_congr (.of_forall fun _ => UltraRing.mk_mem_pow)).trans
    (Pat.eventually_stageUltrafilter_iff (P := fun i => a i ∈ maximalIdeal A ^ n)).symm)

variable (A) in
theorem isLim : Pat.IsLim (Λ := UltraRing (UltraRing A)) StageUltrafilter₃ (lim A) := by
  obtain ⟨r, g, e : Ideal.span _ = _⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal A))
  have sp {B : Type} [CommRing B] (f : A →+* B) {s : Fin r → B} (h : ∀ k, s k = f (g k)) : Ideal.span (Set.range (ι := Fin r) s) = (maximalIdeal A).map f := by
    rw [← e, Ideal.map_span, ← Set.range_comp, funext h]; rfl
  refine ⟨fun z => (ultralimit_surjective (A := A) z).elim fun a e => ⟨_, (lim_red A a).trans e⟩, ⟨Prod.fst, Filter.tendsto_atTop.2 Pat.eventually_le⟩,
    r, fun k => red A fun _ => g k, ?_, (red_surjective A).forall.2 fun a => ?_⟩
  · rw [UltraRing.maximalIdeal_eq, UltraRing.maximalIdeal_eq, Ideal.map_map]
    exact sp _ fun k => lim_red A fun _ => g k
  refine (show lim A (red A a) = 0 ↔ Pat.ultraLimitHom A a = 0 by rw [lim_red]).trans (ultralimit_eq_zero_iff₂.trans
    (forall_congr' fun n => Filter.eventually_congr ((Pat.eventually_le n).mono fun i l => ?_)))
  rw [sp (algebraMap A (TruncatedStageRing A i.1)) (s := fun k => red A (fun _ => g k) i) fun _ => rfl, ← Ideal.map_pow]
  exact (Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (Nat.le_succ_of_le l))).symm

end ArtinAllFields.EF.Sh.Tot
