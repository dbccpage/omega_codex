import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.PolarCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
import Gln.ArtinConjecture.AllFields.EveryField.Operators.PoleBlock
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.OperatorDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
open CategoryTheory ArtinSoluble.CA IsLocalRing Filter RankInduction₂ RankInduction₂.Purity₃.AdicMatrixCoefficients MC.Th
open ArtinAllFields.OperatorCalculus (RankAt tens)
open Pat (OO StageIndex₂ StageUltrafilter₃)
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] [IsFractionRing B Q]

theorem exists_num {Y : ArtinAllFields.OperatorCalculus.Cx B} {Y' : ArtinAllFields.OperatorCalculus.Cx Q} {j : ℤ} {E : Type*} [Ring E] {op : E → (Y ⟶ Y)} {op' : E → (Y' ⟶ Y')} {val : E → Q} {u : B}
    (hom : ∃ f : E →+* End Y, ⇑f = op) (iso : ∃ e : (tens (algebraMap B Q)).cx.obj Y ≅ Y', Sh.Carries e.hom (fun T => (tens (algebraMap B Q)).cx.map (op T)) op')
    (h : ∃ c : Vec Y' j, ∀ T, c.val (op' T) = val T) (b : ∃ r, Sh.Betti u Y r) (un : IsUnit (algebraMap B Q u)) (k : ℕ) :
    ∃ θ : E →+ B, IsUnit (algebraMap B Q (θ 1)) ∧ (∀ T, algebraMap B Q (θ T) = θ 1 • val T) ∧ (∀ T T', op T = op T' → θ T = θ T') ∧
      ∀ (J : Ideal B) T, RankAt (Ideal.Quotient.mk J) (u ^ k • op T) j 0 → θ T ∈ J := by
  obtain ⟨⟨f, rfl⟩, ⟨i, hi⟩, ⟨c, hc⟩, r, b⟩ := And.intro hom (And.intro iso (And.intro h b))
  obtain ⟨m, rk⟩ := b j
  let Φ : (Y'.X j ⟶ Y'.X j) →ₗ[Q] Q := ⟨⟨fun E => c.ℓ (E.hom c.v), fun _ _ => c.ℓ.map_add _ _⟩, fun _ _ => c.ℓ.map_smul _ _⟩
  have form : IsForm Y' j Φ := by
    refine ⟨fun i a => ?_, fun i a => ?_⟩
    · obtain rfl | ne := eq_or_ne i (j - 1)
      exacts [LinearMap.congr_fun c.cocyc _, by rw [Y'.shape i j (show ¬ i + 1 = j by omega), Limits.comp_zero, map_zero]]
    · obtain rfl | ne := eq_or_ne (j + 1) i
      exacts [by simp [Φ, c.cyc], by rw [Y'.shape j i ne, Limits.zero_comp, map_zero]]
  obtain ⟨Ψ₀, form, e₀⟩ := form.tens _ i
  obtain ⟨Ψ, form, e, x, fin⟩ := form.finite rk (by simpa using un.pow m)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) x
  have inj := IsFractionRing.injective B Q
  obtain ⟨L, hL⟩ : ∃ L : _ →ₗ[B] B, ∀ E, algebraMap B Q (L E) = d.1 • Ψ E := by
    choose y hy using hd
    choose a ha using fin
    have (E : _) : algebraMap B Q (∑ i, a E i * y i) = d.1 • Ψ E := by simp [ha, hy, Finset.smul_sum]
    exact ⟨⟨⟨fun E => ∑ i, a E i * y i, fun _ _ => inj (by simp only [map_add, this, smul_add])⟩,
      fun _ _ => inj (by simp only [smul_eq_mul, map_mul, this, LinearMap.map_smulₛₗ, RingHom.id_apply, mul_smul_comm])⟩, this⟩
  have z {E} (h : Ψ E = 0) : L E = 0 := inj (by simp [hL, h])
  have one : L ((f 1).f j) = d := inj (by
    rw [hL, map_one f, End.one_def, e, e₀ _ (𝟙 _) (by simp), show Φ ((𝟙 Y' : Y' ⟶ Y').f j) = 1 from c.one, Algebra.smul_def, mul_one])
  refine ⟨.mk' (fun T => u ^ k * L ((f T).f j)) fun _ _ => by rw [← mul_add, ← map_add, map_add f]; rfl, ?_, fun T => ?_, fun _ _ h => congrArg (fun F : Y ⟶ Y => u ^ k * L (F.f j)) h,
    fun J T ⟨w, un, a, b, s, t, mem⟩ => ?_⟩ <;> simp only [AddMonoidHom.mk'_apply, one]
  · rw [map_mul, map_pow]; exact (un.pow k).mul (IsLocalization.map_units Q d)
  · rw [map_mul, hL, mul_smul, ← Algebra.smul_def, (e _).trans ((e₀ _ _ (hi T)).trans (hc T))]
  · have : L _ ∈ J := Submodule.smul_induction_on (p := (L · ∈ J)) mem
      (fun r m E _ => by rw [map_smul]; exact Ideal.mul_mem_right _ _ (Ideal.mk_ker (I := J) ▸ m)) fun _ _ a b => by rw [map_add]; exact add_mem a b
    rw [show s = 0 by ext _ i; exact i.elim0, Limits.zero_comp, sub_zero, map_sub, map_sub, z (form.1 ..), z (form.2 ..), sub_zero, sub_zero, map_smul,
      ← Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, map_mul, un.mul_right_eq_zero] at this
    rw [← smul_eq_mul, ← map_smul]; exact Ideal.Quotient.eq_zero_iff_mem.1 this

variable {p n : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {S : D.K.Lev} {𝔫 : Sh.Num D.K} {𝔣 : Frame W n S} [IsCNL B]

structure Tends (θ : 𝔣.Ops 𝔫 → B) : Prop where
  sum : ∀ {ι : Type} (s : Finset ι) (T : ι → 𝔣.Ops 𝔫), θ (∑ x ∈ s, T x) = ∑ x ∈ s, θ (T x)
  congr : ∀ {T T'}, (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T i = T' i) → θ T = θ T'
  far : ∀ e, ∃ m, ∀ T, EF.Op.BlockPoles.FarMod m e T → θ T ∈ maximalIdeal B ^ e

theorem op_congr {R : ℕ → Type} [∀ j, CommRing (R j)] {x : Sh.StageRingProduct R →+* Q} (ae : Sh.FactorsThroughGerm x) {T T' : 𝔫.Ops n S R} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, T i = T' i) (V) :
    (𝔫.op x ⊥ T).app V = (𝔫.op x ⊥ T').app V := ae.map_congr (h.mono fun i e => congrArg (fun Z : Sh.Oper _ _ _ _ => (Sh.totMap (Z.nat _ _)).app _) e)

open scoped RankInduction₂.Fr in
theorem exists_tends {τ : 𝔣.Tower 𝔫} (dp : S.IsDeep) (st : EF.Op.BlockPoles.Steady τ ∧ ∃ c, 𝔫.IsFin 𝔣.y.st (p ^ c) τ) (g : 𝕋 (OO W) D.K n →+* B) [IsLocalHom g] (un : IsUnit (p : Q)) {val}
    (h : 𝔣.Has τ ((algebraMap B Q).comp g) val) : ∃ θ : 𝔣.Ops 𝔫 → B, IsUnit (algebraMap B Q (θ 1)) ∧ (∀ T, algebraMap B Q (θ T) = θ 1 • val T) ∧ Tends θ := by
  obtain ⟨st, c, fin⟩ := st
  have ok := InductionComplexes.frame_datum_valid_of_isDeep 𝔣 dp
  have ae := InductionComplexes.frame_ae 𝔣 g
  refine (EF.Op.BlockPoles.far_null fin ok st (.inl rfl) (Sh.top (n + 1) 𝔫.K)).elim fun k far =>
    (exists_num (𝔣.exists_opHom τ g) (𝔣.exists_iso τ g _) h.2 (fin.betti ok ae (.inl rfl)) (by simpa using un.pow c) k).elim fun θ h =>
    ⟨θ, h.1, h.2.1, fun s T => map_sum θ T s, fun e => h.2.2.1 _ _ (op_congr ae e _), fun e => (far e).imp fun m far T f => h.2.2.2 _ T (far T f _ _ _ _ ae fun a m => ?_)⟩
  obtain ⟨i, hi⟩ := 𝔣.exists_equiv
  have : maximalIdeal 𝔣.Λ ≤ (maximalIdeal B).comap ((g.comp 𝔣.x).comp (algebraMap 𝔣.Λ _)) := fun a m u => m <| by
    rw [RingHom.comp_apply, RingHom.comp_apply, isUnit_map_iff g, InductionComplexes.x_const, hi] at u
    exact (Fr.local_const 𝔣.Λ).1 a (.of_map i _ ((Ser.isLocalHom_ser _).1 _ u))
  have := Ideal.le_comap_pow _ e (Ideal.pow_right_mono this e (Ideal.pow_le_pow_right e.le_succ m))
  exact Ideal.Quotient.eq_zero_iff_mem.2 this

variable {θ : 𝔣.Ops 𝔫 → B} (h : Tends θ)
include h

theorem Tends.exists_co {T G} (good : Good (N := n + 1) (Λ := 𝔣.Λ) 𝔫 S T G) : ∃ μ : MC.𝔸 B T.LevelClassGroup, ∀ U (g : T.LevelClassGroup) k, MC.co μ U g k = θ fun i => G i (cls 𝔫 U i.2 · = g) k := by
  have (U : OpenSubgroup T.LevelClassGroup) := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  refine MC.Th.exists_meas (fun U q k => θ fun i => G i (cls 𝔫 U i.2 · = q) k) (fun U q e => ?_) fun U V s q k e => ?_
  · obtain ⟨m, far⟩ := h.far e
    exact (good.far U e _ (NeZero.ne (p ^ m))).mono fun k f => far _ (.of_forall fun i φ => isFar_of (f i q φ))
  have : ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∀ a, cls 𝔫 V m a = q ↔ cls 𝔫 U m a ∈ s := Fld.eventually_forall fun a => by
    filter_upwards [cls_lim 𝔫 U a, cls_lim 𝔫 V a] with m x y; rw [x, y, e]
  exact (h.congr ((ae_snd this).mono fun i e => by simp only [e, Finset.sum_apply, good.sum])).trans (h.sum s _)

theorem Tends.exists_sys [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} {d 𝔷} (k : An.IsKind 𝔬 d 𝔷) : ∃ Θ, 𝔷.IsSys 𝔣 θ Θ := by
  have nil := nil_st _ (p_mem 𝔣)
  have ex (T) (l : 𝔷.X ⊔ S ≤ T) : ∃ G, Good 𝔫 S T G ∧ ∀ {U g k c}, MC.ThetaCoefficientIndex.Terms ⟨T, U, g, k⟩ c → ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔷.seq 𝔣 c i = G i (cls 𝔫 U i.2 · = g) k := by
    obtain ⟨G, good, e⟩ : ∃ G, Good 𝔫 S T G ∧ ∀ {U g k c}, MC.ThetaCoefficientIndex.Terms ⟨T, U, g, k⟩ c → ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, 𝔬.patchedTheta.seq 𝔣 c i = G i (cls 𝔫 U i.2 · = g) k := by
      refine ⟨_, good_im 𝔬 nil (by cases k <;> exact l) n, fun t => ?_⟩
      filter_upwards [ae_snd (cls_terms 𝔫 t), ae_snd (lev_stages 𝔫 t.stages)] with i e lv
      rw [MC.OperatorMeasure.seq]
      refine congrArg (Sh.Oper.push (S := 𝔫.lev S i.2) · _ _) ((op_eq ..).trans ?_)
      rw [t.k]
      exact congrArg₂ (idelicThetaOperator _ _ _ _ · · _) lv (funext fun a => propext (e a))
    cases k
    exacts [⟨G, good, e⟩, ⟨_, good.flip nil, fun t => (e t).mono fun _ e => congrArg Sh.Oper.flip e⟩]
  choose G good eq using ex
  choose! Θ e using fun T l => h.exists_co (good T l)
  exact ⟨Θ, fun ⟨T, U, g, k⟩ _ l t => (e T l U g k).trans (h.congr (eq T l t)).symm⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.CompressionModel
