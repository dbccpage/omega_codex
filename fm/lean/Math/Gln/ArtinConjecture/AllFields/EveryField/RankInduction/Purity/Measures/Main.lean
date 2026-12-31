import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.PolarCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.StableTowers
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.PoleBlock
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinAllFields.OperatorCalculus (RankAt)
variable {p : ℕ} [Fact p.Prime] {W A B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing A] [CommRing B] {D : Setting p} {n : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}

namespace AdicMatrixCoefficients
theorem IsForm.mem {Y : ArtinAllFields.OperatorCalculus.Cx A} {j} {g : A →+* B} {c : _ →ₛₗ[g] B} (h : IsForm Y j c) {J : Ideal A} {Z : Y ⟶ Y} (r : RankAt (Ideal.Quotient.mk J) Z j 0) :
    c (Z.f j) ∈ J.map g := by
  obtain ⟨w, un, a, b, s, t, mem⟩ := r
  have : c _ ∈ J.map g := Submodule.smul_induction_on (p := (c · ∈ J.map g)) mem
    (fun r m E _ => by rw [LinearMap.map_smulₛₗ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mk_ker (I := J) ▸ m))) fun _ _ a b => by rw [map_add]; exact add_mem a b
  rw [show s = 0 by ext _ i; exact i.elim0, Limits.zero_comp, sub_zero, map_sub, map_sub, h.1, h.2, sub_zero, sub_zero, LinearMap.map_smulₛₗ,
    ← Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul, map_mul] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((un.map (Ideal.quotientMap (J.map g) g Ideal.le_comap_map)).mul_right_eq_zero.1 this)

theorem form_val {Y : ArtinAllFields.OperatorCalculus.Cx A} {j} (c : Vec Y j) : ∃ Φ : _ →ₗ[A] A, IsForm Y j Φ ∧ ∀ Z : Y ⟶ Y, Φ (Z.f j) = c.val Z := by
  refine ⟨⟨⟨fun E => c.ℓ (E.hom c.v), by simp⟩, by simp⟩, ⟨fun i a => ?_, fun i b => ?_⟩, fun _ => rfl⟩
  · obtain rfl | ne := eq_or_ne i (j - 1)
    · exact LinearMap.congr_fun c.cocyc _
    · simp [Y.shape i j (show i + 1 ≠ j by omega)]
  · obtain rfl | ne := eq_or_ne (j + 1) i
    · simp [c.cyc]
    · simp [Y.shape j i ne]

theorem map_pow_le [IsLocalRing A] [IsLocalRing B] (g : A →+* B) [IsLocalHom g] (e : ℕ) : (maximalIdeal A ^ e).map g ≤ maximalIdeal B ^ e := by
  rw [Ideal.map_pow]; exact Ideal.pow_right_mono (map_maximalIdeal_le g) e

theorem exists_rees [IsNoetherianRing B] (I : Ideal B) {u : B} (h : u ∈ nonZeroDivisors B) (e : ℕ) : ∃ e' : ℕ, ∀ x, u * x ∈ I ^ e' → x ∈ I ^ e := by
  obtain ⟨k, eq⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span {u})
  refine ⟨e + k, fun x m => ?_⟩
  obtain ⟨y, m, z⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right
    ((eq (e + k) (by omega)).le (show u * x ∈ _ from ⟨by simpa using m, Ideal.mem_span_singleton.2 (dvd_mul_right ..)⟩)))
  rwa [(mul_cancel_right_mem_nonZeroDivisors h).1 (z.trans (mul_comm ..)), Nat.add_sub_cancel] at m

variable (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) D.K n →+* B)

theorem local_lim : IsLocalHom ((Sh.lim 𝔣.Λ).comp (algebraMap 𝔣.Λ _)) := ⟨fun a => not_imp_not.1 fun h =>
  (pow_one (maximalIdeal (OO 𝔣.Λ))).le (Eq.subst (motive := (· ∈ _)) (Sh.lim_red 𝔣.Λ fun _ => a).symm
    (ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => (pow_one (maximalIdeal 𝔣.Λ)).ge h))))⟩

theorem exists_op : ∃ O : 𝔣.Ops 𝔫 →+ _, ∀ Z, O Z = 𝔣.op τ g Z := ⟨.mk' (𝔣.op τ g) fun Z Z' => by simp only [Frame.op, Sh.Num.op, Sh.patchOp_add]; rfl, fun _ => rfl⟩

theorem form_up {j} {Φ : _ →ₗ[B] B} (h : IsForm (𝔣.cx τ g) j Φ) :
    ∃ Ψ : _ →ₛₗ[g] B, IsForm (𝔣.cx τ (.id _)) j Ψ ∧ ∀ Z, Ψ ((𝔣.op τ (.id _) Z).f j) = Φ ((𝔣.op τ g Z).f j) := by
  obtain ⟨e, k⟩ : ∃ e : (ArtinAllFields.OperatorCalculus.tens g).cx.obj (𝔣.cx τ (.id _)) ≅ 𝔣.cx τ g, ∀ Z, (ArtinAllFields.OperatorCalculus.tens g).cx.map (𝔣.op τ (.id _) Z) ≫ e.hom = e.hom ≫ 𝔣.op τ g Z :=
    let ⟨e⟩ := Sh.nonempty_patF_comp_tens_iso 𝔣.x g; ⟨e.app _, fun _ => e.hom.naturality _⟩
  exact (h.tens g e).imp fun _ h => ⟨h.1, fun Z => h.2 _ _ (k Z)⟩
end AdicMatrixCoefficients

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} (dp : S.IsDeep) {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T)
include dp l

theorem ZetaOperatorFamily.pole_at (t : Test) (b : ℕ) (j : ℤ) [IsLocalRing A] {x : Sh.StageRingProduct (Sh.TruncatedStageRing (𝔱.fr n S).Λ) →+* A} (ae : Sh.FactorsThroughGerm x) (lc : IsLocalHom (x.comp (algebraMap (𝔱.fr n S).Λ _))) :
    ∃ c : ℕ, ∀ (U : OpenSubgroup T.LevelClassGroup) (e : ℕ), ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) → RankAt (Ideal.Quotient.mk (maximalIdeal A ^ e))
      (p ^ c • (𝔱.𝔫.op x ⊥ fun i => 𝔷.op n S (κ, ⟨T, U, g, k i⟩) i).app ((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (t.tower n b S 𝔱))) j 0 := by
  have ok := InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp
  obtain ⟨st, a, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp t
  obtain ⟨c, h⟩ := EF.Op.BlockPoles.far_null fin ok st (.inl rfl) j
  refine ⟨a * c, fun U e => ?_⟩
  obtain ⟨m, h⟩ := h e
  refine (AdicMatrixCoefficients.farMod ok l U m e).imp fun N far g k lt => ?_
  rw [← Nat.cast_smul_eq_nsmul A, pow_mul, Nat.cast_pow]
  exact h _ (far g k lt) _ _ x _ ae fun z m => Ideal.Quotient.eq_zero_iff_mem.2
    (AdicMatrixCoefficients.map_pow_le (x.comp (algebraMap (𝔱.fr n S).Λ _)) e (Ideal.mem_map_of_mem _ (Ideal.pow_le_pow_right e.le_succ m)))

theorem ZetaOperatorFamily.meas_of [ArtinSoluble.CA.IsCNL B] (c : (𝔱.fr n S).Ops 𝔱.𝔫 →+ B) (ae : ∀ Z Z', (∀ᶠ i in StageUltrafilter₃, Z i = Z' i) → c Z = c Z')
    (tail : ∀ U g (e : ℕ), ∀ᶠ k in atBot, c (𝔷.op n S (κ, ⟨T, U, g, k⟩)) ∈ maximalIdeal B ^ e) :
    ∃ θ : MC.𝔸 B T.LevelClassGroup, ∀ U g k, MC.co θ U g k = c (𝔷.op n S (κ, ⟨T, U, g, k⟩)) := by
  have sum (U V s g k h) := (ae _ _ ((AdicMatrixCoefficients.op_sum (InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp) l U V s g k h).mono fun i e =>
    e.trans (Finset.sum_apply i s fun x => 𝔷.op n S (κ, ⟨T, U, x.out, k⟩)).symm)).trans (map_sum c _ _)
  have (U : OpenSubgroup T.LevelClassGroup) := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  refine (MC.Th.exists_meas (fun U x k => c (𝔷.op n S (κ, ⟨T, U, x.out, k⟩))) (fun U _ => tail U _)
    fun U V s g k h => sum U V s _ k (by simpa only [QuotientGroup.out_eq'] using h)).imp fun θ e U g k => ?_
  rw [e, sum U U {↑g} g k fun _ => Finset.mem_singleton, Finset.sum_singleton]

theorem ZetaOperatorFamily.meas_op [ArtinSoluble.CA.IsCNL B] {τ : (𝔱.fr n S).Tower 𝔱.𝔫} {x : _ →+* A} (c : ((𝔱.fr n S).cx τ x ⟶ (𝔱.fr n S).cx τ x) →+ B)
    (tail : ∀ U (e : ℕ), ∃ N : ℕ, ∀ g (k : ℤ), k + N < 0 → c ((𝔱.fr n S).op τ x (𝔷.op n S (κ, ⟨T, U, g, k⟩))) ∈ maximalIdeal B ^ e) :
    ∃ θ : MC.𝔸 B T.LevelClassGroup, ∀ U g k, MC.co θ U g k = c ((𝔱.fr n S).op τ x (𝔷.op n S (κ, ⟨T, U, g, k⟩))) := by
  obtain ⟨O, e⟩ := AdicMatrixCoefficients.exists_op _ τ x
  have := ZetaOperatorFamily.meas_of dp l (c.comp O)
  simp only [AddMonoidHom.comp_apply, e] at this
  refine this (fun Z Z' h => congrArg c ?_) fun U g e => (tail U e).elim fun N h => (eventually_lt_atBot (-N : ℤ)).mono fun k _ => h g k (by omega)
  exact NatTrans.congr_app (Sh.patchOp_congr (h := InductionComplexes.frame_ae _ x) (e := h) ..) _

end ArtinAllFields.EF.RankInduction₂.Purity₃
