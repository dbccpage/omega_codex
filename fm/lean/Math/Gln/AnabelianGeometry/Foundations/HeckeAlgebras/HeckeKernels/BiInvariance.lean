import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Value
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.CosetConvolution
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
open Cv.WhittakerUnfolding

def IsBiinvariant₂ (N : B.HDiv ka K) (Ψ : Fam ka K k → Om) : Prop := ∀ u h, IsAdelicFamily u → IsInPrincipalCongruenceLevel N h → Ψ (h * u) = Ψ u ∧ Ψ (u * h) = Ψ u
def HasFiniteSupportInDegree (N : B.HDiv ka K) (d : ℤ) (Ψ : Fam ka K k → Om) : Prop := ∃ R : Finset (Fam ka K k), ∀ u, IsAdelicFamily u → Ψ u ≠ 0 → IsDeg u d ∧ ∃ t ∈ R, IsInPrincipalCongruenceLevel N (t⁻¹ * u)
def LeftRightHeckeAgree (N : B.HDiv ka K) (Ψ : Fam ka K k → Om) : Prop := ∀ V j u, j ≠ 0 → N V = 0 → IsAdelicFamily u → kr [(V, j)] Ψ u = hk V (-j) Ψ u

variable {N : B.HDiv ka K} {Ψ : Fam ka K k → Om} {V : P ka K} {j d : ℤ}
theorem isAdelicFamily_of_mem_level {h : Fam ka K k} (a : IsInPrincipalCongruenceLevel N h) : IsAdelicFamily h := Set.finite_empty.subset fun V hV => hV (a V).1

theorem kn_inv {h : Fam ka K k} (a : IsInPrincipalCongruenceLevel N h) : IsInPrincipalCongruenceLevel N h⁻¹ := fun V => inv_mem (cong_iff_mem_localCongruenceSubgroup.1 (a V))

theorem exists_isGlobalCharacterFrame₂ [Finite ka] [CharZero Om] [IsAlgClosed Om] (hF : B.IsFunField ka K) : ∃ gen K0 om ψ, IsGlobalCharacterFrame ka K Om gen K0 om ψ := by
  obtain ⟨gen, K0, om, hW⟩ := FunctionFieldLFunctionRoots.weilDifferentialExists_holds FunctionFieldLFunctionRoots.base_holds ka K hF
  have : NeZero (Monoid.exponent (Multiplicative ka)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, h⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative ka) Om (a := .ofAdd 1) (by simp)
  exact ⟨gen, K0, om, AddChar.toMonoidHomEquiv.symm ((Units.coeHom Om).comp φ), ‹_›, hF, ‹_›, ‹_›, hW, fun e => h (Units.ext (DFunLike.congr_fun e 1))⟩

theorem kn_mulSingle (hV : N V = 0) {c} (hc : c ∈ Kx k V) : IsInPrincipalCongruenceLevel N (Pi.mulSingle V c : Fam ka K k) := fun W => by
  by_cases e : W = V
  · subst e; rw [hV, Pi.mulSingle_eq_same]; exact cong_zero_of_mem_Kx₂ hc
  · rw [Pi.mulSingle_eq_of_ne e]; exact cong_one _ _

theorem biinvariant_kernel (H : IsBiinvariant₂ N Ψ) (hV : N V = 0) : IsBiinvariant₂ N (kr [(V, j)] Ψ) := fun u h hu hh => by
  simp only [kr_cons_eq_finsum]
  refine ⟨?_, finsum_congr fun c => by rw [← mul_assoc]; exact congrArg _ (H _ h (isAdelicFamily_mulSingle_inv_mul hu _ _) hh).2⟩
  rw [← finsum_weight_mul_left_of_mem (w := fj V j) (W := fun c : GL (Fin k) K => kr [] Ψ ((Pi.mulSingle V c : Fam ka K k)⁻¹ * u))
    (fun y a ha => ⟨by simpa using fj_biinvariant ha (one_mem _), by simpa using fj_biinvariant (one_mem _) ha⟩) (fun c a ha => ?_) _ (inv_mem (hh V).1)]
  · refine finsum_congr fun c => congrArg _ (Eq.trans (congrArg Ψ ?_) (H _ (update h V 1) (isAdelicFamily_mulSingle_inv_mul hu _ _) fun W => ?_).1)
    · funext W
      by_cases e : W = V
      · subst e; simp [mul_assoc]
      · simp [e]
    · rw [update_apply]; split_ifs; exacts [cong_one _ _, hh W]
  · rw [Pi.mulSingle_mul, _root_.mul_inv_rev, mul_assoc]
    exact (H _ _ (isAdelicFamily_mulSingle_inv_mul hu _ _) (kn_inv (kn_mulSingle hV ha))).1

theorem finiteSupportInDegree_kernel (hf : {c : GL (Fin k) K ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite) (H : HasFiniteSupportInDegree N d Ψ) : HasFiniteSupportInDegree N (V.deg * j + d) (kr [(V, j)] Ψ) := by
  obtain ⟨R, H⟩ := H
  refine ⟨Finset.image₂ (fun c t => Pi.mulSingle V c.out * t) hf.toFinset R, fun u hu h => ?_⟩
  obtain ⟨c, a, b⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero h
  obtain ⟨e, t, ht, e'⟩ := H _ (isAdelicFamily_mulSingle_inv_mul hu _ _) b
  exact ⟨by simpa using isDeg_mul (isDeg_mulSingle_of_fj_ne_zero a) e, _, Finset.mem_image₂_of_mem (hf.mem_toFinset.2 a) ht, by rwa [_root_.mul_inv_rev, mul_assoc]⟩

theorem leftRightHeckeAgree_kernel {gen K0 om ψ} (hE : TwoPlaceOperatorRelation) (F : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (H : IsBiinvariant₂ N Ψ) (S : LeftRightHeckeAgree N Ψ) (hV : N V = 0) (hj : j ≠ 0) : LeftRightHeckeAgree N (kr [(V, j)] Ψ) := by
  intro W i u hi hW hu
  have e0 : kr [(W, i)] (kr [(V, j)] Ψ) u = kr [(W, i)] (hk V (-j) Ψ) u := by
    rw [kr_cons_eq_finsum, kr_cons_eq_finsum]
    exact finsum_congr fun c => congrArg _ (S V j _ hj hV (isAdelicFamily_mulSingle_inv_mul hu _ _))
  have e1 : kr [(W, i)] (hk V (-j) Ψ) u = hk V (-j) (kr [(W, i)] Ψ) u := by
    simp only [kr, hk, one_mul, mul_assoc]
    exact finsum_mul_finsum_mul_comm _ _ _ (finite_cosets_fj_ne_zero hE F k _ _) (finite_cosets_fj_ne_zero hE F k _ _)
  have e2 : ∀ V W i j, i ≠ 0 → N W = 0 → hk V j (kr [(W, i)] Ψ) u = hk V j (hk W (-i) fun g => if IsAdelicFamily g then Ψ g else 0) u := fun V W i j hi hW =>
    hk_congr_on_fj_support fun c _ => (S W i _ hi hW (ad_mul hu (ad_single _ _))).trans (hk_congr_on_fj_support fun c _ => (if_pos (ad_mul (ad_mul hu (ad_single _ _)) (ad_single _ _))).symm)
  rw [e0, e1, e2 _ _ _ _ hi hW, e2 _ _ _ _ hj hV, (hE ka K Om gen K0 om ψ k F V W (-j) (-i) _ fun g h h1 h2 => ?_).2.1 (by omega) (by omega)]
  simp only [ad_mul_iff (isAdelicFamily_of_mem_level h2)]
  split_ifs with e
  · refine (H g h e fun U => ?_).2
    by_cases a : U = V
    · subst a; rw [hV]; exact h2 U
    by_cases b : U = W
    · subst b; rw [hW]; exact h2 U
    rw [h1 U a b]; exact cong_one _ _
  · rfl

theorem leftRightHeckeAgree_of_support (H : IsBiinvariant₂ N Ψ) (h : ∀ u V, IsAdelicFamily u → Ψ u ≠ 0 → N V = 0 → u V ∈ Kx k V) : LeftRightHeckeAgree N Ψ := by
  intro V j u hj hV hu
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (Kx k V) (u V)⁻¹
  rw [kr_cons_eq_finsum, hk, finsum_eq_single _ (u V : GL (Fin k) K ⧸ Kx k V) fun c e => by_contra fun z => e ?_,
    finsum_eq_single _ (((u V)⁻¹ : GL (Fin k) K) : GL (Fin k) K ⧸ Kx k V) fun c e => by_contra fun z => e ?_, ha, hb]
  · rw [Pi.mulSingle_mul, Pi.mulSingle_mul, _root_.mul_inv_rev, mul_assoc, ← mul_assoc u, kr,
      (H _ _ (isAdelicFamily_mulSingle_inv_mul hu _ _) (kn_inv (kn_mulSingle hV a.2))).1, (H _ _ (ad_mul hu (ad_single _ _)) (kn_mulSingle hV b.2)).2,
      ← one_mul (u V * _), ← one_mul (_⁻¹ * b.1), ← mul_assoc, ← mul_assoc, fj_biinvariant (one_mem _) a.2, fj_biinvariant (one_mem _) b.2, fj_neg_inv hj]
    congr 2
    funext W
    by_cases e : W = V
    · subst e; simp
    · simp [e]
  · rw [← c.out_eq', eq_comm, QuotientGroup.eq]
    simpa using h _ V (ad_mul hu (ad_single _ _)) (right_ne_zero_of_mul z) hV
  · rw [← c.out_eq', QuotientGroup.eq]
    simpa using h _ V (isAdelicFamily_mulSingle_inv_mul hu _ _) (right_ne_zero_of_mul z) hV
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
