import Gln.Functoriality.Statements.Statements.LanglandsQuotients.ParameterUniqueness
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.CapelliOperators
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
def Adm (W V : Submodule ℂ (Fa K n)) (j : GLFin n 𝕜 →* GK K n) (P' : Submodule ℂ (GLFunction n 𝕜)) (T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n) : Prop :=
  ∀ f ∈ P', T f ∈ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k f) - rt (j k) (T f) ∈ W) ∧ ∀ X, T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T f) ∈ W
def SupOfImages (W V : Submodule ℂ (Fa K n)) (j : GLFin n 𝕜 →* GK K n) (P' : Submodule ℂ (GLFunction n 𝕜)) : Submodule ℂ (Fa K n) :=
  W ⊔ ⨆ T : {T // Adm W V j P' T}, P'.map T.1
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n} {P' : Submodule ℂ (GLFunction n 𝕜)}
theorem le_supOfImages : W ≤ SupOfImages W V j P' := le_sup_left
theorem map_le_supOfImages {T} (h : Adm W V j P' T) : P'.map T ≤ SupOfImages W V j P' :=
  le_sup_of_le_right (le_iSup (fun T : {T // Adm W V j P' T} => P'.map T.1) ⟨T, h⟩)
theorem apply_mem_supOfImages {T} (h : Adm W V j P' T) {f} (hf : f ∈ P') : T f ∈ SupOfImages W V j P' := map_le_supOfImages h ⟨f, hf, rfl⟩
theorem Vp_le_of_le (hWV : W ≤ V) : SupOfImages W V j P' ≤ V :=
  sup_le hWV (iSup_le fun T => by rintro _ ⟨f, hf, rfl⟩; exact (T.2 f hf).1)
theorem keep (hWV : W ≤ V) (D : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, D (a + b) = D a + D b)
    (sm : ∀ (c : ℂ), ∀ a ∈ V, D (c • a) = c • D a) (mw : ∀ a ∈ W, D a ∈ W)
    (hT : ∀ T, Adm W V j P' T → ∀ f ∈ P', D (T f) ∈ SupOfImages W V j P') : ∀ a ∈ SupOfImages W V j P', D a ∈ SupOfImages W V j P' := by
  let S : Submodule ℂ (Fa K n) :=
    { carrier := {a | a ∈ V ∧ D a ∈ SupOfImages W V j P'}
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, by rw [ad a ha.1 b hb.1]; exact Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨V.zero_mem, by
        have := sm 0 0 V.zero_mem
        rw [zero_smul, zero_smul] at this
        rw [this]; exact Submodule.zero_mem _⟩
      smul_mem' := fun c a ha => ⟨V.smul_mem c ha.1, by rw [sm c a ha.1]; exact Submodule.smul_mem _ c ha.2⟩ }
  have : SupOfImages W V j P' ≤ S := sup_le (fun a ha => ⟨hWV ha, le_supOfImages (mw a ha)⟩)
    (iSup_le fun T => by rintro _ ⟨f, hf, rfl⟩; exact ⟨(T.2 f hf).1, hT T.1 T.2 f hf⟩)
  exact fun a ha => (this ha).2
theorem ext_op (D : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, D (a + b) = D a + D b)
    (sm : ∀ (c : ℂ), ∀ a ∈ V, D (c • a) = c • D a) : ∃ L : Fa K n →ₗ[ℂ] Fa K n, ∀ a ∈ V, L a = D a := by
  let f : V →ₗ[ℂ] Fa K n :=
    { toFun := fun a => D a.1
      map_add' := fun a b => ad a.1 a.2 b.1 b.2
      map_smul' := fun c a => sm c a.1 a.2 }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  exact ⟨L, fun a ha => congrArg (fun F : V →ₗ[ℂ] Fa K n => F ⟨a, ha⟩) hL⟩
theorem keep_other (hWV : W ≤ V) (hVK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ V, rt (j k) a ∈ V) (hVL : ∀ X, ∀ a ∈ V, lieDerivativeAlong j X a ∈ V)
    (D : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, D (a + b) = D a + D b)
    (sm : ∀ (c : ℂ), ∀ a ∈ V, D (c • a) = c • D a) (mv : ∀ a ∈ V, D a ∈ V) (mw : ∀ a ∈ W, D a ∈ W)
    (cK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ V, D (rt (j k) a) = rt (j k) (D a))
    (cL : ∀ X, ∀ a ∈ V, D (lieDerivativeAlong j X a) = lieDerivativeAlong j X (D a)) : ∀ a ∈ SupOfImages W V j P', D a ∈ SupOfImages W V j P' := by
  obtain ⟨L, hL⟩ := ext_op D ad sm
  refine keep hWV D ad sm mw fun T hT f hf => ?_
  have h2 : Adm W V j P' (L ∘ₗ T) := fun f hf => by
    obtain ⟨h1, h2, h3⟩ := hT f hf
    refine ⟨?_, fun k hk => ?_, fun X => ?_⟩
    · rw [LinearMap.comp_apply, hL _ h1]; exact mv _ h1
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hL _ h1, ← cK k hk _ h1, ← hL _ (hVK k hk _ h1), ← map_sub,
        hL _ (hWV (h2 k hk))]
      exact mw _ (h2 k hk)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hL _ h1, ← cL X _ h1, ← hL _ (hVL X _ h1), ← map_sub,
        hL _ (hWV (h3 X))]
      exact mw _ (h3 X)
  have := apply_mem_supOfImages h2 hf
  rwa [LinearMap.comp_apply, hL _ (hT f hf).1] at this
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable (W V : Submodule ℂ (Fa K n)) (j : GLFin n 𝕜 →* GK K n)
def GoodM (M : Submodule ℂ (Fa K n)) : Prop := M ≤ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ M, rt (j k) a ∈ M ⊔ W) ∧
  ∀ X, ∀ a ∈ M, lieDerivativeAlong j X a ∈ M ⊔ W
def IsLocallyStableBetween (B : Submodule ℂ (Fa K n)) : Prop := B ≤ V ∧ W ≤ B ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ B, rt (j k) a ∈ B) ∧
  ∀ X, ∀ a ∈ B, lieDerivativeAlong j X a ∈ B
variable {W V j}
theorem rt_map_add {H : Type} [Group H] (h : H) (a b : H → ℂ) : rt h (a + b) = rt h a + rt h b := rfl
theorem rt_map_sub {H : Type} [Group H] (h : H) (a b : H → ℂ) : rt h (a - b) = rt h a - rt h b := rfl
theorem sub_of_add (O : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, O (a + b) = O a + O b) :
    ∀ a ∈ V, ∀ b ∈ V, O (a - b) = O a - O b := fun a ha b hb => by
  have := ad (a - b) (V.sub_mem ha hb) b hb
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]
theorem stab_sup (hL : ∀ X, ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b) {B M : Submodule ℂ (Fa K n)}
    (hB : IsLocallyStableBetween W V j B) (hM : GoodM W V j M) : IsLocallyStableBetween W V j (B ⊔ M) := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  obtain ⟨m1, m2, m3⟩ := hM
  have s : M ⊔ W ≤ B ⊔ M := sup_le le_sup_right (b2.trans le_sup_left)
  refine ⟨sup_le b1 m1, b2.trans le_sup_left, fun k hk a ha => ?_, fun X a ha => ?_⟩
  · obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    rw [rt_map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (b3 k hk b hb)) (s (m2 k hk c hc))
  · obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    rw [hL X b (b1 hb) c (m1 hc)]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (b4 X b hb)) (s (m3 X c hc))
def Fil (W : Submodule ℂ (Fa K n)) {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) : ℕ → Submodule ℂ (Fa K n)
  | 0 => W
  | i + 1 => Fil W F i ⊔ (if h : i < m then F ⟨i, h⟩ else ⊥)
theorem fil_succ {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) (i : ℕ) :
    Fil W F (i + 1) = Fil W F i ⊔ (if h : i < m then F ⟨i, h⟩ else ⊥) := rfl
theorem fil_mono {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) : Monotone (Fil W F) :=
  monotone_nat_of_le_succ fun i => le_sup_left
theorem le_fil {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) (l : Fin m) : F l ≤ Fil W F m := by
  refine le_trans ?_ (fil_mono F (Nat.succ_le_of_lt l.2))
  rw [fil_succ, dif_pos l.2]
  exact le_sup_right
theorem stab_fil (hL : ∀ X, ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b) (hW : IsLocallyStableBetween W V j W)
    {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) (hF : ∀ l, GoodM W V j (F l)) : ∀ i, IsLocallyStableBetween W V j (Fil W F i)
  | 0 => hW
  | i + 1 => by
    rw [fil_succ]
    split_ifs with h
    · exact stab_sup hL (stab_fil hL hW F hF i) (hF _)
    · rw [sup_bot_eq]; exact stab_fil hL hW F hF i
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n}
theorem lift (B : Submodule ℂ (Fa K n)) (P P' : Submodule ℂ (GLFunction n 𝕜)) (T₀ T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n)
    (h : ∀ f ∈ P, ∃ f' ∈ P', T₀ f - T f' ∈ B) :
    ∃ A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜, ∀ f ∈ P, A f ∈ P' ∧ T₀ f - T (A f) ∈ B := by
  let Φ : P' →ₗ[ℂ] Fa K n ⧸ B := B.mkQ ∘ₗ T ∘ₗ P'.subtype
  let Ψ : P →ₗ[ℂ] Fa K n ⧸ B := B.mkQ ∘ₗ T₀ ∘ₗ P.subtype
  have hΨ : ∀ x, Ψ x ∈ LinearMap.range Φ := fun x => by
    obtain ⟨f', hf', e⟩ := h x.1 x.2
    refine ⟨⟨f', hf'⟩, ?_⟩
    show B.mkQ (T f') = B.mkQ (T₀ x.1)
    exact ((Submodule.Quotient.eq B).2 e).symm
  obtain ⟨g, hg⟩ := Module.projective_lifting_property Φ.rangeRestrict (Ψ.codRestrict _ hΨ)
    (LinearMap.surjective_rangeRestrict Φ)
  obtain ⟨A, hA⟩ := LinearMap.exists_extend (P'.subtype ∘ₗ g)
  refine ⟨A, fun f hf => ?_⟩
  have e1 : A f = (g ⟨f, hf⟩).1 := LinearMap.congr_fun hA ⟨f, hf⟩
  have e2 := congrArg Subtype.val (LinearMap.congr_fun hg ⟨f, hf⟩)
  change B.mkQ (T (g ⟨f, hf⟩).1) = B.mkQ (T₀ f) at e2
  refine ⟨e1 ▸ (g ⟨f, hf⟩).2, ?_⟩
  rw [e1]
  exact (Submodule.Quotient.eq B).1 e2.symm
theorem step (B : Submodule ℂ (Fa K n)) (P P' : Submodule ℂ (GLFunction n 𝕜)) (T₀ T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n)
    (A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜) (O : Fa K n → Fa K n) (o : GLFunction n 𝕜 → GLFunction n 𝕜)
    (Osub : ∀ a ∈ V, ∀ b ∈ V, O (a - b) = O a - O b) (OB : ∀ a ∈ B, O a ∈ B) (hWB : W ≤ B)
    (oP : ∀ f ∈ P, o f ∈ P) (oP' : ∀ f ∈ P', o f ∈ P')
    (h0 : ∀ f ∈ P, T₀ f ∈ V ∧ T₀ (o f) - O (T₀ f) ∈ W) (h1 : ∀ f ∈ P', T f ∈ V ∧ T (o f) - O (T f) ∈ W)
    (hA : ∀ f ∈ P, A f ∈ P' ∧ T₀ f - T (A f) ∈ B) : ∀ f ∈ P, A (o f) - o (A f) ∈ P' ∧ T (A (o f) - o (A f)) ∈ B := by
  intro f hf
  obtain ⟨a1, a2⟩ := hA f hf
  obtain ⟨b1, b2⟩ := hA (o f) (oP f hf)
  refine ⟨P'.sub_mem b1 (oP' _ a1), ?_⟩
  have e : T (A (o f) - o (A f)) = (T₀ (o f) - O (T₀ f)) - (T₀ (o f) - T (A (o f))) + O (T₀ f - T (A f)) -
      (T (o (A f)) - O (T (A f))) := by
    rw [map_sub, Osub _ (h0 f hf).1 _ (h1 _ a1).1]; abel
  rw [e]
  exact B.sub_mem (B.add_mem (B.sub_mem (hWB (h0 f hf).2) b2) (OB _ a2)) (hWB (h1 _ a1).2)
theorem exists_map_to_quotient_of_sum_of_images (B : Submodule ℂ (Fa K n)) (hB : IsLocallyStableBetween W V j B)
    (hL : ∀ X, ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b)
    (P P' : Submodule ℂ (GLFunction n 𝕜)) (hP : IsGK P) (hP' : IsGK P') (T₀ : GLFunction n 𝕜 →ₗ[ℂ] Fa K n)
    (h0 : ∀ f ∈ P, T₀ f ∈ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T₀ (rt k f) - rt (j k) (T₀ f) ∈ W) ∧
      ∀ X, T₀ (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T₀ f) ∈ W)
    (T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n) (hT : Adm W V j P' T) (hin : ∀ f ∈ P, T₀ f ∈ B ⊔ P'.map T)
    (hout : ∃ f ∈ P, T₀ f ∉ B) : ∃ N < P', IsGK N ∧ HasNonzeroMapToQuotient N P' P := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have h' : ∀ f ∈ P, ∃ f' ∈ P', T₀ f - T f' ∈ B := fun f hf => by
    obtain ⟨b, hb, c, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1 (hin f hf)
    refine ⟨f', hf', ?_⟩
    rw [← e, add_sub_cancel_right]; exact hb
  obtain ⟨A, hA⟩ := lift B P P' T₀ T h'
  let N : Submodule ℂ (GLFunction n 𝕜) := P' ⊓ B.comap T
  have key : (∀ f ∈ P, A f ∈ N) → False := fun h => by
    obtain ⟨f, hf, hn⟩ := hout
    refine hn ?_
    have := B.add_mem (hA f hf).2 (Submodule.mem_inf.1 (h f hf)).2
    rwa [sub_add_cancel] at this
  refine ⟨N, lt_of_le_of_ne inf_le_left fun e => key fun f hf => e ▸ (hA f hf).1, fun f hf => ?_, ?_⟩
  · obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
    obtain ⟨s1, s2, s3, s4⟩ := hP' f hf1
    refine ⟨s1, s2, fun k hk => Submodule.mem_inf.2 ⟨s3 k hk, ?_⟩, fun X => Submodule.mem_inf.2 ⟨s4 X, ?_⟩⟩
    · show T (rt k f) ∈ B
      have := B.add_mem (b2 ((hT f hf1).2.1 k hk)) (b3 k hk _ hf2)
      rwa [sub_add_cancel] at this
    · show T (lieDerivativeAlong (.id _) X f) ∈ B
      have := B.add_mem (b2 ((hT f hf1).2.2 X)) (b4 X _ hf2)
      rwa [sub_add_cancel] at this
  · refine ⟨A, ?_, fun f hf => ⟨(hA f hf).1, fun k hk => ?_, fun X => ?_⟩⟩
    · by_contra c
      exact key fun f hf => not_not.1 fun q => c ⟨f, hf, q⟩
    · have := step B P P' T₀ T A (rt (j k)) (rt k) (fun a _ b _ => rt_map_sub _ a b) (b3 k hk) b2
        (fun f hf => (hP f hf).2.2.1 k hk) (fun f hf => (hP' f hf).2.2.1 k hk)
        (fun f hf => ⟨(h0 f hf).1, (h0 f hf).2.1 k hk⟩) (fun f hf => ⟨(hT f hf).1, (hT f hf).2.1 k hk⟩) hA f hf
      exact Submodule.mem_inf.2 this
    · have := step B P P' T₀ T A (lieDerivativeAlong j X) (lieDerivativeAlong (.id _) X) (sub_of_add _ (hL X)) (b4 X) b2
        (fun f hf => (hP f hf).2.2.2 X) (fun f hf => (hP' f hf).2.2.2 X)
        (fun f hf => ⟨(h0 f hf).1, (h0 f hf).2.2 X⟩) (fun f hf => ⟨(hT f hf).1, (hT f hf).2.2 X⟩) hA f hf
      exact Submodule.mem_inf.2 this
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n}
theorem good_map {P' : Submodule ℂ (GLFunction n 𝕜)} (hP' : IsGK P') {T} (hT : Adm W V j P' T) : GoodM W V j (P'.map T) := by
  refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact (hT f hf).1, fun k hk => ?_, fun X => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    have m1 : T (rt k f) ∈ P'.map T := ⟨rt k f, (hP' f hf).2.2.1 k hk, rfl⟩
    have m2 : T (rt k f) - rt (j k) (T f) ∈ P'.map T ⊔ W := Submodule.mem_sup_right ((hT f hf).2.1 k hk)
    have := Submodule.sub_mem _ (Submodule.mem_sup_left m1 : T (rt k f) ∈ P'.map T ⊔ W) m2
    rwa [sub_sub_cancel] at this
  · rintro _ ⟨f, hf, rfl⟩
    have m1 : T (lieDerivativeAlong (.id _) X f) ∈ P'.map T := ⟨_, (hP' f hf).2.2.2 X, rfl⟩
    have m2 : T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T f) ∈ P'.map T ⊔ W := Submodule.mem_sup_right ((hT f hf).2.2 X)
    have := Submodule.sub_mem _ (Submodule.mem_sup_left m1 : T (lieDerivativeAlong (.id _) X f) ∈ P'.map T ⊔ W) m2
    rwa [sub_sub_cancel] at this
theorem good_W (hW : IsLocallyStableBetween W V j W) : GoodM W V j W :=
  ⟨hW.1, fun k hk a ha => Submodule.mem_sup_left (hW.2.2.1 k hk a ha), fun X a ha => Submodule.mem_sup_left (hW.2.2.2 X a ha)⟩
theorem final (hW : IsLocallyStableBetween W V j W) (hL : ∀ X, ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b)
    (P P' : Submodule ℂ (GLFunction n 𝕜)) (hP : IsGK P) (hP' : IsGK P') (T₀ : GLFunction n 𝕜 →ₗ[ℂ] Fa K n)
    (h0 : ∀ f ∈ P, T₀ f ∈ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T₀ (rt k f) - rt (j k) (T₀ f) ∈ W) ∧
      ∀ X, T₀ (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T₀ f) ∈ W) (hne : ∃ f ∈ P, T₀ f ∉ W)
    {m : ℕ} (F : Fin m → Submodule ℂ (Fa K n)) (hF : ∀ l, F l = W ∨ ∃ T, Adm W V j P' T ∧ F l = P'.map T)
    (hall : ∀ f ∈ P, T₀ f ∈ Fil W F m) : ∃ N < P', IsGK N ∧ HasNonzeroMapToQuotient N P' P := by
  have hG : ∀ l, GoodM W V j (F l) := fun l => by
    rcases hF l with e | ⟨T, hT, e⟩
    · rw [e]; exact good_W hW
    · rw [e]; exact good_map hP' hT
  have hS := stab_fil hL hW F hG
  have ex : ∃ i, ∀ f ∈ P, T₀ f ∈ Fil W F i := ⟨m, hall⟩
  have hspec := Nat.find_spec ex
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
    rw [e] at hspec
    obtain ⟨f, hf, hn⟩ := hne
    exact hn (hspec f hf)
  have hlt : ¬ ∀ f ∈ P, T₀ f ∈ Fil W F i := Nat.find_min ex (m := i) (by omega)
  rw [hi, fil_succ] at hspec
  by_cases h : i < m
  · rw [dif_pos h] at hspec
    rcases hF ⟨i, h⟩ with e | ⟨T, hT, e⟩
    · rw [e, sup_eq_left.2 (hS i).2.1] at hspec
      exact absurd hspec hlt
    · rw [e] at hspec
      refine exists_map_to_quotient_of_sum_of_images _ (hS i) hL P P' hP hP' T₀ h0 T hT hspec ?_
      by_contra c
      exact hlt fun f hf => not_not.1 fun q => c ⟨f, hf, q⟩
  · rw [dif_neg h, sup_bot_eq] at hspec
    exact absurd hspec hlt
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n}
theorem alg_main (hW : IsLocallyStableBetween W V j W) (hL : ∀ X, ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b)
    (P P' : Submodule ℂ (GLFunction n 𝕜)) (hP : IsGK P) (hP' : IsGK P') (hG : IsFinitelyGeneratedGK P) (T₀ : GLFunction n 𝕜 →ₗ[ℂ] Fa K n)
    (h0 : ∀ f ∈ P, T₀ f ∈ V ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T₀ (rt k f) - rt (j k) (T₀ f) ∈ W) ∧
      ∀ X, T₀ (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (T₀ f) ∈ W) (hne : ∃ f ∈ P, T₀ f ∉ W)
    (hV : V ≤ SupOfImages W V j P') : ∃ N < P', IsGK N ∧ HasNonzeroMapToQuotient N P' P := by
  obtain ⟨U, hUP, hfd, hUK, hgen⟩ := hG
  let G : Option {T // Adm W V j P' T} → Submodule ℂ (Fa K n) := fun o => o.elim W fun T => P'.map T.1
  have hVp : SupOfImages W V j P' = ⨆ o, G o := (iSup_option G).symm
  have hfg : (U.map T₀).FG := ((Submodule.fg_iff_finiteDimensional U).2 hfd).map T₀
  have hle : U.map T₀ ≤ ⨆ o, G o := by
    rintro _ ⟨f, hf, rfl⟩
    rw [← hVp]; exact hV (h0 f (hUP hf)).1
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((Submodule.fg_iff_compact _).1 hfg) G hle
  let F : Fin s.toList.length → Submodule ℂ (Fa K n) := fun l => G (s.toList.get l)
  have hF : ∀ l, F l = W ∨ ∃ T, Adm W V j P' T ∧ F l = P'.map T := fun l => by
    show G (s.toList.get l) = W ∨ ∃ T, Adm W V j P' T ∧ G (s.toList.get l) = P'.map T
    cases s.toList.get l with
    | none => exact Or.inl rfl
    | some T => exact Or.inr ⟨T.1, T.2, rfl⟩
  have hsF : (⨆ o ∈ s, G o) ≤ Fil W F s.toList.length := iSup₂_le fun o ho => by
    obtain ⟨l, hl⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 ho)
    rw [← hl]; exact le_fil F l
  have hGd : ∀ l, GoodM W V j (F l) := fun l => by
    rcases hF l with e | ⟨T, hT, e⟩
    · rw [e]; exact good_W hW
    · rw [e]; exact good_map hP' hT
  obtain ⟨s1, s2, s3, s4⟩ := stab_fil hL hW F hGd s.toList.length
  let Q : Submodule ℂ (GLFunction n 𝕜) := P ⊓ (Fil W F s.toList.length).comap T₀
  have hQ : IsGK Q := fun f hf => by
    obtain ⟨hf1, hf2⟩ := Submodule.mem_inf.1 hf
    obtain ⟨t1, t2, t3, t4⟩ := hP f hf1
    refine ⟨t1, t2, fun k hk => Submodule.mem_inf.2 ⟨t3 k hk, ?_⟩, fun X => Submodule.mem_inf.2 ⟨t4 X, ?_⟩⟩
    · rw [Submodule.mem_comap]
      have := Submodule.add_mem _ (s2 ((h0 f hf1).2.1 k hk)) (s3 k hk _ hf2)
      rwa [sub_add_cancel] at this
    · rw [Submodule.mem_comap]
      have := Submodule.add_mem _ (s2 ((h0 f hf1).2.2 X)) (s4 X _ hf2)
      rwa [sub_add_cancel] at this
  have hUQ : U ≤ Q := fun f hf => Submodule.mem_inf.2 ⟨hUP hf, hsF (hs ⟨f, hf, rfl⟩)⟩
  have hQP := hgen Q inf_le_left hQ hUQ
  refine final hW hL P P' hP hP' T₀ h0 hne F hF fun f hf => ?_
  rw [← hQP] at hf
  exact (Submodule.mem_inf.1 hf).2
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open RankinSelbergTheory (Sm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
def Rel (j : GLFin n 𝕜 →* GK K n) (j' : GLFin n 𝕜' →* GK K n) : Prop := (∀ Y, ∃ X, ∀ t, j' (matrixExpGL Y t) = j (matrixExpGL X t)) ∨
  ((∀ X Y, ∀ φ : Fa K n, Sm φ → lieDerivativeAlong j X (lieDerivativeAlong j' Y φ) = lieDerivativeAlong j' Y (lieDerivativeAlong j X φ)) ∧ ∀ a b, j a * j' b = j' b * j a)
structure PlaceDerivativeProperties (j : GLFin n 𝕜 →* GK K n) : Prop where
  gd : AutomorphicRepComparison.CapelliOperators.Good j
  kk : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ κ ∈ ArchimedeanMaximalCompactGL K n, j k = ((κ, 1) : GK K n)
  dec : ∀ κ ∈ ArchimedeanMaximalCompactGL K n, ∃ x ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∃ κ' ∈ ArchimedeanMaximalCompactGL K n, ((κ, 1) : GK K n) = j x * ((κ', 1) : GK K n) ∧
    ∀ y, ((κ', 1) : GK K n) * j y = j y * ((κ', 1) : GK K n)
  rel : AtI fun _ _ j' => Rel j j'
variable {W V : Submodule ℂ (Fa K n)} {P' : Submodule ℂ (GLFunction n 𝕜)}
theorem lie_ad {j' : GLFin n 𝕜' →* GK K n} (g : AutomorphicRepComparison.CapelliOperators.Good j') (hF : ∀ φ ∈ V, Fin' φ) (Y) :
    ∀ a ∈ V, ∀ b ∈ V, lieDerivativeAlong j' Y (a + b) = lieDerivativeAlong j' Y a + lieDerivativeAlong j' Y b := fun a ha b hb =>
  funext fun x => deriv_fun_add (g.dif a (hF a ha).sm Y x) (g.dif b (hF b hb).sm Y x)
theorem lieD_smul_of_mem {j' : GLFin n 𝕜' →* GK K n} (g : AutomorphicRepComparison.CapelliOperators.Good j') (hF : ∀ φ ∈ V, Fin' φ) (Y) :
    ∀ (c : ℂ), ∀ a ∈ V, lieDerivativeAlong j' Y (c • a) = c • lieDerivativeAlong j' Y a := fun c a ha =>
  funext fun x => deriv_const_mul c (g.dif a (hF a ha).sm Y x)
section
variable {j : GLFin n 𝕜 →* GK K n} (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P')
include pk hI hF hP'
theorem rt_compact_mem_supOfImages {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : ∀ a ∈ SupOfImages W V j P', rt (j k) a ∈ SupOfImages W V j P' := by
  obtain ⟨κ, hκ, e⟩ := pk.kk k hk
  refine keep hI.2.2.1.le _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun a ha => e ▸ (hI.1 a ha).2.1 κ hκ)
    fun T hT f hf => ?_
  have := Submodule.sub_mem _ (apply_mem_supOfImages hT ((hP' f hf).2.2.1 k hk)) (le_supOfImages ((hT f hf).2.1 k hk))
  rwa [sub_sub_cancel] at this
theorem same_lie (X) : ∀ a ∈ SupOfImages W V j P', lieDerivativeAlong j X a ∈ SupOfImages W V j P' := by
  refine keep hI.2.2.1.le _ (lie_ad pk.gd hF X) (lieD_smul_of_mem pk.gd hF X) (fun a ha => pk.gd.lieDerivativeStable W hI.1 X a ha)
    fun T hT f hf => ?_
  have := Submodule.sub_mem _ (apply_mem_supOfImages hT ((hP' f hf).2.2.2 X)) (le_supOfImages ((hT f hf).2.2 X))
  rwa [sub_sub_cancel] at this
theorem vK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ V, rt (j k) a ∈ V := fun k hk a ha => by
  obtain ⟨κ, hκ, e⟩ := pk.kk k hk
  rw [e]; exact (hI.2.1 a ha).2.1 κ hκ
theorem rt_mem_supOfImages_of_commute (h : GK K n) (hc : ∀ y, h * j y = j y * h) (hV : ∀ a ∈ V, rt h a ∈ V) (hW : ∀ a ∈ W, rt h a ∈ W) :
    ∀ a ∈ SupOfImages W V j P', rt h a ∈ SupOfImages W V j P' :=
  keep_other hI.2.2.1.le (vK pk hI hF hP') (fun X a ha => pk.gd.lieDerivativeStable V hI.2.1 X a ha) (rt h) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) hV hW
    (fun k hk a ha => funext fun g => by
      show a (g * h * j k) = a (g * j k * h)
      rw [mul_assoc, mul_assoc, hc])
    fun X a ha => funext fun g => by
      show deriv (fun t : ℝ => a (g * h * j (matrixExpGL X t))) 0 = deriv (fun t : ℝ => a (g * j (matrixExpGL X t) * h)) 0
      simp only [mul_assoc, hc]
theorem other_lie {j' : GLFin n 𝕜' →* GK K n} (g : AutomorphicRepComparison.CapelliOperators.Good j') (r : Rel j j') (Y) :
    ∀ a ∈ SupOfImages W V j P', lieDerivativeAlong j' Y a ∈ SupOfImages W V j P' := by
  rcases r with s | ⟨cl, cg⟩
  · obtain ⟨X, hX⟩ := s Y
    intro a ha
    have e : lieDerivativeAlong j' Y a = lieDerivativeAlong j X a := funext fun x => by
      show deriv (fun t : ℝ => a (x * j' (matrixExpGL Y t))) 0 = deriv (fun t : ℝ => a (x * j (matrixExpGL X t))) 0
      simp only [hX]
    rw [e]; exact same_lie pk hI hF hP' X a ha
  · refine keep_other hI.2.2.1.le (vK pk hI hF hP') (fun X a ha => pk.gd.lieDerivativeStable V hI.2.1 X a ha) (lieDerivativeAlong j' Y)
      (lie_ad g hF Y) (lieD_smul_of_mem g hF Y) (fun a ha => g.lieDerivativeStable V hI.2.1 Y a ha) (fun a ha => g.lieDerivativeStable W hI.1 Y a ha)
      (fun k hk a ha => funext fun x => ?_) fun X a ha => (cl X Y a (hF a ha).sm).symm
    show deriv (fun t : ℝ => a (x * j' (matrixExpGL Y t) * j k)) 0 = deriv (fun t : ℝ => a (x * j k * j' (matrixExpGL Y t))) 0
    simp only [mul_assoc, cg]
end
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {W V : Submodule ℂ (Fa K n)} {P' : Submodule ℂ (GLFunction n 𝕜)} {j : GLFin n 𝕜 →* GK K n}
theorem stb_Vp_of_irrS (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P') : IsAdelicLieCompactSubmodule (SupOfImages W V j P') := fun φ hφ => by
  refine ⟨⟨fun w => ?_, fun w => ⟨?_, ?_⟩⟩, fun κ hκ => ?_, fun h => ?_⟩
  · exact fun X => other_lie pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_R w) (pk.rel.1 w) X φ hφ
  · exact fun X => other_lie pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_C w) (pk.rel.2 w).1 X φ hφ
  · exact fun X => other_lie pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_D w) (pk.rel.2 w).2 X φ hφ
  · obtain ⟨x, hx, κ', hκ', e, hc⟩ := pk.dec κ hκ
    rw [e, AutomorphicRepComparison.CapelliOperators.rightTranslate_mul₇]
    exact rt_compact_mem_supOfImages pk hI hF hP' hx _ (rt_mem_supOfImages_of_commute pk hI hF hP' _ hc (fun a ha => (hI.2.1 a ha).2.1 κ' hκ')
      (fun a ha => (hI.1 a ha).2.1 κ' hκ') φ hφ)
  · refine rt_mem_supOfImages_of_commute pk hI hF hP' _ (fun y => Prod.ext (by simp) (by simp [pk.gd.ctr y]))
      (fun a ha => (hI.2.1 a ha).2.2 h) (fun a ha => (hI.1 a ha).2.2 h) φ hφ
theorem supOfImages_eq (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P') (hR : SubquotientReceivesModule W V j P') :
    SupOfImages W V j P' = V := by
  obtain ⟨T, ⟨f, hf, hn⟩, hT⟩ := hR
  rcases hI.2.2.2 _ (stb_Vp_of_irrS pk hI hF hP') le_supOfImages (Vp_le_of_le hI.2.2.1.le) with e | e
  · exact absurd (e ▸ apply_mem_supOfImages (T := T) hT hf) hn
  · exact e
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
open AutomorphicRepComparison.CapelliOperators (Inc lieDeriv_eq_archimedeanDeriv archimedeanDeriv_comm_of_commute inc_R inc_C inc_D iC iD realPlace_inclusion_commute_of_ne cm_CC cm_RC)
open RankinSelbergTheory (Sm ArchimedeanMatrixAlgebra₂)
open RankinSelbergTheory.S1 (dX smooth_lieDerivative)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
theorem lie_comm {j : GLFin n 𝕜 →* GK K n} {j' : GLFin n 𝕜' →* GK K n} {ι ι'} (h : Inc j ι) (h' : Inc j' ι')
    (c : ∀ X Y, ι X * ι' Y = ι' Y * ι X) (X Y) (φ : Fa K n) (hs : Sm φ) :
    lieDerivativeAlong j X (lieDerivativeAlong j' Y φ) = lieDerivativeAlong j' Y (lieDerivativeAlong j X φ) := by
  rw [lieDeriv_eq_archimedeanDeriv h' hs, lieDeriv_eq_archimedeanDeriv h (smooth_lieDerivative hs _), lieDeriv_eq_archimedeanDeriv h hs, lieDeriv_eq_archimedeanDeriv h' (smooth_lieDerivative hs _)]
  exact archimedeanDeriv_comm_of_commute hs (c X Y)
theorem jR_comm_jR_of_ne {w w' : RP K} (e : w ≠ w') (a b : GLFin n ℝ) :
    jR (ι := Fin n) (K := K) w a * jR w' b = jR w' b * jR w a := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_
  · by_cases h : v = w
    · subst h; simp [jR, e]
    · by_cases h' : v = w'
      · subst h'; simp [jR, h]
      · simp [jR, h, h']
  · simp [jR]
  · simp [jR]
theorem jC_comm_jC_of_ne {w w' : CP K} (e : w ≠ w') (a b : GLFin n ℂ) :
    jC (ι := Fin n) (K := K) w a * jC w' b = jC w' b * jC w a := by
  refine Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_
  · simp [jC]
  · by_cases h : v = w
    · subst h; simp [jC, e]
    · by_cases h' : v = w'
      · subst h'; simp [jC, h]
      · simp [jC, h, h']
  · simp [jC]
theorem jR_comm_jC (w : RP K) (w' : CP K) (a : GLFin n ℝ) (b : GLFin n ℂ) :
    jR (ι := Fin n) (K := K) w a * jC w' b = jC w' b * jR w a :=
  Prod.ext (Prod.ext (by simp [jR, jC]) (by simp [jR, jC])) (by simp [jR, jC])
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
open AutomorphicRepComparison.CapelliOperators (inc_R inc_C inc_D realPlace_inclusion_commute_of_ne cm_CC cm_RC)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem placeDerivativeProperties_real (w : RP K) : PlaceDerivativeProperties (K := K) (jR (ι := Fin n) w) where
  gd := AutomorphicRepComparison.CapelliOperators.good_R w
  kk k hk := by
    refine ⟨(jR w k).1, Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => ?_, (Subgroup.mem_pi _).2 fun v _ => ?_⟩,
      Prod.ext rfl (by simp [jR])⟩
    · by_cases h : v = w
      · subst h; simpa [jR] using hk
      · simp [jR, h]
    · simp [jR]
  dec κ hκ := by
    have h1 := (Subgroup.mem_pi _).1 (Subgroup.mem_prod.1 hκ).1
    refine ⟨κ.1 w, h1 w (Set.mem_univ _), (Function.update κ.1 w 1, κ.2),
      Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => ?_, (Subgroup.mem_prod.1 hκ).2⟩,
      Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_, fun y => ?_⟩
    · by_cases e : v = w
      · subst e; simp
      · show Function.update κ.1 w 1 v ∈ _
        rw [Function.update_of_ne e]; exact h1 v (Set.mem_univ _)
    · by_cases e : v = w
      · subst e; simp [jR]
      · simp [jR, e]
    · simp [jR]
    · simp [jR]
    · refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) ?_
      · by_cases e : v = w
        · subst e; simp [jR]
        · simp [jR, e]
      · simp [jR]
      · simp [jR]
  rel := ⟨fun w' => by
      by_cases e : w' = w
      · subst e; exact Or.inl fun Y => ⟨Y, fun _ => rfl⟩
      · exact Or.inr ⟨lie_comm (inc_R w) (inc_R w') (fun X Y => realPlace_inclusion_commute_of_ne (Ne.symm e) X Y), jR_comm_jR_of_ne (Ne.symm e)⟩,
    fun w' => ⟨Or.inr ⟨lie_comm (inc_R w) (inc_C w') (fun X Y => cm_RC w w' X Y), jR_comm_jC w w'⟩,
      Or.inr ⟨lie_comm (inc_R w) (inc_D w') (fun X Y => cm_RC w w' X _), fun a b => jR_comm_jC w w' a (cj n b)⟩⟩⟩
theorem placeDerivativeProperties_complex (w : CP K) : PlaceDerivativeProperties (K := K) (jC (ι := Fin n) w) where
  gd := AutomorphicRepComparison.CapelliOperators.good_C w
  kk k hk := by
    refine ⟨(jC w k).1, Subgroup.mem_prod.2 ⟨(Subgroup.mem_pi _).2 fun v _ => ?_, (Subgroup.mem_pi _).2 fun v _ => ?_⟩,
      Prod.ext rfl (by simp [jC])⟩
    · simp [jC]
    · by_cases h : v = w
      · subst h; simpa [jC] using hk
      · simp [jC, h]
  dec κ hκ := by
    have h1 := (Subgroup.mem_pi _).1 (Subgroup.mem_prod.1 hκ).2
    refine ⟨κ.2 w, h1 w (Set.mem_univ _), (κ.1, Function.update κ.2 w 1),
      Subgroup.mem_prod.2 ⟨(Subgroup.mem_prod.1 hκ).1, (Subgroup.mem_pi _).2 fun v _ => ?_⟩,
      Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_, fun y => ?_⟩
    · by_cases e : v = w
      · subst e; simp
      · show Function.update κ.2 w 1 v ∈ _
        rw [Function.update_of_ne e]; exact h1 v (Set.mem_univ _)
    · simp [jC]
    · by_cases e : v = w
      · subst e; simp [jC]
      · simp [jC, e]
    · simp [jC]
    · refine Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_
      · simp [jC]
      · by_cases e : v = w
        · subst e; simp [jC]
        · simp [jC, e]
      · simp [jC]
  rel := ⟨fun w' => Or.inr ⟨lie_comm (inc_C w) (inc_R w') (fun X Y => (cm_RC w' w Y X).symm), fun a b => (jR_comm_jC w' w b a).symm⟩,
    fun w' => by
      by_cases e : w' = w
      · subst e
        refine ⟨Or.inl fun Y => ⟨Y, fun _ => rfl⟩, Or.inl fun Y => ⟨(RamanujanSelberg.CapelliAlongHomomorphism.cEx Y).choose, fun t => ?_⟩⟩
        rw [MonoidHom.comp_apply, (RamanujanSelberg.CapelliAlongHomomorphism.cEx Y).choose_spec t]
      · exact ⟨Or.inr ⟨lie_comm (inc_C w) (inc_C w') (fun X Y => cm_CC (Ne.symm e) X Y), jC_comm_jC_of_ne (Ne.symm e)⟩,
          Or.inr ⟨lie_comm (inc_C w) (inc_D w') (fun X Y => cm_CC (Ne.symm e) X _), fun a b => jC_comm_jC_of_ne (Ne.symm e) a (cj n b)⟩⟩⟩
end InducedModule.SumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule
namespace SumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient SubquotientReceivesModule AtI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem main_at {W V : Submodule ℂ (Fa K n)} (j : GLFin n 𝕜 →* GK K n) (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ)
    (P P' : Submodule ℂ (GLFunction n 𝕜)) (hP : IsGK P) (hP' : IsGK P') (hG : IsFinitelyGeneratedGK P) (hR : SubquotientReceivesModule W V j P)
    (hR' : SubquotientReceivesModule W V j P') : ∃ N < P', IsGK N ∧ HasNonzeroMapToQuotient N P' P := by
  have hV := supOfImages_eq pk hI hF hP' hR'
  obtain ⟨T₀, ⟨f, hf, hn⟩, h0⟩ := hR
  have hW : IsLocallyStableBetween W V j W := ⟨hI.2.2.1.le, le_rfl, fun k hk a ha => by
      obtain ⟨κ, hκ, e⟩ := pk.kk k hk
      rw [e]; exact (hI.1 a ha).2.1 κ hκ,
    fun X a ha => pk.gd.lieDerivativeStable W hI.1 X a ha⟩
  exact alg_main hW (lie_ad pk.gd hF) P P' hP hP' hG T₀ h0 ⟨f, hf, hn⟩ hV.ge
end SumOfImages
theorem quotientMapImplication_holds : QuotientMapImplication := fun _ _ K _ _ n W V hI hF =>
  ⟨fun w P P' hP hP' hG hR hR' => SumOfImages.main_at _ (SumOfImages.placeDerivativeProperties_real w) hI hF P P' hP hP' hG hR hR',
    fun w P P' hP hP' hG hR hR' => SumOfImages.main_at _ (SumOfImages.placeDerivativeProperties_complex w) hI hF P P' hP hP' hG hR hR'⟩
end InducedModule
end
end
