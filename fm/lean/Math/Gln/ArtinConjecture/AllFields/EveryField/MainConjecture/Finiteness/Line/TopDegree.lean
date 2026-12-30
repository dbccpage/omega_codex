import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Wild
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open Sh (TruncatedStageRing StageRingProduct fixedPrimes)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W O k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing O] [IsScal p O] [Algebra ℤ_[p] O]
  [Algebra (Witt p) O] [Field k] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {𝔅 : L.Base p} {𝔨 : GlobalChoices₂ 𝔅} (𝔬 : FieldChoices 𝔨 𝔫) {g : 𝕋 (OO W) F n →+* k}

theorem last_top (t : LValueAlgebra.Tight 𝔣 𝔫 g) : Last (.range fun a => (LValueAlgebra.hk (V := fixedPrimes F) 𝔣 𝔫 a, g (LValueAlgebra.tv a))) {b | Central 𝔫 b.1 ∧ LValueAlgebra.ActsByScalar₂ 𝔣 𝔫 g b.1 b.2}
    (𝔫.sop ⊥ (g.comp 𝔣.x) 𝔣.y.st) (Sh.top (n + 1) 𝔫.K) := (LValueAlgebra.same 𝔣 𝔫 g fun Y op => Last (X := Y) _ _ op _).mpr <|
  last_of (LValueAlgebra.ρ 𝔣 𝔫 g) (LValueAlgebra.fin 𝔣 𝔫 t.1 g) ((LValueAlgebra.same 𝔣 𝔫 g fun Y _ => ∃ b, ∀ i > b, Subsingleton (Y.X i)).mp (LValueAlgebra.above 𝔣 𝔫 t.1 _)) _ _ (fun a b => (LValueAlgebra.comm 𝔣 𝔫 a b).map _)
    ((t.2 _ le_rfl _).trans (by simp)) ((t.2 _ le_rfl _).trans (by simp)) fun b m => ⟨LValueAlgebra.central_comm m.1, fun v h => m.2 _ v ((t.eq le_rfl _).le h)⟩

theorem top_le : |Sh.top (n + 1) 𝔫.K| ≤ F.d * (n + 1) ^ 2 := by
  rw [Sh.top, abs_neg, Nat.abs_cast, 𝔫.deg_eq]; exact_mod_cast Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

theorem Last.exists_wild {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] [Algebra (Witt p) Λ] {y : Sh.Datum (n + 1) Λ S} {x' : StageRingProduct (TruncatedStageRing Λ) →+* k} {τ : _ → k} {B}
    (h : Last (.range fun a : (fixedPrimes F \ S.primes : Set _) × ℕ => (𝔫.hecke (n + 1) S (TruncatedStageRing Λ) a.1 a.2, τ a)) B (𝔫.sop ⊥ x' y.st) (Sh.top (n + 1) 𝔫.K))
    (dp : S.IsDeep) (small : y.Small) (ψ : Λ →+* O) [IsLocalHom ψ] (witt : ∀ w : Witt p, ψ (algebraMap _ _ w) = algebraMap _ _ w) {x : StageRingProduct (TruncatedStageRing O) →+* k} (ae : Sh.FactorsThroughGerm x)
    (inj : ∀ c, x (algebraMap O _ c) = 0 → c = 0) (hx : ∀ a, x' (Sh.red Λ a) = x (Sh.red O (ψ ∘ a))) {δ : Fin (n + 1) → (wildLev F).H →* Oˣ}
    (sm : ∀ i a, (δ i a).1 - 1 ∈ maximalIdeal O) (hδ : ∀ i a, (y.map ψ).δ i (𝔫.toH S a) = δ i (S.mapH _ le_rfl (𝔫.toH S a))) (hη : ∀ v i, ψ (y.η v i) = 0)
    (ρ : MatRep F.G (Fin (n + 1)) O) (hτ : ∀ a, τ a = x (algebraMap O _ ((ρ (frob a.1.1)).charpolyRev.coeff a.2))) :
    ∃ Θ, 𝔬.patchedTheta.IsEig δ ρ Θ ∧ ∀ c, 𝔬.patchedTheta.IsSeq S c → ∀ θ, (fun i => 𝔬.patchedTheta.op _ n _ (c i.2), θ) ∈ B → θ = x (Sh.red O fun i => (c i.2).of Θ) := by
  have pm : ¬ IsUnit (p : Λ) := fun u => IsScal.p_mem (O := O) (by simpa using u.map ψ)
  obtain ⟨z, rfl⟩ : ∃ z : Sh.Datum (n + 1) O (wildLev F), z.δ = δ := ⟨⟨δ, 0, 0⟩, rfl⟩
  have okz : z.st.Ok := Sh.Datum.Small.ok ⟨sm, isEmptyElim⟩ Gal.wildLev_deep IsScal.p_mem
  have ok := (Sh.HomotopyMultiplicities.small_map small ψ).ok dp IsScal.p_mem
  obtain ⟨φ, e, hy, w⟩ : ∃ φ : ∀ i : StageIndex₂, TruncatedStageRing Λ i.1 →+* TruncatedStageRing O i.1, x' = x.comp (Sh.sqMap φ) ∧ y.st.map (Sh.sqMap φ) = (y.map ψ).st ∧ ∀ i, (φ i).comp (algebraMap (Witt p) _) = algebraMap _ _ :=
    ⟨fun i => Ideal.quotientMap (I := maximalIdeal Λ ^ (i.1 + 1)) (maximalIdeal O ^ (i.1 + 1)) ψ (Iwasawa.pow_le_comap (map_maximalIdeal_le ψ) _),
      RingHom.ext ((Sh.red_surjective Λ).forall.2 hx), rfl, fun i => RingHom.ext fun a => congrArg (algebraMap O (TruncatedStageRing O i.1)) (witt a)⟩
  have le := 𝔫.lev_mono _ (Gal.wildLev_le S)
  have toH (a) : S.mapH (wildLev F) le_rfl (𝔫.toH S a) = 𝔫.toH _ a := by
    simp only [lev_wild] at le
    simp only [Sh.FixedFieldPlaces.wildPartLimit_apply, 𝔫.map_lim_eq_lim_part, ArtinAllFields.Cx.part_part, Set.inter_eq_right.2 (le _)]
  simp only [toH] at hδ
  replace h := h.rings 𝔫 (small.ok dp pm) ok.ring φ ae e hy (Sh.HomotopyMultiplicities.ordWild_congr 𝔫 ok okz fun i a => congrArg (Units.map (algebraMap O (StageRingProduct (TruncatedStageRing O))).toMonoidHom) (hδ i a))
  obtain ⟨A, hA, h⟩ := h.level 𝔫 ok okz ⟨Gal.wildLev_le S, isEmptyElim, fun v _ => funext fun i => (congrArg (algebraMap O (StageRingProduct (TruncatedStageRing O))) (hη v i)).trans (map_zero _)⟩
    (numbered _).1 (numbered _).2 ae (by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ i
      exact (Sh.ExactFreeChains.hecke_comm (𝔫.isLev S i.2) _ _ _ _).map (Sh.Oper.pushHom (φ i) subset_rfl))
  have hk {v} (m : v ∉ S.primes) (l) : ∀ᶠ i in StageUltrafilter₃, 𝔫.push (wildLev F) (R := TruncatedStageRing O) (R' := TruncatedStageRing O) (fun _ => .id _) (𝔫.push S φ (𝔫.hecke (n + 1) S _ v l)) i = 𝔫.hecke _ _ _ v l i :=
    (Sh.PatchedBaseChange.ae_snd (𝔫.mem_lev S v)).mono fun i e => by
      unfold Sh.Num.push Sh.Num.hecke
      rw [Sh.Oper.push_hecke _ subset_rfl (𝔫.isLev _ _) (𝔫.isLev _ _) _ (mt e.1 m), Sh.Oper.push_hecke _ (le _) (𝔫.isLev _ _) (𝔫.isLev _ _) _ (mt e.1 m)]
  refine (h.exists_sys 𝔬 okz ae inj top_le ρ ?_ fun b => ?_).imp fun Θ k => ⟨k.1, fun c s θ m => k.2 _ ⟨_, ⟨_, m, rfl⟩, rfl⟩ (fun i => c i.2) ((Sh.PatchedBaseChange.ae_snd s).mono fun i e => ?_)⟩
  · rintro a (⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩ | m)
    · exact ⟨a.1, mt Gal.mem_wildLev.1 (LValueAlgebra.tame a.1.2.2), a.2, hk a.1.2.2 _⟩
    · exact (hA a m).imp fun v => .imp_right (.imp fun l e => .of_forall (congrFun e))
  · have m : b.1.1 ∉ S.primes := fun m => (dp _ (S.mem_primes.1 m)).elim (fun w => b.1.2.2 (Gal.mem_wildLev.2 w)) (·.1 b.1.2.1)
    exact ⟨_, .inl ⟨_, ⟨_, ⟨(⟨b.1, (Th.exists_ofQ 𝔫 b.1.2.1).imp fun _ => .symm, m⟩, b.2), rfl⟩, rfl⟩, rfl⟩, hk m _, hτ _⟩
  · exact ((isCf_zet_op_of_isNilpotent e.1 (𝔫.isLev S i.2) e.2 (Th.nil_st Λ pm i.1)).push (φ i) (w i)).lower (𝔫.isLev _ _) (le _)

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
