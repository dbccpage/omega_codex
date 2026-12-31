import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Lowering
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open CategoryTheory ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem head_head {i N M : ℕ} (h : i ≤ N) : (EisensteinContinuation₃.head S N M).comp (EisensteinContinuation₃.head S i N) = EisensteinContinuation₃.head S i M := by
  ext t q
  change (if h : q.1 < N then EisensteinContinuation₃.head S i N t ⟨q.1, h⟩ else 1) = if h : q.1 < i then t ⟨q.1, h⟩ else 1
  by_cases hq : q.1 < N
  · rw [dif_pos hq]; rfl
  · rw [dif_neg hq, dif_neg (by omega)]

theorem head_emb {i N : ℕ} (q : Fin i) (le : i ≤ N) (a : S.H) : EisensteinContinuation₃.head S i N (S.emb q a) = S.emb ⟨q.1, by omega⟩ a := by
  funext r
  change (if h : r.1 < i then S.emb q a ⟨r.1, h⟩ else 1) = S.emb (⟨q.1, _⟩ : Fin N) a r
  simp only [Common.emb_eq, Pi.mulSingle_apply, Fin.ext_iff]
  by_cases hr : r.1 < i
  · simp [hr]
  · rw [dif_neg hr, if_neg (by omega)]

theorem base_pt (a : At Pa σ 𝔤 c) : base a.pt = σ.δ.map a.f := congrArg a.f.comp a.base_eq

theorem isL_head {R : Type} [CommRing R] {N k : ℕ} {z : List (S.LevelClassGroup → S.𝔸 O k)} {e : ℕ → Bool} {M : ℕ} (le : N + 1 ≤ M) (hk : k ≤ N + 1)
    {y : (ℕ → S.𝔸 O M) →+* R} {μ : Iwasawa R S.LevelClassGroup} (h : Pa.IsThetaZetaMeasure z e (.id _) y ⟨N, le⟩ μ) :
    Pa.IsThetaZetaMeasure z e (EisensteinContinuation₃.head S (N + 1) M) y (Fin.last N) μ := fun f hf => by
  have A : (EisensteinContinuation₃.head S (N + 1) M).comp (S.glob (Fin.last N)) = S.glob ⟨N, le⟩ :=
    ContinuousMonoidHom.ext fun g => head_emb (Fin.last N) le _
  have := h f hf
  simp only [show ∀ {A : Type} [CommGroup A] [TopologicalSpace A] (φ : A →ₜ* S.Tor M), (ContinuousMonoidHom.id _).comp φ = φ from fun φ => rfl] at this
  rw [head_head hk, A, head_head (show (Fin.last N).1 ≤ N + 1 from Nat.le_succ N)]
  exact this

theorem exists_isRankStep_at_specialPoint (H : Pa.Imports) (a : At Pa σ 𝔤 c) (e : ℕ → Bool) (i : Fin (n + 1)) (le : j ≤ i) {μ : Iwasawa a.R S.LevelClassGroup}
    (hμ : Pa.IsThetaZetaMeasure a.z e (.id _) a.pt i.succ μ) :
    ∃ (ν : Iwasawa a.R S.LevelClassGroup) (u : a.Rˣ), (i = j → ν = μ) ∧ (∀ f, S.IsFn f → S.int ν f - u * S.int μ f ∈
        a.T e (i + 1) ⊔ (eisFrom S (i + 1) O (j + 1)).map ((σ.δ.map a.f).pull (EisensteinContinuation₃.head S (i + 1) _))) ∧
      ∀ b, IsRankStep S (fun x => a.f (σ.δ.chr (S.emb i.succ x))) b (S.int ν) (a.T e (i + 1)) (a.T (Function.update e (i + 1) b) (i + 2)) := by
  have le' : j.1 ≤ i.1 := le
  have hd := (a.good e).head H (i := i + 2) (by omega) (by omega)
  change Pa.IsGoodPt a.z e (EisensteinContinuation₃.head S (i + 2) _) a.pt at hd
  have st : IsStalk p (base a.pt) (residue a.R) := by rw [base_pt]; exact ⟨inferInstance, residue_surjective, PEtale.comp a.stalk.etale σ.stalk.etale, σ.stalk.flat.comp a.stalk.flat⟩
  obtain ⟨ν, u, h1, h2, h3⟩ := Patched.IsGoodPt.rung H st (N := i + 1) (δ := EisensteinContinuation₃.head S (i + 2) (n + 2)) hd (by omega)
    (isL_head (by omega) (by omega) hμ)
  have tr : (EisensteinContinuation₃.head S (i.1 + 2) (n + 2)).comp (S.trunc (i + 1)) = EisensteinContinuation₃.head S (i + 1) (n + 2) := by
    ext t q
    change (if h : q.1 < i.1 + 2 then S.trunc (i + 1) t ⟨q.1, h⟩ else 1) = if h : q.1 < i.1 + 1 then t ⟨q.1, h⟩ else 1
    by_cases hq : q.1 < i.1 + 1
    · rw [dif_pos hq, dif_pos (by omega), Common.trunc_eq]
      exact Fin.snoc_castSucc (α := fun _ => S.H) 1 t ⟨q.1, hq⟩
    · rw [dif_neg hq]
      split_ifs with h
      · rw [Common.trunc_eq, show (⟨q.1, h⟩ : Fin (i.1 + 2)) = Fin.last (i + 1) from Fin.ext (by simp; omega), Fin.snoc_last]
      · rfl
  rw [tr, base_pt] at h2
  rw [base_pt, tr] at h3
  refine ⟨ν, u, fun q => h1 (by rw [q]), h2, fun b => ?_⟩
  have := h3 b
  simp only [head_emb _ (show i.1 + 2 ≤ n + 2 by omega), Pt.coe_chr_map] at this
  exact this

end ArtinAllFieldsProofs.SheetModuleAgreement
