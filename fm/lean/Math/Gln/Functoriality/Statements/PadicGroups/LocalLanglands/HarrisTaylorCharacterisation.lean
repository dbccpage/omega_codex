import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.HarrisTaylorDefs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace HarrisTaylorCharacterisation
variable {x : LF} {n m : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
theorem cmp (K : EpsilonFactorProperties) (h4 : ParameterTensorCompat) (h5 : ParameterLFactorCompat) (h7 : EssSquareIntegrableIffRec) (L : IsLocalLanglandsData a ε r) {r' : ∀ n, Irr x n → WD x n} (M : LocalFieldModel x)
    (hE : AgE ε M) (P : Pairs ε r) (D : Ms x)
    (T : ∀ n m (π : Irr x n) (π' : Irr x m) (U : WD x (n * m)) Φ, (r' n π).IsTensorProductWD (r' m π') U →
      deg Φ = -1 → ∃ Pd, FacAll D π π' (U.WeilDeligneLFactorInv Φ) Pd (U.eps ε Φ D.ψ))
    (π : Irr x n) (π' : Irr x m) (Φ : x.W) (hΦ : deg Φ = -1) :
    (∀ s, ParameterLFactorInv (tenP (M.par (r x n π)) (M.par (r x m π'))) s =
      ParameterLFactorInv (tenP (M.par (r' n π)) (M.par (r' m π'))) s) ∧
    ∀ s, WeilDeligneTheory.epsPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (tenP (M.par (r x n π)) (M.par (r x m π'))) s =
      WeilDeligneTheory.epsPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) (tenP (M.par (r' n π)) (M.par (r' m π'))) s := by
  obtain ⟨U, hU⟩ := K.ten x n m (r' n π) (r' m π')
  obtain ⟨U₀, hU₀⟩ := K.ten x n m (r x n π) (r x m π')
  obtain ⟨U₀', hU₀'⟩ := K.dual x _ U₀
  obtain ⟨-, k, l, d, d', σ, τ, Q, Qd, e, l1, l2, hf, e1, -, e3⟩ := T n m π π' U Φ hU hΦ
  have dat : ∀ {n k : ℕ} {d : Fin k → ℕ} {σ : ∀ i, Irr x (d i)} {π : Irr x n}, IsLanglandsQuotient₂ σ π → IsLanglandsQuotientOnParameters r σ π := by
    rintro n k d σ π ⟨⟨t, ht, hs⟩, hq⟩
    exact ⟨⟨t, ht, fun i => (h7 a ε r L x _ (σ i) (t i)).1 (hs i)⟩, hq⟩
  obtain ⟨p1, -, p3⟩ := (P x D).2 n m k l d d' σ τ π π' Q Qd e U₀ U₀' Φ (dat l1) (dat l2) hf hU₀ hU₀' hΦ
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [← (h4 x M n m _ _ _ U₀).1 hU₀, ← (h4 x M n m _ _ _ U).1 hU, ← h5 x M _ U₀ Φ s hΦ, ← h5 x M _ U Φ s hΦ, p1, e1]
  · rw [← (h4 x M n m _ _ _ U₀).1 hU₀, ← (h4 x M n m _ _ _ U).1 hU, ← K.eps x M ε D _ U₀ Φ s hE hΦ,
      ← K.eps x M ε D _ U Φ s hE hΦ, p3, e3]
theorem le_vacuous_of_rank_lt {D : Ms x} (hm : m < n) (σ : Irr x n) (τ : Irr x m) (P Pd e : ℂ → ℂ) : HasLocalLAndEpsilonFactors D τ σ P Pd e :=
  fun _ _ => ⟨fun h => absurd h (by omega), fun k h h' => by omega⟩
theorem euler (K : EpsilonFactorProperties) (h5 : ParameterLFactorCompat) (M : LocalFieldModel x) (V : WD x n) (Φ : x.W) (hΦ : deg Φ = -1) : Euler x (V.WeilDeligneLFactorInv Φ) := by
  obtain ⟨Q, q0, h⟩ := K.linM x M (M.par V)
  refine ⟨Q, q0, fun s => ?_⟩
  rw [h5 x M n V Φ s hΦ, ← h s]
  rfl
theorem eps_eq (K : EpsilonFactorProperties) (h5 : ParameterLFactorCompat) (R : IsLocalLanglandsCorrespondence a ε r) (P : Pairs ε r) (M : LocalFieldModel x) (D : Ms x) (hm0 : 0 < m) (hm : m < n)
    {σ : Irr x n} {τ : Irr x m} (G1 : σ.Generic) (G2 : τ.Generic) {e : ℂ → ℂ} (le : HasLocalLAndEpsilonFactors D σ τ 1 1 e)
    {U U' : WD x (n * m)} {Φ : x.W} (hU : (r x n σ).IsTensorProductWD (r x m τ) U) (hU' : U.IsDual U') (hΦ : deg Φ = -1) :
    e = U.eps ε Φ D.ψ := by
  have e1 : Euler x (1 : ℂ → ℂ) := ⟨1, by simp, fun s => by simp⟩
  have f1 : GenericPairFactors D σ τ 1 1 e := ⟨e1, e1, le, le_vacuous_of_rank_lt hm σ τ _ _ _⟩
  have f2 : GenericPairFactors D σ τ (U.WeilDeligneLFactorInv Φ) (U'.WeilDeligneLFactorInv Φ) (U.eps ε Φ D.ψ) :=
    ⟨euler K h5 M U Φ hΦ, euler K h5 M U' Φ hΦ, R.pair x D n m σ τ U U' Φ hm0 G1 G2 hU hU' hΦ, le_vacuous_of_rank_lt hm σ τ _ _ _⟩
  have := ((P x D).1 n m σ τ (by omega) hm0 G1 G2).unique (y₁ := (1, 1, e)) (y₂ := (_, _, _)) f1 f2
  exact congrArg (fun f => f.2.2) this
end HarrisTaylorCharacterisation
open HarrisTaylorCharacterisation HenniartCharacterization in
theorem htb (I : GenericInducedData) (K : EpsilonFactorProperties) (hM : MOD) (h0 : ModelNonempty) (h1 : WeilDeligneParameterBijection) (h2 : Flat) (h3 : PSp) (h4 : ParameterTensorCompat) (h5 : ParameterLFactorCompat)
    (h6 : GaloisLFactorsDetermineParameter) (h7 : EssSquareIntegrableIffRec) (h8 : Further) (h9 : Converse) (h10 : MsE) : HTb := by
  intro a ε r L x D r' c1 T n
  obtain ⟨M⟩ := h0 x
  obtain ⟨-, hE, -⟩ := hM a ε r L x M
  have R := L.2.2
  obtain ⟨C, P⟩ := h8.2 a ε r L
  obtain ⟨Φ, hΦ⟩ := K.phi x
  have dm : ∀ {k} (V : WD x k), parameterDim (M.par V) = k := fun V => ((h2 x M).2 _).1 V |>.2.1
  have key := fun {n m : ℕ} (π : Irr x n) (π' : Irr x m) => cmp K h4 h5 h7 L M hE P D T π π' Φ hΦ
  induction n using Nat.strong_induction_on with | h n ih =>
  intro σ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, Matrix.ext fun i => i.elim0, fun w => Matrix.ext fun i => i.elim0⟩
  have ih' : ∀ m, m < n → ∀ τ : Irr x m, M.par (r x m τ) = M.par (r' m τ) := fun m hm τ =>
    (((h1 x M m).1 _ _).1 (ih m hm τ)).symm
  have cases := h6 M.pt (M.par (r x n σ)) (M.par (r' n σ)) (by rw [dm, dm]) fun ψ hψ s => by
    rw [dm] at hψ
    obtain ⟨V, hV⟩ := (h1 x M _).2 ψ rfl
    obtain ⟨τ, hτ⟩ := R.surj x _ V
    have e : M.par (r x _ τ) = ψ := (((h1 x M _).1 _ _).1 hτ).trans hV
    have := (key σ τ).1 s
    rwa [← ih' _ hψ τ, e] at this
  rcases cases with e | ⟨⟨b, t, hb⟩, ⟨b', t', hb'⟩⟩
  · exact ((h1 x M n).1 _ _).2 e.symm
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with rfl | hn2
  · obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x 1 σ
    exact iso_one fun w => by rw [c1 σ ω hω w, R.cc x 1 σ ω hω w]
  obtain ⟨σ', hσ'⟩ := R.surj x n (r' n σ)
  have ep : M.par (r x n σ') = M.par (r' n σ) := ((h1 x M n).1 _ _).1 hσ'
  have hs : σ.SC := (R.sc x n σ hn).2 (((h3 x M).1 n _).2 ⟨b, t, hb⟩)
  have hs' : σ'.SC := (R.sc x n σ' hn).2 (((h3 x M).1 n _).2 ⟨b', t', ep.trans hb'⟩)
  have G1 : σ.Generic := (C x).2.2 n σ t (((h3 x M).2.2 n _ t).2 ⟨(b, 0), hb⟩)
  have G2 : σ'.Generic := (C x).2.2 n σ' t' (((h3 x M).2.2 n _ t').2 ⟨(b', 0), ep.trans hb'⟩)
  have iso : σ.Iso σ' := (h9 x D n σ hs).2 σ' hn2 hs' fun m τ hm0 hm hτ => by
    have Gτ := ((h9 x D n σ hs).1 m τ hm0 hm).1 hτ
    obtain ⟨e₁, l₁⟩ := ((h9 x D n σ hs).1 m τ hm0 hm).2 Gτ
    obtain ⟨e₂, l₂⟩ := ((h9 x D n σ' hs').1 m τ hm0 hm).2 Gτ
    obtain ⟨U₁, hU₁⟩ := K.ten x n m (r x n σ) (r x m τ)
    obtain ⟨U₁', hU₁'⟩ := K.dual x _ U₁
    obtain ⟨U₂, hU₂⟩ := K.ten x n m (r x n σ') (r x m τ)
    obtain ⟨U₂', hU₂'⟩ := K.dual x _ U₂
    have q₁ := eps_eq K h5 R P M D hm0 hm G1 Gτ l₁ hU₁ hU₁' hΦ
    have q₂ := eps_eq K h5 R P M D hm0 hm G2 Gτ l₂ hU₂ hU₂' hΦ
    have : e₁ = e₂ := by
      rw [q₁, q₂]
      funext s
      rw [K.eps x M ε D _ U₁ Φ s hE hΦ, K.eps x M ε D _ U₂ Φ s hE hΦ, (h4 x M n m _ _ _ U₁).1 hU₁,
        (h4 x M n m _ _ _ U₂).1 hU₂, (key σ τ).2 s, ep, ih' m hm τ]
    exact ⟨e₁, l₁, this ▸ l₂⟩
  have e2 := ((h1 x M n).1 _ _).1 ((R.inj x n σ σ').1 iso)
  exact ((h1 x M n).1 _ _).2 (e2.trans ep).symm
theorem htf (K : EpsilonFactorProperties) (hE : ∃ a ε r, IsLocalLanglandsData a ε r) (h7 : EssSquareIntegrableIffRec) (h8 : Further) (h9 : HTa) : HTf := by
  intro x D n m π π'
  obtain ⟨a, ε, r, L⟩ := hE
  have T := h9 a ε r L
  obtain ⟨-, P⟩ := h8.2 a ε r L
  obtain ⟨U, hU⟩ := K.ten x n m (r x n π) (r x m π')
  obtain ⟨U', hU'⟩ := K.dual x _ U
  obtain ⟨Φ, hΦ⟩ := K.phi x
  refine ⟨(U.WeilDeligneLFactorInv Φ, U'.WeilDeligneLFactorInv Φ, U.eps ε Φ D.ψ), T.pair x D n m π π' U U' Φ hU hU' hΦ, ?_⟩
  rintro ⟨f₁, f₂, f₃⟩ ⟨k, l, d, d', σ, τ, Q, Qd, e, l1, l2, hf, e1, e2, e3⟩
  have dat : ∀ {n k : ℕ} {d : Fin k → ℕ} {σ : ∀ i, Irr x (d i)} {π : Irr x n}, IsLanglandsQuotient₂ σ π → IsLanglandsQuotientOnParameters r σ π := by
    rintro n k d σ π ⟨⟨t, ht, hs⟩, hq⟩
    exact ⟨⟨t, ht, fun i => (h7 a ε r L x _ (σ i) (t i)).1 (hs i)⟩, hq⟩
  obtain ⟨p1, p2, p3⟩ := (P x D).2 n m k l d d' σ τ π π' Q Qd e U U' Φ (dat l1) (dat l2) hf hU hU' hΦ
  simp only at e1 e2 e3
  rw [e1, e2, e3, p1, p2, p3]
theorem htOf (R : RR) (hE : ∃ a ε r, IsLocalLanglandsData a ε r) (hM : MOD) (h0 : ModelNonempty) (h1 : WeilDeligneParameterBijection) (h2 : ARu) (h3 : EPu) (h4 : LLa)
    (h5 : LLb) (h6 : HTa) (h7 : HTb) (h8 : HTf) (h9 : MsE) (K : EpsilonFactorProperties) : HarrisTaylorCorrespondence := by
  refine ⟨h8, fun a ε hA he => ?_⟩
  obtain ⟨a₀, ε₀, r₀, L₀⟩ := hE
  have A : ∀ x (M : LocalFieldModel x), ArtinMapAgrees a M := h2 a hA
  have E : ∀ x (M : LocalFieldModel x), AgE ε M := h3 R a ε he A
  have llc : ∀ r : Rec, (∀ x (M : LocalFieldModel x), AgR r M) → IsLocalLanglandsData a ε r := fun r G => by
    have M : ∀ x, LocalFieldModel x := fun x => (h0 x).some
    have P := fun x => h4 R a r x (M x) (A x _) (G x _)
    have Q := fun x => h5 R ε r x (M x) (E x _) (G x _)
    exact ⟨hA, he, fun x => (P x).1, fun x => (P x).2.1, fun x => (P x).2.2.1, fun x => (P x).2.2.2.1,
      fun x => (P x).2.2.2.2.1, fun x => (Q x).1, fun x => (P x).2.2.2.2.2, fun x => (Q x).2.1, fun x => (Q x).2.2⟩
  have L : IsLocalLanglandsData a ε r₀ := llc r₀ fun x M => (hM a₀ ε₀ r₀ L₀ x M).2.2
  have G₀ : ∀ x (M : LocalFieldModel x), AgR r₀ M := fun x M => (hM a ε r₀ L x M).2.2
  have ag : ∀ r, IsHarrisTaylorCorrespondence a ε r → ∀ x (M : LocalFieldModel x), AgR r M := fun r T x M n σ => by
    obtain ⟨ψ₀, c₀, n₀⟩ := (h9 x).1
    obtain ⟨D, -⟩ := (h9 x).2 ψ₀ c₀ n₀
    have i := h7 a ε r₀ L x D (r x) (fun σ ω hω w => T.cc x 1 σ ω hω w) (fun n m π π' U Φ hU hΦ =>
      (K.dual x _ U).elim fun U' hU' => ⟨_, T.pair x D n m π π' U U' Φ hU hU' hΦ⟩) n σ
    exact (((h1 x M n).1 _ _).1 i).trans (G₀ x M n σ)
  exact ⟨⟨r₀, h6 a ε r₀ L⟩, fun r => ⟨fun T => h7 a ε r (llc r (ag r T)), fun T => (llc r (ag r T)).2.2,
    fun H => h6 a ε r ⟨hA, he, H⟩⟩⟩
end LocalCorrespondence
end
