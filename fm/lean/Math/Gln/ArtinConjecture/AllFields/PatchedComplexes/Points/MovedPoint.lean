import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] {k : ℕ} {Pa : Patched E O}
  {z : List (S.LevelClassGroup → S.𝔸 O k)} {e : ℕ → Bool} {δ : S.Tor N →ₜ* Γ} {y : (ℕ → Iwasawa O Γ) →+* R} {w w' : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)}

open MovedPoints
open scoped PolarWords

theorem Patched.IsGoodPt.ranks [IsLocalRing R] (h : Pa.IsGoodPt z e δ y) : ∃ k' n, k = k' + 1 ∧ N = n + 1 :=
  ⟨k - 1, N - 1, by have := h.pos; have := h.le; omega⟩

namespace Patched.IsGoodPt
variable (H : Pa.Imports)
include H

section
variable [IsLocalRing R] (h : Pa.IsGoodPt z e δ y)
include h

theorem head {i : ℕ} (lo : k ≤ i) (hi : i ≤ N) : Pa.IsGoodPt z e (δ.comp (EisensteinContinuation₃.head S i N)) y := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  exact good_head h lo hi

theorem exists_word {R' : Type} [CommRing R'] [IsLocalRing R'] {y' : (ℕ → Iwasawa O Γ) →+* R'} {e'} (h' : Pa.IsGoodPt z e' δ y')
    {c : S.LevelClassGroup →ₜ* S.H} (hc : ∀ g, S.art (c g) = g) : ∃ w, Pa.IsMoveWord z e δ y w ∧ Pa.IsMoveWord z e' δ y' w ∧
      (Through c z → ∀ m, ∀ l ∈ w m, ∀ g, l g ∈ (push O (δ.comp (torMap N c))).range) := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  by_cases th : Through c z
  swap
  · exact (exists_two H h h' (φ := δ) (fun _ _ _ => by simp) rfl).imp fun _ k => ⟨k.1, k.2.1, (absurd · th)⟩
  refine (exists_two H h h' (φ := (δ.comp (torMap _ c)).comp (torMap _ S.art)) (fun i le g => ?_) (List.map_congr_left fun l hl => funext fun g => ?_)).imp
    fun _ k => ⟨k.1, k.2.1, fun _ m l hl g => (k.2.2 m l hl g).elim fun a ha => ⟨_, (push_push' _ (torMap _ S.art) a).trans ha⟩⟩
  · have := Ideal.mul_mem_right (of O (δ (S.emb i (S.sec g)))) _ ((MovedPoints.eis_le.1 (le_refl ((eisFrom S _ O (k + 1)).map (push O δ)))).2 i le
      (c (S.art (S.sec g)) / S.sec g) ((mem_U S).2 (by rw [map_div, hc, div_self'])))
    rw [sub_one_mul, ← map_mul, ← map_mul, ← map_mul, div_mul_cancel,
      show S.emb i (c (S.art (S.sec g))) = fun j => c (S.art (S.emb i (S.sec g) j)) from funext fun j => by
        simp only [Fld.Lev.Sd.emb_apply]; split_ifs <;> simp] at this
    exact this
  · obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (th l hl g)
    simp only [Function.comp_apply, ← ha, push_push']
    refine congrArg (push O · a) (ContinuousMonoidHom.ext fun t => congrArg δ (funext fun j => ?_))
    change c (S.art (EisensteinContinuation₃.head S _ _ (c ∘ t) j)) = EisensteinContinuation₃.head S _ _ (c ∘ t) j
    rw [MovedPoints.head_apply]; split_ifs <;> simp [hc]

theorem cuts [IsNoetherianRing R] [FFinite p R] (hw : Pa.IsMoveWord z e δ y w) (nil : IsNilpotent ((eisFrom S N O k).map ((base y).pull δ))) :
    OperatorCalculus.Cuts y (Pa.onSeq δ e w) (topDeg F N) ∧ OperatorCalculus.ideal y (Pa.onSeq δ e w) (topDeg F N) ≠ ⊤ := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  exact cuts_nil H h hw nil

theorem val (hw : Pa.IsMoveWord z e δ y w) : ∃ c : Oˣ, ∀ (f : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) r, (∀ m, ∀ l ∈ f m, IsLetter l) →
    OperatorCalculus.Val ((residue R).comp y) (OperatorCalculus.pows (Pa.on (δ.comp (EisensteinContinuation₃.head S k N)) e (z.map (push O (δ.comp (EisensteinContinuation₃.head S k N)) ∘ ·)))) (topDeg F k)
      (Pa.onSeq (δ.comp (EisensteinContinuation₃.head S k N)) e fun m => Pa.down δ k (f m)) r →
    OperatorCalculus.Val ((residue R).comp y) (Pa.onSeq δ e w) (topDeg F N) (Pa.onSeq δ e f) (residue R (y fun m => algebraMap O _ c ^ (f m).length) * r) := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  rw [← onSeq_rep]
  exact (MovedPoints.closed H h hw).val
end

variable [IsCNL R] (h : Pa.IsGoodPt z e δ y)
include h

theorem defines (hw : Pa.IsMoveWord z e δ y w) : ∃ v, OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) (topDeg F N) (Pa.movedModuleIdeal z e δ y) v := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  exact wordsDefineIdeal_movedModuleIdeal H h w hw

theorem pull : Pa.IsGoodPt z e (.id _) (movedPointPullback y δ) ∧ Pa.movedModuleIdeal z e (.id _) (movedPointPullback y δ) = Pa.movedModuleIdeal z e δ y := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  have g := good_pull H h
  obtain ⟨w, hw⟩ := exists_exact H g
  exact ⟨g, ((hw.df H g).push H h.1 hw.ls).eq (Word.df (δ := δ) H (hw.push (isUltraMove_of_isGoodPt H g)) h)⟩

theorem movedModuleIdeal_comp {R' : Type} [CommRing R'] [IsCNL R'] (g : R →+* R') [IsLocalHom g] :
    Pa.movedModuleIdeal z e δ (g.comp y) = (Pa.movedModuleIdeal z e δ y).map g := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  obtain ⟨w, hw⟩ := exists_exact H h
  exact (((word_map (isUltraMove_of_isGoodPt H h) g).2 hw).df H ((good_map (isUltraMove_of_isGoodPt H h) g).2 h)).eq ((hw.df H h).map g)

variable [PerfectField (ResidueField R)] (st : IsStalk p (base y) (residue R))
include st

theorem oneModule (hw : Pa.IsMoveWord z e δ y w) : OperatorCalculus.OneModule y (Pa.onSeq δ e w) (topDeg F N) := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  obtain ⟨_, _, ⟨_, o, -⟩, -⟩ := tow H (Nat.le_of_succ_le_succ h.le) h st (good_free h) (isMoveWord_iff.1 hw)
  exact o.1

theorem isCyc : IsCyc S ((base y).pull δ) (Pa.movedModuleIdeal z e δ y) := by
  obtain ⟨k, n, rfl, rfl⟩ := h.ranks
  obtain ⟨w, hw⟩ := exists_exact H h
  obtain ⟨_, _, o⟩ := tow H (Nat.le_of_succ_le_succ h.le) h st (good_free h) hw.mono
  exact o.1.df.eq (hw.df H h) ▸ o.2

omit h in
theorem rung [PComplete p R] {δ : S.Tor (N + 1) →ₜ* Γ} (h : Pa.IsGoodPt z e δ y) (le : k ≤ N) {μ} (hμ : Pa.IsThetaZetaMeasure z e δ y (Fin.last N) μ) :
    ∃ (ν : Iwasawa R S.LevelClassGroup) (c : Rˣ), (N = k → ν = μ) ∧ (∀ f, S.IsFn f → S.int ν f - c * S.int μ f ∈
        Pa.movedModuleIdeal z e (δ.comp (S.trunc N)) y ⊔ (eisFrom S N O k).map ((base y).pull (δ.comp (S.trunc N)))) ∧
      ∀ b, IsRankStep S (fun a => ((base y).chr (δ (S.emb (Fin.last N) a)) : R)) b (S.int ν) (Pa.movedModuleIdeal z e (δ.comp (S.trunc N)) y)
        (Pa.movedModuleIdeal z (Function.update e N b) δ y) := by
  obtain ⟨k, n, rfl, rfl⟩ := (h.head H le N.le_succ).ranks
  obtain ⟨w, hw⟩ := exists_exact H h
  have h' := good_trunc h le
  have ih := tow (z := z) (e := e) H (Nat.le_of_succ_le_succ le)
  obtain ⟨𝔯, val, o⟩ := ih h' st (good_free h') (hw.down le).mono
  rw [← o.1.df.eq ((hw.down le).df H h')]
  obtain ⟨ν, ν1, hν⟩ : ∃ ν, (n + 1 = k + 1 → ν = μ) ∧ ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔯 := by
    obtain rfl | ne := eq_or_ne n k
    swap
    · exact (o.1.exists_measure H h.1 _).imp fun _ h => ⟨fun k => (ne (Nat.succ_injective k)).elim, h⟩
    obtain ⟨ls, a, b⟩ := hw.down le
    obtain ⟨_, val', o', hv⟩ := out_base st H h' (fun l h => (b l h).2) ⊥
    rw [← funext fun m => (down_top (a.1 m)).symm.trans (a.eq m)] at o'
    rw [o'.1.df.eq o.1.df] at hv
    refine ⟨μ, fun _ => rfl, fun f hf => cg_trans ?_ (hv (divBy O (δ.comp (S.glob (Fin.last _))) f) _ ?_)⟩
    · obtain ⟨v, c, d⟩ := o.1
      obtain ⟨v', c', d'⟩ := o'.1
      rw [d, d']
      exact (c.2.unique (maximalIdeal_le_jacobson _) c'.2).2 _
    · rw [trunc_head le, ← (isLetter_divBy (O := O) (δ.comp (S.glob (Fin.last _))) hf).conv_one, ← PolarWords.tail_top Pa (δ.comp (EisensteinContinuation₃.head S (n + 1) _)) le_rfl]
      exact hμ f hf
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := o.3.measure le hμ hν
  refine ⟨ν, c, ν1, fun f hf => sup_le_sup_left (Ideal.map_map (push O (δ.comp (S.trunc _))).toRingHom (base y)).le _ (hc f hf), fun b => ?_⟩
  have en {m} (h : m ≤ n + 1) : S.ends (Function.update e (n + 1) b) m = S.ends e m := ends_congr fun j _ k => Function.update_of_ne (by omega) ..
  obtain ⟨𝔞, _, r1, -, -, r2⟩ := ih.next st H le h (good_free h) hw.mono (fun m => hw.elim fun _ a => by
    have := a.1.2 m (Fin.last _) le
    rwa [sup_bot_eq, Fin.val_last, down_top (a.1.1 m)] at this)
    (o.mono (Ideal.map_mono (good_free h).trunc.1)) hν (en le_rfl)
  rwa [Function.update_self, r1.df.eq (Word.df H (by rwa [MovedPoints.Word, lowVal_ends (en le)]) (good_ends h (en le)))] at r2
end Patched.IsGoodPt

theorem Patched.Imports.isGoodPt_map (H : Pa.Imports) [IsLocalRing R] {R' : Type} [CommRing R'] [IsLocalRing R'] (g : R →+* R') [IsLocalHom g]
    (hS : S.Large) (pos : 0 < k) {𝔰} (hz : Pa.IsSeedWord (.id _) 𝔰 z) (ul : IsUltra 𝔰 (movedPointPullback y (δ.comp (EisensteinContinuation₃.head S k N)))) :
    (Pa.IsGoodPt z e δ (g.comp y) ↔ Pa.IsGoodPt z e δ y) ∧ ∀ w, Pa.IsMoveWord z e δ (g.comp y) w ↔ Pa.IsMoveWord z e δ y w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
  exact ⟨good_map ⟨H, hS, _, hz, ul⟩ g, fun w => by simp only [isMoveWord_iff, word_map ⟨H, hS, _, hz, ul⟩ g]⟩

theorem exists_lowStalk [IsCNL R] [PerfectField (ResidueField R)] (hp : (p : R) ∈ maximalIdeal R) (y : (ℕ → Iwasawa O Γ) →+* R) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsCNL R₀) (_ : PerfectField (ResidueField R₀)) (y₀ : (ℕ → Iwasawa O Γ) →+* R₀) (ι : R₀ →+* R),
      IsStalk p (base y₀) (residue R₀) ∧ IsLocalHom ι ∧ Function.Surjective ((residue R).comp ι) ∧ ι.comp y₀ = y ∧
      ∀ (k : ℕ) (δ : S.Tor k →ₜ* Γ) 𝔰, IsUltra 𝔰 (movedPointPullback y δ) → IsUltra 𝔰 (movedPointPullback y₀ δ) := lowStalk hp y

end ArtinAllFields.CyclicPatchedModules
