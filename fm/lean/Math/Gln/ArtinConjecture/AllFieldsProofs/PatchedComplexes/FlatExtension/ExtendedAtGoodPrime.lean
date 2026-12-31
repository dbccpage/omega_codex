import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.Sheet
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.FlatExtension.FlatColonIdeals
import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.SheetExtension
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.CyclicPatchedModules ArtinAllFields.EisensteinContinuation₃ Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem exists_T_map (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (hg : σ.eis.Good 𝔤) {w : ℕ → List (S.LevelClassGroup → S.𝔸 O (n + 2))}
    (here : Pa.IsMoveWord a.z (fun _ => true) (.id _) a.pt w) {val : _ → a.R}
    (defines : OperatorCalculus.Defines a.pt (maximalIdeal a.R) (Pa.onSeq (.id _) (fun _ => true) w) (topDeg F (n + 2)) (a.T (fun _ => true) (n + 2)) val) (M : ℕ) :
    ∃ I : Ideal σ.B, a.T (fun _ => true) (n + 2) ⊔ a.𝔧 ^ M = I.map a.f := by
  set T := a.T (fun _ => true) (n + 2)
  set K := a.𝔧 ^ M
  by_cases hK : K = ⊤
  · exact ⟨⊤, by rw [hK, sup_top_eq, Ideal.map_top]⟩
  have : Nontrivial (a.R ⧸ K) := Ideal.Quotient.nontrivial_iff.2 hK
  let q := Ideal.Quotient.mk K
  have : IsLocalRing (a.R ⧸ K) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have : IsLocalHom q := .of_surjective q Ideal.Quotient.mk_surjective
  have : FFinite p a.R := FFinite.of_completeNoetherianLocal p a.R
  have h' : Pa.IsGoodPt a.z (fun _ => true) (.id _) ((q.comp a.f).comp a.y) := a.isGoodPt H _ (q.comp a.f) hg (by
    rw [← Ideal.comap_comap, maximalIdeal_comap, a.centre])
  have hw : Pa.IsMoveWord a.z (fun _ => true) (.id _) ((q.comp a.f).comp a.y) w := by
    obtain ⟨𝔰, hz, ul⟩ := (a.good fun _ => true).ultra
    exact ((H.imports.isGoodPt_map (y := a.pt) q σ.large j.1.succ_pos hz ul).2 w).2 here
  have nil : IsNilpotent ((eisFrom S (n + 2) O (j + 1)).map ((base ((q.comp a.f).comp a.y)).pull (.id _))) := by
    refine ⟨M, ?_⟩
    have e : (base ((q.comp a.f).comp a.y)).pull (.id _) = q.comp (σ.δ.map a.f) := by
      rw [Pt.pull_id, ← a.base_eq]; rfl
    rw [e, ← Ideal.map_map]
    exact (Ideal.map_pow q a.𝔧 M).symm.trans (Ideal.map_quotient_self K)
  obtain ⟨I₀, -, hI₀⟩ := (h'.cuts H.imports hw nil).1.exists_ideal
  refine ⟨I₀.map a.y ⊔ ((eisFrom S _ O (j + 1)).map σ.δ) ^ M, ?_⟩
  have key (k : ℕ) : T ⊔ K ⊔ maximalIdeal a.R ^ k = (I₀.map a.y).map a.f ⊔ K ⊔ maximalIdeal a.R ^ k := by
    let q' := Ideal.Quotient.mk (K ⊔ maximalIdeal a.R ^ k)
    let g : a.R ⧸ K →+* a.R ⧸ (K ⊔ maximalIdeal a.R ^ k) := Ideal.Quotient.factor le_sup_left
    have hnil : IsNilpotent ((maximalIdeal a.R).map q') := ⟨k, by
      rw [← Ideal.map_pow]
      exact (Ideal.map_eq_bot_iff_le_ker q').2 (le_sup_right.trans Ideal.mk_ker.ge)⟩
    have e1 := (defines _ q' hnil).2.1
    have e2 := (h'.cuts H.imports hw nil).1.ideal_map g
    rw [hI₀] at e2
    have e3 : g.comp ((q.comp a.f).comp a.y) = q'.comp a.pt := RingHom.ext fun _ => rfl
    rw [e3, e1, Ideal.map_map, e3, ← Ideal.map_map, ← Ideal.map_map] at e2
    have := congrArg (Ideal.comap q') e2
    rw [Ideal.comap_map_of_surjective q' Ideal.Quotient.mk_surjective, Ideal.comap_map_of_surjective q' Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
    simpa [sup_assoc] using this
  have krull (I : Ideal a.R) {x : a.R} (h : ∀ k : ℕ, x ∈ I ⊔ maximalIdeal a.R ^ k) : x ∈ I := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := a.R ⧸ I) _ (maximalIdeal.isMaximal a.R).ne_top).le
      ((Submodule.mem_iInf _).2 fun k => ?_))
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mem_quotient_iff_mem_sup.2 (sup_comm I _ ▸ h k)
  have eq : T ⊔ K = (I₀.map a.y).map a.f ⊔ K :=
    le_antisymm (fun x hx => krull _ fun k => key k ▸ Ideal.mem_sup_left hx) fun x hx => krull _ fun k => (key k).symm ▸ Ideal.mem_sup_left hx
  rw [eq, Ideal.map_sup, Ideal.map_pow]
  simp only [K, At.𝔧, Ideal.map_map]
  rfl

end ArtinAllFieldsProofs.SheetExtension
