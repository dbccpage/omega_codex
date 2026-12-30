import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.DoubleCosetSums
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.LocalDecomposition
set_option autoImplicit false
noncomputable section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
namespace ArtinAllFieldsLemmas.JO3_d11_LineSpan
open ThetaMeasures
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (Pl E)}

theorem mem_levelInvariants_iff {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V)
    (J : Subgroup (LocalGLProduct₂ E N P)) (m : V) : m ∈ levelInvariants π J ↔ ∀ j ∈ J, π j m = m := by
  simp [levelInvariants, Submodule.mem_iInf, sub_eq_zero]

theorem JP_le_KP (r : P → ℕ) : PrincipalCongruenceProduct N P r ≤ IntegralGLProduct₂ (E := E) N P := fun _ hg w hw => congruenceLevel_le_integralGL _ (hg w hw)

theorem conj_mem_JP (r : P → ℕ) {k j : LocalGLProduct₂ E N P} (hk : k ∈ IntegralGLProduct₂ N P) (hj : j ∈ PrincipalCongruenceProduct N P r) : k * j * k⁻¹ ∈ PrincipalCongruenceProduct N P r :=
  fun w hw => conj_mem_congruenceLevel (hk w hw) (hj w hw)

omit [NumberField E] in
theorem xi_product_ne_zero (x : P → Fin N → ℂˣ) (e : P → Fin N → ℤ) : xiP x e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => Units.ne_zero _

theorem decomp (g : LocalGLProduct₂ E N P) (r : P → ℕ) : ∃ e : P → Fin N → ℤ, IsDominantAtPlaces e ∧ ∀ a ∈ IntegralGLProduct₂ N P,
    ∃ b ∈ IntegralGLProduct₂ N P, ∃ f : P → Fin N → ℤ, IsDominantAtPlaces f ∧ ∃ j ∈ PrincipalCongruenceProduct N P r, g * a * tP N P e = b * tP N P f * j := by
  choose M₀ hM using fun w : P => local_decomp (g w) (r w)
  refine ⟨fun _ => ladderExponent (Finset.univ.sup M₀), fun _ => monotone_lad _, fun a ha => ?_⟩
  choose b hb f hf j hj he using fun w : P =>
    hM w _ (Finset.le_sup (Finset.mem_univ w)) (a w) (ha w trivial)
  exact ⟨b, fun w _ => hb w, f, hf, j, fun w _ => hj w, funext he⟩

end ArtinAllFieldsLemmas.JO3_d11_LineSpan

open ArtinAllFieldsLemmas.JO3_d11_LineSpan in
theorem ThetaMeasures.lineSpan_holds : ThetaMeasures.LineSpan := by
  unfold ThetaMeasures.LineSpan
  intro E _ N P r V _ _ π v x H y hy
  have hy1 := (mem_levelInvariants_iff π _ y).1 hy.mem
  have hle : Submodule.span ℂ ((fun k => π k y) '' (ThetaMeasures.IntegralGLProduct₂ N P : Set (ThetaMeasures.LocalGLProduct₂ E N P))) ≤
      ThetaMeasures.levelInvariants π (ThetaMeasures.PrincipalCongruenceProduct N P r) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    refine (mem_levelInvariants_iff π _ _).2 fun j hj => ?_
    have h := conj_mem_JP r (inv_mem hk) hj
    rw [inv_inv] at h
    rw [← Module.End.mul_apply, ← map_mul, show j * k = k * (k⁻¹ * j * k) by group, map_mul,
      Module.End.mul_apply, hy1 _ h]
  refine (H.simple _ hle fun g m hm => ?_).resolve_left fun h => hy.ne ?_
  · refine (Submodule.span_le (p := Submodule.comap (ThetaMeasures.hk π (ThetaMeasures.PrincipalCongruenceProduct N P r) g)
      (Submodule.span ℂ ((fun k => π k y) '' (ThetaMeasures.IntegralGLProduct₂ N P : Set (ThetaMeasures.LocalGLProduct₂ E N P)))))).2 ?_ hm
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨e, he, hd⟩ := decomp g r
    refine op_mem (K := ThetaMeasures.IntegralGLProduct₂ N P) hy1 (fun _ h _ h' => conj_mem_JP r h h') (JP_le_KP r) hy.ne g k hk _ _
      (xi_product_ne_zero x e) (hy.dom e he) fun a ha => ?_
    obtain ⟨b, hb, f, hf, j, hj, h⟩ := hd a ha
    exact ⟨b, hb, _, j, hj, h, _, hy.dom f hf⟩
  · have : y ∈ Submodule.span ℂ ((fun k => π k y) '' (ThetaMeasures.IntegralGLProduct₂ N P : Set (ThetaMeasures.LocalGLProduct₂ E N P))) :=
      Submodule.subset_span ⟨1, one_mem _, by simp⟩
    rw [h] at this
    simpa using this
