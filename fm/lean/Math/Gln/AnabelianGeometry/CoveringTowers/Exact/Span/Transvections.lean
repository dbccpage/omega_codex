import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Transvections
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Trilinear

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Span

open Iwasawa

variable {p g : ℕ} [Fact p.Prime]

section Ring

variable {T : Type} [CommGroup T] [TopologicalSpace T]

instance isDomain_squareRing [IsFree p T] : IsDomain (SquareRing p T) := Ideal.Quotient.isDomain _

instance charP_squareRing [IsFree p T] : CharP (SquareRing p T) p := charP_quotient p (T × T)

variable [IsTopologicalGroup T]

theorem legMap_eq_zero (i : Fin 3) (a : Iwasawa p T) : legMap p T i a = 0 ↔ (p : Iwasawa p T) ∣ a := by
  obtain ⟨f, hf⟩ : ∃ f : T × T →ₜ* T, Function.LeftInverse f (leg T i) := by
    fin_cases i
    exacts [⟨.fst T T, fun _ => rfl⟩, ⟨.snd T T, fun _ => rfl⟩, ⟨.comp (.inv T) (.fst T T), inv_inv⟩]
  rw [legMap_apply, reduce_eq_zero]
  exact ⟨fun h => by simpa [map_leftInverse hf a] using map_dvd (map p f) h,
    fun h => by simpa using map_dvd (map p (leg T i)) h⟩

theorem legMap_separates [IsFree p T] {x : T} (hx : x ≠ 1) :
    Function.Injective (legMap p T · ((of p x - 1) * (of p x⁻¹ - 1))) := by
  intro i j h
  let χ : T × T →* SquareRing p T := (reduce p).toMonoidHom.comp (of p)
  have ker (u) (hu : χ u - 1 = 0) : u = 1 :=
    ChaiPart1.eq_one_of_dvd_of_sub_one (p := p) (reduce_eq_zero.1 (by rwa [map_sub, map_one]))
  have inv (u) : χ u * χ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have key (u v) (h : (χ u - 1) * (χ u⁻¹ - 1) = (χ v - 1) * (χ v⁻¹ - 1)) : u * v = 1 ∨ u * v⁻¹ = 1 := by
    refine (mul_eq_zero.1 ?_).imp (ker _) (ker _)
    rw [map_mul, map_mul]
    linear_combination -χ u * h + (χ u - 1) * inv u + (χ u ^ 2 - χ u) * inv v
  have := key (leg T i x) (leg T j x) (by simpa [legMap_apply, χ] using h)
  fin_cases i <;> fin_cases j <;> first | rfl | simp [leg, hx] at this

end Ring

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "σ" => legMap p (Layer (Extension.kernel Φ))

def isotropicForm {M : Model Φ} (B : M.Pairing ρ) :
    IsotropicForm M.complex.module (Ideal.span {(p : Λ)}) where
  conj := (map p (.inv _)).toRingHom
  conj_conj := map_leftInverse (f := .inv _) (g := .inv _) inv_inv
  conj_mem a ha := by
    simpa [Ideal.mem_span_singleton] using map_dvd (map p (.inv _)) (Ideal.mem_span_singleton.1 ha)
  form := B.form
  smul_left := B.smul_left
  skew := B.skew
  frame := by
    obtain ⟨d, hd, ⟨f⟩⟩ := M.complex.exists_frame (.span {(p : Λ)}) fun h =>
      M.complex.isBasis.ne_one ⟨0, M.complex.rank_pos⟩
        (ChaiPart1.eq_one_of_dvd_of_sub_one (Ideal.mem_span_singleton.1 (h (of_sub_one_mem _))))
    choose x hx using fun k => (B.perfect (.proj k ∘ₗ f.toFree)).exists
    refine ⟨d, hd, _, x, fun k => f.ofFree fun l => if k = l then 1 else 0, fun v => ?_⟩
    simp only [hx]
    exact (f.ofFree_toFree v).symm.trans (f.ofFree.pi_apply_eq_sum_univ _)
  isotropic := by
    obtain ⟨u, hu, h⟩ := B.isotropic
    by_contra! H
    obtain ⟨w, hw⟩ := M.complex.exists_eq_smul_of_dvd (a := p) (v := u 0) fun l => by
      obtain ⟨w, hw, -⟩ := B.perfect l
      rw [← hw, B.skew]
      simpa using map_dvd (map p (.inv _)) (Ideal.mem_span_singleton.1 (H _ w (hu 0 0)))
    exact (prime_p p _).not_dvd_one (h ![1, 0] w (by simpa [Nat.cast_smul_eq_nsmul] using hw) 0)

variable (h : Setting ρ Φ) (M : Model Φ)
include h

theorem exists_separates (O : OpenSubgroup Φ.group) :
    ∃ (B : IsotropicForm M.complex.module (Ideal.span {(p : Λ)})) (z : Λ) (j : ℕ), B.Separates σ z ∧
      ∀ a u, B.conj a = a → z ^ j ∣ a → B.form u u = 0 → ∃ γ ∈ O, ρ.hom (Φ.proj γ) = 1 ∧
        (Characters.act γ - 1 : Module.End (ZMod p) (DualModule Φ)) ^ 2 = 0 ∧
        ∀ F, IsTrilinear σ F → conjugate M γ F = pullback (B.transvection a u) F := by
  obtain ⟨B⟩ := pairingStep h M
  obtain ⟨j, hj⟩ := Image.exists_transvection h B O
  obtain ⟨x, hx⟩ : ∃ x : Layer Φ.kernel, x ≠ 1 := ⟨_, M.complex.isBasis.ne_one ⟨0, M.complex.rank_pos⟩⟩
  refine ⟨isotropicForm B, (of p x - 1) * (of p x⁻¹ - 1), j,
    ⟨fun i a => by rw [legMap_eq_zero, Ideal.mem_span_singleton], fun h6 => ?_, ?_, fun hz => ?_,
      legMap_separates hx⟩, fun a u ha hz (hu : B.form u u = 0) => ?_⟩
  · have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff _ p 6).1 h6)
    have := h.genus
    have := h.prime
    omega
  · simp [isotropicForm, mul_comm]
  · simpa [hx] using ((prime_p p _).dvd_or_dvd (Ideal.mem_span_singleton.1 hz)).imp
      ChaiPart1.eq_one_of_dvd_of_sub_one ChaiPart1.eq_one_of_dvd_of_sub_one
  obtain ⟨e, heO, he1, he⟩ := hj a
    (Ideal.mem_of_dvd _ hz (Ideal.pow_mem_pow (Ideal.mul_mem_right _ _ (of_sub_one_mem x)) j))
    ⟨0, (sub_eq_zero.2 ha).trans (mul_zero _).symm⟩ u (hu ▸ dvd_zero _)
  choose w hw using he
  have he := inv_mem ((mem_torelli_iff_hom_eq_one h.liesOver).2 he1)
  refine ⟨e⁻¹, inv_mem heO, (mem_torelli_iff_hom_eq_one h.liesOver).1 he, ?_, fun F hF => ?_⟩
  · have key (s v) : M.duality ((Characters.act e⁻¹ - 1 : Module.End (ZMod p) (DualModule Φ)) s) v =
        M.duality s ((a * B.form v u) • u) := by
      simp [← M.duality_rep, hw]
    refine LinearMap.ext fun s => M.duality_ext fun v => ?_
    rw [pow_two, Module.End.mul_apply, key, key]
    simp [B.smul_left, hu]
  · have key (r) : squareMap p (layerAction Φ e⁻¹) r = r := by
      obtain ⟨b, rfl⟩ := reduce_surjective p r
      rw [mem_torelli.1 he, squareMap_reduce, map_eq_self fun _ => by rfl]
    have hw' (v) : M.action.rep e v = (isotropicForm B).transvection a u v + (p : Λ) • w v := by
      rw [IsotropicForm.transvection_apply, Nat.cast_smul_eq_nsmul]
      exact hw v
    ext
    simp only [conjugate, key, inv_inv, hw', pullback, hF.add₀, hF.add₁, hF.add₂, hF.smul₀, hF.smul₁,
      hF.smul₂, map_natCast, CharP.cast_eq_zero (SquareRing p (Layer Φ.kernel)) p, zero_mul, add_zero]

theorem exists_smul_mem (N : Submodule (SquareRing p (Layer Φ.kernel)) (Form M))
    (hN : N ≤ trilinearForms σ _) (h0 : N ≠ ⊥) (hs : ∀ e, ∀ F ∈ N, conjugate M e F ∈ N) :
    ∃ r : SquareRing p (Layer Φ.kernel), r ≠ 0 ∧ ∀ F, IsTrilinear σ F → r • F ∈ N := by
  obtain ⟨B, z, j, hB, hj⟩ := exists_separates h M ⊤
  refine hB.exists_smul_mem hN h0 j fun a u ha hz hu F hF => ?_
  obtain ⟨γ, -, -, -, hγ⟩ := hj a u ha hz hu
  exact hγ F (hN hF) ▸ hs γ F hF

theorem exists_transvection {F : Form M} (hF : IsTrilinear σ F) (h0 : F ≠ 0) (O : OpenSubgroup Φ.group) :
    ∃ γ ∈ O, ρ.hom (Φ.proj γ) = 1 ∧ (Characters.act γ - 1 : Module.End (ZMod p) (DualModule Φ)) ^ 2 = 0 ∧
      (fun F => conjugate M γ F - F)^[3] F ≠ 0 := by
  obtain ⟨B, z, j, hB, hj⟩ := exists_separates h M O
  obtain ⟨u, hu, h3⟩ := hB.exists_iterate_ne_zero hF h0
    (mt (Ideal.IsPrime.mem_of_pow_mem inferInstance j) hB.notMem)
  obtain ⟨γ, hO, h1, h2, hγ⟩ := hj (z ^ j) u (by rw [map_pow, hB.conj_eq]) dvd_rfl hu
  have step {F : Form M} (hF : IsTrilinear σ F) : IsTrilinear σ (pullback (B.transvection (z ^ j) u) F - F) :=
    (trilinearForms σ _).sub_mem (hF.pullback _) hF
  refine ⟨γ, hO, h1, h2, ?_⟩
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply, hγ _ hF, hγ _ (step hF),
    hγ _ (step (step hF))] using h3

end MainClauses.AnabelianReciprocity.Tower.Exact.Span
