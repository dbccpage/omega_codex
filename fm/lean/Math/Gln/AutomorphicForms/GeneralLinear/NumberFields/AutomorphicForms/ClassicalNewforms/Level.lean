import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.CharacterProjection

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (HasEigenvalue Whittaker Rapid ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace Level
variable (κ : ArchimedeanType) {N : ℕ} {f g : ℍ → ℂ} {χ ψ : DirichletCharacter ℂ N}

lemma ex_c {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) : ∃ c, γ 1 0 = N * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 h)

lemma mod_dil {M d : ℕ} (hd : 0 < d) (m : M ∣ N) (h : M * d ∣ N) {ψ : DirichletCharacter ℂ M} (H : Mod κ ψ g) :
    Mod κ (DirichletCharacter.changeLevel m ψ) (dilateUpperHalfPlane g d) := fun γ hγ => by
  obtain ⟨c, hc⟩ := ex_c hγ
  obtain ⟨e, he⟩ := h
  have hc' : γ 1 0 = M * d * e * c := by rw [hc, he]; push_cast; ring
  have D := det' γ
  have hp : 0 < (dg d 1).det := by simpa using hd
  rw [dil_eq κ g hd, ModularForm.SL_smul_slash, act_slash κ g hp.ne'
    (δ := sl (γ 0 0) (d * γ 0 1) (M * (e * c)) (γ 1 1) (by rw [hc'] at D; linear_combination D)), H _ (by rw [Gamma0_mem]; simp),
    act_smul _ _ _ hp, smul_comm, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ⟨γ 0 0, -(γ 0 1 * c), by rw [hc] at D; linear_combination D⟩]
  · simp
  · rw [zq_sl_eq_matrix, ratCastSL_eq, hc']; simp [dg]; constructor <;> ring

lemma modular_act_frickeMatrix (hN : 0 < N) (H : Mod κ χ f) : Mod κ χ⁻¹ (act κ f (om N)) := fun γ hγ => by
  obtain ⟨c, hc⟩ := ex_c hγ
  have D := det' γ
  have hp : 0 < (om N).det := by simpa using hN
  rw [act_slash κ f hp.ne' (δ := sl (γ 1 1) (-c) (-(N * γ 0 1)) (γ 0 0) (by rw [hc] at D; linear_combination D)), H _ (by rw [Gamma0_mem]; simp),
    act_smul _ _ _ hp, MulChar.inv_apply_eq_inv', ← eq_inv_of_mul_eq_one_left (a := χ (γ 0 0)) (by rw [← map_mul, mul_diag hγ, map_one])]
  · simp
  · rw [zq_sl_eq_matrix, ratCastSL_eq, hc]; simp [om]; constructor <;> ring

lemma mod_J [NeZero N] (H : Mod κ χ f) : Mod κ χ⁻¹ (act κ f (dg (-1) 1)) := fun γ hγ => by
  have D := det' γ
  rw [act_slash κ f (by simp) (δ := sl (γ 0 0) (-γ 0 1) (-γ 1 0) (γ 1 1) (by linear_combination D)),
    H _ (by rw [Gamma0_mem]; simpa using hγ), act_smul_neg _ _ _ (by simp), ← MulChar.star_apply']
  · simp
  · rw [zq_sl_eq_matrix, ratCastSL_eq]; simp [dg]

lemma mod_refl [NeZero N] (H : Mod κ χ f) : Mod κ χ (κ.refl f) := fun γ hγ => by
  cases κ with
  | hol w => exact H γ hγ
  | maass t =>
    rw [refl_maass]
    refine (Space.star_slash _ γ).trans ((congrArg star (mod_J _ H γ hγ)).trans ?_)
    rw [star_smul, ← MulChar.star_apply', star_star]

def S (χ : DirichletCharacter ℂ N) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | f ∈ V κ ∧ Mod κ χ f}
  zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun γ hγ => by rw [SlashAction.add_slash, ha.2 γ hγ, hb.2 γ hγ, smul_add]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ _ ha.1, fun γ hγ => by rw [ModularForm.SL_smul_slash, ha.2 γ hγ, smul_comm]⟩

variable {κ}
lemma form_iff (hd : FormSpaceCharacterization₂ κ) (hN : 0 < N) : IsForm κ χ f ↔ f ∈ S κ χ := (hd N hN).1 χ f

lemma dil_mem (hd : FormSpaceCharacterization₂ κ) (hN : 0 < N) {M d : ℕ} (m : M ∣ N) (h : M * d ∣ N) {ψ : DirichletCharacter ℂ M} (H : IsForm κ ψ g) :
    dilateUpperHalfPlane g d ∈ S κ (DirichletCharacter.changeLevel m ψ) := by
  have h0 : 0 < d := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos h hN)
  have H := (form_iff hd (Nat.pos_of_dvd_of_pos m hN)).1 H
  refine ⟨?_, mod_dil κ h0 m h H.2⟩
  rw [dil_eq κ g h0]
  exact Submodule.smul_mem _ _ (Space.act_mem κ (by simpa using h0.ne') H.1)

lemma from_le (hd : FormSpaceCharacterization₂ κ) (hN : 0 < N) (P) : From κ χ P ≤ S κ χ := Submodule.span_le.2 <| by
  rintro _ ⟨M, d, m, ψ, g, h, rfl, H, -, rfl⟩
  exact dil_mem hd hN m h H

lemma exists_character_of_mem_oldForms (hd : FormSpaceCharacterization₂ κ) (hN : 0 < N) (hg : g ∈ oldForms κ N) : ∃ ψ : DirichletCharacter ℂ N, g ∈ S κ ψ ∧ g ∈ Oldforms₂ κ ψ := by
  obtain ⟨M, d, ψ, g, h1, h, H, rfl⟩ := hg
  have m := (dvd_mul_right M d).trans h
  exact ⟨_, dil_mem hd hN m h H, Submodule.subset_span ⟨M, d, m, ψ, g, h, rfl, H, h1, rfl⟩⟩

lemma auxiliary_comparison : Oldforms₂ κ χ ≤ Submodule.span ℂ (oldForms κ N) := Submodule.span_mono <| by
  rintro _ ⟨M, d, m, ψ, g, h, rfl, H, h1, rfl⟩
  exact ⟨M, d, ψ, g, h1, h, H, rfl⟩

lemma peterssonInner_add_left_of_core (hp : PeterssonInnerProductCore κ) {g' : ℍ → ℂ} (hg : g ∈ V κ) (hg' : g' ∈ V κ) (hf : f ∈ V κ) : ip κ (g + g') f = ip κ g f + ip κ g' f := by
  obtain ⟨P, h⟩ := hp.1
  simpa [h] using P.add_left ⟨g, hg⟩ ⟨g', hg'⟩ ⟨f, hf⟩
lemma peterssonInner_smul_left_of_core (hp : PeterssonInnerProductCore κ) (c : ℂ) (hg : g ∈ V κ) (hf : f ∈ V κ) : ip κ (c • g) f = conj c * ip κ g f := by
  obtain ⟨P, h⟩ := hp.1
  simpa [h] using P.smul_left ⟨g, hg⟩ ⟨f, hf⟩ c
lemma conj_peterssonInner_of_core (hp : PeterssonInnerProductCore κ) (hg : g ∈ V κ) (hf : f ∈ V κ) : conj (ip κ f g) = ip κ g f := by
  obtain ⟨P, h⟩ := hp.1
  simpa [h] using P.conj_inner_symm ⟨g, hg⟩ ⟨f, hf⟩
lemma peterssonInner_smul_right_of_core (hp : PeterssonInnerProductCore κ) (c : ℂ) (hg : g ∈ V κ) (hf : f ∈ V κ) : ip κ g (c • f) = c * ip κ g f := by
  rw [← conj_peterssonInner_of_core hp hg (Submodule.smul_mem _ _ hf), peterssonInner_smul_left_of_core hp c hf hg, map_mul, conj_peterssonInner_of_core hp hg hf, conj_conj]

lemma peterssonInner_eq_zero_of_character_ne [NeZero N] (hp : PeterssonInnerProductCore κ) (hg : g ∈ S κ ψ) (hf : f ∈ S κ χ) (h : ψ ≠ χ) : ip κ g f = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.1 (show ψ⁻¹ * χ ≠ 1 by rwa [Ne, inv_mul_eq_one])
  have := (hp.2 g hg.1 f hf.1).2.1 (zq (rep a.1)) (by simp)
  rw [act_ratCastSL_eq_slash, act_ratCastSL_eq_slash, hg.2 _ (rep_mem _), hf.2 _ (rep_mem _), rep_val a.isUnit, peterssonInner_smul_left_of_core hp _ hg.1 (Submodule.smul_mem _ _ hf.1),
    peterssonInner_smul_right_of_core hp _ hg.1 hf.1, ← mul_assoc, starRingEnd_apply, MulChar.star_apply', ← MulChar.mul_apply] at this
  exact eq_zero_of_mul_eq_self_left ha this

end Level
open Level

theorem s_level (hd : ∀ κ, FormSpaceCharacterization₂ κ) (hp : ∀ κ, PeterssonInnerProductCore κ) : All St_level := fun κ N χ hN => by
  have : NeZero N := ⟨hN.ne'⟩
  have hφ : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hN).ne'
  have hd := hd κ
  have hp := hp κ
  refine ⟨fun f hf h1 h2 => ?_, fun f hf => (form_iff hd hN).2 (from_le hd hN _ hf), fun f hf => ?_⟩
  · have h := fix_Gamma1 κ hf h1 h2
    rw [← Submodule.smul_mem_iff _ hφ, ← sum_proj κ h]
    exact sum_mem fun ψ _ => Submodule.subset_span ⟨ψ, (form_iff hd hN).2 ⟨proj_mem κ ψ hf, proj_mod κ ψ h⟩⟩
  simp only [form_iff hd hN] at hf ⊢
  have e {g : ℍ → ℂ} {ψ : DirichletCharacter ℂ N} (hg : g ∈ S κ ψ) : peterssonIntegral κ N g f = 0 ↔ ip κ g f = 0 := by
    rw [(hp.2 g hg.1 f hf.1).2.2 N hN hg.2.fix hf.2.fix]
    simp [Subgroup.FiniteIndex.index_ne_zero]
  refine ⟨⟨Space.refl_mem κ hf.1, mod_refl κ hf.2⟩, ⟨Space.act_mem κ (by simpa using hN.ne') hf.1, modular_act_frickeMatrix κ hN hf.2⟩,
    ⟨Space.act_mem κ (by simp) hf.1, mod_J κ hf.2⟩, ⟨fun h => ?_, fun h => auxiliary_comparison h⟩, fun h g hg => ?_, fun h g hg => ?_⟩
  · have : Submodule.span ℂ (oldForms κ N) ≤ (Oldforms₂ κ χ).comap (proj κ χ) := Submodule.span_le.2 fun g hg => by
      obtain ⟨ψ, h1, h2⟩ := exists_character_of_mem_oldForms hd hN hg
      rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mod κ χ ψ h1.2]
      split_ifs with e
      · exact Submodule.smul_mem _ _ (e ▸ h2)
      · simp
    have := this h
    rwa [Submodule.mem_comap, proj_of_mod κ χ χ hf.2, ite_eq_left rfl, Submodule.smul_mem_iff _ hφ] at this
  · have V {g} (hg : g ∈ Oldforms₂ κ χ) := from_le hd hN _ hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      refine (e (V (Submodule.subset_span hg))).1 (h g ?_)
      obtain ⟨M, d, m, ψ, g, h, rfl, H, h1, rfl⟩ := hg
      exact ⟨M, d, ψ, g, h1, h, H, rfl⟩
    | zero => simpa using peterssonInner_smul_left_of_core hp 0 hf.1 hf.1
    | add g g' hg hg' h h' => rw [peterssonInner_add_left_of_core hp (V hg).1 (V hg').1 hf.1, h, h', add_zero]
    | smul c g hg h => rw [peterssonInner_smul_left_of_core hp c (V hg).1 hf.1, h, mul_zero]
  · obtain ⟨ψ, h1, h2⟩ := exists_character_of_mem_oldForms hd hN hg
    rw [e h1]
    by_cases c : ψ = χ
    · exact h g (c ▸ h2)
    · exact peterssonInner_eq_zero_of_character_ne hp h1 hf c
end GeneralLinearForms.ClassicalNewforms
