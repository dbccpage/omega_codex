import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.HeckeOperators

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

lemma common {E ι : Type} [AddCommGroup E] [Module ℂ E] (T : ι → Module.End ℂ E) (X : Submodule ℂ E) [FiniteDimensional ℂ X] (h0 : X ≠ ⊥)
    (st : ∀ i, ∀ x ∈ X, T i x ∈ X) (cm : ∀ i j, ∀ x ∈ X, T i (T j x) = T j (T i x)) : ∃ x ∈ X, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  induction' hn : Module.finrank ℂ X using Nat.strong_induction_on with n ih generalizing X
  by_cases h : ∀ i, ∃ a : ℂ, ∀ x ∈ X, T i x = a • x
  · obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h0
    exact ⟨x, hx, x0, fun i => (h i).imp fun a ha => ha x hx⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue ((T i).restrict (st i))
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨w, hw, hw'⟩ := hi a
  have lt : X ⊓ (T i).eigenspace a < X := lt_of_le_of_ne inf_le_left fun e => hw' (Module.End.mem_eigenspace_iff.1 (e.ge hw).2)
  have := Submodule.finiteDimensional_of_le lt.le
  obtain ⟨x, hx, r⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt lt) (X ⊓ (T i).eigenspace a)
    ((Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hv.apply_eq_smul)⟩, fun e => hv.2 (Subtype.ext e)⟩)
    (fun j x hx => ⟨st j x hx.1, Module.End.mem_eigenspace_iff.2 (by rw [cm i j x hx.1, Module.End.mem_eigenspace_iff.1 hx.2, map_smul])⟩)
    (fun i j x hx => cm i j x hx.1) rfl
  exact ⟨x, hx.1, r⟩

variable {κ : ArchimedeanType} [hκ : H κ] {N M d p : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {f g h : ℍ → ℂ}

lemma From_mono {P Q} (h : ∀ M ψ g, P M ψ g → Q M ψ g) : From κ χ P ≤ From κ χ Q :=
  Submodule.span_mono fun _ ⟨M, d, m, ψ, g, a, b, c, e, r⟩ => ⟨M, d, m, ψ, g, a, b, c, h _ _ _ e, r⟩
lemma From_S (hN : 0 < N) (P) : From κ χ P ≤ S κ χ := fun f a =>
  (form_iff hN).1 ((hκ.level N χ hN).2.1 f (From_mono (fun _ _ _ _ => trivial) a))
lemma gen_S (hN : 0 < N) (m : M ∣ N) (hd : M * d ∣ N) (e : DirichletCharacter.changeLevel m ψ = χ) (a : IsForm κ ψ g) : dilateUpperHalfPlane g d ∈ S κ χ :=
  From_S hN (fun _ _ _ => True) (Submodule.subset_span ⟨M, d, m, ψ, g, hd, e, a, trivial, rfl⟩)
omit hκ in
lemma chi_eq (m : M ∣ N) (e : DirichletCharacter.changeLevel m ψ = χ) (hp : p.Prime) (hpN : ¬p ∣ N) : χ p = ψ p := by
  simpa [e] using ψ.changeLevel_eq_cast_of_dvd' m (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN))
lemma gen_T (hN : 0 < N) (m : M ∣ N) (hd : M * d ∣ N) (e : DirichletCharacter.changeLevel m ψ = χ) {a} (b : IsEigen κ ψ g a) (hp : p.Prime) (hpN : ¬p ∣ N) :
    hecke κ χ (dilateUpperHalfPlane g d) p = a p • dilateUpperHalfPlane g d := by
  have hd' := dvd_of_mul_left_dvd hd
  rw [T_D hp.pos (Nat.pos_of_dvd_of_pos hd' hN) ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpN (h.trans hd')) (chi_eq m e hp hpN) (S_ex ((form_iff b.pos).1 b.form)),
    b.eigen p hp fun h => hpN (h.trans m)]
  rfl
lemma gen_R (hd : 0 < d) {δ : ℂ} (e : κ.refl g = δ • g) : κ.refl (dilateUpperHalfPlane g d) = δ • dilateUpperHalfPlane g d := by
  have := (hκ.space.2.2.2.1 g (dg d 1) (by simp [hd.ne'])).2.2.2 (.inl (by simp [dg]))
  rw [act_dil _ hd, act_dil _ hd, e] at this
  exact smul_right_injective _ (zpow_ne_zero _ (sq_pos hd)) (((R κ).map_smul _ _).symm.trans this)
omit hκ in
lemma pure_sign (a : Pure κ χ f) : ∃ δ : ℂ, (δ = 1 ∨ δ = -1) ∧ κ.refl f = δ • f :=
  a.2.elim (fun h => ⟨1, .inl rfl, by simpa⟩) fun h => ⟨-1, .inr rfl, by simpa⟩
lemma new_iff (hN : 0 < N) (a : f ∈ S κ χ) : (∀ g ∈ oldForms κ N, peterssonIntegral κ N g f = 0) ↔ ∀ g ∈ Oldforms₂ κ χ, ip κ g f = 0 :=
  ((hκ.level N χ hN).2.2 f ((form_iff hN).2 a)).2.2.2.2

lemma auxiliary_comparison (hN : 0 < N) (ih : ∀ M < N, 0 < M → ∀ ψ : DirichletCharacter ℂ M, S κ ψ ≤ From κ ψ fun _ ψ g => Pure κ ψ g) :
    Oldforms₂ κ χ = From κ χ fun M ψ g => M < N ∧ Pure κ ψ g := by
  refine le_antisymm (Submodule.span_le.2 ?_) (From_mono fun _ _ _ h => h.1)
  rintro _ ⟨M, d, m, ψ, g, hd, e, a, lt, rfl⟩
  have hM := Nat.pos_of_dvd_of_pos m hN
  refine (Submodule.span_le (p := Submodule.comap (D d) (From κ χ fun M ψ g => M < N ∧ Pure κ ψ g))).2 ?_ (ih M lt hM ψ ((form_iff hM).1 a))
  rintro _ ⟨M', d', m', ψ', g', hd', e', a', pu, rfl⟩
  refine Submodule.subset_span ⟨M', d' * d, m'.trans m, ψ', g', ?_, ?_, a', ⟨(Nat.le_of_dvd hM m').trans_lt lt, pu⟩,
    dil_dil _ (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hd) hN) _⟩
  · rw [← mul_assoc]; exact (mul_dvd_mul_right hd' d).trans hd
  · rw [DirichletCharacter.changeLevel_trans _ m' m, e', e]

lemma span_le (hN : 0 < N) : S κ χ ≤ From κ χ fun _ ψ g => Pure κ ψ g := by
  induction N using Nat.strong_induction_on with | _ N ih
  have old : Oldforms₂ κ χ ≤ From κ χ fun _ ψ g => Pure κ ψ g := (auxiliary_comparison hN fun M lt hM ψ => ih M lt hM).le.trans (From_mono fun _ _ _ h => h.2)
  set X := From κ χ fun _ ψ g => Pure κ ψ g
  have XS : X ≤ S κ χ := From_S hN _
  have := S_fin (κ := κ) (χ := χ) hN
  let Y : Submodule ℂ (ℍ → ℂ) :=
    { carrier := {f | f ∈ S κ χ ∧ ∀ g ∈ X, ip κ g f = 0}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun g c => by rw [peterssonInner_add_right a.1.1 b.1.1 (XS c).1, a.2 g c, b.2 g c, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun g c => peterssonInner_zero_right (XS c).1⟩
      smul_mem' := fun x f a => ⟨Submodule.smul_mem _ _ a.1, fun g c => by rw [peterssonInner_smul_right _ (XS c).1 a.1.1, a.2 g c, mul_zero]⟩ }
  have := Submodule.finiteDimensional_of_le XS
  have := Submodule.finiteDimensional_of_le (show Y ≤ S κ χ from fun _ a => a.1)
  suffices Y = ⊥ by
    intro f a
    obtain ⟨x, hx, h⟩ := proj X (fun _ a => (XS a).1) a.1
    have : f - x ∈ (⊥ : Submodule ℂ (ℍ → ℂ)) := this ▸ ⟨sub_mem a (XS hx), h⟩
    rwa [sub_eq_zero.1 this]
  by_contra h0
  obtain ⟨f, a, f0, e⟩ := common (fun i : Option {p : ℕ // p.Prime ∧ ¬p ∣ N} => i.elim (R κ) fun p => T κ χ p) Y h0 (by
    rintro (_ | ⟨p, hp, hpN⟩) f a
    · have b := refl_S hN a.1
      refine ⟨b, fun g => ip_eq_zero_of_mem_span (f := κ.refl f) ?_ b.1⟩
      rintro _ c
      have c' : _ ∈ X := Submodule.subset_span c
      obtain ⟨M, d, m, ψ, g, hd, e, a', pu, rfl⟩ := c
      obtain ⟨δ, -, hδ⟩ := pure_sign pu
      refine ⟨(XS c').1, ?_⟩
      rw [← ip_refl_refl (XS c').1 b.1, refl_refl, gen_R (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hd) hN) hδ]
      exact a.2 _ (X.smul_mem _ c')
    · have b := T_S hp a.1
      refine ⟨b, fun g => ip_eq_zero_of_mem_span (f := hecke κ χ f p) ?_ b.1⟩
      rintro _ c
      have c' : _ ∈ X := Submodule.subset_span c
      obtain ⟨M, d, m, ψ, g, hd, e, a', ⟨⟨x, hx⟩, -⟩, rfl⟩ := c
      refine ⟨(XS c').1, ?_⟩
      rw [adj hp hpN a.1 (XS c'), gen_T hN m hd e hx.toIsEigen hp hpN, a.2 _ (X.smul_mem _ c'), mul_zero]) (by
    rintro (_ | ⟨p, hp, -⟩) (_ | ⟨q, hq, -⟩) f a
    · rfl
    · exact (T_R hq.pos (S_ex a.1)).symm
    · exact T_R hp.pos (S_ex a.1)
    · exact T_T hq hp (S_ex a.1))
  choose x hx using e
  refine f0 (eq_zero_of_ip_self_eq_zero₂ a.1.1 (a.2 f (Submodule.subset_span ⟨N, 1, dvd_rfl, χ, f, by simp, by simp, (form_iff hN).2 a.1, ⟨⟨fun p => if h : _ then x (some ⟨p, h⟩) else 0,
    ⟨hN, (form_iff hN).2 a.1, f0, fun p hp hpN => ?_⟩, (new_iff hN a.1).2 fun g c => a.2 g (old c)⟩, ?_⟩, (dil_one f).symm⟩)))
  · rw [dif_pos ⟨hp, hpN⟩]; exact hx (some ⟨p, hp, hpN⟩)
  · have e : κ.refl f = x none • f := hx none
    have e2 : (x none * x none) • f = (1 : ℂ) • f := by
      rw [mul_smul, ← e, one_smul]; exact ((R κ).map_smul _ _).symm.trans (by rw [← e]; exact refl_refl f)
    rcases mul_self_eq_one_iff.1 (smul_left_injective ℂ f0 e2) with h | h <;> simp [e, h]

lemma oldforms_eq_from_pure_lower_level (hN : 0 < N) : Oldforms₂ κ χ = From κ χ fun M ψ g => M < N ∧ Pure κ ψ g := auxiliary_comparison hN fun _ _ hM _ => span_le hM

end GeneralLinearForms.ClassicalNewforms.Hecke

theorem GeneralLinearForms.ClassicalNewforms.s_span (h1 : ∀ κ, St_space κ) (h3 : ∀ κ, St_four κ) (h4 : ∀ κ, FormSpaceCharacterization₂ κ) (h5 : ∀ κ, PeterssonInnerProductCore κ) (h6 : All St_level) : All St_span := fun κ _ _ hN =>
  have : Hecke.H κ := ⟨h1 κ, h3 κ, h4 κ, h5 κ, h6 κ⟩
  ⟨fun _ a => Hecke.span_le hN ((Hecke.form_iff hN).1 a), Hecke.oldforms_eq_from_pure_lower_level hN⟩
