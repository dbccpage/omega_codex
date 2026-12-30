import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.Lemmas
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint

structure Hyp (p : ℕ) [Fact p.Prime] (δ s : Qb) (F : Fld) (A : Type) [CommRing A] (J : Ideal A) (T : Finset ℕ)
    (F₀ : Fld) (V : Finset (Ideal Zb)) (D : Type) [CommRing D] (ρl : Ideal Zb → G → GL (Fin p) D) (f : D →+* A)
    (r : G → GL (Fin p) (A ⧸ J)) : Prop where
  p7 : 7 ≤ p
  ok : Ok δ s F
  complete₅ : IsCompleteNoetherianLocal₅ p A
  fin : Finite J
  jj : J * J = ⊥
  mj : Ring.jacobson A * J = ⊥
  pT : p ∉ T
  Tp : ∀ l ∈ T, l.Prime
  f0 : FiniteDimensional ℚ F₀
  le : F₀ ≤ F
  pl : Places p δ s F₀ V
  lc : ∀ P ∈ V, LocHom δ (AutomorphyLiftingStatement.loc (kF δ F₀) P) (LocalLiftingRing.push f (ρl P))
  lift : IsLift δ s F r
  unr : UnrOff δ F (fun P => (p : Zb) ∈ P) r
  std : Std δ F₀ F V ρl ((Ideal.Quotient.mk J).comp f) r

section
variable {p : ℕ} [Fact p.Prime] {δ s : Qb} {F : Fld} {A : Type} [CommRing A] {J : Ideal A} {T : Finset ℕ}
  {F₀ : Fld} {V : Finset (Ideal Zb)} {D : Type} [CommRing D] {ρl : Ideal Zb → G → GL (Fin p) D} {f : D →+* A}
  {r : G → GL (Fin p) (A ⧸ J)}

lemma sqδ (hok : Ok δ s F) : ∃ q : ℚ, δ ^ 2 = (q : Qb) := by
  obtain ⟨d, -, e⟩ := hok.im; exact ⟨-d, by rw [e]; push_cast; ring⟩
lemma sqs (hok : Ok δ s F) : ∃ q : ℚ, s ^ 2 = (q : Qb) := by
  obtain ⟨d, -, e⟩ := hok.re; exact ⟨d, e⟩
lemma δ0 (hok : Ok δ s F) : δ ≠ 0 := by
  obtain ⟨d, hd, e⟩ := hok.im; intro h; rw [h, zero_pow two_ne_zero] at e
  have : (d : Qb) = 0 := by linear_combination e
  exact hd.ne' (by exact_mod_cast this)
lemma s0 (hok : Ok δ s F) : s ≠ 0 := by
  obtain ⟨d, hd, e⟩ := hok.re; intro h; rw [h, zero_pow two_ne_zero] at e
  exact hd.ne' (by exact_mod_cast e.symm)

lemma mem_gal_adjoin_iff {g : G} {K : Fld} : g ∈ Gal (kF δ K) ↔ g ∈ Gal K ∧ g δ = δ := by
  rw [kF, show g ∈ Gal (K ⊔ IntermediateField.adjoin ℚ {δ}) ↔ _ from mem_Gal_sup, mem_Gal_adjoin]

lemma fix_conj (hok : Ok δ s F) {u h : G} (e : (u⁻¹ * h * u) δ = δ) : h δ = δ := by
  have e2 : h (u δ) = u δ := (AlgEquiv.symm_apply_eq u).1 (by simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using e)
  rcases apply_eq_or_eq_neg_of_sq_rat (sqδ hok) u with a | a
  · rwa [a] at e2
  · rw [a, map_neg] at e2; exact neg_inj.1 e2

lemma Hyp.ideal_le_jacobson_of_hypotheses (h : Hyp p δ s F A J T F₀ V D ρl f r) : J ≤ Ring.jacobson A := J_le J h.jj

lemma conj_mem_loc_adjoin (h : Hyp p δ s F A J T F₀ V D ρl f r) {P₀ : Ideal Zb} (hP₀ : P₀ ∈ V) {g : G}
    (hg : g ∈ Gal (kF δ F₀)) {x : G} (hx : x ∈ AutomorphyLiftingStatement.loc F (g • P₀)) :
    g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc (kF δ F₀) P₀ ∧ x ∈ AutomorphyLiftingStatement.loc (kF δ F) (g • P₀) := by
  have hg' := mem_gal_adjoin_iff.1 hg
  have h1 : g⁻¹ * x * g ∈ AutomorphyLiftingStatement.loc F₀ P₀ :=
    ⟨mem_Dec_smul.1 hx.1, (Gal F₀).mul_mem ((Gal F₀).mul_mem ((Gal F₀).inv_mem hg'.1) (Gal_anti h.le hx.2)) hg'.1⟩
  have h2 : g⁻¹ * x * g ∈ Gal (kF δ F₀) := Gal_anti (show kF δ F₀ ≤ compositumField δ s F₀ from
    sup_le le_sup_left (le_sup_right.trans' (IntermediateField.adjoin.mono _ _ _ (by simp)))) (h.pl.spl P₀ hP₀ h1)
  have h3 : x δ = δ := fix_conj h.ok (u := g) (by
    rw [show g⁻¹ * x * g = (g⁻¹)⁻¹⁻¹ * x * g by simp]; simpa using (mem_gal_adjoin_iff.1 h2).2)
  exact ⟨⟨h1.1, h2⟩, ⟨hx.1, mem_gal_adjoin_iff.2 ⟨hx.2, h3⟩⟩⟩

lemma th1 {n : ℕ} {B : Type} [CommRing B] (X : GL (Fin n) B) : th 1 X = X := if_pos rfl

lemma chi_eq_one_of_fixed {x : Qb} {g : G} (h : g x = x) : chi x g = 1 := by simp [chi, h]

lemma std_lift (h : Hyp p δ s F A J T F₀ V D ρl f r) {P₀ : Ideal Zb} (hP₀ : P₀ ∈ V) {g : G}
    (hg : g ∈ Gal (kF δ F₀)) : ∃ R : GL (Fin p) A,
      LocHom δ (AutomorphyLiftingStatement.loc F (g • P₀)) (fun x => R * th 1 (push f (ρl P₀) (g⁻¹ * x * g)) * R⁻¹) ∧
      Over (AutomorphyLiftingStatement.loc F (g • P₀)) J (fun x => R * th 1 (push f (ρl P₀) (g⁻¹ * x * g)) * R⁻¹) r := by
  obtain ⟨X, hX⟩ := h.std P₀ hP₀ g hg
  obtain ⟨R, hR⟩ := lift_GL J h.ideal_le_jacobson_of_hypotheses X
  refine ⟨R, locLift 1 R _ (fun a ha b hb => ?_) (h.lc P₀ hP₀).2 (fun x hx => (conj_mem_loc_adjoin h hP₀ hg hx).1)
    (fun x hx => (mem_gal_adjoin_iff.1 (conj_mem_loc_adjoin h hP₀ hg hx).2.2).2), fun x hx => ?_⟩
  · rw [(h.lc P₀ hP₀).1 a ha b hb, chi_eq_one_of_fixed (mem_gal_adjoin_iff.1 ha.2).2, th1]
  · show Matrix.GeneralLinearGroup.map _ (R * th 1 _ * R⁻¹) = _
    rw [push_conj, hR, th1, hX x (conj_mem_loc_adjoin h hP₀ hg hx).2]
    rfl

lemma conj_loc {P : Ideal Zb} {u x : G} (hu : u ∈ Gal F) (hx : x ∈ AutomorphyLiftingStatement.loc F (u • P)) :
    u⁻¹ * x * u ∈ AutomorphyLiftingStatement.loc F P :=
  ⟨mem_Dec_smul.1 hx.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hu) hx.2) hu⟩

lemma transport (h : Hyp p δ s F A J T F₀ V D ρl f r) {P : Ideal Zb} {u : G} (hu : u ∈ Gal F) {σ' : Rep p A}
    (hl : LocHom δ (AutomorphyLiftingStatement.loc F P) σ') (ho : Over (AutomorphyLiftingStatement.loc F P) J σ' r) (hfix : ∀ x ∈ AutomorphyLiftingStatement.loc F P, x δ = δ) :
    ∃ σ'' : Rep p A, LocHom δ (AutomorphyLiftingStatement.loc F (u • P)) σ'' ∧ Over (AutomorphyLiftingStatement.loc F (u • P)) J σ'' r ∧
      ∀ x ∈ AutomorphyLiftingStatement.loc F (u • P), x δ = δ := by
  obtain ⟨R, hR⟩ := lift_GL J h.ideal_le_jacobson_of_hypotheses (r u)
  have hf' : ∀ x ∈ AutomorphyLiftingStatement.loc F (u • P), x δ = δ := fun x hx => fix_conj h.ok (hfix _ (conj_loc hu hx))
  refine ⟨fun x => R * th (chi δ u) (σ' (u⁻¹ * x * u)) * R⁻¹, locLift _ R σ' (fun a ha b hb => ?_) hl.2
    (fun x hx => conj_loc hu hx) hf', fun x hx => ?_, hf'⟩
  · rw [hl.1 a ha b hb, chi_eq_one_of_fixed (hfix a ha), th1]
  · show Matrix.GeneralLinearGroup.map _ (R * th _ _ * R⁻¹) = _
    rw [push_conj, hR]
    have k := conj_loc hu hx
    have e1 := h.lift.hom u hu _ k.2
    have e2 := h.lift.hom x hx.2 u hu
    rw [chi_eq_one_of_fixed (hf' x hx), th1] at e2
    rw [show u * (u⁻¹ * x * u) = x * u by group, e2] at e1
    have := ho _ k
    simp only [push] at this
    rw [this, ← e1]; group

lemma c_fix (h : Hyp p δ s F A J T F₀ V D ρl f r) {c g : G} (hc : c δ ≠ δ) (hg : g δ ≠ δ) : (c * g) δ = δ := by
  rcases apply_eq_or_eq_neg_of_sq_rat (sqδ h.ok) g with a | a
  · exact absurd a hg
  rcases apply_eq_or_eq_neg_of_sq_rat (sqδ h.ok) c with b | b
  · exact absurd b hc
  rw [AlgEquiv.mul_apply, a, map_neg, b, neg_neg]

lemma lift_above_p (h : Hyp p δ s F A J T F₀ V D ρl f r) {P : Ideal Zb} (hP : P.IsMaximal) (hpP : (p : Zb) ∈ P) :
    ∃ σ' : Rep p A, LocHom δ (AutomorphyLiftingStatement.loc F P) σ' ∧ Over (AutomorphyLiftingStatement.loc F P) J σ' r ∧ ∀ x ∈ AutomorphyLiftingStatement.loc F P, x δ = δ := by
  obtain ⟨P₀, hP₀, g, hg, rfl⟩ := h.pl.cov P hP hpP
  by_cases hgd : g δ = δ
  · have hg' : g ∈ Gal (kF δ F₀) := mem_gal_adjoin_iff.2 ⟨hg, hgd⟩
    obtain ⟨R, h1, h2⟩ := std_lift h hP₀ hg'
    exact ⟨_, h1, h2, fun x hx => (mem_gal_adjoin_iff.1 (conj_mem_loc_adjoin h hP₀ hg' hx).2.2).2⟩
  · obtain ⟨c, hcF, hcδ, hcc⟩ := exists_c h.ok
    have hg' : c * g ∈ Gal (kF δ F₀) := mem_gal_adjoin_iff.2 ⟨(Gal F₀).mul_mem (Gal_anti h.le hcF) hg, c_fix h hcδ hgd⟩
    obtain ⟨R, h1, h2⟩ := std_lift h hP₀ hg'
    obtain ⟨σ'', k1, k2, k3⟩ := transport h hcF h1 h2 (fun x hx => (mem_gal_adjoin_iff.1 (conj_mem_loc_adjoin h hP₀ hg' hx).2.2).2)
    rw [smul_smul, ← mul_assoc, hcc, one_mul] at k1 k2 k3
    exact ⟨σ'', k1, k2, k3⟩

lemma hpx (h : Hyp p δ s F A J T F₀ V D ρl f r) : ∀ x : Matrix (Fin p) (Fin p) J, p • x = 0 := fun x => by
  ext i j; rw [Matrix.smul_apply, p_smul h.mj h.complete₅.ch, Matrix.zero_apply]

lemma exists_lift_over_of_unobstructed (h : Hyp p δ s F A J T F₀ V D ρl f r) (hL : LemmaB1_1) (hOE : ObstructionCocycleExists) (hOK : LiftOfCoboundaryDefect) (hLU : LocUnr) :
    ∃ ρ₁ : Rep p A, IsLift δ s F ρ₁ ∧ Over (Gal F) J ρ₁ r := by
  let _ : Module (ZMod p) (Matrix (Fin p) (Fin p) J) := AddCommGroup.zmodModule (hpx h)
  haveI := h.fin
  have hact : Act p (actAddMonoidHom (J := J) (n := p) δ s) F :=
    act_Act p h.p7 (sqδ h.ok) (δ0 h.ok) (sqs h.ok) (s0 h.ok) h.ok.tr.1
  obtain ⟨σ, c, hov, hsec, hdef, hz, hloc⟩ := hOE p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj (fun _ => True) r h.lift
    (fun P _ hS => absurd trivial hS)
  have hadm : ∀ g ∈ Gal F, ∀ x, adM δ σ g x = actAddMonoidHom δ s g x := fun g hg x =>
    adjointAction_eq_actAddMonoidHom h.mj h.ideal_le_jacobson_of_hypotheses h.lift hg (hov g hg) x
  have hz2 : Z2 (Gal F) (fun g => actAddMonoidHom δ s g) c := fun g hg k hk l hl => by
    dsimp only; rw [← hadm g hg]; exact hz.1 g hg k hk l hl
  obtain ⟨N, hN, hfac⟩ := hz.2
  have hB2 : ∀ v : PlaceOfAlgebraicClosure, (∀ P, v = .inl P → P.IsMaximal) → B2 (DecompositionGroupAt₂ F v) (fun g => actAddMonoidHom δ s g) c := by
    rintro (P | φ) hv
    · have hP := hv P rfl
      obtain ⟨σ', hl, ho⟩ : ∃ σ' : Rep p A, LocHom δ (AutomorphyLiftingStatement.loc F P) σ' ∧ Over (AutomorphyLiftingStatement.loc F P) J σ' r := by
        by_cases hpP : (p : Zb) ∈ P
        · obtain ⟨σ', a, b, -⟩ := lift_above_p h hP hpP; exact ⟨σ', a, b⟩
        · obtain ⟨σ', a, b, -⟩ := hLU p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj r P h.lift hP (h.unr P hP hpP)
          exact ⟨σ', a, b⟩
      obtain ⟨y, hy, hyc⟩ := hloc (AutomorphyLiftingStatement.loc F P) inf_le_right σ' hl ho
      exact ⟨y, hy, fun g hg k hk => by rw [hyc g hg k hk, d1, d1, hadm g hg.2]⟩
    · exact inf_B2 (p := p) (actAddMonoidHom δ s) (by have := h.p7; omega) c hz2 (ccOf φ) (cc_sq φ) δ (cc_moves h.ok.im φ)
  obtain ⟨z, ⟨N1, fN1, hz1⟩, hzc⟩ := glob_cob _ hL hact c hz2 ⟨N, hN.1, hfac⟩ hB2
  have := fd_sup fN1 h.ok.tr.1
  obtain ⟨N2, fN2, hle, hnml⟩ := exists_normal (N1 ⊔ F)
  have hC1 : C1S F (fun _ => True) z := ⟨N2, ⟨fN2, ⟨le_sup_right.trans hle, fun g _ k hk => hnml g k hk⟩,
    fun P _ hS => absurd trivial hS⟩, fun g hg u hu => hz1 g hg u ⟨hu.1, Gal_anti (le_sup_left.trans hle) hu.2⟩⟩
  obtain ⟨ρ₁, h1, -, h3⟩ := hOK p δ s F A J h.p7 h.ok h.complete₅ h.fin h.jj (fun _ => True) r σ c z h.lift
    (fun P _ hS => absurd trivial hS) hov hsec hdef hC1 (fun g hg k hk => by rw [hzc g hg k hk, d1, d1, hadm g hg])
  exact ⟨ρ₁, h1, h3⟩
end
end ArtinGaloisProofs.QuadraticCharacterAdjoint
