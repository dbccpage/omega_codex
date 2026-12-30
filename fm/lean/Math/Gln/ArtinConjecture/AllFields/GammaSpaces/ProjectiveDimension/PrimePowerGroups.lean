import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.ModuleDiagrams
open CategoryTheory Limits Abelian
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

lemma ext_one_iff {A : Type 1} [Category.{0} A] [Abelian A] {S : ShortComplex A} (hS : S.ShortExact) [Projective S.X₂] (M : A) :
    Subsingleton (Ext.{1} S.X₃ M 1) ↔ ∀ a : S.X₁ ⟶ M, ∃ b, S.f ≫ b = a := by
  refine ⟨fun _ a => ?_, fun h => subsingleton_of_forall_eq 0 fun x => ?_⟩
  · obtain ⟨b, hb⟩ := Ext.contravariant_sequence_exact₁.{1} hS M (Ext.mk₀ a) (n₁ := 1) rfl (Subsingleton.elim _ _)
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    exact ⟨b, (Ext.mk₀_bijective.{1} _ _).1 (by simpa using hb)⟩
  · obtain ⟨a, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x (Ext.eq_zero_of_projective _) (n₀ := 0) rfl
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    obtain ⟨b, rfl⟩ := h a
    rw [← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

lemma exists_pres {A : Type 1} [Category.{0} A] [Abelian A] [EnoughProjectives A] (Z : A) :
    ∃ S : ShortComplex A, S.ShortExact ∧ Projective S.X₂ ∧ S.X₃ = Z := ⟨_, shortExact_ker (Projective.π Z), Projective.projective_over Z, rfl⟩

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {Γ : Type} [Group Γ] [Fintype Γ]

variable (k) in
lemma sub_one_pow {E : Type} [Ring E] [Algebra k E] (s : E) (n : ℕ) : (s - 1) ^ p ^ n = s ^ p ^ n - 1 := by
  simpa using congrArg (Polynomial.aeval s) (sub_pow_char_pow (p := p) (Polynomial.X : Polynomial k) 1 n)

variable (k) in
lemma geom_eq {E : Type} [Ring E] [Algebra k E] (s : E) (n : ℕ) : ∑ j ∈ Finset.range (p ^ n), s ^ j = (s - 1) ^ (p ^ n - 1) := by
  have : ∑ j ∈ Finset.range (p ^ n), (Polynomial.X : Polynomial k) ^ j = (Polynomial.X - 1) ^ (p ^ n - 1) := by
    refine mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero 1) ?_
    rw [map_one, geom_sum_mul, pow_sub_one_mul (NeZero.ne _), sub_one_pow k]
  simpa using congrArg (Polynomial.aeval s) this

lemma sum_cyclic {M : Type} [AddCommMonoid M] {g : Γ} (gen : ∀ x, x ∈ Subgroup.zpowers g) (f : Γ → M) :
    ∑ x, f x = ∑ j ∈ Finset.range (orderOf g), f (g ^ j) := by
  classical
  rw [← IsCyclic.image_range_orderOf gen, Finset.sum_image]
  simpa using pow_injOn_Iio_orderOf

lemma devissage (hΓ : IsPGroup p Γ) (P : RepresentationDiagram k Γ → Prop) (triv : ∀ M, (∀ g x, rho M g x = x) → P M)
    (ext : ∀ S : ShortComplex (RepresentationDiagram k Γ), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) (M) : P M := by
  suffices ∀ H : Subgroup Γ, H.Normal → ∀ M, H ≤ MonoidHom.ker (rho M) → P M from this ⊥ inferInstance M bot_le
  intro H
  induction H using WellFoundedGT.induction with | _ H ih
  intro _
  rcases subsingleton_or_nontrivial (Γ ⧸ H) with h | h
  · exact fun M hM => triv M fun g => LinearMap.congr_fun (show rho M g = 1 from hM ((QuotientGroup.eq_one_iff g).1 (h.elim _ _)))
  obtain ⟨z, hz, ne⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).1 (hΓ.to_quotient H).center_nontrivial
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  suffices ∀ (n : ℕ) M, (rho M z - 1) ^ n = 0 → H ≤ MonoidHom.ker (rho M) → P M by
    obtain ⟨n, hn⟩ := hΓ z
    exact fun M => this (p ^ n) M (by rw [sub_one_pow k, ← map_pow, hn, map_one, sub_self])
  intro n
  induction n with
  | zero => exact fun M h _ => triv M fun g x => (LinearMap.congr_fun h _).trans (LinearMap.congr_fun h x).symm
  | succ n ihn =>
    intro M hn hM
    let T := rho M z - 1
    have c (g x) : T (rho M g x) = rho M g (T x) := by
      simpa [T] using congrArg (QuotientGroup.lift H (rho M) hM · x) (Subgroup.mem_center_iff.1 hz g).symm
    let K := (rho M).subrepresentation (LinearMap.ker T) fun g x (hx : T x = 0) => by simp [c, hx]
    let R := (rho M).subrepresentation (LinearMap.range T) (by rintro g _ ⟨x, rfl⟩; exact ⟨_, c g x⟩)
    have tr {g} (hg : g ∈ H) (x) : rho M g x = x := LinearMap.congr_fun (show rho M g = 1 from hM hg) x
    have hR : (R z - 1) ^ n = 0 := by
      have this (m : ℕ) (x) : (((R z - 1) ^ m) x).1 = (T ^ m) x.1 := by
        induction m generalizing x with
        | zero => rfl
        | succ m ih => rw [pow_succ, pow_succ]; exact ih _
      ext ⟨_, x, rfl⟩
      rw [pow_succ] at hn
      exact (this n _).trans (LinearMap.congr_fun hn x)
    refine ext _ (shortExact_of_lm (homMk (Z := ofRep K) (W := M) (LinearMap.ker T).subtype fun _ _ => rfl)
      (homMk (W := ofRep R) T.rangeRestrict fun g x => Subtype.ext (c g x))
      (show Function.Exact (LinearMap.ker T).subtype T.rangeRestrict by simp [LinearMap.exact_iff, -Submodule.coe_subtype])
      Subtype.val_injective T.surjective_rangeRestrict) ?_ ?_
    · exact ih (MonoidHom.ker K) (SetLike.lt_iff_le_and_exists.2 ⟨fun g hg => LinearMap.ext fun x => Subtype.ext (tr hg x.1), z,
        LinearMap.ext fun x => Subtype.ext (sub_eq_zero.1 x.2), mt (QuotientGroup.eq_one_iff z).2 ne⟩) inferInstance _ fun _ h => h
    · exact ihn _ hR fun g hg => LinearMap.ext fun x => Subtype.ext (tr hg x.1)

def aug (M : RepresentationDiagram k Γ) : Submodule k (und M) := LinearMap.range (∑ g, (rho M g - 1) ∘ₗ LinearMap.proj (φ := fun _ : Γ => und M) g)

lemma mem_aug {M : RepresentationDiagram k Γ} {x} : x ∈ aug M ↔ ∃ y : Γ → und M, ∑ g, (rho M g (y g) - y g) = x := by simp [aug]

lemma sub_mem_aug (M : RepresentationDiagram k Γ) (g x) : rho M g x - x ∈ aug M := by
  classical
  exact mem_aug.2 ⟨Pi.single g x, by rw [Finset.sum_eq_single g] <;> simp +contextual⟩

theorem projective_of_aug (hΓ : IsPGroup p Γ) {S : ShortComplex (RepresentationDiagram k Γ)} (hS : S.ShortExact) [Projective S.X₂]
    (h : ∀ x, lm S.f x ∈ aug S.X₂ → x ∈ aug S.X₁) : Projective S.X₃ := by
  refine projective_iff_subsingleton_ext_one.{1}.2 (devissage hΓ (fun M => Subsingleton (Ext.{1} S.X₃ M 1)) (fun M hM => ?_) fun T hT _ _ => ?_)
  · refine (ext_one_iff hS M).2 fun a => ?_
    let f := (aug S.X₂).mkQ ∘ₗ lm S.f
    have le : LinearMap.ker f ≤ LinearMap.ker (lm a) := fun x hx => by
      obtain ⟨y, rfl⟩ := mem_aug.1 (h x (by simpa [f] using hx))
      simp [hM]
    obtain ⟨r, hr⟩ := ((LinearMap.ker f).liftQ f le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    let b := (LinearMap.ker f).liftQ _ le
    exact ⟨homMk (b ∘ₗ r ∘ₗ (aug S.X₂).mkQ) fun g x =>
      (congrArg (b ∘ₗ r) ((Submodule.Quotient.eq _).2 (sub_mem_aug _ g x))).trans (hM g _).symm,
      lm_ext fun x => congrArg b (LinearMap.congr_fun hr (Submodule.Quotient.mk x))⟩
  · refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ _ hT x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, Ext.zero_comp]

theorem projective_of_trivial (hΓ : IsPGroup p Γ) (Z : RepresentationDiagram k Γ) (h : Subsingleton (Ext.{1} Z ((Functor.const _).obj (.of k k)) 1)) :
    Projective Z := by
  obtain ⟨S, hS, _, rfl⟩ := exists_pres Z
  refine projective_of_aug hΓ hS fun x hx => (Submodule.Quotient.mk_eq_zero _).1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_)
  obtain ⟨b, hb⟩ := (ext_one_iff hS _).1 h
    (homMk (l ∘ₗ (aug S.X₁).mkQ :) fun g x => congrArg l ((Submodule.Quotient.eq _).2 (sub_mem_aug _ g x)))
  obtain ⟨y, hy⟩ := mem_aug.1 hx
  have : lm b (lm S.f x) = 0 := by
    rw [← hy, map_sum]
    exact Finset.sum_eq_zero fun g _ => by rw [map_sub, lm_rho]; exact sub_self _
  exact (congrArg (lm · x) hb).symm.trans this

theorem projective_restrictScalars (hΓ : IsPGroup p Γ) {k₀ : Type} [Field k₀] (ι : k₀ →+* k) (Z : RepresentationDiagram k Γ) :
    Projective (Z ⋙ ModuleCat.restrictScalars ι) ↔ Projective Z := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS, _, rfl⟩ := exists_pres Z
    have := hS.epi_g
    have := hS.mono_f
    obtain ⟨s, h1, h2⟩ : ∃ s : und S.X₃ →+ und S.X₂, (∀ g x, s (rho _ g x) = rho _ g (s x)) ∧ ∀ x, lm S.g (s x) = x := by
      let e := Functor.whiskerRight S.g (ModuleCat.restrictScalars ι)
      have : Epi e := (NatTrans.epi_iff_epi_app e).2 fun _ => (ModuleCat.epi_iff_surjective _).2 (lm_surjective S.g)
      obtain ⟨s, hs⟩ := h.factors (𝟙 _) e
      exact ⟨(lm s).toAddMonoidHom, lm_rho s, LinearMap.congr_fun (congrArg lm hs)⟩
    refine projective_of_aug hΓ hS fun x hx => ?_
    obtain ⟨y, hy⟩ := mem_aug.1 hx
    choose r hr using fun y => (lm_exact hS (y - s (lm S.g y))).1 (by simp [h2])
    refine mem_aug.2 ⟨fun g => r (y g), lm_injective S.f ?_⟩
    rw [show lm S.f x = lm S.f x - s (lm S.g (lm S.f x)) by simp [(lm_exact hS).apply_apply_eq_zero], ← hy]
    simp [hr, h1]
    abel
  · obtain ⟨θ, hθ⟩ := projective_iff_higman.1 h
    exact projective_iff_higman.2 ⟨((ModuleCat.restrictScalars ι).map (ModuleCat.ofHom θ)).hom, hθ⟩

theorem projective_iff_norm {g : Γ} (hg : orderOf g = p) (gen : ∀ x, x ∈ Subgroup.zpowers g) (Z : RepresentationDiagram k Γ) :
    Projective Z ↔ ∀ x, rho Z g x = x → ∃ y, (∑ j ∈ Finset.range p, rho Z g ^ j) y = x := by
  have nm : ∑ j ∈ Finset.range p, rho Z g ^ j = ∑ γ, rho Z γ := by simp [sum_cyclic gen, hg]
  simp only [nm, LinearMap.sum_apply]
  have dv (M : RepresentationDiagram k Γ) (γ) : ∃ n : ℕ, rho M γ = rho M g ^ n := by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (gen γ)
    exact ⟨n, map_pow _ _ _⟩
  refine ⟨fun h x hx => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθ⟩ := projective_iff_higman.1 h
    have this (γ) : rho Z γ x = x := by
      obtain ⟨n, e⟩ := dv Z γ
      rw [e, Module.End.pow_apply, Function.iterate_fixed hx]
    exact ⟨θ x, by simpa only [this] using hθ x⟩
  · obtain ⟨S, hS, _, rfl⟩ := exists_pres Z
    have := hS.epi_g
    have := hS.mono_f
    refine projective_of_aug (p := p) (.of_card (n := 1) (by rw [← orderOf_eq_card_of_forall_mem_zpowers gen, hg, pow_one])) hS fun x hx => ?_
    obtain ⟨y, hy⟩ : lm S.f x ∈ LinearMap.range (rho S.X₂ g - 1) := by
      obtain ⟨y, hy⟩ := mem_aug.1 hx
      refine hy ▸ sum_mem fun γ _ => ?_
      obtain ⟨n, e⟩ := dv S.X₂ γ
      exact e ▸ ⟨_, LinearMap.congr_fun (mul_geom_sum (rho S.X₂ g) n) (y γ)⟩
    obtain ⟨z, hz⟩ := h (lm S.g y) (by simpa [(lm_exact hS).apply_apply_eq_zero, sub_eq_zero] using congrArg (lm S.g) hy)
    obtain ⟨z, rfl⟩ := lm_surjective S.g z
    obtain ⟨w, hw⟩ := (lm_exact hS (y - ∑ γ, rho _ γ z)).1 (by simp [hz])
    have : ∑ γ, rho _ g (rho _ γ z) = ∑ γ, rho _ γ z := Fintype.sum_equiv (Equiv.mulLeft g) _ _ (by simp)
    obtain rfl : rho _ g w - w = x := lm_injective S.f (by simp [hw, ← hy, this])
    exact sub_mem_aug _ _ _

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
