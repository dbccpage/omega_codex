import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.SkyscraperProducts
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.AffineKummerCovers
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
theorem h1b_fn_comp {X Y Z : SmallScheme₂} (a : X ⟶ Y) (b : Y ⟶ Z) (t : Γ(Z, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp only [fn, Scheme.Hom.comp_appTop]; rfl
theorem h1b_fn_pow {X Y : SmallScheme₂} (a : X ⟶ Y) (t : Γ(Y, ⊤)) (n : ℕ) : fn a (t ^ n) = fn a t ^ n :=
  map_pow a.appTop.hom t n
section geo
variable {Ω : Type} [Field Ω] {A : SmallScheme₂} {f : A ⟶ Sp Ω} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t)
include h
theorem h1b_A_affine : IsAffine A := by
  have := h.isAffineHom
  exact isAffine_of_isAffineHom f
theorem h1b_iso : ∃ e : A ⟶ Sp (Polynomial Ω), IsIso e := by
  have h' := isA1_spec Ω
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := h' A f (fun _ => t)
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := h _ (specMapOfRingHom₂ (algebraMap Ω (Polynomial Ω)))
    (fun _ => (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)
  have e1 : a ≫ b = 𝟙 A := by
    obtain ⟨c, -, hc⟩ := h A f (fun _ => t)
    rw [hc (a ≫ b) ⟨by simp [hb1, ha1], fun _ => by rw [h1b_fn_comp, hb2 (), ha2 ()]⟩,
      hc (𝟙 A) ⟨by simp, fun _ => by simp [fn]⟩]
  have e2 : b ≫ a = 𝟙 _ := by
    obtain ⟨c, -, hc⟩ := h' _ (specMapOfRingHom₂ (algebraMap Ω (Polynomial Ω)))
      (fun _ => (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv Polynomial.X)
    rw [hc (b ≫ a) ⟨by simp [hb1, ha1], fun _ => by rw [h1b_fn_comp, ha2 (), hb2 ()]⟩,
      hc (𝟙 _) ⟨by simp, fun _ => by simp [fn]⟩]
  exact ⟨a, ⟨b, e1, e2⟩⟩
variable {G : SmallScheme₂} (j : G ⟶ A) [IsOpenImmersion j] (hj : Set.range j = A.basicOpen t)
include hj
theorem h1b_G_affine : IsAffine G := by
  have := h1b_A_affine h
  have hA : IsAffineOpen (A.basicOpen t) := (isAffineOpen_top A).basicOpen t
  have e := IsOpenImmersion.isoOfRangeEq j (A.basicOpen t).ι (by rw [hj, Scheme.Opens.range_ι])
  have : IsAffine (A.basicOpen t).toScheme := hA
  exact IsAffine.of_isIso e.hom
theorem h1b_lift {T : SmallScheme₂} (g : T ⟶ Sp Ω) (s : Γ(T, ⊤)) (hs : IsUnit s) :
    ∃! a : T ⟶ G, a ≫ j ≫ f = g ∧ fn a (fn j t) = s := by
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ := h T g (fun _ => s)
  have hb2' : fn b t = s := hb2 ()
  have hr : Set.range b ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rw [hj]
    have e : b ⁻¹ᵁ A.basicOpen t = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ (show IsUnit (fn b t) from hb2'.symm ▸ hs)
    have : y ∈ b ⁻¹ᵁ A.basicOpen t := e ▸ trivial
    exact this
  refine ⟨IsOpenImmersion.lift j b hr, ⟨by simp [hb1], ?_⟩, ?_⟩
  · rw [← h1b_fn_comp, IsOpenImmersion.lift_fac, hb2']
  · rintro a ⟨h1, h2⟩
    rw [← cancel_mono j, IsOpenImmersion.lift_fac]
    exact hb (a ≫ j) ⟨by simpa using h1, fun _ => by rw [h1b_fn_comp, h2]⟩
theorem h1b_nonempty : Nonempty G := by
  obtain ⟨a, -, -⟩ := h1b_lift h j hj (𝟙 (Sp Ω)) 1 isUnit_one
  exact ⟨a (IsLocalRing.closedPoint Ω)⟩
theorem h1b_conn : ConnectedSpace G := by
  obtain ⟨e, he⟩ := h1b_iso h
  have := h1b_nonempty h j hj
  have : IsIntegral G := isIntegral_of_isOpenImmersion (j ≫ e)
  infer_instance
theorem h1b_isKum (n : ℕ) (hn : n ≠ 0) (hu : IsUnit (fn j t)) : ∃ π : G ⟶ G, IsKum n π (fn j t) (fn j t) := by
  obtain ⟨π, ⟨hπ1, hπ2⟩, -⟩ := h1b_lift h j hj (j ≫ f) (fn j t ^ n) (hu.pow n)
  refine ⟨π, hπ2.symm, fun T g s hs => ?_⟩
  have hs' : IsUnit s := by
    have : IsUnit (s ^ n) := hs ▸ hu.map g.appTop.hom
    exact (isUnit_pow_iff hn).1 this
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := h1b_lift h j hj (g ≫ j ≫ f) s hs'
  obtain ⟨c, -, hc⟩ := h1b_lift h j hj (g ≫ j ≫ f) (fn g (fn j t)) (hu.map g.appTop.hom)
  refine ⟨a, ⟨?_, ha2⟩, ?_⟩
  · rw [hc g ⟨rfl, rfl⟩]
    refine hc (a ≫ π) ⟨by simp [hπ1, ha1], ?_⟩
    rw [h1b_fn_comp, hπ2, h1b_fn_pow, ha2, hs]
  · rintro a' ⟨h1, h2⟩
    refine ha a' ⟨?_, h2⟩
    rw [← h1, Category.assoc, hπ1]
end geo
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
instance h1b_cstAdd : (cst Λ X).Additive := inferInstanceAs (constantSheaf _ _).Additive
instance preservesColimits_cst : PreservesColimitsOfSize.{0,0} (cst Λ X) := (cstAdj Λ X).leftAdjoint_preservesColimits
instance preservesFiniteColimits_cst : PreservesFiniteColimits (cst Λ X) := PreservesColimitsOfSize.preservesFiniteColimits _
instance preservesFiniteLimits_cst : PreservesFiniteLimits (cst Λ X) := by
  have : PreservesFiniteLimits (Functor.const (X.Etale)ᵒᵖ : ModuleCat.{0} Λ ⥤ _) :=
    preservesFiniteLimits_of_evaluation _ fun d =>
      preservesFiniteLimits_of_natIso (Functor.constCompEvaluationObj _ d).symm
  exact comp_preservesFiniteLimits (Functor.const (X.Etale)ᵒᵖ) (presheafToSheaf _ _)
theorem h1b_card_le {A B C : Type*} [AddCommGroup B] [AddCommGroup C] [Finite A] [Finite C] (f : A → B)
    (g : B →+ C) (h : ∀ b, g b = 0 → ∃ a, f a = b) : Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  classical
  let s : C → B := fun c => if h : ∃ b, g b = c then h.choose else 0
  have hs : ∀ b, g (s (g b)) = g b := fun b => by
    have : ∃ b', g b' = g b := ⟨b, rfl⟩
    simp only [s, dif_pos this]; exact this.choose_spec
  have h2 : ∀ b, ∃ a, f a = b - s (g b) := fun b => h _ (by simp [hs])
  choose a ha using h2
  have inj : Function.Injective fun b => (a b, g b) := by
    intro b b' e
    simp only [Prod.mk.injEq] at e
    have h1 := ha b
    rw [e.1, e.2, ha b'] at h1
    exact (sub_left_inj.1 h1).symm
  exact ⟨Finite.of_injective _ inj, by rw [← Nat.card_prod]; exact Nat.card_le_card_of_injective _ inj⟩
theorem h1b_card_ge {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Finite B] (f : A →+ B)
    (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g) (hz : ∀ a, g (f a) = 0) :
    Nat.card A * Nat.card C ≤ Nat.card B := by
  choose s hs using hg
  have inj : Function.Injective fun p : A × C => f p.1 + s p.2 := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ e
    simp only at e
    have h1 : c = c' := by simpa [hz, hs] using congrArg g e
    subst h1
    have h2 : a = a' := hf (add_right_cancel e)
    rw [h2]
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ inj
section coef
variable (Λ) (l k : ℕ) [hΛ : Coef Λ l k]
def h1b_σ : Λ →+* ZMod l :=
  (ZMod.castHom (dvd_pow_self l hΛ.pos.ne') (ZMod l)).comp (Classical.choice hΛ.iso).toRingHom
abbrev h1b_F : ModuleCat.{0} Λ := (ModuleCat.restrictScalars (h1b_σ Λ l k)).obj (ModuleCat.of (ZMod l) (ZMod l))
include hΛ
variable {Λ l k}
theorem h1b_nat (r : Λ) : ∃ m : ℕ, (m : Λ) = r := by
  obtain ⟨e⟩ := hΛ.iso
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (e r)
  exact ⟨m, e.injective (by simpa using hm)⟩
theorem h1b_finite : Finite Λ := by
  obtain ⟨e⟩ := hΛ.iso
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ hΛ.pr.ne_zero⟩
  exact Finite.of_equiv _ e.symm.toEquiv
theorem h1b_exists_tors (M : Type) [AddCommGroup M] [Module Λ M] (hM : ¬ Subsingleton M) :
    ∃ x : M, x ≠ 0 ∧ l • x = 0 := by
  classical
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have h0 : ∃ i : ℕ, l ^ i • y = 0 := ⟨k, by
    rw [← Nat.cast_smul_eq_nsmul Λ, Tor.tor, zero_smul]⟩
  have hi : Nat.find h0 ≠ 0 := fun e => hy (by simpa [e] using Nat.find_spec h0)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
  refine ⟨l ^ j • y, Nat.find_min h0 (by omega), ?_⟩
  have := Nat.find_spec h0
  rw [hj, Nat.succ_eq_add_one, pow_succ', mul_smul] at this
  exact this
theorem h1b_exists_map (M : ModuleCat.{0} Λ) (x : M) (hx0 : x ≠ 0) (hx : l • x = 0) :
    ∃ φ : (h1b_F Λ l k) →ₗ[Λ] M, Function.Injective φ ∧ φ (1 : ZMod l) = x := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  let f : {f : ℤ →+ M // f l = 0} := ⟨zmultiplesHom M x, by simpa [zmultiplesHom_apply] using hx⟩
  let ψ : ZMod l →+ M := ZMod.lift l f
  have hψ : ∀ m : ℕ, ψ (m : ZMod l) = m • x := fun m => by
    have := ZMod.lift_coe l f (m : ℤ)
    simpa [f, zmultiplesHom_apply] using this
  have h3 : ψ 1 = x := by simpa using hψ 1
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 (fun a ha => by
    by_contra hne
    have h1 : (a⁻¹).val • a = 1 := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]
    have h2 : ψ 1 = 0 := by rw [← h1, map_nsmul, ha, smul_zero]
    exact hx0 (h3.symm.trans h2))
  refine ⟨{ toFun := ψ, map_add' := ψ.map_add, map_smul' := ?_ }, hinj, h3⟩
  intro r a
  obtain ⟨m, rfl⟩ := h1b_nat (k := k) (l := l) r
  exact (congrArg ψ (Nat.cast_smul_eq_nsmul Λ m a)).trans
    ((map_nsmul ψ m a).trans (Nat.cast_smul_eq_nsmul Λ m (ψ a)).symm)
theorem finite_module_devissage (P : ModuleCat.{0} Λ → Prop) (hz : ∀ M : ModuleCat.{0} Λ, Subsingleton M → P M)
    (hext : ∀ S : ShortComplex (ModuleCat.{0} Λ), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (hF : P (h1b_F Λ l k)) (M : ModuleCat.{0} Λ) [Finite M] : P M := by
  induction hc : Nat.card M using Nat.strong_induction_on generalizing M with
  | _ c ih =>
  by_cases hs : Subsingleton M
  · exact hz M hs
  obtain ⟨x, hx0, hx⟩ := h1b_exists_tors (Λ := Λ) (k := k) (l := l) M hs
  obtain ⟨φ, hφ, h1⟩ := h1b_exists_map M x hx0 hx
  let Q : Submodule Λ M := LinearMap.range φ
  let S : ShortComplex (ModuleCat.{0} Λ) := ShortComplex.mk (ModuleCat.ofHom φ) (ModuleCat.ofHom Q.mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero Q).2 ⟨a, rfl⟩))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (Submodule.ker_mkQ Q).symm
      mono_f := (ModuleCat.mono_iff_injective _).2 hφ
      epi_g := (ModuleCat.epi_iff_surjective _).2 Q.mkQ_surjective }
  have hlt : Nat.card (M ⧸ Q) < c := by
    by_contra hlt
    have hb := (Q.mkQ_surjective).bijective_of_nat_card_le (by omega)
    have h0 : Q.mkQ x = Q.mkQ 0 := by
      rw [map_zero]; exact (Submodule.Quotient.mk_eq_zero Q).2 ⟨_, h1⟩
    exact hx0 (hb.1 h0)
  have : Finite (M ⧸ Q) := Finite.of_surjective _ Q.mkQ_surjective
  have : Finite (ModuleCat.of Λ (M ⧸ Q)) := inferInstanceAs (Finite (M ⧸ Q))
  exact hext S hS hF (ih (Nat.card (M ⧸ Q)) hlt (ModuleCat.of Λ (M ⧸ Q)) rfl)
end coef
variable (X) in
abbrev h1b_E (M : ModuleCat.{0} Λ) (n : ℕ) := Ext (one Λ X) ((cst Λ X).obj M) n
theorem h1b_E_zero (M : ModuleCat.{0} Λ) [Subsingleton M] (n : ℕ) : Subsingleton (h1b_E X M n) := by
  have hz : IsZero ((cst Λ X).obj M) := (cst Λ X).map_isZero (ModuleCat.isZero_of_subsingleton M)
  refine ⟨fun a b => ?_⟩
  rw [← Ext.comp_mk₀_id a, ← Ext.comp_mk₀_id b, hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero,
    Ext.comp_zero]
variable (X) in
def h1b_post {M N : ModuleCat.{0} Λ} (a : M ⟶ N) (n : ℕ) : h1b_E X M n →+ h1b_E X N n :=
  AddMonoidHom.mk' (fun x => x.comp (Ext.mk₀ ((cst Λ X).map a)) (add_zero n)) (fun _ _ => Ext.add_comp _ _ _ _)
theorem h1b_exact {S : ShortComplex (ModuleCat.{0} Λ)} (hS : S.ShortExact) (n : ℕ) (x : h1b_E X S.X₂ n)
    (h : h1b_post X S.g n x = 0) : ∃ y, h1b_post X S.f n y = x :=
  Ext.covariant_sequence_exact₂ _ (hS.map_of_exact (cst Λ X)) x h
section coef2
variable {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ
theorem h1b_van (n : ℕ) (hF : Subsingleton (h1b_E X (h1b_F Λ l k) n)) (M : ModuleCat.{0} Λ) [Finite M] :
    Subsingleton (h1b_E X M n) := by
  refine finite_module_devissage (l := l) (k := k) (fun M => Subsingleton (h1b_E X M n)) (fun M hM => h1b_E_zero M n)
    (fun S hS h1 h3 => ?_) hF M
  have key : ∀ x : h1b_E X S.X₂ n, x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := h1b_exact hS n x (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩
theorem h1b_cnt (n : ℕ) (hF : Finite (h1b_E X (h1b_F Λ l k) n) ∧ Nat.card (h1b_E X (h1b_F Λ l k) n) ≤ l)
    (M : ModuleCat.{0} Λ) [hM : Finite M] : Finite (h1b_E X M n) ∧ Nat.card (h1b_E X M n) ≤ Nat.card M := by
  refine finite_module_devissage (l := l) (k := k)
    (fun M => Finite M → Finite (h1b_E X M n) ∧ Nat.card (h1b_E X M n) ≤ Nat.card M)
    (fun M hM hf => ?_) (fun S hS h1 h3 hf => ?_) (fun _ => ?_) M hM
  · have := h1b_E_zero (X := X) M n
    exact ⟨inferInstance, (Finite.card_le_one_iff_subsingleton.2 this).trans Nat.card_pos⟩
  · have := hS.mono_f
    have := hS.epi_g
    have inj := (ModuleCat.mono_iff_injective S.f).1 inferInstance
    have surj := (ModuleCat.epi_iff_surjective S.g).1 inferInstance
    have f1 : Finite S.X₁ := Finite.of_injective _ inj
    have f3 : Finite S.X₃ := Finite.of_surjective _ surj
    obtain ⟨fa, ca⟩ := h1 f1
    obtain ⟨fc, cc⟩ := h3 f3
    obtain ⟨fb, cb⟩ := h1b_card_le (h1b_post X S.f n) (h1b_post X S.g n) (h1b_exact hS n)
    have cm := h1b_card_ge S.f.hom.toAddMonoidHom S.g.hom.toAddMonoidHom inj surj (fun a => by simp)
    exact ⟨fb, cb.trans ((Nat.mul_le_mul ca cc).trans cm)⟩
  · refine ⟨hF.1, hF.2.trans (le_of_eq ?_)⟩
    exact (Nat.card_zmod l).symm
end coef2
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
section fg
variable (M : ModuleCat.{0} Λ)
abbrev h1b_J := {N : Submodule Λ M // N.FG}
instance : IsDirected (h1b_J M) (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊔ b.1, a.2.sup b.2⟩, le_sup_left (a := a.1), le_sup_right (a := a.1)⟩⟩
instance : Nonempty (h1b_J M) := ⟨⟨⊥, Submodule.fg_bot⟩⟩
instance : IsFiltered (h1b_J M) := isFiltered_of_directed_le_nonempty _
def h1b_D : h1b_J M ⥤ ModuleCat.{0} Λ where
  obj N := ModuleCat.of Λ N.1
  map h := ModuleCat.ofHom (Submodule.inclusion (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl
def h1b_C : Cocone (h1b_D M) where
  pt := M
  ι := { app := fun N => ModuleCat.ofHom N.1.subtype
         naturality := fun _ _ _ => rfl }
variable {M}
def fgSpanSingleton (x : M) : h1b_J M := ⟨Submodule.span Λ {x}, Submodule.fg_span_singleton x⟩
theorem h1b_mem (x : M) : x ∈ (fgSpanSingleton x).1 := Submodule.mem_span_singleton_self x
theorem h1b_val (s : Cocone (h1b_D M)) (N : h1b_J M) (y : M) (hy : y ∈ N.1) :
    s.ι.app N (⟨y, hy⟩ : N.1) = s.ι.app (fgSpanSingleton y) (⟨y, h1b_mem y⟩ : (fgSpanSingleton y).1) := by
  have hle : fgSpanSingleton y ≤ N := (Submodule.span_singleton_le_iff_mem y N.1).2 hy
  have := s.w (homOfLE hle)
  exact (congrArg (fun m => m.hom (⟨y, h1b_mem y⟩ : (fgSpanSingleton y).1)) this).symm ▸ rfl
def fgSubmodulesIsColimit : IsColimit (h1b_C M) where
  desc s := ModuleCat.ofHom
    { toFun := fun x => s.ι.app (fgSpanSingleton x) (⟨x, h1b_mem x⟩ : (fgSpanSingleton x).1)
      map_add' := fun x y => by
        let N : h1b_J M := ⟨(fgSpanSingleton x).1 ⊔ (fgSpanSingleton y).1, (fgSpanSingleton x).2.sup (fgSpanSingleton y).2⟩
        have hx : x ∈ N.1 := Submodule.mem_sup_left (h1b_mem x)
        have hy : y ∈ N.1 := Submodule.mem_sup_right (h1b_mem y)
        rw [← h1b_val s N (x + y) (N.1.add_mem hx hy), ← h1b_val s N x hx, ← h1b_val s N y hy]
        exact map_add (s.ι.app N).hom (show (h1b_D M).obj N from (⟨x, hx⟩ : N.1))
          (show (h1b_D M).obj N from (⟨y, hy⟩ : N.1))
      map_smul' := fun r x => by
        let N := fgSpanSingleton x
        rw [← h1b_val s N (r • x) (N.1.smul_mem r (h1b_mem x)), RingHom.id_apply]
        exact map_smul (s.ι.app N).hom r (show (h1b_D M).obj N from (⟨x, h1b_mem x⟩ : N.1)) }
  fac s N := by
    ext y
    exact (h1b_val s N y.1 y.2).symm
  uniq s m hm := by
    ext x
    have := hm (fgSpanSingleton x)
    exact (congrArg (fun m => m.hom (⟨x, h1b_mem x⟩ : (fgSpanSingleton x).1)) this)
end fg
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {l k : ℕ}
def h1b_isoE {P F G : Sh Λ X} (e : F ≅ G) (n : ℕ) : Ext P F n ≃ Ext P G n where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun x := x.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by simp [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.comp_mk₀_id]
  right_inv x := by simp [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.comp_mk₀_id]
variable [hΛ : Coef Λ l k]
include hΛ
theorem h1b_colim [IsQuasiCompactSeparated X] (M : ModuleCat.{0} Λ) (n : ℤ) (x : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n) :
    ∃ (M₀ : ModuleCat.{0} Λ) (_ : Finite M₀) (a : M₀ ⟶ M) (y : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M₀)) n),
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).act y n = x := by
  obtain ⟨N, y, hy⟩ := colim_surj (h1b_D M ⋙ cst Λ X) ((cst Λ X).mapCocone (h1b_C M))
    (isColimitOfPreserves (cst Λ X) fgSubmodulesIsColimit) n x
  have := h1b_finite (Λ := Λ) (l := l) (k := k)
  have : Module.Finite Λ N.1 := Module.Finite.iff_fg.2 N.2
  exact ⟨ModuleCat.of Λ N.1, Module.finite_of_finite Λ, ModuleCat.ofHom N.1.subtype, y, hy⟩
variable (Λ) in
theorem h1b_tr (X : SmallScheme₂) (n : ℕ) : Nonempty (EtaleHypercohomology (done (ZMod l) X) n ≃ h1b_E X (h1b_F Λ l k) n) := by
  let σ := h1b_σ Λ l k
  let e := (constRestrictScalarsIso σ X).app (ModuleCat.of (ZMod l) (ZMod l))
  exact ⟨(extEquiv (one (ZMod l) X) (one (ZMod l) X) n).symm.toEquiv.trans
    ((Equiv.ofBijective _ (bijective_ext_restrictScalars σ (one (ZMod l) X) n)).trans (h1b_isoE e n))⟩
theorem nonempty_HH_cst_equiv (M : ModuleCat.{0} Λ) (n : ℕ) : Nonempty (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n ≃ h1b_E X M n) :=
  ⟨(extEquiv (one Λ X) ((cst Λ X).obj M) n).symm.toEquiv⟩
theorem h1b_van' [IsQuasiCompactSeparated X] (n : ℕ) (hF : Subsingleton (EtaleHypercohomology (done (ZMod l) X) n)) (M : ModuleCat.{0} Λ) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n) := by
  obtain ⟨e⟩ := h1b_tr (l := l) (k := k) Λ X n
  have h1 : Subsingleton (h1b_E X (h1b_F Λ l k) n) := Equiv.subsingleton e.symm
  have key : ∀ x : EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) n, x = 0 := fun x => by
    obtain ⟨M₀, _, a, y, rfl⟩ := h1b_colim (l := l) (k := k) M n x
    obtain ⟨e₀⟩ := nonempty_HH_cst_equiv (l := l) (k := k) (X := X) M₀ n
    have h2 := h1b_van (l := l) (k := k) n h1 M₀
    have h3 : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M₀)) n) := Equiv.subsingleton e₀
    rw [Subsingleton.elim y 0]
    exact ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map ((cst Λ X).map a))).actLinearMap n n (by simp)).map_zero
  exact ⟨fun a b => (key a).trans (key b).symm⟩
theorem h1b_cnt' (hF : Finite (EtaleHypercohomology (done (ZMod l) X) 1) ∧ Nat.card (EtaleHypercohomology (done (ZMod l) X) 1) ≤ l)
    (M : ModuleCat.{0} Λ) [Finite M] : Finite (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) 1) ∧
      Nat.card (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) 1) ≤ Nat.card M := by
  obtain ⟨e⟩ := h1b_tr (l := l) (k := k) Λ X 1
  obtain ⟨e₀⟩ := nonempty_HH_cst_equiv (l := l) (k := k) (X := X) M 1
  have := hF.1
  have h1 : Finite (h1b_E X (h1b_F Λ l k) 1) := Finite.of_equiv _ e
  obtain ⟨h2, h3⟩ := h1b_cnt (l := l) (k := k) (X := X) 1 ⟨h1, (Nat.card_congr e).symm.le.trans hF.2⟩ M
  exact ⟨Finite.of_equiv _ e₀.symm, (Nat.card_congr e₀).le.trans h3⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y S S' : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k]
include hΛ
section h1
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hl : (l : Ω) ≠ 0) {A : SmallScheme₂} {f : A ⟶ Sp Ω} {t : Γ(A, ⊤)} (h : IsAffineLineOver f t)
  (M : ModuleCat.{0} Λ)
include hl h
theorem subsingleton_cohomology_const_affineLine (n : ℤ) (hn : 0 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ A).obj ((cst Λ A).obj M)) n) := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have := h1b_A_affine h
  have : IsQuasiCompactSeparated A := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  exact h1b_van' m (subsingleton_cohomology_zmod_affineLine hl h _ hn) M
variable {G : SmallScheme₂} (j : G ⟶ A) [IsOpenImmersion j] (hj : Set.range j = A.basicOpen t)
include hj
theorem subsingleton_cohomology_const_Gm (n : ℤ) (hn : 1 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ G).obj ((cst Λ G).obj M)) n) := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have := h1b_G_affine h j hj
  have : IsQuasiCompactSeparated G := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  exact h1b_van' m (subsingleton_cohomology_zmod_Gm hl h j hj _ hn) M
theorem bijective_kap_act_const_Gm {ζ : Γ(G, ⊤)} (hζ : Prim (l ^ k) ζ) (hu : IsUnit (fn j t)) :
    Function.Bijective fun c : EtaleHypercohomology ((singleTerm₂ Λ G).obj ((cst Λ G).obj M)) 0 => (kap (l ^ k) hζ hu _).act c 1 := by
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have := h1b_G_affine h j hj
  have : IsQuasiCompactSeparated G := IsQuasiCompactSeparated.of_isAffine
  have hne := h1b_nonempty h j hj
  have hcn := h1b_conn h j hj
  obtain ⟨π, hπ⟩ := h1b_isKum h j hj (l ^ k) (pow_ne_zero _ hΛ.pr.ne_zero) hu
  have inj : ∀ N : ModuleCat.{0} Λ, Function.Injective
      fun c : EtaleHypercohomology ((singleTerm₂ Λ G).obj ((cst Λ G).obj N)) 0 => (kap (l ^ k) hζ hu _).act c 1 :=
    fun N => kap_inj hζ hu hπ N
  have fin : ∀ (N : ModuleCat.{0} Λ) [Finite N], Function.Bijective
      fun c : EtaleHypercohomology ((singleTerm₂ Λ G).obj ((cst Λ G).obj N)) 0 => (kap (l ^ k) hζ hu _).act c 1 := by
    intro N _
    obtain ⟨f1, c1⟩ := h1b_cnt' (card_cohomology_one_zmod_Gm_le hl h j hj) N
    refine (inj N).bijective_of_nat_card_le (c1.trans ?_)
    obtain ⟨p⟩ := hne
    have f2 : Finite (EtaleHypercohomology ((singleTerm₂ Λ G).obj ((cst Λ G).obj N)) 0) := Finite.of_injective _ (inj N)
    exact Nat.card_le_card_of_injective (fun c => (lcEquiv G N).symm (LocallyConstant.const G c))
      (fun a b e => by
        have := congrArg (fun q => q p) ((lcEquiv G N).symm.injective e)
        simpa using this)
  refine ⟨inj M, fun x => ?_⟩
  obtain ⟨M₀, _, a, y, rfl⟩ := h1b_colim (l := l) (k := k) M 1 x
  obtain ⟨b, rfl⟩ := (fin M₀).2 y
  let φ := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ G).map ((cst Λ G).map a))
  have e := kap_nat hζ hu φ hζ hu (by simp [fn]) (by simp [fn])
  rw [Int.negOnePow_zero, one_smul] at e
  have l1 := DerivedArrowOver.act_act (kap (l ^ k) hζ hu ((singleTerm₂ Λ G).obj ((cst Λ G).obj M))) φ b (Category.comp_id (𝟙 G))
    (a := 0) (b := 1) (d := 1) (by omega) (by omega) (by omega)
  have l2 := DerivedArrowOver.act_act φ (kap (l ^ k) hζ hu ((singleTerm₂ Λ G).obj ((cst Λ G).obj M₀))) b (Category.comp_id (𝟙 G))
    (a := 1) (b := 1) (d := 1) (by omega) (by omega) (by omega)
  exact ⟨φ.act b 0, l1.trans ((congrArg (fun z : DerivedArrowOver (𝟙 G) 1 _ _ => z.act b 1) e).trans l2.symm)⟩
end h1
end EtaleCohomologyTheory
end
end
