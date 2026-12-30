import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ExtendedKummerOperator
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory

theorem cpt_five {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup A₄] [AddCommGroup A₅] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    [AddCommGroup B₅] (g₁ : A₁ →+ A₂) (g₂ : A₂ →+ A₃) (g₃ : A₃ →+ A₄) (g₄ : A₄ →+ A₅)
    (h₁ : B₁ →+ B₂) (h₂ : B₂ →+ B₃) (h₃ : B₃ →+ B₄) (h₄ : B₄ →+ B₅)
    (α₁ : A₁ →+ B₁) (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄) (α₅ : A₅ →+ B₅)
    (c₁ : ∀ x, α₂ (g₁ x) = h₁ (α₁ x)) (c₂ : ∀ x, α₃ (g₂ x) = h₂ (α₂ x)) (c₃ : ∀ x, α₄ (g₃ x) = h₃ (α₃ x))
    (c₄ : ∀ x, α₅ (g₄ x) = h₄ (α₄ x))
    (eA₃ : ∀ x, g₃ x = 0 → ∃ y, g₂ y = x) (eA₄ : ∀ x, g₄ x = 0 → ∃ y, g₃ y = x) (zA : ∀ x, g₂ (g₁ x) = 0)
    (eB₂ : ∀ x, h₂ x = 0 → ∃ y, h₁ y = x) (eB₃ : ∀ x, h₃ x = 0 → ∃ y, h₂ y = x) (zB : ∀ x, h₄ (h₃ x) = 0)
    (s₁ : Function.Surjective α₁) (b₂ : Function.Bijective α₂) (b₄ : Function.Bijective α₄)
    (i₅ : Function.Injective α₅) : Function.Bijective α₃ := by
  constructor
  · refine (injective_iff_map_eq_zero α₃).2 fun x hx => ?_
    have h4 : g₃ x = 0 := b₄.1 (by rw [c₃, hx, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := eA₃ x h4
    have : h₂ (α₂ y) = 0 := by rw [← c₂, hx]
    obtain ⟨z, hz⟩ := eB₂ _ this
    obtain ⟨w, rfl⟩ := s₁ z
    have : y = g₁ w := b₂.1 (by rw [c₁, hz])
    rw [this, zA]
  · intro y
    obtain ⟨x₄, hx₄⟩ := b₄.2 (h₃ y)
    have : g₄ x₄ = 0 := i₅ (by rw [c₄, hx₄, zB, map_zero])
    obtain ⟨x₃, rfl⟩ := eA₄ x₄ this
    have : h₃ (y - α₃ x₃) = 0 := by rw [map_sub, ← c₃, hx₄, sub_self]
    obtain ⟨z, hz⟩ := eB₃ _ this
    obtain ⟨x₂, rfl⟩ := b₂.2 z
    exact ⟨x₃ + g₂ x₂, by rw [map_add, c₂, hz]; abel⟩

variable {Λ : Type} [CommRing Λ] {l k : ℕ} [hΛ : Coef Λ l k]
include hΛ

theorem cpt_int_surj : Function.Surjective (Int.castRingHom Λ) := by
  obtain ⟨e⟩ := hΛ.iso
  intro a
  obtain ⟨A, hA⟩ := ZMod.intCast_surjective (e a)
  exact ⟨A, e.injective (by simp [hA])⟩

theorem cpt_cast_eq_zero (A : ℤ) : (A : Λ) = 0 ↔ ((l ^ k : ℕ) : ℤ) ∣ A := by
  obtain ⟨e⟩ := hΛ.iso
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd A (l ^ k)]
  constructor
  · intro h; rw [← map_intCast e, h, map_zero]
  · intro h; apply e.injective; rw [map_intCast, h, map_zero]

theorem exists_mul_eq_of_annihilator_le₂ (a b : Λ) (h : ∀ r : Λ, r * a = 0 → r * b = 0) : ∃ c, c * a = b := by
  obtain ⟨A, rfl⟩ := cpt_int_surj (Λ := Λ) a
  obtain ⟨B, rfl⟩ := cpt_int_surj (Λ := Λ) b
  simp only [eq_intCast] at h ⊢
  have hn0 : ((l ^ k : ℕ) : ℤ) ≠ 0 := by
    have := hΛ.pr.ne_zero; positivity
  have hDA : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ A := Int.gcd_dvd_left ..
  obtain ⟨q, hq⟩ : ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) ∣ ((l ^ k : ℕ) : ℤ) := Int.gcd_dvd_right ..
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hn0 hq
  have h1 : ((q : ℤ) : Λ) * (A : Λ) = 0 := by
    rw [← Int.cast_mul, cpt_cast_eq_zero]
    obtain ⟨a', ha'⟩ := hDA
    exact ⟨a', by rw [hq]; nth_rw 1 [ha']; ring⟩
  have h2 := h _ h1
  rw [← Int.cast_mul, cpt_cast_eq_zero, hq] at h2
  obtain ⟨c, hc⟩ := h2
  have hB : B = ((Int.gcd A (l ^ k : ℕ) : ℕ) : ℤ) * c := mul_left_cancel₀ hq0 (by rw [hc]; ring)
  refine ⟨((Int.gcdA A (l ^ k : ℕ) * c : ℤ) : Λ), ?_⟩
  rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, cpt_cast_eq_zero]
  refine ⟨-(Int.gcdB A (l ^ k : ℕ) * c), ?_⟩
  rw [hB, Int.gcd_eq_gcd_ab A (l ^ k : ℕ)]; ring

theorem isPrincipalIdealRing_coef : IsPrincipalIdealRing Λ := IsPrincipalIdealRing.of_surjective (Int.castRingHom Λ) cpt_int_surj

theorem cpt_baer : Module.Baer Λ Λ := by
  have := isPrincipalIdealRing_coef (Λ := Λ)
  intro I g
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have haI : a ∈ I := by rw [ha]; exact Submodule.mem_span_singleton_self a
  obtain ⟨c, hc⟩ := exists_mul_eq_of_annihilator_le₂ a (g ⟨a, haI⟩) (fun r hr => by
    have : r • (⟨a, haI⟩ : I) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hr)
    rw [← smul_eq_mul, ← g.map_smul, this, map_zero])
  refine ⟨LinearMap.toSpanSingleton Λ Λ c, fun x hx => ?_⟩
  have hx' := hx
  rw [ha] at hx'
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  have : (⟨r • a, hx⟩ : I) = r • ⟨a, haI⟩ := rfl
  rw [this, g.map_smul, ← hc]
  simp [smul_eq_mul, mul_assoc, mul_comm a c]

theorem cpt_dual_ex {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module Λ M₁]
    [Module Λ M₂] [Module Λ M₃] (f : M₁ →ₗ[Λ] M₂) (g : M₂ →ₗ[Λ] M₃) (hfg : ∀ y, g y = 0 → ∃ x, f x = y)
    (ψ : Module.Dual Λ M₂) (hψ : ∀ x, ψ (f x) = 0) : ∃ φ : Module.Dual Λ M₃, ∀ y, φ (g y) = ψ y := by
  have hk : LinearMap.ker g ≤ LinearMap.ker ψ := fun y hy => by
    obtain ⟨x, rfl⟩ := hfg y hy; exact hψ x
  have hg' : Function.Injective ((LinearMap.ker g).liftQ g le_rfl) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ le_rfl]
  obtain ⟨φ, hφ⟩ := cpt_baer.extension_property _ hg' ((LinearMap.ker g).liftQ ψ hk)
  exact ⟨φ, fun y => by simpa using LinearMap.congr_fun hφ (Submodule.Quotient.mk y)⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂} {l k : ℕ}

def isPerfectPairingFor {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) (B : D Λ X) : Prop := ∀ (i m : ℤ) (h : m + i = e),
  Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J B => (t ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology B i))

theorem cpt_act_act {J K L : D Λ X} {m n i a b d : ℤ} (v : DerivedArrowOver (𝟙 X) m J K) (x : DerivedArrowOver (𝟙 X) n K L) (c : EtaleHypercohomology L i)
    (h₁ h₂ h₃ h₄) : v.act (x.act c a h₁) b h₂ = (v.comp x (𝟙 X) d (Category.id_comp _) h₃).act c b h₄ :=
  DerivedArrowOver.eq_of_ce_eq (by rw [DerivedArrowOver.ce_act_eq_ce_comp v, DerivedArrowOver.ce_act_eq_ce_comp x, DerivedArrowOver.ce_act_eq_ce_comp (v.comp x _ _ _ _), DerivedArrowOver.comp_ce, Category.assoc])

theorem isPerfectPairingFor_iff_of_isCartesianOfDegree {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) {K L : D Λ X} (n : ℤ) (a : DerivedArrowOver (𝟙 X) n K L)
    (ha : a.IsCartesianOfDegree) : isPerfectPairingFor t K ↔ isPerfectPairingFor t L := by
  have key : ∀ (i i' m m' : ℤ) (h : m + i = e) (h' : m' + i' = e) (_ : n + i' = i),
      (Function.Bijective fun v : DerivedArrowOver (𝟙 X) m J K => (t ∘ₗ v.actLinearMap i _ h : Module.Dual Λ (EtaleHypercohomology K i))) ↔
      Function.Bijective fun v : DerivedArrowOver (𝟙 X) m' J L => (t ∘ₗ v.actLinearMap i' _ h' : Module.Dual Λ (EtaleHypercohomology L i')) :=
    fun i i' m m' h h' h'' => cpt_transfer _ _ _ (ha.bij (𝟙 X) (𝟙 X) (Category.id_comp _) m m' (by omega) J)
      (a.actLinearMap i' i h'') (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ha).acyc i' i h'')
      fun v c => congrArg t (cpt_act_act v a c _ _ _ _)
  exact ⟨fun H i m h => (key (n + i) i (m - n) m (by omega) h rfl).1 (H _ _ _),
    fun H i m h => (key i (i - n) m (m + n) h (by omega) (by omega)).2 (H _ _ _)⟩

def cpt_rc (J : D Λ X) {K L : D Λ X} {n : ℤ} (a : DerivedArrowOver (𝟙 X) n K L) (m m' : ℤ) (h : m + n = m') :
    DerivedArrowOver (𝟙 X) m J K →+ DerivedArrowOver (𝟙 X) m' J L :=
  AddMonoidHom.mk' (fun v => v.comp a (𝟙 X) m' (Category.id_comp _) h) fun _ _ => DerivedArrowOver.add_comp _ _ _ _ _

def homCohomologyPairing {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) (B : D Λ X) (i m : ℤ) (h : m + i = e) :
    DerivedArrowOver (𝟙 X) m J B →+ Module.Dual Λ (EtaleHypercohomology B i) :=
  AddMonoidHom.mk' (fun v => t ∘ₗ v.actLinearMap i _ h) fun v w => LinearMap.ext fun c =>
    (congrArg t (DerivedArrowOver.add_act v w c h)).trans (map_add t _ _)

theorem comp_comp_eq_zero_of_comp_eq_zero {J K L M : D Λ X} {m n n' : ℤ} (v : DerivedArrowOver (𝟙 X) m J K) (a : DerivedArrowOver (𝟙 X) n K L) (b : DerivedArrowOver (𝟙 X) n' L M)
    {d x y : ℤ} (hd : n + n' = d) (h : a.comp b (𝟙 X) d = 0) (h₁ h₂) :
    (v.comp a (𝟙 X) x (Category.id_comp _) h₁).comp b (𝟙 X) y (Category.id_comp _) h₂ = 0 := by
  rw [DerivedArrowOver.comp_assoc v a b _ (Category.id_comp _) _ h₁ hd h₂, h, DerivedArrowOver.comp_zero]

variable [hΛ : Coef Λ l k]
include hΛ

theorem isPerfectPairingFor_of_tri {J : D Λ X} {e : ℤ} (t : EtaleHypercohomology J e →ₗ[Λ] Λ) {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃)
    (h₁ : isPerfectPairingFor t K₁) (h₃ : isPerfectPairingFor t K₃) : isPerfectPairingFor t K₂ := by
  intro i m h
  refine cpt_five (cpt_rc J T.c (m - 1) m (by omega)) (cpt_rc J T.b m m (by omega)) (cpt_rc J T.a m m (by omega))
    (cpt_rc J T.c m (m + 1) rfl) (T.c.actLinearMap i (i + 1) (by omega)).dualMap.toAddMonoidHom
    (T.b.actLinearMap i i (by omega)).dualMap.toAddMonoidHom (T.a.actLinearMap i i (by omega)).dualMap.toAddMonoidHom
    (T.c.actLinearMap (i - 1) i (by omega)).dualMap.toAddMonoidHom
    (homCohomologyPairing t K₁ (i + 1) (m - 1) (by omega)) (homCohomologyPairing t K₃ i m h) (homCohomologyPairing t K₂ i m h) (homCohomologyPairing t K₁ i m h)
    (homCohomologyPairing t K₃ (i - 1) (m + 1) (by omega))
    (fun v => LinearMap.ext fun c => congrArg t (cpt_act_act v _ c _ _ _ _).symm)
    (fun v => LinearMap.ext fun c => congrArg t (cpt_act_act v _ c _ _ _ _).symm)
    (fun v => LinearMap.ext fun c => congrArg t (cpt_act_act v _ c _ _ _ _).symm)
    (fun v => LinearMap.ext fun c => congrArg t (cpt_act_act v _ c _ _ _ _).symm)
    (fun x hx => T.hom_pullback_exact_two (𝟙 X) m J x hx) (fun x hx => T.hom_pullback_exact_one (𝟙 X) m (m + 1) rfl J x hx)
    (fun x => comp_comp_eq_zero_of_comp_eq_zero x T.c T.b (add_zero 1) T.c_b _ _) (fun x hx => ?_) (fun x hx => ?_) (fun x => ?_)
    (h₁ _ _ _).2 (h₃ _ _ _) (h₁ _ _ _) (h₃ _ _ _).1
  · obtain ⟨φ, hφ⟩ := cpt_dual_ex (T.b.actLinearMap i i (by omega)) (T.c.actLinearMap i (i + 1) (by omega)) (fun y hy => by
      obtain ⟨z, hz⟩ := T.ex₃ i (i + 1) (by omega) _ y ((DerivedArrowOver.act_id_map _ _ (by omega)).symm.trans hy)
      exact ⟨z, (DerivedArrowOver.act_id_map _ _ (by omega)).trans hz⟩) x (LinearMap.congr_fun hx)
    exact ⟨φ, LinearMap.ext hφ⟩
  · obtain ⟨φ, hφ⟩ := cpt_dual_ex (T.a.actLinearMap i i (by omega)) (T.b.actLinearMap i i (by omega)) (fun y hy => by
      obtain ⟨z, hz⟩ := T.ex₂ i _ y ((DerivedArrowOver.act_id_map _ _ (by omega)).symm.trans hy)
      exact ⟨z, (DerivedArrowOver.act_id_map _ _ (by omega)).trans hz⟩) x (LinearMap.congr_fun hx)
    exact ⟨φ, LinearMap.ext hφ⟩
  · refine LinearMap.ext fun c => ?_
    show x (T.a.act (T.c.act c i (by omega)) i (by omega)) = 0
    rw [cpt_act_act T.a T.c c _ _ (zero_add 1) (by omega), T.a_c, DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.zero_comp, map_zero]

variable {κ : Type} [Field κ] [IsAlgClosed κ]
omit hΛ in
def cpt_ev (κ : Type) [Field κ] (M : ModuleCat.{0} Λ) :
    EtaleHypercohomology ((singleTerm₂ Λ (Sp κ)).obj ((cst Λ (Sp κ)).obj M)) 0 →ₗ[Λ] M :=
  (LocallyConstant.evalₗ Λ (default : Sp κ)) ∘ₗ (lcEquiv (Sp κ) M).toLinearMap

omit hΛ [IsAlgClosed κ] in
theorem cpt_ev_bij (M : ModuleCat.{0} Λ) : Function.Bijective (cpt_ev κ M) := by
  refine Function.Bijective.comp (g := LocallyConstant.evalₗ Λ (default : Sp κ)) ⟨fun a b h => ?_, fun y => ?_⟩
    (lcEquiv (Sp κ) M).bijective
  · ext x; rw [Subsingleton.elim x default]; exact h
  · exact ⟨LocallyConstant.const _ y, rfl⟩

theorem cpt_inj_one : Injective (one Λ (Sp κ)) := by
  have := cst_isEquivalence (Λ := Λ) (Ω := κ)
  have h1 : Module.Injective Λ Λ := (cpt_baer (Λ := Λ)).injective
  have h2 : Injective (ModuleCat.of Λ Λ) := Module.injective_object_of_injective_module Λ Λ
  exact ((cst Λ (Sp κ)).asEquivalence.map_injective_iff _).2 h2

omit hΛ in
theorem cpt_cst_bij (M N : ModuleCat.{0} Λ) : Function.Bijective fun a : M ⟶ N =>
    DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp κ)).map ((cst Λ (Sp κ)).map a)) := by
  have := cst_isEquivalence (Λ := Λ) (Ω := κ)
  simp only [← extEquiv_mk₀]
  exact (extEquiv _ _ 0).bijective.comp ((Abelian.Ext.mk₀_bijective _ _).comp
    ((Functor.FullyFaithful.ofFullyFaithful (cst Λ (Sp κ))).map_bijective M N))

theorem isPerfectPairingFor_cst (M : ModuleCat.{0} Λ) :
    isPerfectPairingFor (cpt_ev κ (ModuleCat.of Λ Λ)) ((singleTerm₂ Λ (Sp κ)).obj ((cst Λ (Sp κ)).obj M)) := by
  intro i m h
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have := (isLE_iff_hypercohomology ((singleTerm₂ Λ (Sp κ)).obj ((cst Λ (Sp κ)).obj M)) 0).1 inferInstance i (by omega)
    exact ⟨fun v w _ => (DerivedArrowOver.eq_zero_of_le v 0 0 (by omega)).trans (DerivedArrowOver.eq_zero_of_le w 0 0 (by omega)).symm,
      fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain rfl : i = 0 := by omega
    let E := LinearEquiv.ofBijective _ (cpt_ev_bij (κ := κ) M)
    refine (cpt_transfer (fun a : M ⟶ ModuleCat.of Λ Λ => (a.hom : Module.Dual Λ M)) _ _ (cpt_cst_bij M _)
      _ (cpt_ev_bij M) fun a c => ?_).1 ModuleCat.hom_bijective
    exact (lcEquiv_map a c _).symm
  · have := (isGE_iff_hypercohomology ((singleTerm₂ Λ (Sp κ)).obj ((cst Λ (Sp κ)).obj M)) 0).1 inferInstance i (by omega)
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = ((n + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
    have := cpt_inj_one (Λ := Λ) (κ := κ)
    have z : ∀ v : DerivedArrowOver (𝟙 (Sp κ)) ((n + 1 : ℕ) : ℤ) (done Λ _) ((singleTerm₂ Λ (Sp κ)).obj ((cst Λ (Sp κ)).obj M)),
        v = 0 := fun v => by
      obtain ⟨x, rfl⟩ := (extEquiv _ _ (n + 1)).surjective v
      rw [Abelian.Ext.eq_zero_of_injective x, map_zero]
    exact ⟨fun v w _ => (z v).trans (z w).symm, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

theorem isPerfectPairingFor_point_of_isGE_of_isLE (B : D Λ (Sp κ)) (a b : ℤ) [B.IsGE a] [B.IsLE b] : isPerfectPairingFor (cpt_ev κ (ModuleCat.of Λ Λ)) B := by
  refine devissage_bounded _ (fun n a ha => isPerfectPairingFor_iff_of_isCartesianOfDegree _ n a ha) (fun T => isPerfectPairingFor_of_tri _ T) (fun F => ?_) B a b
  have := cst_isEquivalence (Λ := Λ) (Ω := κ)
  exact (isPerfectPairingFor_iff_of_isCartesianOfDegree _ 0 (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((cst Λ (Sp κ)).objObjPreimageIso F).hom))
    ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)).2 (isPerfectPairingFor_cst _)

theorem cpt_perf_pt {J : D Λ (Sp κ)} {e : DerivedArrowOver (𝟙 (Sp κ)) 0 (done Λ _) J} (he : e.IsCartesianOfDegree) (T : Set (Sp κ)) :
    PerfOn T (cpt_ev κ (ModuleCat.of Λ Λ) ∘ₗ e.actLinearMap 0 0 rfl) := fun B a b _ _ _ i m h =>
  (cpt_transfer _ _ _ (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 he).bij (𝟙 _) (𝟙 _) (Category.id_comp _) m m (zero_add m) B)
    LinearMap.id Function.bijective_id fun v c =>
      congrArg (cpt_ev κ (ModuleCat.of Λ Λ)) (cpt_act_act e v c _ _ _ _)).2 (isPerfectPairingFor_point_of_isGE_of_isLE B a b i m h)

end EtaleCohomologyTheory
end
end
