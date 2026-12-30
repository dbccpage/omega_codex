import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.KoszulRetracts.Retracts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFields.RigidSpaces.Summand
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PerfectComplexOperators
open CategoryTheory _root_.ArtinAllFields.OperatorCalculus IsLocalRing Polynomial
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff equiv_iff bd bd_f HomotopyEnd cl clHom cl_eq)
variable {A B C : Type} {κ : Type*} [CommRing A] [CommRing B] [CommRing C] {Y Y' Y'' : ArtinAllFields.OperatorCalculus.Cx A}

section Weak
variable {H : Type} [Ring H] [Algebra A H] {G G' : Set H} {a b : H}

variable (A) in
def InWeakClosure₂ (G : Set H) (a : H) : Prop :=
  ∀ ⦃N : Type⦄ [AddCommGroup N] [Module A N] [Module.Finite A N] (ℓ : H →ₗ[A] N), ∃ b ∈ Submodule.span A G, ℓ b = ℓ a

theorem InWeakClosure₂.of_mem (h : a ∈ G) : InWeakClosure₂ A G a := fun _ _ _ _ _ => ⟨a, Submodule.subset_span h, rfl⟩

theorem InWeakClosure₂.mono (h : InWeakClosure₂ A G a) (le : G ⊆ G') : InWeakClosure₂ A G' a := fun _ _ _ _ ℓ => (h ℓ).imp fun _ => .imp_left (Submodule.span_mono le ·)

theorem InWeakClosure₂.of_near [IsLocalRing A] [IsNoetherianRing A] (h : ∀ n : ℕ, ∃ b ∈ Submodule.span A G, a - b ∈ maximalIdeal A ^ n • (⊤ : Submodule A H)) :
    InWeakClosure₂ A G a := fun _ _ _ _ ℓ => by
  let M := (Submodule.span A G).map ℓ
  refine (Submodule.Quotient.mk_eq_zero M).1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun n => SModEq.zero.2 ?_)
  obtain ⟨b, m, k⟩ := h n
  have := Submodule.smul_top_le_comap_smul_top _ (M.mkQ ∘ₗ ℓ) k
  rwa [Submodule.mem_comap, map_sub, show (M.mkQ ∘ₗ ℓ) b = 0 from (Submodule.Quotient.mk_eq_zero M).2 ⟨b, m, rfl⟩, sub_zero] at this

theorem InWeakClosure₂.mul {G : Submonoid H} (h : InWeakClosure₂ A G a) (k : InWeakClosure₂ A G b) : InWeakClosure₂ A G (a * b) := fun _ _ _ _ ℓ => by
  obtain ⟨a', m, e⟩ := h (ℓ ∘ₗ .mulRight A b)
  obtain ⟨b', n, e'⟩ := k (ℓ ∘ₗ .mulLeft A a')
  exact ⟨a' * b', by simpa only [Submodule.span_mul_span, G.coe_mul_self_eq] using Submodule.mul_mem_mul m n, e'.trans e⟩

theorem InWeakClosure₂.ext (h : InWeakClosure₂ A G a) {f : A →+* C} {u v : C} (ℓ ℓ' : H →ₗ[A] A) (e : ∀ a ∈ G, u * f (ℓ a) = v * f (ℓ' a)) : u * f (ℓ a) = v * f (ℓ' a) := by
  obtain ⟨b, m, k⟩ := h (ℓ.prod ℓ')
  rw [← show ℓ b = ℓ a from congrArg Prod.fst k, ← show ℓ' b = ℓ' a from congrArg Prod.snd k]
  exact LinearMap.eqOn_span (f := u • f.toSemilinearMap ∘ₛₗ ℓ) (g := v • f.toSemilinearMap ∘ₛₗ ℓ') e m

theorem InWeakClosure₂.char (h : InWeakClosure₂ A G a) (k : InWeakClosure₂ A G b) {f : A →+* C} {u : C} {ℓ : H →ₗ[A] A} {v : H → C} (hv : ∀ a, v a = u * f (ℓ a))
    (e : ∀ a ∈ G, ∀ b ∈ G, v (a * b) = v a * v b) : v (a * b) = v a * v b := by
  have k1 := fun b => h.ext (f := f) (u := u) (v := v b * u) (ℓ ∘ₗ .mulRight A b) ℓ
  have k2 := k.ext (f := f) (u := u) (v := v a * u) (ℓ ∘ₗ .mulLeft A a) ℓ
  simp only [mul_assoc, LinearMap.comp_apply, ← hv, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at k1 k2
  exact k2 fun b m => (k1 b fun a n => (e a n b m).trans (mul_comm ..)).trans (mul_comm ..)

end Weak

def Eqv (T : κ → (Y ⟶ Y)) (T' : κ → (Y' ⟶ Y')) : Prop :=
  ∃ e : (ho A).obj Y ≅ (ho A).obj Y', ∀ a, (ho A).map (T' a) = e.inv ≫ (ho A).map (T a) ≫ e.hom

def Part (K : ArtinAllFields.OperatorCalculus.Cx A) (T : κ → (Y ⟶ Y)) (g : B →+* A) (e : κ →₀ B) (val : κ → B → Prop) : Prop :=
  ∃ (ι : K ⟶ Y) (π : Y ⟶ K), Htpy (ι ≫ π) (𝟙 _) ∧ Htpy (π ≫ ι) (e.sum fun a c => g c • T a) ∧ ∀ a v, val a v → Htpy (ι ≫ T a ≫ π) (g v • 𝟙 _)

section
variable {T : κ → (Y ⟶ Y)} {T' : κ → (Y' ⟶ Y')} {T'' : κ → (Y'' ⟶ Y'')} {K : ArtinAllFields.OperatorCalculus.Cx A} {g : B →+* A} {e : κ →₀ B} {val : κ → B → Prop}

theorem Eqv.symm : Eqv T T' → Eqv T' T := fun ⟨e, h⟩ => ⟨e.symm, by simp [h]⟩

theorem Eqv.trans : Eqv T T' → Eqv T' T'' → Eqv T T'' := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e ≪≫ e', by simp [h, h']⟩

theorem Eqv.of_isHomotopyEquivalence {f : Y ⟶ Y'} (he : IsHomotopyEquivalence f) (h : Carries f T T') : Eqv T T' :=
  have := equiv_iff.1 he
  ⟨asIso ((ho A).map f), fun a => (Iso.eq_inv_comp _).2 (congrArg (ho A).map (h a)).symm⟩

theorem isHomotopyEquivalence_of_unit_isog {f : Y ⟶ Y'} {u} (h : Isog u f) (un : IsUnit u) : IsHomotopyEquivalence f := by
  obtain ⟨⟨g, h⟩, u, rfl⟩ := And.intro h un
  simp only [htpy_iff, Functor.map_comp, Functor.map_smul] at h
  exact equiv_iff.2 ⟨u⁻¹.val • (ho A).map g, by simp [h, smul_smul]⟩

theorem Eqv.of_isog {f : Y ⟶ Y'} {u} (i : Isog u f) (h : Carries f T T') {φ : A →+* C} (D : Coeff φ) (un : IsUnit (φ u)) :
    Eqv (fun a => D.cx.map (T a)) fun a => D.cx.map (T' a) := by
  obtain ⟨g, a, b⟩ := i
  refine .of_isHomotopyEquivalence (f := D.cx.map f) (isHomotopyEquivalence_of_unit_isog ⟨D.cx.map g, ?_⟩ un) fun a => by rw [← D.cx.map_comp, h a, D.cx.map_comp]
  simp only [← D.cx.map_comp, ← D.cx.map_id, ← D.coeffComplex_map_smul]
  exact ⟨a.map D.F.mapHomotopy, b.map D.F.mapHomotopy⟩

theorem part_iff : Part K T g e val ↔ ∃ (ι : (ho A).obj K ⟶ (ho A).obj Y) (π : (ho A).obj Y ⟶ (ho A).obj K), ι ≫ π = 𝟙 _ ∧
    (π ≫ ι = e.sum fun a c => g c • (ho A).map (T a)) ∧ ∀ a v, val a v → ι ≫ (ho A).map (T a) ≫ π = g v • 𝟙 _ := by
  simp only [Part, (ho A).map_surjective.exists, htpy_iff, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id, Finsupp.sum, Functor.map_sum]

theorem Part.eqv (h : Part K T g e val) (k : Eqv T T') {K'} (i : (ho A).obj K' ≅ (ho A).obj K) : Part K' T' g e val := by
  obtain ⟨⟨ι, π, a, b, c⟩, j, k⟩ := And.intro (part_iff.1 h) k
  exact part_iff.2 ⟨i.hom ≫ ι ≫ j.hom, j.inv ≫ π ≫ i.inv, by simp [reassoc_of% a],
    by simp [reassoc_of% b, k, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum], fun x v h => by simp [k, reassoc_of% c x v h]⟩

end

theorem rankAt_id {f : Y ⟶ Y} {i r} (h : RankAt (.id A) f i r) :
    ∃ (a b : _) (s : Y.X i ⟶ .of A (Fin r → A)) (t : _), f.f i = a ≫ Y.d (i - 1) i + Y.d i (i + 1) ≫ b + s ≫ t := by
  obtain ⟨_, ⟨u, rfl⟩, a, b, s, t, m⟩ := h
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_sub, sub_eq_zero] at m
  exact ⟨u⁻¹.val • a, u⁻¹.val • b, u⁻¹.val • s, t, by simpa [smul_smul, add_assoc] using congrArg (u⁻¹.val • ·) m⟩

theorem exists_finite {u : A} {r} (h : Betti u Y r) (Δ : Finset ℤ) : ∃ (k : ℕ) (E : Y ⟶ Y), (ho A).map E = u ^ k • 𝟙 _ ∧
    ∀ i ∈ Δ, ∃ (s : Y.X i ⟶ .of A (Fin (r i) → A)) (t : _), E.f i = s ≫ t := by
  induction Δ using Finset.cons_induction with
  | empty => exact ⟨0, 𝟙 _, by simp, by simp⟩
  | cons i Δ _ ih =>
    obtain ⟨⟨k, E, e, m⟩, n, h⟩ := And.intro ih (h i)
    obtain ⟨a, b, s, t, h⟩ := rankAt_id h
    let H : ∀ i j, Y.X i ⟶ Y.X j := Pi.single i (Pi.single (i - 1) a) + Pi.single (i + 1) (Pi.single i b)
    have : (u ^ n • 𝟙 Y - bd H).f i = s ≫ t := by rw [HomologicalComplex.sub_f_apply, h, bd_f]; simp [H]; abel
    refine ⟨k + n, (u ^ n • 𝟙 Y - bd H) ≫ E, by simp [e, pow_add, smul_smul, mul_comm], (Finset.forall_mem_cons ..).2
      ⟨⟨s, t ≫ E.f i, congrArg (· ≫ E.f i) this⟩, fun j hj => ?_⟩⟩
    obtain ⟨s, t, e⟩ := m j hj
    exact ⟨(u ^ n • 𝟙 Y - bd H).f j ≫ s, t, congrArg ((u ^ n • 𝟙 Y - bd H).f j ≫ ·) e⟩

theorem InWeakClosure₂.exists_eq {G : Set (End Y)} {a : Y ⟶ Y} (w : InWeakClosure₂ A G a) {u : A} {r} (h : Betti u Y r) {φ : A →+* C} (D : Coeff φ) (un : IsUnit (φ u))
    {K : ArtinAllFields.OperatorCalculus.Cx C} {n} (bd : Within n K) (ι : (ho C).obj K ⟶ (ho C).obj (D.cx.obj Y)) :
    ∃ b ∈ Submodule.span A G, ι ≫ (ho C).map (D.cx.map b) = ι ≫ (ho C).map (D.cx.map a) := by
  obtain ⟨ι, rfl⟩ := (ho C).map_surjective ι
  obtain ⟨k, E, e, m⟩ := exists_finite h (.Icc (-n) n)
  choose s t m using m
  obtain ⟨(b : Y ⟶ Y), hb, eq⟩ := w (LinearMap.pi fun i : Finset.Icc (-n : ℤ) n => ModuleCat.homLinearEquiv.toLinearMap ∘ₗ
    Linear.leftComp A _ (t i i.2) ∘ₗ Linear.rightComp A _ (s i i.2) ∘ₗ (⟨⟨fun b => b.f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : End Y →ₗ[A] _))
  have : ι ≫ D.cx.map (E ≫ b ≫ E) = ι ≫ D.cx.map (E ≫ a ≫ E) := HomologicalComplex.hom_ext _ _ fun i => by
    by_cases hi : i ∈ Finset.Icc (-n : ℤ) n
    · have : t i hi ≫ b.f i ≫ s i hi = t i hi ≫ a.f i ≫ s i hi := ModuleCat.hom_ext (congrFun eq ⟨i, hi⟩)
      exact congrArg (ι.f i ≫ D.F.map ·) (by simp [m i hi, reassoc_of% this] : (E ≫ b ≫ E).f i = (E ≫ a ≫ E).f i)
    · exact (bd i (by simp at hi; omega)).eq_of_src _ _
  have e : (ho C).map (D.cx.map E) = (ho C).map (D.cx.map (u ^ k • 𝟙 Y)) := htpy_iff.1 ((htpy_iff.2 (by simpa using e)).map D.F.mapHomotopy)
  refine ⟨b, hb, ?_⟩
  simpa only [Functor.map_comp, e, D.coeffComplex_map_smul, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id, map_pow, (un.pow k).smul_left_cancel] using congrArg (ho C).map this

theorem InWeakClosure₂.scalar {G : Set (End Y)} {a : Y ⟶ Y} (w : InWeakClosure₂ A G a) {u : A} {r} (h : Betti u Y r) {φ : A →+* C} (D : Coeff φ) (un : IsUnit (φ u))
    {K : ArtinAllFields.OperatorCalculus.Cx C} {n} (bd : Within n K) (ι : (ho C).obj K ⟶ _) (π) (k : ∀ b ∈ G, ∃ c : C, c • 𝟙 _ = ι ≫ (ho C).map (D.cx.map b) ≫ π) :
    ∃ c : C, c • 𝟙 _ = ι ≫ (ho C).map (D.cx.map a) ≫ π := by
  obtain ⟨b, m, e⟩ := w.exists_eq h D un bd ι
  let L : (Y ⟶ Y) →ₛₗ[φ] _ := ⟨⟨fun b => ι ≫ (ho C).map (D.cx.map b) ≫ π, by simp⟩, by simp [D.coeffComplex_map_smul]⟩
  rw [← reassoc_of% e]
  exact Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (C ∙ 𝟙 ((ho C).obj K)).comap L)).2 (fun b m => Submodule.mem_span_singleton.2 (k b m)) m)

theorem exists_monic [IsNoetherianRing A] {u' : A} (pf : Perf u' Y) (z : End Y) : ∃ V : A[X], V.Monic ∧
    ∀ {C : Type} [CommRing C] {φ : A →+* C} (D : Coeff φ), IsUnit (φ u') → aeval (cl (D.cx.map z)) (V.map φ) = 0 := by
  obtain ⟨r, h⟩ := pf
  choose Q k mo e using h.integral z
  refine ⟨(∏ i ∈ r.support, Q i) ^ 2, (monic_prod_of_monic _ _ fun i _ => mo i).pow 2, fun {C} _ φ D un => ?_⟩
  rw [Polynomial.map_pow, map_pow, sq]
  obtain ⟨v, hv, s⟩ := Mod.exists_small (x := .id C) Function.surjective_id (aeval (cl (D.cx.map z)) ((∏ i ∈ r.support, Q i).map φ))
  rw [← hv, show v = 0 from HomologicalComplex.hom_ext _ _ fun i => ?_]
  · exact map_zero clHom
  refine (Submodule.bot_smul (A := C) (⊤ : Submodule C _)).le (s i ?_)
  by_cases m : i ∈ r.support
  · have := D.rankAt (x := .id C) ((e i).of_ker (by rintro _ rfl; simp) fun _ h => h.map φ)
    rw [← D.lift_map, Lift.map_smul, Lift.map_aeval, D.lift_map, map_pow] at this
    exact Mod.HomotopyClassRankAt.dvd ⟨_, (aeval_algHom_apply clHom _ _).symm, this.of_smul (un.pow _)⟩ (_root_.map_dvd _ (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ m)))
  · exact Mod.HomotopyClassRankAt.dvd (c := 1) ⟨𝟙 _, rfl, Finsupp.notMem_support_iff.1 m ▸ (h.coeff D).rankAt un i⟩ (one_dvd _)

variable (Y) in
theorem exists_hoMap {φ : A →+* C} (D : Coeff φ) : ∃ ρ : HomotopyEnd Y →+* HomotopyEnd (D.cx.obj Y), (∀ f, ρ (cl f) = cl (D.cx.map f)) ∧
    (algebraMap C _).comp φ = ρ.comp (algebraMap A _) := by
  let ρ := (clHom (Z := Y)).toRingHom.liftOfSurjective Mod.cl_surj ⟨clHom.toRingHom.comp (D.lift Y).map, fun f h =>
    (congrArg cl (D.lift_map f)).trans ((cl_eq.2 ((cl_eq (g := 0)).1 h |>.map D.F.mapHomotopy)).trans (congrArg cl (D.cx.map_zero ..)))⟩
  have e : ∀ f, ρ (cl f) = cl (D.cx.map f) := fun f => (RingHom.liftOfRightInverse_comp_apply (clHom (Z := Y)).toRingHom _ _ _ f).trans (congrArg cl (D.lift_map f))
  exact ⟨ρ, e, RingHom.ext fun a => ((e (a • 𝟙 Y)).trans (by rw [D.coeffComplex_map_smul, D.cx.map_id]; rfl)).symm⟩

theorem proj_eq [IsNoetherianRing A] {J : Ideal A} [∀ i, IsAdicComplete J (Y.X i)] {z : Y ⟶ Y} (m : Model J z) {H : Type} [Ring H] (ρ : HomotopyEnd Y →+* H)
    {u : A[X]} {c : A} (idem : IsIdempotentElem (ρ (aeval (cl z) (X * u)))) (hc : ρ (cl (m.π ≫ m.ι)) * ρ (aeval (cl z) (X - Polynomial.C c)) = 0)
    (one : (X * u).eval c = 1) : ρ (aeval (cl z) (X * u)) = ρ (cl (m.π ≫ m.ι)) := by
  have cm : Commute (cl (m.π ≫ m.ι)) (cl z) := cl_eq.2 m.comm
  have nil : Mod.IsHomotopyNilpotent J (cl z - cl (m.π ≫ m.ι) * cl z) := Mod.cl_sub z (z ≫ m.π ≫ m.ι) ▸ (Mod.isHomotopyNilpotent_class_iff (f := z - z ≫ m.π ≫ m.ι)).2 m.nil
  have ee : IsIdempotentElem (cl (m.π ≫ m.ι)) := congrArg cl (show (m.π ≫ m.ι) ≫ m.π ≫ m.ι = _ by simp [reassoc_of% m.ι_π])
  generalize cl (m.π ≫ m.ι) = ε at *
  have ca : ∀ {a} (q : A[X]), Commute a (cl z) → Commute a (aeval (cl z) q) := fun q h =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton A _) h
  obtain ⟨y, hy⟩ := (nil.mul (ca u ((Commute.refl _).sub_left (cm.mul_left (.refl _))))).exists_inv
  rw [show (cl z - ε * cl z) * aeval (cl z) u = (1 - ε) * aeval (cl z) (X * u) by simp [sub_mul, mul_assoc]] at hy
  have i := (ee.one_sub.map ρ).mul_of_commute ((ca (X * u) ((Commute.one_left _).sub_left cm)).map ρ) idem
  have a := congrArg (ρ y * ·) i.one_sub_mul_self
  simp only [← map_mul ρ, ← map_one ρ, ← map_sub ρ] at a
  rw [← mul_assoc, hy, one_mul, mul_zero, one_sub_mul, map_sub, sub_eq_zero] at a
  obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (a := c) (p := X * u)
  rw [a, eq_add_of_sub_eq e, one]
  simp only [map_add, map_mul, map_one, mul_add, ← mul_assoc, hc, zero_mul, zero_add, mul_one]

theorem Eqv.aeval {T : κ → (Y ⟶ Y)} {T' : κ → (Y' ⟶ Y')} (h : Eqv T T') (a) {V : A[X]} (z : aeval (cl (T a)) V = 0) : aeval (cl (T' a)) V = 0 := by
  obtain ⟨e, h⟩ := h
  let φ : HomotopyEnd Y →ₐ[A] HomotopyEnd Y' := .ofLinearMap (Linear.homCongr A e e).toLinearMap (show (e.inv ≫ 𝟙 _) ≫ e.hom = 𝟙 _ by simp)
    fun (x y : (ho A).obj Y ⟶ (ho A).obj Y) => show (e.inv ≫ y ≫ x) ≫ e.hom = ((e.inv ≫ y) ≫ e.hom) ≫ (e.inv ≫ x) ≫ e.hom by simp
  rw [show cl (T' a) = φ (cl (T a)) from (h a).trans (Category.assoc ..).symm, aeval_algHom_apply, z, map_zero]

variable [ArtinSoluble.CA.IsCNL B] {f : A →+* B}

theorem exists_proj {Z : ArtinAllFields.OperatorCalculus.Cx B} [∀ i, IsAdicComplete (maximalIdeal B) (Z.X i)] {z : Z ⟶ Z} (m : Model (maximalIdeal B) z) {V : B[X]} (mo : V.Monic)
    {c : B} (un : IsUnit c) : ∃ Q : B[X], Q.eval c = 1 ∧ ∀ {C : Type} [CommRing C] {g : B →+* C} (D : Coeff g), aeval (cl (D.cx.map z)) (V.map g) = 0 →
      Htpy (D.cx.map (m.ι ≫ z ≫ m.π)) (g c • 𝟙 _) → Htpy (D.cx.map (m.π ≫ m.ι)) (D.cx.map (aeval (End.of z) Q : End Z)) := by
  obtain ⟨u, ⟨q, d⟩, co⟩ := Mod.drazin_of_monic (mo.mul (monic_X_sub_C c))
  have d : X * u * (X * u) = X * u + V * ((X - .C c) * (X * q)) := by linear_combination X * d
  have one : (X * u).eval c = 1 := by
    obtain ⟨c, rfl⟩ := un
    have : IsUnit ((X * u).eval c.val) := by simpa [isCoprime_zero_left] using (co (.C c⁻¹.val)).map (evalRingHom c.val)
    exact this.mul_left_cancel (by simpa using congrArg (eval c.val) d)
  refine ⟨_, one, fun {C} _ g D hV hc => ?_⟩
  obtain ⟨ρ, e, al⟩ := exists_hoMap Z D
  rw [← e, ← map_aeval_eq_aeval_map al] at hV
  rw [← cl_eq, ← e, ← e, ← proj_eq m ρ ?_ ?_ one]
  · exact congrArg ρ (aeval_algHom_apply clHom (End.of z) _)
  · rw [IsIdempotentElem, ← map_mul, ← map_mul, d, map_add, map_add, map_mul _ V, map_mul ρ, hV, zero_mul, add_zero]
  · have : cl (m.π ≫ m.ι) * cl z = cl (m.π ≫ (m.ι ≫ z ≫ m.π) ≫ m.ι) := (cl_eq (f := z ≫ m.π ≫ m.ι)).2 (by
      have : Htpy _ _ := m.comm.map (·.compRight (m.π ≫ m.ι))
      simpa [reassoc_of% m.ι_π] using this)
    rw [← map_mul, map_sub, aeval_X, aeval_C, mul_sub, this, ← Algebra.commutes, ← Algebra.smul_def, map_sub, sub_eq_zero]
    refine (e _).trans (.trans (cl_eq.2 (htpy_iff.2 ?_)) (e (c • (m.π ≫ m.ι))).symm)
    generalize m.ι ≫ z ≫ m.π = t at hc
    simp [htpy_iff.1 hc, D.coeffComplex_map_smul]

theorem top_scalar {z : End Y} {m : Summand f z} {j I v ε} (t : m.Top j I v ε) (g : B →+* C) {a : End Y} {c : C}
    (h : Htpy ((tens g).cx.map (m.act a)) (c • 𝟙 _)) : g (v a) - c ∈ I.map g := by
  let _ := g.toAlgebra
  let q := (Ideal.quotientMapₐ (I.map g) (Algebra.ofId B C) Ideal.le_comap_map).toLinearMap
  let E : ((tens g).cx.obj m.P).X j ⟶ .of C (C ⧸ I.map g) := ModuleCat.ofHom ((q ∘ₗ ε).liftBaseChange C)
  have d : ((tens g).cx.obj m.P).d (j - 1) j ≫ E = 0 := ModuleCat.hom_ext (TensorProduct.AlgebraTensorModule.ext fun c y =>
    show c • q (ε ((m.P.d (j - 1) j).hom y)) = 0 by rw [t.exact.apply_apply_eq_zero, map_zero, smul_zero])
  have := t.above (j + 1) (by omega)
  have d' : ((tens g).cx.obj m.P).d j (j + 1) = 0 := ((tens g).F.map_isZero (ModuleCat.isZero_of_subsingleton _)).eq_of_tgt _ _
  have e := congrArg (· ≫ E) (h.some.comm j)
  rw [dNext_eq _ (i' := j + 1) (by simp), prevD_eq _ (j' := j - 1) (by simp)] at e
  simp only [Preadditive.add_comp, Category.assoc, d, d', Limits.zero_comp, Limits.comp_zero, zero_add, HomologicalComplex.smul_f_apply,
    Linear.smul_comp] at e
  obtain ⟨y, hy⟩ := t.surj 1
  have e : (1 : C) • q (ε (((m.act a).f j).hom y)) = c • (1 : C) • q (ε y) := congr(($e).hom ((1 : C) ⊗ₜ[B] y))
  rw [t.val, one_smul, one_smul, q.map_smul, hy, show q 1 = 1 from congrArg (Ideal.Quotient.mk _) g.map_one, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one] at e
  exact Ideal.Quotient.eq.1 e

def comb [Monoid κ] (w : κ) (Q : B[X]) : κ →₀ B := Q.sum fun n c => .single (w ^ n) c

theorem sum_comb [Monoid κ] (w : κ) (Q : B[X]) {M : Type} [AddCommGroup M] [Module C M] (g : B →+* C) (t : κ → M) :
    ((comb w Q).sum fun a c => g c • t a) = ∑ n ∈ Q.support, g (Q.coeff n) • t (w ^ n) := by
  rw [comb, Polynomial.sum, ← Finsupp.sum_finset_sum_index (by simp) (by simp [add_smul])]; simp

theorem exists_part [IsNoetherianRing A] [Monoid κ] (T : κ →* End Y) (T' : κ → (Y' ⟶ Y')) {w} {m : Summand f (T w)} {j I v ε} (t : m.Top j I v ε)
    (un : IsUnit (v (T w))) {u u' : A} {r} (be : Betti u Y' r) (hu : IsUnit (f u)) (pf : Perf u' Y') {G : Set κ} (hw : w ∈ G)
    (kill : ∀ b ∈ I, Htpy (b • 𝟙 m.P) 0) (sc : ∀ a ∈ G, ∃ b : B, Htpy (m.act (T a)) (b • 𝟙 _)) :
    ∃ Q : B[X], Q.eval (v (T w)) = 1 ∧ ∀ {C : Type} [CommRing C] (g : B →+* C), IsUnit (g (f u')) → ∀ {K n}, Within n K →
      ((ho C).obj K ≅ (ho C).obj ((tens g).cx.obj m.P)) → ∀ D : Coeff (g.comp f),
      Eqv (fun a => (tens g).cx.map ((hat f).cx.map (T a))) (fun a => D.cx.map (T' a)) →
      Part K (fun a => D.cx.map (T' a)) g (comb w Q) fun a b => b = v (T a) ∧ InWeakClosure₂ (H := End Y') A (T' '' G) (T' a) := by
  obtain ⟨V, mo, hV⟩ := exists_monic pf (T' w)
  obtain ⟨Q, one, hQ⟩ := exists_proj m (mo.map f) un
  refine ⟨Q, one, fun {C} _ g un K n bd i D eq => ?_⟩
  have up : ∀ {a} {b : B}, Htpy a (b • 𝟙 m.P) → (ho C).map ((tens g).cx.map a) = g b • 𝟙 _ := fun h =>
    (htpy_iff.1 (h.map (tens g).F.mapHomotopy)).trans (congrArg (ho C).map (((tens g).coeffComplex_map_smul _ _).trans (congrArg _ ((tens g).cx.map_id _))))
  have val : ∀ a, InWeakClosure₂ (H := End Y') A (T' '' G) (T' a) → Htpy ((tens g).cx.map (m.act (T a))) (g (v (T a)) • 𝟙 _) := fun a wk => by
    obtain ⟨e, he⟩ := eq
    have key : ∀ a (c : C), c • 𝟙 _ = (i.hom ≫ (ho C).map ((tens g).cx.map m.ι) ≫ e.hom) ≫ (ho C).map (D.cx.map (T' a)) ≫
        e.inv ≫ (ho C).map ((tens g).cx.map m.π) ≫ i.inv ↔ (ho C).map ((tens g).cx.map (m.act (T a))) = c • 𝟙 _ := fun a c => by
      rw [eq_comm, ← cancel_epi i.inv, ← cancel_mono i.hom]; simp [he, Summand.act]
    obtain ⟨c, h⟩ := wk.scalar be D (hu.map g) bd _ _ (Set.forall_mem_image.2 fun a m => (sc a m).elim fun b h => ⟨_, (key a _).2 (up h)⟩)
    rw [key] at h
    have le : I.map g ≤ Ideal.torsionOf C _ (𝟙 ((ho C).obj ((tens g).cx.obj m.P))) := Ideal.map_le_of_le_comap fun b k =>
      (up ((kill b k).map .symm)).symm.trans (by simp)
    exact htpy_iff.2 (h.trans (sub_eq_zero.1 ((sub_smul ..).symm.trans (le (top_scalar t g (c := c) (htpy_iff.2 h))))).symm)
  refine Part.eqv ⟨(tens g).cx.map m.ι, (tens g).cx.map m.π, ⟨.ofEq ?_⟩, ?_, ?_⟩ eq i
  · rw [← Functor.map_comp, m.ι_π, CategoryTheory.Functor.map_id]
  · have := hQ (tens g) (eq.symm.aeval w (by rw [Polynomial.map_map]; exact hV D un)) (val w (.of_mem ⟨w, hw, rfl⟩))
    rw [sum_comb, ← Functor.map_comp]
    simp only [← Coeff.coeffComplex_map_smul, ← Functor.map_sum]
    convert this using 2
    rw [aeval_def, eval₂_eq_sum]
    refine Finset.sum_congr rfl fun n _ => .trans ?_ (Algebra.smul_def (A := End _) ..)
    rw [← Coeff.lift_map, map_pow, map_pow, Coeff.lift_map]
  · rintro a _ ⟨rfl, wk⟩
    simpa only [Summand.act, Functor.map_comp] using val a wk

end ArtinAllFields.EF.Sh.PerfectComplexOperators
