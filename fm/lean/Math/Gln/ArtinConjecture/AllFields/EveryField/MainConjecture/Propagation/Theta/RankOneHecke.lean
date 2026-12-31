import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.RankOneMass
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open CategoryTheory Sh _root_.ArtinAllFields.Cx Ch Function
open ArtinAllFields.Zeta (latOne mass)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
open Th (stageThetaOperator ch_zop_eq_coeff)
variable {p : ℕ} [hp : Fact p.Prime] {K R C : Type} [Field K] [NumberField K] [CommRing R] [CommRing C]

theorem exists_quot {G M : Type} [CommGroup G] [AddCommGroup M] [Module R M] (f : G → M) : ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (ψ : G →* Cˣ) (ν : C →ₗ[R] M),
    (∀ x, ν (ψ x) = f x) ∧ (∀ c : C, c ∈ Submodule.span R (.range fun x => (ψ x).1)) ∧ ∀ u (r : R), (∀ x, f (x * u) = r • f x) → ψ u = algebraMap R C r := by
  obtain ⟨l, hl⟩ : ∃ l : MonoidAlgebra R G →ₗ[R] M, ∀ x r, l (.single x r) = r • f x := ⟨Finsupp.linearCombination R f ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap, by simp⟩
  let I : Ideal (MonoidAlgebra R G) := ⟨⟨⟨{a | ∀ b, l (b * a) = 0}, by simp +contextual [mul_add]⟩, by simp⟩, by simp +contextual [← mul_assoc]⟩
  refine ⟨_ ⧸ I, inferInstance, inferInstance, ((Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of R G)).toHomUnits, (I.restrictScalars R).liftQ l fun a h => by simpa using h 1,
    fun x => (hl x 1).trans (one_smul ..), (Ideal.Quotient.mkₐ_surjective R I).forall.2 fun a => ?_, fun u r h => Ideal.Quotient.eq.2 fun b => ?_⟩
  · induction a using MonoidAlgebra.induction_on
    · exact Submodule.subset_span ⟨_, rfl⟩
    · rw [map_add]; exact add_mem ‹_› ‹_›
    · rw [map_smul]; exact Submodule.smul_mem _ _ ‹_›
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [add_mul, map_add, a, b, add_zero]
  | single x s => simp [mul_sub, hl, h, mul_smul]

theorem exists_big {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (h : IsDifferentialGraded R M) (pr : Module.Projective R M) :
    ∃ N : Submodule R M, Big N ∧ ∀ f : Module.End R M, IsHom 0 f → (∀ x, f x ∈ N) → ArtinAllFields.OperatorCalculus.RankAt (.id R) (h.toHom h f) 0 0 := by
  refine ⟨(LinearMap.range (CyclicPatchedModules.dif h.cx (0 - 1) 0)).comap (Pat.RankOne₂.pr h 0), ⟨fun x => ⟨_, Pat.RankOne₂.differential_proj h (j := 0 - 1) (k := 0) rfl x⟩,
    fun i n x m => ⟨0, h.val_injective (by rw [Pat.RankOne₂.val_proj_eq_part, h.part_apply _ m, if_neg (by omega), map_zero, map_zero])⟩⟩, fun f k m => ?_⟩
  have := Module.Projective.of_split (h.val 0) (Pat.RankOne₂.pr h 0) (LinearMap.ext (Pat.RankOne₂.proj_val_eq_self h))
  have m (y) : ((h.toHom h f).f 0).hom y ∈ LinearMap.range (CyclicPatchedModules.dif h.cx (0 - 1) 0) := by
    have := m (h.val 0 y)
    rwa [Submodule.mem_comap, ← KatzOperator.toHom_proj_degree_zero h k, Pat.RankOne₂.proj_val_eq_self] at this
  generalize h.toHom h f = T at m
  generalize h.cx = Y at this T m
  obtain ⟨a, e⟩ := Module.projective_lifting_property _ (LinearMap.codRestrict _ _ m) (LinearMap.surjective_rangeRestrict _)
  refine ⟨1, isUnit_one, ModuleCat.ofHom a, 0, 0, 0, ?_⟩
  have : ModuleCat.ofHom a ≫ Y.d _ _ = T.f 0 := ModuleCat.hom_ext (LinearMap.ext fun y => congrArg Subtype.val (LinearMap.congr_fun e y))
  rw [this]; simp

variable [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K)) {χ : (Af K)ˣ →* Rˣ}

variable (R) in
def Cen : Subalgebra R (Oper 1 R X S) where
  carrier := {T | ∀ v k, (T * Oper.hecke X S v k - Oper.hecke X S v k * T).Null}
  add_mem' a b v k := by rw [add_mul, mul_add, add_sub_add_comm]; exact (a v k).add (b v k)
  mul_mem' a b v k := by
    have e {A : Type 1} [Ring A] (a b h : A) : a * (b * h - h * b) * 1 + 1 * (a * h - h * a) * b = a * b * h - h * (a * b) := by noncomm_ring
    rw [← e]; exact ((b v k).sandwich _ _).add ((a v k).sandwich _ _)
  algebraMap_mem' _ _ _ := by rw [Algebra.commutes, sub_self]; exact Oper.null_zero

structure Hecke (δ : Fin 1 → (Af K)ˣ →* Rˣ) where
  C : Type
  [ring : CommRing C] [alg : Algebra R C]
  ψ : (Af K)ˣ →* Cˣ
  σ : Cen R X S →ₐ[R] C
  cls : IsClassFn S ψ
  unit : ∀ u, IsSUnit S u → ψ u = algebraMap R C (δ 0 (Cx.part S u))
  surj : Surjective σ
  ker : ∀ T, σ T = 0 → ArtinAllFields.OperatorCalculus.RankAt (.id R) (T.1.on (X.principalSeriesAt R S δ) ∅) 0 0
  hecke : ∀ v ∉ S, ∀ T, T.1 = Oper.hecke X S v 1 → σ T = -(ψ (unif v)).1
  zeta : ∀ {A : Type} [CommRing A] [Algebra ℤ_[p] A] {M ω} {c : Ker 1 1 K A} {la}, EF.Op.IsZeta X M ω c la → S ⊆ M → ∀ (ℓ : A →+ R) (T : Cen R X S), T.1 = stageThetaOperator X S M c la ℓ →
    ∀ (J : Ideal C) (w : C), (∀ x, la x ≠ 0 → ψ x - w ∈ J) → σ T - w * algebraMap R C (ms T.1) ∈ J
attribute [instance] Hecke.ring Hecke.alg

variable {S}

theorem exists_univ (ok : Ok p S χ) {M : Type} [AddCommGroup M] [Module R M] (π : (X.one S χ).Ch →ₗ[R] M) (big : Big (LinearMap.ker π)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra ℤ_[p] C) (ψ : (Af K)ˣ →* Cˣ) (μ : (X.one S χ).Ch →ₛₗ[algebraMap R C] C), Dens ψ μ ∧ IsClassFn S ψ ∧
    (∀ u, IsSUnit S u → ψ u = algebraMap R C (χ (Cx.part S u))) ∧ Surjective μ ∧ ∀ x, μ x = 0 → π x = 0 := by
  choose s hs using fun y => (⟨_, (BorelIwasawa.cls_tri X (t := fun _ => y) fun _ _ _ => rfl).trans (Fin.prod_univ_one _)⟩ : ∃ b : GA K 1, X.cls b = y)
  obtain ⟨e, he⟩ : ∃ e : GA K 1 → M, ∀ a v, π (gen X S χ a [v]) = e a :=
    ⟨fun a => π (gen X S χ a [default]), fun a v => by simpa [d_gen X ok, ArtinSoluble.Z.K.cob_cons, sub_eq_zero] using big.d (gen X S χ a [default, v])⟩
  have mv (a) (u : Kˣ) {t} (h : IsSUnit S t) : (χ (Cx.part S (princ u)) : R) • e (s (X.cls a * princ u * t)) = e a := by
    obtain ⟨γ, rfl⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 1) u
    rw [← he a default, ← gen_move X ok (γ := γ) (ℓ' := s (X.cls a * princ γ.det * t)), π.map_smul, List.map_singleton, he]
    rwa [ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.mem_latOne X ok.lev, X.cls.map_mul, X.cls.map_mul, X.cls.map_inv, hs, X.cls_emb, mul_comm (princ _), mul_inv_rev, inv_mul_cancel_right,
      show IsSUnit S t⁻¹ ↔ IsSUnit S t from (GlobalReciprocity.SU S).inv_mem_iff]
  have m₁ (a) {t} (h : IsSUnit S t) : e (s (X.cls a * t)) = e a := by simpa only [MonoidHom.map_one, mul_one, Units.val_one, one_smul] using mv a 1 h
  obtain ⟨C, _, _, ψ, ν, hν, sp, rel⟩ := exists_quot (R := R) fun x => (χ (Cx.part S x)).1 • e (s x)
  obtain ⟨_⟩ : Nonempty (Algebra ℤ_[p] C) := ⟨((algebraMap R C).comp (algebraMap _ _)).toAlgebra⟩
  have unit (u) (h : IsSUnit S u) : ψ u = algebraMap R C (χ (Cx.part S u)) := rel _ _ fun x => by
    rw [← m₁ (s x) h, hs, MonoidHom.map_mul, χ.map_mul, Units.val_mul, smul_comm, mul_smul]
  have pr (u) : ψ (princ u) = 1 := Units.ext <| .trans (rel _ 1 fun x => by
    rw [one_smul, ← mv (s x) u (GlobalReciprocity.SU S).one_mem, mul_one, hs, MonoidHom.map_mul, χ.map_mul, Units.val_mul, mul_smul]) (map_one _)
  have one {u} (h : IsSUnit S u) (e : χ (Cx.part S u) = 1) : ψ u = 1 := Units.ext (by rw [unit u h, e]; exact map_one _)
  have cl : IsClassFn S ψ := by
    refine ⟨Th.smooth_hom ψ ?_, fun x u => by rw [ψ.map_mul, pr, mul_one], fun x u h => by rw [ψ.map_mul, one (GlobalReciprocity.part_mem Sᶜ h) (by rw [show Cx.part S (Cx.part Sᶜ u) = 1 from by
      simpa only [part_part, Set.inter_self, mul_eq_right] using part_mul_compl S (Cx.part Sᶜ u), χ.map_one]), mul_one]⟩
    filter_upwards [(GlobalReciprocity.isOpen_sUnits (S := S)).mem_nhds (GlobalReciprocity.SU S).one_mem, (ok.smooth 0).eventually_eq 1] with u h e using one h (e.trans (χ.comp (Cx.part S)).map_one)
  obtain ⟨μ, dn⟩ := exists_dens X ok (z := algebraMap R C) cl fun x => by rw [unit _ (GlobalReciprocity.part_mem_sUnits _ _), part_part, Set.inter_self]
  have val (a v) : μ ((χ (Cx.part S (X.cls a))).1 • gen X S χ a [v]) = ψ (X.cls a) := by
    conv_rhs => rw [← part_mul_compl S (X.cls a), ψ.map_mul, Units.val_mul, unit _ (GlobalReciprocity.part_mem_sUnits _ _), part_part, Set.inter_self]
    rw [μ.map_smulₛₗ, dn.val, List.length_singleton, if_pos rfl, mul_one, smul_eq_mul]
  have sm (r : R) (x) : μ (r • x) = r • μ x := by rw [μ.map_smulₛₗ, algebraMap_smul]
  let μ' : _ →ₗ[R] C := ⟨μ.toAddHom, sm⟩
  refine ⟨C, _, _, ‹_›, ψ, μ, dn, cl, unit, fun c => (Submodule.span_le (p := LinearMap.range μ')).2 (Set.range_subset_iff.2 fun x => ⟨_, (val (s x) default).trans (by rw [hs])⟩) (sp c),
    fun x z => (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.gen_ext X ok π (ν ∘ₗ μ') (fun a l => (?_ : _ = ν (μ _))) x).trans ((congrArg ν z).trans ν.map_zero)⟩
  by_cases k : l.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 k
    rw [← (χ (Cx.part S (X.cls a))).isUnit.smul_left_cancel, ← ν.map_smul, ← sm, val, hν, he, ← m₁ a (GlobalReciprocity.SU S).one_mem, mul_one]
  · rw [dn.val, if_neg k, mul_zero, ν.map_zero]; exact big.deg (l.length - 1) (by omega) _ (Sys.of_mem (by omega))

theorem Cyclic.exists_hom {M V : Type} {Q : Type 1} [AddCommGroup M] [Module R M] [DifferentialGrading M] [Algebra R C] [Ring Q] [Algebra R Q] {t : V → Module.End R M} {e} (cyc : Cyclic t e) (h : IsDifferentialGraded R M)
    (a : Q →ₐ[R] Module.End R M) (hom : ∀ T, IsHom 0 (a T)) (ex : ∀ v, ∃ U, a U = t v ∧ ∀ T, Ch.Htpy R 0 (a (T * U)) (a (U * T))) {μ : M →ₛₗ[algebraMap R C] C} (big : Big (LinearMap.ker μ))
    (one : μ e = 1) {w : V → C} (eig : ∀ v x, μ (t v x) = w v * μ x) (sj : Surjective μ) : ∃ σ : Q →ₐ[R] C, Surjective σ ∧ ∀ T x, μ (a T x) = σ T * μ x := by
  have μd (x) : μ (d x) = 0 := big.d x
  have deg {i x} (n : i ≠ 0) (m : x ∈ DifferentialGrading.X i) : μ x = 0 := big.deg i n x m
  let μ' : M →ₗ[R] C := ⟨μ.toAddHom, fun r x => (μ.map_smulₛₗ r x).trans (algebraMap_smul ..)⟩
  have ap (x) : μ' x = μ x := rfl
  have key (T) : ∀ x, μ (a T x) = μ (a T e) * μ x := cyc (LinearMap.eqLocus (μ' ∘ₗ a T) (μ (a T e) • μ'))
    ⟨fun x => by simp [ap, ← (hom T).comm, μd], fun i n x m => by simp [ap, deg n m, deg (by omega) ((hom T).deg m)]⟩ (by simp [ap, one]) fun v x m => by
      obtain ⟨U, u, k⟩ := ex v
      have := big.htpy h (k T) x
      simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply, ap, smul_eq_mul, map_mul, u, Module.End.mul_apply, eig] at m this ⊢
      rw [this, m, mul_left_comm]
  obtain ⟨σ, s⟩ : ∃ σ : Q →ₐ[R] C, ∀ T x, μ (a T x) = σ T * μ x :=
    ⟨.ofLinearMap (μ' ∘ₗ a.toLinearMap.flip e) (by simp [ap, one]) fun T U => by simpa [ap] using key T (a U e), key⟩
  refine ⟨σ, sj.forall.2 (cyc ((LinearMap.range σ.toLinearMap).comap μ') ⟨fun x => ⟨0, by simp [ap, μd]⟩, fun i n x m => ⟨0, by simp [ap, deg n m]⟩⟩ ⟨1, by simp [ap, one]⟩
    fun v x ⟨T, (m : σ T = μ x)⟩ => ?_), s⟩
  obtain ⟨U, u, -⟩ := ex v
  exact ⟨U * T, by simp [ap, ← u, s, m]⟩

theorem nonempty_hecke {δ : Fin 1 → (Af K)ˣ →* Rˣ} (ch : IsChar p S δ) : Nonempty (Hecke X S δ) := by
  have ok : Ok p S (δ 0) := ⟨ch.lev, ch.nil, fun _ => ch.smooth 0⟩
  have su : X.IsSupp S ∅ := fun _ h => h.elim
  have tr (Ψ) (e : X.ord S δ ∅ R = Ψ) (pr : Module.Projective R Ψ.Ch) : ∃ (a : Oper 1 R X S →ₐ[R] Module.End R Ψ.Ch) (N : Submodule R Ψ.Ch), Big N ∧ (∀ T, IsHom 0 (a T)) ∧
      (∀ T U, (T - U).Null → Ch.Htpy R 0 (a T) (a U)) ∧ (∀ (T : Oper 1 R X S) (Z : ∀ Ψ : OrdinaryCoefficientSystem 1 K R R, Module.End R Ψ.Ch), T.ch ⟨R, X.principalSeriesAt R S δ, ∅, su⟩ = Z _ → a T = Z Ψ) ∧
      ∀ T, (∀ x, a T x ∈ N) → ArtinAllFields.OperatorCalculus.RankAt (.id R) (T.on (X.principalSeriesAt R S δ) ∅) 0 0 := by
    subst e
    obtain ⟨N, big, rk⟩ := exists_big (Pat.isDG_ordinaryChains X S δ ∅) pr
    let C : X.Coef 1 R S := ⟨R, X.principalSeriesAt R S δ, ∅, su⟩
    refine ⟨(Pi.evalAlgHom R _ C).comp Oper.ch, N, big, fun T => T.isHom_zero_operator_ch C, fun T U h => let ⟨_, _, k⟩ := Oper.null_sub.1 h; ⟨_, k C⟩, fun _ _ => id, fun T m => ?_⟩
    rw [Oper.on, dif_pos su, ← Oper.toHom_chainMap]; exact rk _ (T.isHom_zero_operator_ch C) m
  obtain ⟨a, N, big, hom, nul, ev, rk⟩ := tr _ (Pat.RankOne₂.ord_one X S δ ∅) (projective X ok)
  clear tr
  obtain ⟨C, _, _, _, ψ, μ, dn, cl, unit, sj, ker⟩ := exists_univ X ok N.mkQ (by rwa [N.ker_mkQ])
  have ah (v : {v // v ∉ S}) : a (Oper.hecke X S v.1 1) = hk S _ v := ev _ (Cx.hecke v.1 1) (congrFun (Oper.ch_hecke_eq_hecke_sy ch.lev v.2 1) _)
  obtain ⟨σ, sj, s⟩ := (cyclic X ok).exists_hom X.valid_sys.isDifferentialGraded₂ (a.comp (Cen R X S).val) (fun T => hom T.1) (fun v => ⟨⟨Oper.hecke X S v.1 1, fun _ _ =>
    (congrArg Oper.Null (sub_eq_zero.2 (ExactFreeChains.hecke_comm ch.lev _ _ _ _))).mpr Oper.null_zero⟩, ah v, fun T => nul _ _ (T.2 v.1 1)⟩) dn.big dn.one (dn.hk ok) sj
  replace s (T : Cen R X S) (x) : μ (a T.1 x) = σ T * μ x := s T x
  have s₁ (T) : σ T = μ (a T.1 (gen X S _ 1 [default])) := by rw [s, dn.one, mul_one]
  refine ⟨C, ψ, σ, cl, unit, sj, fun T z => rk _ fun x => (Submodule.Quotient.mk_eq_zero N).1 (ker _ (by rw [s, z, zero_mul])),
    fun v hv T e => by rw [s₁, e, ah ⟨v, hv⟩, dn.hk ok, dn.one, mul_one], fun {A _ _ M ω c la} h le ℓ T e J w k => ?_⟩
  obtain ⟨ν, d⟩ := exists_dens X ok (z := (Ideal.Quotient.mk J).comp (algebraMap R C)) (ψ := (Units.map (Ideal.Quotient.mk J).toMonoidHom).comp ψ) (Pat.cls_comp cl (Units.map (Ideal.Quotient.mk J).toMonoidHom))
    fun x => congrArg (Ideal.Quotient.mk J) (show _ = (ψ _).1 by rw [unit _ (GlobalReciprocity.part_mem_sUnits _ _), part_part, Set.inter_self])
  have : ∀ x, Ideal.Quotient.mk J (μ x) = ν x := gen_ind X ok (fun _ _ _ => by rw [μ.map_smulₛₗ, ν.map_smulₛₗ, d.val, dn.val]; split_ifs <;> rfl)
    fun x y a b => by rw [μ.map_add, ν.map_add, map_add, a, b]
  rw [← Ideal.Quotient.eq, s₁, this, e, ev _ (EF.Op.coeff X M c la ℓ) (congrFun (ch_zop_eq_coeff h le ℓ) _), ← act_zop_eq_coeff_one h le]
  exact d.const h le ℓ (Ideal.Quotient.mk J w) fun x n => Ideal.Quotient.eq.2 (k x n)

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
