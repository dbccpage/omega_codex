import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Perfect
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Compare

noncomputable section

namespace ArthurParameters.Ambient

open RamanujanBound IsLocalRing

class Ramified (F₀ F : Local) where
  r : ℕ
  [integers : Algebra F₀.O F.O]
  [fields : Algebra F₀.K F.K]
  [mixed : Algebra F₀.O F.K]
  [tower : IsScalarTower F₀.O F.O F.K]
  [tower' : IsScalarTower F₀.O F₀.K F.K]
  basis : Module.Basis (Fin r) F₀.O F.O
  basis_apply (i) : basis i = F.ϖ ^ i.1
  associated : Associated (F.ϖ ^ r) (algebraMap _ _ F₀.ϖ)
  p_eq : F₀.p = F.p
  q_eq : F₀.q = F.q

attribute [instance_reducible, instance] Ramified.integers Ramified.fields Ramified.mixed
attribute [instance] Ramified.tower Ramified.tower'

variable (F : Local)

theorem exists_witt {r : ℕ} (a : Associated (F.ϖ ^ r) F.p) : ∃ f : WittVector F.p F.𝔽 →+* F.O, Function.Surjective ((residue F.O).comp f) := by
  have : Fact ¬IsUnit (F.p : F.O) := ⟨fun u => (irreducible_unif F.O).not_isUnit (isUnit_of_dvd_unit F.ϖ_dvd_p u)⟩
  have : IsAdicComplete (.span {(F.p : F.O)}) F.O := by
    have pos : r ≠ 0 := by rintro rfl; exact this.out (a.isUnit (by simp))
    rw [← Ideal.span_singleton_eq_span_singleton.2 a, ← Ideal.span_singleton_pow, ← (irreducible_unif F.O).maximalIdeal_eq]
    have le (n : ℕ) : (maximalIdeal F.O ^ r) ^ n • (⊤ : Submodule F.O F.O) ≤ maximalIdeal F.O ^ n • ⊤ :=
      Submodule.smul_mono_left (Ideal.pow_right_mono (Ideal.pow_le_self pos) _)
    refine { haus' := fun x h => IsHausdorff.haus' x fun n => (h n).mono (le n), prec' := fun x h => ?_ }
    refine (IsPrecomplete.prec' x fun l => (h l).mono (le _)).imp fun y k n => (h (Nat.le_mul_of_pos_left n pos.bot_lt)).trans ?_
    rw [← pow_mul]; exact k _
  let π : ModP F.O F.p →+* F.𝔽 := Ideal.Quotient.factor (Ideal.span_le.2 (by simpa using ‹Fact ¬IsUnit (F.p : F.O)›.out))
  let s : F.𝔽 →+* ModP F.O F.p := Ideal.Quotient.lift _ ((iterateFrobenius _ F.p r).comp (Ideal.Quotient.mk _)) fun c m =>
    (map_pow (Ideal.Quotient.mk _) c (F.p ^ r)).symm.trans <| (Ideal.Quotient.eq_zero_iff_dvd ..).2 <|
      a.symm.dvd.trans (pow_dvd_pow_of_dvd_of_le (F.residue_eq_zero.1 ((residue_eq_zero_iff _).2 m)) (Nat.lt_pow_self F.p_prime.one_lt).le)
  let l : F.𝔽 →+* PreTilt F.O F.p := Perfection.lift F.p _ _ s
  refine ⟨(WittVector.fontaineTheta F.O F.p).comp (WittVector.map l), (Finite.surjective_of_injective (π.comp s).injective).forall.2 fun c => ?_⟩
  refine ⟨WittVector.teichmuller _ c, congrArg π ((WittVector.mk_fontaineTheta _).trans ?_)⟩
  exact congr($((Perfection.lift F.p _ _).symm_apply_apply s) c)

theorem exists_ramified : ∃ (F₀ : Local) (e : Ramified F₀ F), Associated (F.ϖ ^ e.r) F.p := by
  obtain ⟨r, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (F.p : F.O)) (by simp) (irreducible_unif F.O)
  obtain ⟨f, sur⟩ := exists_witt F a.symm
  let O := WittVector F.p F.𝔽
  let _ : Algebra O F.O := f.toAlgebra
  let _ : Algebra ℤ_[F.p] O := ((WittVector.map (ZMod.castHom dvd_rfl F.𝔽)).comp (WittVector.fromPadicInt F.p)).toAlgebra
  have irr : Irreducible (F.p : O) := WittVector.irreducible F.p
  have hp : algebraMap O F.O F.p = F.p := map_natCast f _
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun c z => by_contra fun n => by
    obtain ⟨n, h⟩ := IsDiscreteValuationRing.associated_pow_irreducible n irr
    simpa [z] using (h.map f).symm
  have zero {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {t c : R} (u : ¬IsUnit t) (h : ∀ n : ℕ, t ^ n ∣ c) : c = 0 :=
    by_contra fun n => let ⟨_, k⟩ := FiniteMultiplicity.of_not_isUnit u n; k (h _)
  have : IsScalarTower ℤ_[F.p] O F.O := .of_algebraMap_eq fun c => sub_eq_zero.1 <| zero (irreducible_unif F.O).not_isUnit fun n => by
    obtain ⟨d, e⟩ := Ideal.mem_span_singleton.1 (c.appr_spec n)
    rw [eq_add_of_sub_eq e]; simp only [map_add, map_mul, map_pow, map_natCast, add_sub_add_right_eq_sub, ← mul_sub]
    exact (pow_dvd_pow_of_dvd F.ϖ_dvd_p n).mul_right _
  have : Module.Finite ℤ_[F.p] O := .of_injective (IsScalarTower.toAlgHom ℤ_[F.p] O F.O).toLinearMap inj
  have : Module.Finite O F.O := .of_restrictScalars_finite ℤ_[F.p] ..
  have : CharZero O := f.charZero
  let res : ResidueField O ≃+* F.𝔽 := (Ideal.quotEquivOfEq irr.maximalIdeal_eq).trans WittVector.quotientPEquiv
  have : Finite (ResidueField O) := .of_equiv _ res.symm.toEquiv
  let _ : Algebra O F.K := ((algebraMap F.O F.K).comp f).toAlgebra
  have t : IsScalarTower O F.O F.K := .of_algebraMap_eq' rfl
  have : FaithfulSMul O F.K := (faithfulSMul_iff_algebraMap_injective ..).2 ((IsFractionRing.injective F.O F.K).comp inj)
  let i := FractionRing.liftAlgebra O F.K
  have digits (n : ℕ) (c : Fin n → O) (h : F.ϖ ^ n ∣ ∑ i, c i • F.ϖ ^ i.1) (le : n ≤ r) : ∀ i, (F.p : O) ∣ c i := by
    induction n with
    | zero => exact nofun
    | succ n ih =>
      rw [Fin.sum_univ_castSucc] at h
      replace ih := ih (c ·.castSucc) ((dvd_add_left (dvd_smul_of_dvd _ dvd_rfl)).1 ((pow_dvd_pow _ n.le_succ).trans h)) (by omega)
      refine Fin.lastCases ?_ ih
      rw [dvd_add_right (Finset.dvd_sum fun i _ => by
        rw [Algebra.smul_def]; exact ((pow_dvd_pow _ le).trans (a.symm.dvd.trans (by simpa [hp] using map_dvd (algebraMap O F.O) (ih i)))).mul_right _),
        Algebra.smul_def, pow_succ', Fin.val_last, mul_dvd_mul_iff_right (pow_ne_zero _ (irreducible_unif F.O).ne_zero)] at h
      rw [← Ideal.mem_span_singleton, ← irr.maximalIdeal_eq]
      exact fun u => (irreducible_unif F.O).not_isUnit (isUnit_of_dvd_unit h (u.map _))
  have ind : LinearIndependent O fun i : Fin r => F.ϖ ^ i.1 := Fintype.linearIndependent_iff.2 fun c z i => zero irr.not_isUnit fun n => by
    induction n generalizing c with
    | zero => simp
    | succ n ih =>
      choose d e using digits r c (by simp [z]) le_rfl
      simp only [e, mul_smul, ← Finset.smul_sum] at z
      rw [e, pow_succ']; exact mul_dvd_mul_left _ (ih d (by rw [Algebra.smul_def] at z; simpa [hp] using z))
  have span : ⊤ ≤ Submodule.span O (.range fun i : Fin r => F.ϖ ^ i.1) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun x _ => ?_
    have (n : ℕ) (le : n ≤ r) : ∃ y ∈ Submodule.span O (.range fun i : Fin r => F.ϖ ^ i.1), F.ϖ ^ n ∣ x - y := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨y, m, z, e⟩ := ih (by omega)
        obtain ⟨c, h⟩ := sur (residue _ z)
        obtain ⟨w, h⟩ := (F.residue_eq_zero (c := z - f c)).1 (by simp [← h])
        exact ⟨y + f c * F.ϖ ^ n, add_mem m (Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨n, le⟩, rfl⟩)), w, by linear_combination e + F.ϖ ^ n * h⟩
    obtain ⟨y, m, d⟩ := this r le_rfl
    obtain ⟨z, e⟩ := a.dvd.trans d
    exact Submodule.mem_sup.2 ⟨y, m, (F.p : O) • z, Submodule.smul_mem_smul irr.not_isUnit trivial, by simp [Algebra.smul_def, hp, ← e]⟩
  exact ⟨{ p := F.p, O, K := FractionRing O },
    { r, integers := f.toAlgebra, fields := i, tower := t, tower' := FractionRing.isScalarTower_liftAlgebra O F.K, basis := .mk ind span
      basis_apply := Module.Basis.mk_apply ind span, p_eq := rfl, q_eq := Nat.card_congr res.toEquiv
      associated := a.symm.trans (map_natCast f F.p ▸ (IsDiscreteValuationRing.associated_of_irreducible O irr (irreducible_unif O)).map f) }, a.symm⟩

end ArthurParameters.Ambient
