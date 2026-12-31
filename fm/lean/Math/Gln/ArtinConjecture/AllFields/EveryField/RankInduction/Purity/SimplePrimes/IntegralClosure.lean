import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.SeriesEvaluation
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
open ArtinSoluble.CA IsLocalRing SerAux Filter Polynomial Function
variable {O σ τ ρ A R Z k : Type} [CommRing O] [IsCNL O] [CommRing A] [CommRing R] [CommRing Z] [Field k]

section
variable [Algebra O A] [Algebra O R] [IsCNL A] [IsCNL R] [Finite ρ] (α : A →ₐ[O] R) (ψ : MvPowerSeries ρ O →ₐ[O] R) (lo : ∀ y, IsUnit (ψ y) → IsUnit y)
include lo

theorem mem_domain [IsDomain R] (M : Subring R) (hα : ∀ a, α a ∈ M) (hX : ∀ i, ψ (.X i) ∈ M) (int : ∀ i, α.IsIntegralElem (ψ (.X i))) (y) : ψ y ∈ M := by
  algebraize [α.toRingHom]
  obtain ⟨B, _, m, le⟩ : ∃ B : Subalgebra O R, IsCNL B ∧ (∀ i, ψ (.X i) ∈ B) ∧ ∀ x ∈ B, x ∈ M := by
    let B := Algebra.adjoin A (.range fun i => ψ (.X i))
    have : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (Set.forall_mem_range.2 int)
    have cnl := isCNL_of_finite_of_isDomain (algebraMap A B) (RingHom.finite_algebraMap.2 this)
    have le : B ≤ { M with algebraMap_mem' := hα } := Algebra.adjoin_le (Set.range_subset_iff.2 hX)
    exact ⟨B.restrictScalars O, cnl, fun i => Algebra.subset_adjoin (R := A) ⟨i, rfl⟩, le⟩
  have : IsLocalHom (algebraMap O B) := ⟨fun x u => (lo (algebraMap O _ x) (by rw [ψ.commutes]; exact u.map B.val)).map MvPowerSeries.constantCoeff⟩
  obtain ⟨F, h⟩ := AnalyticLocalRing.ex (O := O) (B := B) (fun i => ⟨_, m i⟩) fun i u => Fr.X_mem i (lo _ (u.map B.val))
  obtain ⟨E, k⟩ := Ser.exists_equiv (O := O) (σ := ρ)
  rw [alg_ext (maximalIdeal R) (F := ψ) (G := B.val.comp (F.comp E.symm.toAlgHom)) (fun i u => Fr.X_mem i (lo _ u)) fun i =>
    congrArg Subtype.val ((congrArg F (E.symm_apply_eq.2 (k i).symm)).trans (h i)).symm]
  exact le _ (F _).2

theorem mem_field (g : R →+* k) (M : Subring k) (hα : ∀ a, g (α a) ∈ M) (hX : ∀ i, g (ψ (.X i)) ∈ M) (int : ∀ i, (g.comp α.toRingHom).IsIntegralElem (g (ψ (.X i)))) (y) : g (ψ y) ∈ M :=
  have := RingHom.ker_isPrime g
  have := isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.mk_surjective (I := RingHom.ker g))
  have l := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := RingHom.ker g))
  mem_domain ((Ideal.Quotient.mkₐ O _).comp α) ((Ideal.Quotient.mkₐ O _).comp ψ) (fun y u => lo y (l.1 _ u)) (M.comap g.kerLift) hα hX
    (fun i => (int i).imp fun _ h => ⟨h.1, g.kerLift_injective ((hom_eval₂ ..).trans (h.2.trans (map_zero _).symm))⟩) y
end

theorem int_inc {g : Ser O σ →+* k} {x} : g.IsIntegralElem x → ∀ᶠ s in atTop, (g.comp (inc O s).toRingHom).IsIntegralElem x := fun ⟨P, m, e⟩ => by
  refine (P.support.eventually_all.2 fun n _ => inc_res (P.coeff n)).mono fun s h => ⟨P.map (res O s).toRingHom, m.map _, ?_⟩
  rw [eval₂_map, ← e, eval₂_eq_sum, eval₂_eq_sum]
  exact Finset.sum_congr rfl fun n k => congrArg (g · * _) (h n k)

theorem mem_of_vars (g : Ser O τ →+* k) (Φ : Ser O σ →ₐ[O] Ser O τ) (Ψ : Ser O ρ →ₐ[O] Ser O τ) (M : Subring k) (hΦ : ∀ z, g (Φ z) ∈ M) (hX : ∀ i, g (Ψ (Ser.X O i)) ∈ M)
    (int : ∀ i, (g.comp Φ.toRingHom).IsIntegralElem (g (Ψ (Ser.X O i)))) (y) : g (Ψ y) ∈ M := by
  obtain ⟨t, y, rfl⟩ := exists_inc y
  obtain ⟨s, int⟩ := (eventually_all.2 fun i : t => int_inc (int i)).exists
  obtain ⟨u, a, b⟩ := ((HeckePoints₂.factors Φ s).and (HeckePoints₂.factors Ψ t)).exists
  obtain ⟨α, a⟩ : ∃ α : _ →ₐ[O] _, ∀ y, (inc O u).toRingHom (α y) = Φ (inc O s y) := ⟨(res O u).comp (Φ.comp (inc O s)), a⟩
  obtain ⟨ψ, b⟩ : ∃ ψ : _ →ₐ[O] _, ∀ y, (inc O u).toRingHom (ψ y) = Ψ (inc O t y) := ⟨(res O u).comp (Ψ.comp (inc O t)), b⟩
  rw [← b]
  refine mem_field α ψ (fun y h => ?_) (g.comp (inc O u).toRingHom) M (fun z => by rw [g.comp_apply, a]; exact hΦ _) (fun i => by rw [g.comp_apply, b, inc_X]; exact hX _) (fun i => ?_) y
  · rw [← res_inc y]; exact (IsUnit.of_map Ψ _ (b y ▸ h.map _)).map _
  · rw [g.comp_apply, b, inc_X, show (g.comp (inc O u).toRingHom).comp α.toRingHom = (g.comp Φ.toRingHom).comp (inc O s).toRingHom from RingHom.ext fun z => congrArg g (a z)]
    exact int i

def HasCoeffsIn₄ (M : Subring k) (P : k[X]) : Prop := ∀ l, P.coeff l ∈ M

theorem HasCoeffsIn₄.div {M : Subring k} {P Q : k[X]} (q : HasCoeffsIn₄ M Q) (m : Q.Monic) (h : HasCoeffsIn₄ M P) : HasCoeffsIn₄ M (P /ₘ Q) ∧ HasCoeffsIn₄ M (P %ₘ Q) := by
  obtain ⟨Q, rfl, -, m⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := M.subtype) _).2 fun l => ⟨⟨_, q l⟩, rfl⟩) m
  obtain ⟨P, rfl⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := M.subtype) P).2 fun l => ⟨⟨_, h l⟩, rfl⟩)
  simp only [HasCoeffsIn₄, ← map_divByMonic _ m, ← map_modByMonic _ m, coeff_map]
  exact ⟨fun _ => Subtype.prop _, fun _ => Subtype.prop _⟩

theorem HasCoeffsIn₄.cancel {M : Subring k} {P Q Q' : k[X]} (q : HasCoeffsIn₄ M Q) (m : Q.Monic) (h : HasCoeffsIn₄ M P) (e : P = Q * Q') : HasCoeffsIn₄ M Q' := by
  rw [← mul_divByMonic_cancel_left Q' m, ← e]; exact (q.div m h).1

theorem exists_subring_integralElem (g : A →+* k) : ∃ M : Subring k, (∀ x, x ∈ M ↔ g.IsIntegralElem x) ∧ (∀ z, g z ∈ M) ∧ ∀ (P : A[X]) (Q : k[X]), P.Monic → Q.Monic → Q ∣ P.map g → HasCoeffsIn₄ M Q :=
  letI := g.toAlgebra
  ⟨(integralClosure A k).toSubring, fun _ => .rfl, fun _ => g.isIntegralElem_map, isIntegral_coeff_of_dvd⟩

theorem exists_fac {i : Z →+* R} (inj : Injective i) {g : A →+* R} (h : ∀ a, ∃ z, i z = g a) : ∃ γ : A →+* Z, i.comp γ = g := by
  choose γ e using h
  exact ⟨.mk' ⟨⟨γ, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), RingHom.ext e⟩

variable [IsCNL R]

theorem hensel [IsDomain Z] [CharZero k] {j : R →+* Z} {r : Z →+* k} (un : ∀ a, r (j a) = 0 ↔ ¬ IsUnit a) {x a₀} (e : r x = r (j a₀)) (d) (P : R[X]) (dg : P.natDegree ≤ d)
    (u : IsUnit (P.coeff d)) (z : P.eval₂ j x = 0) (h : ∀ m, r ((derivative^[m] P).eval₂ j x) = 0 → (derivative^[m] P).eval₂ j x = 0) : ∃ a, j a = x := by
  induction d generalizing P with
  | zero => rw [eq_C_of_natDegree_le_zero dg, eval₂_C] at z; exact ((u.map j).ne_zero z).elim
  | succ d ih
  by_cases si : r (P.derivative.eval₂ j x) = 0
  · refine ih P.derivative (P.natDegree_derivative_le.trans (by omega)) ?_ (h 1 si) fun m => h (m + 1)
    rw [coeff_derivative]; exact u.mul ((un _).not_left.1 (by simpa using Nat.cast_add_one_ne_zero d))
  obtain ⟨Q, m, z, si⟩ : ∃ Q : R[X], Q.Monic ∧ Q.eval₂ j x = 0 ∧ r (Q.derivative.eval₂ j x) ≠ 0 :=
    ⟨C ↑u.unit⁻¹ * P, monic_of_natDegree_le_of_coeff_eq_one _ ((natDegree_C_mul_le ..).trans dg) (by simp), by simp [z], by simp [si, un]⟩
  have ev {a} (e : r x = r (j a)) (Q : R[X]) : r (j (Q.eval a)) = r (Q.eval₂ j x) := by rw [hom_eval₂, e]; exact (eval₂_at_apply (r.comp j) a).symm
  obtain ⟨a, rt, near⟩ := HenselianRing.is_henselian (I := maximalIdeal R) Q m a₀ ((un _).1 (by rw [ev e, z, map_zero])) (((un _).not_left.1 (by rwa [ev e])).map _)
  replace e : r x = r (j a) := e.trans (sub_eq_zero.1 (by simpa using (un _).2 near)).symm
  obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 rt
  rw [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, mul_eq_zero, sub_eq_zero] at z
  exact ⟨a, (z.resolve_right fun z => si (by simp [eval₂_sub, z, e])).symm⟩

theorem exists_special [CharZero (ResidueField R)] (φ : R →+* k) (g : A →+* k) (int : ∀ z, φ.IsIntegralElem (g z)) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharZero κ) (ψ : ResidueField R →+* κ) (g' : A →+* κ), (∀ z a, g z = φ a → g' z = ψ (residue R a)) ∧
      ∀ {T Λ : Type} [CommRing T] [CommRing Λ] (f : T →+* A) (ι : Λ →+* T) (J : Ideal T), ((Ideal.Quotient.mk J).comp ι).Finite → J ≤ RingHom.ker (g.comp f) → (∀ t, g' (f t) = 0 → t ∈ J) →
        (∀ z, g (f (ι z)) ∈ φ.range) → ∀ t, g' (f t) ∈ ψ.range → g (f t) ∈ φ.range := by
  obtain ⟨Z, κ₀, _, _, i, j, r₀, inj, rfl, z₀, -, li⟩ := HeckePoints₂.exists_closure φ
  obtain ⟨κ, _, cl, r, z⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (r : Z →+* κ), ∀ m ∈ maximalIdeal R, r (j m) = 0 :=
    ⟨AlgebraicClosure κ₀, _, inferInstance, (algebraMap κ₀ _).comp r₀, fun m h => by simp [z₀ m h]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ResidueField R →+* κ, ∀ a, ψ (residue R a) = r (j a) := ⟨Ideal.Quotient.lift _ (r.comp j) z, fun _ => rfl⟩
  obtain ⟨γ, rfl⟩ := exists_fac inj fun a => li _ (int a)
  have ch := (RingHom.charZero_iff ψ.injective).1 ‹_›
  have := inj.isDomain i
  refine ⟨κ, _, cl, ch, ψ, r.comp γ, fun z a e => (congrArg r (inj e)).trans (hψ a).symm, ?_⟩
  rintro T Λ _ _ f ι J fin le ge fr t ⟨a₀, e⟩
  obtain ⟨a₀, rfl⟩ := residue_surjective a₀
  obtain ⟨P, m, rt⟩ := fin.to_isIntegral (Ideal.Quotient.mk J t)
  rw [← hom_eval₂, Ideal.Quotient.eq_zero_iff_mem] at rt
  obtain ⟨Q, eq, -, m⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := j) (P.map ((γ.comp f).comp ι))).2 fun l => by
    rw [coeff_map]; exact Exists.imp (fun _ h => inj h) (fr _)) (m.map _)
  have ev (m) : (derivative^[m] Q).eval₂ j (γ.comp f t) = γ.comp f ((derivative^[m] P).eval₂ ι t) := by
    rw [← eval_map, ← iterate_derivative_map, eq, iterate_derivative_map, eval_map, hom_eval₂]
  have le {t} (m : t ∈ J) : γ.comp f t = 0 := (map_eq_zero_iff i inj).1 (le m)
  exact (hensel (r := r) (j := j) (x := γ.comp f t) (fun a => ⟨fun z u => ((u.map j).map r).ne_zero z, z a⟩) (e.symm.trans (hψ a₀)) _ Q le_rfl (m.coeff_natDegree ▸ isUnit_one)
    ((ev 0).trans (le rt)) fun m => by rw [ev]; exact fun h => le (ge _ h)).imp fun _ => congrArg i

end ArtinAllFields.EF.RankInduction₂.Purity₃.SimplePrimes
