import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Statement
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.CentredCoordinates
noncomputable section
namespace ArtinSoluble.T
open Filter Ultra Z Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {ι Γ A A' : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [CommRing A']

lemma norm_p_lt : ‖(p : Ultra ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] _), norm_const, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
instance : PComplete p (UltrapowerIntegers p) :=
  ⟨Ball.isAdicComplete (Submodule.fg_span_singleton _) ((Ideal.span_singleton_le_iff_mem _).2 (Ball.mem_max.2 norm_p_lt))⟩

namespace Setting
variable (X : Setting B ι Γ)
instance (J : Finset ι) : IsFiniteZpModule p (X.Tor J) :=
  have := X.zpFinite; have : IsClosed (X.ker J : Set Γ) := Subgroup.isClosed_topologicalClosure _; IsFiniteZpModule.quotient _
lemma ker_le {H : Type} [CommGroup H] [TopologicalSpace H] [T1Space H] (π : Γ →ₜ* H) {J : Finset ι} (h : ∀ i ∉ J, π (X.τ i) = 1) :
    X.ker J ≤ π.toMonoidHom.ker :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.image_subset_iff.2 h)) (isClosed_singleton.preimage π.continuous)
lemma free_tor (J : Finset ι) : IsFreeFamily p fun i : J => (X.τ i : X.Tor J) := fun i => by
  obtain ⟨π, h, k⟩ := X.free i
  exact ⟨⟨QuotientGroup.lift _ _ (X.ker_le π fun j hj => k j fun e => hj (e ▸ i.2)), continuous_quot_lift _ π.continuous⟩, h,
    fun j hj => k j (Subtype.val_injective.ne hj)⟩

variable (A) in
lemma regular [PComplete p A] (J : Finset ι) : ∏ i ∈ J, (of A (X.τ i : X.Tor J) - 1) ∈ nonZeroDivisors _ ∧
    ∀ Θ, (∀ i ∈ J, of A (X.τ i : X.Tor J) - 1 ∣ Θ) → ∏ i ∈ J, (of A (X.τ i : X.Tor J) - 1) ∣ Θ := by
  classical
  have := PComplete.out (p := p) (A := A)
  obtain ⟨N, _, Φ, -, h⟩ := (X.free_tor J).exists_powerSeries (.span {(p : A)}) (Ideal.mem_span_singleton_self _) (fun _ => 1) (by simp)
  simp only [map_one, one_mul] at h
  rw [← Finset.prod_coe_sort]
  refine ⟨prod_mem fun i _ => mem_nonZeroDivisors_of_injective Φ.injective (h i ▸ MvPowerSeries.X_mem_nonzeroDivisors), fun Θ hΘ => ?_⟩
  have k (i : J) : .X i ∣ Φ Θ := h i ▸ map_dvd Φ (hΘ i i.2)
  rw [← map_dvd_iff Φ, map_prod]; simp only [h]
  have key (s : Finset J) (f : MvPowerSeries J (Iwasawa A N)) (k : ∀ i ∈ s, .X i ∣ f) : ∏ i ∈ s, .X i ∣ f := by
    induction s using Finset.induction_on generalizing f with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨f, rfl⟩ := k i (by simp)
      rw [Finset.prod_insert hi]
      refine mul_dvd_mul_left _ (ih f fun j hj => MvPowerSeries.X_dvd_iff.2 fun m hm => ?_)
      have e := MvPowerSeries.X_dvd_iff.1 (k j (by simp [hj])) (Finsupp.single i 1 + m) (by simp [hm, ne_of_mem_of_not_mem hj hi])
      rwa [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul] at e
  exact key _ _ fun i _ => k i

variable {X} {Θ : X.Series A} {D D' : Finset ι → Iwasawa A (X.Tor ∅)}
lemma IsLead.unique [PComplete p A] (h : X.IsLead Θ D) (h' : X.IsLead Θ D') : D = D' := funext fun J => by
  obtain ⟨a, e, h⟩ := h J; obtain ⟨a', e', h'⟩ := h' J
  rw [← h, ← h', (mul_cancel_right_mem_nonZeroDivisors (X.regular A J).1).1 (e.symm.trans e')]
lemma IsLead.map (h : X.IsLead Θ D) (f : A →+* A') : X.IsLead (fun J => mapCoeff _ f (Θ J)) fun J => mapCoeff _ f (D J) := fun J =>
  let ⟨a, e, h⟩ := h J; ⟨mapCoeff _ f a, by simp [e], by rw [push_mapCoeff, h]⟩
lemma exists_lead [PComplete p A] [PComplete p A'] (x : ℕ → A →+* A') (hx : ∀ a, (∀ n, x n a = 0) → a = 0)
    (h : ∀ n, ∃ D, X.IsLead (fun J => mapCoeff _ (x n) (Θ J)) D) : ∃ D, X.IsLead Θ D := by
  have k (J) := (X.regular A J).2 (Θ J) fun i hi => by
    have m : Θ J ∈ augIdeal A {(X.τ i : X.Tor J)} := mem_augIdeal_iff.2 fun U hU => by
      ext g; refine hx _ fun n => ?_
      obtain ⟨a, e, -⟩ := (h n).choose_spec J
      rw [← coeff_proj_mapCoeff, show mapCoeff _ (x n) (Θ J) = _ from e, mem_augIdeal_iff.1 (Ideal.mul_mem_left _ _
        (Ideal.prod_mem _ hi (of_sub_one_mem_augIdeal (Set.mem_singleton _)))) U hU]; rfl
    rwa [augIdeal, Set.image_singleton, Ideal.mem_span_singleton] at m
  choose a ha using k
  exact ⟨_, fun J => ⟨a J, (ha J).trans (mul_comm _ _), rfl⟩⟩
lemma isKatz_map {π η} {Θ : Bool → X.Series A} (f : A →+* A') (x : A' →+* UltrapowerIntegers p) :
    X.IsKatz π x η (fun s J => mapCoeff _ f (Θ s J)) ↔ X.IsKatz π (x.comp f) η Θ := by
  simp only [IsKatz, Base.IsMeas, coeff_proj_mapCoeff, RingHom.comp_apply]
end Setting

lemma HasClassical.exists_seq [IsDomain A] [IsLocalRing A] {pts : Set (A →+* UltrapowerIntegers p)} (h : HasClassical pts) (P : Ideal A) :
    IsNoetherianRing A ∧ ∃ x : ℕ → A →+* UltrapowerIntegers p, (∀ n, x n ∈ pts) ∧ (∀ n, (maximalIdeal _).comap (x n) = maximalIdeal A) ∧
      Function.Injective (limPt x) ∧ (P.IsPrime ∧ P.height = 1 ∧ (p : A) ∈ P → centre x = P) := by
  obtain ⟨O, _, _, _, _, j, l, f, a, -, -, hi, hf, a0, h⟩ := h
  obtain ⟨x, hx, h1, h2⟩ : ∃ x : ℕ → A →+* UltrapowerIntegers p, (∀ n, IsRootPt p j ((x n).comp f)) ∧ Function.Injective (limPt x) ∧
      (P.IsPrime ∧ P.height = 1 ∧ (p : A) ∈ P → centre x = P) := by
    by_cases k : P.IsPrime ∧ P.height = 1 ∧ (p : A) ∈ P
    · exact (exists_centred norm_p_lt j f hi hf P (hP := k.1) k.2.1 k.2.2).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    · exact (exists_generic norm_p_lt j f hi hf 0).imp fun _ h => ⟨h.1, h.2.1, fun h => (k h).elim⟩
  obtain ⟨s, hs, e⟩ := exists_reindex (s := fun n => x n a ≠ 0)
    (Ultrafilter.eventually_not.2 fun k => a0 (h1 (Ball.lim_congr (k.mono fun n k => k.trans (map_zero (x n)).symm))))
  have e : limPt (fun n => x (s n)) = limPt x := RingHom.ext fun a => Ball.lim_congr (e.mono fun n e => congrArg (x · a) e)
  exact ⟨by algebraize [f]; exact .of_finite (MvPowerSeries (Fin l) O) A, fun n => x (s n), fun n => h _ (hx _).lin (hx _).root (hs n),
    fun n => eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf.to_isIntegral _
      (by rw [Ideal.comap_comap, (hx _).loc]; infer_instance)), e ▸ h1, by rwa [centre, e]⟩

theorem lagrangianInFamily_of_lagrangianAtClassicalPoint (hT : LagrangianAtClassicalPoint B) : LagrangianInFamily B := by
  intro ι Γ A _ dec _ _ _ _ _ _ _ _ X Δ Θ cx hM hΔ hC
  let o : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  clear_value o
  obtain rfl : dec = o.toDecidableEq := Subsingleton.elim _ _
  have pt (x : A →+* UltrapowerIntegers p) (h : ∃ π, X.IsTame π ∧ Preserves Δ π ∧ X.IsKatz π x (fun g => ofZp p (X.half g)) Θ) :=
    hT ι Γ X Δ _ (fun s J => mapCoeff _ x (Θ s J)) cx hM hΔ h.choose_spec.1 h.choose_spec.2.1 ((Setting.isKatz_map x _).2 h.choose_spec.2.2)
  obtain ⟨_, y, hy, yl, yi, -⟩ := hC.exists_seq ⊥
  have : PComplete p A := .of_mem (maximalIdeal A) ((yl 0).le (by rw [Ideal.mem_comap, map_natCast]; exact PComplete.mem_maximalIdeal p _))
  have dense (a) (h : ∀ n, y n a = 0) : a = 0 := yi (by simp only [limPt_apply, h, map_zero (y _)])
  choose D hD using fun s => Setting.exists_lead (Θ := Θ s) y dense fun n => let ⟨D, h, _⟩ := (pt _ (hy n)).2; ⟨D s, h s⟩
  refine ⟨fun s J hJ => eq_zero_of_forall_mapCoeff y dense fun n => (pt _ (hy n)).1 s J hJ, D, hD, fun 𝔓 χ hχ h1 h2 h3 hu hinv => ?_⟩
  obtain ⟨-, x, hx, xl, xi, xc⟩ := hC.exists_seq 𝔓
  obtain rfl := xc ⟨h1, h2, h3⟩
  have key (n) : ∃ (U U' : UltrapowerIntegers p) (P P' : Finset ι → UltrapowerIntegers p), KatzPair (p ^ X.m) X.r P P' ∧
      (∀ J, x n (eval (.id A) _ χ hχ (D false J)) = U * P J ^ 2) ∧ (∀ J, x n (eval (.id A) _ χ hχ (D true J)) = U' * P' J ^ 2) ∧
      ∀ e, (∃ δ ∈ Δ, X.Permutes δ e) → Equivariant e (.id _) P ∧ Equivariant e (.id _) P' := by
    obtain ⟨E, hE, U, U', P, P', -, -, k, e, e', eq⟩ := (pt _ (hx n)).2
    have := Ball.isAdicComplete ((maximalIdeal A).fg_of_isNoetherianRing.map (x n)) (Ideal.map_le_iff_le_comap.2 (xl n).ge)
    let ev := eval (.id (UltrapowerIntegers p)) _ _ (hχ.map (x n) le_rfl)
    have hev (s J) : x n (eval (.id A) _ χ hχ (D s J)) = ev (E s J) := by
      rw [(hE s).unique ((hD s).map (x n)), eval_mapCoeff, map_eval _ _ _ _ le_rfl]; rfl
    refine ⟨ev U, ev U', _, _, k.map ev, fun J => by rw [hev, e]; simp, fun J => by rw [hev, e']; simp, fun σ ⟨δ, hδ, hσ⟩ => ?_⟩
    let c : X.K.toSubgroup →* X.K.toSubgroup := ((MulAut.conj δ).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _
      fun g => hΔ.galois.conj_mem δ hδ g g.2
    have := X.zpFinite
    obtain ⟨b, hb⟩ : ∃ b : Γ →* Γ, ∀ g, b (X.γ g) = X.γ (c g) :=
      ⟨_, X.γ.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv X.surj)
        ⟨X.γ.toMonoidHom.comp c, fun g => hΔ.acts δ hδ g (c g) rfl⟩⟩
    have hk := X.ker_le (J := ∅) ⟨(QuotientGroup.mk' (X.ker ∅)).comp b, IsFiniteZpModule.continuous ((QuotientGroup.mk' (X.ker ∅)).comp b)⟩ fun i _ =>
      (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        ⟨σ i, by simp, ((hb _).trans ((hσ i).2 _ rfl)).symm⟩))
    let a : X.Tor ∅ →ₜ* X.Tor ∅ := ⟨QuotientGroup.lift _ _ hk, IsFiniteZpModule.continuous (QuotientGroup.lift _ _ hk)⟩
    have ha (g) : a (X.tautologicalCharacter ∅ g) = X.tautologicalCharacter ∅ (c g) := congrArg QuotientGroup.mk (hb g)
    clear_value a
    have fix (u) : ev (push _ a u) = ev u := by
      rw [eval_push]; congr 2; refine MonoidHom.ext fun g => ?_
      obtain ⟨g, rfl⟩ : ∃ g', X.tautologicalCharacter ∅ g' = g := QuotientGroup.mk_surjective.comp X.surj g
      exact congrArg (Units.map _) ((congrArg χ (ha g)).trans (hinv δ hδ g (c g) rfl))
    refine (eq (σ, (push _ a).toRingHom) ⟨δ, hδ, a, hσ, fun g h e => (ha g).trans (congrArg _ (Subtype.ext e.symm)), rfl⟩).imp ?_ ?_ <;>
      exact fun h J => ((fix _).symm.trans (congrArg ev (h J))).trans (map_zsmul _ _ _)
  choose U U' P P' k e e' eq using key
  obtain ⟨M, M', h, -⟩ := ((KatzPair.pi k).map Ball.lim).isMatrices (U := Ball.lim U) (U' := Ball.lim U')
    (D := limPt x ∘ eval (.id A) _ χ hχ ∘ D false) (D' := limPt x ∘ eval (.id A) _ χ hχ ∘ D true) (Δ := {e | ∃ δ ∈ Δ, X.Permutes δ e})
    (fun J => by simp only [Function.comp, limPt_apply, e, ← map_pow, ← map_mul]; rfl)
    (fun J => by simp only [Function.comp, limPt_apply, e', ← map_pow, ← map_mul]; rfl)
    (not_not.1 (hu false)) (not_not.1 (hu true)) fun σ hσ =>
      ⟨fun J => (congrArg Ball.lim (funext fun n => (eq n σ hσ).1 J)).trans (map_zsmul Ball.lim _ _),
       fun J => (congrArg Ball.lim (funext fun n => (eq n σ hσ).2 J)).trans (map_zsmul Ball.lim _ _)⟩
  exact ⟨_, _, inferInstance, inferInstance, limPt x, xi, rfl, M, M', h⟩
end ArtinSoluble.T
