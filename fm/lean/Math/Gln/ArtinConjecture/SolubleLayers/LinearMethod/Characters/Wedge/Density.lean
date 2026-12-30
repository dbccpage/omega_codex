import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.DualExponentials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TestClassLinearForm
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
open C Filter Function
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) {a : ℕ} {χ : Rec.Char p 𝒢}

theorem lin_scalar {F V Y : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] (T D : V →ₗ[F] Y)
    (h : ∀ v, ∃ l : F, T v = l • D v) : ∃ l : F, ∀ v, T v = l • D v := by
  choose l h using h
  by_cases! z : ∀ v, D v = 0
  · exact ⟨0, by simp [h, z]⟩
  obtain ⟨u, hu⟩ := z
  refine ⟨l u, fun v => ?_⟩
  by_cases! dep : ∃ t : F, t • D u = D v
  · obtain ⟨t, e⟩ := dep
    have := h (v - t • u)
    rwa [map_sub, map_sub, map_smul, map_smul, h u, smul_comm, e, sub_self, smul_zero, sub_eq_zero] at this
  have := h (u + v)
  rw [map_add, map_add, h, h, smul_add] at this
  obtain ⟨a, b⟩ := ((LinearIndependent.pair_iff' hu).2 dep).eq_of_pair this
  rw [h, a, b]

theorem multi_scalar {F V Y : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
    (T D : MultilinearMap F (fun _ : Fin a => V) Y) (h : ∀ v, ∃ l : F, T v = l • D v) : ∃ l : F, ∀ v, T v = l • D v := by
  induction a with
  | zero => exact (h 0).imp fun _ h v => Subsingleton.elim 0 v ▸ h
  | succ a ih =>
    exact (lin_scalar T.curryLeft D.curryLeft fun v => (ih (T.curryLeft v) (D.curryLeft v) fun _ => h _).imp fun _ e => MultilinearMap.ext e).imp
      fun l e v => by simpa using DFunLike.congr_fun (e (v 0)) (Fin.tail v)

theorem exists_sum_pl_eq_scalar_mul {F G X : Type} [Field F] {n} (E : Fin n → Fin a → G → F) (θ : Fin n → X → F) (h : X → Fin a → G → F)
    (cross : ∀ c x y, (∑ l, pl c (E l) * θ l x) * pl c (h y) = (∑ l, pl c (E l) * θ l y) * pl c (h x))
    (zero : ∀ c, (∀ x, pl c (h x) = 0) → ∀ l, pl c (E l) = 0) : ∃ t, ∀ c x, ∑ l, pl c (E l) * θ l x = t * pl c (h x) := by
  obtain ⟨P, hP⟩ : ∃ P : _ → MultilinearMap F (fun _ : Fin a => G →₀ F) F, ∀ h c, P h c = pl c h :=
    ⟨fun h => (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun j => Finsupp.linearCombination F (h j))).toMultilinearMap, fun _ _ => rfl⟩
  have := multi_scalar (.pi fun x => ∑ l, θ l x • P (E l)) (.pi fun x => P (h x))
  simp [funext_iff, hP, mul_comm (θ _ _)] at this
  refine this fun c => ?_
  by_cases! z : ∀ x, pl c (h x) = 0
  · simp [z, zero c z]
  obtain ⟨y, hy⟩ := z
  exact ⟨(∑ l, pl c (E l) * θ l y) / pl c (h y), fun x => by rw [div_mul_eq_mul_div, eq_div_iff hy, cross]⟩

theorem two_term {σ : Type} [Fintype σ] [DecidableEq σ] (x) (g : Option σ → K.fixingSubgroup) : ∃ u v : σ → GaloisCommutatorSubgroup K, ∀ χ (h : Option σ → _),
    (∀ j, IsCharacterCocycle A χ (h j)) → (∀ g, (∀ i, cb A χ (g i) = 0) → mn h g = 0) →
    cb A χ x ^ (Fintype.card σ + 1) * mn h g = mn h (Option.elim' x fun i => u i) + (cb A χ (g none) - 1) * mn h (Option.elim' x fun i => v i) := by
  refine ⟨fun i => commutatorOf (commutatorOf x (g none) * x) (g (some i)), fun i => commutatorOf x (g (some i)), fun χ h z van => ?_⟩
  have slot (g : σ → _) : IsCharacterCocycle A χ fun x => mn h (Option.elim' x g) := by
    obtain ⟨L, e⟩ : ∃ L : (Option σ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ x, mn h (Option.elim' x g) = L (h · x) :=
      ⟨(Matrix.detRowAlternating (n := Option σ) (R := ℂ_[p])).toMultilinearMap.toLinearMap (fun i j => h j (Option.elim' 1 g i)) none, fun x =>
        congrArg (Matrix.detRowAlternating (n := Option σ) (R := ℂ_[p])) (by funext i j; cases i <;> simp)⟩
    simp only [e]
    exact ⟨fun a b => by dsimp only; rw [← smul_eq_mul (χ.toC _), ← map_smul, ← map_add]; exact congrArg L (funext fun j => (z j).1 a b),
      L.continuous_on_pi.comp (continuous_pi fun j => (z j).2)⟩
  have rows (x) (g : σ → _) : mn h (Option.elim' x fun i => (commutatorOf x (g i)).1) = cb A χ x ^ Fintype.card σ * mn h (Option.elim' x g) := by
    refine Eq.trans ?_ ((Matrix.det_mul_column (Option.elim' 1 fun _ => cb A χ x) _).trans (congrArg (· * _) (by simp)))
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Option.elim' 0 fun i => -cb A χ (g i)) none rfl ?_
    rintro (_ | i) j
    · simp
    · simp [(z j).apply_commutatorOf]; ring
  have add {f} (z : IsCharacterCocycle A χ f) (c : GaloisCommutatorSubgroup K) : f (c * x) = f c + f x := by
    rw [z.1, show χ.toC (A.gal c) = 1 from sub_eq_zero.1 (cb_commutator_eq_zero c), one_mul]
  have e := rows (commutatorOf x (g none) * x) fun i => g (some i)
  rw [add (slot _), van _ (by rintro (_ | _) <;> exact cb_commutator_eq_zero _), add (slot _), add zc_cb_self, cb_commutator_eq_zero, zero_add, zero_add, (slot _).apply_commutatorOf,
    show Option.elim' (g none) (fun i => g (some i)) = g by funext i; cases i <;> rfl] at e
  rw [e, rows]; ring

set_option maxHeartbeats 600000 in
theorem dense {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} (hp : 7 ≤ p) (hs : IsList K s) (z : P.Roots p) (t : Bool) (η : Rec.Char p 𝒢) {k}
    (hη : Rec.HasIntegerWeights (η.on A.art) k) (hk : ∀ i, 1 ≤ k (Rec.emb K (s t i))) :
    ∃ S : Subring (Rec.Char p 𝒢 × (Fin a → GaloisCommutatorSubgroup K →₀ ℂ_[p]) → ℂ_[p]), (∀ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), (fun x => f x.1) ∈ S) ∧
      (∀ E : Fin a → _, (∀ j, IsUniversalCharCocycle A (E j)) → (fun x => pl x.2 fun j g => atC x.1 (E j g.1)) ∈ S) ∧
      ∀ F ∈ S, (∀ θ, IsOfFinOrder θ → ∀ e c, A.IsExps z (η * θ) k (s t) e → (∀ i j, Gal.val (c i) (fun g : GaloisCommutatorSubgroup K => e j g.1.1) = 0) → F (η * θ, c) = 0) →
        ∀ χ c, F (χ, c) = 0 := by
  classical
  obtain ⟨ev, hev⟩ : ∃ ev : MvPolynomial (Fin a × {E // IsUniversalCharCocycle A E}) (Iwasawa (Rec.CompletedUnramifiedIntegers p K) 𝒢) →+* (Rec.Char p 𝒢 × (Fin a → GaloisCommutatorSubgroup K →₀ ℂ_[p]) → ℂ_[p]),
      ∀ Φ x, ev Φ x = Φ.eval₂ x.1.val fun v => Gal.val (x.2 v.1) fun g => atC x.1 (v.2.1 g.1) :=
    ⟨Pi.ringHom fun x => MvPolynomial.eval₂Hom x.1.val fun v => Gal.val (x.2 v.1) fun g => atC x.1 (v.2.1 g.1), fun _ _ => rfl⟩
  refine ⟨ev.range, ?_, fun E hE => ?_, ?_⟩
  · rintro _ ⟨θ, rfl⟩; exact ⟨.C θ, funext fun x => by rw [hev, MvPolynomial.eval₂_C]; rfl⟩
  · convert Rec.Ops.det_mem ev.range (B := .of fun i j => ev (.X (i, ⟨_, hE j⟩))) fun _ _ => ⟨_, rfl⟩ using 1
    funext x; simp [pl, Matrix.det_apply', hev]
  rintro _ ⟨Φ, rfl⟩ H χ c
  let ι : ℤ_[p] →+* Rec.CompletedUnramifiedIntegers p K := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun a => show algebraMap ℚ_[p] ℂ_[p] a ∈ Rec.CompletedUnramifiedIntegers p K from
    ⟨(Rec.emb K 1).commutes a ▸ Rec.LF.emb_mem_Wf _ _, (norm_algebraMap' ℂ_[p] (a : ℚ_[p])).trans_le a.2⟩
  let _ := ι.toAlgebra
  have dvr := Rec.LF.isDiscreteValuationRing_Wi (p := p) (K := K)
  have nm (a : Rec.CompletedUnramifiedIntegers p K) : ‖algebraMap _ (Mix.𝕌 p) a‖ = ‖a.1‖ := Ultra.norm_const a.1
  have : FaithfulSMul (Rec.CompletedUnramifiedIntegers p K) (Mix.𝕌 p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((algebraMap ℂ_[p] (Mix.𝕌 p)).injective.comp Subtype.val_injective)
  have : Mix.Coef p (Rec.CompletedUnramifiedIntegers p K) := ⟨dvr, fun a => (nm a).trans_le a.2.2, fun a h => (nm a).trans_lt (not_le.1 (mt Rec.IwasawaFamilies.isUnit_iff.2 h)), fun _ => rfl⟩
  have : IsAdicComplete (IsLocalRing.maximalIdeal (Rec.CompletedUnramifiedIntegers p K)) (Rec.CompletedUnramifiedIntegers p K) := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Rec.CompletedUnramifiedIntegers p K)
    obtain ⟨J, _, -, a, b⟩ := Rec.IwasawaFamilies.exists_ideal {π}
    rwa [(hπ.maximalIdeal_eq.trans_le ((Ideal.span_singleton_le_iff_mem _).2 (b π (by simp) (not_le.1 (mt Rec.IwasawaFamilies.isUnit_iff.2 hπ.1))))).antisymm
      fun x h u => (a x h).not_ge (Rec.IwasawaFamilies.isUnit_iff.1 u)]
  have : CA.IsCNL (Rec.CompletedUnramifiedIntegers p K) := {}
  let up (c : GaloisCommutatorSubgroup K →₀ Qp p) := c.mapRange (algebraMap (Qp p) ℂ_[p]) (map_zero _)
  have val (c h) : Gal.val (up c) h = c.sum fun g x => x • h g := by
    rw [Gal.val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]; simp only [algebraMap_smul]
  have iff (χ : Rec.Char p 𝒢) (c : Fin a → GaloisCommutatorSubgroup K →₀ Qp p) : (∀ f : Iwasawa (Rec.CompletedUnramifiedIntegers p K) 𝒢 →ₐ[Rec.CompletedUnramifiedIntegers p K] Mix.𝕌 p, (∀ g, f (Iwasawa.of _ g) = Mix.emb (χ g : Qp p)) →
      Φ.eval₂ f.toRingHom (fun x => Mix.emb (Gal.val (c x.1) fun g => at₀ χ (x.2.1 g.1))) = 0) ↔ ev Φ (χ, fun i => up (c i)) = 0 := by
    obtain ⟨f, h1, -, -, h2⟩ := Mix.PointsOnArcs.exists_pt_mem (Rec.CompletedUnramifiedIntegers p K) χ fun g => by rw [← norm_algebraMap' ℂ_[p], map_sub, map_one]; exact χ.norm_sub_one g
    have e : (algebraMap ℂ_[p] (Mix.𝕌 p)).comp χ.val = f.toRingHom := congrArg AlgHom.toRingHom (h2 ⟨(algebraMap ℂ_[p] (Mix.𝕌 p)).comp χ.val,
      fun r => congrArg (algebraMap ℂ_[p] (Mix.𝕌 p)) (χ.val_algebraMap r)⟩ fun g => congrArg (algebraMap ℂ_[p] (Mix.𝕌 p)) (χ.val_of g))
    have v (c) (E : GaloisCommutatorSubgroup K → _) : Gal.val (up c) (fun g => atC χ (E g)) = algebraMap (Qp p) ℂ_[p] (Gal.val c fun g => at₀ χ (E g)) := by
      rw [val, Gal.val, Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun _ _ => by rw [smul_eq_mul, map_mul, Algebra.smul_def]; rfl
    rw [hev, ← map_eq_zero (algebraMap ℂ_[p] (Mix.𝕌 p)), MvPolynomial.eval₂_comp_left, e]
    simp only [v]
    exact ⟨fun h => h f h1, fun h f' e => h2 f' e ▸ h⟩
  have D (c) := (iff χ c).1 (dense_local A hp hs z t (.id 𝒢) (fun g (e : g = 1) => e ▸ .one) (h := Subtype.val) Subtype.prop Φ η hη hk
    (fun χ fin e c ex k => (iff χ c).2 (by
      obtain ⟨θ, rfl⟩ := mul_left_surjective η χ
      rw [mul_div_cancel_left] at fin
      exact H θ fin e _ ⟨by simpa using Rec.Ops.hasIntegerWeights_mul A hη (A.hasIntegerWeights_of_finite fin), ex⟩ fun i j => (val _ _).trans (k i j))) χ c)
  suffices ∀ v : Fin a × GaloisCommutatorSubgroup K → ℂ_[p], ev Φ (χ, fun i => ∑ g ∈ (c i).support, .single g (v (i, g))) = 0 from
    (congrArg (fun c => ev Φ (χ, c)) (funext fun i => (c i).sum_single.symm)).trans (this fun x => c x.1 x.2)
  refine isClosed_property (DenseRange.piMap fun _ => UniformSpace.Completion.denseRange_coe (α := Qp p)) (isClosed_eq ?_ continuous_const) fun v => ?_
  · simp only [hev, MvPolynomial.eval₂_eq_eval_map, Gal.val, map_sum, Finsupp.linearCombination_single, smul_eq_mul]
    exact (MvPolynomial.continuous_eval _).comp (by fun_prop)
  · have := D fun i => ∑ g ∈ (c i).support, .single g (v (i, g))
    simp only [up, Finsupp.mapRange_finset_sum, Finsupp.mapRange_single] at this
    exact this

variable {A} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢} (hd : IsDet₀ A d) (rk : Module.finrank ℚ_[p] K = 2 * a)

abbrev contr (d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢) (χ : Rec.Char p 𝒢) (x : K.fixingSubgroup) (g : Fin a → GaloisCommutatorSubgroup K) 
    (c : Fin a → K.fixingSubgroup →₀ ℂ_[p]) : ℂ_[p] :=
  Gal.app (fun g => atC χ (d g)) (cat (fun i => .single (Option.elim' x (fun j => (g j).1) i) 1) c)

include hd rk

theorem contr_iff (hχ : χ ≠ A.eps) {x} (hx : cb A χ x ≠ 0) {e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]} (he : ∀ i, IsCharacterCocycle A χ fun g => e i g) {c : Fin a → _}
    (hc : ∀ i, Gal.val (c i) (cb A χ) = 0) (w v : ℂ_[p]) : (∀ g, w * contr d χ x g c = v * (cb A χ x * dt e g)) ↔
      ∀ h y, (∀ j, IsCharacterCocycle A χ (h j)) → IsWedge₀ A d χ e h y → w * pl c h = v * y := by
  have := pos_of_rank rk
  obtain ⟨V⟩ := exists_vol hd rk hχ
  refine Iff.trans ?_ (V.dagger_iff (.id _) (zc_option_elim he) w v c)
  obtain ⟨f, zf, hf⟩ := V.exists_contr' c
  simp only [contr, RingHom.id_apply, hf]
  refine ⟨fun H g => ?_, fun H g => by rw [H, mn_elim_eq_mul_det _ _ _ fun _ => cb_commutator_eq_zero _]⟩
  obtain ⟨u, u', T⟩ := two_term A x g
  rw [← mul_right_inj' (pow_ne_zero (Fintype.card (Fin a) + 1) hx), mul_left_comm _ w, mul_left_comm _ v,
    T χ f zf fun g h => (hf g).symm.trans (V.app_eq_zero zc_cb_self (fun e => hx (congrFun e x)) h hc),
    T χ _ (zc_option_elim he) fun g h => Matrix.det_eq_zero_of_column_eq_zero none h, mn_elim_eq_mul_det _ _ _ fun _ => cb_commutator_eq_zero _, mn_elim_eq_mul_det _ _ _ fun _ => cb_commutator_eq_zero _]
  linear_combination H u + (cb A χ (g none) - 1) * H u'

theorem den_mem (x) (y : 𝒢) (R : Rec.Char p 𝒢 → ℂ_[p] → Prop) (hR : ∀ χ t, R χ t → χ ≠ A.eps ∧ cb A χ x ≠ 0)
    (H : ∀ u : _ → GaloisCommutatorSubgroup K, ∃ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ t, R χ t → f χ = t * atC χ (d (Option.elim' x fun i => u i))) :
    ∃ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ t, R χ t → f χ = t * cb A χ x ^ (a + a + 1) * (χ.toC y - A.eps.toC y) := by
  choose f hf H using H
  have all (g) : ∃ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ t, R χ t → f χ = t * (cb A χ x ^ (Fintype.card (Fin a ⊕ Fin a) + 1) * atC χ (d g)) := by
    obtain ⟨u, v, T⟩ := two_term A x g
    refine ⟨_, add_mem (hf u) (mul_mem (sub_mem (sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa (A.gal (g none))) (one_mem _)) (one_mem _)) (hf v)), fun χ t r => ?_⟩
    obtain ⟨V⟩ := exists_vol hd rk (hR χ t r).1
    have := T χ (cat (V.fn (Matrix.toCols₁ (n₂ := Fin a) 1)) (V.fn (Matrix.toCols₂ (n₁ := Option (Fin a)) 1))) (by rintro (_ | _ | _) <;> exact V.fn_mem _ _)
    simp only [V.wedge_fn, Matrix.fromCols_toCols, Matrix.det_one, one_mul] at this
    rw [this fun g h => ?_]
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, H _ χ t r]; ring
    obtain ⟨b, e⟩ := (V.mem _).1 zc_cb_self
    exact (V.det g).trans (Matrix.exists_mulVec_eq_zero_iff.1 ⟨b, fun h => (hR χ t r).2 (by rw [e, h, dotProduct_zero]), funext fun i => (e _).symm.trans (h _)⟩)
  choose F hF all using all
  obtain ⟨P, eq⟩ := exists_universalCharacterModule_det hd rk
  obtain ⟨c, hc⟩ := exists_dot P y
  choose g w hg using P.exists_minor
  refine ⟨_, sum_mem (t := .univ) fun j _ => mul_mem (atC_mem K (w j * c j)).1 (hF (g j)), fun χ t r => ?_⟩
  rw [← hc, dotProduct, map_sum, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg j, ← eq, Pi.mul_apply, all _ χ t r]; simp only [map_mul, Fintype.card_sum, Fintype.card_fin]; ring

end ArtinSoluble.L.CharacterCase.CocycleWedge
