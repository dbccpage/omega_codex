import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowersStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
section
variable (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V]
def continuousAdditiveHoms : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {l | Continuous l ∧ ∀ u v, l (u * v) = l u + l v}
  add_mem' a b := ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  zero_mem' := ⟨continuous_zero, fun _ _ => by simp⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun u v => by simp only [Pi.smul_apply, a.2, smul_add]⟩
variable {p V}
def dualNumberDeformedCharacter (ψ : V →* ℂ_[p]) (l : continuousAdditiveHoms p V) : V →* DualNumber ℂ_[p] where
  toFun v := inl (ψ v) + inr (ψ v * l.1 v)
  map_one' := by rw [show l.1 1 = 0 by simpa using l.2.2 1 1]; ext <;> simp
  map_mul' u v := by
    rw [l.2.2]
    ext
    · simp
    · simp; ring
theorem dualNumberDeformedCharacter_fst (ψ : V →* ℂ_[p]) (l : continuousAdditiveHoms p V) (v : V) : (dualNumberDeformedCharacter ψ l v).fst = ψ v := by simp [dualNumberDeformedCharacter]
theorem dualNumberDeformedCharacter_snd (ψ : V →* ℂ_[p]) (l : continuousAdditiveHoms p V) (v : V) : (dualNumberDeformedCharacter ψ l v).snd = ψ v * l.1 v := by simp [dualNumberDeformedCharacter]
theorem continuous_dualNumberDeformedCharacter {ψ : V →* ℂ_[p]} (c : Continuous ψ) (l : continuousAdditiveHoms p V) : Continuous (dualNumberDeformedCharacter ψ l) := (TrivSqZeroExt.continuous_inl.comp c).add (TrivSqZeroExt.continuous_inr.comp (c.mul l.2.1))
def continuousAdditiveHomComp (σ : MulAut V) (c : Continuous σ) (l : continuousAdditiveHoms p V) : continuousAdditiveHoms p V := ⟨l.1 ∘ σ, l.2.1.comp c, fun u v => by simp [l.2.2]⟩
end
theorem apply_comp_comm_of_mul_eq_mul {K H : Type} [Field K] (φ : H → K) (s t : H → H) (a : ∀ l m, φ l * φ (s m) = φ (s l) * φ m) (b : ∀ l m, φ l * φ (t m) = φ (t l) * φ m) (l : H) : φ (s (t l)) = φ (t (s l)) := by
  by_cases n : ∀ m, φ m = 0
  · rw [n, n]
  obtain ⟨m, n⟩ := not_forall.1 n
  refine mul_left_cancel₀ n (mul_left_cancel₀ n ?_)
  linear_combination φ m * a m (t l) - φ m * b m (s l) + φ (s m) * b m l - φ (t m) * a m l
theorem exists_gradient_deformedCharacter : ForallSurfaceLayer fun p _ _ _ _ G O _ x _ => (∀ ψ ψ' : O →* DualNumber ℂ_[p], Continuous ψ → Continuous ψ' → (∀ i, ψ (x i) = ψ' (x i)) → ψ = ψ') ∧ ∀ ψ : O →* ℂ_[p], ∀ k, ∃ φ : continuousAdditiveHoms p O →ₗ[ℂ_[p]] ℂ_[p],
    Continuous ψ → ψ ≠ 1 → k ∈ HomologyTrivialStabilizer₂ p G O → ∀ l, (∃ γ, IsTracePowerOverDet (dualNumberDeformedCharacter ψ l) k γ) ∧ ∀ γ, IsTracePowerOverDet (dualNumberDeformedCharacter ψ l) k γ → γ.snd = φ l := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ hO hx
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx
  have j := foxMatrixStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx
  have ex : ∀ (ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p]) ψ, ev.toMonoidHom.comp χ = ψ → ∀ i, ev (X i) = ψ (x i) - 1 := fun ev ψ e i => by
    rw [← e, eq_sub_iff_add_eq', ← map_one ev, ← map_add, ← hx.2.2.2]; rfl
  refine ⟨fun ψ ψ' c c' e => ?_, fun ψ k => ?_⟩
  · obtain ⟨ev, u, v⟩ := f3 ψ c
    obtain ⟨ev', u', v'⟩ := f3 ψ' c'
    rw [← v, ← v', continuous_eval_mvPowerSeries_ext u u' fun i => by rw [ex _ _ v, ex _ _ v', e]]
  by_cases hh : Continuous ψ ∧ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
  swap
  · exact ⟨0, fun c _ m => absurd ⟨c, m⟩ hh⟩
  obtain ⟨c, hk⟩ := hh
  obtain ⟨J, t, δ, hJ⟩ := (j k hk).1
  obtain ⟨u, hu⟩ := (isUnit_of_isSurfaceCohomologyMatrix hJ).exists_left_inv
  have e' : t ^ (2 * h - 2) * u * δ = t ^ (2 * h - 2) := by rw [mul_assoc, hu, mul_one]
  obtain ⟨e0, c0, v0⟩ := f3 _ (continuous_dualNumberDeformedCharacter c 0)
  refine ⟨∑ i, (ψ (x i) * klF e0 (pderiv (R := ℤ_[p]) i (t ^ (2 * h - 2) * u))) • (LinearMap.proj (x i)).comp (continuousAdditiveHoms p O).subtype, fun _ n _ l => ?_⟩
  obtain ⟨ev, hev, v⟩ := f3 _ (continuous_dualNumberDeformedCharacter c l)
  obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev v.symm (by
    by_contra! o
    refine n (MonoidHom.ext fun y => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ l, ← v]
    exact kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using o i) y)
  have A4 : ev (t ^ (2 * h - 2) * u) * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology (dualNumberDeformedCharacter ψ l)) := by
    rw [A2, A3, ← map_mul, e', Module.finrank_eq_card_basis B, Fintype.card_fin, map_pow]
  refine ⟨⟨_, A, A1, A4⟩, ?_⟩
  rintro γ ⟨A', B1, B2⟩
  obtain rfl : A' = A := induced_cohomology_map_unique B1 A1
  rw [← A4, A3, ((isUnit_of_isSurfaceCohomologyMatrix hJ).map ev).mul_left_inj] at B2
  rw [B2, snd_eval_eq_sum_pderiv ev hev, continuous_eval_mvPowerSeries_ext (continuous_fst_eval hev) (continuous_fst_eval c0) fun i => by rw [kl_F, kl_F, ex _ _ v, ex _ _ v0, fst_sub, fst_sub, dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst], LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ex _ _ v, snd_sub, dualNumberDeformedCharacter_snd, snd_one, sub_zero]
  exact mul_right_comm _ _ _
theorem r3_of (t3 : T3) : R3 := by
  intro p pp Q _ _ _ _ _ _ g a b G hp pr sf inn hG E _ _ _ _ κ M O O' h x χ ck eG hO hO' le hx hM ir nt va
  have t := t3 p Q g a b G hp pr sf inn hG E κ M O O' h x χ ck eG hO hO' le hx hM ir nt
  obtain ⟨uq, gr⟩ := exists_gradient_deformedCharacter p Q g a b G hp pr sf inn hG O h x χ hO hx
  choose φ gr using gr
  by_contra nr
  apply va
  have : FiniteDimensional ℂ_[p] (continuousAdditiveHoms p O) := Module.Finite.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] x).comp (continuousAdditiveHoms p O).subtype) fun l m e => Subtype.ext (funext fun v => by
    have := uq _ _ (continuous_dualNumberDeformedCharacter (ψ := 1) continuous_const l) (continuous_dualNumberDeformedCharacter (ψ := 1) continuous_const m) fun i => by
      ext
      · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst]
      · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd]; exact congrArg _ (congrFun e i)
    simpa [dualNumberDeformedCharacter_snd] using congrArg (fun ψ => (ψ v).snd) this)
  let S : ℕ → Type := fun n => {ψ : O →* ℂ_[p] // Continuous ψ ∧ ∀ v, ψ v ^ p ^ n = 1}
  let K : ℕ → Submodule ℂ_[p] (continuousAdditiveHoms p O) := fun n => ⨅ ψ : S n, ⨅ _ : ψ.1 ≠ 1, ⨅ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, (φ ψ.1 k).ker
  have mK : ∀ n l, l ∈ K n ↔ ∀ ψ : S n, ψ.1 ≠ 1 → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, φ ψ.1 k l = 0 := fun n l => by simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
  have an : Antitone K := fun n m l z o => (mK _ _).2 fun ψ => (mK _ _).1 o ⟨ψ.1, ψ.2.1, fun v => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add, pow_mul, ψ.2.2, one_pow]⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes ⟨fun n => OrderDual.toDual (K n), an⟩
  obtain ⟨y, hy⟩ : ∃ y, χ y ≠ 1 := by
    obtain ⟨ψ, c, n, -⟩ := ir
    obtain ⟨ev, -, e⟩ := (foxVectorStatement_holds p Q g a b G hp pr sf inn hG O h x χ hO hx).2.2.1 _ (continuous_dualNumberDeformedCharacter c 0)
    by_contra! o
    refine n (MonoidHom.ext fun v => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ 0, ← e, MonoidHom.comp_apply, o, map_one]; rfl
  have bot : ∀ l ∈ K N, l = 0 := fun l m => by
    have e0 : ∀ v : O, Function.extend Subtype.val l.1 0 v.1 = l.1 v := Subtype.val_injective.extend_apply _ _
    have ho := additive_indicator_of_continuousAdditiveOn hO.1 (f := Function.extend Subtype.val l.1 0) ⟨continuousOn_iff_continuous_domRestrict.2 (l.2.1.congr fun v => (e0 v).symm), fun u a v b =>
      (e0 (⟨u, a⟩ * ⟨v, b⟩)).trans ((l.2.2 _ _).trans (congrArg₂ _ (e0 _).symm (e0 _).symm))⟩
    have e1 : ∀ v : O, (O : Set Q).indicator (Function.extend Subtype.val l.1 0) v.1 = l.1 v := fun v => (Set.indicator_of_mem v.2 _).trans (e0 v)
    have := t _ ho ((y_KL p Q g a b G hp pr sf inn hG O h x χ hO hx y _ hy (by rwa [Set.indicator_indicator, Set.inter_self])).1.1 ?_)
    · exact Subtype.ext (funext fun v => (e1 v).symm.trans (congrFun this v))
    rintro ψ c - ⟨n1, n, n2⟩ s k hk A γ hA e
    let ψ0 : O →* ℂ_[p] := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ
    have c0 : Continuous ψ0 := TrivSqZeroExt.continuous_fst.comp c
    have n0 : ψ0 ≠ 1 := fun o => n1 (DFunLike.congr_fun o y)
    have q : ψ = dualNumberDeformedCharacter ψ0 l := MonoidHom.ext fun v => by
      ext
      · exact (dualNumberDeformedCharacter_fst ψ0 l v).symm
      · rw [dualNumberDeformedCharacter_snd, s, e1]; rfl
    rw [(gr ψ0 k c0 n0 hk l).2 γ (q ▸ ⟨A, hA, e⟩)]
    exact (mK n l).1 (an (le_max_left n N) ((show K N = K _ from hN _ (le_max_right n N)) ▸ m)) ⟨ψ0, c0, n2⟩ n0 k hk
  let r : G →* MulAut O :=
    { toFun := fun c =>
        { toFun := fun v => ⟨c.1 v, hO.2 c (hG c c.2).1 _ v.2⟩
          invFun := fun v => ⟨c⁻¹.1 v, hO.2 _ (hG _ c⁻¹.2).1 _ v.2⟩
          left_inv := fun v => Subtype.ext (by simp)
          right_inv := fun v => Subtype.ext (by simp)
          map_mul' := fun u v => Subtype.ext (by simp) }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have rc : ∀ c, Continuous (r c) := fun c => ((hG c c.2).1.comp continuous_subtype_val).subtype_mk _
  have fin : Finite (S N) := by
    have : Finite {z : ℂ_[p] | z ^ p ^ N = 1} := ((Polynomial.nthRootsFinset (p ^ N) (1 : ℂ_[p])).finite_toSet.subset fun z o =>
      (Polynomial.mem_nthRootsFinset (pow_pos pp.out.pos N) 1).2 o).to_subtype
    refine Finite.of_injective (fun ψ i => (⟨ψ.1 (x i), ψ.2.2 _⟩ : {z : ℂ_[p] | z ^ p ^ N = 1})) fun ψ ψ' e => Subtype.ext (MonoidHom.ext fun v => ?_)
    rw [← dualNumberDeformedCharacter_fst ψ.1 0, uq _ _ (continuous_dualNumberDeformedCharacter ψ.2.1 0) (continuous_dualNumberDeformedCharacter ψ'.2.1 0) fun i => ?_, dualNumberDeformedCharacter_fst]
    have : ψ.1 (x i) = ψ'.1 (x i) := congrArg Subtype.val (congrFun e i)
    ext
    · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst, this]
    · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd, this]
  let _ : MulAction G (S N) :=
    { smul := fun c ψ => ⟨ψ.1.comp (r c⁻¹).toMonoidHom, ψ.2.1.comp (rc _), fun v => ψ.2.2 _⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have fx : ∀ (c : G) (ψ : S N) v, ψ.1 ((r (c ^ Nat.card (Equiv.Perm (S N)))).symm v) = ψ.1 v := fun c ψ v => by
    have := DFunLike.congr_fun ((map_pow (MulAction.toPermHom G (S N)) c _).trans pow_card_eq_one') ψ
    exact DFunLike.congr_fun (congrArg Subtype.val this) v
  have pr : ∀ (c : G) (ψ : S N), (∀ v, ψ.1 ((r c).symm v) = ψ.1 v) → ψ.1 ≠ 1 → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, ∀ l m, φ ψ.1 k l * φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) m) = φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) l) * φ ψ.1 k m := by
    rintro c ψ f n k hk l m
    have hk' : r c ∘ k ∘ (r c).symm ∈ HomologyTrivialStabilizer₂ p (cs G) O := by
      obtain ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ := hk
      exact ⟨⟨_, ⟨c.1 * c' * c.1⁻¹, G.mul_mem (G.mul_mem c.2 hc') (G.inv_mem c.2), rfl⟩, fun u => congrArg c.1 (k1 _)⟩, fun w cw u =>
        (k2 (w.comp (r c).toMonoidHom) (cw.comp (rc c)) ((r c).symm u)).trans (congrArg w ((r c).apply_symm_apply u))⟩
    have e : ∀ l, φ ψ.1 k (continuousAdditiveHomComp (r c) (rc c) l) = φ ψ.1 (r c ∘ k ∘ (r c).symm) l := fun l => by
      obtain ⟨⟨γ, A, A1, A2⟩, u⟩ := gr ψ.1 k ψ.2.1 n hk (continuousAdditiveHomComp (r c) (rc c) l)
      obtain ⟨A', B1, B2, B3⟩ := kl_cj' (ψ' := dualNumberDeformedCharacter ψ.1 l) (r c) (rc c) (rc c⁻¹) (fun v => by
        ext
        · rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst, f]
        · rw [dualNumberDeformedCharacter_snd, dualNumberDeformedCharacter_snd, f]; simp [continuousAdditiveHomComp]) A1
      rw [← u γ ⟨A, A1, A2⟩, (gr ψ.1 _ ψ.2.1 n hk' l).2 γ ⟨A', B1, by rw [B2, B3, A2]⟩]
    rw [e, e, ← sub_eq_zero]
    by_contra o
    have hj : ∀ j, ![k, r c ∘ k ∘ (r c).symm] j ∈ HomologyTrivialStabilizer₂ p (cs G) O := fun j => by fin_cases j; exacts [hk, hk']
    choose γ hγ using fun i j : Fin 2 => (gr ψ.1 _ ψ.2.1 n (hj j) (![l, m] i)).1
    refine nr ⟨fun i => dualNumberDeformedCharacter ψ.1 (![l, m] i), _, .of γ, fun i => ⟨continuous_dualNumberDeformedCharacter ψ.2.1 _, hj i, hγ i⟩, fun v => by rw [dualNumberDeformedCharacter_fst, dualNumberDeformedCharacter_fst], (DFunLike.ne_iff.1 n).imp fun v o => by rwa [dualNumberDeformedCharacter_fst], ?_⟩
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, fun i j => (gr ψ.1 _ ψ.2.1 n (hj j) (![l, m] i)).2 _ (hγ i j)]
    exact o
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
  lift c to G using hc
  lift c' to G using hc'
  refine ⟨Nat.card (Equiv.Perm (S N)), Nat.card_pos.ne', fun l cl v z z' e e' => ?_⟩
  let L : continuousAdditiveHoms p O := ⟨fun u => zC p (l u).toAdd, continuous_padicInt_to_padicComplex₂.comp cl, fun u w => by simp⟩
  have := bot _ ((mK N _).2 fun ψ n k hk => (map_sub _ _ _).trans (sub_eq_zero.2 (apply_comp_comm_of_mul_eq_mul (φ ψ.1 k) _ _ (pr _ ψ (fx c' ψ) n k hk) (pr _ ψ (fx c ψ) n k hk) L)))
  have := congrFun (congrArg Subtype.val (sub_eq_zero.1 this)) v
  have it : ∀ (c : G) n (u : O), (r (c ^ n) u : Q) = c.1^[n] u := fun c n u => by
    have := congrFun (Equiv.Perm.coe_pow (MulAut.toPerm Q c.1) n) u
    rw [← map_pow] at this
    exact this
  rw [Subtype.ext (e.trans (by rw [it, it]) : _ = (r (c ^ _) (r (c' ^ _) v) : Q)), Subtype.ext (e'.trans (by rw [it, it]) : _ = (r (c' ^ _) (r (c ^ _) v) : Q))]
  exact (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective this
end ProPGrothendieck.IR
