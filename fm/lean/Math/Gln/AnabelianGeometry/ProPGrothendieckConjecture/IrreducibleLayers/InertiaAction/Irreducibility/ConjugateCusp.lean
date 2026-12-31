import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Layers

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Multiplicative ProPGrothendieck.CuspidalExtension
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {V W P : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [Group P]
theorem continuous_and_cocycle_of_mem_twistedCocycles₂ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {c} (h : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul r _ _ a => exact ⟨continuous_const.mul a.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
theorem i2_tau {r : ℕ} (x : Fin r → V) (L : Fin r → V → ℤ_[p]) (hL : ∀ i, Continuous (L i) ∧ (∀ u v, L i (u * v) = L i u + L i v) ∧ L i ∘ x = Pi.single i 1)
    (ex : ∀ l : V → ℤ_[p], Continuous l → (∀ u v, l (u * v) = l u + l v) → ∀ y, l y = ∑ i, L i y * l (x i)) (g : W →* MulAut V) (c : ∀ y, Continuous (g · y)) (d : ∀ n, Continuous (g n)) :
    ∃ τ : W →* Matrix (Fin r) (Fin r) ℚ_[p], Continuous τ ∧ ∀ n, τ n = 1 → ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (g n y) = l y := by
  have one : ∀ i j, L i (x j) = (1 : Matrix _ _ ℤ_[p]) i j := fun i j => (congrFun (hL i).2.2 j).trans (by simp [Pi.single_apply, one_apply, eq_comm])
  let τ : W →* Matrix _ _ ℤ_[p] := ⟨⟨fun n => of fun i j => L i (g n (x j)), Matrix.ext fun i j => by simp [one]⟩, fun n m => Matrix.ext fun i j => by
    dsimp only
    rw [map_mul]
    exact (ex (L i ∘ g n) ((hL i).1.comp (d n)) (fun y z => by simp [(hL i).2.1]) (g m (x j))).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)⟩
  refine ⟨(PadicInt.Coe.ringHom (p := p)).mapMatrix.toMonoidHom.comp τ, continuous_matrix fun i j => continuous_subtype_val.comp ((hL i).1.comp (c _)), fun n e l cl y => toAdd.injective ?_⟩
  replace e : τ n = 1 := Matrix.map_injective (f := PadicInt.Coe.ringHom (p := p)) Subtype.val_injective (e.trans (map_one (PadicInt.Coe.ringHom (p := p)).mapMatrix).symm)
  have a := ex (toAdd ∘ l) cl (by simp)
  refine (ex (toAdd ∘ l ∘ g n) (cl.comp (d n)) (by simp) y).trans ((Finset.sum_congr rfl fun i _ => congrArg _ ((a _).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (a _).symm))).trans (a y).symm)
  exact congrArg (· * _) ((congrFun₂ e j i).trans (one j i).symm)
theorem i2_sum {A : Type} [AddCommGroup A] {g n : ℕ} {a b : Fin g → P} {c : Fin n → P} (h : CuspidalExtension.rel a b c = 1) (O : Subgroup P) [O.Normal] [Fintype (P ⧸ O)] {k : ℕ} (m : ∀ i, c i ^ k ∈ O) (l : P → A)
    (ad : ∀ s ∈ O, ∀ t ∈ O, l (s * t) = l s + l t) : ∑ j : Fin n × P ⧸ O, l (j.2.out⁻¹ * (c j.1 ^ k * j.2.out)) = 0 := by
  have me : ∀ (g : P) (q : P ⧸ O), (g • q).out⁻¹ * (g * q.out) ∈ O := fun g q => QuotientGroup.eq.1 ((g • q).out_eq.trans (MulAction.Quotient.coe_smul_out O g q).symm)
  let T : P →* Multiplicative A := .mk' (fun g => ofAdd (∑ q : P ⧸ O, l ((g • q).out⁻¹ * (g * q.out)))) fun g g' => congrArg ofAdd (by
    rw [← Equiv.sum_comp (MulAction.toPerm g') fun q : P ⧸ O => l ((g • q).out⁻¹ * (g * q.out))]
    exact Eq.trans (Finset.sum_congr rfl fun q _ => Eq.trans (congrArg l (by simp [mul_smul, mul_assoc])) (ad _ (me g (g' • q)) _ (me g' q))) Finset.sum_add_distrib)
  have t := congrArg T h
  simp only [CuspidalExtension.rel, map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn, Function.comp, map_inv, mul_inv_cancel_comm, mul_inv_cancel, Finset.prod_const_one, one_mul, map_one] at t
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => show _ = toAdd (T (c i ^ k)) from Finset.sum_congr rfl fun q _ => ?_) (by rw [← toAdd_prod]; simp only [map_pow]; rw [Finset.prod_pow, t, one_pow]; rfl)
  rw [show c i ^ k • q = q by rw [← MulAction.Quotient.coe_smul_out, smul_eq_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (m i), one_mul, QuotientGroup.out_eq']]
theorem exists_character_ne_one_on_finset {J : Type} (y : J → V) (S : Finset J) (h : ∀ j ∈ S, ∃ l : V →ₜ* Multiplicative ℤ_[p], l (y j) ≠ 1) : ∃ l : V →ₜ* Multiplicative ℤ_[p], ∀ j ∈ S, l (y j) ≠ 1 := by
  by_contra! n
  let K : J → Subgroup (V →ₜ* Multiplicative ℤ_[p]) := fun j => (MonoidHom.mk' (fun l : V →ₜ* Multiplicative ℤ_[p] => l (y j)) fun _ _ => rfl).ker
  obtain ⟨j, m, f⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := K) (g := 1) (s := S) (Set.eq_univ_of_forall fun l => (n l).elim fun j o => Set.mem_iUnion₂.2 ⟨j, o.1, l, o.2, one_mul l⟩)
  obtain ⟨l, o⟩ := h j m
  exact o ((pow_eq_one_iff_left f.1).1 ((map_pow _ l _).symm.trans ((K j).pow_index_mem l)))
theorem cocycle_descends_of_surjective [CompactSpace V] [T2Space W] {φ : V →* W} (c : Continuous φ) (s : Function.Surjective φ) {θ : W →* ℂ_[p]} {m} (h : m ∈ ContinuousTwistedCocycles (θ.comp φ)) (z : ∀ v, φ v = 1 → m v = 0) : ∃ z ∈ ContinuousTwistedCocycles θ, m = z ∘ φ := by
  obtain ⟨a, b⟩ := continuous_and_cocycle_of_mem_twistedCocycles₂ h
  have e : m = (m ∘ Function.surjInv s) ∘ φ := funext fun v => by
    have := b v (v⁻¹ * Function.surjInv s (φ v))
    rw [mul_inv_cancel_left, z (_ * _) (by simp [Function.surjInv_eq]), mul_zero, add_zero] at this
    exact this.symm
  refine ⟨_, Submodule.subset_span ⟨(c.isClosedMap.isQuotientMap c s).continuous_iff.2 (e ▸ a), s.forall₂.2 fun u v => ?_⟩, e⟩
  rw [← map_mul]
  exact (congrFun e _).symm.trans ((b u v).trans (congrArg₂ (· + _ * ·) (congrFun e u) (congrFun e v)))
omit [TopologicalSpace V] in
theorem cocycle_eq_zero_of_conj_pow_eq_zero {ψ : V →* ℂ_[p]} {m : V → ℂ_[p]} (b : ∀ u v, m (u * v) = m u + ψ u * m v) {v : V} (o : ψ v = 1) {k : ℕ} (k0 : k ≠ 0) (h : V) (z : m (h⁻¹ * (v ^ k * h)) = 0) : m v = 0 := by
  have m1 : m 1 = 0 := by simpa using b 1 1
  have : ∀ k : ℕ, m (v ^ k) = k * m v := fun k => by
    induction k with
    | zero => simpa using m1
    | succ k q => rw [pow_succ', b, q, o]; push_cast; ring
  have i := b h⁻¹ h
  rw [inv_mul_cancel, m1] at i
  rw [b, b, map_pow, o, this, one_pow, one_mul, mul_add, add_left_comm, ← i, add_zero] at z
  exact (mul_eq_zero.1 ((mul_eq_zero.1 z).resolve_left ((Group.isUnit _).map ψ).ne_zero)).resolve_left (Nat.cast_ne_zero.2 k0)
def restrictActionToStable {E : Type} [Group E] (κ : E →* MulAut P) {O : Subgroup P} (s : ∀ e, ∀ y ∈ O, κ e y ∈ O) : E →* MulAut O :=
  .mk' (fun e => ⟨⟨fun y => ⟨_, s e y y.2⟩, fun y => ⟨_, s e⁻¹ y y.2⟩, fun y => Subtype.ext (by simp), fun y => Subtype.ext (by simp)⟩, fun _ _ => Subtype.ext (map_mul _ _ _)⟩) fun a b => MulEquiv.ext fun y => Subtype.ext (by simp)
section
open ProPGrothendieck.MarkedExtensions₂ ProPGrothendieck.IR.J2
variable {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {D : Subgroup X.E} (U : Up X)
abbrev cuspGeneratorAt (i : Fin (n + 1)) : U.P := U.A.N.S.c i (ofAdd 1)
theorem i2_ker {O : Subgroup X.F} (o : IsOpen (O : Set X.F)) (K : Subgroup (O.comap U.A.φ.toMonoidHom)) (c : IsClosed (K : Set (O.comap U.A.φ.toMonoidHom))) (h : ∀ v : O.comap U.A.φ.toMonoidHom, IsConj (cuspGeneratorAt U (Fin.last n)) v.1 → U.A.φ v = 1 → v ∈ K)
    (v : O.comap U.A.φ.toMonoidHom) (z : U.A.φ v.1 = 1) : v ∈ K := by
  have : v.1 ∈ K.map (Subgroup.subtype _) := closure_minimal ((Subgroup.closure_le (K.map (Subgroup.subtype _))).2 fun y m => by
    obtain ⟨_, rfl, i⟩ := Group.mem_conjugatesOfSet_iff.1 m
    have e : U.A.φ y = 1 := isConj_one_right.1 (phi_last_cusp_generator_eq_one U.A 1 ▸ U.A.φ.toMonoidHom.map_isConj i)
    exact ⟨⟨y, show U.A.φ y ∈ O from e ▸ O.one_mem⟩, h _ i e, rfl⟩) (((O.isClosed_of_isOpen o).preimage U.A.φ.continuous).isClosedMap_subtype_val _ c) (U.A.ker.le z)
  obtain ⟨w, m, e⟩ := this
  exact Subtype.ext e ▸ m
variable (gm : X.IsGeometricSubgroup D) {e : U.E} (m : e ∈ up D U)
include gm m
theorem i2_pt : ∃ a, KernelConj U.A.N e (cuspGeneratorAt U (Fin.last n)) = a * cuspGeneratorAt U (Fin.last n) * a⁻¹ ∧ X.M.j (U.A.φ a) = U.A.f e * (U.A.N.π e)⁻¹ := by
  obtain ⟨d, d1, d2, d3⟩ := U.A.pt (U.A.N.π e)
  obtain ⟨a, o⟩ := (U.A.N.ex (e * d⁻¹)).1 (by simp [d1])
  rw [MonoidHom.id_apply, gm.2.2.2 (U.A.N.π e) m, Units.val_one] at d3
  refine ⟨a, U.A.N.inj ?_, by rw [← U.A.fj, o, map_mul, map_inv, d2]; rfl⟩
  rw [j_kernelConj, map_mul, map_mul, map_inv, o]
  conv_lhs => rw [(show _ = d⁻¹ * _ * d from eq_mul_of_mul_inv_eq (eq_inv_mul_of_mul_eq ((mul_assoc _ _ _).symm.trans d3)))]
  group
theorem isConj_cuspGeneratorAt_action (n1 : n ≤ 1) (z : ∀ i, X.M.S.c i (ofAdd 1) ≠ 1) (i) : IsConj (cuspGeneratorAt U i) (KernelConj U.A.N e (cuspGeneratorAt U i)) := by
  induction i using Fin.lastCases with
  | last => exact (i2_pt U gm m).elim fun a o => isConj_iff.2 ⟨a, o.1.symm⟩
  | cast i =>
    obtain ⟨j, o⟩ := (U.A.N.mark e _ (j_kernelConj _ e)).1 i.castSucc
    rw [show (X.χ.comp (X.M.π.toMonoidHom.comp (.id _))) (U.A.N.π e) = 1 from gm.2.2.2 _ m, Units.val_one] at o
    induction j using Fin.lastCases with
    | last =>
      have := isConj_one_right.1 (phi_last_cusp_generator_eq_one U.A 1 ▸ U.A.φ.toMonoidHom.map_isConj o)
      exact (z i (isConj_one_left.1 ((map_eq_one_iff _ (KernelConj X.M _).injective).1 ((phi_kernelConj_eq_kernelConj_phi U.A e _).symm.trans this) ▸ U.A.old i))).elim
    | cast j => rwa [show j = i from Fin.ext (by omega)] at o
theorem i2_mv (q : U.P) : ∃ w, X.M.j (U.A.φ w) = U.A.f e * (X.M.j (U.A.φ q))⁻¹ * (U.A.N.π e)⁻¹ * X.M.j (U.A.φ q) ∧ ∀ k : ℕ, KernelConj U.A.N e (q⁻¹ * (cuspGeneratorAt U (Fin.last n) ^ k * q)) = w * (q⁻¹ * (cuspGeneratorAt U (Fin.last n) ^ k * q)) * w⁻¹ := by
  obtain ⟨a, o, t⟩ := i2_pt U gm m
  refine ⟨(KernelConj U.A.N e q)⁻¹ * a * q, by simp only [map_mul, map_inv, phi_kernelConj_eq_kernelConj_phi, j_kernelConj, t]; group, fun k => ?_⟩
  rw [map_mul, map_mul, map_pow, o, conj_pow, map_inv]; group
end
end ProPGrothendieck.IR.LogKillsPowerClasses
