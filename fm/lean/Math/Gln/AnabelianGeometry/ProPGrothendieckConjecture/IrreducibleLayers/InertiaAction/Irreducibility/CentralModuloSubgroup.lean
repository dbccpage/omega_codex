import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.SurfaceWithAddedCusp

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Multiplicative ProPGrothendieck.IR.J2 ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem eq_of_ofFn_prod_eq_of_eq_off {G : Type} [Group G] {g : ℕ} {u v : Fin g → G} (i : Fin g) (h : ∀ j ≠ i, u j = v j) (e : (List.ofFn u).prod = (List.ofFn v).prod) : u i = v i := by
  induction g with
  | zero => exact i.elim0
  | succ g ih =>
    simp only [List.ofFn_succ, List.prod_cons] at e
    induction i using Fin.cases with
    | zero => rwa [funext fun j : Fin g => h j.succ j.succ_ne_zero, mul_left_inj] at e
    | succ i => exact ih i (fun j o => h _ fun k => o (Fin.succ_injective _ k)) (by rwa [h 0 i.succ_ne_zero.symm, mul_right_inj] at e)
theorem commutator_mem_of_cusp_moves_mem {p g n : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (hn : n ≤ 1) (K D : Subgroup P) [K.Normal] [D.Normal] (cK : IsClosed (K : Set P))
    (cD : IsClosed (D : Set P)) (H : ∀ σ : P →ₜ* P, (∀ x, x⁻¹ * σ x ∈ K) → σ (S.c (Fin.last n) (ofAdd 1)) ∈ D) (q : P) {o : P} (ho : o ∈ K) : q * o * q⁻¹ * o⁻¹ ∈ D := by
  classical
  let m := QuotientGroup.mk' D
  let r := QuotientGroup.mk' K
  have cm : Continuous m := continuous_quotient_mk'
  have cr : Continuous r := continuous_quotient_mk'
  have k : ∀ u v : Fin g → P, (∀ i, r (u i) = r (S.a i)) → (∀ i, r (v i) = r (S.b i)) → CuspidalExtension.rel (fun i => m (u i)) (fun i => m (v i)) (fun i : Fin n => m (S.c i.castSucc (ofAdd 1))) = 1 := fun u v a b => by
    obtain ⟨σ, s1, s2, s3⟩ := (surfaceUniversalProperty_holds p g (n + 1) P S P S.pro u v (Fin.snoc (fun i : Fin n => S.c i.castSucc (ofAdd 1)) (CuspidalExtension.rel u v fun i : Fin n => S.c i.castSucc (ofAdd 1))⁻¹) (by rw [relator_succ_cusps]; simp)).exists
    have e := H σ fun x => QuotientGroup.eq.1 (mem_closed_subgroup_of_generators_mem₅ S (r.eqLocus (r.comp σ.toMonoidHom)) (isClosed_eq cr (cr.comp σ.continuous)) (fun i => (a i).symm.trans (congrArg r (s1 i).symm))
      (fun i => (b i).symm.trans (congrArg r (s2 i).symm)) (fun i => Eq.trans (by
        induction i using Fin.lastCases with
        | cast i => rw [Fin.snoc_castSucc]
        | last =>
          have := congrArg r S.one
          rw [relator_succ_cusps, map_mul, map_one r, CuspidalExtension.map_rel] at this
          rw [Fin.snoc_last, map_inv, CuspidalExtension.map_rel, funext a, funext b]
          exact eq_inv_of_mul_eq_one_right this) (congrArg r (s3 i).symm)) x)
    rw [s3, Fin.snoc_last, inv_mem_iff] at e
    rw [← CuspidalExtension.map_rel]
    exact (QuotientGroup.eq_one_iff _).2 e
  have k0 := k _ _ (fun _ => rfl) fun _ => rfl
  have up : ∀ (a : Fin g → P) i j, r (Function.update a i (a i * o) j) = r (a j) := fun a i j => by
    rcases eq_or_ne j i with rfl | t
    · rw [Function.update_self, map_mul, show r o = 1 from (QuotientGroup.eq_one_iff _).2 ho, mul_one]
    · rw [Function.update_of_ne t]
  let Z := Subgroup.centralizer {m o}
  have z : ∀ x, x ∈ Z ↔ x * m o = m o * x := fun x => Subgroup.mem_centralizer_singleton_iff
  have za : ∀ i, m (S.a i) ∈ Z := fun i => by
    have := eq_of_ofFn_prod_eq_of_eq_off i (fun j t => by simp only [Function.update_of_ne t]) (mul_right_cancel ((k _ _ (fun _ => rfl) (up S.b i)).trans k0.symm))
    simp only [Function.update_self, map_mul, mul_inv_rev, mul_assoc, mul_right_inj] at this
    rw [← mul_assoc, ← mul_assoc, mul_left_inj, mul_inv_eq_iff_eq_mul] at this
    exact inv_mem_iff.1 ((z _).2 this.symm)
  have zb : ∀ i, m (S.b i) ∈ Z := fun i => by
    have := eq_of_ofFn_prod_eq_of_eq_off i (fun j t => by simp only [Function.update_of_ne t]) (mul_right_cancel ((k _ _ (up S.a i) fun _ => rfl).trans k0.symm))
    simp only [Function.update_self, map_mul, mul_inv_rev, mul_assoc, mul_right_inj] at this
    rw [← mul_assoc, ← mul_assoc, mul_left_inj, mul_inv_eq_iff_eq_mul] at this
    exact (z _).2 this.symm
  have := (z _).1 (mem_closed_subgroup_of_generators_mem₅ S (Z.comap m) (by
      rw [show (Z.comap m : Set P) = {x | m x * m o = m o * m x} from Set.ext fun x => z _]
      exact isClosed_eq (by fun_prop) (by fun_prop)) za zb (fun i => by
    show m _ ∈ Z
    induction i using Fin.lastCases with
    | last => exact (show m _ = 1 from (QuotientGroup.eq_one_iff _).2 (H (.id P) fun x => by simp)) ▸ one_mem Z
    | cast i =>
      obtain rfl : n = 1 := by have := i.2; omega
      rw [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at k0
      rw [Subsingleton.elim i 0, eq_inv_of_mul_eq_one_right k0]
      exact inv_mem (list_prod_mem (List.forall_mem_ofFn_iff.2 fun j => mul_mem (mul_mem (mul_mem (za j) (zb j)) (inv_mem (za j))) (inv_mem (zb j))))) q)
  refine (QuotientGroup.eq_one_iff _).1 (show m _ = 1 from ?_)
  rw [map_mul, map_mul, map_mul, this]
  simp
theorem classWithResidueExists_of_foxMatrix (uv : UV) (fx : FX) (_ : FreeFoxMatrixStatement) (_ : FreeFoxMatrixProducts) (fk : LayerFreeFaithfulOnHomology) : ProPGrothendieck.IR.LogKillsPowerClasses.ClassWithResidueExists := by
  intro p _ g n X D O hp hg gm sb hn ph U
  let O₁ := O.comap U.A.φ.toMonoidHom
  intro (ψ : O₁ →* ℂ_[p]) cψ
  classical
  by_contra! h
  have nO : O.Normal := ⟨fun y m q => by simpa [kernelConj_j_eq_conj] using sb.2 (X.M.j q) y m⟩
  have oO : IsOpen (O₁ : Set U.P) := sb.1.preimage U.A.φ.continuous
  have cl := (O₁.isClosed_of_isOpen oO).isClosedMap_subtype_val
  have m1 : ∀ m ∈ ContinuousTwistedCocycles ψ, m 1 = 0 := fun m a => by simpa using (continuous_and_cocycle_of_mem_Zc₂ a).2 1 1
  have bd : (fun u => ψ u - 1) ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨cψ.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩
  have p1 : ∀ u o, ψ (u * o * u⁻¹ * o⁻¹) = 1 := fun u o => by
    rw [map_mul, map_mul, map_mul, mul_comm (ψ u), mul_assoc (ψ o), ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have cm : ∀ m ∈ ContinuousTwistedCocycles ψ, ∀ u o, m (u * o * u⁻¹ * o⁻¹) = (ψ u - 1) * m o - (ψ o - 1) * m u := fun m a u o => by
    have := (continuous_and_cocycle_of_mem_Zc₂ a).2 (u * o * u⁻¹ * o⁻¹) (o * u)
    rw [p1, show u * o * u⁻¹ * o⁻¹ * (o * u) = u * o by group, (continuous_and_cocycle_of_mem_Zc₂ a).2 u o, (continuous_and_cocycle_of_mem_Zc₂ a).2 o u] at this
    linear_combination -this
  let D0 : Subgroup O₁ :=
    { carrier := {y | ∀ m ∈ ContinuousTwistedCocycles ψ, m y = 0}
      one_mem' := m1
      mul_mem' := fun a b m c => by rw [(continuous_and_cocycle_of_mem_Zc₂ c).2, a m c, b m c]; simp
      inv_mem' := fun {u} a m c => by simpa [m1 m c, a m c] using ((continuous_and_cocycle_of_mem_Zc₂ c).2 u⁻¹ u).symm }
  have nD : ∀ y ∈ D0, ∀ k, k * y * k⁻¹ ∈ D0 := fun y a k => (D0.mul_mem_cancel_right (inv_mem a)).1 fun m c => by rw [cm m c, a m c, a _ bd]; simp
  have c1 : U.A.φ (U.A.N.S.c (Fin.last n) (ofAdd 1)) = 1 := U.A.ker.ge (subset_closure (Subgroup.subset_normalClosure rfl))
  have Z := commutator_mem_of_cusp_moves_mem U.A.N.S hn (ψ.ker.map O₁.subtype).normalCore (D0.map O₁.subtype).normalCore (Subgroup.normalCore_isClosed _ (cl _ (isClosed_singleton.preimage cψ)))
    (Subgroup.normalCore_isClosed _ (cl _ (by
      rw [show (D0 : Set O₁) = ⋂ m ∈ ContinuousTwistedCocycles ψ, {y | m y = 0} from Set.ext fun y => by rw [Set.mem_iInter₂]; rfl]
      exact isClosed_biInter fun m c => isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ c).1 continuous_const))) fun σ s q => by
    choose k k1 k2 using fun x => Subgroup.normalCore_le _ (s x)
    let τ : O₁ →* O₁ := (σ.toMonoidHom.comp O₁.subtype).codRestrict _ fun y => (O₁.mul_mem_cancel_left (inv_mem y.2)).1 (Set.mem_of_eq_of_mem (k2 y).symm (k y).2)
    have t : ∀ y, ψ (τ y) = ψ y := fun y => by rw [show τ y = y * k y from Subtype.ext (inv_mul_eq_iff_eq_mul.1 (k2 y).symm), map_mul, show ψ (k y) = 1 from k1 y, mul_one]
    refine ⟨_, nD (τ ⟨q * U.A.N.S.c (Fin.last n) (ofAdd 1) * q⁻¹, show U.A.φ _ ∈ O by simp [c1]⟩) (fun m c => h (m ∘ τ) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ c).1.comp ((σ.continuous.comp continuous_subtype_val).subtype_mk _),
      fun u v => by rw [Function.comp_apply, map_mul, (continuous_and_cocycle_of_mem_Zc₂ c).2, t]; rfl⟩) _ (isConj_iff.2 ⟨q, rfl⟩)) (k q⁻¹), ?_⟩
    show O₁.subtype (k q⁻¹) * σ (q * _ * q⁻¹) * (O₁.subtype (k q⁻¹))⁻¹ = _
    rw [k2]
    simp [mul_assoc]
  replace Z : ∀ q o (y : O₁), o ∈ (ψ.ker.map O₁.subtype).normalCore → y = q * o * q⁻¹ * o⁻¹ → y ∈ D0 := fun q o y a e =>
    (Subgroup.mem_map_iff_mem O₁.subtype_injective).1 (show y.1 ∈ _ from e ▸ Subgroup.normalCore_le _ (Z q a))
  rcases eq_or_ne ψ 1 with rfl | o
  · obtain ⟨f, ⟨f1, f2, -⟩, -⟩ := X.M.S.univ (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])
    obtain ⟨a, a1, l, l1, l2⟩ := (fk p g n X D O hp hg gm sb).2.1 (X.M.S.a ⟨0, by omega⟩) fun m => by simpa [f2] using ph f f1.continuous m
    obtain ⟨a, rfl⟩ := U.A.onto a
    obtain ⟨q, e⟩ := U.A.onto (X.M.S.a ⟨0, by omega⟩)
    have := Z q a ⟨_, mul_mem ((inferInstance : O₁.Normal).conj_mem a a1 q) (inv_mem a1)⟩ (fun y => ⟨⟨_, (inferInstance : O₁.Normal).conj_mem a a1 y⟩, rfl, rfl⟩) rfl (fun y => zC p (l (U.A.φ y)))
      (Submodule.subset_span ⟨continuous_padicInt_to_padicComplex₂.comp (l1.1.comp (U.A.φ.continuous.comp continuous_subtype_val)), fun u v => by simpa using congrArg (zC p) (l1.2.2 _ u.2 _ v.2)⟩)
    rw [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
    exact l2 (by simpa [e] using this)
  obtain ⟨r, a, fe⟩ := (fk p g (n + 1) U.fo _ ⊤ hp hg (up_gm gm U) ⟨isOpen_univ, fun _ _ _ => trivial⟩).1 n.succ_ne_zero
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p U.P := fun N hN _ => U.A.N.S.pro ⟨N, hN⟩
  have cc : ∀ k ∈ (MulAut.conj (G := U.P)).range, Continuous k := by
    rintro _ ⟨q, rfl⟩
    change Continuous fun z => q * z * q⁻¹
    fun_prop
  obtain ⟨s, x, χ, u⟩ := uv p U.P r a _ hp pp fe le_rfl cc O₁ oO
  obtain ⟨f1, f2, f3, -⟩ := fx p U.P r a _ hp pp fe le_rfl cc O₁ s x χ ⟨oO, by rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩ y m; exact (inferInstance : O₁.Normal).conj_mem y m q⟩ u
  obtain ⟨ev, e1, e2⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp cψ)
  have e3 : ∀ y, klF ev (χ y) = ψ y := fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e2 y)
  obtain ⟨i, hi⟩ : ∃ i, ψ (x i) - 1 ≠ 0 := by
    by_contra! t
    refine o (MonoidHom.ext fun y => ?_)
    obtain ⟨α, -, b⟩ := f1 y
    have := congrArg (klF ev) b
    have w : ∀ i, klF ev (MvPowerSeries.X i) = 0 := fun i => by rw [← t i, ← e3, u.2.2.2, map_add, map_one, add_sub_cancel_left]
    simp only [map_sum, map_mul, w, mul_zero, Finset.sum_const_zero, map_sub, map_one, e3] at this
    exact sub_eq_zero.1 this.symm
  have : Nontrivial (FreeGeneratorIndex s) := Fin.nontrivial_iff_two_le.2 (by have := u.2.1.1; omega)
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨m, c, e⟩ := f2 _ (klF ev) (continuous_fst_eval e1) (Pi.single j 1)
  rw [show (klF ev).toMonoidHom.comp χ = ψ from MonoidHom.ext e3] at c
  have := Z (x i) (x i * x j * (x i)⁻¹ * (x j)⁻¹ : O₁) (x i * (x i * x j * (x i)⁻¹ * (x j)⁻¹) * (x i)⁻¹ * (x i * x j * (x i)⁻¹ * (x j)⁻¹)⁻¹)
    (fun q => ⟨_, p1 (MulAut.conjNormal q (x i)) (MulAut.conjNormal q (x j)), by simp [mul_assoc]⟩) rfl m c
  rw [cm m c, cm m c, show m (x i) = _ from congrFun e i, show m (x j) = _ from congrFun e j] at this
  simp [hj.symm, hi] at this
end ProPGrothendieck.IR.LogKillsPowerClasses
