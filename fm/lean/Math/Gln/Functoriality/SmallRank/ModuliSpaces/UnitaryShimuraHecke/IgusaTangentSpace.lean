import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.SpecializationOfPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS LocalAnnihilatorLattice
theorem ideal_total {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (x : A)
    (h : maximalIdeal A ≤ Ideal.span {x}) (hx : x ∈ maximalIdeal A) (K K' : Ideal A) : K ≤ K' ∨ K' ≤ K := by
  have h1 : ∀ (n : ℕ) (a : A), (∃ i, Associated a (x ^ i)) ∨ x ^ n ∣ a := fun n a => by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ih | ⟨c, rfl⟩
      · exact .inl ih
      by_cases hc : IsUnit c
      · exact .inl ⟨n, associated_mul_unit_left _ _ hc⟩
      · exact .inr (by rw [pow_succ]; exact mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 (h hc)))
  have h2 : ∀ a : A, a ≠ 0 → ∃ i, Associated a (x ^ i) := fun a ha => by
    by_contra hc
    apply ha
    have : a ∈ ⨅ n, maximalIdeal A ^ n := Ideal.mem_iInf.2 fun n => by
      obtain ⟨c, rfl⟩ := (h1 n a).resolve_left hc
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx n)
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at this
  by_contra hc
  simp only [not_or, SetLike.not_le_iff_exists] at hc
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hc
  obtain ⟨i, hi⟩ := h2 a (by rintro rfl; exact ha' (zero_mem _))
  obtain ⟨j, hj⟩ := h2 b (by rintro rfl; exact hb' (zero_mem _))
  rcases le_total i j with e | e
  · exact hb' (K.mem_of_dvd (hi.dvd.trans ((pow_dvd_pow x e).trans hj.symm.dvd)) ha)
  · exact ha' (K'.mem_of_dvd (hj.dvd.trans ((pow_dvd_pow x e).trans hi.symm.dvd)) hb)
theorem count {O G Ω : Type} [CommRing O] [IsLocalRing O] [CommRing G] [Algebra O G] [Module.Finite O G] [Field Ω]
    [Algebra O Ω] {r : ℕ} (g : Fin r → G) (L : Ideal G)
    (h : ∀ a : G, ∃ c : Fin r → O, a - ∑ s, c s • g s ∈ L ⊔ (maximalIdeal O).map (algebraMap O G))
    (P : Fin (r + 1) → (G →ₐ[O] Ω)) (hP : Function.Injective P) (hL : ∀ i, ∀ a ∈ L, P i a = 0) : False := by
  have h1 : (⊤ : Submodule O G) ≤ Submodule.span O (Set.range g) ⊔ L.restrictScalars O :=
    Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson ⊥) fun a _ => by
      obtain ⟨c, hc⟩ := h a
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hc
      rw [← sub_add_cancel a (∑ s, c s • g s), ← e, add_right_comm]
      refine Submodule.add_mem_sup (add_mem (Submodule.mem_sup_right hy) (Submodule.mem_sup_left
        (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)))) ?_
      rw [Ideal.smul_top_eq_map]; exact hz
  have li := (linearIndependent_algHom_toLinearMap O G Ω).comp P hP
  have ld : ¬ LinearIndependent Ω fun i s => P i (g s) := fun h => by
    have := h.fintype_card_le_finrank; simp at this
  apply ld
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c hc
  refine li c (LinearMap.ext fun a => ?_)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (h1 (Submodule.mem_top (x := a)))
  rw [map_add, LinearMap.zero_apply]
  have t1 : (∑ i, c i • (AlgHom.toLinearMap ∘ P) i) z = 0 := by simp [hL _ z hz]
  have t2 : Submodule.span O (Set.range g) ≤ LinearMap.ker (∑ i, c i • (AlgHom.toLinearMap ∘ P) i) := by
    rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
    simpa using congrFun hc s
  rw [t1, add_zero]; exact t2 hy
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) [NeZero D.N]
def Rep (j : ℕ) (b : D.O) (Z : Mat D w) : Prop :=
  IsIntegralMatrix₅ Z ∧ ∀ i i', Valued.v (((l.ρ b).unop - Z) i i') ≤ WithZero.exp (-j : ℤ)
omit [NeZero D.N] in
theorem Rep.mul {j : ℕ} {b b' : D.O} {Z Z' : Mat D w} (h : Rep l j b Z) (h' : Rep l j b' Z') :
    Rep l j (b * b') (Z' * Z) := by
  refine ⟨isIntegralMatrix_mul_square h'.1 h.1, fun i i' => ?_⟩
  rw [map_mul, MulOpposite.unop_mul, ← sub_add_sub_cancel _ (Z' * (l.ρ b).unop), ← sub_mul, ← mul_sub, Matrix.add_apply]
  exact Valuation.map_add_le _ ((mul_le (h'.2 i) (l.ρ_int b · i')).trans_eq (mul_one _))
    ((mul_le (h'.1 i) (h.2 · i')).trans_eq (one_mul _))
omit [NeZero D.N] in
theorem Rep.sub {j : ℕ} {b b' : D.O} {Z : Mat D w} (h : Rep l j b Z) (h' : Rep l j b' Z) :
    ∃ b₁ b₂ : D.O, b - b' = b₁ * (l.b₀ : D.O) ^ j + b₂ * (l.p : D.O) ^ j := by
  obtain ⟨b₁, b₂, e⟩ := (l.ρ_ker j (b - b')).1 fun i i' => by
    rw [map_sub, MulOpposite.unop_sub, ← sub_sub_sub_cancel_right _ _ Z, Matrix.sub_apply]
    exact Valuation.map_sub_le _ (h.2 i i') (h'.2 i i')
  exact ⟨b₁, b₂, by rw [e, ← Subring.mem_center_iff.1 (pow_mem l.b₀.2 j), ((Nat.cast_commute l.p b₂).pow_left j).eq]⟩
omit [NeZero D.N] in
theorem exRep (j : ℕ) (i i' : Fin D.N) : ∃ b, Rep l j b (Matrix.single i i' 1) := by
  have : IsIntegralMatrix₅ (Matrix.single i i' (1 : Kw w)) := fun a a' => by rw [Matrix.single_apply]; split_ifs <;> simp
  exact (l.ρ_surj j _ this).imp fun b hb => ⟨this, hb⟩
theorem dim_le {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] [Module.Finite κ V] (s : 𝓞 k →+* κ)
    (hs : ∀ x ∈ w.asIdeal, s x = 0) (Dv : D.O →+* Module.End κ V)
    (hN : Module.finrank κ (LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End κ V))) = D.N) {j : ℕ} (hj : 0 < j)
    {b : D.O} (hb : Rep l j b (Matrix.single 0 0 1)) :
    Module.finrank κ (LinearMap.ker ((Dv b - 1).prod (Dv ((l.b₀ : D.O) ^ j)))) ≤ 1 := by
  set U := LinearMap.ker ((Dv b - 1).prod (Dv ((l.b₀ : D.O) ^ j)))
  have hp : Dv ((l.p : D.O) ^ j) = 0 := by
    have : ((l.p : ℕ) : κ) = 0 := by simpa using hs _ l.p_mem
    rw [map_pow, map_natCast, ← map_natCast (algebraMap κ _), this, map_zero, zero_pow hj.ne']
  have hU : ∀ u : U, Dv b u = u ∧ Dv ((l.b₀ : D.O) ^ j) u = 0 := fun u => by
    have := u.2; simpa [U, sub_eq_zero] using this
  have cg : ∀ {b b' Z}, Rep l j b Z → Rep l j b' Z → ∀ u : U, Dv b u = Dv b' u := fun h h' u => by
    obtain ⟨b₁, b₂, e⟩ := h.sub l h'
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, e, map_add, map_mul, map_mul, hp]; simp [(hU u).2, -map_pow]
  have plus : ∀ (x : D.O) (u : U), Dv x u ∈ LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End κ V)) := fun x u => by
    obtain ⟨z₁, z₂, e⟩ := (l.τ_pow j (l.π ^ j)).1 (by rw [map_pow]; exact Ideal.pow_mem_pow (tau_pi l) j)
    obtain ⟨a, c, d, e'⟩ := exists_bezout_three_pow l j
    obtain ⟨t, ht⟩ := pi_mul_dvd l
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have e2 : l.π = (a * l.π' ^ n * t) * l.p + (l.π * c * z₁) * l.b₀ ^ (n + 1) +
        (l.π * c * z₂ + l.π * d) * (l.p : D.Z) ^ (n + 1) := by
      rw [Nat.succ_eq_add_one] at e e'
      linear_combination (-l.π) * e' + l.π * c * e + a * l.π' ^ n * ht
    have hp1 : Dv (l.p : D.O) = 0 := by
      have : ((l.p : ℕ) : κ) = 0 := by simpa using hs _ l.p_mem
      rw [map_natCast, ← map_natCast (algebraMap κ _), this, map_zero]
    have e3 : Dv l.π u = 0 := by
      rw [e2]
      simp only [Subring.coe_add, Subring.coe_mul, coe_pow', Subring.coe_natCast, map_add Dv, map_mul Dv, hp, hp1]
      have := (hU u).2
      rw [Nat.succ_eq_add_one] at this
      simp [this, -map_pow]
    have e4 : Dv D.a - s (D.τ D.a) • (1 : Module.End κ V) = Dv l.π := by
      have : s (D.τ D.a) = l.r := by simpa [sub_eq_zero] using hs _ l.r_mem
      rw [this, Int.cast_smul_eq_zsmul]; simp [Loc.π]
    rw [e4, LinearMap.mem_ker, ← Module.End.mul_apply, ← map_mul, ← Subring.mem_center_iff.1 l.π.2, map_mul,
      Module.End.mul_apply, e3, map_zero]
  choose e he using exRep l j
  let F : (Fin D.N → U) →ₗ[κ] LinearMap.ker (Dv D.a - s (D.τ D.a) • (1 : Module.End κ V)) :=
    LinearMap.codRestrict _ (∑ i, Dv (e 0 i) ∘ₗ U.subtype ∘ₗ LinearMap.proj i) fun u => by
      rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun i _ => plus _ _
  have hF : Function.Injective F := (injective_iff_map_eq_zero _).2 fun u hu => by
    have h1 : ∑ i, Dv (e 0 i) (u i) = 0 := by simpa [F] using congrArg Subtype.val hu
    funext i
    have h2 := congrArg (Dv (e i 0)) h1
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun i' _ hi => ?_) (by simp), ← Module.End.mul_apply, ← map_mul,
      cg ((he i 0).mul l (he 0 i)) (by simpa using hb), (hU _).1] at h2
    · exact Subtype.ext h2
    · rw [← Module.End.mul_apply, ← map_mul, cg (b' := 0) ((he i 0).mul l (he 0 i'))
        (by rw [Matrix.single_mul_single_of_ne _ _ _ _ hi]; exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩)]
      simp
  have := LinearMap.finrank_le_finrank_of_injective hF
  rw [hN, Module.finrank_pi_fintype] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact Nat.le_of_mul_le_mul_left (by simpa using this) (NeZero.pos D.N)
theorem app_tangent_eq_tangent_lTensor {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} {d : X.Lie} {φ : Hom X X} {F : d.V →ₗ[R] d.V}
    (h : Lie.IsDifferentialOf d d φ F) (T : Type) [CommRing T] [Algebra R T] (I : Ideal T) (hI : I * I = ⊥) (ξ : I ⊗[R] d.V) :
    Hom.app φ _ (d.τ T I hI ξ) = d.τ T I hI (F.lTensor I ξ) := by
  induction ξ using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v => exact h T I hI a v
theorem pure_of {κ V C : Type} [Field κ] [AddCommGroup V] [Module κ V] [Module.Finite κ V] [AddCommGroup C] [Module κ C]
    (F F' : V →ₗ[κ] V) (hU : Module.finrank κ (LinearMap.ker ((F - 1).prod F')) ≤ 1) (ξ : C ⊗[κ] V)
    (t1 : F.lTensor C ξ = ξ) (t2 : F'.lTensor C ξ = 0) : ∃ c v, ξ = c ⊗ₜ v := by
  set Φ := (F - 1).prod F'
  have t3 : Φ.lTensor C ξ = 0 := by
    have : Φ = LinearMap.inl κ _ _ ∘ₗ (F - LinearMap.id) + LinearMap.inr κ _ _ ∘ₗ F' := by
      ext v <;> simp [Φ]
    rw [this, LinearMap.lTensor_add, LinearMap.lTensor_comp, LinearMap.lTensor_comp, LinearMap.lTensor_sub]
    simp [t1, t2]
  obtain ⟨ξ', rfl⟩ := (Module.Flat.lTensor_exact C (LinearMap.exact_subtype_ker_map Φ) ξ).1 t3
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 hU
  have : ∃ c : C, ξ' = c ⊗ₜ u := by
    clear t1 t2 t3
    induction ξ' using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, by rw [TensorProduct.add_tmul]⟩
    | tmul a v => obtain ⟨r, rfl⟩ := hu v; exact ⟨r • a, by rw [TensorProduct.smul_tmul]⟩
  obtain ⟨c, rfl⟩ := this
  exact ⟨c, u, rfl⟩
theorem tan {κ : Type} [Field κ] (s : 𝓞 k →+* κ) (hs : ∀ x ∈ w.asIdeal, s x = 0) {X : AbS κ D.g} {ι : D.O →+* End X}
    (hK : KottwitzCondition₂ D s X ι) {j : ℕ} (hj : 0 < j) {b : D.O} (hb : Rep l j b (Matrix.single 0 0 1))
    {T : Type} [CommRing T] [Algebra κ T] (C : Ideal T) (hC : C * C = ⊥) (x : X.P T)
    (h0 : P.map X (Ideal.Quotient.mkₐ κ C) x = 0) (h1 : Loc.Tor l ι j x) (h2 : orderActionOnPoints ι b x = x) :
    ∃ c ∈ C, P.map X (Ideal.Quotient.mkₐ κ (Ideal.span {c})) x = 0 := by
  obtain ⟨d, Dv, hD, -, hr⟩ := hK
  have hN := hr (closedPoint κ)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hN
  obtain ⟨ξ, hξ⟩ := (d.range T C hC x).2 h0
  obtain ⟨c, v, e⟩ := pure_of _ _ (dim_le l s hs Dv (by simpa using hN) hj hb) ξ
    (d.inj T C hC ((app_tangent_eq_tangent_lTensor (hD b) T C hC ξ).symm.trans (by rw [hξ]; exact h2)))
    (d.inj T C hC ((app_tangent_eq_tangent_lTensor (hD _) T C hC ξ).symm.trans (by rw [hξ, map_zero]; exact h1.1)))
  refine ⟨c, c.2, ?_⟩
  have := d.nat T _ (Ideal.Quotient.mkₐ κ (Ideal.span {(c : T)})) C ⊥ hC (Ideal.mul_bot _) c 0 v
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl))
  rw [← hξ, e, this, TensorProduct.zero_tmul, map_zero]
end UnitaryShimuraModels.IgusaReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS LocalAnnihilatorLattice IntegralPointsContraction
theorem map_quotient_eq_zero_iff_baseChange {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {σ : R →+* S} {X' : AbS S g}
    {gX : X'.A ⟶ X.A} {T : Type} [CommRing T] [Algebra R T] [Algebra S T] (hX : IsBC σ X X' gX)
    (h : (algebraMap S T).comp σ = algebraMap R T) (C : Ideal T) (x : X'.P T) :
    P.map X' (Ideal.Quotient.mkₐ S C) x = 0 ↔ P.map X (Ideal.Quotient.mkₐ R C) (pa hX h x) = 0 := by
  have h' : (algebraMap S (T ⧸ C)).comp σ = algebraMap R (T ⧸ C) :=
    congrArg (Ideal.Quotient.mk C).comp h
  rw [← pa_eq_zero_iff hX h']
  have : pa hX h' (P.map X' (Ideal.Quotient.mkₐ S C) x) = P.map X (Ideal.Quotient.mkₐ R C) (pa hX h x) :=
    Subtype.ext (Category.assoc _ _ _)
  rw [this]
variable {c : Ctx} {B : c.B} {p : c.P} (M : c.M B p)
def Many (j r : ℕ) (b : c.D.O) (H : Hom M.u.X M.u.X) : Prop := ∃ z : Fin (r + 1) → M.u.X.P c.𝒪,
  Function.Injective z ∧ ∀ i, Loc.Tor c.l M.u.i j (z i) ∧ P.map M.u.X (red B) (z i) = 0 ∧
    orderActionOnPoints M.u.i b (z i) = z i ∧ Hom.app H _ (z i) = 0
theorem ker_res (x : B.O) : algebraMap B.O c.κ x = 0 ↔ x ∈ maximalIdeal B.O := by
  change residue c.𝒪 (B.inc x) = 0 ↔ _
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_map_iff]
set_option maxHeartbeats 1000000 in
theorem chain (oc : OrdCalc) (hB : B.IsStrictlyHenselianSubring) (H₁ H₂ : Hom M.u.X M.u.X) {j k : ℕ} (hj : 0 < j) (hkj : k ≤ j)
    {b : c.D.O} (hb : Rep c.l j b (Matrix.single 0 0 1))
    (hK : ∀ (T : Type) [CommRing T] [Algebra B.O T] (x : M.u.X.P T), Loc.Tor c.l M.u.i j x →
      Hom.app H₁ _ x = 0 → Hom.app H₂ _ x = 0 → Loc.Tor c.l M.u.i k x)
    (m₁ : Many M j (qw c.w ^ (k * c.D.N ^ 2)) b H₁) (m₂ : Many M j (qw c.w ^ (k * c.D.N ^ 2)) b H₂) : False := by
  have := hB.1
  obtain ⟨G, _, _, x₀, _, _, -, hG⟩ := (oc c.k c.D c.w c.l).2.1 j B.O M.u.X M.u.i
  obtain ⟨G', _, _, x₁, _, _, hr, hG'⟩ := (oc c.k c.D c.w c.l).2.1 k B.O M.u.X M.u.i
  have un : ∀ {T : Type} [CommRing T] [Algebra B.O T] {h h' : G →ₐ[B.O] T}, P.map _ h x₀ = P.map _ h' x₀ → h = h' :=
    fun {T} _ _ h h' => (hG T 0).2 h h'
  have t0 : Loc.Tor c.l M.u.i j x₀ := (hG G x₀).1.2 ⟨_, UnitaryShimuraModels.Lie.map_id x₀⟩
  obtain ⟨e, he⟩ := (hG B.O 0).1.1 ⟨map_zero _, smul_zero _⟩
  have ez : ∀ {T : Type} [CommRing T] [Algebra B.O T] (h : G →ₐ[B.O] T), P.map _ h x₀ = 0 →
      ∀ a, h a = algebraMap B.O T (e a) := fun {T} _ _ h h0 a =>
    congrArg (fun f => f a) (un (h' := (Algebra.ofId B.O T).comp e) (by rw [h0, ← UnitaryShimuraModels.Lie.map_map, he, map_zero]))
  obtain ⟨J, hJ⟩ := zero_ideal (orderActionOnPoints M.u.i b x₀ - x₀)
  have hJ' : ∀ {T : Type} [CommRing T] [Algebra B.O T] (h : G →ₐ[B.O] T),
      orderActionOnPoints M.u.i b (P.map _ h x₀) = P.map _ h x₀ ↔ J ≤ RingHom.ker h.toRingHom := fun {T} _ _ h => by
    rw [← hJ, map_sub, sub_eq_zero, orderActionOnPoints, orderActionOnPoints, UnitaryShimuraModels.Lie.app_map]
  obtain ⟨K₁, hK₁⟩ := zero_ideal (Hom.app H₁ _ x₀)
  obtain ⟨K₂, hK₂⟩ := zero_ideal (Hom.app H₂ _ x₀)
  obtain ⟨_, ε, h3, h4, -, h5⟩ :=
    HenselianLocalRing.exists_completeOrthogonalIdempotents_forall_isLocalRing_quotient_of_moduleFinite (R := B.O) (S := G)
  have es : Function.Surjective e := fun r => ⟨algebraMap B.O G r, e.commutes r⟩
  let 𝔫 : MaximalSpectrum G := ⟨(maximalIdeal B.O).comap e, Ideal.comap_isMaximal_of_surjective e es⟩
  have hu : e (ε 𝔫) = 1 := by
    refine (IsIdempotentElem.iff_eq_zero_or_one.1 ((h3.idem 𝔫).map e)).resolve_left fun h => h4 𝔫 ?_
    change e _ ∈ maximalIdeal B.O; rw [h]; exact zero_mem _
  have gen' : ∃ g : Fin (qw c.w ^ (k * c.D.N ^ 2)) → G, ∀ a, ∃ r : _ → B.O, a - ∑ s, r s • g s ∈ K₁ ⊔ K₂ := by
    let q := Ideal.Quotient.mkₐ B.O (K₁ ⊔ K₂)
    obtain ⟨h', e'⟩ := (hG' _ (P.map _ q x₀)).1.1 (hK _ _ (tor_map q t0)
      (by rw [UnitaryShimuraModels.Lie.app_map, hK₁]; exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left ha))
      (by rw [UnitaryShimuraModels.Lie.app_map, hK₂]; exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ha)))
    obtain ⟨h'', e''⟩ := (hG _ x₁).1.1 (tor_mono ((hG' G' x₁).1.2 ⟨_, UnitaryShimuraModels.Lie.map_id x₁⟩) hkj)
    have hq : h'.comp h'' = q := un (by rw [← UnitaryShimuraModels.Lie.map_map, e'', e'])
    let β := Module.finBasisOfFinrankEq B.O G' hr
    choose g hg using fun s => Ideal.Quotient.mk_surjective (h' (β s))
    refine ⟨g, fun a => ⟨β.repr (h'' a), Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩⟩
    change q _ = 0
    have hg' : ∀ s, q (g s) = h' (β s) := hg
    simp only [map_sub, map_sum, map_smul, hg']
    rw [← hq, AlgHom.comp_apply, sub_eq_zero]
    conv_lhs => rw [← β.sum_repr (h'' a)]
    simp only [map_sum, map_smul]
  obtain ⟨g, hg⟩ := gen'
  set 𝔪 := (maximalIdeal B.O).map (algebraMap B.O G)
  set L := Ideal.span {1 - ε 𝔫} ⊔ J
  have fin : ∀ (K K' : Ideal G) (H : Hom M.u.X M.u.X), K ⊔ K' = K₁ ⊔ K₂ → K' ≤ K ⊔ (L ⊔ 𝔪) →
      (∀ (T' : Type) [CommRing T'] [Algebra B.O T'] (h : G →ₐ[B.O] T'),
        P.map _ h (Hom.app H _ x₀) = 0 ↔ K ≤ RingHom.ker h.toRingHom) →
      ¬ Many M j (qw c.w ^ (k * c.D.N ^ 2)) b H := by
    rintro K K' H e1 e2 e3 ⟨z, hz, hz'⟩
    choose h hh using fun i => (hG _ (z i)).1.1 (hz' i).1
    refine count g (K ⊔ L) (fun a => (hg a).imp fun r hr => ?_) (fun i => (gen B).comp (h i))
      (fun i i' e => hz (IntegralPointsContraction.gen_inj _ ?_)) fun i => ?_
    · rw [← e1] at hr
      rw [sup_assoc]; exact sup_le le_sup_left e2 hr
    · rw [← hh, ← hh, UnitaryShimuraModels.Lie.map_map, UnitaryShimuraModels.Lie.map_map]; exact congrArg (P.map _ · x₀) e
    · have : K ⊔ L ≤ RingHom.ker (h i).toRingHom := by
        refine sup_le ((e3 _ _).1 (by rw [← UnitaryShimuraModels.Lie.app_map, hh, (hz' i).2.2.2])) (sup_le ?_
          ((hJ' _).1 (by rw [hh, (hz' i).2.2.1])))
        rw [Ideal.span_singleton_le_iff_mem]
        change h i _ = 0
        rw [map_sub, map_one, sub_eq_zero, eq_comm]
        refine (IsIdempotentElem.iff_eq_zero_or_one.1 ((h3.idem 𝔫).map (h i))).resolve_left fun h0 => ?_
        have := ez ((red B).comp (h i)) (by rw [← UnitaryShimuraModels.Lie.map_map, hh, (hz' i).2.1]) (ε 𝔫)
        rw [AlgHom.comp_apply, h0, hu, map_zero, map_one] at this
        exact zero_ne_one this
      intro a ha
      have : h i a = 0 := this ha
      rw [AlgHom.comp_apply, this, map_zero]
  have hm : ∀ a ∈ maximalIdeal B.O, algebraMap B.O G a ∈ 𝔪 := fun a ha => Ideal.mem_map_of_mem _ ha
  have hL : L ⊔ 𝔪 ≤ 𝔫.asIdeal := by
    refine sup_le (sup_le ?_ fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    · rw [Ideal.span_singleton_le_iff_mem]; change e _ ∈ maximalIdeal B.O; simp [hu]
    · have : e a = 0 := (hJ' e).1 (by rw [he]; exact map_zero _) ha
      change e _ ∈ maximalIdeal B.O; rw [this]; exact zero_mem _
    · change e _ ∈ maximalIdeal B.O; simpa using ha
  have pr : ∃ x ∈ 𝔫.asIdeal, 𝔫.asIdeal ≤ Ideal.span {x} ⊔ (L ⊔ 𝔪 ⊔ 𝔫.asIdeal * 𝔫.asIdeal) := by
    set L₁ := L ⊔ 𝔪 ⊔ 𝔫.asIdeal * 𝔫.asIdeal
    have hs : Function.Surjective (algebraMap B.O c.κ) := hB.2
    let f : c.κ →+* G ⧸ L₁ := (algebraMap B.O c.κ).liftOfSurjective hs ⟨algebraMap B.O (G ⧸ L₁), fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_right (hm a ((ker_res a).1 ha))))⟩
    let _ := f.toAlgebra
    have hf : (algebraMap c.κ (G ⧸ L₁)).comp ((residue c.𝒪).comp B.inc) = algebraMap B.O (G ⧸ L₁) :=
      RingHom.liftOfRightInverse_comp _ _ _ _
    let q := Ideal.Quotient.mkₐ B.O L₁
    obtain ⟨x', hx'⟩ := pa_surjective M.bcv.1 hf (P.map _ q x₀)
    obtain ⟨y, hy, hy'⟩ := tan c.l (IgusaPoints.sk c) (fun x hx => (residue_eq_zero_iff _).2 (c.ov x hx))
      (IgusaPoints.kottwitzCondition_specialFibre (moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds) M) hj hb (𝔫.asIdeal.map (Ideal.Quotient.mk L₁))
      (by rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]; exact le_sup_right) x'
      (by
        rw [map_quotient_eq_zero_iff_baseChange M.bcv.1 hf, hx', UnitaryShimuraModels.Lie.map_map]
        rw [show (Ideal.Quotient.mkₐ B.O _).comp q = (Algebra.ofId B.O _).comp e from AlgHom.ext fun a => ?_,
          ← UnitaryShimuraModels.Lie.map_map, he, map_zero]
        rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply, ← AlgHom.commutes (Ideal.Quotient.mkₐ B.O _),
          ← q.commutes, ← sub_eq_zero, ← map_sub, ← map_sub]
        refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ?_)
        change e _ ∈ maximalIdeal B.O; simp)
      ((tor_pa_iff M.bcv.1 hf M.bcv.2.1 x').1 (hx' ▸ tor_map q t0))
      (pa_injective M.bcv.1 hf (by
        rw [pa_actP M.bcv.1 hf M.bcv.2.1, hx', hJ']
        exact fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right ha)))))
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
    rw [map_quotient_eq_zero_iff_baseChange M.bcv.1 hf, hx', UnitaryShimuraModels.Lie.map_map] at hy'
    refine ⟨x, hx, fun a ha => ?_⟩
    have h1 := ez _ hy' a
    have h2 : algebraMap B.O (G ⧸ L₁) (e a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_sup_right (hm _ ha)))
    rw [IsScalarTower.algebraMap_apply B.O (G ⧸ L₁), h2, map_zero] at h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [← add_sub_cancel (r * x) a]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) (Ideal.Quotient.eq.1 hr.symm)
  obtain ⟨x, hx, hx'⟩ := pr
  let q := Ideal.Quotient.mk (L ⊔ 𝔪)
  have cm : ∀ K : Ideal G, (K.map q).comap q = K ⊔ (L ⊔ 𝔪) := fun K => by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have : Nontrivial (G ⧸ (L ⊔ 𝔪)) := Ideal.Quotient.nontrivial_iff.2 fun h => 𝔫.isMaximal.ne_top (top_le_iff.1 (h ▸ hL))
  have := h5 𝔫
  have : IsLocalRing (G ⧸ (L ⊔ 𝔪)) := IsLocalRing.of_surjective'
    (Ideal.Quotient.factor (le_sup_left.trans le_sup_left : Ideal.span {1 - ε 𝔫} ≤ L ⊔ 𝔪))
    (Ideal.Quotient.factor_surjective _)
  have : IsNoetherianRing G := IsNoetherianRing.of_finite B.O G
  have hmax : 𝔫.asIdeal.map q = maximalIdeal _ := eq_maximalIdeal
    ((Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective 𝔫.isMaximal).resolve_left fun h => by
      have := cm 𝔫.asIdeal
      rw [h, Ideal.comap_top, sup_eq_left.2 hL] at this
      exact 𝔫.isMaximal.ne_top this.symm)
  have hp : maximalIdeal (G ⧸ (L ⊔ 𝔪)) ≤ Ideal.span {q x} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥) (by
      have := Ideal.map_mono (f := q) hx'
      rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_mul, hmax, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        Set.image_singleton] at this
      exact this)
  rcases ideal_total (q x) hp (hmax ▸ Ideal.mem_map_of_mem _ hx) (K₁.map q) (K₂.map q) with h | h
  · exact fin K₂ K₁ H₂ (sup_comm _ _) (cm K₂ ▸ Ideal.map_le_iff_le_comap.1 h) hK₂ m₂
  · exact fin K₁ K₂ H₁ rfl (cm K₁ ▸ Ideal.map_le_iff_le_comap.1 h) hK₁ m₁
end UnitaryShimuraModels.IgusaReduction
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open LocalAnnihilatorLattice IntegralPointsContraction
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
theorem vK (x : k) : Valued.v (algebraMap k (Kw w) x) = w.valuation k x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
theorem vO (x : 𝓞 k) : Valued.v (integersToCompletion w x) = w.valuation k (algebraMap _ k x) := vK _
theorem val_mem (x : 𝓞 k) (n : ℕ) : Valued.v (integersToCompletion w x) ≤ WithZero.exp (-n : ℤ) ↔ x ∈ w.asIdeal ^ n := by
  rw [vO, ← w.intValuation_le_pow_iff_mem]
  exact (w.valuation_of_algebraMap (K := k) x).symm ▸ Iff.rfl
theorem exp_le_one (n : ℕ) : WithZero.exp (-n : ℤ) ≤ 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
include l in
theorem approxZ (j : ℕ) (t : Kw w) (ht : Valued.v t ≤ 1) :
    ∃ z : D.Z, Valued.v (integersToCompletion w (D.τ z) - t) ≤ WithZero.exp (-j : ℤ) := by
  have h0 : be l ^ j ≠ 0 := fun e => by have := valued_be_pow l j; rw [e, map_zero] at this; exact WithZero.exp_ne_zero this.symm
  obtain ⟨x, hx⟩ := (HeightOneSpectrum.denseRange_algebraMap k w).exists_dist_lt t (norm_pos_iff.2 h0)
  rw [dist_comm, dist_eq_norm] at hx
  have h1 := (Valued.toNormedField.norm_le_iff.1 hx.le).trans_eq (valued_be_pow l j)
  have h2 : w.valuation k x ≤ 1 := by
    rw [← vK, ← sub_add_cancel (algebraMap k (Kw w) x) t]
    exact Valuation.map_add_le _ (h1.trans (exp_le_one j)) ht
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer h2 (Units.mk0 (WithZero.exp (-j : ℤ)) WithZero.exp_ne_zero)
  obtain ⟨z, hz⟩ := l.τ_surj j a
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel _ (integersToCompletion w a), ← sub_add_sub_cancel (integersToCompletion w a) (algebraMap k _ x), ← map_sub]
  refine Valuation.map_add_le _ ((val_mem _ _).2 hz) (Valuation.map_add_le _ ?_ h1)
  rw [← vK, map_sub] at ha
  exact ha.le
theorem val_dvd {R : Type} [CommRing R] [IsLocalRing R] {s : 𝓞 k →+* R} (hs : l.LiesOverPlace₃ s) {a b : 𝓞 k}
    (h : Valued.v (integersToCompletion w a) ≤ Valued.v (integersToCompletion w b)) : s b ∣ s a := by
  rw [vO, vO] at h
  by_cases hb : b = 0
  · rw [hb, map_zero, map_zero, le_zero_iff, map_eq_zero, FaithfulSMul.algebraMap_eq_zero_iff] at h
    rw [h, map_zero]; exact dvd_zero _
  have hb' : algebraMap _ k b ≠ 0 := by simpa using hb
  obtain ⟨n, d, e⟩ := w.exists_primeCompl_mul_eq_of_integer (algebraMap _ k a / algebraMap _ k b) (by
    rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
  have e2 : a * d = b * n := FaithfulSMul.algebraMap_injective _ k (by
    rw [map_mul, map_mul, ← e]; field_simp)
  have hu : IsUnit (s d) := by by_contra hc; exact d.2 (SpecialisationMapLemmas.mem_of_s_mem l s hs hc)
  rw [← hu.dvd_mul_right, ← map_mul, e2, map_mul]; exact dvd_mul_right _ _
theorem z_div (j : ℕ) {y z : D.Z} (hz : integersToCompletion w (D.τ z) ≠ 0) (h1 : Valued.v (integersToCompletion w (D.τ z)) ≤ 1)
    (h : Valued.v (integersToCompletion w (D.τ y)) ≤ Valued.v (integersToCompletion w (D.τ z))) :
    ∃ u z₁ z₂ : D.Z, y = u * z + z₁ * l.b₀ ^ j + z₂ * (l.p : D.Z) ^ j := by
  obtain ⟨u, hu⟩ := approxZ l j (integersToCompletion w (D.τ y) / integersToCompletion w (D.τ z)) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
  obtain ⟨z₁, z₂, e⟩ := (l.τ_pow j (u * z - y)).1 ((val_mem _ _).1 (by
    have : integersToCompletion w (D.τ (u * z - y)) = (integersToCompletion w (D.τ u) - integersToCompletion w (D.τ y) / integersToCompletion w (D.τ z)) * integersToCompletion w (D.τ z) := by
      simp only [map_sub, map_mul]; field_simp
    rw [this, map_mul]; exact (mul_le_mul' hu h1).trans_eq (mul_one _)))
  exact ⟨u, -z₁, -z₂, by linear_combination -e⟩
theorem coeff_lt {n : ℕ} (Y : Matrix (Fin n) (Fin n) (Kw w)) (h : ∀ i j, Valued.v (Y i j) < 1) {i : ℕ} (hi : i < n) :
    Valued.v (Y.charpoly.coeff i) < 1 := by
  let R := (Valued.v : Valuation (Kw w) (WithZero (Multiplicative ℤ))).valuationSubring
  let Z : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨Y i j, (h i j).le⟩
  have e1 : Y = Z.map R.subtype := rfl
  have e2 : Z.map (residue R) = 0 := by
    ext i j; exact (residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff _ _).2 (h i j))
  have e3 := Matrix.charpoly_map Z (residue R)
  rw [e2, Matrix.charpoly_zero] at e3
  have e4 := congrArg (Polynomial.coeff · i) e3
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, Fintype.card_fin, hi.ne, if_false] at e4
  rw [e1, Matrix.charpoly_map, Polynomial.coeff_map]
  exact (Valuation.mem_maximalIdeal_iff _ _).1 ((residue_eq_zero_iff _).1 e4.symm)
variable [NeZero D.N]
def MatrixPolynomialSum (q : ℕ → Kw w) (X : Mat D w) : Mat D w := ∑ i ∈ Finset.range (D.N + 1), q i • X ^ (D.N - i)
theorem exQ {δ : D.G} (h : l.Slope δ) {m : Kw w} (hm : m ≠ 0) : l.cw δ 0 0 ≠ 0 ∧ ∃ q : ℕ → Kw w,
    q D.N = (m / l.cw δ 0 0) ^ D.N ∧ (∀ i < D.N, Valued.v (q i) < Valued.v ((m / l.cw δ 0 0) ^ i)) ∧
    (∀ i j, i ≠ 0 → MatrixPolynomialSum q (m • l.cw δ⁻¹) i j = 0) ∧ ∀ i, (m • l.cw δ⁻¹ - (m / l.cw δ 0 0) • (1 : Mat D w)) i 0 = 0 := by
  set t := l.cw δ 0 0
  have c0 : ∀ i, l.cw δ⁻¹ i 0 * t = (1 : Mat D w) i 0 := fun i => by
    rw [← IgusaPoints.localComponent_inv_mul₃ l δ, Matrix.mul_apply, Finset.sum_eq_single 0 (fun j _ hj => by rw [h.1 j hj, mul_zero]) (by simp)]
  have ht : t ≠ 0 := fun e => by simpa [e] using c0 0
  let P : Mat D w := Matrix.diagonal fun i => if i = 0 then 0 else 1
  let Y := t⁻¹ • l.cw δ
  have P1 : ∀ (A : Mat D w) i j, (P * A) i j = if i = 0 then 0 else A i j := fun A i j => by simp [P]
  have P2 : P * Y * P = P * Y := by
    ext i j
    rw [Matrix.mul_diagonal, P1]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Y, h.1 i]
  have P3 : P * (P * Y) = P * Y := by ext i j; rw [P1, P1]; split_ifs <;> rfl
  have P4 : ∀ i, P * Y ^ i = P * (P * Y) ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc P, P3, ← P2, mul_assoc _ P, ih, ← mul_assoc, P2]
  have sm : ∀ i j, Valued.v ((P * Y) i j) < 1 := fun i j => by
    rw [P1]
    by_cases hi : i = 0
    · simp [hi]
    by_cases hj : j = 0
    · simp [hi, hj, Y, h.1 i hi]
    · simp only [hi, if_false, Y, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
      rw [inv_mul_lt_iff₀ (zero_lt_iff.2 (by simpa using ht)), mul_one]; exact h.2 i j hi hj
  have ch := Matrix.aeval_self_charpoly (P * Y)
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at ch
  have YX : Y * (m • l.cw δ⁻¹) = (m / t) • 1 := by
    rw [smul_mul_smul_comm, IgusaPoints.localComponent_mul_inv₃, div_eq_inv_mul]
  have cm : Commute Y (m • l.cw δ⁻¹) := by
    rw [Commute, SemiconjBy, YX, smul_mul_smul_comm, IgusaPoints.localComponent_inv_mul₃, div_eq_mul_inv]
  refine ⟨ht, fun i => (P * Y).charpoly.coeff i * (m / t) ^ i, ?_, fun i hi => ?_, fun i j hi => ?_, fun i => ?_⟩
  · have := (P * Y).charpoly_monic.coeff_natDegree
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    simp only [this, one_mul]
  · rw [map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (by simp [hm, ht])) (coeff_lt _ sm hi)
  · have : P * MatrixPolynomialSum (fun i => (P * Y).charpoly.coeff i * (m / t) ^ i) (m • l.cw δ⁻¹) = 0 := by
      rw [← zero_mul ((m • l.cw δ⁻¹) ^ D.N), ← mul_zero P, ← ch, MatrixPolynomialSum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have : D.N - i = r := by omega
      rw [this, mul_smul_comm _ P ((P * Y) ^ i), ← P4, smul_mul_assoc, mul_assoc,
        show (m • l.cw δ⁻¹) ^ D.N = (m • l.cw δ⁻¹) ^ i * (m • l.cw δ⁻¹) ^ r by rw [← pow_add, ← hr],
        ← mul_assoc (Y ^ i), ← cm.mul_pow, YX, smul_pow (m / t), one_pow, smul_mul_assoc, one_mul, mul_smul, mul_smul_comm]
    have := congrFun (congrFun this i) j
    rwa [P1, if_neg hi] at this
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← c0]; field_simp; ring
theorem dom {x : ℕ → Kw w} {y : Kw w} {e n : ℕ} (hn : Valued.v (x n) = WithZero.exp (-(e * n : ℕ) : ℤ))
    (h : ∀ i < n, Valued.v (x i) < WithZero.exp (-(e * i : ℕ) : ℤ)) (hy : Valued.v y ≤ WithZero.exp (-e : ℤ)) :
    Valued.v (∑ i ∈ Finset.range (n + 1), x i * y ^ (n - i)) = WithZero.exp (-(e * n : ℕ) : ℤ) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Valuation.map_add_eq_of_lt_right, hn]
  rw [hn]
  refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi).le
  rw [map_mul, map_pow, add_tsub_cancel_left]
  refine (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h i (Finset.mem_range.1 hi)) (pow_le_pow_left' hy r) zero_le
    (pow_pos WithZero.exp_pos _)).trans_eq ?_
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; push_cast; ring
end UnitaryShimuraModels.IgusaReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open scoped Matrix TensorProduct
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS LocalAnnihilatorLattice IntegralPointsContraction
variable {c : Ctx} {B : c.B} {p : c.P} (M : c.M B p)
structure Vec where
  d : M.u.X.Lie
  v : d.V
  f : d.V →ₗ[B.O] B.O
  fv : f v = 1
  cen : ∀ z : c.D.Z, Adm.LieDifferentialRingHom d lieD_holds (M.u.i z) v = B.s₀ (c.D.τ z) • v
theorem exVec : Nonempty (Vec M) := by
  obtain ⟨d, Dv, h1, h2, h3⟩ := M.kott
  have := Module.free_of_flat_of_isLocalRing (R := B.O) (P := d.V)
  have : ∃ v₀ ∈ LinearMap.ker (Dv c.D.a - B.s₀ (c.D.τ c.D.a) • (1 : Module.End B.O d.V)), v₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    have := h3 (closedPoint _)
    rw [(Submodule.eq_bot_iff _).2 hc, Module.rankAtStalk_eq_zero_of_subsingleton] at this
    exact NeZero.ne c.D.N this.symm
  obtain ⟨v₀, hv, h0⟩ := this
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (LinearMap.range (Module.Dual.eval B.O d.V v₀))).principal
  obtain ⟨f, hf⟩ : a ∈ LinearMap.range (Module.Dual.eval B.O d.V v₀) := ha ▸ Submodule.mem_span_singleton_self a
  let β := Module.Free.chooseBasis B.O d.V
  have : ∀ i, ∃ r, r • a = β.repr v₀ i := fun i =>
    Submodule.mem_span_singleton.1 (by rw [← ha]; exact ⟨β.coord i, rfl⟩)
  choose r hr using this
  have e : v₀ = a • ∑ i, r i • β i := by
    conv_lhs => rw [← β.sum_repr v₀]
    simp only [Finset.smul_sum, smul_smul, ← hr, smul_eq_mul, mul_comm]
  have a0 : a ≠ 0 := by rintro rfl; exact h0 (by rw [e, zero_smul])
  refine ⟨⟨d, ∑ i, r i • β i, f, mul_left_cancel₀ a0 ?_, fun z => ?_⟩⟩
  · rw [← smul_eq_mul, ← map_smul, ← e, mul_one]; exact hf
  · rw [← Adm.eq_Dv_of_isD d lieD_holds _ _ (h1 z)]
    refine h2 z _ ?_
    rw [e, LinearMap.mem_ker, map_smul, smul_eq_zero_iff_right a0] at hv
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hv
variable {M} (V : Vec M)
def Acts : Subsemiring (End M.u.X × Mat c.D c.w × B.O) where
  carrier := {x | (∀ Y, Hom.app (End.h x.1) _ (eO M (p.μ.η (c.l.ι Y))) = eO M (p.μ.η (c.l.ι (x.2.1 * Y)))) ∧
    Adm.LieDifferentialRingHom V.d lieD_holds x.1 V.v = x.2.2 • V.v}
  zero_mem' := ⟨fun Y => by simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, map_zero]; exact Hom.app_zero _ _, by simp⟩
  one_mem' := ⟨fun Y => by simp only [Prod.fst_one, Prod.snd_one, one_mul]; exact Hom.app_id _ _, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨fun Y => by
    simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add, ← ha.1, ← hb.1]; exact Hom.add_app _ _ _ _,
    by simp [ha.2, hb.2, add_smul]⟩
  mul_mem' := fun {a b} ha hb => ⟨fun Y => by
    simp only [Prod.fst_mul, Prod.snd_mul, mul_assoc, ← ha.1, ← hb.1]; exact Hom.comp_app _ _ _ _,
    by simp [ha.2, hb.2, smul_smul, mul_comm]⟩
theorem acts_z (z : c.D.Z) : (M.u.i z, integersToCompletion c.w (c.D.τ z) • (1 : Mat c.D c.w), B.s₀ (c.D.τ z)) ∈ Acts V :=
  ⟨fun Y => by
    rw [smul_mul_assoc, one_mul, ← z_iota, p.μ.lin]; exact (pa_actP M.bc _ M.lin _ _).symm, V.cen z⟩
theorem eig {φ : Hom p.X p.X} {φ₀ : End M.u.X} (e : Hom.m φ ≫ M.gA = M.gA ≫ Hom.m (End.h φ₀)) {μ : c.Ω}
    (h : LieScal p φ μ) : ∃ μ₀ : B.O, (μ₀ : c.Ω) = μ ∧ Adm.LieDifferentialRingHom V.d lieD_holds φ₀ V.v = μ₀ • V.v := by
  obtain ⟨d', Da, Dφ, h1, h2, h3⟩ := h
  obtain ⟨E, hE⟩ := lieBC_holds B.O c.Ω _ M.u.X p.X M.gA M.bc V.d d'
  have t1 := Adm.Dv_eq_conj_baseChange lieD_holds _ _ _ M.bc V.d d' E hE _ _ (M.lin c.D.a)
  have t2 := Adm.Dv_eq_conj_baseChange lieD_holds _ _ _ M.bc V.d d' E hE φ₀ φ e
  rw [← Adm.eq_Dv_of_isD d' lieD_holds _ _ h1] at t1
  rw [← Adm.eq_Dv_of_isD d' lieD_holds φ _ h2] at t2
  have t3 := h3 (E (1 ⊗ₜ V.v)) (by
    rw [t1, LinearEquiv.conj_apply_apply, E.symm_apply_apply, LinearMap.baseChange_tmul, V.cen, ← map_smul,
      TensorProduct.tmul_smul]
    congr 1
    rw [← algebraMap_smul c.Ω]; congr 1
    exact (B.inc_val _).symm.trans (congrArg Subtype.val (RingHom.congr_fun B.s_eq _)))
  rw [t2, LinearEquiv.conj_apply_apply, E.symm_apply_apply, LinearMap.baseChange_tmul, ← map_smul,
    E.injective.eq_iff] at t3
  have t4 : ∀ g : V.d.V →ₗ[B.O] B.O, algebraMap B.O c.Ω (g (Adm.LieDifferentialRingHom V.d lieD_holds φ₀ V.v)) =
      μ * algebraMap B.O c.Ω (g V.v) := fun g => by
    have := congrArg (fun x => TensorProduct.AlgebraTensorModule.rid B.O c.Ω c.Ω (g.baseChange c.Ω x)) t3
    simpa [Algebra.smul_def, mul_comm] using this
  have t5 := t4 V.f
  rw [V.fv, map_one, mul_one] at t5
  refine ⟨_, t5, ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff B.O]
  intro g
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul]
  refine Subtype.ext ((t4 g).trans ?_)
  rw [← t5]; rfl
variable {V} {H : End M.u.X} {A A' : Mat c.D c.w} {lam : B.O}
theorem tor_gen {z : M.u.X.P c.𝒪} {j : ℕ} (h : Loc.Tor c.l M.u.i j (P.map _ (gen B) z)) : Loc.Tor c.l M.u.i j z :=
  ⟨IntegralPointsContraction.gen_inj _ (by rw [← UnitaryShimuraModels.Lie.app_map, map_zero]; exact h.1), IntegralPointsContraction.gen_inj _ (by rw [map_nsmul, map_zero]; exact h.2)⟩
theorem int_b {Y : Mat c.D c.w} {j : ℕ} : IsIntegralMatrix₅ (be c.l ^ j • Y) ↔ ∀ i i', Valued.v (Y i i') ≤ WithZero.exp (j : ℤ) := by
  refine forall₂_congr fun i i' => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, valued_be_pow, WithZero.exp_neg, inv_mul_le_iff₀ WithZero.exp_pos, mul_one]
theorem int_ap {Y : Mat c.D c.w} {j : ℕ} (hA : ∀ i i', Valued.v ((A - A') i i') ≤ WithZero.exp (-j : ℤ))
    (hY : ∀ i i', Valued.v (Y i i') ≤ WithZero.exp (j : ℤ)) (h : IsIntegralMatrix₅ (A' * Y)) : IsIntegralMatrix₅ (A * Y) := fun i i' => by
  rw [← sub_add_cancel A A', add_mul, Matrix.add_apply]
  refine Valuation.map_add_le _ ((mul_le (hA i) (hY · i')).trans_eq ?_) (h i i')
  rw [← WithZero.exp_add]; simp
theorem b_dvd_p : B.s₀ (c.D.τ c.l.b₀) ∣ (c.l.p : B.O) := by
  have := val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) (a := c.l.p) (b := c.D.τ c.l.b₀) (by
    rw [c.l.b₀_val]; simpa using p_val c.l 1)
  rwa [map_natCast] at this
theorem tmul_zero_of {R I V : Type} [CommRing R] [AddCommGroup I] [Module R I] [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] R) {v : V} (h : f v = 1) {a : I} {r : R} (e : a ⊗ₜ[R] (r • v) = 0) : r • a = 0 := by
  simpa [h] using congrArg (fun x => TensorProduct.rid R I (f.lTensor I x)) e
theorem gadget {R : Type} [CommRing R] (a : R) : ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T) (I : Ideal T) (ε : I),
    I * I = ⊥ ∧ ∀ r : R, r • ε = 0 ↔ a ∣ r := by
  refine ⟨DualNumber (R ⧸ Ideal.span {a}), inferInstance, inferInstance, Ideal.span {DualNumber.eps},
    ⟨_, Ideal.subset_span rfl⟩, by rw [Ideal.span_singleton_mul_span_singleton]; simp, fun r => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, Subtype.ext_iff]
  change r • (DualNumber.eps : DualNumber (R ⧸ Ideal.span {a})) = 0 ↔ _
  rw [TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]
  simp [Algebra.smul_def]
set_option maxHeartbeats 800000 in
theorem lie_dvd (ws : SpecialisationMapProperties) (oc : OrdCalc) (hB : B.IsStrictlyHenselianSubring) (h : (H, A, lam) ∈ Acts V) {j : ℕ}
    (hA : ∀ i i', Valued.v ((A - A') i i') ≤ WithZero.exp (-j : ℤ)) (hi : IsIntegralMatrix₅ A')
    (hW : ∀ y ∈ M.W c.l, A' *ᵥ y = 0) : B.s₀ (c.D.τ c.l.b₀) ^ j ∣ lam := by
  have := hB.1
  set β := B.s₀ (c.D.τ c.l.b₀)
  obtain ⟨T, _, _, I, ε, hI, hε⟩ := gadget (β ^ j)
  have key := ker_of_inf ((oc c.k c.D c.w c.l).2.1 j B.O M.u.X M.u.i) (End.h H) (Ω := c.Ω) Subtype.val_injective c.𝒪
    hB.2 _ (pow_pos c.l.prime.pos j) ⟨map_zero _, smul_zero _⟩ (fun T _ _ x hx => hx.2) (fun z h1 h2 => by
      have h3 := tor_map (gen B) h1
      obtain ⟨y, hy⟩ := eta_surj M _ (pow_pos c.l.prime.pos j) h3.2
      rw [← hy, tor_eta] at h3
      obtain ⟨Y, hY⟩ := c.l.ι_range y ⟨j, h3⟩
      have h4 : eO M (p.μ.η (c.l.ι Y)) = P.map _ (gen B) z := by
        rw [← hy, eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub, eta_zero]; exact hY
      have h5 := map_red_eq_of_map_gen_eq M h4.symm
      rw [h2, eq_comm, eK, pa_eq_zero_iff, ← zero_add (c.l.ι Y), (ws c B p M).2.2.2.1 _ _ (IntegralPointsContraction.et_zero c.l)] at h5
      have h6 := ((tor_eta M _).1 (h4 ▸ tor_map (gen B) h1)).1
      rw [ib, c.l.ι_mem, int_b] at h6
      apply IntegralPointsContraction.gen_inj
      rw [← UnitaryShimuraModels.Lie.app_map, ← h4, h.1, map_zero, eta_zero, c.l.ι_mem]
      refine int_ap hA h6 fun i i' => ?_
      obtain ⟨a, ha, z', hz, e⟩ := h5.2 i'
      have : (A' * Y) i i' = (A' *ᵥ (a + z')) i := by rw [← e]; rfl
      rw [this, Matrix.mulVec_add, hW a ha, zero_add]
      rw [Matrix.mulVec, dotProduct]
      refine Valuation.map_sum_le _ fun r _ => ?_
      rw [map_mul]; exact mul_le_one' (hi i r) (hz r))
    (V.d.τ T I hI (ε ⊗ₜ V.v)) ⟨by
      rw [← coe_pow', orderActionOnPoints, Adm.isD_Dv V.d lieD_holds, V.cen, ← TensorProduct.smul_tmul, (hε _).2 (by simp [β])]
      simp, by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul B.O, TensorProduct.smul_tmul', (hε _).2 (by
        rw [Nat.cast_pow]; exact pow_dvd_pow_of_dvd b_dvd_p j)]
      simp⟩ fun K _ _ u => by
      rw [V.d.nat T K u I ⊥ hI (Ideal.mul_bot _) ε 0 V.v (by
        have : (ε : T) * ε = 0 := Ideal.mem_bot.1 (hI ▸ Ideal.mul_mem_mul ε.2 ε.2)
        exact mul_self_eq_zero.1 ((map_mul u _ _).symm.trans (by rw [this, map_zero]))), TensorProduct.zero_tmul, map_zero]
  rw [Adm.isD_Dv V.d lieD_holds, h.2, map_eq_zero_iff _ (V.d.inj T I hI)] at key
  exact (hε _).1 (tmul_zero_of V.f V.fv key)
theorem many_of (h : (H, A, lam) ∈ Acts V) {j r : ℕ} (hr : r ≤ j) {b : c.D.O}
    (hb : Rep c.l j b (Matrix.single 0 0 1)) (hA : ∀ i i', Valued.v ((A - A') i i') ≤ WithZero.exp (-j : ℤ))
    {y : Fin c.D.N → Kw c.w} (hy : y ∈ M.W c.l) (h0 : y ≠ 0) (h1 : A' *ᵥ y = 0) : Many M j r b (End.h H) := by
  obtain ⟨i₀, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (y i)) Finset.univ_nonempty
  have y0 : y i₀ ≠ 0 := fun e => h0 (funext fun i => by simpa [e] using hm i (Finset.mem_univ _))
  let s : ℕ → Kw c.w := fun n => (be c.l ^ n)⁻¹ * (y i₀)⁻¹
  let Y : ℕ → Mat c.D c.w := fun n => Matrix.of fun i i' => if i' = 0 then (s n • y) i else 0
  have sv : ∀ n, Valued.v (s n * y i₀) = WithZero.exp (n : ℤ) := fun n => by
    rw [mul_assoc, inv_mul_cancel₀ y0, mul_one, map_inv₀, valued_be_pow, ← WithZero.exp_neg, neg_neg]
  have hY : ∀ n ≤ j, ∀ i i', Valued.v (Y n i i') ≤ WithZero.exp (j : ℤ) := fun n hn i i' => by
    simp only [Y, Matrix.of_apply]
    split_ifs
    · refine le_trans ?_ ((sv n).le.trans (WithZero.exp_le_exp.2 (by omega)))
      rw [Pi.smul_apply, smul_eq_mul, map_mul _ (s n), map_mul _ (s n)]; exact mul_le_mul' le_rfl (hm i (Finset.mem_univ _))
    · simp
  choose z hz hz' using fun n : Fin (r + 1) => spec M (c.l.ι (Y n))
  have le : ∀ n : Fin (r + 1), (n : ℕ) ≤ j := fun n => by have := n.2; omega
  have ne : ∀ n n' : Fin (r + 1), (n : ℕ) < n' → z n ≠ z n' := fun n n' hn e => by
    have := (hz n).symm.trans (e ▸ hz n')
    rw [← sub_eq_zero, ← map_sub, ← map_sub, eta_zero, ← map_sub, c.l.ι_mem] at this
    have := this i₀ 0
    simp only [Y, Matrix.sub_apply, Matrix.of_apply, if_true, Pi.smul_apply, smul_eq_mul] at this
    rw [Valuation.map_sub_eq_of_lt_right _ (by rw [sv, sv, WithZero.exp_lt_exp]; omega), sv, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at this
    omega
  refine ⟨z, fun n n' e => Fin.ext ?_, fun n => ⟨tor_gen ?_, ?_, IntegralPointsContraction.gen_inj _ ?_, IntegralPointsContraction.gen_inj _ ?_⟩⟩
  · rcases lt_trichotomy (n : ℕ) n' with h | h | h
    · exact (ne _ _ h e).elim
    · exact h
    · exact (ne _ _ h e.symm).elim
  · have := int_b.2 (hY n (le n))
    rw [hz, tor_eta, ib, ip, c.l.ι_mem, c.l.ι_mem]
    exact ⟨this, int_smul (by rw [valued_be_pow]; exact p_val c.l j) this⟩
  · rw [hz', eK, pa_eq_zero_iff]; exact hy (s n)
  · have : Y n * Matrix.single 0 0 1 = Y n := by
      ext i i'; by_cases e : i' = 0
      · subst e; simp
      · simp [Y, e, Matrix.mul_single_apply_of_ne _ _ _ _ _ e]
    rw [orderActionOnPoints, ← UnitaryShimuraModels.Lie.app_map, hz, eO, ← orderActionOnPoints, ← pa_actP M.bc _ M.lin, ← p.μ.lin, ← sub_eq_zero, ← map_sub, ← map_sub,
      pa_eq_zero_iff, p.μ.ker, ← c.l.ι_lin, ← map_sub, c.l.ι_mem]
    intro i i'
    nth_rewrite 2 [← this]
    rw [← mul_sub]
    refine (mul_le (hY n (le n) i) (hb.2 · i')).trans_eq ?_
    rw [← WithZero.exp_add]; simp
  · rw [← UnitaryShimuraModels.Lie.app_map, hz, h.1, map_zero, eta_zero, c.l.ι_mem]
    refine int_ap hA (hY n (le n)) fun i i' => ?_
    have : (A' * Y n) i i' = if i' = 0 then (A' *ᵥ (s n • y)) i else 0 := by
      by_cases e : i' = 0 <;> simp [Y, e, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this, Matrix.mulVec_smul, h1]; simp
end UnitaryShimuraModels.IgusaReduction
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.IgusaReduction
open AbS LocalAnnihilatorLattice IntegralPointsContraction
variable {c : Ctx} {B : c.B} {p : c.P} {M : c.M B p} {V : Vec M}
theorem stab {H : End M.u.X} {A : Mat c.D c.w} {lam : B.O} (h : (H, A, lam) ∈ Acts V) {y} (hy : y ∈ M.W c.l) :
    A *ᵥ y ∈ M.W c.l := fun r => by
  have h1 := app_eK_sp M M (h.1 (Matrix.of fun i j => if j = 0 then (r • y) i else 0))
  have h2 : M.sp (c.l.ι (Matrix.of fun i j => if j = 0 then (r • y) i else 0)) = 0 := hy r
  rw [h2, map_zero, map_zero, eq_comm, eK, pa_eq_zero_iff] at h1
  rw [← Matrix.mulVec_smul, ← h1, Loc.col]; congr 2; ext i j
  by_cases e : j = 0 <;> simp [e, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem tor_of_z {T : Type} [CommRing T] [Algebra B.O T] {x : M.u.X.P T} {j k : ℕ} (hx : Loc.Tor c.l M.u.i j x)
    {z : c.D.Z} (hz : Valued.v (integersToCompletion c.w (c.D.τ z)) = WithZero.exp (-k : ℤ)) (h : orderActionOnPoints M.u.i z x = 0) :
    Loc.Tor c.l M.u.i k x := by
  have key : ∀ y : c.D.Z, Valued.v (integersToCompletion c.w (c.D.τ y)) ≤ WithZero.exp (-k : ℤ) → orderActionOnPoints M.u.i y x = 0 := fun y hy => by
    obtain ⟨u, z₁, z₂, rfl⟩ := z_div c.l j (y := y) (z := z)
      (fun e => by rw [e, map_zero] at hz; exact WithZero.exp_ne_zero hz.symm) (hz ▸ exp_le_one k) (hz ▸ hy)
    simp only [Subring.coe_add, Subring.coe_mul, coe_pow', Subring.coe_natCast, IsogenyPointLifting.orderActionOnPoints_add, IsogenyPointLifting.orderActionOnPoints_mul, h, hx.1]
    rw [← Nat.cast_pow, IsogenyPointLifting.orderActionOnPoints_natCast, hx.2]
    simp only [IsogenyPointLifting.orderActionOnPoints_zero_right, add_zero]
  refine ⟨by rw [← coe_pow']; exact key _ (by rw [map_pow, map_pow]; exact (valued_be_pow c.l k).le), ?_⟩
  rw [← IsogenyPointLifting.orderActionOnPoints_natCast M.u.i, ← Subring.coe_natCast (Subring.center c.D.O)]
  exact key _ (by rw [map_natCast, map_natCast]; exact p_val c.l k)
theorem assoc_b {z : c.D.Z} {e : ℕ} (hz : Valued.v (integersToCompletion c.w (c.D.τ z)) = WithZero.exp (-e : ℤ)) :
    Associated (B.s₀ (c.D.τ z)) (B.s₀ (c.D.τ c.l.b₀) ^ e) := by
  have : Valued.v (integersToCompletion c.w (c.D.τ c.l.b₀ ^ e)) = WithZero.exp (-e : ℤ) := by rw [map_pow]; exact valued_be_pow c.l e
  rw [← map_pow]
  exact associated_of_dvd_dvd (val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) (this.trans hz.symm).le)
    (val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) (hz.trans this.symm).le)
theorem b_ne : B.s₀ (c.D.τ c.l.b₀) ≠ 0 := fun e => by
  have := b_dvd_p (B := B)
  rw [e, zero_dvd_iff] at this
  exact c.l.prime.ne_zero (by exact_mod_cast this)
theorem b_nu : ¬ IsUnit (B.s₀ (c.D.τ c.l.b₀)) := SpecialisationMapLemmas.lies_over_base_structure_map c B _ (tau_b0 c.l)
theorem near {a b : Kw c.w} {j n : ℕ} (h : Valued.v (a - b) ≤ WithZero.exp (-j : ℤ)) (hn : n < j) :
    (Valued.v b = WithZero.exp (-n : ℤ) → Valued.v a = WithZero.exp (-n : ℤ)) ∧
    (Valued.v b < WithZero.exp (-n : ℤ) → Valued.v a < WithZero.exp (-n : ℤ)) := by
  have h1 : Valued.v (a - b) < WithZero.exp (-n : ℤ) := h.trans_lt (WithZero.exp_lt_exp.2 (by omega))
  rw [← sub_add_cancel a b]
  exact ⟨fun e => by rw [Valuation.map_add_eq_of_lt_right _ (e ▸ h1), e], fun e => Valuation.map_add_lt _ h1 e⟩
set_option maxHeartbeats 800000 in
theorem core (ws : SpecialisationMapProperties) (oc : OrdCalc) (hB : B.IsStrictlyHenselianSubring) {φ : End M.u.X} {X : Mat c.D c.w} {μ : B.O}
    (h : (φ, X, μ) ∈ Acts V) (hl : IsOrderLinearHom M.u.i M.u.i (End.h φ)) {x₀ : Kw c.w} {e : ℕ}
    (hx : Valued.v x₀ = WithZero.exp (-e : ℤ)) (q : ℕ → Kw c.w) (q1 : q c.D.N = x₀ ^ c.D.N)
    (q2 : ∀ i < c.D.N, Valued.v (q i) < Valued.v (x₀ ^ i)) (q3 : ∀ i j, i ≠ 0 → MatrixPolynomialSum q X i j = 0)
    (q4 : ∀ i, (X - x₀ • (1 : Mat c.D c.w)) i 0 = 0) :
    (M.Std c.l → Associated μ (B.s₀ (c.D.τ c.l.b₀) ^ e)) ∧ (B.s₀ (c.D.τ c.l.b₀) ^ e ∣ μ → M.Std c.l) := by
  set β := B.s₀ (c.D.τ c.l.b₀)
  have one : IsIntegralMatrix₅ (1 : Mat c.D c.w) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
  have Xi : IsIntegralMatrix₅ X := by
    have := h.1 1
    rw [(eta_zero M _).2 ((c.l.ι_mem _).2 one), map_zero, eq_comm, eta_zero, c.l.ι_mem, mul_one] at this
    exact this
  have Xp : ∀ n, IsIntegralMatrix₅ (X ^ n) := fun n => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; exact isIntegralMatrix_mul_square ih Xi
  have xp : ∀ i, Valued.v (x₀ ^ i) = WithZero.exp (-(e * i : ℕ) : ℤ) := fun i => by
    rw [map_pow, hx, ← WithZero.exp_nsmul]; congr 1; push_cast; ring
  set k := e * c.D.N with hk
  obtain ⟨j, hj⟩ : ∃ j, j = qw c.w ^ (k * c.D.N ^ 2) + k + e + 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := approxZ c.l j x₀ (hx ▸ exp_le_one e)
  have zv := (near hz (by omega)).1 hx
  have h₁ : (φ + M.u.i (-z : c.D.Z), X + integersToCompletion c.w (c.D.τ (-z)) • (1 : Mat c.D c.w), μ + B.s₀ (c.D.τ (-z))) ∈ Acts V :=
    add_mem h (acts_z V (-z))
  have a₁ : ∀ i i', Valued.v ((X + integersToCompletion c.w (c.D.τ (-z)) • (1 : Mat c.D c.w) - (X - x₀ • 1)) i i') ≤
      WithZero.exp (-j : ℤ) := fun i i' => by
    rw [add_sub_sub_cancel, ← add_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_neg, map_neg, neg_add_eq_sub,
      Valuation.map_sub_swap]
    exact (mul_le_mul' hz (one i i')).trans_eq (mul_one _)
  have k₁ : ∀ y : Fin c.D.N → Kw c.w, (∀ i, i ≠ 0 → y i = 0) → (X - x₀ • 1) *ᵥ y = 0 := fun y hy => by
    funext i
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases e : r = 0
    · rw [e, q4, zero_mul]
    · rw [hy r e, mul_zero]
  refine ⟨fun hs => ?_, fun hμ => ?_⟩
  · obtain ⟨r, hr⟩ := lie_dvd ws oc hB h₁ a₁ (fun i i' => Valuation.map_sub_le _ (Xi i i') (by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' (hx ▸ exp_le_one e) (one i i')))
      fun y hy => k₁ y ((IntegralPointsContraction.mem_span_iff y).1 (hs ▸ hy))
    obtain ⟨u, hu⟩ := (assoc_b (B := B) zv).symm
    obtain ⟨n, rfl⟩ : ∃ n, j = e + (n + 1) := ⟨j - e - 1, by omega⟩
    have : μ = β ^ e * (u + β * (β ^ n * r)) := by
      rw [map_neg, map_neg, ← hu] at hr; linear_combination hr
    rw [this]
    refine associated_mul_unit_left _ _ ?_
    by_contra hc
    have := sub_mem (show _ ∈ maximalIdeal B.O from hc) (Ideal.mul_mem_right (β ^ n * r) (maximalIdeal B.O) b_nu)
    rw [add_sub_cancel_right] at this
    exact this u.isUnit
  have qi : ∀ i ≤ c.D.N, Valued.v (q i) ≤ 1 := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact (q2 i hi).le.trans (xp i ▸ exp_le_one _)
    · rw [q1, xp]; exact exp_le_one _
  choose! y hy using fun i hi => approxZ c.l j (q i) (qi i hi)
  have yN := (near (hy _ le_rfl) (n := k) (by omega)).1 (q1 ▸ xp _)
  have yi : ∀ i < c.D.N, Valued.v (integersToCompletion c.w (c.D.τ (y i))) < WithZero.exp (-(e * i : ℕ) : ℤ) := fun i hi =>
    (near (hy _ hi.le) (by have := Nat.mul_le_mul_left e hi.le; omega)).2 (xp i ▸ q2 i hi)
  have h₂ : (∑ i ∈ Finset.range (c.D.N + 1), M.u.i (y i) * φ ^ (c.D.N - i), MatrixPolynomialSum (fun i => integersToCompletion c.w (c.D.τ (y i))) X,
      ∑ i ∈ Finset.range (c.D.N + 1), B.s₀ (c.D.τ (y i)) * μ ^ (c.D.N - i)) ∈ Acts V := by
    have := sum_mem (t := Finset.range (c.D.N + 1)) fun i _ => mul_mem (acts_z V (y i)) (pow_mem h (c.D.N - i))
    convert this using 1
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, MatrixPolynomialSum]
  have Qb : ∀ (r : ℕ → Kw c.w) g, (∀ i ≤ c.D.N, Valued.v (r i) ≤ g) → ∀ i i', Valued.v (MatrixPolynomialSum r X i i') ≤ g :=
    fun r g hr i i' => by
      rw [MatrixPolynomialSum, Matrix.sum_apply]
      refine Valuation.map_sum_le _ fun s hs => ?_
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_mul' (hr s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))) (Xp _ i i')).trans_eq (mul_one _)
  have a₂ : ∀ i i', Valued.v ((MatrixPolynomialSum (fun i => integersToCompletion c.w (c.D.τ (y i))) X - MatrixPolynomialSum q X) i i') ≤ WithZero.exp (-j : ℤ) := by
    have := Qb (fun i => integersToCompletion c.w (c.D.τ (y i)) - q i) _ hy
    simpa only [MatrixPolynomialSum, sub_smul, Finset.sum_sub_distrib] using this
  have Ql : ∀ v, ∀ i, i ≠ 0 → (MatrixPolynomialSum q X *ᵥ v) i = 0 := fun v i hi => by simp [Matrix.mulVec, dotProduct, q3 _ _ hi]
  have QW : ∀ v ∈ M.W c.l, MatrixPolynomialSum q X *ᵥ v ∈ M.W c.l := fun v hv => by
    rw [MatrixPolynomialSum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (stab (pow_mem h (c.D.N - i)) hv)
  have e0 : (Pi.single 0 1 : Fin c.D.N → Kw c.w) ∈ M.W c.l := by
    by_contra hc
    have h1 := lie_dvd ws oc hB h₂ a₂ (Qb q 1 qi) fun v hv => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((IntegralPointsContraction.mem_span_iff _).2 (Ql v))
      have := QW v hv
      rw [← ha] at this ⊢
      rcases eq_or_ne a 0 with rfl | h0
      · exact zero_smul _ _
      · exact (hc ((Submodule.smul_mem_iff _ h0).1 this)).elim
    have h2 : β ^ (k + 1) ∣ β ^ k := by
      have h3 := (pow_dvd_pow β (by omega : k + 1 ≤ j)).trans h1
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, dvd_add_right (Finset.dvd_sum fun i hi => ?_)] at h3
      · exact h3.trans (assoc_b yN).dvd
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi).le
      have t1 : β ^ (e * i + 1) ∣ B.s₀ (c.D.τ (y i)) := by
        rw [← map_pow]
        refine val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) ?_
        rw [map_pow]
        refine le_of_le_of_eq ?_ (valued_be_pow c.l _).symm
        have := yi i (Finset.mem_range.1 hi)
        rcases eq_or_ne (Valued.v (integersToCompletion c.w (c.D.τ (y i)))) 0 with h0 | h0
        · rw [h0]; exact zero_le
        · rw [← WithZero.exp_log h0] at this ⊢
          rw [WithZero.exp_lt_exp] at this
          rw [WithZero.exp_le_exp]; push_cast at this ⊢; omega
      rw [show k + 1 = (e * i + 1) + e * (c.D.N - i) by rw [hk, hr, add_tsub_cancel_left]; ring, pow_add, pow_mul β e (_ - _)]
      exact mul_dvd_mul t1 (pow_dvd_pow_of_dvd hμ _)
    rw [pow_succ, ← mul_one (β ^ k), mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ b_ne), one_mul] at h2
    exact b_nu (isUnit_of_dvd_one h2)
  refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 e0)
  by_contra hc
  obtain ⟨b, hb⟩ := exRep c.l j (0 : Fin c.D.N) 0
  have cm : Commute (MatrixPolynomialSum q X) (X - x₀ • 1) := Commute.sum_left _ _ _ fun i _ =>
    (((Commute.refl X).pow_left _).sub_right ((Commute.one_right _).smul_right _)).smul_left _
  have cφ : Commute φ (M.u.i z) := hl z
  refine chain M oc hB _ _ (k := k) (by omega) (by omega) hb (fun T _ _ x t0 t1 t2 => ?_)
    (many_of h₁ (by omega) hb a₁ e0 (by simp) (k₁ _ fun i hi => by simp [hi]))
    (many_of h₂ (by omega) hb a₂ (y := (X - x₀ • 1) *ᵥ v) ?_ (fun h0 => hc ?_) ?_)
  · let E : End M.u.X →+ M.u.X.P T := AddMonoidHom.mk' (fun H => Hom.app (End.h H) _ x) fun a b => Hom.add_app a b _ x
    have Em : ∀ a b, E (a * b) = Hom.app (End.h a) _ (E b) := fun a b => Hom.comp_app a b _ x
    have t1 : E (φ + M.u.i (-z : c.D.Z)) = 0 := t1
    have t2 : E (∑ i ∈ Finset.range (c.D.N + 1), M.u.i (y i) * φ ^ (c.D.N - i)) = 0 := t2
    have t3 : ∀ n, E (φ ^ n) = E (M.u.i z ^ n) := fun n => by
      rw [← sub_eq_zero, ← map_sub, ← cφ.geom_sum₂_mul, Em, sub_eq_add_neg, ← map_neg, ← Subring.coe_neg, t1, map_zero]
    refine tor_of_z t0 (z := ∑ i ∈ Finset.range (c.D.N + 1), y i * z ^ (c.D.N - i)) (by
      simp only [map_sum, map_mul, map_pow]; exact dom yN yi zv.le) ?_
    change E (M.u.i _) = 0
    rw [← t2]
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, coe_pow', map_sum, map_mul (M.u.i), map_pow (M.u.i),
      Em, t3]
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_mem (stab h hv) (Submodule.smul_mem _ _ hv)
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
    have t1 : ∀ n, X ^ n *ᵥ v = x₀ ^ n • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have t2 := dom (x := q) (q1 ▸ xp _) (fun i hi => xp i ▸ q2 i hi) hx.le
    refine (IntegralPointsContraction.mem_span_iff v).2 fun i hi => ?_
    have := Ql v i hi
    simp only [MatrixPolynomialSum, Matrix.sum_mulVec, Matrix.smul_mulVec, t1, smul_smul, ← Finset.sum_smul, Pi.smul_apply,
      smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left fun h0 => by rw [h0, map_zero] at t2; exact WithZero.exp_ne_zero t2.symm
  · rw [Matrix.mulVec_mulVec, cm.eq, ← Matrix.mulVec_mulVec]; exact k₁ _ (Ql v)
end UnitaryShimuraModels.IgusaReduction
namespace UnitaryShimuraModels
open AbS LocalAnnihilatorLattice IntegralPointsContraction IgusaReduction
theorem lieConditionConnectedLine_of_ordCalc (ws : SpecialisationMapProperties) (db : ModelUniquenessDescent) (oc : OrdCalc) : LieConditionConnectedLine := by
  intro c B₀ p M₀ δ m φ μ hm hl hη hL hS
  obtain ⟨B, hB, le, -⟩ := (db c).1 B₀ B₀ ∅
  obtain ⟨M, θ, hθ, hθ'⟩ := (db c).2.1 B₀ B p M₀ le
  have := hθ.1
  have hW : M₀.W c.l = M.W c.l := Submodule.ext fun y => forall_congr' fun r => by
    rw [← hθ' _ trivial, map_eq_zero_iff _ (Lvc.app_inj θ _)]
  have hs : M₀.Std c.l ↔ M.Std c.l := by rw [IntegralPointModel.Std, IntegralPointModel.Std, hW]
  obtain ⟨φ₀, e⟩ := desc M M db hB φ
  obtain ⟨V⟩ := exVec M
  obtain ⟨μ₀, rfl, hμ⟩ := eig V (φ₀ := φ₀) e hL
  have h : (φ₀, (m : Kw c.w) • c.l.cw δ⁻¹, μ₀) ∈ Acts V := ⟨fun Y => by
    have := hη (δ⁻¹ • c.l.ι Y)
    rw [smul_inv_smul, c.l.smul_embedding_eq_localMatrix_mul, ip, ← smul_mul_assoc] at this
    rw [← this]; exact (pa_hom_app M.bc _ M.bc e _).symm, hμ⟩
  have m0 := IgusaPoints.cast_ne (w := c.w) m hm
  obtain ⟨ht, q, q1, q2, q3, q4⟩ := exQ c.l hS m0
  set t := c.l.cw δ 0 0
  have x1 : Valued.v ((m : Kw c.w) / t) ≤ 1 := by
    have := h.1 1
    rw [(eta_zero M _).2 ((c.l.ι_mem _).2 fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp), map_zero, eq_comm,
      eta_zero, c.l.ι_mem, mul_one] at this
    have h4 := q4 0
    rw [Matrix.sub_apply, sub_eq_zero] at h4
    simpa [h4] using this 0 0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Valued.v ((m : Kw c.w) / t) = WithZero.exp (-n : ℤ) := by
    have h0 : Valued.v ((m : Kw c.w) / t) ≠ 0 := by simp [m0, ht]
    rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at x1
    exact ⟨(-WithZero.log (Valued.v ((m : Kw c.w) / t))).toNat, by
      rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]⟩
  obtain ⟨c1, c2⟩ := core ws oc hB h (oLin_of_oLin_of_comp_eq M M e hl) hn q q1 q2 q3 q4
  set β := B.s₀ (c.D.τ c.l.b₀)
  have sv : ∀ a, ((c.s a : c.𝒪) : c.Ω) = (B.s₀ a : B.O) := fun a =>
    (congrArg Subtype.val (RingHom.congr_fun B.s_eq a)).symm.trans (B.inc_val _)
  have vu : ∀ u : B.O, IsUnit u ↔ c.𝒪.valuation (u : c.Ω) = 1 := fun u => by
    rw [← B.inc_val, ← c.𝒪.valuation_eq_one_iff, isUnit_map_iff]
  have va : ∀ {x y : B.O}, Associated x y → c.𝒪.valuation (x : c.Ω) = c.𝒪.valuation (y : c.Ω) := by
    rintro x _ ⟨u, rfl⟩
    rw [Subring.coe_mul, map_mul, (vu _).1 u.isUnit, mul_one]
  have bn : Valued.v (integersToCompletion c.w (c.D.τ c.l.b₀ ^ n)) = Valued.v ((m : Kw c.w) / t) := by
    rw [hn, map_pow]; exact valued_be_pow c.l n
  rw [hs]
  refine ⟨fun hstd a b _ hab => ?_, fun hc => c2 ?_⟩
  · have h1 : Valued.v (integersToCompletion c.w (c.D.τ c.l.b₀ ^ n * a)) = Valued.v (integersToCompletion c.w (m * b)) := by
      rw [map_mul, map_mul, bn, hab, ← map_mul, map_mul (integersToCompletion c.w), map_natCast]; congr 1; field_simp
    have h2 := va (associated_of_dvd_dvd (val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) h1.ge) (val_dvd c.l (SpecialisationMapLemmas.lies_over_base_structure_map c B) h1.le))
    simp only [map_mul, map_pow, map_natCast, Subring.coe_mul, Subring.coe_natCast] at h2
    rw [map_mul, map_mul, va (c1 hstd), sv, sv, h2]
  · have hb : c.D.τ c.l.b₀ ^ n ≠ 0 := fun e => b_ne (B := B) (eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, e, map_zero]))
    have h1 := hc m _ hb (by rw [map_mul, bn, ← map_mul, map_natCast]; congr 1; field_simp)
    rw [sv, sv, map_natCast, map_pow, Subring.coe_natCast, mul_comm, map_mul, map_mul,
      mul_right_inj' (by simpa using hm.ne')] at h1
    rcases ValuationRing.dvd_total (β ^ n) μ₀ with h2 | ⟨u, h2⟩
    · exact h2
    · have h3 : c.𝒪.valuation (μ₀ : c.Ω) ≠ 0 := by
        rw [h1]; simpa using pow_ne_zero n (b_ne (B := B))
      change _ = c.𝒪.valuation ((β ^ n : B.O) : c.Ω) at h1
      rw [h2, Subring.coe_mul, map_mul, eq_comm, mul_eq_left₀ h3, ← vu] at h1
      rw [h2]; exact (associated_mul_unit_left _ _ h1).dvd
end UnitaryShimuraModels
end
end
