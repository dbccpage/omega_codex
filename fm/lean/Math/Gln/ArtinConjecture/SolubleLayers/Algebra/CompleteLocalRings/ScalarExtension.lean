import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.CA
open IsLocalRing Filter Topology TensorProduct
variable {σ O W T U K R : Type} [CommRing O] [CommRing W] [CommRing T] [CommRing U]

theorem exists_poly_near [Finite σ] (f : MvPowerSeries σ O) (n : ℕ) : ∃ g : MvPolynomial σ O,
    ∀ (F : MvPowerSeries σ O →+* T) (J : Ideal T), (∀ i, F (.X i) ∈ J) → F f - F g ∈ J ^ n := by
  classical
  refine ⟨MvPowerSeries.trunc' O (Finsupp.equivFunOnFinite.symm fun _ => n) f, fun F J h => ?_⟩
  rw [← map_sub]
  refine Ideal.le_comap_pow F n (Ideal.pow_right_mono ?_ n (mem_pow_of_coeff ⊥ n fun d hd => by simp [MvPowerSeries.coeff_trunc', hd]))
  simpa [comap_constantCoeff, Ideal.span_le, Set.range_subset_iff] using h

theorem includeRight_injective_of_finite [IsDomain O] [IsDomain T] [IsDomain W] [Algebra O T] [Algebra O W] [Module.Finite O T]
    (hT : Function.Injective (algebraMap O T)) (hW : Function.Injective (algebraMap O W)) :
    Function.Injective (Algebra.TensorProduct.includeRight : W →ₐ[O] T ⊗[O] W) := by
  have := Module.isTorsionFree_iff_algebraMap_injective.2 hT
  let L := AlgebraicClosure (FractionRing W)
  have i : Function.Injective (algebraMap W L) := (algebraMap (FractionRing W) L).injective.comp (IsFractionRing.injective W _)
  have : Module.IsTorsionFree O L := Module.isTorsionFree_iff_algebraMap_injective.2 (i.comp hW)
  exact fun x y h => i (by
    simpa using congrArg (Algebra.TensorProduct.productMap (IsAlgClosed.lift : T →ₐ[O] L) (IsScalarTower.toAlgHom O W L)) h)

theorem includeRight_finite [Algebra O T] [Algebra O W] [Module.Finite O T] :
    (Algebra.TensorProduct.includeRight : W →ₐ[O] T ⊗[O] W).toRingHom.Finite :=
  (Algebra.TensorProduct.comm O W T).toRingEquiv.finite.comp (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite W (W ⊗[O] T)))

theorem exists_tensor_lift [Algebra O T] [Algebra O W] (f : T →+* U) (g : W →+* U) (h : ∀ s : O, f (algebraMap _ _ s) = g (algebraMap _ _ s)) :
    ∃ r : T ⊗[O] W →+* U, (∀ x, r (x ⊗ₜ 1) = f x) ∧ ∀ x, r (1 ⊗ₜ x) = g x := by
  let _ := (g.comp (algebraMap O W)).toAlgebra
  obtain ⟨f', hf⟩ : ∃ f' : T →ₐ[O] U, ∀ x, f' x = f x := ⟨⟨f, h⟩, fun _ => rfl⟩
  obtain ⟨g', hg⟩ : ∃ g' : W →ₐ[O] U, ∀ x, g' x = g x := ⟨⟨g, fun _ => rfl⟩, fun _ => rfl⟩
  exact ⟨(Algebra.TensorProduct.productMap f' g').toRingHom, by simp [hf, hg]⟩

theorem exists_ker_eq (I : Ideal T) : ∃ (Q : Type) (_ : CommRing Q) (q : T →+* Q), RingHom.ker q = I := ⟨T ⧸ I, inferInstance, _, Ideal.mk_ker⟩

variable [IsLocalRing T] [IsLocalRing U]

structure IsScalars (o : O →+* T) (i : O →+* W) (t : T →+* U) (w : W →+* U) : Prop where
  le : (maximalIdeal T).map t ≤ maximalIdeal U
  ge : ∃ N, maximalIdeal U ^ N ≤ (maximalIdeal T).map t
  dense : ∀ u (n : ℕ), ∃ v ∈ t.range ⊔ w.range, u - v ∈ (maximalIdeal T).map t ^ n
  lift : ∀ (Q : Type) [CommRing Q] (f : T →+* Q) (g : W →+* Q) (n : ℕ), (∀ s, f (o s) = g (i s)) → (maximalIdeal T).map f ^ n = ⊥ →
    ∃ r : U →+* Q, (∀ x, r (t x) = f x) ∧ ∀ x, r (w x) = g x

open MvPowerSeries in
theorem isScalars [Finite σ] [IsLocalRing O] [IsLocalRing W] [IsNoetherianRing U] (i : O →+* W) (a : MvPowerSeries σ O →+* T)
    (b : MvPowerSeries σ W →+* U) (t : T →+* U) (ht : IsLocalHom t) (hi : (maximalIdeal O).map i = maximalIdeal W) (fa : a.Finite) (fb : b.Finite)
    (comm : ∀ f, t (a f) = b (MvPowerSeries.map i f)) (gen : ∀ A : Subring U, (∀ x, t x ∈ A) → (∀ x, b x ∈ A) → ∀ u, u ∈ A)
    (lift : ∀ (Q : Type) [CommRing Q] (f : T →+* Q) (g : MvPowerSeries σ W →+* Q), (∀ s, f (a s) = g (MvPowerSeries.map i s)) →
      ∃ r : U →+* Q, (∀ x, r (t x) = f x) ∧ ∀ x, r (b x) = g x) : IsScalars (a.comp C) i t (b.comp C) := by
  have la : ∀ f, constantCoeff f ∈ maximalIdeal O → a f ∈ maximalIdeal T := fun f h =>
    (radical_map_maximalIdeal fa.to_isIntegral).le (Ideal.le_radical (Ideal.mem_map_of_mem _ (maximalIdeal_mvPowerSeries.ge h)))
  have aX := fun j => la (X j) (by simp)
  have bX : ∀ j, b (X j) ∈ (maximalIdeal T).map t := fun j => by simpa [comm] using Ideal.mem_map_of_mem t (aX j)
  refine ⟨map_maximalIdeal_le t, Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _), fun u n => ?_, fun Q _ f g n h nil => ?_⟩
  · refine (radical_map_maximalIdeal fb.to_isIntegral).ge.trans (Ideal.radical_mono ?_)
    simp only [maximalIdeal_mvPowerSeries, comap_constantCoeff, ← hi, Ideal.map_le_iff_le_comap, sup_le_iff, Ideal.span_le, Set.range_subset_iff]
    exact ⟨fun x hx => by simpa [comm] using Ideal.mem_map_of_mem t (la (C x) hx), bX⟩
  · let q := Ideal.Quotient.mk ((maximalIdeal T).map t ^ n)
    have m1 : ∀ x, t x ∈ t.range ⊔ (b.comp C).range := fun x => le_sup_left (a := t.range) ⟨x, rfl⟩
    refine (gen (((t.range ⊔ (b.comp C).range).map q).comap q) (fun x => ⟨_, m1 x, rfl⟩) (fun f => ?_) u).imp fun v h => ⟨h.1, Ideal.Quotient.eq.1 h.2.symm⟩
    obtain ⟨g, hg⟩ := exists_poly_near (T := U) f n
    refine ⟨b g, ?_, (Ideal.Quotient.eq.2 (hg b _ bX)).symm⟩
    clear hg
    rw [Subring.mem_carrier]
    induction g using MvPolynomial.induction_on with
    | C x => exact le_sup_right (a := t.range) ⟨x, by simp⟩
    | add x y h h' => simpa using add_mem h h'
    | mul_X x j h => simpa [comm] using mul_mem h (m1 (a (X j)))
  · have : IsAdicComplete ((maximalIdeal T).map f) Q := isAdicComplete_of_pow_le (I := ⊥) (a := 1) (by simp) nil.le
    let _ := g.toAlgebra
    obtain ⟨F, hF⟩ := exists_eval (R := W) _ _ fun j => Ideal.mem_map_of_mem f (aX j)
    have FC : ∀ x, F (C x) = g x := F.commutes
    refine (lift Q f F fun s => ?_).imp fun r h => ⟨h.1, fun x => (h.2 _).trans (FC x)⟩
    obtain ⟨P, hP⟩ := exists_poly_near (T := Q) s n
    refine (sub_eq_zero.1 (nil.le (hP (f.comp a) _ fun j => Ideal.mem_map_of_mem f (aX j)))).trans (.trans ?_
      (sub_eq_zero.1 (nil.le (hP (F.toRingHom.comp (MvPowerSeries.map i)) _ fun j => by simpa [hF] using Ideal.mem_map_of_mem f (aX j)))).symm)
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (f.comp a).comp MvPolynomial.coeToMvPowerSeries.ringHom)
      (g := (F.toRingHom.comp (MvPowerSeries.map i)).comp MvPolynomial.coeToMvPowerSeries.ringHom) (by simpa [FC] using h) (by simp [hF])) P

variable (T) in
def adicZero : Filter T := ⨅ n : ℕ, 𝓟 (maximalIdeal T ^ n : Ideal T)

theorem adicZero_basis : (adicZero T).HasBasis (fun _ => True) fun n : ℕ => (maximalIdeal T ^ n : Ideal T) :=
  hasBasis_iInf_principal (Antitone.directed_ge fun _ _ h => Ideal.pow_le_pow_right h)

theorem tendsto_adicZero [NormedAddCommGroup R] {y : T → R} :
    Tendsto y (adicZero T) (𝓝 0) ↔ ∀ r > 0, ∃ n : ℕ, ∀ a ∈ maximalIdeal T ^ n, ‖y a‖ ≤ r := by
  simp [adicZero_basis.tendsto_iff Metric.nhds_basis_closedBall]

namespace IsScalars
variable {o : O →+* T} {i : O →+* W} {t : T →+* U} {w : W →+* U} (h : IsScalars o i t w) (comm : ∀ s, t (o s) = w (i s))
  [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] (ι : W →+* K) (hι : ∀ x, ‖ι x‖ ≤ 1)
include h comm hι

theorem exists_lin (y : T →+ K) (hy : ∀ s a, y (o s * a) = ι (i s) * y a) (c : Tendsto y (adicZero T) (𝓝 0)) :
    ∃ z : U →+ K, (∀ a, z (t a) = y a) ∧ (∀ x u, z (w x * u) = ι x * z u) ∧ Tendsto z (adicZero U) (𝓝 0) := by
  let _ := o.toAlgebra; let _ := i.toAlgebra
  obtain ⟨φ, φ1, φ2⟩ := exists_tensor_lift (O := O) t w comm
  obtain ⟨Y, hY⟩ : ∃ Y : T ⊗[O] W →+ K, ∀ a x, Y (a ⊗ₜ x) = y a * ι x :=
    ⟨liftAddHom ((AddMonoidHom.mul.comp y).compl₂ ι.toAddMonoidHom) fun s a x =>
      show y (o s * a) * ι x = y a * ι (i s * x) by rw [hy, map_mul]; ring, fun _ _ => rfl⟩
  have small : ∀ r > 0, ∃ n : ℕ, ∀ v, φ v ∈ (maximalIdeal T).map t ^ n → ‖Y v‖ ≤ r := fun r hr => (tendsto_adicZero.1 c r hr).imp fun n hn v hv => by
    obtain ⟨Q, _, q, hq⟩ := exists_ker_eq ((maximalIdeal T ^ n).map (algebraMap T (T ⊗[O] W)))
    have nil : (maximalIdeal T).map (q.comp (algebraMap T _)) ^ n = ⊥ := by rw [← Ideal.map_pow, ← Ideal.map_map, Ideal.map_eq_bot_iff_le_ker, hq]
    obtain ⟨ρ, ρ1, ρ2⟩ := h.lift Q (q.comp (algebraMap T _)) (q.comp Algebra.TensorProduct.includeRight.toRingHom) n
      (fun s => congrArg q (Algebra.TensorProduct.tmul_one_eq_one_tmul s)) nil
    have e : ρ.comp φ = q := Algebra.TensorProduct.ringHom_ext (RingHom.ext fun a => (congrArg ρ (φ1 a)).trans (ρ1 a))
      (RingHom.ext fun a => (congrArg ρ (φ2 a)).trans (ρ2 a))
    have m := Ideal.mem_map_of_mem ρ hv
    rw [Ideal.map_pow ρ, Ideal.map_map, show ρ.comp t = _ from RingHom.ext ρ1, nil, Ideal.mem_bot, ← ρ.comp_apply, e, ← RingHom.mem_ker, hq,
      ← Submodule.restrictScalars_mem T, ← Ideal.smul_top_eq_map] at m
    refine Submodule.smul_induction_on (p := fun v => ‖Y v‖ ≤ r) m
      (fun a ha v _ => ?_) fun u v h h' => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
    obtain ⟨s, rfl⟩ := exists_finset v
    simp only [Finset.smul_sum, map_sum, smul_tmul', hY]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr.le fun x _ => (norm_mul_le_of_le (hn _ (Ideal.mul_mem_right _ _ ha)) (hι _)).trans (mul_one r).le
  have dense : ∀ u (n : ℕ), ∃ v, u - φ v ∈ (maximalIdeal T).map t ^ n := fun u n => by
    obtain ⟨v, h1, h2⟩ := h.dense u n
    obtain ⟨v, rfl⟩ := (sup_le (fun _ ⟨a, e⟩ => ⟨_, (φ1 a).trans e⟩) (fun _ ⟨a, e⟩ => ⟨_, (φ2 a).trans e⟩) : t.range ⊔ w.range ≤ φ.range) h1
    exact ⟨v, h2⟩
  obtain ⟨N, hN⟩ := h.ge
  generalize (maximalIdeal T).map t = J at *
  choose v hv using dense
  have : ∀ u, ∃ z, ∀ v' : ℕ → _, (∀ n, u - φ (v' n) ∈ J ^ n) → Tendsto (fun n => Y (v' n)) atTop (𝓝 z) := fun u => by
    have close : ∀ r > 0, ∃ n : ℕ, ∀ a b, u - φ a ∈ J ^ n → u - φ b ∈ J ^ n → dist (Y a) (Y b) < r := fun r hr =>
      (small _ (half_pos hr)).imp fun n hn a b ha hb => by
        rw [dist_eq_norm, ← map_sub]; exact (hn _ (by simpa using sub_mem hb ha)).trans_lt (half_lt_self hr)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (u := fun n => Y (v u n)) (Metric.cauchySeq_iff'.2 fun r hr =>
      (close r hr).imp fun n hn m le => hn _ _ (Ideal.pow_le_pow_right le (hv u m)) (hv u n))
    exact ⟨z, fun v' hv' => hz.congr_dist (Metric.tendsto_atTop.2 fun r hr => (close r hr).imp fun n hn m le => by
      simpa using hn _ _ (Ideal.pow_le_pow_right le (hv u m)) (Ideal.pow_le_pow_right le (hv' m)))⟩
  choose z hz using this
  have lim := fun u => hz u _ (hv u)
  refine ⟨.mk' z fun a b => ?_, fun a => ?_, fun x u => ?_, tendsto_adicZero.2 fun r hr => ?_⟩
  · exact tendsto_nhds_unique (hz _ (fun n => v a n + v b n) fun n => by rw [map_add, add_sub_add_comm]; exact add_mem (hv a n) (hv b n))
      (by simpa using (lim a).add (lim b))
  · exact tendsto_nhds_unique (hz (t a) (fun _ => a ⊗ₜ 1) (by simp [φ1])) (by simp [hY])
  · refine tendsto_nhds_unique (hz (w x * u) (fun n => 1 ⊗ₜ x * v u n) fun n => by rw [map_mul, φ2, ← mul_sub]; exact Ideal.mul_mem_left _ _ (hv u n))
      (((lim u).const_mul (ι x)).congr fun n => ?_)
    obtain ⟨s, e⟩ := exists_finset (v u n)
    simp [e, Finset.mul_sum, hY, mul_left_comm]
  · obtain ⟨n, hn⟩ := small r hr
    refine ⟨N * n, fun u hu => le_of_tendsto (lim u).norm (eventually_atTop.2 ⟨n, fun m le => hn _ ?_⟩)⟩
    rw [pow_mul] at hu
    simpa using sub_mem (Ideal.pow_right_mono hN n hu) (Ideal.pow_le_pow_right le (hv u m))

theorem exists_hom [NormedCommRing R] [NormedAlgebra K R] [Module.Finite K R] (y : T →+* R) (hy : ∀ s, y (o s) = algebraMap K R (ι (i s)))
    (c : Tendsto y (adicZero T) (𝓝 0)) :
    ∃ z : U →+* R, (∀ a, z (t a) = y a) ∧ (∀ x u, z (w x * u) = ι x • z u) ∧ Tendsto z (adicZero U) (𝓝 0) := by
  obtain ⟨z, z1, z2, z3⟩ : ∃ z : U →+ R, (∀ a, z (t a) = y a) ∧ (∀ x u, z (w x * u) = ι x • z u) ∧ Tendsto z (adicZero U) (𝓝 0) := by
    have b := Module.finBasis K R
    choose z z1 z2 z3 using fun j => h.exists_lin comm ι hι ((b.coord j).toAddMonoidHom.comp y.toAddMonoidHom) (by simp [hy, ← Algebra.smul_def])
      (((b.coord j).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp c)
    exact ⟨.mk' (fun u => ∑ j, z j u • b j) (by simp [add_smul, Finset.sum_add_distrib]), by simp [z1], by simp [z2, Finset.smul_sum, mul_smul],
      by simpa using tendsto_finsetSum Finset.univ fun j _ => (z3 j).smul_const (b j)⟩
  let _ := o.toAlgebra; let _ := i.toAlgebra
  obtain ⟨φ, φ1, φ2⟩ := exists_tensor_lift (O := O) t w comm
  obtain ⟨ψ, ψ1, ψ2⟩ := exists_tensor_lift (O := O) y ((algebraMap K R).comp ι) hy
  have e : ∀ v, z (φ v) = ψ v := fun v => by
    induction v with
    | zero => simp
    | add a b h h' => simp [h, h']
    | tmul a x => rw [show a ⊗ₜ[O] x = 1 ⊗ₜ x * a ⊗ₜ 1 by simp, map_mul φ, map_mul ψ, φ1, φ2, ψ1, ψ2, z2, z1, Algebra.smul_def]; rfl
  have key : ∀ a, (∀ v, z (a * φ v) = z a * z (φ v)) → ∀ u, z (u * a) = z u * z a := fun a ha u => by
    choose v v1 v2 using h.dense u
    have l : ∀ a, Tendsto (fun n => z (a * (u - v n))) atTop (𝓝 0) := fun a => z3.comp (adicZero_basis.tendsto_right_iff.2 fun n _ =>
      eventually_atTop.2 ⟨n, fun m le => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right le (Ideal.pow_right_mono h.le m (v2 m)))⟩)
    have := ((l a).sub ((l 1).const_mul (z a))).congr (f₂ := fun _ => z (u * a) - z u * z a) fun n => by
      obtain ⟨x, e⟩ := (sup_le (fun _ ⟨a, e⟩ => ⟨_, (φ1 a).trans e⟩) (fun _ ⟨a, e⟩ => ⟨_, (φ2 a).trans e⟩) : t.range ⊔ w.range ≤ φ.range) (v1 n)
      simp only [← e, one_mul, mul_sub, map_sub, ha, mul_comm u]; ring
    simpa [sub_eq_zero] using this
  exact ⟨{ z with map_one' := by simpa using z1 1, map_mul' := fun a b => key b (fun v => key _ (fun v' => by simp only [← map_mul, e]) b) a }, z1, z2, z3⟩

end IsScalars
end ArtinSoluble.CA
