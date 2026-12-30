import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnePlace
noncomputable section
namespace ArtinSoluble.L.Op.BoundaryVectorOperator
open Filter Topology Function C.Rec Loc Vec Vec.CoefficientExtension₂ Multivectors.FarAux
open Matrix.GeneralLinearGroup (scalar)
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
theorem exists_idem {Z : Type} [CommGroup Z] (H : Subgroup Z) [Finite (Z ⧸ H)] : ∃ (I T : Type) (_ : Fintype I) (_ : Fintype T)
    (ϰ : I → Z →* ℂ_[p]ˣ) (z : T → Z) (c : I → T → ℂ_[p]), (∀ i, IsOfFinOrder (ϰ i)) ∧ ∀ {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (f : Z → V),
      (∀ y, ∀ h ∈ H, f (y * h) = f y) → ∑ i, ∑ t, c i t • f (z t) = f 1 ∧
        ∀ i y, ∑ t, c i t • f (y * z t) = (ϰ i y : ℂ_[p]) • ∑ t, c i t • f (z t) := by
  classical
  let _ := Fintype.ofFinite (Z ⧸ H)
  have : NeZero (Monoid.exponent (Z ⧸ H) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let _ := Fintype.ofFinite (Z ⧸ H →* ℂ_[p]ˣ)
  refine ⟨Z ⧸ H →* ℂ_[p]ˣ, Z ⧸ H, inferInstance, inferInstance, (QuotientGroup.mk' H).compHom', Quotient.out,
    fun i q => (i q⁻¹ : ℂ_[p]) / Fintype.card (Z ⧸ H →* ℂ_[p]ˣ), fun i => MonoidHom.isOfFinOrder _ (isOfFinOrder_of_finite i), ?_⟩
  intro V _ _ f h
  obtain ⟨g, e⟩ : ∃ g : Z ⧸ H → V, ∀ z : Z, f z = g z := ⟨fun q => f q.out, fun z => by
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul H z
    dsimp only; rw [e, h _ _ a.2]⟩
  simp only [e, QuotientGroup.mk_mul, QuotientGroup.out_eq', Finset.smul_sum, smul_smul]
  refine ⟨?_, fun i y => Fintype.sum_equiv (.mulLeft (y : Z ⧸ H)) _ _ fun q => congrArg₂ _ (by simp; field_simp) rfl⟩
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.sum_div]
  rw [Fintype.sum_eq_single 1]
  · simp
  intro q hq
  obtain ⟨i, hi⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] (inv_ne_one.2 hq)
  have : ∑ i : Z ⧸ H →* ℂ_[p]ˣ, (i q⁻¹ : ℂ_[p]) = 0 :=
    sum_hom_units_eq_zero ((Units.coeHom ℂ_[p]).comp (MonoidHom.eval q⁻¹)) fun e => hi (Units.ext (DFunLike.congr_fun e i))
  rw [this, zero_div, zero_smul]

theorem exists_stab {X V : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [AddCommGroup V] {Φ : X → V} (h : IsCc Φ) :
    ∃ H : OpenSubgroup X, ∀ z ∈ H, ∀ k, Φ (z * k) = Φ k := by
  let H : Subgroup X := {
    carrier := {z | ∀ k, Φ (z * k) = Φ k}
    one_mem' := by simp
    mul_mem' a b k := by rw [mul_assoc, a, b]
    inv_mem' a k := by rw [← a]; simp }
  have ev : ∀ᶠ z in 𝓝 1, ∀ k ∈ tsupport Φ, Φ (z * k) = Φ k := h.2.eventually_forall_of_forall_eventually fun k _ => by
    simpa [sub_eq_zero] using ((h.1.comp_continuous continuous_mul).sub (h.1.comp_continuous continuous_snd)).eventually_eq (1, k)
  refine ⟨⟨H, H.isOpen_of_mem_nhds (g := 1) ?_⟩, fun _ h => h⟩
  filter_upwards [ev, (continuous_inv.tendsto' 1 1 inv_one).eventually ev] with z a b k
  by_contra n
  exact n ((image_eq_zero_of_notMem_tsupport fun m => n (by simpa using (b _ m).symm)).trans (image_eq_zero_of_notMem_tsupport (mt (a k) n)).symm)

theorem sum_fin (N : ℕ) : ∑ i : Fin N, i.1 = N.choose 2 := by rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]

variable {𝔈 : Curve p} {G I : Type} [Fintype I] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {K : PField p}
  [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {s : Bool} {χ : Chars Kˣ ℂ_[p]}

theorem isHom_id (E : Edge p G) : E.IsHom E (.id G) := ⟨fun _ h => h, fun _ _ => Iff.rfl⟩

section
variable {N : ℕ} {𝒱 : Weight N} {Φ : GL (Fin N) K → 𝒱.End K ℂ_[p]} {Ψ : I → GL (Fin N) K → 𝒱.End K ℂ_[p]}

theorem cc_left (h : IsCc Φ) (g : GL (Fin N) K) : IsCc fun k => Φ (g * k) :=
  ⟨h.1.comp_continuous (continuous_const_mul g), h.2.comp_homeomorph (.mulLeft g)⟩

theorem cc_lin (h : ∀ i, IsCc (Ψ i)) (c : I → ℂ_[p]) : IsCc fun k => ∑ i, c i • Ψ i k := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ IsCc (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩) ⟨.const 0, .zero⟩ fun i _ =>
    ⟨(h i).1.comp (c i • ·), (h i).2.comp_left (g := (c i • ·)) (smul_zero _)⟩

theorem tf_sum_smul (o : F.PosOn s 𝒱 χ) (h : ∀ i, IsCc (Ψ i)) (c : I → ℂ_[p]) (α) :
    tf F 𝒱 s χ (fun k => ∑ i, c i • Ψ i k) α = ∑ i, c i * tf F 𝒱 s χ (Ψ i) α := by
  obtain ⟨L, e⟩ := exists_linearMap_boundaryVector o
  rw [← e _ (cc_lin h c), show coef 𝒱 (fun k => ∑ i, c i • Ψ i k) = ∑ i, c i • coef 𝒱 (Ψ i) by ext; simp [coef, Finset.sum_mul]]
  simp [e _ (h _), Symb.sum_apply]

theorem value_lin (V : Vectors F 𝒱) (S : Site K E) (s : Bool) (n : FunctionWithNebentypus F 𝒱) {m : ℕ} (e : Fin m → CoefficientExtension₂.integralCoefficients₂ K 𝒱) (x : Fin m → ℂ_[p])
    (k : ∀ k, coef 𝒱 n.Φ k = ∑ j, x j * inc ((e j).1 k)) : ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ → ∀ α,
      dilate (y.1.n / 2 : ℕ) (tf F 𝒱 s y.1.χ n.Φ) α = V.u s n.ϰ y.1.n y.1.χ * ∑ j, x j * E.val inc (V.a S (Z2 p) s (gen _ (e j)) α) y.2 := by
  obtain ⟨P, j, r, c, c0, hj, hr⟩ := exists_ring x
  let _ := j.toAlgebra
  have := (V.isVectors S P.S).value s (∑ i, r i • gen P.S (e i)) ℂ_[p] P.ι P.pt hj n.ϰ Unit (fun _ => c) _ (fun _ => n.cc) (fun _ => n.neb) fun x => by
    rw [sum_gen, k x]; simp [RingHom.algebraMap_toAlgebra, hj, hr, Finset.sum_mul, mul_right_comm _ c]
  choose d hd using fun i => (V.isVectors S (Z2 p)).null s (gen _ (e i))
  filter_upwards [this, S.of_near (val_lin P.pt .univ r fun i => (V.isVectors S P.S).null s (gen _ (e i))),
    eventually_all.2 fun i => S.of_near (E.val_map_uniform P.pt (isHom_id E) (algebraMap (Z2 p) P.S) (d i))] with y h v1 v2 o α
  replace h := h o α
  simp only [Fintype.sum_unique, smul_eq_mul, map_sum, LinearMap.map_smul, v1] at h
  rw [← mul_left_inj' c0, h, mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hr, mul_right_comm, ← V.map S S (isHom_id E) (fun _ _ => rfl) (algebraMap (Z2 p) P.S) (fun _ => rfl) s (gen _ (e i)) _ fun _ => rfl,
    v2 i _ _ ((hd i).1.choose_spec α), show P.ι.comp (algebraMap (Z2 p) P.S) = inc from RingHom.ext hj, show y.2.comp (.id G) = y.2 from rfl]

end

variable {W : Basic} {𝒱 : Weight W.N}

variable (K W) in
def gam : ℂ_[p] := ((p : ℂ_[p]) ^ W.N.choose 2) ^ Module.finrank ℚ_[p] K
theorem gam_ne : gam K W ≠ 0 := by simp [gam, hp.out.ne_zero]

theorem tf_scalar_mul (h𝒱 : 𝒱.IsBasic W) (o : F.PosOn s 𝒱 χ) {Φ : GL (Fin W.N) K → 𝒱.End K ℂ_[p]} (h : IsCc Φ) (m : ℕ) (α) :
    tf F 𝒱 s χ (fun k => Φ (scalar (Fin W.N) (primeUnit₅ K ^ m) * k)) α = (gam K W * (χ (primeUnit₅ K) : ℂ_[p]) ^ W.N) ^ m * dilate m (tf F 𝒱 s χ Φ) α := by
  have c0 : gam K W ^ m ≠ 0 := pow_ne_zero _ gam_ne
  have e : 𝒱.loc (1 : Chars Kˣ ℂ_[p]) (scalar _ (primeUnit₅ K ^ m)) = gam K W ^ m • 1 := by
    rw [map_pow, map_pow, loc_p h𝒱, Fin.rev_bijective.sum_comp Fin.val, sum_fin, smul_pow]; simp [gam]
  replace e : 𝒱.loc (1 : Chars Kˣ ℂ_[p]) (scalar _ (primeUnit₅ K ^ m))⁻¹ = (gam K W ^ m)⁻¹ • 1 := by
    rw [eq_inv_smul_iff₀ c0, ← smul_one_mul, ← e, ← map_mul, mul_inv_cancel, map_one]
  have cc (_ : Unit) := cc_left h (scalar (Fin W.N) (primeUnit₅ K ^ m))
  have := DFunLike.congr_fun (boundaryVector_eq_smul_pull o h (cc_lin cc fun _ => (gam K W ^ m)⁻¹) (scalar _ (primeUnit₅ K ^ m)) 1 fun k => by
    simp only [coef, mul_one, mul_inv_rev, map_mul, e]; simp) α
  rw [tf_sum_smul o cc, Fintype.sum_unique, inv_mul_eq_iff_eq_mul₀ c0] at this
  rw [this, mul_pow, mul_assoc]
  refine congrArg _ (congrArg₂ (· * · : ℂ_[p] → ℂ_[p] → ℂ_[p]) (by simp) (?_ : F.pull _ _ _ α = _))
  rw [← 𝔈.op_zpow, ← F.mulMat_zpow, Model.pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat _ _), coe_scalar, zpow_natCast, Units.val_one,
    Units.val_pow_eq_pow_val, primeUnit₅, Units.val_mk0]

variable (F) in
def toK : (Z2 p)ˣ →* Kˣ := Units.map (ofUnramifiedQuadraticIntegers F).toMonoidHom

theorem modul_eq (z : (Z2 p)ˣ) (m : ℕ) : Multivectors.modul ((primeUnit₅ K ^ m)⁻¹ * toK F z).1 ^ W.N.choose 2 = gam K W ^ m := by
  have hu : ‖(toK F z : K)‖ = 1 := z.1.2.2.eq_of_not_lt fun k => CoefficientExtension₂.mem_max.2 k z.isUnit
  generalize toK F z = u at hu
  have n1 : ‖Algebra.norm ℚ_[p] (u : K)‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]
    exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ _).trans hu
  have n0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one n1)
  rw [Padic.norm_eq_zpow_neg_valuation n0, zpow_eq_one_iff_right₀ p.cast_nonneg (mod_cast hp.out.ne_one), neg_eq_zero] at n1
  rw [Multivectors.modul, Units.val_mul, map_mul, show (primeUnit₅ K ^ m)⁻¹.1 = algebraMap ℚ_[p] K (p ^ m)⁻¹ by simp [primeUnit₅], Algebra.norm_algebraMap,
    Padic.valuation_mul (by simp [hp.out.ne_zero]) n0, n1]
  simp [gam, zpow_mul]; ring

variable (V : Vectors F 𝒱) (s) (O : OpenSubgroup Kˣ) (Ψ : I → GL (Fin W.N) K → 𝒱.End K ℂ_[p])

def Good {m : ℕ} (g : Fin m → GL (Fin W.N) K) (n : ℕ) (χ : Chars Kˣ ℂ_[p]) (X : Fin m → Pole p (F.Idx W.N) → ℂ_[p]) : Prop :=
  ∃ w : Kˣ →₀ ℂ_[p], (∀ ϰ : Chars Kˣ ℂ_[p], (∀ u ∈ O, ϰ u = 1) → (w.sum fun z c => c * ϰ z * Multivectors.modul z.1 ^ W.N.choose 2) *
      (V.u s (ϰ.toMonoidHom.comp (toK F)) n χ * ((ϰ * χ ^ W.N) (primeUnit₅ K) : ℂ_[p]) ^ (n / 2)) = 1) ∧
    ∀ i α, tf F 𝒱 s χ (fun k => w.sum fun z c => c • Ψ i (scalar (Fin W.N) z⁻¹ * k)) α = ∑ j, coef 𝒱 (Ψ i) (g j) * X j α

variable {Ψ} (hΨ : ∀ i, IsCc (Ψ i) ∧ (Ψ i).support ⊆ Vec.cpt K W.N)
include hΨ

variable (F) in
theorem exists_parts : ∃ (J T : Type) (_ : Fintype J) (_ : Fintype T) (ϰ : J → (Z2 p)ˣ →* ℂ_[p]ˣ) (z : T → (Z2 p)ˣ) (c : J → T → ℂ_[p])
    (n : I × J → FunctionWithNebentypus F 𝒱), (∀ j, IsOfFinOrder (ϰ j)) ∧ (∀ x, (n x).ϰ = ϰ x.2) ∧
      (∀ x k, (n x).Φ k = ∑ t, c x.2 t • Ψ x.1 (scalar (Fin W.N) (toK F (z t))⁻¹ * k)) ∧ (∀ i k, Ψ i k = ∑ j, (n (i, j)).Φ k) ∧
      ∀ ω : Chars Kˣ ℂ_[p], (∀ u ∈ O, ω u = 1) → ∀ f : ((Z2 p)ˣ →* ℂ_[p]ˣ) → ℂ_[p],
        f (ω.toMonoidHom.comp (toK F)) = ∑ j, f (ϰ j) * ∑ t, c j t * ω (toK F (z t)) := by
  choose U hU using fun i => exists_stab (hΨ i).1
  let H : Subgroup (Z2 p)ˣ := O.1.comap (toK F) ⊓ ⨅ i, (U i).1.comap (cen W.N F)
  have : Continuous (ofUnramifiedQuadraticIntegers F) := continuous_subtype_val.subtype_mk _
  have := H.quotient_finite_of_isOpen <| by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (O.isOpen.preimage (Continuous.units_map _ this)).inter (isOpen_iInter_of_finite fun i => (U i).isOpen.preimage (continuous_cen F))
  obtain ⟨J, T, _, _, ϰ, z, c, fin, h⟩ := exists_idem p H
  have k (i) (k : GL (Fin W.N) K) := h (fun y => Ψ i ((cen W.N F y)⁻¹ * k)) fun y a m => by
    rw [map_mul, mul_inv_rev, mul_assoc]; exact hU i _ (inv_mem (Subgroup.mem_iInf.1 m.2 i)) _
  refine ⟨J, T, ‹_›, ‹_›, ϰ, z, c, fun x => ⟨ϰ x.2, _, cc_lin (fun t => cc_left (hΨ x.1).1 (cen W.N F (z t))⁻¹) (c x.2), fun y g => ?_⟩,
    fin, fun _ => rfl, fun _ _ => rfl, fun i g => ?_, fun ω e f => ?_⟩
  · rw [← (k x.1 _).2]; simp only [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · dsimp only; rw [(k i g).1, map_one, inv_one, one_mul]
  obtain ⟨a, b⟩ := h (fun y => (ω (toK F y) : ℂ_[p])) fun y a m => by rw [map_mul, map_mul, e _ m.1, mul_one]
  simp only [smul_eq_mul, map_one, Units.val_one, map_mul, Units.val_mul, mul_left_comm (c _ _), ← Finset.mul_sum] at a b
  rw [← mul_one (f _), ← a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_eq_mul_right_iff.2 <| or_iff_not_imp_right.2 fun n =>
    congrArg f (MonoidHom.ext fun y => Units.ext (mul_right_cancel₀ n (b j y)))

theorem exists_good (h𝒱 : 𝒱.IsBasic W) (S : Site K E) : ∃ (m : ℕ) (g : _) (A : Fin m → Pole p (F.Idx W.N) → E.𝔸 (Z2 p)),
    (∀ j, A j ∈ nulls _ _ E) ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s 𝒱 y.1.χ → Good s V O Ψ g y.1.n y.1.χ fun j α => E.val inc (A j α) y.2 := by
  obtain ⟨J, T, _, _, ϰ, z, c, n, fin, nϰ, nΦ, sum, mass⟩ := exists_parts F O hΨ
  have su (i z k) (h : k ∉ Vec.cpt K W.N) : Ψ i (scalar (Fin W.N) (toK F z) * k) = 0 := support_subset_iff'.1 (hΨ i).2 _ <| by
    have hu : ‖(toK F z : K)‖ = 1 := z.1.2.2.eq_of_not_lt fun k => CoefficientExtension₂.mem_max.2 k z.isUnit
    simpa only [Vec.cpt, Set.mem_setOf_eq, Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, coe_scalar, smul_one_mul, Matrix.det_smul,
      Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, hu, one_pow, one_mul] using h
  obtain ⟨m, g, e, he, k⟩ := exists_interpolation 𝒱 (f := fun x => coef 𝒱 (n x).Φ) fun x =>
    ⟨support_subset_iff'.2 fun k h => by simp only [coef, nΦ, ← map_inv, su _ _ k h]; simp, _, (n x).cc, rfl⟩
  refine ⟨m, g, _, fun j => (V.isVectors S (Z2 p)).null s (gen _ ⟨e j, he j⟩), ?_⟩
  filter_upwards [eventually_all.2 fun x => value_lin V S s (n x) (fun j => ⟨e j, he j⟩) _ (k x),
    S.of_far (eventually_all.2 fun j => V.isScalars.ne_zero s _ (fin j))] with y val ne o
  have g0 : gam K W ≠ 0 := gam_ne
  let b (j) := ((gam K W * (y.1.χ (primeUnit₅ K) : ℂ_[p]) ^ W.N) ^ (y.1.n / 2) * V.u s (ϰ j) y.1.n y.1.χ)⁻¹
  obtain ⟨w, hw⟩ : ∃ w : Kˣ →₀ ℂ_[p], ∀ {X : Type} [AddCommGroup X] [Module ℂ_[p] X] (f : Kˣ → X),
      (w.sum fun z c => c • f z) = ∑ j, b j • ∑ t, c j t • f ((primeUnit₅ K ^ (y.1.n / 2))⁻¹ * toK F (z t)) :=
    ⟨∑ j, b j • ∑ t, Finsupp.single ((primeUnit₅ K ^ (y.1.n / 2))⁻¹ * toK F (z t)) (c j t), fun f => by
      simp only [← Finsupp.linearCombination_apply, map_sum, LinearMap.map_smul, Finsupp.linearCombination_single]⟩
  refine ⟨w, fun ω h => ?_, fun i α => ?_⟩
  · have u0 : V.u s (ω.toMonoidHom.comp (toK F)) y.1.n y.1.χ / V.u s (ω.toMonoidHom.comp (toK F)) y.1.n y.1.χ = 1 := by
      rw [mass ω h fun x => V.u s x y.1.n y.1.χ / V.u s x y.1.n y.1.χ]
      simp only [div_self (ne _ o)]; exact (mass ω h fun _ => 1).symm
    replace hw := @hw ℂ_[p] _ _
    simp only [smul_eq_mul] at hw
    rw [← u0, mass ω h fun x => _ / V.u s x y.1.n y.1.χ]
    simp only [mul_assoc, hw, modul_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    simp [b, mul_pow]; field_simp
  simp only [hw, mul_inv_rev, inv_inv, map_mul, mul_assoc, ← fun j => nΦ (i, j)]
  rw [tf_sum_smul o fun j => cc_left (n (i, j)).cc _]
  have this (k) : coef 𝒱 (Ψ i) k = ∑ j, coef 𝒱 (n (i, j)).Φ k := by simp only [coef, sum, Finset.sum_mul, Matrix.trace_sum]
  simp only [this, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tf_scalar_mul h𝒱 o (n _).cc, val _ o, nϰ, ← mul_assoc (_ ^ _)]
  exact inv_mul_cancel_left₀ (mul_ne_zero (by simp [g0]) (ne j o)) _

end ArtinSoluble.L.Op.BoundaryVectorOperator
