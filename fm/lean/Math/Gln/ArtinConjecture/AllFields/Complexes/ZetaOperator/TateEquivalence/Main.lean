import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.FibreDecomposition
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.SchwartzBases
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariantsMain
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.DistributionCochains
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Zeta.Tate
open Ch Sys ArtinAllFields.Cx AmalgamFibre
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (H : Subgroup (GeneralLinearOver K 1)) (T : Set (Fin (n + 1)))

set_option maxHeartbeats 500000
open Matrix.GeneralLinearGroup (scalar)

omit [Algebra ℤ_[p] R] in
theorem exists_per (c : IsCyc R q) : ∃ P : Per (Cyc R q), (∀ k, P.c k = per R q k.natAbs) ∧
    ∀ (M : Type) [AddCommGroup M] [Module (Cyc R q) M], Module.Projective (Cyc R q) M → P.Free M := by
  have two : 1 < q := let ⟨_, pr, _, e, h⟩ := c; h ▸ Nat.one_lt_pow e.succ_ne_zero pr.one_lt
  have e : per R q 0 ^ (q - 2) * per R q 0 = per R q 1 := by simp [per, ← pow_succ, show q - 2 + 1 = q - 1 by omega]
  obtain ⟨P, h⟩ : ∃ P : Per (Cyc R q), ∀ k, P.c k = per R q k.natAbs :=
    ⟨⟨per R q 0, per R q 0 ^ (q - 2), by rw [e, mul_comm, c.per_mul 0]⟩, fun k => by simp only [Per.c, e]; simp [per]⟩
  refine ⟨P, h, fun M _ _ _ k x z => (c.exact (h k ▸ z)).imp fun y e => ?_⟩
  simp only [e, h, per, Int.natAbs_even, Nat.even_add_one, Int.even_sub_one]

theorem of_tate {M N : Type} [AddCommGroup M] [Module (Cyc R q) M] [DifferentialGrading M] [AddCommGroup N] [Module (Cyc R q) N] [DifferentialGrading N] {P : Per (Cyc R q)}
    (hP : ∀ k, P.c k = per R q k.natAbs) (hM : IsDifferentialGraded (Cyc R q) M) (hN : IsDifferentialGraded (Cyc R q) N) (fM : P.Free M) (fN : P.Free N) {F : M →ₗ[Cyc R q] N} {e i : ℤ}
    (hF : IsHom e F) (Q : IsQuasiIsomorphism (P.map F)) {y : Fix R q M} (hy : y ∈ DifferentialGrading.X i) (ker : ∀ k, F (y k) = 0) (cl : ∀ k, d y (k + 1) = 0) :
    ∃ x ∈ DifferentialGrading.X i, ∃ w ∈ DifferentialGrading.X (i + 1), y = Fix.of (per R q 1 • x) + d w := by
  let res (x : ℤ → M) : Fix R q M := fun k => x k
  have D (x) (k : ℕ) : P.D d x (k + 1) = d (res x) (k + 1) := by
    rw [Fix.d_succ, Per.D_apply, hP, neg_one_pow_eq_ite]
    simp [res, sg, parity_simps]
  rw [Fix.mem_iff] at hy
  obtain ⟨z, c, h⟩ := fM.down hM _ 0 (fun k => y k.toNat) (hy 0) fun k l => by
    obtain ⟨k, rfl⟩ := Int.eq_succ_of_zero_lt l
    exact (D _ k).trans (cl k)
  replace h (k : ℕ) : (Per.pt hM i z).1 k = y k := (congrArg _ (h k k.cast_nonneg)).trans (hM.part_self (hy k))
  replace c := Per.pt_cycle hM i c
  obtain ⟨u, du⟩ := fN.finite hN (i + e) 0 (P.map F (Per.pt hM i z)) (fun k => by rw [add_right_comm]; exact hF.deg (hM.part_mem _ _))
    (fun k l => by lift k to ℕ using l.le; rw [Per.map_val, h, ker]) (by rw [(P.hom hF.comm).comm, c, map_zero])
  obtain ⟨w, dw⟩ := Q.inj _ _ c du
  have key (k : ℕ) : y k = P.D d (Per.pt hM (i + 1) w) k := by
    change _ = (d (Per.pt hM (i + 1) w)).1 k
    rw [Per.d_pt, dw, add_sub_cancel_right, ← h]
    exact (hM.part_self (hM.part_mem _ _)).symm
  refine ⟨(Per.pt hM (i + 1) w).1 (-1), by simp [Per.pt, hM.part_mem], res (Per.pt hM (i + 1) w), Fix.mem_iff.2 fun _ => hM.part_mem _ _, funext fun k => (key k).trans ?_⟩
  cases k with
  | zero =>
    change _ = per R q 1 • _ + d (res _) 0
    rw [Fix.d_zero, Per.D_apply, hP, add_comm]
    simp [res, sg]
  | succ k => exact (D _ k).trans (zero_add _).symm

theorem cover_basis (R' : Type) [CommRing R'] [Algebra ℤ_[p] R'] [Algebra R R'] (χ' : (Af K)ˣ →* R'ˣ) (s) : ∃ (ι : Type) (e : ι → _ → R),
    (∀ k, e k ∈ (cover X S χ a T).sub s) ∧ BorelIwasawa.IsBas e ((cover X S χ a T).sub s) ((cover X S χ a T).null s) ∧
      BorelIwasawa.IsBas e ((cover X S χ' a T).sub s) ((cover X S χ' a T).null s) := by
  dsimp only [cover, res, uni]
  split_ifs
  · exact exists_common_schwartz_basis R R' S _
  · refine ⟨Empty, 0, by simp, ?_, ?_⟩ <;> exact ⟨fun _ _ => Subsingleton.elim .., fun f (z : f = 0) => ⟨0, by simp [z]⟩⟩

theorem cover_projective : Module.Projective R (cover X S χ a T).Ch := ParabolicAmalgam.cover_valid.projective fun s _ =>
  let ⟨_, _, m, b, _⟩ := cover_basis X S χ a T R χ s
  have := b.free m
  .of_free

theorem isRed [NeZero q] (ch : (p : R) = 0) (τ : Chr q K) : IsRed R q (red R X S a T τ) := by
  have ch' : (p : Cyc R q) = 0 := by rw [← map_natCast (algebraMap R _), ch, map_zero]
  have v : (cover X S (univ R τ) a T).Valid := ParabolicAmalgam.cover_valid
  have w : (cover (R := R) X S 1 a T).Valid := ParabolicAmalgam.cover_valid
  have c : IsChange (Cyc.aug R q).toRingHom.toSemilinearMap (cover X S (univ R τ) a T) (cover (R := R) X S 1 a T) :=
    { act := rfl
      eqv _ _ := funext fun _ => by change Cyc.aug R q (_ * _) = _ * Cyc.aug R q _; simp [AmalgamFibre.wt, RankOneMeasure.eps_eq_one (X := X) ch, RankOneMeasure.eps_eq_one (X := X) ch', univ, Cyc.aug]
      sub s f m := ParabolicAmalgam.mem_ite_bot.2 ((ParabolicAmalgam.mem_ite_bot.1 m).imp (fun z : f = 0 => by rw [z]; exact funext fun _ => map_zero (Cyc.aug R q)) (.imp_right fun m => ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ((ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 m).comp (Cyc.aug R q) (map_zero _))))
      null s f z y m := (congrArg _ (z y m)).trans (map_zero _) }
  let _ : Algebra (Cyc R q) R := (Cyc.aug R q).toAlgebra
  have sm (r : R) (f : (Fin n → Af K) → Cyc R q) : (f · • r) = r • (Cyc.aug R q).toRingHom.toSemilinearMap ∘ f := funext fun _ => mul_comm _ r
  obtain ⟨E, h⟩ := BorelIwasawa.exists_tensor v w rfl (fun r γ f => by rw [sm, sm, c.eqv, (w.lin γ).map_smul]) (fun r s f m => sm r f ▸ Submodule.smul_mem _ r (c.sub s f m))
    (fun r s f m => sm r f ▸ Submodule.smul_mem _ r (c.null s f m)) (cover_basis X S _ a T R 1)
  have e : ∀ x, red R X S a T τ x = E (1 ⊗ₜ x) := Ch.ind (fun s f m => by rw [h _ _ _ m, sm, one_smul]; exact c.of m) fun _ _ a b => by
    rw [TensorProduct.tmul_add, E.map_add, LinearMap.map_add, a, b]
  have su : Surjective (algebraMap (Cyc R q) R) := fun r => ⟨_, (Cyc.aug R q).commutes r⟩
  have ker {A M : Type} [CommRing A] [Algebra A R] [AddCommGroup M] [Module A M] (su : Surjective (algebraMap A R)) {s : A}
      (h : ∀ y, algebraMap A R y = 0 ↔ s ∣ y) (x : M) (z : (1 : R) ⊗ₜ[A] x = 0) : ∃ y, x = s • y := by
    obtain ⟨y, k⟩ := (rTensor_exact M (f := s • .id) (g := Algebra.linearMap A R) (fun y => (h y).trans (exists_congr fun _ => eq_comm)) su (1 ⊗ₜ x)).1 (by simpa using z)
    exact ⟨TensorProduct.lid A M y, by simpa using congrArg (TensorProduct.lid A M) k.symm⟩
  refine ⟨v.isDifferentialGraded₂, w.isDifferentialGraded₂, cover_projective .., LinearMap.map_add _, (red R X S a T τ).map_smulₛₗ, c.isHom v w, ?_, fun x z => ker su aug_ker x (E.map_eq_zero_iff.1 ((e x).symm.trans z))⟩
  rw [funext e]
  exact E.surjective.comp (TensorProduct.mk_surjective _ _ _ su)

theorem det_inj : Injective (Matrix.GeneralLinearGroup.det : GeneralLinearOver K 1 → Kˣ) := fun x y h =>
  Units.ext (Matrix.ext (by simpa using congrArg Units.val h))

theorem det_sc (x : Kˣ) : (scalar (Fin 1) x).det = x := by ext; simp

theorem homo_eq (u : GeneralLinearOver K 1) : homo n u = scalar _ u.det := by ext; simp [homo, onW, Matrix.one_apply, Matrix.diagonal_apply]

variable {X S H} [Fintype H]

theorem isRes (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) (tor : ∀ u, IsOfFinOrder u → u ∈ H) : IsRes ((univ R τ).comp (toH S)) H (Cyc.aug R q).toRingHom := by
  refine ⟨by simp [univ, Cyc.aug], ?_⟩
  obtain ⟨⟨e, pow⟩, -, σ, σq, τσ⟩ := hτ
  have : NeZero q := pow ▸ inferInstance
  let t := (τ.comp (toH S)).comp H.subtype
  have ord (k) (h : τ (part S (princ (σ ^ k))) = 1) : q ∣ k := by simpa [τσ, ← ofAdd_nsmul, ZMod.natCast_eq_zero_iff] using h
  have prim : IsPrimitiveRoot σ q := ⟨σq, fun k h => ord k (by simp only [h, map_one])⟩
  have su : Surjective t := fun x => ⟨⟨_, tor _ ((scalar (Fin 1)).isOfFinOrder (prim.isOfFinOrder (NeZero.ne q)))⟩ ^ x.toAdd.val, by simp [t, toH, τσ, ← ofAdd_nsmul]⟩
  have nd : ¬ p ∣ Nat.card t.ker := fun h => by
    obtain ⟨x, o⟩ := exists_prime_orderOf_dvd_card' p h
    rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, ← orderOf_injective _ det_inj] at o
    obtain ⟨k, -, h⟩ := prim.eq_pow_of_mem_rootsOfUnity (orderOf_dvd_iff_pow_eq_one.1 (o.dvd.trans (pow ▸ dvd_pow_self p e.succ_ne_zero)))
    rw [← h, (prim.pow_eq_one_iff_dvd k).2 (ord k (by rw [h]; exact x.2)), orderOf_one] at o
    exact (Fact.out : p.Prime).ne_one o.symm
  obtain ⟨_, u, hu⟩ := ((Fact.out : p.Prime).coprime_iff_not_dvd.2 nd).cast (R := R)
  obtain ⟨ψ, h⟩ : ∃ ψ : Cyc R q →ₗ[R] R, ∀ g, ψ (MonoidAlgebra.of R _ g) = if g = 1 then u else 0 := ⟨_, (MonoidAlgebra.basis _ R).constr_basis R _⟩
  refine ⟨(algebraMap R (Cyc R q)).toAddMonoidHom, ψ.toAddMonoidHom, (Cyc.aug R q).commutes, fun x => ?_⟩
  change ∑ γ, MonoidAlgebra.of R _ (t γ) * algebraMap R _ (ψ (MonoidAlgebra.of R _ (t γ⁻¹) * x)) = x
  clear_value t
  simp only [← Algebra.commutes, ← Algebra.smul_def]
  induction x using MonoidAlgebra.induction_on with
  | add _ _ a b => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, a, b]
  | smul _ _ a => simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, a]
  | of g =>
    simp +contextual only [← map_mul, h, map_inv, inv_mul_eq_one, ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.sum_const, MonoidHom.card_fiber_eq_of_mem_range t (su g) (su 1), ← smul_assoc]
    convert one_smul R _
    simpa [ch, Fintype.card_subtype, mul_comm] using hu

variable (X H) in
theorem exists_domain : ∃ D : Set (Fin n → Af K), ∀ w ≠ 0, (∃! γ : H, Kron.act X.P (homo n γ.1)⁻¹ w ∈ D) ∧ ∀ᶠ y in nhds w, y ∈ D ↔ w ∈ D := by
  obtain ⟨D, eqv, h⟩ := exists_choice (n := n) (K := K) H
  let o (w) (γ : H) := Kron.act X.P (homo n γ.1)⁻¹ w
  refine ⟨{w | D (o w) 1}, fun w ne => ?_⟩
  obtain ⟨a, b⟩ := h (o w) fun γ δ e => by
    refine Subtype.ext (det_inj (by_contra fun k => ne (funext fun i => ?_)))
    have z (Q : Set (Pl K)) {x y : Kˣ} (k : x ≠ y) (e : idem Q * (algebraMap K _ x * w i) = idem Q * (algebraMap K _ y * w i)) : idem Q * w i = idem Q * 0 :=
      ((sub_ne_zero.2 (Units.val_injective.ne k)).isUnit.map (algebraMap K (Af K))).mul_left_cancel (by rw [map_sub]; linear_combination e)
    simp only [o, homo_eq] at e
    generalize γ.1.det = x, δ.1.det = y at e k
    have e₁ := congr(idem X.P * $e i)
    have e₂ := congr(idem X.Pᶜ * $e i)
    simp only [Kron.act_x, Kron.act_l, ← map_inv] at e₁ e₂
    refine Kron.ext_idem X.P (z _ k ?_) (z _ (inv_injective.ne k) ?_)
    · simpa [Kron.pair, Matrix.diagonal_apply, apply_ite (algebraMap K (Af K))] using e₁
    · simpa [Kron.pair, Matrix.diagonal_apply, apply_ite (algebraMap K (Af K)), -map_inv] using e₂
  refine ⟨(existsUnique_congr fun γ => ?_).2 a, (((continuous_pi fun _ => Kron.continuous_act ..).tendsto (f := o) w).eventually b).mono fun _ e => (congrFun e 1).to_iff⟩
  simpa [o, comp_def, Kron.act_mul] using eqv (o w) (.mulLeft γ) 1

theorem tate_inside (lev : IsLev p S) (ch : (p : R) = 0) (κ : X.KroneckerData R) (le : H ≤ AmalgamFibre.units X S) (tor : ∀ u, IsOfFinOrder u → u ∈ H)
    {R' : Type} [CommRing R'] {aug : R →+* R'} (r : IsRes (χ.comp (toH S)) H aug) (P : Per R) (ker : ∀ x, aug x = 0 ↔ P.s ∣ x)
    (fr : ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Projective R M → P.Free M) (k f)
    (h : (inside n X S χ H).IsCocycle (chS (χ.comp (toH S)) H) f id (deg K * n) fun s => val S a κ (s.map (fibreVertex k))) :
    IsQuasiIsomorphism (P.map ((inside n X S χ H).cap (chS (χ.comp (toH S)) H) id (deg K * n) fun s => val S a κ (s.map (fibreVertex k)))) := by
  have v := inside_valid n X S χ H
  obtain ⟨U, t, zero, inv⟩ : ∃ U : Set (Fin n → Af K), Kron.IsTest .univ U ∧ 0 ∈ U ∧ ∀ (γ : H) w, Kron.act X.P (homo n γ.1)⁻¹ w ∈ U ↔ w ∈ U := by
    have c := isClopen_iInter_of_finite fun γ : H => (ArtinSoluble.Z.K.Ad.isClopen_box .univ 0 (one_ne_zero (α := K))).preimage (Kron.continuous_act X.P (homo n γ.1))
    refine ⟨_, ⟨(ArtinSoluble.Z.K.Ad.isCompact_box 0 (1 : K)).of_isClosed_subset c.1 (Set.iInter_subset_of_subset 1 fun _ => by simp), c.2, by simp⟩, ?_, fun γ w => ?_⟩
    · exact Set.mem_iInter.2 fun _ => by rw [Set.mem_preimage, Kron.act_zero]; exact (ArtinSoluble.Z.K.Ad.boxGrp (Fin n) .univ (1 : K)).zero_mem
    rw [Set.mem_iInter, Set.mem_iInter]
    exact (Equiv.mulRight γ⁻¹).forall_congr (by simp [Kron.act_mul])
  obtain ⟨D, hD⟩ := exists_domain (n := n) X H
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Kˣ, IsPrimitiveRoot ζ p := X.mu.elim fun _ h => ⟨_, h.isUnit_unit (NeZero.ne p)⟩
  have mζ := tor _ ((scalar (Fin 1)).isOfFinOrder (hζ.isOfFinOrder (NeZero.ne p)))
  obtain ⟨z, cyc, one⟩ := Kron.euler (J := Fin n) κ X.odd (isSide X) hζ (fun _ => RankOneMeasure.dvd_eps X _ _) (if k = 0 then ⊤ else ⊥)
  let e (w : Fin n → Af K) : R := if idem S • w ∈ U then 1 else 0
  let φ : Module.End R ((Fin n → Af K) → R) := .pi fun w => (if idem S • w ∈ D then 1 else 0 : R) • (.proj w - e w • .proj 0)
  have eγ (γ : H) (w) : e (Kron.act X.P (homo n γ.1)⁻¹ w) = e w := by simp only [e, ← Kron.act_smul, inv]
  refine tate_const r P ker (Φ := inside n X S χ H) (ρ := (inside n X S χ H).ρ) (S := schwartzOnComponents n R S) rfl v (fr _ (v.projective fun _ _ => ?_)) (fr _ projective_chS) h
    (fun s l x => ?_) (X.even_deg.mul_right n) (e := e) (Submodule.subset_span ⟨U, t, rfl⟩) (fun γ => funext fun w => congrArg (_ * ·) (eγ γ w)) (.proj 0) (by simp [e, zero])
    (by simp [inside]) φ (fun x m => ?_) ch mζ (by rw [← map_pow, hζ.1, map_one]) cyc ?_
  · obtain ⟨_, _, m, b, -⟩ := exists_common_schwartz_basis (n := n) R R S .univ
    rw [show vanish R R (.univ : Set (Fin n → Af K)) = ⊥ by ext; simp [funext_iff]] at b
    exact @Module.Projective.of_free _ _ _ _ _ (b.free m)
  · simp [val, integ, (κ.cocycle (Fin n)).deg (s.map (AmalgamVertex.kron ∘ fibreVertex k)) (by simpa [mul_comm] using l)]
  · obtain ⟨x, s, rfl⟩ := ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.1 m
    obtain ⟨y, sy, y0, hy⟩ : ∃ y : _ → R, Lc.IsSch .univ y ∧ y 0 = 0 ∧ ∀ w, y (idem S • w) = x (idem S • w) - e w * x 0 :=
      ⟨_, s.minus (.ite t (x 0)), by simp [zero], by simp [e]⟩
    have hφ (x w) : φ x w = if idem S • w ∈ D then x w - e w * x 0 else 0 := boole_mul ..
    refine ⟨ParabolicAmalgam.mem_sch_iff_isSchwartzOnS.2 ⟨fun w => if w ∈ D then y w else 0, sy.of_le ((IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_) (by simp +contextual),
      funext (by simp [hφ, hy])⟩, funext fun w => ?_⟩
    · rcases eq_or_ne w 0 with rfl | ne
      · exact (sy.smooth.eventually_eq 0).mono (by simp +contextual [y0])
      · exact ((sy.smooth.eventually_eq w).and (hD w ne).2).mono fun _ h => if_congr h.2 h.1 rfl
    calc _ = ∑ γ : H, if Kron.act X.P (homo n γ.1)⁻¹ (idem S • w) ∈ D then y (idem S • w) else 0 := by
          simp [inside, hφ, eγ, hy, Kron.act_smul, mul_sub, mul_left_comm (e w)]
      _ = y (idem S • w) := by
        rcases eq_or_ne (idem S • w) 0 with z | ne
        · simp [z, y0]
        obtain ⟨γ, a, b⟩ := (hD _ ne).1
        exact (Fintype.sum_eq_single γ fun δ n => if_neg (mt (b δ) n)).trans (if_pos a)
      _ = _ := by simp [hy, mul_comm]
  specialize one _ (ParabolicAmalgam.isTest_latt_inter_preimage (S := S) (A := Blk.ad false a) t) ⟨zero_mem _, by simpa⟩ (by
    ext w
    rw [Kron.image_act, ← det_sc ζ, ← homo_eq]
    refine and_congr ?_ (by rw [← Kron.act_smul, inv ⟨_, mζ⟩])
    simpa only [Aff.mv, Kron.pt_zero, zero_add, ← map_inv (homo n)] using! ParabolicAmalgam.mv_mem_latt_iff_of_mem_grp lev.wild (unit_mem a lev (le (inv_mem mζ))) w)
  rw [ch, zero_dvd_iff, sub_eq_zero] at one
  refine .trans (Finsupp.sum_congr fun s _ => ?_) one
  refine congrArg ((z s : R) * ·) ?_
  rw [ParabolicAmalgam.val_eq, ParabolicAmalgam.latticeIntegral, ParabolicAmalgam.kc, List.map_map, List.map_map, List.map_congr_left (g := fun i : ZMod p => ((scalar (Fin n) (ζ ^ i.val), if k = 0 then ⊤ else ⊥), 0)) fun i _ => ?_]
  · refine .trans (congrArg _ (funext fun w => ?_)) ((Lc.integ_ite ((κ.cocycle (Fin n)).dist _ ?_).empty _ (1 : R)).trans (mul_one _))
    · by_cases m : w ∈ ParabolicAmalgam.latticeOffS S (Blk.ad false a) <;> by_cases u : idem S • w ∈ U <;> simp [ParabolicAmalgam.onLat, e, m, u]
    · simp only [Kron.aff, List.forall_mem_map]; simp [Kron.along]
  · exact Prod.ext (Prod.ext ((homo_eq (scalar _ ζ ^ i.val)).trans (by rw [← map_pow, det_sc])) rfl) rfl

theorem main (lev : IsLev p S) (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) (pos : n ≠ 0) (κ : X.KroneckerData (Cyc R q)) {i : ℤ}
    {y : Fix R q (cover X S (univ R τ) a .univ).Ch} (hy : y ∈ DifferentialGrading.X i) (ker : ∀ k, AmalgamFibre.toUnits S _ a _ κ (y k) = 0) (cl : ∀ k, d y (k + 1) = 0) :
    ∃ x ∈ DifferentialGrading.X i, ∃ w ∈ DifferentialGrading.X (i + 1), y = Fix.of (per R q 1 • x) + d w := by
  have ch' : (p : Cyc R q) = 0 := by rw [← map_natCast (algebraMap R _), ch, map_zero]
  have : NeZero q := hτ.pow.elim fun _ h => h ▸ inferInstance
  obtain ⟨P, hP, fr⟩ := exists_per ⟨p, Fact.out, ch, hτ.pow⟩
  have mem (u) : u ∈ AmalgamFibre.units X S ↔ u.det ∈ S.unit K := (mem_units lev).trans (forall₂_congr fun v _ => Eq.congr_left (v.valuedAdicCompletion_eq_valuation' u.det.val))
  have := Module.Finite.iff_fg.2 (sUnits_fg lev.finite)
  obtain ⟨H, le, st, _, tor⟩ := exists_steps (U := AmalgamFibre.units X S) (M := (S.unit K).toAddSubgroup.toIntSubmodule)
    (.mk' (fun u => .ofAdd ⟨.ofMul u.1.det, (mem _).1 u.2⟩) fun u v => Subtype.ext (map_mul Matrix.GeneralLinearGroup.det u.1 v.1))
    fun _ _ e => Subtype.ext (det_inj (congrArg Subtype.val e))
  replace tor (u) (o : IsOfFinOrder u) : u ∈ H := tor u ((mem u).2 fun v _ =>
    (((v.valuation K).toMonoidHom.comp ((Units.coeHom K).comp Matrix.GeneralLinearGroup.det)).isOfFinOrder o).eq_one') o
  have := Fintype.ofFinite H
  have : IsCyclic H := isCyclic_of_injective_ringHom ((Units.coeHom K).comp (Matrix.GeneralLinearGroup.det.comp H.subtype))
    (Units.val_injective.comp (det_inj.comp Subtype.val_injective))
  have h (H) := fib_cocycle (univ R τ) a H .univ lev κ
  have Q := tate_steps ParabolicAmalgam.uni_valid h P st (units_le a lev) (tate_fib _ a lev κ ch' le pos P
    (tate_inside _ a lev ch' κ le tor (isRes ch hτ tor) P (fun x => by rw [show P.s = per R q 0 from hP 0]; exact aug_ker x) fr))
  have hF := (h (AmalgamFibre.units X S)).isHom (fib_valid ..) valid_chS
  unfold fib at hF
  rw [show above (AmalgamFibre.units X S) (fibGrp X S a) (toU X S a) = fibGrp X S a from inf_eq_left.2 fun γ _ => (mem_units lev).2 ((mem_grp a lev _).1 γ.2).2.2] at Q hF
  exact of_tate hP ParabolicAmalgam.cover_valid.isDifferentialGraded₂ valid_chS.isDifferentialGraded₂ (fr _ (cover_projective ..)) (fr _ projective_chS) hF Q hy ker cl

end ArtinAllFields.Zeta.Tate
