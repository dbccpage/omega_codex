import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.PoitouTateCriterion

open scoped Matrix NumberField

namespace GaloisComparison
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

theorem map_center {A B : Type} [Group A] [Group B] (e : A ≃* B) :
    (Subgroup.center A).map (e : A →* B) = Subgroup.center B := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  refine (Subgroup.mem_map_iff_mem e.injective).trans ?_
  simp only [Subgroup.mem_center_iff]
  exact ⟨fun h g => by obtain ⟨z, rfl⟩ := e.surjective g; rw [← map_mul, h, map_mul],
    fun h g => e.injective (by rw [map_mul, h, map_mul])⟩

theorem fin_im {m l : ℕ} [Fact l.Prime] {k : Fld} (hk : FiniteDimensional ℚ k) {R : Rep m (Ol l)}
    (hr : IsRep (Gal k) R) {Γ : Subgroup (GL (Fin m) (kl l))}
    (hΓ : (Γ : Set (GL (Fin m) (kl l))) = red R '' Gal k) : Finite Γ := by
  let ρ : Gal k →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red R g) fun a b => hr.1.red a a.2 b b.2
  obtain ⟨M, hM, hk⟩ := exists_ker hk hr
  have : Finite (G ⧸ Gal M) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal M)
  have : (Gal M).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal M).subgroupOf _)
    fun g hg => (hk g hg).2
  have : Γ = ρ.range := SetLike.coe_injective (hΓ.trans (Set.image_eq_range _ _))
  rw [this]
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

theorem link92S : LargeImageRestriction := by
  intro m W J C h D F K Kt ok a2 a3 a4 fK gK b π hπ l _ ι
  obtain ⟨f, N₀, N, Γ, X, hq, hN₀, rfl, hΓ, hle, hind, per, sim, i₀, hd⟩ :=
    h D ok (fun i => ⟨(b i).1, (b i).2.2⟩) π hπ l ι
  generalize hN : N₀.map (MulAut.conj X).toMonoidHom = N at *
  have hr := C.isRep hπ.1 ι
  have fE := hπ.1.fd
  let ρ₀ : Gal (D.F ⊔ D.E₀) →* GL (Fin m) (kl l) :=
    MonoidHom.mk' (fun g => red (W.r π l ι) g) fun a b => hr.1.red a a.2 b b.2
  have mem : ∀ g, ρ₀ g ∈ Γ := fun g => by
    rw [← SetLike.mem_coe, hΓ]; exact ⟨g, g.2, rfl⟩
  let ρ : Gal (D.F ⊔ D.E₀) →* Γ := ρ₀.codRestrict Γ mem
  have sur : Function.Surjective ρ := fun y => by
    have : y.1 ∈ (Γ : Set _) := y.2
    rw [hΓ] at this
    obtain ⟨g, hg, e⟩ := this
    exact ⟨⟨g, hg⟩, Subtype.ext e⟩
  have fin : Finite Γ := fin_im fE hr hΓ
  have nB : ((Gal Kt).subgroupOf (Gal F)).Normal := ⟨fun x hx g => gK.2 g g.2 x hx⟩
  let B := Gal F ⧸ (Gal Kt).subgroupOf (Gal F)
  obtain ⟨c1, c2⟩ := relfinrank_eq gK.1
  have cB : Nat.card B = F.relfinrank Kt := c1.symm
  have : Finite B := Nat.finite_of_card_ne_zero (cB ▸ c2)
  let j : Gal (D.F ⊔ D.E₀) →* B × (ZMod l)ˣ :=
    ((QuotientGroup.mk' _).comp (Subgroup.inclusion (Gal_anti (a2.trans le_sup_left)))).prod
      ((modCyclotomicCharacter l).comp (Subgroup.subtype _))
  let U : Subgroup G := Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l)
  have hU : U ≤ Gal (D.F ⊔ D.E₀) :=
    inf_le_left.trans (Gal_anti (sup_le_sup_right le_sup_right _))
  have hj : j.ker ≤ U.subgroupOf _ := fun g hg => by
    have h1 : g.1 ∈ Gal Kt := (QuotientGroup.eq_one_iff
      (Subgroup.inclusion (Gal_anti (a2.trans le_sup_left)) g)).1 (congrArg Prod.fst hg)
    have h2 : modCyclotomicCharacter l g = 1 := congrArg Prod.snd hg
    refine ⟨mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨Gal_anti a4 h1, Gal_sup_le_left g.2⟩,
      Gal_sup_le_right g.2⟩, mem_Gal_cyc.2 fun z hz => ?_⟩
    change g.1 z = z
    rw [modCyclotomicCharacter_spec₂ g hz, h2, Units.val_one, ZMod.val_one, pow_one]
  have nΓ' : (j.ker.map ρ).Normal := (MonoidHom.normal_ker j).map ρ sur
  let e : N.subgroupOf Γ ≃* N := Subgroup.subgroupOfEquivOfLe hle
  let q := QuotientGroup.congr _ _ e (map_center e)
  obtain ⟨r1, r2⟩ := CharactersWithLocalConditions.step9 Γ (Gal (D.F ⊔ D.E₀) ⧸ j.ker) B (ZMod l)ˣ (N.subgroupOf Γ)
    (j.ker.map ρ) ((U.subgroupOf _).map ρ) (QuotientGroup.kerLift j)
    (QuotientGroup.map _ _ ρ (Subgroup.le_comap_map _ _)) l (QuotientGroup.kerLift_injective j)
    (QuotientGroup.map_surjective_of_surjective _ _ _
      (QuotientGroup.mk_surjective.comp sur) _)
    (Subgroup.map_injective Γ.subtype_injective (by
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hle, per]))
    (q.isSimpleGroup_congr.2 sim)
    (by
      rw [cB]
      refine (b i₀).2.1.trans_le (Nat.le_of_dvd Nat.card_pos ?_)
      rwa [Nat.card_congr q.toEquiv])
    (((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hind).symm) (Subgroup.map_mono hj)
  refine ⟨f, N₀, ((U.subgroupOf _).map ρ).map Γ.subtype, X, hq, hN₀, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hU hg⟩, hg, rfl⟩, rfl⟩
  · rw [hN, ← Subgroup.map_subgroupOf_eq_of_le hle]; exact Subgroup.map_mono r1
  · rw [hN, ← Subgroup.map_subgroupOf_eq_of_le hle,
      Subgroup.relIndex_map_map_of_injective _ _ Γ.subtype_injective]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 r2.symm

theorem alg_kl {l : ℕ} [Fact l.Prime] (c : kl l) :
    ∃ p : Polynomial (ZMod l), p.Monic ∧ p.eval₂ (ZMod.castHom (dvd_refl l) (kl l)) c = 0 := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  have hi : IsIntegral ℚ_[l] (x : Ql l) := Algebra.IsIntegral.isIntegral _
  have hc := (spectralValue_le_one_iff (minpoly.monic hi)).1 (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2)
  obtain ⟨p, e, -, hp⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (f := PadicInt.Coe.ringHom (p := l)) (p := minpoly ℚ_[l] (x : Ql l)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun n =>
      ⟨⟨_, hc n⟩, rfl⟩) (minpoly.monic hi)
  let j : ℤ_[l] →+* Ol l := ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict _
    fun a => mem_padicClosureIntegers_iff_norm_le_one₂.2 ((norm_algebraMap' _ _).trans_le a.2)
  have h0 : p.eval₂ j x = 0 := by
    refine Subtype.val_injective ?_
    have := Polynomial.hom_eval₂ p j (Ol l).subtype x
    refine this.trans ?_
    have h := minpoly.aeval ℚ_[l] (x : Ql l)
    rw [← e, Polynomial.aeval_def, Polynomial.eval₂_map] at h
    exact h
  refine ⟨p.map PadicInt.toZMod, hp.map _, ?_⟩
  have hj : (ZMod.castHom (dvd_refl l) (kl l)).comp PadicInt.toZMod =
      (IsLocalRing.residue (Ol l)).comp j := by
    ext a
    have h1 := PadicInt.toZMod_spec a
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at h1
    have := res_zero (x := j (a - ZMod.cast (PadicInt.toZMod a)))
      ((norm_algebraMap' (Ql l) ((a - ZMod.cast (PadicInt.toZMod a) : ℤ_[l]) : ℚ_[l])).trans_lt h1)
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [RingHom.comp_apply, RingHom.comp_apply, this, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.cast_eq_val, map_natCast, map_natCast]
  rw [Polynomial.eval₂_map, hj, ← Polynomial.hom_eval₂, h0, map_zero]

theorem fin_order_kl {l : ℕ} [hl : Fact l.Prime] (c : (kl l)ˣ) :
    ∃ n : ℕ, n.Coprime l ∧ c ^ n = 1 := by
  let _ : Algebra (ZMod l) (kl l) := (ZMod.castHom (dvd_refl l) (kl l)).toAlgebra
  have : Algebra.IsIntegral (ZMod l) (kl l) := ⟨alg_kl⟩
  let e : kl l →ₐ[ZMod l] AlgebraicClosure (ZMod l) := IsAlgClosed.lift
  obtain ⟨n, a, b⟩ := fin_order (Units.map (e : kl l →* AlgebraicClosure (ZMod l)) c)
  refine ⟨n, a, Units.ext (e.injective ?_)⟩
  simpa using congrArg Units.val b

open Matrix.GeneralLinearGroup in
theorem step8kl {l h m : ℕ} [hl : Fact l.Prime] (F : GL (Fin m) (kl l) →* GL (Fin m) (kl l))
    (N Γ Γ₀ : Subgroup (GL (Fin m) (kl l))) (hh : 0 < h) (hm : 0 < m)
    (hF : (∀ g, (F g).val = g.val.map (· ^ l ^ h)) ∨ ∀ g, (F g).val = (g⁻¹.val.map (· ^ l ^ h))ᵀ)
    (hN : N = F.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker) (h1 : ⁅N, N⁆ = N)
    (h2 : ⁅F.eqLocus (MonoidHom.id _), F.eqLocus (MonoidHom.id _)⁆ = N)
    (hirr : ∀ W : Submodule (kl l) (Fin m → kl l), (∀ g ∈ N, ∀ w ∈ W, g.val *ᵥ w ∈ W) →
      W = ⊥ ∨ W = ⊤) (hfin : Finite Γ) :
    Γ₀ ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γ₀, g * h * g⁻¹ ∈ Γ₀) → N ≤ Γ₀ ⊔ Subgroup.center _ →
    Γ₀ ≤ F.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ →
    ⁅Γ, Γ⁆ = N ∧ (N.relIndex Γ).Coprime l := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq : 1 < l ^ h := Nat.one_lt_pow hh.ne' hl.out.one_lt
  refine step8 _ F N Γ Γ₀ l hl.out hfin h1 h2 (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_)
    (fun g hg => ?_)
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' d.val)
    have := (hirr (Module.End.eigenspace (Matrix.toLin' d.val) c) fun g hg w hw => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← Subgroup.mem_centralizer_iff.1 hd g hg,
        Units.val_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]).resolve_left hc
    refine mem_center_iff_val_mem_range_scalar.2 ⟨c, Matrix.toLin'.injective ?_⟩
    refine LinearMap.ext fun w => ?_
    rw [Module.End.mem_eigenspace_iff.1 (this.ge Submodule.mem_top : w ∈ _)]
    ext i; simp [Matrix.mulVec_diagonal]
  · rw [center_eq_range_scalar] at hd ⊢
    obtain ⟨c, rfl⟩ := hd
    have hmap : ∀ z : (kl l)ˣ, (scalar (Fin m) z).val.map (· ^ l ^ h) =
        (scalar (Fin m) (z ^ l ^ h)).val := fun z => by
      ext i j; by_cases e : i = j <;> simp [scalar, e, Matrix.diagonal_pow, hl.out.ne_zero]
    have root : ∀ n : ℕ, 0 < n → ∀ c : (kl l)ˣ, ∃ z, z ^ n = c :=
      fun n hn c => by
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c.1 hn
        exact ⟨Units.mk0 z (by rintro rfl; exact c.ne_zero (by rw [← hz, zero_pow hn.ne'])),
          Units.ext hz⟩
    rcases hF with hF | hF
    · obtain ⟨z, hz⟩ := root (l ^ h - 1) (by omega) c
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z ^ l ^ h) from Units.ext (by rw [hF, hmap]),
        ← map_inv, ← map_mul, ← hz, inv_mul_eq_div, pow_sub _ hq.le, pow_one, div_eq_mul_inv]
    · obtain ⟨z, hz⟩ := root (l ^ h + 1) (by omega) c⁻¹
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z⁻¹ ^ l ^ h) from Units.ext (by
          rw [hF, ← map_inv, hmap]; exact Matrix.diagonal_transpose _),
        ← map_inv, ← map_mul, ← pow_succ', inv_pow, hz, inv_inv]
  · rw [center_eq_range_scalar] at hd
    obtain ⟨c, rfl⟩ := hd
    obtain ⟨n, a, b⟩ := fin_order_kl c
    exact ⟨n, a, by rw [← map_pow, b, map_one]⟩
  · obtain ⟨n, a, b⟩ := fin_order_kl (det g)
    exact ⟨n, a, hN ▸ ⟨pow_mem (show g ∈ F.eqLocus (MonoidHom.id _) from hg) n,
      (by rw [map_pow, b] : det (g ^ n) = 1)⟩⟩


theorem bigImageOfResidualStructure_holds : BigImageOfResidualStructure := by
  intro m W J hm C h D ok b π hπ l _ ι
  obtain ⟨f, F', N₀, Γ, Γ₁, Γ₀, X, hq, hF, hN, hΓ, h1, a1, a2, a3, a4, per, der, sim, hd⟩ :=
    h D ok b π hπ l ι
  have hN' : N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
      N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1 := by
    have d : ∀ g : GL (Fin m) (kl l), g ∈ Matrix.GeneralLinearGroup.det.ker ↔ g.val.det = 1 :=
      fun g => by rw [MonoidHom.mem_ker, Units.ext_iff]; rfl
    refine hF.imp (fun e => ?_) fun e => ?_ <;> ext g <;> rw [hN, Subgroup.mem_inf, d, and_comm] <;>
      refine and_congr_right fun _ => (Units.ext_iff (u := F' g) (v := g)).trans ?_ <;> rw [e]
    · rfl
    · have i : (g⁻¹.val.map (iterateFrobenius (kl l) l f))ᵀ *
          (g.val.map (iterateFrobenius (kl l) l f))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Matrix.map_mul]; simp
      change (g⁻¹.val.map (iterateFrobenius (kl l) l f))ᵀ = _ ↔ _
      rw [mul_one]
      exact ⟨fun x => mul_eq_one_comm.1 (x ▸ i), fun x => by
        rw [← mul_one (g⁻¹.val.map _)ᵀ, ← x, ← mul_assoc, i, one_mul]⟩
  have fΓ := fin_im hπ.1.fd (C.isRep hπ.1 ι) hΓ
  have fΓ₁ : Finite Γ₁ := h1 ▸ Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have S : ResidualImage.Setting l f m (kl l) := by
    let _ : Algebra (ZMod l) (kl l) := ZMod.algebra _ _
    exact ⟨hm, hq, ⟨(IsAlgClosed.lift : GaloisField l (2 * f) →ₐ[ZMod l] kl l).toRingHom⟩⟩
  have n1 : N₀.map (MulAut.conj (1 : GL (Fin m) (kl l))).toMonoidHom = N₀ := by ext; simp
  have fN : Finite N₀ := by
    rcases hN' with rfl | rfl
    · exact S.finite false
    · obtain ⟨Q, hQ⟩ := S.twistedSpecialUnitaryGroup_one_eq_map_conj
      have : Finite (ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) (ResidualImage.antidiagonalOnes m (kl l))) := S.finite true
      rw [hQ]
      exact Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have sp := (ResidualImage.lemma82 l f m (kl l) S N₀ (hN'.imp_right .inl) 1 N₀ fN n1.le (by
    rw [n1, Subgroup.relIndex_self]; exact (Fact.out : l.Prime).one_lt.ne' ∘ Nat.dvd_one.1)).2
  obtain ⟨r1, r2⟩ := step8kl F' N₀ Γ₁ Γ₀ (Nat.pos_of_ne_zero (by rintro rfl; simp at hq)) (by omega)
    hF hN per der (irr_of_span N₀ sp) fΓ₁ a1 a2 a3 a4
  have back : Γ₁.map (MulAut.conj X⁻¹).toMonoidHom = Γ := by
    rw [h1, Subgroup.map_map]
    ext g; simp [mul_assoc]
  let q := QuotientGroup.congr _ _ _ (map_center ((MulAut.conj X⁻¹).subgroupMap N₀))
  refine ⟨f, N₀, _, Γ, X⁻¹, hq, hN', rfl, hΓ, ?_, ?_, by rw [← Subgroup.map_commutator, per],
    q.isSimpleGroup_congr.1 sim, hd.imp fun i x => Nat.card_congr q.toEquiv ▸ x⟩
  · rw [← back, ← r1]; exact Subgroup.map_mono (Subgroup.commutator_le_self _)
  · rw [← back, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj X⁻¹).injective]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 r2.symm

end GaloisComparison
