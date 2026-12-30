import Gln.Functoriality.SmallRank.Statements.TensorProductLifting.Hypotheses
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap

open scoped Matrix NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
variable {m : ℕ}

def ResidualImageProposition (W : World m) (J : ℕ) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), Ok m D → F ≤ D.F → F ≤ K → K ≤ Kt → FiniteDimensional ℚ Kt →
    GalOver F Kt → (∀ i, J < D.t i ∧ F.relfinrank Kt < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      Irr (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) ∧
      Adequate (red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G)) ∧
      Big (red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G))

def ResidualImageFieldStatement (W : World m) (J : ℕ) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), Ok m D → F ≤ D.F → F ≤ K → K ≤ Kt → FiniteDimensional ℚ Kt →
    GalOver F Kt → (∀ i, J < D.t i ∧ F.relfinrank Kt < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      ∃ (f : ℕ) (N₀ H : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
        (N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
          N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1) ∧
        (H : Set (GL (Fin m) (kl l))) =
          red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G) ∧
        N₀.map (MulAut.conj X).toMonoidHom ≤ H ∧
        ¬ l ∣ (N₀.map (MulAut.conj X).toMonoidHom).relIndex H ∧
        ∃ F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l),
          ((∀ g, (F' g).val = g.val.map (· ^ l ^ f)) ∨
            ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) ∧
          N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker ∧ ⁅N₀, N₀⁆ = N₀ ∧
          H.map (MulAut.conj X⁻¹).toMonoidHom ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _

def ResidualImageClassStatement (W : World m) (J : ℕ) : Prop :=
  ∀ D : Data, Ok m D → (∀ i, J < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, IsSteinbergOfGivenTypes W D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      ∃ (f : ℕ) (N₀ N Γ : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)), 23 ≤ l ^ f ∧
        (N₀ = ResidualImage.FixedSpecialLinearGroup m (iterateFrobenius (kl l) l f) ∨
          N₀ = ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) 1) ∧
        N = N₀.map (MulAut.conj X).toMonoidHom ∧
        (Γ : Set (GL (Fin m) (kl l))) = red (W.r π l ι) '' Gal (D.F ⊔ D.E₀) ∧
        N ≤ Γ ∧ ¬ l ∣ N.relIndex Γ ∧ ⁅N, N⁆ = N ∧ IsSimpleGroup (N ⧸ Subgroup.center N) ∧
        (∃ i, D.t i ∣ Nat.card (N ⧸ Subgroup.center N)) ∧
        ∃ F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l),
          ((∀ g, (F' g).val = g.val.map (· ^ l ^ f)) ∨
            ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ f))ᵀ) ∧
          N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker ∧ ⁅N₀, N₀⁆ = N₀ ∧
          Γ.map (MulAut.conj X⁻¹).toMonoidHom ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _


theorem lang_aux {A : Type} [Group A] (F : A →* A) (N Γ : Subgroup A) (h1 : ⁅Γ, Γ⁆ = N)
    (hN : ∀ g ∈ N, F g = g) (hc : Subgroup.centralizer (N : Set A) ≤ Subgroup.center A)
    (hl : ∀ d ∈ Subgroup.center A, ∃ z ∈ Subgroup.center A, d = z⁻¹ * F z) :
    Γ ≤ F.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ := fun g hg => by
  have nn : ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun n hn => by
    have hn' : n ∈ Γ := Subgroup.commutator_le_self Γ (h1 ▸ hn)
    have := Subgroup.commutator_mem_commutator hg hn'
    rw [h1, commutatorElement_def] at this
    simpa using N.mul_mem this hn
  have hd : g⁻¹ * F g ∈ Subgroup.center A := hc (Subgroup.mem_centralizer_iff.2 fun n hn => by
    have := hN _ (nn n hn)
    rw [map_mul, map_mul, map_inv, hN n hn] at this
    calc n * (g⁻¹ * F g) = g⁻¹ * (g * n * g⁻¹) * F g := by group
      _ = g⁻¹ * F g * n := by rw [← this]; group)
  obtain ⟨z, hz, e⟩ := hl _ hd
  have : g * z⁻¹ ∈ F.eqLocus (MonoidHom.id _) := by
    change F (g * z⁻¹) = g * z⁻¹
    have e' : F g = g * (z⁻¹ * F z) := by rw [← e]; group
    rw [map_mul, map_inv, e']; group
  simpa using Subgroup.mul_mem_sup this hz

theorem residualImageField_of_class {W : World m} {J : ℕ} (C : W.GaloisRepCompatibility) (h : ResidualImageClassStatement W J) : ResidualImageFieldStatement W J := by
  intro D F K Kt ok a2 a3 a4 fK gK b π hπ l _ ι
  obtain ⟨f, N₀, N, Γ, X, hq, hN₀, rfl, hΓ, hle, hind, per, sim, ⟨i₀, hd⟩, F', x1, x2, x3, x4⟩ :=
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
  refine ⟨f, N₀, ((U.subgroupOf _).map ρ).map Γ.subtype, X, hq, hN₀, ?_, ?_, ?_, F', x1, x2, x3,
    (Subgroup.map_mono (Subgroup.map_subtype_le _)).trans x4⟩
  · ext y
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hU hg⟩, hg, rfl⟩, rfl⟩
  · rw [hN, ← Subgroup.map_subgroupOf_eq_of_le hle]; exact Subgroup.map_mono r1
  · rw [hN, ← Subgroup.map_subgroupOf_eq_of_le hle,
      Subgroup.relIndex_map_map_of_injective _ _ Γ.subtype_injective]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 r2.symm

open Matrix.GeneralLinearGroup in
theorem le_eqLocus_sup_center_of_commutator_eq_via_lang {l h m : ℕ} [hl : Fact l.Prime] (F : GL (Fin m) (kl l) →* GL (Fin m) (kl l))
    (N Γ : Subgroup (GL (Fin m) (kl l))) (hh : 0 < h) (hm : 0 < m)
    (hF : (∀ g, (F g).val = g.val.map (· ^ l ^ h)) ∨ ∀ g, (F g).val = (g⁻¹.val.map (· ^ l ^ h))ᵀ)
    (hN : N = F.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker) 
    (hirr : ∀ W : Submodule (kl l) (Fin m → kl l), (∀ g ∈ N, ∀ w ∈ W, g.val *ᵥ w ∈ W) →
      W = ⊥ ∨ W = ⊤) (h1 : ⁅Γ, Γ⁆ = N) : Γ ≤ F.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq : 1 < l ^ h := Nat.one_lt_pow hh.ne' hl.out.one_lt
  refine lang_aux F N Γ h1 (fun g hg => (hN ▸ hg).1) (fun d hd => ?_) (fun d hd => ?_)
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

theorem residualImageClass_of_larsenPink {W : World m} {J : ℕ} (hm : 3 ≤ m) (C : W.GaloisRepCompatibility) (h : TensorProductLifting.ResidualImageStructure W J) :
    ResidualImageClassStatement W J := by
  intro D ok b π hπ l _ ι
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
    q.isSimpleGroup_congr.1 sim, hd.imp fun i x => Nat.card_congr q.toEquiv ▸ x,
    F', hF, hN, per, by
      rw [inv_inv, ← h1]
      exact le_eqLocus_sup_center_of_commutator_eq_via_lang F' N₀ Γ₁ (Nat.pos_of_ne_zero (by rintro rfl; simp at hq)) (by omega) hF hN
        (irr_of_span N₀ sp) r1⟩
  · rw [← back, ← r1]; exact Subgroup.map_mono (Subgroup.commutator_le_self _)
  · rw [← back, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj X⁻¹).injective]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 r2.symm

theorem l92 {W : World m} {J : ℕ} (hm : 3 ≤ m) (h : ResidualImageFieldStatement W J) : ResidualImageProposition W J := by
  intro D F K Kt a1 a2 a3 a4 a5 a6 a7 π hπ l _ ι
  obtain ⟨f, N₀, H, X, hq, hN, hH, hle, hind, F', x1, x2, x3, x4⟩ := h D F K Kt a1 a2 a3 a4 a5 a6 a7 π hπ l ι
  have S : ResidualImage.Setting l f m (kl l) := by
    let _ : Algebra (ZMod l) (kl l) := ZMod.algebra _ _
    exact ⟨hm, hq, ⟨(IsAlgClosed.lift : GaloisField l (2 * f) →ₐ[ZMod l] kl l).toRingHom⟩⟩
  have hfN : Finite N₀ := by
    rcases hN with rfl | rfl
    · exact S.finite false
    · obtain ⟨Q, hQ⟩ := S.twistedSpecialUnitaryGroup_one_eq_map_conj
      have : Finite (ResidualImage.TwistedSpecialUnitaryGroup (iterateFrobenius (kl l) l f) (ResidualImage.antidiagonalOnes m (kl l))) := S.finite true
      rw [hQ]
      exact Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have hfM : Finite (N₀.map (MulAut.conj X).toMonoidHom) :=
    Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have hfH : Finite H := by
    refine (Subgroup.finite_iff_finite_and_finiteIndex
      ((N₀.map (MulAut.conj X).toMonoidHom).subgroupOf H)).2 ⟨?_, ⟨fun e => hind ?_⟩⟩
    · exact Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe hle).symm.toEquiv
    · rw [Subgroup.relIndex, e]; exact dvd_zero _
  have back : (N₀.map (MulAut.conj X).toMonoidHom).map (MulAut.conj X⁻¹).toMonoidHom = N₀ := by
    rw [Subgroup.map_map]
    ext g; simp [mul_assoc]
  obtain ⟨h1, h2⟩ := ResidualImage.lemma82 l f m (kl l) S N₀ (hN.imp_right .inl) X H hfH hle hind
  refine ⟨fun V hV => irr_of_span H h2 V fun g hg v hv => ?_, hH ▸ adequate_of H h1,
    f, F', N₀, H, _, X⁻¹, hq, x1, x2, hH, rfl, hfH, back ▸ Subgroup.map_mono hle, x4, by
      rw [← back, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj X⁻¹).injective]
      exact hind, x3⟩
  have : g ∈ (H : Set (GL (Fin m) (kl l))) := hg
  rw [hH] at this
  obtain ⟨x, hx, rfl⟩ := this
  exact hV x hx v hv

end TensorProductLifting
