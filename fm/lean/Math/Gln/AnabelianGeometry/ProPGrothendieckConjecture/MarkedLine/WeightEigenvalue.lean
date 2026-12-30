import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SectionPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.SectionPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SupportLemma.CoverLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main

noncomputable section
namespace ProPGrothendieck.MarkedLine
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
variable (p : ℕ) [Fact p.Prime] (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (B : Finset (AlgebraicClosure M)) (j : ℕ)
  (l : GaM M →* Multiplicative ℤ_[p])

def wtEig : Prop := ∀ (σ : padicAbsGaloisGroup p) (T : AlgebraicClosure M ≃+* AlgebraicClosure M),
  (∀ c, T (algebraMap M _ (algebraMap (Qb p) M c)) = algebraMap M _ (algebraMap (Qb p) M (σ c))) → (∀ z ∈ B, T z = z) →
  ∀ γ γ' : GaM M, (∀ z, γ' (T z) = T (γ z)) → (l γ').toAdd = ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p]) ^ (j + 2) * (l γ).toAdd

variable {p M B j l}
theorem wt_gen (hp : p ≠ 2) (hl : Continuous l) (h : wtEig p M B j l) {ε : ℕ → Qb p} (hε : Eps p ε) {V O γ}
    (hγ : NuO p ε V O γ) : l γ = 1 := by
  have h3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨G, s, hG, -, hs, hf, hB, -⟩ := w86_Sec p M (AlgebraicClosure M) {V} B V O ⊤ hγ.1.1 isOpen_univ
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  by_contra hn
  have := kill_int p h3 (G := G.comap (padicInertiaSubgroup p).subtype) (hG.preimage continuous_subtype_val) 1 one_ne_zero (j + 1 : ℕ)
    fun τ hτ => by
      let σ : G := ⟨τ, hτ⟩
      obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) γ
      obtain ⟨t, ht, -⟩ := surfaceGroup_marking_holds p M (AlgebraicClosure M) _ l ε V O γ γ' σ (a σ) (s σ)
        (AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight (l γ).toAdd)) (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) hl hε
        hγ (fun c => hi (by rw [← hsa, hs.1])) (fun z => hf V (Finset.mem_singleton_self _) σ z _ (hsa σ z)) (hsa σ)
        hγ' (continuous_ofAdd.comp (continuous_toAdd.mul continuous_const)) (by simp)
      rw [mul_inv_cancel_comm] at ht
      have e := h σ (s σ) (hs.1 σ) (hB σ) γ γ' hγ'
      rw [ht] at e
      have e2 : ((padicCyclotomicChar σ.1 : ℤ_[p]ˣ) : ℤ_[p]) * 1 = (padicCyclotomicChar σ.1 : ℤ_[p]ˣ) * ((padicCyclotomicChar σ.1 : ℤ_[p]ˣ) : ℤ_[p]) ^ (j + 1) := by
        rw [mul_one, ← pow_succ']
        exact mul_right_cancel₀ (b := (l γ).toAdd) hn e
      rw [show τ • (1 : ℂ_[p]) = 1 from smul_one τ, zpow_natCast, ← map_pow, mul_one]
      exact (map_one _).symm.trans (congrArg _ (mul_left_cancel₀ (Units.ne_zero _) e2))
  omega

theorem eq_one_of_wtEig_of_inG (hp : p ≠ 2) (hl : Continuous l) (h : wtEig p M B j l) (S : Finset (Place (Qb p) M)) (γ : GaM M)
    (hγ : FixesMaxProPUnramifiedExtension p S γ) : l γ = 1 := by
  have hq : p.Prime := Fact.out
  obtain ⟨⟨ε, hε⟩, ⟨E, _, _, _, _, _, _, π, hπ⟩, h3⟩ := curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S
  refine Multiplicative.toAdd.injective (PadicInt.ext_of_toZModPow.1 fun e => ?_)
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let φ : GaM M →* Multiplicative (ZMod (p ^ e)) :=
    (AddMonoidHom.toMultiplicative (PadicInt.toZModPow e : ℤ_[p] →+* _).toAddMonoidHom).comp l
  have hφ : IsLocallyConstant φ := ((FinitelyGeneratedFields.ab_lc p e).comp_continuous (continuous_toAdd.comp hl)).comp Multiplicative.ofAdd
  have hc : Nat.card (Multiplicative (ZMod (p ^ e))) = p ^ e := by simp
  have := hγ φ.ker inferInstance (hφ {1}) (by
    rw [Subgroup.index_ker]
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hq).1 (hc ▸ Subgroup.card_subgroup_dvd_card φ.range)
    exact ⟨k, hk⟩) fun V O δ _ hδ => by
    obtain ⟨ν, hν⟩ := (h3 E π hπ).2 ε hε V O hδ.1
    obtain ⟨t, ht⟩ := ClassGroupPTorsion.C.exists_isUnif_thm V
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) (pow_pos hq.pos e)
    have r0 : r ≠ 0 := by
      rintro rfl
      exact ht.1 (by simpa [NeZero.ne] using hr.symm)
    obtain ⟨m, -, hm⟩ := (((hε e).1.map_of_injective (algebraMap (Qb p) M).injective).map_of_injective
      (algebraMap M (AlgebraicClosure M)).injective).eq_pow_of_pow_eq_one (ξ := δ r / r) (by
        rw [div_pow, ← map_pow, hr, δ.commutes, ← hr, div_self (pow_ne_zero _ r0)])
    have := (inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε V hε).2.2 O ν δ t e m r _ φ hν hδ ht hc.dvd hφ hr
      (by rw [hm, div_mul_cancel₀ _ r0])
    rw [MonoidHom.mem_ker, this, MonoidHom.comp_apply, wt_gen hp hl h hε hν, map_one, one_pow]
  exact (congrArg Multiplicative.toAdd this).trans (map_zero _).symm

theorem wt_core (hp : p ≠ 2) (hl : Continuous l) (h : wtEig p M B j l) : l = 1 := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  obtain ⟨S, E, _, _, _, _, _, _, π, G, s, H, ρ1, ρ, -, hπ, -, ha, hs, hB, hj, -, hW, -⟩ := sa_main p hp M ∅ B ⊤ isOpen_univ
  obtain ⟨q, hq, hqπ⟩ := as_lift π l hπ.1 hπ.2.1 hl fun γ e => eq_one_of_wtEig_of_inG hp hl h S γ ((hπ.2.2 γ).1 e)
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  by_contra hn
  have := hW ⊤ H (j + 2 : ℕ) (fun u => (rankOneBaseCp p).ι (q u).toAdd) isOpen_univ (isOpen_and_action_of_curveSurfaceGroup_act p ha).1 le_rfl (fun e => hn <| MonoidHom.ext fun γ => by
      have e1 : (SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq ((q (π γ)).toAdd : ℚ_[p]) = 0 := congrFun e ⟨π γ, trivial⟩
      rw [hqπ] at e1
      simpa using e1)
    ⟨⟨(rankOneBaseCp p).ι_cont.comp (continuous_toAdd.comp (hq.comp continuous_subtype_val)), fun u v => by simp⟩, fun τ _ u _ => by
      let σ : G := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
      obtain ⟨γ, hγ⟩ := hπ.2.1 u
      obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) γ
      have e := h σ (s σ) (hs.1 σ) (hB σ) γ γ' hγ'
      rw [← hqπ, ← hqπ, hj σ _ _ hγ', ha.2.2.2 τ σ rfl, hγ] at e
      simp only [e, zpow_natCast, Units.val_pow_eq_pow_val, map_mul]
      exact congrArg _ (LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) τ.1 _).symm⟩
  omega
end ProPGrothendieck.MarkedLine
