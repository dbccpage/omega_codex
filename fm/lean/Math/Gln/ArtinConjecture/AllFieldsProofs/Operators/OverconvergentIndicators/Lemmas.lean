import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.FiniteOrderDeterminantChar
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem natCast_p_mem (O : Type) [CommRing O] [IsLocalRing O] [PComplete p O] : (p : O) ∈ maximalIdeal O := by
  have : IsAdicComplete (Ideal.span {(p : O)}) O := ArtinSoluble.PComplete.out
  have h := IsAdicComplete.le_jacobson_bot (Ideal.span {(p : O)}) (Ideal.subset_span rfl)
  rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h

theorem eq_one_of_pow (O : Type) [CommRing O] [IsLocalRing O] [PComplete p O] {x : O} {m : ℕ} (hm : ¬ p ∣ m)
    (hx : x ^ m = 1) (h1 : x - 1 ∈ maximalIdeal O) : x = 1 := by
  have hu : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
    by_contra hn
    have hmem : (∑ i ∈ Finset.range m, x ^ i) ∈ maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hn
    have hr : residue O x = 1 := by
      rw [← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff]; exact h1
    have hs : residue O (∑ i ∈ Finset.range m, x ^ i) = 0 := (residue_eq_zero_iff _).2 hmem
    simp only [map_sum, map_pow, hr, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    have hp : (p : ResidueField O) = 0 := by
      rw [← map_natCast (residue O), residue_eq_zero_iff]; exact natCast_p_mem O
    have hcop : Nat.Coprime m p := Nat.Coprime.symm (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hm)
    have e := Nat.gcd_eq_gcd_ab m p
    rw [hcop.gcd_eq_one] at e
    have h2 := congrArg (Int.cast : ℤ → ResidueField O) e
    push_cast at h2
    rw [hs, hp] at h2
    simp at h2
  have h0 : (∑ i ∈ Finset.range m, x ^ i) * (x - 1) = 0 := by rw [geom_sum_mul, hx, sub_self]
  exact sub_eq_zero.1 (hu.mul_right_eq_zero.1 h0)

theorem exists_pow_ker {G O : Type} [CommGroup G] [CommRing O] [IsLocalRing O] [PComplete p O] (η : G →* Oˣ)
    (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O) (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) :
    ∃ k : ℕ, ∀ g, η (g ^ p ^ k) = 1 := by
  obtain ⟨n, hn, hη'⟩ := hfin
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p (Fact.out : p.Prime).one_lt.ne'
  refine ⟨e, fun g => Units.ext ?_⟩
  refine eq_one_of_pow (p := p) O hm ?_ (hη _)
  rw [← Units.val_pow_eq_pow_val, map_pow, ← pow_mul, hη' g, Units.val_one]

variable {K : PField p} {N : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}

theorem isLocallyConstant_char (S : Site K E) {O : Type} [CommRing O] [IsLocalRing O] [PComplete p O] (η : G →* Oˣ)
    (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O) (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) :
    IsLocallyConstant fun g : GL (Fin N) K => ((η (S.π g.det))⁻¹ : Oˣ).val := by
  obtain ⟨k, hk⟩ := exists_pow_ker (p := p) η hη hfin
  have hH := IsFiniteZpModule.isOpen_range_pow (p := p) G k
  have hc : Continuous fun g : GL (Fin N) K => S.π g.det := S.π.continuous.comp (by fun_prop)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have ht : Continuous fun g : GL (Fin N) K => S.π g.det * (S.π x.det)⁻¹ := hc.mul continuous_const
  have h1 : S.π x.det * (S.π x.det)⁻¹ ∈ (((powMonoidHom (p ^ k) : G →* G).range : Subgroup G) : Set G) := by
    rw [mul_inv_cancel]; exact SetLike.mem_coe.2 (one_mem _)
  filter_upwards [ht.continuousAt.eventually_mem (hH.mem_nhds h1)] with y hy
  obtain ⟨h, hh⟩ := MonoidHom.mem_range.1 (SetLike.mem_coe.1 hy)
  rw [powMonoidHom_apply] at hh
  have e : S.π y.det = h ^ p ^ k * S.π x.det := mul_inv_eq_iff_eq_mul.1 hh.symm
  rw [e, map_mul, hk, one_mul]

theorem isSch_ite {X W : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup W] {U : Set X} (hU : IsTest .univ U)
    {φ : X → W} (hφ : IsLocallyConstant φ) : ArtinAllFields.Cx.Lc.IsSch .univ fun x => if x ∈ U then φ x else 0 := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro hU.compact fun x hx => if_neg hx, Set.subset_univ _⟩
  by_cases hx : x ∈ U
  · filter_upwards [hU.isOpen.mem_nhds hx, hφ.eventually_eq x] with y hy h
    rw [if_pos hy, if_pos hx, h]
  · filter_upwards [hU.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [if_neg hy, if_neg hx]

variable {𝔈 : Curve p} [Fact (7 ≤ p)] [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) [NeZero N]
  (S : Site K E) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  [PComplete p O] [Algebra (Z2 p) O]

theorem isOver_meas (α : Pole p (F.Idx N)) (U : Set (GL (Fin N) K)) : (meas F s S O α U).IsOver := by
  obtain ⟨c, hc⟩ := (isMeas F s N S O).null U
  obtain ⟨m, hm⟩ := hc.bdd
  exact ⟨c, m, hm α⟩

theorem isOver_mu_schwartz {f : GL (Fin N) K → O} (hf : ArtinAllFields.Cx.Lc.IsSch .univ f) (α : Pole p (F.Idx N)) :
    (mu F s S O (fun g => algebraMap O (E.𝔸 O) (f g)) α).IsOver := by
  have d := (isMeas F s N S O).dist α
  refine LocalMeasure.isSchwartz_induction₂ hf (P := fun f => (mu F s S O (fun g => algebraMap O (E.𝔸 O) (f g)) α).IsOver) ?_ ?_
  · intro f g hf hg h k
    have cf : IsCont (E.𝕀 O) fun x => algebraMap O (E.𝔸 O) (f x) := .of_isSchwartz (hf.comp _ (map_zero _))
    have cg : IsCont (E.𝕀 O) fun x => algebraMap O (E.𝔸 O) (g x) := .of_isSchwartz (hg.comp _ (map_zero _))
    unfold mu at h k ⊢
    simp only [map_add]
    rw [adic_add d cf cg]
    exact h.add k
  · intro U w t
    have e : (fun y => algebraMap O (E.𝔸 O) (if y ∈ U then w else 0)) = fun y => if y ∈ U then algebraMap O (E.𝔸 O) w else 0 :=
      funext fun y => by split_ifs <;> simp
    unfold mu
    rw [e, adic_ite d t]
    refine (isOver_meas F s S O α U).mul ?_
    rw [IsScalarTower.algebraMap_apply O (ArtinSoluble.Iwasawa O G) (E.𝔸 O)]
    exact Bdry.isOver_algebraMap _

end ArtinAllFieldsProofs.FiniteOrderDeterminantChar
