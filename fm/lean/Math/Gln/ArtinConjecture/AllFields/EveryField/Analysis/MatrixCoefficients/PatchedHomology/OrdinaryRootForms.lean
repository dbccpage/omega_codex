import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.UnramifiedTwist
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Continuation
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.TrivialZeros
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Blk (recip)

theorem sum_rev (N : ℕ) : ∑ i : Fin N, i.rev.1 = N.choose 2 :=
  (Equiv.sum_comp Fin.revPerm Fin.val).trans (by rw [Fin.sum_univ_eq_sum_range fun i => i, Finset.sum_range_id, Nat.choose_two_right])

theorem reg_nat {A : Type} [CommRing A] [IsAddTorsionFree A] {q : ℕ} (h : q ≠ 0) : IsRegular (q : A) :=
  (Commute.isRegular_iff (.all _)).2 fun a b e => nsmul_right_injective h (by simpa only [nsmul_eq_mul] using e)

section
variable {A : Type} [CommRing A] {n : ℕ} (𝒱 : Weight (n + 1)) (q : ℕ) (o : Bool) (a : Fin (n + 1) → Aˣ)

def roots (i : Fin (n + 1)) : A := q ^ (𝒱.hw i + i.rev) * a i

def unit (i : Fin (n + 1)) : Aˣ := cond o (a i.rev) (a i)⁻¹

theorem prod_unit : ∏ i, unit o a i = cond o (∏ i, a i) (∏ i, a i)⁻¹ := by
  cases o; exacts [Finset.prod_inv_distrib _, Equiv.prod_comp Fin.revPerm a]

theorem prod_roots (π : Equiv.Perm (Fin (n + 1))) (s : Finset _) : ∏ i ∈ s, (roots 𝒱 q a ∘ π) i = q ^ (∑ i ∈ s, (𝒱.hw (π i) + (π i).rev)) * (∏ i ∈ s, a (π i) : Aˣ) := by
  simp only [Function.comp_apply, roots, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Units.coe_prod]

theorem sum_exp (π : Equiv.Perm (Fin (n + 1))) : ∑ i, (𝒱.hw (π i) + (π i).rev) = ∑ i, 𝒱.hw i + (n + 1).choose 2 := by
  rw [Equiv.sum_comp π fun i => 𝒱.hw i + i.rev, Finset.sum_add_distrib, sum_rev]
end

variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {A B C : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B]
  [CommRing A] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C] {F : Model 𝔈 K} {P : Par (n + 1)} {ρ : GL (Fin (n + 1)) K → B} {𝒯 : Torus K} {Θ : MC.𝔸 A 𝒯.G} {x : BanachAlgebraPoint p A C}
  {ϖ : Kˣ} {q e : ℕ} {w : Blk.weil K} {a : Fin (n + 1) → Aˣ} {π : Equiv.Perm (Fin (n + 1))} {δ : Fin (n + 1) → K.fixingSubgroup → A}

variable (P ϖ a δ) in
def IsCrys : Prop := ∀ i (w : Blk.weil K) (e : ℕ), ‖(recip w).val‖ = ‖ϖ.val‖ ^ e → δ i (Blk.weilToGalois w) = (cyc A w ^ P.twistedWeights i * unit P.o a i ^ e : Aˣ)

theorem IsCrys.det (cr : IsCrys P ϖ a δ) (hp : ‖(p : K)‖ = ‖ϖ.val‖ ^ e) (w : Blk.weil K) (h : (recip w).val = p) : ((∏ i, unit P.o a i) ^ e : Aˣ) = ∏ i, δ i (Blk.weilToGalois w) := by
  simp only [cr _ w e (h ▸ hp), cyc_p h, one_zpow, one_mul, ← Finset.prod_pow, Units.coe_prod]

variable (K) in
theorem exists_p : ∃ w : Blk.weil K, (recip w).val = p := (Blk.recip_surjective (.mk0 (p : K) (NeZero.ne _))).imp fun _ => congrArg Units.val

variable (P ρ) in
def InRange (m : Emb p K → ℤ) : Prop := if P.o ∧ n ≠ 0 then ∀ σ ∈ cmType K !P.s, m σ + P.twistedWeights 0 ≤ 0 else
  algebraMap (NormalClosureIntegers K)[X] B .X = 0 ∧ Sing P ρ (m · + ((∑ i, P.𝒱.hw i : ℕ) - P.k))

variable [IsAddTorsionFree A] [Algebra (NormalClosureIntegers K)[X] A] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] A] [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers K)[X] A (𝕆 A)]
  {Z : (𝒯.G → ArtinSoluble.C.Rec.Pole p (F.Idx (n + 1)) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 A}

variable (F P ρ 𝒯 Θ ϖ q a) in
def Shows (i : Fin (n + 1)) : Prop := ∃ π : Equiv.Perm (Fin (n + 1)), π (cond P.o (.last n) 0) = cond P.o i.rev i ∧
  HasForm F P ρ 𝒯 (P.hiIn A) (Rooted ϖ q (roots P.𝒱 q a ∘ π)) Θ

variable (sub : P.IsSub ρ) (un : IsUnif ϖ q)
include sub un

theorem HasEigs.centre (h : HasEigs F P ρ 𝒯 (Rooted ϖ q (roots P.𝒱 q a ∘ π)) Z) (hw : ‖(recip w).val‖ = ‖ϖ.val‖ ^ (e + 1)) (or : (recip w).val = p ∨ algebraMap (NormalClosureIntegers K)[X] B .X = 0) :
    Eig F P ρ 𝒯.S Z (P.ctr ρ (recip w)) 1 (algebraMap A _ (cyc A w ^ (cond P.o (-1) 1 * (∑ i, P.𝒱.hw i : ℕ) - (n + 1 : ℕ) * P.k) * (∏ i, unit P.o a i) ^ (e + 1) : Aˣ)) := by
  have le := hw.trans_le (pow_le_one₀ (norm_nonneg _) ((un.lt _).2 le_rfl).le)
  have pr : ∏ σ, integralEmbedding σ (recip w).val = q ^ (e + 1) * algebraMap (Z2 p) (NormalClosureIntegers K) (cycPow 1 (recip w).val) :=
    Subtype.ext (by rw [SubmonoidClass.coe_finset_prod]; simp only [coe_integralEmbedding _ le]; exact prod_recip un hw)
  have r := Rooted.cen (q := q) (z := roots P.𝒱 q a ∘ π) _ e hw
  rw [prod_roots, sum_exp, Equiv.prod_comp π a] at r
  have ce := rho_centre sub le or
  rw [prod_unit]
  generalize ∑ i, P.𝒱.hw i = s at *
  generalize ∏ i, a i = b at *
  have rq := reg_nat (A := A) (q_ne un)
  have := h.ctr _ le _ ce ((q ^ (n + 1).choose 2) ^ (e + 1)) ((q ^ (e + 1) * cyc A w) ^ s) ((cyc A w ^ s)⁻¹ * b ^ (e + 1)) ?_
    (by rw [Nat.cast_pow, Nat.cast_pow]; exact ((rq.pow _).pow _).mul (((rq.pow _).mul (Units.isRegular _)).pow _)) ?_
  · rw [cycPow_cyc, ← Units.val_mul] at this
    refine (congrArg (fun c : Aˣ => Eig F P ρ 𝒯.S Z (P.ctr ρ (recip w)) 1 (algebraMap A _ c)) ?_).mp this
    generalize ((n + 1 : ℕ) : ℤ) * P.k = l
    cases P.o <;> simp only [cond_true, cond_false, mul_inv, inv_inv, inv_pow] <;> group
  · rw [IsScalarTower.algebraMap_apply _ A, pr, ← zpow_one (cyc A w), ← cycPow_cyc, IsScalarTower.algebraMap_apply (Z2 p) (NormalClosureIntegers K)[X] A]
    simp only [map_pow, map_mul, map_natCast, Polynomial.algebraMap_apply]
  · refine (congrArg _ ?_).mp r
    rw [mul_pow _ (cyc A w).val, ← Units.val_pow_eq_pow_val, Units.val_mul, mul_assoc, mul_assoc, Units.mul_inv_cancel_left]; push_cast; ring

variable (nil : IsNilpotent (algebraMap (NormalClosureIntegers K)[X] A .X)) (pt : IsPointWithWeightVariable K x.ι)
include nil pt

theorem Shows.cont {i} (h : Shows F P ρ 𝒯 Θ ϖ q a i) (hp : ‖(p : K)‖ = ‖ϖ.val‖ ^ (e + 1)) : ∃ f, 𝒯.Continues F P.s (bound P.twistedWeights) (P.hiIn A) ((∏ i, unit P.o a i) ^ (e + 1)) Θ x f ∧
    ∀ χ m, Hits x ϖ χ m (P.twistedWeights i) (unit P.o a i) → (∀ σ ∈ cmType K P.s, P.big ≤ m σ) → InRange P ρ m → f χ = 0 := by
  obtain ⟨π, hπ, ε, Z, bd, eig⟩ := h
  obtain ⟨w, hw⟩ := exists_p K
  have c := eig.centre sub un (hw ▸ hp) (.inl hw)
  rw [cyc_p hw, one_zpow, one_mul] at c
  refine ⟨_, continues sub nil pt big_le ε bd hw c, fun χ m hit big rg => ?_⟩
  rcases subsingleton_or_nontrivial x.A with _ | _
  · exact Subsingleton.elim ..
  have : IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] (𝕆 A) := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K)[X] A, ← IsScalarTower.algebraMap_apply (Z2 p) _ A]; rfl
  have U (j l) := eig.hk _ (stepDiagonal_mem_monoid ((un.lt _).2 le_rfl).le) _ _ (.U j l)
  unfold InRange at rg
  split_ifs at rg with o
  · replace U := U n n.le_succ
    rw [o.1] at hπ hit
    rw [show Finset.univ.filter (fun i : Fin (n + 1) => n ≤ i.1) = {.last n} by ext; simp only [Finset.mem_filter_univ, Finset.mem_singleton]; exact Fin.last_le_iff,
      Finset.prod_singleton, Function.comp_apply, show π (.last n) = i.rev from hπ, Nat.add_sub_cancel_left] at U
    exact hit.zero un sub pt o.1 o.2 (by simp only [Par.twistedWeights, o.1, cond_true, Fin.rev_rev]; omega) U big rg
  obtain ⟨Φ, rfl⟩ := Blk.recip_surjective ϖ
  replace c := eig.centre (e := 0) sub un (pow_one _).symm (.inr rg.1)
  rw [pow_one] at c
  replace U := U 1 (by omega)
  rcases eq_or_ne n 0 with rfl | n0
  · obtain rfl := Fin.fin_one_eq_zero i
    have z : P.𝒱.hw 0 = 0 := hw_last_eq_zero P.𝒱
    exact hit.zero_one un sub pt rfl rg.1 rfl (by simp [Par.twistedWeights, z]) (by simpa using U) (by simpa [z] using c) rg.2
  replace o : P.o = false := by simpa [n0] using o
  rw [o] at hπ hit c
  obtain rfl : π 0 = i := hπ
  rw [show Finset.univ.filter (fun i : Fin (n + 1) => 1 ≤ i.1) = Finset.univ.erase 0 by ext; simp [Nat.one_le_iff_ne_zero], prod_roots] at U
  rw [prod_unit, cond_false, cond_false, one_mul, ← Equiv.prod_comp π a, ← Finset.prod_erase_mul _ _ (Finset.mem_univ 0), mul_inv] at c
  refine hit.zero' un sub pt o rg.1 rfl ?_ U c rg.2
  have := sum_exp P.𝒱 π
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0), Nat.choose_succ_succ, Nat.choose_one_right, Fin.val_rev] at this
  simp only [Par.twistedWeights, o, cond_false, Nat.add_sub_cancel, Nat.reduceSucc] at this ⊢; omega

omit nil pt in
theorem Shows.twist {i η} (h : Shows F P ρ 𝒯 Θ ϖ q a i) (tw : IsTw (𝒯 := 𝒯) (A := A) η) : Shows F P ρ 𝒯 (MC.tw (p := p) η Θ) ϖ q (a · * cond P.o (η (𝒯.S.π ϖ)) (η (𝒯.S.π ϖ))⁻¹) i :=
  h.imp fun π h => ⟨h.1, by simpa only [Function.comp_def, roots, Units.val_mul, mul_assoc] using tw.hasForm sub un h.2⟩

theorem Shows.final {i₀} (h : Shows F P ρ 𝒯 Θ ϖ q a i₀) (cr : IsCrys P ϖ a δ) {ω : Aˣ} (hω : ∀ w : Blk.weil K, (recip w).val = p → ω = ∏ i, δ i (Blk.weilToGalois w))
    {η : 𝒯.G →* Aˣ} (tw : IsTw η) {z : Kˣ} (hz : z.val = p) : ∃ f, 𝒯.Continues F P.s (bound P.twistedWeights) (P.hiIn A) (ω * η (𝒯.S.π z) ^ (n + 1)) (MC.tw (p := p) η Θ) x f ∧
      ∀ i, Shows F P ρ 𝒯 Θ ϖ q a i → ∀ (χ : Chars 𝒯.G C) m, (∀ σ ∈ cmType K P.s, bound P.twistedWeights ≤ m σ) → InRange P ρ m →
        (∀ w, (χ (𝒯.S.π (recip w)) : C) • x.baseRingHom₂ (η (𝒯.S.π (recip w)) * δ i (Blk.weilToGalois w)) = algebraMap ℂ_[p] _ (Blk.mono (m · + P.twistedWeights i) (recip w))) → f χ = 0 := by
  obtain ⟨e, hp⟩ := norm_p un
  obtain ⟨w, rfl⟩ := Blk.recip_surjective z
  obtain rfl := Units.ext ((hω w hz).trans (cr.det hp w hz).symm)
  have u (c : Aˣ) (i) : unit P.o (a · * cond P.o c c⁻¹) i = unit P.o a i * c := by cases P.o <;> simp only [unit, cond_true, cond_false, mul_inv, inv_inv]
  have k (i) (h : Shows F P ρ 𝒯 Θ ϖ q a i) := (h.twist sub un tw).cont sub un nil pt hp
  simp only [u, Finset.prod_mul_distrib, Fin.prod_const, mul_pow] at k
  rw [tw.pow (hz ▸ hp : ‖(recip w).val‖ = ‖ϖ.val‖ ^ (e + 1)), pow_right_comm]
  refine (k _ h).imp fun f c => ⟨c.1, fun i h χ m big rg eq => ?_⟩
  rcases subsingleton_or_nontrivial x.A with _ | _
  · exact Subsingleton.elim ..
  have hit : Hits x ϖ χ m (P.twistedWeights i) (unit P.o a i * η (𝒯.S.π ϖ)) := fun w e h => by
    rw [← eq, cr i w e h, tw.pow h, ← Units.val_mul, mul_pow, mul_comm (η _ ^ e), mul_assoc]
  obtain ⟨f', c', z⟩ := k i h
  exact (c.1.unique c' (mem_dom (hit.lifts un) big)).trans (z χ m hit (fun σ h => big_le.trans (big σ h)) rg)

end ArtinAllFields.EF.An.Find
