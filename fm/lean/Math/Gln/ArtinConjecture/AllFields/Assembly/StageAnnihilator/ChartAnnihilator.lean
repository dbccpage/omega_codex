import Gln.ArtinConjecture.AllFields.Assembly.StageAnnihilator.SchwartzChart
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Topology Function
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.StageAnnihilator
open InductionDescent₂
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {Λ : Type} [CommRing Λ]
variable {J : Type} [Fintype J] {S₀ : Finset (Pl K)} {A₀ U : ∀ v : Pl K, Subgroup (Fv K v)ˣ} {χ χ₀ : Chars K N Λ} {w : J ↪ Pl K}
namespace SchwartzModule₂
variable {B V Δ : Type} [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V] [IsScalarTower Λ B V] (X : SchwartzModule₂ S A χ B V)
  (H : Deep S A S₀ A₀ χ χ₀ w) [Group Δ] {δ : Δ →* B} (hδ : ∀ v : V, (∀ x, δ x • v = v) ↔ X.Iwahori w v)
include H hδ

theorem tens₁ : IsTens (fac N w) (fun j => Loc.integ Λ (Loc.units (Fv K (w j)))) ((fac N w).other (Graph S₀ A₀ χ₀))
    (X.ι ∘ₗ (eqOn V δ 1).subtype.restrictScalars Λ) :=
  (X.tens H).1.invariants H.deep (X.tens H).2 Subtype.val_injective fun v => Iff.trans (by simp [ChartAux.mem_one]) (hδ v)

theorem tensor_map_hecke_smul (L) {T : MvPolynomial (Pl K × Fin N) Λ} (hT : ∀ x ∈ T.vars, x.1 ∉ Set.range w) (v) :
    (X.tens₁ H hδ).map H.tens₀ L (X.hk T • v) = act T ((X.tens₁ H hδ).map H.tens₀ L v) := by
  replace hT : T ∈ Algebra.adjoin Λ (MvPolynomial.X '' {x : Pl K × Fin N | x.1 ∉ Set.range w}) := MvPolynomial.mem_supported.2 hT
  induction hT using Algebra.adjoin_induction generalizing v with
  | algebraMap c => rw [X.hk.commutes, algebraMap_smul, LinearMap.map_smul]; exact (act_C _ c).symm
  | add p q _ _ hp hq => rw [map_add, add_smul, LinearMap.map_add, act_add, hp, hq]
  | mul p q _ _ hp hq => rw [map_mul, mul_smul, act_mul, hp, hq]
  | mem _ h =>
    obtain ⟨x, n, rfl⟩ := h
    by_cases m : x.1 ∈ S₀
    · rw [show X.hk (.X x) • v = 0 from Subtype.ext (X.hecke_X_smul_eq_zero_of_mem (H.sub m) _), LinearMap.map_zero]
      exact Subtype.ext ((act_X (c := χ₀.on S₀ A₀) (M := Λ) _ x).trans (if_pos m)).symm
    · exact (X.tens₁ H hδ).map_away H.tens₀ L (T := X.hk (.X x) • .id) (T' := ((χ₀.on S₀ A₀).op Λ (.X x)).hom.toLinearMap) (cosets x.1 x.2)
        (fun a => localToAdelicGL x.1 a.out) (fun _ => cmp_away n _) (fun v => X.hecke_X_smul_eq_sum_of_notMem (mt (H.mem_iff n).1 m) v.1)
        (fun f g => (congrFun ((act_X f x).trans (if_neg m)) g).trans (hecke_eq_sum _ _ _ _)) v

variable [Finite Λ] (two : IsUnit (2 : Λ))
  {T : MvPolynomial (Pl K × Fin N) Λ} (hT : ∀ x ∈ T.vars, x.1 ∉ Set.range w)
include two hT

set_option maxHeartbeats 600000 in
theorem exists_symm [Fintype Δ] (hig : Higman Λ V δ) : ∃ s : Symm (J → Equiv.Perm (Fin N)) X.ρ δ ((χ₀.on S₀ A₀).rep Λ),
    (∀ σ T, s.actB σ (X.hk T) = X.hk T) ∧ (∀ σ x, s.actB σ (X.τ x) = X.τ (permute (extend w σ 1) x)) ∧
    CategoryTheory.CategoryStruct.comp (eqEnd Λ X.ρ δ 1 (X.hk T)) s.down = CategoryTheory.CategoryStruct.comp s.down ((χ₀.on S₀ A₀).op Λ T) := by
  have this (σ) : ∃ a : B →ₐ[Λ] B, (∀ T, a (X.hk T) = X.hk T) ∧ ∀ x, a (X.τ x) = X.τ (permute (extend w σ 1) x) := by
    obtain ⟨a, p, q⟩ := X.ring.lift X.hk.toRingHom (X.τ.comp (permute (extend w σ 1)))
    exact ⟨⟨a, fun r => by rw [← X.hk.commutes]; exact p _⟩, p, q⟩
  choose a a1 a2 using this
  have f := (X.tens H).1.down_facts H.deep two (X.tens₁ H hδ) H.tens₀
  have c := X.tensor_map_hecke_smul H hδ (fun j => Loc.down Λ (Loc.units (Fv K (w j)))) hT
  have r γ := (X.tens₁ H hδ).down_left H.tens₀ (T := eqRep Λ X.ρ δ 1 γ) (T' := (χ₀.on S₀ A₀).rho Λ γ) (rationalToAdelicGL₅ K N γ)
    (fun v => X.ρ_apply γ v.1) fun _ _ => rfl
  generalize (X.tens₁ H hδ).map H.tens₀ (fun j => Loc.down Λ (Loc.units (Fv K (w j)))) = d at f c r
  obtain ⟨sur, ker, u, sp, ud⟩ := f
  refine ⟨⟨X.weyl H, a, fun σ => X.ring.ind _ (fun _ _ p q v => ?_) fun T x v => ?_, X.weyl_ρ H, X.flat, hig,
    Rep.ofHom ⟨d, fun γ => LinearMap.ext (r γ)⟩, sur, fun v hv => ker v hv _ fun σ x => Submodule.subset_span ⟨σ, x, x.2, rfl⟩, u, sp, ud⟩,
    a1, a2, Rep.hom_ext (DFunLike.ext _ _ c)⟩
  · simp only [map_add, add_smul, p, q]
  · simp only [map_mul, mul_smul, a1, a2, weyl_hecke_smul, weyl_τ]

omit hδ
omit H two hT in
theorem eta_sub {I : Ideal Λ} (ϖ) {e : ∀ v, (U v).map (QuotientGroup.mk' (A v)) →* Polynomial Λ}
    (he : ∀ v u, e v u - 1 ∈ I.map Polynomial.C) (x) : X.eta ϖ e x - 1 ∈ I.map (algebraMap Λ B) := by
  refine Ideal.Quotient.eq.1 ((map_prod _ _ _).trans (Finset.prod_eq_one fun a _ => Ideal.Quotient.eq.2 ?_))
  have : I.map Polynomial.C ≤ (I.map (algebraMap Λ B)).comap (Polynomial.aeval (X.τ (frob A ϖ a))) :=
    Ideal.map_le_iff_le_comap.2 fun r hr => by simpa using Ideal.mem_map_of_mem (algebraMap Λ B) hr
  simpa using this (he a.1 (x a))

set_option maxHeartbeats 600000 in
theorem exists_null [IsLocalRing Λ] [Fintype (DiamondGroup₄ N S A U)] (hU : ∀ v, U v = if v ∈ S₀ then ⊥ else Loc.units (Fv K v))
    (hA : ∀ v ∈ S, IsOpen (A v : Set (Fv K v)ˣ)) {I : Ideal Λ} (hI : I ≠ ⊤) (ϖ) {e : ∀ v, (U v).map (QuotientGroup.mk' (A v)) →* Polynomial Λ}
    (he : ∀ v u, e v u - 1 ∈ I.map Polynomial.C) {k g : ℕ} (small : Small I _ ((χ₀.on S₀ A₀).op Λ T) k g) :
    ∃ f, Distinguished I g f ∧ Null (eqEnd Λ X.ρ (X.τ.comp (incl N S A U)) (X.eta ϖ e)
      ((∏ j, disc fun i => X.τ (frob A ϖ (⟨w j, H.mem j⟩, i))) * Polynomial.aeval (X.hk T) f)) k := by
  obtain ⟨θ, hθ⟩ := exists_frame (N := N) hA
  obtain ⟨gr, G, -⟩ := X.graded hθ
  obtain ⟨s, s1, s2, comm⟩ := X.exists_symm H (δ := X.τ.comp (incl N S A U)) (X.fixed_iff H hU) two hT (G.higman incl_injective)
  obtain ⟨n, a, b, ab⟩ := Loc.exists_disc_expansion (Fin N)
  let Z j := MvPolynomial.aeval (R := ℤ) fun i => X.τ (frob A ϖ (⟨w j, H.mem j⟩, i))
  refine s.exists_null hI (X.eta_sub ϖ he) (fun σ x => ⟨fun a => x (a.1, (extend w σ 1 a.1.1).symm a.2), s2 σ _, ?_⟩) (s1 · T) comm small
    (L := J → Fin n) (a := fun l => ∏ j, Z j (a (l j))) (b := fun l => ∏ j, Z j (b (l j))) fun σ => ?_
  · simp only [eta, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, ← Polynomial.aeval_algHom_apply, s2, permute_frob, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => (Fintype.prod_equiv (extend w σ 1 v.1).symm _ _ fun i => ?_).symm
    simp only [Equiv.apply_symm_apply]
  · have this (j f) : s.actB σ (Z j f) = Z j (MvPolynomial.rename (σ j) f) := by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add _ _ p q => simp only [map_add, p, q]
      | mul_X f i p => simp only [map_mul, p]; simp [Z, s2, permute_frob, w.injective.extend_apply]
    trans ∏ j, Z j (∑ l, a l * MvPolynomial.rename (σ j) (b l))
    · simp only [map_prod, this, map_sum, map_mul, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
    split_ifs with h
    · simp only [ab]; simp [h, Z, disc]
    · obtain ⟨j, h⟩ : ∃ j, σ j ≠ 1 := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ab, if_neg h, map_zero])
end SchwartzModule₂
end ArtinAllFields.Top.StageAnnihilator
