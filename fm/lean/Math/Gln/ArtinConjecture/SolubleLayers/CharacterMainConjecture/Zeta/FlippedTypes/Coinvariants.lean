import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Dense
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.UnitEigenvectors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.InvariantForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs

namespace ArtinSoluble.C.Zeta.Flip
open PadicHodge Rec Mix
variable {p : ℕ} [Fact p.Prime]

theorem Leg.vec_succ (L : Leg p) (z χ k j) : L.vec z χ k (1 + j) = χ.on L.A.art L.U.π • L.G.act L.U.π (L.vec z χ k j) := by
  rw [vec, vec, map_smul, Proj.act_act L.U.ne (zpow_ne_zero _ L.U.ne), zpow_one_add₀ L.U.ne, map_mul, smul_smul]

theorem Leg.exists_proj (L : Leg p) (z : P.Roots p) {ω η : Rec.Char p L.𝒢} (hω : ∀ g, ω.toC g ∈ CompletedUnramifiedIntegers p L.K)
    (hη : L.Crit (ω * η) ((Set.range (Rec.emb L.K ∘ L.s)).indicator 1)) :
    ∃ (s : L.𝒢 →ₜ* L.𝒢) (P : L.𝒢 → M p (Fin L.m) →L[ℂ_[p]] M p (Fin L.m)), (∀ g, s (s g) = s g) ∧ s (L.A.art (.mk0 L.U.π L.U.ne)) = 1 ∧
      (∀ g α, ‖P g α‖ ≤ ‖α‖) ∧ (∀ g, M.IsOver (CompletedUnramifiedIntegers p L.K) (P g)) ∧ (∀ α, Continuous (P · α)) ∧
      (∀ g α, P g (L.G.act L.U.π α) = L.G.act L.U.π (P g α)) ∧
      (∀ (χ : Rec.Char p L.𝒢) k, L.Crit (ω * χ) k → ∀ j g, P g (L.vec z (ω * χ) k j) = χ.toC (s g) • L.vec z (ω * χ) k j) ∧
      Dense (Submodule.span ℂ_[p] {α | ∃ (θ : Rec.Char p L.𝒢) (j : ℤ), IsLocallyConstant θ.toC ∧ ∀ θ' : Rec.Char p L.𝒢,
        (∀ g, θ'.toC (s g) = θ.toC (s g)) → ∃ c : ℂ_[p], ∀ g,
          P g α = P g (c • L.vec z (ω * (η * θ')) ((Set.range (Rec.emb L.K ∘ L.s)).indicator 1) j)} : Set (M p (Fin L.m))) := by
  have e : ∀ χ k j, L.vec z χ k j = (χ.on L.A.art (L.U.π ^ j) * ∏ τ, (k τ - 1).toNat.factorial * L.G.per z L.v τ ^ k τ) •
      Proj.raw L.G L.U (Rec.emb L.K ∘ L.s) L.v L.A.art χ k j := fun χ k j => by rw [vec, Cover.bracket, map_smul, smul_smul, Proj.raw]
  by_cases! h : ∃ τ ∈ Set.range (Rec.emb L.K ∘ L.s), L.G.per z L.v τ = 0
  · obtain ⟨τ, m, h⟩ := h
    refine ⟨1, fun _ => 0, fun _ => rfl, rfl, by simp, fun _ _ _ => (CompletedUnramifiedIntegers p L.K).zero_mem, fun _ => continuous_const, by simp, fun χ k c j g => ?_,
      fun α => subset_closure (Submodule.subset_span ⟨1, 0, .of_constant _ (by simp), fun _ _ => ⟨0, fun _ => rfl⟩⟩)⟩
    rw [e, Finset.prod_eq_zero (Finset.mem_univ τ) (by rw [h, zero_zpow _ (one_pos.trans_le ((c.2 τ).2 m)).ne', mul_zero])]
    ext; simp
  have ok := fun χ k (c : L.Crit χ k) => L.base.fractionHypotheses_smooth c.1 fun i => (c.2 _).2 ⟨i, rfl⟩
  obtain ⟨Δ, ρ, r⟩ := Proj.exists_rho L.A L.U
  obtain ⟨s, P, h1, h2, h3, h4, h5, h6, h7, d⟩ := Proj.exists_leg L.U r hω (ok _ _ hη) L.dense
  refine ⟨s, P, h1, h2, h3, h4, h5, h6, fun χ k c j g => by rw [e, map_smul, h7 _ _ (ok _ _ c), smul_smul, smul_smul, mul_comm],
    d.mono (Submodule.span_mono ?_)⟩
  rintro α ⟨θ, j, l, k⟩
  refine ⟨θ, j, l, fun θ' q => ?_⟩
  obtain ⟨c, k⟩ := k θ' q
  rw [e, ← mul_assoc ω]
  generalize hb : (_ * _ : ℂ_[p]) = b
  refine ⟨c / b, ?_⟩
  rwa [smul_smul, div_mul_cancel₀]
  refine hb ▸ mul_ne_zero ((map_ne_zero _).2 (zpow_ne_zero _ L.U.ne))
    (Finset.prod_ne_zero_iff.2 fun τ _ => mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) ?_)
  by_cases m : τ ∈ Set.range (Rec.emb L.K ∘ L.s)
  · exact zpow_ne_zero _ (h τ m)
  · rw [Set.indicator_of_notMem m, zpow_zero]; exact one_ne_zero

variable {W 𝒞 ι : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  [CommGroup 𝒞] [TopologicalSpace 𝒞] [IsFiniteZpModule p 𝒞] [Fintype ι] [DecidableEq ι]

def IsEv (χ : Rec.Char p 𝒞) (f : Iwasawa W 𝒞 →ₐ[W] 𝕌 p) : Prop := ∀ g, f (Iwasawa.of W g) = Mix.emb (χ g : Qp p)

set_option maxHeartbeats 800000 in
theorem exists_measure (z : P.Roots p) (L : ι → Leg p) (hW : ∀ i, ∀ c ∈ CompletedUnramifiedIntegers p (L i).K, ∃ b, algebraMap W (𝕌 p) b = algebraMap ℂ_[p] _ c)
    (inc : ∀ i, (L i).𝒢 →ₜ* 𝒞) (ret : ∀ i, C(𝒞, (L i).𝒢)) (r1 : ∀ i a x, ret i (inc i a * x) = a * ret i x)
    (r0 : ∀ i j a x, i ≠ j → ret i (inc j a * x) = ret i x)
    (ω : ∀ i, Rec.Char p (L i).𝒢) (hω : ∀ i, ω i = 1 ∨ ω i = (L i).A.eps) (μ : (∀ i, Rec.Pole p (Fin (L i).m)) → Iwasawa W 𝒞)
    (η : Rec.Char p 𝒞) (hη : ∀ i, (L i).Crit (ω i * η.comp (inc i)) ((Set.range (Rec.emb (L i).K ∘ (L i).s)).indicator 1))
    (inv : ∀ χ f, IsOfFinOrder (χ / η) → IsEv χ f → ∃ x, ∀ j : ι → ℤ, x = pair (f ∘ μ) fun i =>
      (L i).vec z (ω i * χ.comp (inc i)) ((Set.range (Rec.emb (L i).K ∘ (L i).s)).indicator 1) (j i)) :
    ∃ ν : (∀ i, Rec.Pole p (Fin (L i).m)) → Iwasawa W 𝒞,
      (∀ α : ∀ i, Rec.Char p (L i).𝒢 → M p (Fin (L i).m), (∀ i, IsFam (CompletedUnramifiedIntegers p (L i).K) (α i)) →
        ∃ θ : Iwasawa W 𝒞, ∀ χ f, IsEv χ f → f θ = pair (f ∘ ν) fun i => α i (ω i * χ.comp (inc i))) ∧
      ∀ χ f, IsEv χ f → ∃ E : MultilinearMap ℂ_[p] (fun i => M p (Fin (L i).m)) (𝕌 p), ⇑E = pair (f ∘ ν) ∧
        (∀ α i, α i ∈ (L i).G.cob (L i).U (Rec.Char.on (ω i * χ.comp (inc i)) (L i).A.art (L i).U.π) → E α = 0) ∧
        ∀ k : ∀ i, Emb p (L i).K → ℤ, (∀ i, (L i).Crit (ω i * χ.comp (inc i)) (k i)) →
          E (fun i => (L i).vec z (ω i * χ.comp (inc i)) (k i) 0) = pair (f ∘ μ) fun i => (L i).vec z (ω i * χ.comp (inc i)) (k i) 0 := by
  replace hω : ∀ i g, (ω i).toC g ∈ CompletedUnramifiedIntegers p (L i).K := fun i g => by
    obtain e | e := hω i <;> rw [e]
    exacts [by rw [IwasawaFamilies.toC_one]; exact one_mem _, (L i).A.eps_mem g]
  choose s P idem sπ le ov ct comm fix d using fun i => (L i).exists_proj z (hω i) (hη i)
  obtain ⟨r, h⟩ : ∃ r, Proj.IsSlice inc ret s r := ⟨⟨fun x => (∏ i, inc i (s i (ret i x)))⁻¹ * x, by fun_prop⟩, r1, r0, idem, fun _ => rfl⟩
  choose c hc cle null using fun i => Proj.exists_coeffs (fun x => P i (ret i x)) (fun _ => le i _) fun α => (ct i α).comp (ret i).continuous
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : C(𝒞, ℂ_[p]) →L[ℂ_[p]] ContinuousMultilinearMap ℂ_[p] (fun i => M p (Fin (L i).m)) (𝕌 p),
      ∀ φ α, Λ φ α = ∑' a, Proj.int (μ a) (φ.comp r * ∏ i, c i (a i) (α i)) := by
    obtain ⟨Λ, e⟩ := Proj.exists_form (𝕜 := ℂ_[p]) (A := C(𝒞, ℂ_[p])) (U := 𝕌 p) (N := fun i => M p (Fin (L i).m))
      (fun a => (Proj.int (μ a)).toLinearMap) (fun a => Proj.norm_int _) c cle null
    exact ⟨Λ.comp (ContinuousMap.compCLM ℂ_[p] ℂ_[p] r), fun φ α => (e (φ.comp r) α).tsum_eq.symm⟩
  have : ∀ a : ∀ i, Rec.Pole p (Fin (L i).m), ∃ θ : Iwasawa W 𝒞, ∀ φ, Proj.int θ φ = Λ φ fun i => .single (a i) := fun a => by
    refine (Proj.exists_meas ((ContinuousMultilinearMap.apply ℂ_[p] _ (𝕌 p) fun i => M.single (a i)).comp Λ) fun φ m => ?_).imp
      fun _ => DFunLike.congr_fun
    rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply, hΛ]
    refine tsum_mem Proj.isClosed_coefficientRing_image fun b => Proj.int_mem _ fun x => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.prod_apply, map_mul, map_prod]
    exact mul_mem (m _) (prod_mem fun i _ => by rw [hc]; exact hW i _ (ov i _ _ _))
  choose ν hν using this
  have sum : ∀ χ f, IsEv χ f → ∀ α : ∀ i, M p (Fin (L i).m), HasSum (fun a => (∏ i, α i (a i)) • f (ν a)) (Λ (Proj.fn χ) α) :=
    fun χ f e α => (Proj.hasSum_multi (Λ (Proj.fn χ)) fun i => M.hasSum_single (α i)).congr_fun fun a => by
      rw [ContinuousMultilinearMap.map_smul_univ, Proj.ev_eq e, hν]
  have val : ∀ χ f, IsEv χ f → ∀ k : ∀ i, Emb p (L i).K → ℤ, (∀ i, (L i).Crit (ω i * χ.comp (inc i)) (k i)) → ∀ j : ι → ℤ,
      Λ (Proj.fn χ) (fun i => (L i).vec z (ω i * χ.comp (inc i)) (k i) (j i)) =
        pair (f ∘ μ) fun i => (L i).vec z (ω i * χ.comp (inc i)) (k i) (j i) := fun χ f e k cr j => by
    refine (hΛ _ _).trans (tsum_congr fun a => ?_)
    rw [Function.comp_apply, Proj.ev_eq e, ← map_smul]
    refine congrArg _ (ContinuousMap.ext fun x => ?_)
    simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply, hc, fun i => fix i _ _ (cr i), ZeroAtInftyContinuousMap.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ContinuousMap.comp_apply, Proj.fn_apply, Proj.char_toC_comp]
    rw [← mul_assoc, ← map_prod, ← map_mul, h.eq, inv_mul_cancel_comm, mul_comm]
  refine ⟨ν, fun α fam => ?_, fun χ f e => ⟨(Λ (Proj.fn χ)).toMultilinearMap, funext fun α => (sum χ f e α).tsum_eq.symm, ?_,
    fun k cr => val χ f e k cr fun _ => 0⟩⟩
  · have S := Pi.hasSum.2 fun χ => sum χ _ (Proj.ev_of χ) fun i => α i (ω i * χ.comp (inc i))
    obtain ⟨θ, k⟩ : (fun χ : Rec.Char p 𝒞 => Λ (Proj.fn χ) fun i => α i (ω i * χ.comp (inc i))) ∈ Proj.iwasawaWittFunctionRing p W 𝒞 := by
      rw [← S.tsum_eq]
      refine tsum_mem Proj.isClosed_iwasawaFunctions fun a => ?_
      refine (congrArg (· ∈ Proj.iwasawaWittFunctionRing p W 𝒞) (funext fun χ => ?_)).mp ((Proj.iwasawaWittFunctionRing p W 𝒞).mul_mem
        (prod_mem (t := .univ) fun i _ => Proj.comp_mem_iwasawaFunctions (hW i) (inc i) (hω i) (fam i (a i))) ⟨ν a, rfl⟩)
      rw [Algebra.smul_def, map_prod, Pi.mul_apply, Finset.prod_apply]; rfl
    exact ⟨θ, fun χ f e => (Proj.ev_eq e θ).trans ((Proj.ev_eq (Proj.ev_of χ) θ).symm.trans
      ((congrFun k χ).trans (sum χ f e _).tsum_eq.symm))⟩
  rintro α i ⟨β, hβ⟩
  obtain ⟨S, hS⟩ : ∃ S : ∀ l, M p (Fin (L l).m) →L[ℂ_[p]] M p (Fin (L l).m),
      ∀ l α, S l α = if l = i then (ω l).on (L l).A.art (L l).U.π • (L l).G.act (L l).U.π α else α :=
    ⟨fun l => if l = i then (ω l).on (L l).A.art (L l).U.π • (L l).G.act (L l).U.π else 1, fun l α => by dsimp only; split_ifs <;> rfl⟩
  have up : ∀ (χ : Rec.Char p 𝒞) (α : ∀ i, M p (Fin (L i).m)),
      χ.toC (inc i ((L i).A.art (.mk0 _ (L i).U.ne))) • Λ (Proj.fn χ) (fun l => S l (α l)) = Λ (Proj.fn χ)
        (Function.update α i (Rec.Char.on (ω i * χ.comp (inc i)) (L i).A.art (L i).U.π • (L i).G.act (L i).U.π (α i))) := fun χ α => by
    have on := fun χ : Rec.Char p (L i).𝒢 => Proj.on_val (art := (L i).A.art) χ (.mk0 _ (L i).U.ne)
    rw [Units.val_mk0] at on
    rw [(Function.eq_update_iff (f := α) (g := fun l => S l (α l))).2 ⟨(hS i _).trans (if_pos rfl), fun l n => (hS l _).trans (if_neg n)⟩,
      ContinuousMultilinearMap.map_update_smul, ContinuousMultilinearMap.map_update_smul, smul_smul, on, on, IwasawaFamilies.toC_mul,
      Proj.char_toC_comp, mul_comm]
  have key := h.invariant (N := fun i => M p (Fin (L i).m)) (R := fun i α β => ∀ g, P i g α = P i g β) d Λ
    (fun φ ψ α e => by rw [hΛ, hΛ, show φ.comp r = ψ.comp r from ContinuousMap.ext e])
    (fun φ α β e => by
      have : ∀ i a, c i a (α i) = c i a (β i) := fun i a => ContinuousMap.ext fun x => by rw [hc, hc, e]
      simp only [hΛ, this]) η S (fun l α β e g => by rw [hS, hS]; split_ifs <;> simp only [map_smul, comm, e g]) (sπ i)
    (fun θ fin j => by
      have cm : ∀ i, η.comp (inc i) * θ.comp (inc i) = (η * θ).comp (inc i) := fun _ => rfl
      obtain ⟨x, hx⟩ := inv (η * θ) (Proj.ev W (η * θ)) (by rwa [mul_div_cancel_left]) (Proj.ev_of (η * θ))
      have v := fun j => (val (η * θ) (Proj.ev W (η * θ)) (Proj.ev_of (η * θ))
          (fun i => (Set.range (Rec.emb (L i).K ∘ (L i).s)).indicator 1) (fun i => by
        rw [← cm, ← mul_assoc]
        exact ⟨Proj.hasWeights_mul_of_weight_zero (hη i).1 ((L i).A.hasIntegerWeights_of_finite (Proj.fin_comp fin _)), (hη i).2⟩) j).trans (hx j).symm
      rw [up]
      simp only [cm]
      rw [← Leg.vec_succ, v, ← v (Function.update j i (1 + j i))]
      exact congrArg _ (Function.update_eq_iff.2 ⟨by rw [Function.update_self], fun l n => by rw [Function.update_of_ne n]⟩))
    χ (Function.update α i β)
  rw [up, Function.update_idem, Function.update_self, ← sub_eq_zero, ← ContinuousMultilinearMap.map_update_sub] at key
  rw [← Function.update_eq_self i α, ← hβ]; exact key

end ArtinSoluble.C.Zeta.Flip
