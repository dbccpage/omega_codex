import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.An.BlockExistence
open _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function
open ArtinSoluble.Z.K (padicEmb Induces)
open ArtinSoluble.Z.K.Ad (val padicEmb_spec existsUnique_induces)
variable {p N : ℕ} [P : Fact p.Prime] {K L R : Type} [Field K] [NumberField K] [NormedField L] [CommRing R] [Algebra ℤ_[p] R]
  {π : Af K →+* L} {v : Pl K} {x : (Af K)ˣ}

structure IsCompletionAt (π : Af K →+* L) (v : Pl K) : Prop where
  cont : Continuous π
  onto : Surjective π
  ker : ∀ x, π x = 0 ↔ ev v x = 0

namespace IsCompletionAt
theorem of_equiv (E : v.adicCompletion K ≃+* L) (c : Continuous E) : IsCompletionAt (E.toRingHom.comp (ev v)) v :=
  ⟨c.comp (ArtinSoluble.Z.K.Ad.continuous_ev v), E.surjective.comp fun a =>
    ⟨RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v a, Pi.single_eq_same (M := fun w : Pl K => w.adicCompletion K) v a⟩, fun _ => map_eq_zero E⟩

variable (h : IsCompletionAt π v)
include h

theorem part (x : (Af K)ˣ) : π (part {v} x).val = π x.val := by rw [← sub_eq_zero, ← map_sub, h.ker]; simp [ev_part]

variable [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

theorem exists_emb (ι : ℂ →+* ℂ_[p]) (τ : L →ₐ[ℚ_[p]] ℂ_[p]) : ∃ σ, Induces ι σ v ∧ ∀ x, padicEmb ι σ x = τ (π x) := by
  obtain ⟨σ, E⟩ := ((Fintype.bijective_iff_injective_and_card (ι.comp (α := K))).2 ⟨fun _ _ => (RingHom.cancel_left ι.injective).1, by
    simp only [NumberField.Embeddings.card]⟩).2 (τ.toRingHom.comp (π.comp (algebraMap K _)))
  obtain ⟨w, i, -⟩ := existsUnique_induces ι σ
  obtain ⟨e, -, a, -, b⟩ := padicEmb_spec i
  have key (x) : padicEmb ι σ x = τ (π x) := ArtinSoluble.Z.K.Ad.denseRange_algebraMap.induction_on x
    (isClosed_eq (ArtinSoluble.Z.K.Ad.continuous_padicEmb ι σ) (τ.toLinearMap.continuous_of_finiteDimensional.comp h.cont)) fun x => (b _).trans ((a x).trans congr($E x))
  have this (x) : ev w x = 0 ↔ ev v x = 0 := by rw [← h.ker, ← map_eq_zero τ, ← key, b, map_eq_zero e]; rfl
  obtain rfl : w = v := by simpa [ArtinSoluble.Z.K.Ad.ev_idem] using this (idem {v})
  exact ⟨σ, i, key⟩

variable (p) in
include p in
theorem le_iff (x y) : ‖π x‖ ≤ ‖π y‖ ↔ val v x ≤ val v y := by
  obtain ⟨⟨ι⟩, ⟨τ⟩⟩ := And.intro (EpsilonCharacter.nonempty_emb p) (ArtinSoluble.C.Rec.LF.nonempty_emb p L)
  obtain ⟨σ, i, k⟩ := h.exists_emb ι τ
  obtain ⟨e, -, -, le, b⟩ := padicEmb_spec i
  simp only [← ArtinSoluble.C.Rec.norm_emb τ, ← k, b, le]; rfl

theorem of_induces {ι : ℂ →+* ℂ_[p]} {σ} (i : Induces ι σ v) : ∃ τ : L →ₐ[ℚ_[p]] ℂ_[p], ∀ x, padicEmb ι σ x = τ (π x) := by
  obtain ⟨e, -, -, le, b⟩ := padicEmb_spec i
  obtain ⟨f, E⟩ : ∃ f : L →+* ℂ_[p], ∀ x, f (π x) = e (ev v x) :=
    ⟨_, π.liftOfRightInverse_comp_apply _ (rightInverse_surjInv h.onto) ⟨e.comp (ev v), fun x m => (map_eq_zero e).2 ((h.ker x).1 m)⟩⟩
  have mono : ∀ a b, ‖a‖ ≤ ‖b‖ → ‖f a‖ ≤ ‖f b‖ := h.onto.forall₂.2 fun x y k => by rw [E, E, le]; exact (h.le_iff p x y).1 k
  have c : Continuous f := continuous_of_continuousAt_zero f <| Metric.continuousAt_iff.2 fun ε pos => by
    obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one pos (ArtinSoluble.C.Rec.LF.norm_p_lt p ℂ_[p])
    simp only [map_zero, dist_zero_right]
    exact ⟨_, norm_pos_iff.2 (pow_ne_zero n (ArtinSoluble.C.Rec.LF.p_ne p L)), fun a k => (mono _ _ k.le).trans_lt (by rwa [map_pow, map_natCast, norm_pow])⟩
  exact ⟨⟨f, fun r => (Padic.denseRange_ratCast p).induction_on r (isClosed_eq (c.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    fun a => by rw [map_ratCast, map_ratCast]; exact map_ratCast f a⟩, fun x => (b x).trans (E x).symm⟩

theorem norm_eq_algebraNorm_of_part_eq (hx : Cx.part {v} x = x) : EpsilonCharacter.nm p x.val = Algebra.norm ℚ_[p] (π x.val) := by
  obtain ⟨ι⟩ := EpsilonCharacter.nonempty_emb p
  choose σ i k using h.exists_emb ι
  have ex (s : K →+* ℂ) := (existsUnique_induces ι s).exists.imp fun _ i => And.intro i (padicEmb_spec i)
  choose w ind e _ a _ b using ex
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [EpsilonCharacter.algebraMap_nm_eq_prod_padicEmb ι, Algebra.norm_eq_prod_embeddings ℚ_[p] ℂ_[p]]
  refine (Fintype.prod_of_injective σ (fun _ _ e => AlgHom.ext (h.onto.forall.2 fun x => by rw [← k, e, k])) _ _ (fun s n => ?_) fun τ => (k τ _).symm).symm
  rw [b, ← hx]
  refine (congrArg _ ((ev_part {v} (w s) x).trans (if_neg fun (E : _ = v) => n ?_))).trans (map_one _)
  refine (h.of_induces (E ▸ ind s)).imp fun τ t => RingHom.ext fun y => ι.injective ?_
  have this (s) : padicEmb ι s (algebraMap K (Af K) y) = ι (s y) := (b s _).trans (a s y)
  rw [← this, ← this, k, t]

theorem eps_eq (X : Side p K) (hx : Cx.part {v} x = x) : ((eps p .univ ℤ_[p] x : ℤ_[p]) : ℚ_[p]) =
    Algebra.norm ℚ_[p] (π x.val) * (Ideal.absNorm v.asIdeal : ℚ_[p]) ^ WithZero.log (val v x.val) := by
  have := X.totallyComplex
  rw [EpsilonCharacter.eps_eq, part_univ, h.norm_eq_algebraNorm_of_part_eq hx, EpsilonCharacter.cast_absv_eq_finprod_absNorm_zpow, finprod_eq_single _ v fun w n => by rw [← hx, valuation_part]; simp [n]]

variable (p) in
theorem wild : v ∈ wild p K := by
  obtain ⟨⟨ι⟩, ⟨τ⟩⟩ := And.intro (EpsilonCharacter.nonempty_emb p) (ArtinSoluble.C.Rec.LF.nonempty_emb p L)
  exact (ArtinSoluble.Z.K.Ad.exists_induces ι v).1 ((h.exists_emb ι τ).imp fun _ => And.left)

theorem eps_eq' (X : Side p K) (hx : Cx.part {v} x = x) (k : ℤ) :
    Algebra.norm ℚ_[p] (π x.val ^ k) / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] (π x.val ^ k)).valuation = ((eps p .univ ℤ_[p] x ^ k).val : ℚ_[p]) := by
  have E := h.eps_eq X (x := x ^ k) (by rw [map_zpow, hx])
  obtain ⟨f, e⟩ := EpsilonCharacter.absNorm_wild (h.wild p)
  rw [show π (x ^ k).val = π x.val ^ k from map_zpow (π.toMonoidHom.comp (Units.coeHom _)) x k, map_zpow, e, Nat.cast_pow, ← zpow_natCast, ← zpow_mul] at E
  generalize Algebra.norm ℚ_[p] (π x.val ^ k) = a, eps p .univ ℤ_[p] x ^ k = u, f * WithZero.log (val v (x ^ k).val) = m at E ⊢
  have n : ‖a * (p : ℚ_[p]) ^ m‖ = 1 := E ▸ PadicInt.norm_units u
  have a0 : a ≠ 0 := by rintro rfl; simp at n
  rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation a0, ← zpow_add₀ (mod_cast P.out.ne_zero),
    zpow_eq_one_iff_right₀ p.cast_nonneg (mod_cast P.out.ne_one)] at n
  rw [E, show a.valuation = -m by omega]; simp

variable (p) {ϖ : L} (lt : ∀ x : L, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ‖)
include lt p

theorem norm_unif : ‖π (unif v).val‖ = ‖ϖ‖ := by
  have one (x) : ‖π x‖ < 1 ↔ val v x < WithZero.exp 0 := by simpa using (h.le_iff p 1 x).not
  have u : val v (unif v).val = WithZero.exp (-1) := (valuation_unif _ _).trans (if_pos rfl)
  obtain ⟨y, rfl⟩ := h.onto ϖ
  refine le_antisymm (by rw [← lt, one, u, WithZero.exp_lt_exp]; omega) ?_
  have := (one y).1 ((lt _).2 le_rfl)
  rw [h.le_iff p, u]
  by_cases z : val v y = 0
  · simp [z]
  rw [← WithZero.exp_log z] at this ⊢
  rw [WithZero.exp_lt_exp] at this; rw [WithZero.exp_le_exp]; omega

theorem val_eq {n : ℤ} (e : ‖π x.val‖ = ‖ϖ‖ ^ n) : val v (x / unif v ^ n).val = 1 := by
  let f := π.toMonoidHom.comp (Units.coeHom _)
  have : ‖f (x / unif v ^ n)‖ = ‖π 1‖ := by
    rw [map_div, map_zpow, norm_div, norm_zpow, show ‖f (unif v)‖ = _ from h.norm_unif p lt, ← e, map_one, norm_one]
    exact div_self (norm_ne_zero_iff.2 (x.isUnit.map π).ne_zero)
  exact (le_antisymm ((h.le_iff p _ _).1 this.le) ((h.le_iff p _ _).1 this.ge)).trans (map_one _)

theorem card_eq (X : Side p K) {q : ℕ} (e : q * ‖ϖ‖ ^ Module.finrank ℚ_[p] L = 1) : q = Ideal.absNorm v.asIdeal := by
  obtain ⟨f, k⟩ := EpsilonCharacter.absNorm_wild (h.wild p)
  have := (PadicInt.norm_units _).symm.trans congr(‖$(h.eps_eq X (x := unif v) (by simp only [unif, part_part, Set.inter_self]))‖)
  rw [norm_mul, ← norm_algebraMap' ℂ_[p] (Algebra.norm _ _), Algebra.norm_eq_prod_embeddings ℚ_[p] ℂ_[p], norm_prod, valuation_unif, if_pos rfl, k, mul_comm] at this
  refine Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e) (e.trans (this.trans ?_)))
  simp [ArtinSoluble.C.Rec.norm_emb, h.norm_unif p lt, k]
end IsCompletionAt

theorem map_normUnitPart {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] [ArtinSoluble.PComplete p R] (j : NormalClosureIntegers L →+* R) {z : L} {a : ℤ_[p]}
    (h : Algebra.norm ℚ_[p] z / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z).valuation = a) : j (normUnitPart z) = algebraMap _ R a := by
  let f : ℤ_[p] →+* NormalClosureIntegers L := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).codRestrict _
    fun z => WeightCharacter.mem_OK_iff.2 ⟨IntermediateField.algebraMap_mem _ _, (norm_algebraMap' (PadicAlgCl p) (z : ℚ_[p])).trans_le z.2⟩
  rw [normUnitPart, h, padicIntHom_unique (algebraMap _ R), ← padicIntHom_unique (j.comp f)]
  exact congrArg j (leftInverse_invFun Subtype.val_injective (f a))

theorem part_range {ι : Type} [Fintype ι] (f : ι ↪ Pl K) (x : (Af K)ˣ) : part (.range f) x = ∏ u, part {f u} x := idele_ext fun w => by
  simp only [map_prod, evalUnits_part, Set.mem_singleton_iff]
  by_cases h : w ∈ Set.range f
  · obtain ⟨u, rfl⟩ := h; simp
  · rw [if_neg h, Finset.prod_eq_one fun u _ => if_neg fun e => h ⟨u, e.symm⟩]

theorem eps_single (T : Set (Pl K)) (x : (Af K)ˣ) : eps p T R (part {v} x) = if v ∈ T then eps p .univ R (part {v} x) else 1 := by
  split_ifs with h
  · simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_singleton_of_mem h, Set.univ_inter]
  · simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_singleton_of_notMem h, part_empty, map_one]

theorem wt_single (X : Side p K) (𝒱 : ArtinSoluble.L.Loc.Weight N) {s : Bool} (hP : v ∈ X.P ↔ s = true) (δ : (Af K)ˣ →* Rˣ) (i : Fin N) (t : (Af K)ˣ) :
    (δ * eps p X.P R ^ i.1 * eps p X.Pᶜ R ^ i.rev.1)⁻¹ (part {v} t) = eps p .univ R (part {v} (mix X.P (t⁻¹, t))) ^ (cond s 𝒱.shift 𝒱.low + 𝒱.hw i) *
      (δ ^ cond s (1 : ℤ) (-1) * eps p .univ R ^ (-𝒱.wt i) : (Af K)ˣ →* Rˣ) (part {v} (mix X.P (t⁻¹, t))) := by
  have : part {v} (mix X.P (t⁻¹, t)) = if v ∈ X.P then (part {v} t)⁻¹ else part {v} t := idele_ext fun w => by
    obtain rfl | n := eq_or_ne w v <;> split_ifs with h <;> simp [*, -hP]
  rw [this]
  simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.zpow_apply, eps_single X.P, eps_single X.Pᶜ, Set.mem_compl_iff, hP]
  have e : cond s 𝒱.shift 𝒱.low + 𝒱.hw i + -𝒱.wt i = cond s (i.1 : ℤ) (-(i.rev.1 : ℤ)) := by
    have := 𝒱.highestWeightEq i
    cases s <;> simp only [cond_true, cond_false, ArtinSoluble.L.Loc.Weight.shift, Fin.val_rev] <;> omega
  rw [mul_left_comm, ← zpow_add, e]
  cases s <;> simp [mul_comm, -Fin.val_rev]

variable (V : Places p K)

theorem isCpl (u) : IsCompletionAt (V.π u) (V.pl u) := ⟨V.cont u, V.onto u, V.ker u⟩
theorem q_eq (X : Side p K) (u) : V.q u = Ideal.absNorm (V.pl u).asIdeal := (isCpl V u).card_eq p (V.unif u).lt X (V.unif u).card

theorem isOrd_of [ArtinSoluble.PComplete p R] (X : Side p K) (𝒱 : ArtinSoluble.L.Loc.Weight N) (hP : ∀ u, V.pl u ∈ X.P ↔ V.s u = true) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R)
    (δ : Fin N → (Af K)ˣ →* Rˣ) (z : V.ι → Fin N → Rˣ) (h : ∀ u i x, part {V.pl u} x = x →
      let a := δ i x ^ cond (V.s u) (1 : ℤ) (-1) * eps p .univ R x ^ (-𝒱.wt i)
      (val (V.pl u) x.val = 1 → a = 1) ∧ (val (V.pl u) x.val = WithZero.exp (-1) → a = z u i)) :
    V.IsOrd 𝒱 (fun u => cond (V.s u) 𝒱.shift 𝒱.low) j X δ z⁻¹ := by
  intro b t tri n hn
  rw [Finset.prod_comm, Side.wt, MonoidHom.finsetProd_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, part_range, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  have c := isCpl V u
  have idem (x : (Af K)ˣ) : part {V.pl u} (part {V.pl u} x) = part {V.pl u} x := by rw [part_part, Set.inter_self]
  have E : V.loc u b i i = V.π u (part {V.pl u} (mix X.P ((t i)⁻¹, t i))).val := (congrArg (V.π u) (((BorelIwasawa.isTri_iff X).1 tri).2 i)).trans (c.part _).symm
  have hx := idem (mix X.P ((t i)⁻¹, t i))
  rw [wt_single X 𝒱 (hP u)]
  generalize part {V.pl u} (mix X.P ((t i)⁻¹, t i)) = x at E hx
  set χ := δ i ^ cond (V.s u) (1 : ℤ) (-1) * eps p .univ R ^ (-𝒱.wt i)
  have A : χ (unif (V.pl u)) = z u i := (h u i (unif _) (idem _)).2 ((valuation_unif _ _).trans (if_pos rfl))
  have B : χ (x / unif (V.pl u) ^ n u i) = 1 := (h u i _ (by rw [map_div, map_zpow, hx, unif, idem])).1 (c.val_eq p (V.unif u).lt ((congrArg _ E.symm).trans (hn u i)))
  rw [map_div, map_zpow, A, div_eq_one] at B
  rw [B, E, map_normUnitPart _ (c.eps_eq' X hx _), Pi.inv_apply, Pi.inv_apply, inv_zpow', neg_neg, Units.val_mul]
  exact congrArg (·.val * _) (map_zpow (Units.map (algebraMap ℤ_[p] R).toMonoidHom) (eps p .univ ℤ_[p] x) _).symm

end ArtinAllFields.EF.An.BlockExistence
