import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.CechComplexes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.FittingDecomposition
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.AffineNullstellensatz
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.ZetaPolynomials
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.AlgClass
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' F F' G : (J → ℂ) → ℂ} {X X' : Set (J → ℂ)}

theorem aff_lat (h : IsAff L X) : IsLat L := h.choose_spec.1.lat

theorem exists_quot (h : IsLat L) (h' : IsLat L') (le : L' ≤ L) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (q : L →+ Q), Function.Surjective q ∧ ∀ a, q a = 0 → a.1 ∈ L' := by
  have := h.discrete; have := h'.discrete
  have : IsZLattice ℝ L := ⟨h.span⟩; have : IsZLattice ℝ L' := ⟨h'.span⟩
  have := Submodule.finiteQuotientOfFreeOfRankEq (L'.comap L.subtype) (by
    rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq, ZLattice.rank ℝ L, ZLattice.rank ℝ L'])
  exact ⟨_, _, .ofFinite _, (L'.comap L.subtype).mkQ.toAddMonoidHom, Submodule.mkQ_surjective _, by simp⟩

theorem tors_eq (h : IsLat L) (h' : IsLat L') (le : L' ≤ L) : tors L' = tors L := by
  obtain ⟨Q, _, _, q, -, ker⟩ := exists_quot h h' le
  refine (tors_mono le).antisymm fun x ⟨m, hm, e⟩ => ⟨Fintype.card Q * m, by positivity, ?_⟩
  rw [mul_smul]; exact ker (Fintype.card Q • ⟨_, e⟩) (by rw [map_nsmul, card_nsmul_eq_zero])

variable (L) in
abbrev Lev : Type := {L' : Submodule ℤ (J → ℂ) // L' ≤ L ∧ tors L' = tors L}

instance : Nonempty (Lev L) := ⟨L, le_rfl, rfl⟩
instance : IsCodirectedOrder (Lev L) :=
  ⟨fun a b => ⟨⟨a.1 ⊓ b.1, inf_le_left.trans a.2.1, by simp [tors_inf, a.2.2, b.2.2]⟩, inf_le_left (a := a.1), inf_le_right (a := a.1)⟩⟩

theorem Lev.lat (A : Lev L) (h : IsLat L) : IsLat A.1 := by simpa [A.2.1] using h.inf A.2.2.symm
theorem Lev.aff (A : Lev L) (h : IsAff L X) : IsAff A.1 X := h.mono (A.lat (aff_lat h)) A.2.1

theorem Lev.eventually_le (e : tors L' = tors L) : ∀ᶠ A : Lev L in atBot, A.1 ≤ L' :=
  eventually_atBot.2 ⟨⟨L ⊓ L', inf_le_left, by simp [tors_inf, e]⟩, fun _ h _ hx => (h hx).2⟩

theorem Lev.exists_finset (A : Lev L) (h : IsLat L) (s : Finset (J → ℂ)) :
    ∃ s' : Finset (J → ℂ), (s = ∅ → s' = ∅) ∧ ∀ z, (∃ x ∈ s', z - x ∈ A.1) ↔ ∃ x ∈ s, z - x ∈ L := by
  obtain ⟨Q, _, _, q, sur, ker⟩ := exists_quot h (A.lat h) A.2.1
  choose o ho using sur
  refine ⟨.image₂ (fun x g => x + o g) s .univ, by simp +contextual, fun z => ⟨fun ⟨_, h, e⟩ => ?_, fun ⟨x, h, e⟩ => ?_⟩⟩
  · obtain ⟨x, hx, g, -, rfl⟩ := Finset.mem_image₂.1 h
    exact ⟨x, hx, by simpa [← sub_sub] using add_mem (A.2.1 e) (o g).2⟩
  · refine ⟨_, Finset.mem_image₂_of_mem h (Finset.mem_univ (q ⟨_, e⟩)), ?_⟩
    rw [← sub_sub]; exact ker (⟨_, e⟩ - o (q ⟨_, e⟩)) (by rw [map_sub, ho, sub_self])

section
variable (L X)

def towerRegularFunctions : Submodule ℂ ((J → ℂ) → ℂ) where
  carrier := {G | G = 0 ∨ ∀ᶠ A : Lev L in atBot, IsReg A.1 X G}
  zero_mem' := .inl rfl
  add_mem' := by
    rintro F G (rfl | a) b; · rwa [zero_add]
    rcases b with rfl | b
    exacts [.inr (by rwa [add_zero]), .inr ((a.and b).mono fun _ h => h.1.add h.2)]
  smul_mem' c _ h := h.imp (by simp +contextual) (·.mono fun _ => .smul c)

def nat : Submodule ℂ ((J → ℂ) → ℂ) := (natAlg (tors L) X).toSubmodule

def IsUnivOrAffine : Prop := X = univ ∨ IsAff L X
end

theorem nat_anti : Antitone (nat L) := fun _ _ h _ m => natAlg_anti h m

theorem IsUnivOrAffine.stable (h : IsUnivOrAffine L X) : Stable L X := by
  rcases h with rfl | h; exacts [fun _ _ _ _ => trivial, fun z hz a ha => (h.add_mem_iff ha).2 hz]

theorem mem_treg_of_isReg (hL : IsLat L) (e : tors L' = tors L) (h : IsReg L' X G) : G ∈ towerRegularFunctions L X :=
  .inr ((Lev.eventually_le e).mono fun A => h.mono (A.lat hL))

theorem eventually_isReg_of_mem_treg (hX : IsAff L X) (h : G ∈ towerRegularFunctions L X) : ∀ᶠ A : Lev L in atBot, IsReg A.1 X G := by
  rcases h with rfl | h; exacts [.of_forall fun A => (A.aff hX).isReg_const 0, h]

theorem null_le_nat (hX : IsUnivOrAffine L X) : null X ≤ nat L X := fun F h => by
  rcases hX with rfl | hX
  · rw [show F = 0 from funext fun z => h z trivial]; exact zero_mem _
  · exact ((hX.isReg_const 0).congr fun z hz => (h z hz).symm).mem_natAlg rfl

theorem reg_translate (hX : IsAff L X) (A : Lev L) (h : IsReg A.1 X G) {a} (ha : a ∈ L) : IsReg A.1 X fun z => G (z + a) := by
  obtain ⟨H, pol, θ, hθ, rfl⟩ := id hX
  rw [(pol.mono (A.lat pol.lat) A.2.1).isReg_iff (theta_anti A.2.1 hθ)] at h ⊢
  obtain ⟨m, f, hf, e⟩ := h
  refine ⟨m, _, Th.shift_mem (a := a) (by rw [IsHermitian, conjTranspose_nsmul, pol.pos.1]) (fun b hb => ?_) hf, fun z hz => ?_⟩
  · obtain ⟨k, hk⟩ := pol.even a ha b (A.2.1 hb)
    exact ⟨m * (2 * k), by rw [herm_nsmul]; simp [hk]⟩
  · conv_rhs => rw [← Pi.pow_apply, ← (pow_mem_theta hθ m).2 a ha]
    rw [shift_apply, shift_apply, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    exact e _ ((hX.add_mem_iff ha).2 hz)

open MvPolynomial hiding X funext

def sh (c : J → ℂ) : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ := bind₁ fun j => C (c j) + .X j

theorem eval_sh (c v : J → ℂ) (P) : eval v (sh c P) = eval (c + v) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [sh]

theorem sh_neg (c : J → ℂ) (P) : sh (-c) (sh c P) = P := MvPolynomial.funext fun v => by simp [eval_sh]

theorem coeff_sh (c : J → ℂ) {P : MvPolynomial J ℂ} {m : J →₀ ℕ} (h : ∀ k : J →₀ ℕ, m.degree < k.degree → P.coeff k = 0) :
    (sh c P).coeff m = P.coeff m := by
  classical
  have key : ∀ (a : ℂ) (s : Multiset J) (m : J →₀ ℕ), s.toFinsupp.degree ≤ m.degree →
      (sh c (monomial s.toFinsupp a)).coeff m = (monomial s.toFinsupp a).coeff m := fun a s => by
    induction s using Multiset.induction_on with
    | empty => simp [sh]
    | cons j s ih =>
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, map_add, Finsupp.degree_single]
      generalize s.toFinsupp = k at *
      intro m hm
      rw [monomial_single_add, pow_one, map_mul, show sh c (.X j) = _ from bind₁_X_right _ _, add_mul, CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_C_mul,
        ih m (by omega), CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (by rintro rfl; omega), mul_zero, zero_add, CompatibilityTheory.MvPolynomial.coeff_X_mul', CompatibilityTheory.MvPolynomial.coeff_X_mul']
      split_ifs with hj; swap; rfl
      refine ih _ ?_
      have := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj))
      rw [map_add, Finsupp.degree_single] at this; omega
  rw [P.as_sum, map_sum, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective k
  exact key _ s m (not_lt.1 fun lt => CompatibilityTheory.MvPolynomial.mem_support_iff.1 hk (h _ lt))

theorem exists_lam (hL : IsLat L) : ∃ l : ((J → ℂ) → ℂ) →ₗ[ℂ] MvPolynomial J ℂ,
    ∀ (A : Lev L) (f : (J → ℂ) → ℂ) P, (∀ a ∈ A.1, f a = eval (star a) P) → l f = P := by
  let N := ⨆ A : Lev L, null (A.1 : Set (J → ℂ))
  have hN : ∀ f, f ∈ N ↔ ∃ A : Lev L, f ∈ null (A.1 : Set (J → ℂ)) := fun f =>
    Submodule.mem_iSup_of_directed (fun A : Lev L => null (A.1 : Set (J → ℂ))) (Antitone.directed_le fun _ _ h => null_anti h)
  let E : MvPolynomial J ℂ →ₗ[ℂ] (J → ℂ) → ℂ := .pi fun a => (aeval (star a)).toLinearMap
  obtain ⟨l, hl⟩ := (N.mkQ ∘ₗ E).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun P h => by
    obtain ⟨A, hA⟩ := (hN _).1 ((Submodule.Quotient.mk_eq_zero N).1 h)
    exact Fr.poly_zero (A.lat hL) 0 fun a ha => by simp only [Pi.zero_apply, zero_add]; exact hA a ha
  exact ⟨l ∘ₗ N.mkQ, fun A f P h => (congrArg l ((Submodule.Quotient.eq N (y := E P)).2
    ((hN _).2 ⟨A, fun a ha => sub_eq_zero.2 (h a ha)⟩))).trans (LinearMap.congr_fun hl P)⟩

def co (hL : IsLat L) (m : J →₀ ℕ) : ((J → ℂ) → ℂ) →ₗ[ℂ] (J → ℂ) → ℂ :=
  .pi fun z => lcoeff ℂ m ∘ₗ (exists_lam hL).choose ∘ₗ LinearMap.funLeft ℂ ℂ (z + ·)

theorem co_eq (hL : IsLat L) (A : Lev L) {z P} (h : ∀ a ∈ A.1, F (z + a) = eval (star a) P) (m) : co hL m F z = P.coeff m :=
  congrArg (coeff m) ((exists_lam hL).choose_spec A _ P h)

theorem co_null (hL : IsLat L) (hX : Stable L X) (m) (h : F ∈ null X) : co hL m F ∈ null X := fun z hz =>
  co_eq hL ⟨L, le_rfl, rfl⟩ (P := 0) (fun a ha => by simpa using h _ (hX z hz a ha)) m

theorem co_act (hL : IsLat L) (m) (μ : GA L) : co hL m (act ℂ μ F) = act ℂ μ (co hL m F) := by
  induction μ using GA.ind with
  | tr a =>
    rw [act_tr, act_tr]; ext z
    exact congrArg (fun f => coeff m ((exists_lam hL).choose f)) (funext fun b => congrArg F (add_right_comm z b a))
  | add a b x y => simp [x, y]
  | smul c a x => simp [x]

theorem eval_period (hX : IsAff L X) (A : Lev L) {ζ : J → (J → ℂ) → ℂ} (hζ : ∀ j, ∀ z ∈ X, ∀ l ∈ L, ζ j (z + l) = ζ j z + star (l j))
    {Q : (J → ℂ) → MvPolynomial J ℂ} (hQ : ∀ m, IsReg A.1 X fun z => (Q z).coeff m) {z} (hz : z ∈ X) (a) (ha : a ∈ A.1) :
    eval (ζ · (z + a)) (Q (z + a)) = eval (star a) (sh (ζ · z) (Q z)) := by
  rw [eval_sh, MvPolynomial.ext (Q (z + a)) (Q z) fun m => (hQ m).periodic ha hz ((hX.add_mem_iff (A.2.1 ha)).2 hz)]
  simp only [hζ _ z hz a (A.2.1 ha)]; rfl

theorem exists_poly (hX : IsAff L X) (h : F ∈ nat L X) : ∃ (A : Lev L) (P : (J → ℂ) → MvPolynomial J ℂ) (n : ℕ),
    (∀ z ∈ X, ∀ a ∈ A.1, F (z + a) = eval (star a) (P z)) ∧ (∀ z (m : J →₀ ℕ), n ≤ m.degree → (P z).coeff m = 0) ∧
    ∀ m : J →₀ ℕ, (∀ z ∈ X, ∀ k : J →₀ ℕ, m.degree < k.degree → (P z).coeff k = 0) → IsReg A.1 X fun z => (P z).coeff m := by
  obtain ⟨ζ, hζ, st⟩ := Fr.exists_zeta hX
  obtain ⟨A, le, e, P, eP, reg⟩ := st ⟨F, h⟩
  let ev (z) : natAlg (tors L) X →+* ℂ := (Pi.evalRingHom _ z).comp (natAlg (tors L) X).val.toRingHom
  have hF : ∀ z, F z = eval (fun j => (ζ j).1 z) (P.map (ev z)) := fun z =>
    (congrArg (ev z) eP).symm.trans (by rw [eval_map, eval₂_comp]; rfl)
  have hQ : ∀ m, IsReg A X fun z => (P.map (ev z)).coeff m := by simp only [CompatibilityTheory.MvPolynomial.coeff_map]; exact reg
  refine ⟨⟨A, le, e⟩, fun z => sh (fun j => (ζ j).1 z) (P.map (ev z)), P.totalDegree + 1, fun z hz a ha =>
    (hF _).trans (eval_period hX ⟨A, le, e⟩ hζ hQ hz a ha), fun z m hm => ?_, fun m hm => (hQ m).congr fun z hz => ?_⟩
  · have : ∀ k : J →₀ ℕ, m.degree ≤ k.degree → (P.map (ev z)).coeff k = 0 := fun k hk => by
      rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hm.trans hk), map_zero]
    exact (coeff_sh _ fun k hk => this k hk.le).trans (this m le_rfl)
  · simpa only [sh_neg] using coeff_sh (-fun j => (ζ j).1 z) (hm z hz)

theorem co_spec (hL : IsLat L) (hX : IsAff L X) (h : F ∈ nat L X) : (∀ z ∈ X, co hL 0 F z = F z) ∧
    (∀ᶠ n : ℕ in atTop, ∀ m : J →₀ ℕ, n ≤ m.degree → ∀ z ∈ X, co hL m F z = 0) ∧
    ∀ m : J →₀ ℕ, (∀ k : J →₀ ℕ, m.degree < k.degree → ∀ z ∈ X, co hL k F z = 0) → co hL m F ∈ towerRegularFunctions L X := by
  obtain ⟨A, P, n, h1, h2, h3⟩ := exists_poly hX h
  have e := fun z hz => co_eq hL A (h1 z hz)
  refine ⟨fun z hz => ?_, eventually_atTop.2 ⟨n, fun k hk m hm z hz => (e z hz m).trans (h2 z m (hk.trans hm))⟩, fun m hm =>
    mem_treg_of_isReg hL A.2.2 ((h3 m fun z hz k hk => (e z hz k).symm.trans (hm k hk z hz)).congr fun z hz => (e z hz m).symm)⟩
  simpa [e z hz, constantCoeff_eq] using (h1 z hz 0 (zero_mem _)).symm

variable [Nonempty J]

theorem has_zero (h : IsPol L H) (hθ : θ ∈ theta L H) : ¬ ∀ z, θ z ≠ 0 := fun e =>
  Variety.not_isAff_univ ⟨H, h, θ, hθ, by simp [e]⟩

theorem eq_zero_of_mem_treg_univ (h : G ∈ towerRegularFunctions L univ) : G = 0 := Or.resolve_right h fun h =>
  let ⟨_, _, h, _, m, _, _, e⟩ := h.exists; has_zero h m fun z => (e z trivial).1

theorem nat_univ (h : F ∈ nat L univ) : ∃ a, (fun _ => a) = F := by
  refine (Algebra.mem_bot (R := ℂ)).1 (Algebra.adjoin_le ?_ h)
  rintro G ⟨_, -, ⟨_, h, _, m, _, _, e⟩ | ⟨_, h, _, m, _, e⟩⟩ <;> exact (has_zero h m fun z => (e z trivial).1).elim

theorem act_mem_treg (hX : IsUnivOrAffine L X) (h : G ∈ towerRegularFunctions L X) (μ : GA L) : act ℂ μ G ∈ towerRegularFunctions L X := by
  rcases hX with rfl | hX
  · simp [eq_zero_of_mem_treg_univ h]
  · exact act_mem (S := towerRegularFunctions L X) (fun a ha => Or.inr ((eventually_isReg_of_mem_treg hX h).mono fun A h => reg_translate hX A h ha)) μ

theorem nat_translate (hX : IsUnivOrAffine L X) (h : F ∈ nat L X) {a} (ha : a ∈ L) : (fun z => F (z + a)) ∈ nat L X := by
  rcases hX with rfl | hX
  · obtain ⟨c, rfl⟩ := nat_univ h; exact h
  obtain ⟨ζ, hζ, st⟩ := Fr.exists_zeta hX
  obtain ⟨A, le, e, P, eP, reg⟩ := st ⟨F, h⟩
  let S := (natAlg (tors L) X).comap ((Pi.algHom ℂ _ fun z => Pi.evalAlgHom ℂ _ (z + a)).comp (natAlg (tors L) X).val)
  change (⟨F, h⟩ : natAlg (tors L) X) ∈ S
  rw [← eP]
  refine eval_mem (fun m _ => (reg_translate hX ⟨A, le, e⟩ (reg m) ha).mem_natAlg e) fun j => ?_
  refine ((nat L X).sub_mem_iff_left (x := fun z => (ζ j).1 (z + a)) (ζ j).2).1 ?_
  exact ((hX.isReg_const (star (a j))).congr fun z hz => by simp [hζ j z hz a ha]).mem_natAlg rfl

theorem act_nat (hX : IsUnivOrAffine L X) (h : F ∈ nat L X) (μ : GA L) : act ℂ μ F ∈ nat L X := act_mem (fun _ => nat_translate hX h) μ

theorem nat_quasi (hX : IsUnivOrAffine L X) (h : F ∈ nat L X) (a : L) : ∃ m r : ℕ, m ≠ 0 ∧ (tr (m • a) - 1) ^ r ∈ ann L X F := by
  simp only [mem_ann hX.stable]
  rcases hX with rfl | hX
  · obtain ⟨c, rfl⟩ := nat_univ h; exact ⟨1, 1, by simp⟩
  obtain ⟨A, P, n, h1, h2, -⟩ := exists_poly hX h
  obtain ⟨m, hm, (hb : (m • a).1 ∈ A.1)⟩ := A.2.2.ge (mem_tors a.2)
  refine ⟨m, n, hm, fun z hz => ?_⟩
  replace h1 := h1 z hz; replace h2 := h2 z
  clear h
  generalize m • a = b at hb
  generalize P z = Q at h1 h2
  induction n generalizing F Q with
  | zero => simpa [CompatibilityTheory.MvPolynomial.constantCoeff_eq, h2 0 le_rfl] using h1 0 (zero_mem _)
  | succ n ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply]
    refine ih (sh (star b.1) Q - Q) (fun c hc => ?_) fun k hk => ?_
    · simp [add_assoc, h1 c hc, h1 _ (add_mem hc hb), eval_sh, add_comm (star c)]
    · rw [CompatibilityTheory.MvPolynomial.coeff_sub, coeff_sh _ fun k' hk' => h2 k' (by omega), sub_self]

theorem exists_lift (hL : IsLat L) (hX : IsUnivOrAffine L X) (n : ℕ) (G : (J →₀ ℕ) → (J → ℂ) → ℂ) (h : ∀ m, m.degree = n → G m ∈ towerRegularFunctions L X) :
    ∃ F ∈ nat L X, ∀ m : J →₀ ℕ, n ≤ m.degree → ∀ z ∈ X, co hL m F z = if m.degree = n then G m z else 0 := by
  classical
  rcases hX with rfl | hX
  · exact ⟨0, zero_mem _, fun m _ z _ => by split_ifs with e; exacts [by simp [eq_zero_of_mem_treg_univ (h m e)], by simp]⟩
  obtain ⟨ζ, hζ, -⟩ := Fr.exists_zeta hX
  have fin : {m : J →₀ ℕ | m.degree = n}.Finite := (Finsupp.finite_of_degree_le n).subset fun _ h => le_of_eq h
  obtain ⟨A, hA⟩ := ((eventually_all_finite fin).2 fun m hm => eventually_isReg_of_mem_treg hX (h m hm)).exists
  let Q (z) : MvPolynomial J ℂ := ∑ m ∈ fin.toFinset, monomial m (G m z)
  have cQ : ∀ z m, (Q z).coeff m = if m.degree = n then G m z else 0 := by simp [Q, coeff_sum]
  have hQ : ∀ m, IsReg A.1 X fun z => (Q z).coeff m := fun m => by
    simp only [cQ]; split_ifs with e; exacts [hA m e, (Lev.aff A hX).isReg_const 0]
  refine ⟨fun z => eval (fun j => (ζ j).1 z) (Q z), ?_, fun m hm z hz => ?_⟩
  · rw [show (fun z => eval (fun j => (ζ j).1 z) (Q z)) = ∑ m ∈ fin.toFinset, G m * ∏ j, (ζ j).1 ^ m j by
      ext z; simp [Q, eval_monomial]]
    exact (natAlg _ _).sum_mem fun m hm => mul_mem ((hA m (by simpa using hm)).mem_natAlg A.2.2) (prod_mem fun j _ => pow_mem (ζ j).2 _)
  · rw [co_eq (F := fun z => eval (fun j => (ζ j).1 z) (Q z)) hL A (eval_period hX A hζ hQ hz),
      coeff_sh _ fun k hk => by rw [cQ, if_neg (by omega)], cQ]

end ArtinSoluble.Z.K.AlgClass
