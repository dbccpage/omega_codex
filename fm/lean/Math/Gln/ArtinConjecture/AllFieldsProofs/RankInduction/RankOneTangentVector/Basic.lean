import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Coordinates
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneTangentVector
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Summands₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient ArtinAllFieldsProofs.TwoBlockLinking
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

section
variable {B : Type} [CommRing B] [Algebra O B]

def val (ψ : D.K.G → B) (s : WildPrime D.K → B) : SCo D.K 0 → B
  | .loc (.par .w) => 0
  | .loc (.par (.δ _ g _)) => -ψ g
  | .loc (.t _) => 0
  | .loc (.c _ g (.y _ _)) => -ψ g
  | .loc (.c _ _ (.e _)) => 0
  | .x g (.y _ _) => -ψ g
  | .x _ (.e _) => 0
  | .η v i => twChart (-ψ) (fun _ _ => 0) v i
  | .j v (.y _ _) => -s v
  | .j _ (.e _) => 0

theorem isSol_zero {m : ℕ} (S : D.K.Lev) : IsSol S (Sol.of (fun _ : SCo D.K m => (0 : B))) := by
  have e1 : ElementCoordinate.of (fun _ : ElementCoordinate m => (0 : B)) = 1 := El.ext (by ext i k; simp [ElementCoordinate.of]) (by ext j; simp [ElementCoordinate.of])
  have hx : (Sol.of (fun _ : SCo D.K m => (0 : B))).x = fun _ => 1 := funext fun _ => e1
  have hc : (Sol.of (fun _ : SCo D.K m => (0 : B))).c = fun _ _ => 1 := funext fun _ => funext fun _ => e1
  have hj : (Sol.of (fun _ : SCo D.K m => (0 : B))).j = fun _ => 1 := funext fun _ => e1
  have hδ : (Sol.of (fun _ : SCo D.K m => (0 : B))).δ = fun _ _ _ => 1 := by
    funext v g i; simp [Sol.of, Loc.of, Par.of]
  have hη : (Sol.of (fun _ : SCo D.K m => (0 : B))).η = fun _ _ => 0 := rfl
  refine ⟨⟨fun v i => ?_, fun v => ?_, fun v g _ => ?_⟩, ?_, fun g _ => ?_, fun v => ?_, fun v _ => ?_, fun v g => ?_⟩
  · rw [hδ]; exact ⟨fun _ _ => (mul_one 1).symm, IsCont.const _, fun _ _ => rfl⟩
  · rw [hc]; exact ⟨rfl, fun _ _ => (groupMul_one _ 1).symm, fun _ => IsCont.const _⟩
  · rw [hc]; exact ⟨by simp, fun j => a_one _ j⟩
  · rw [hx]; exact ⟨rfl, fun _ _ => (groupMul_one _ 1).symm, fun _ => IsCont.const _⟩
  · rw [hx]
  · rw [hx, hη]; simp [orderPolyShift]
  · rw [hη]; rfl
  · rw [hx, hj, hc]


end

section
variable {B : Type} [CommRing B] [Algebra O B]

theorem rank_one [IsCNL B] [IsLocalHom (algebraMap O B)] (f₀ : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom f₀]
    (hf₀ : ∀ a, f₀ (Ser.X O a) = 0) {S : D.K.Lev} {X : Finset D.K.Prime} {ψ : D.K.G → B} (hψ : ψ ∈ S.homs B)
    (hw : ∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) (s : WildPrime D.K → B) :
    ∃ ε ∈ Tan f₀ (twists O D S X), ∀ a, ε (Ser.X O a) = val ψ s a := by
  have : AnalyticLocalRing O B := AnalyticLocalRing.of_isCNL
  obtain ⟨ε, hε, hv⟩ := Ser.exists_tan f₀ (val ψ s)
  refine ⟨ε, ⟨hε.1, fun r hr => ?_⟩, hv⟩
  let δ := dv hε
  have hf : ∀ x, δ.f x = f₀ x := fun _ => rfl
  have hd : ∀ x, δ.d x = ε x := fun _ => rfl
  have h1 : ε 1 = 0 := by simpa using hε.1 1 1
  have hlift : ∀ x, δ.lift x = TrivSqZeroExt.inl (f₀ x) + TrivSqZeroExt.inr (ε x) := fun _ => rfl
  have hcomm : ∀ c : O, δ.lift (algebraMap O (𝒰 O D.K 0) c) = algebraMap O (DualNumber B) c := fun c => by
    rw [hlift, SerAux.tan_const hε, f₀.commutes]; show _ = TrivSqZeroExt.inl _; simp
  let LA : 𝒰 O D.K 0 →ₐ[O] DualNumber B := { δ.lift with commutes' := hcomm }
  have hLA : ∀ x, LA x = δ.lift x := fun _ => rfl
  have : IsLocalHom LA := ⟨fun x hu => by
    rw [hLA, TrivSqZeroExt.isUnit_iff_isUnit_fst, hlift] at hu
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] at hu
    exact isUnit_of_map_unit f₀ x hu⟩
  have hp : (p : B) ∈ maximalIdeal B := by
    have := map_nonunit (algebraMap O B) _ (IsScal.p_mem (p := p) (O := O))
    simpa using this
  have hψ' : -ψ ∈ S.homs B := neg_mem hψ
  have hψw : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ g = 0 := fun v g => hw v.1 (Or.inl v.2) g g.2
  have em : (uS O D.K 0).map δ.f = Sol.of fun _ => 0 := by
    rw [uS, Rep.sol_map_of]; congr 1; funext a; rw [hf, hf₀]
  have s₀ : IsSol S ((uS O D.K 0).map δ.f) := em ▸ isSol_zero S
  have hWx : ∀ g, IsHomogeneousElement δ (-ψ g) ((uS O D.K 0).x g) := fun g => ⟨fun i k => ⟨?_⟩, fun j => j.elim0⟩
  swap
  · obtain rfl : i = k := Subsingleton.elim (α := Fin 1) i k
    simp only [uS, Sol.of, ElementCoordinate.of, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, map_add, hd, hf, h1, hv, hf₀,
      map_one, val]
    ring
  have hWc : ∀ (v : WildPrime D.K) (g : Dec v.1), IsHomogeneousElement δ (-ψ ↑g) ((uS O D.K 0).c v g) := fun v g => ⟨fun i k => ⟨?_⟩, fun j => j.elim0⟩
  swap
  · obtain rfl : i = k := Subsingleton.elim (α := Fin 1) i k
    simp only [uS, Sol.of, Loc.of, ElementCoordinate.of, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, map_add, hd, hf, h1, hv,
      hf₀, map_one, val]
    ring
  have hWδ : ∀ (v : WildPrime D.K) (g : Dec v.1) i, HasDerivationWeight δ (-ψ ↑g) ((uS O D.K 0).δ v g i) := fun v g i => ⟨by
    simp only [uS, Sol.of, Loc.of, Par.of, map_add, hd, hf, h1, hv, hf₀, map_one, val]; ring⟩
  have hWt : ∀ j : Fin 0, HasDerivationWeight δ 0 ((uS O D.K 0).t j) := fun j => j.elim0
  have hη0 : (fun v => δ.f ∘ (uS O D.K 0).η v) = fun _ _ => 0 := by
    funext v i; simp [uS, Sol.of, hf, hf₀]
  have hη : (fun v => δ.d ∘ (uS O D.K 0).η v) = twChart (-ψ) fun v => δ.f ∘ (uS O D.K 0).η v := by
    rw [hη0]; funext v i; simp [uS, Sol.of, hd, hv, val]
  have ex : ∀ g, El.map δ.f ((uS O D.K 0).x g) = 1 := fun g => by
    have := congrArg (fun P => P.x g) em
    simpa [Sol.of, coordOf_zero_eq_one] using this
  have ec : ∀ v g, El.map δ.f ((uS O D.K 0).c v g) = 1 := fun v g => by
    have := congrArg (fun P => P.c v g) em
    simpa [Sol.of, Loc.of, coordOf_zero_eq_one] using this
  have Pδ1 : ∀ (v : WildPrime D.K) g i, δ.lift ((uS O D.K 0).δ v g i) = 1 := fun v g i =>
    (hWδ v g i).eq_one (by rw [hψw, neg_zero]) (by simp [uS, Sol.of, Loc.of, Par.of, hf, hf₀])
  have Pc1 : ∀ (v : WildPrime D.K) g, El.map δ.lift ((uS O D.K 0).c v g) = 1 := fun v g =>
    (hWc v g).eq_one (by rw [hψw, neg_zero]) (ec v g)
  let P := (uS O D.K 0).map δ.lift
  have eP : (Sol.of fun i => LA (Ser.X O i)) = P := by
    show _ = (Sol.of (Ser.X O)).map δ.lift
    rw [Rep.sol_map_of]; rfl
  have sol : IsSol S P := by
    refine ⟨⟨fun v i => ?_, fun v => ?_, fun v g _ => ?_⟩, ?_, fun g a => ?_, fun v => ?_, fun v a => ?_, fun v g => ?_⟩
    · have e : (fun g => P.δ v g i) = fun _ => 1 := funext fun g => Pδ1 v g i
      rw [e]; exact ⟨fun _ _ => (mul_one 1).symm, IsCont.const _, fun _ _ => rfl⟩
    · have e : P.c v = fun _ => 1 := funext (Pc1 v)
      rw [e]; exact ⟨rfl, fun _ _ => (groupMul_one _ 1).symm, fun _ => IsCont.const _⟩
    · show (toMat P.t (P.c v g).y).det = 1 ∧ ∀ j, (P.c v g).a P.t j = 1
      have e : P.c v g = 1 := Pc1 v g
      rw [e]; exact ⟨by simp, fun j => a_one _ j⟩
    · exact lift_hom (homs_cont hp hψ') (fun g h => by simp only [Pi.neg_apply, hψ.1 g h]; ring) hWt hWx s₀.rep
    · exact (hWx g).eq_one (by rw [homs_unr hψ g a, neg_zero]) (s₀.unr g a)
    · have e {B' : Type} [CommRing B'] (f : 𝒰 O D.K 0 →+* B') : 1 + orderPolyShift ((uS O D.K 0).map f).t (((uS O D.K 0).map f).η v)
          (((uS O D.K 0).map f).x (frob v.1)).y =
          (orderPolyEval (uS O D.K 0).t (((uS O D.K 0).x (frob v.1)).y - 1) (1 + poly ((uS O D.K 0).η v))).map f := by
        rw [orderPolyEval_add, orderEval_one, ← orderPolyShift_eq, Matrix.map_add _ f.map_add, map_orderPolyShift, Matrix.map_one _ f.map_zero f.map_one]; rfl
      show (P.x (tau v.1)).y = 1 + orderPolyShift P.t (P.η v) (P.x (frob v.1)).y
      rw [e]
      exact Matrix.ext fun i k => ((hWx _).y i k).congr (.weight_orderPolyEval hWt (hWx _).y (wt_chart (η := (uS O D.K 0).η) hη v) i k)
        (congrFun₂ ((s₀.chart v).trans (e _)) i k)
    · funext i
      have f : δ.f ((uS O D.K 0).η v i) = 0 := congrFun (s₀.η_zero v a) i
      have d : δ.d ((uS O D.K 0).η v i) = twChart (-ψ) ((uS O D.K 0).map δ.f).η v i := congrFun₂ hη v i
      rw [twChart, s₀.η_zero v a, homs_unr hψ' _ ⟨_, mt S.mem_primes.2 a, (isTau_tau v.2).1.1.1⟩] at d
      show δ.lift _ = 0
      simp [DerivationAlong.lift, f, d, poly]
    · have hx1 : El.map δ.lift ((uS O D.K 0).x g) = 1 := (hWx g).eq_one (by rw [hψw v g, neg_zero]) (ex g)
      show groupLaw₂ P.t (El.map δ.lift ((uS O D.K 0).x g)) (P.j v) = groupLaw₂ P.t (P.j v) (El.map δ.lift ((uS O D.K 0).c v g))
      rw [hx1, Pc1 v g, one_groupMul, groupMul_one]
  simp only [SetLike.mem_coe, twists, Ser.cut, Submodule.mem_iInf] at hr
  have k := hr (DualNumber B) inferInstance inferInstance inferInstance LA inferInstance (by
    rw [eP]
    refine ⟨sol, ?_, fun v g => Pδ1 v g 0, fun v g => Pc1 v g, fun v hv g hg => ?_⟩
    · show δ.lift (Ser.X O _) = 0
      rw [hlift, hf₀, hv]; ext <;> simp [val]
    · exact (hWx g).eq_one (by rw [hw v (Or.inr hv) g hg, neg_zero]) (ex g))
  have := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 k)
  rw [hLA, hlift] at this
  simpa using this

end

section dual
open Polynomial TrivSqZeroExt

theorem comp_X_add {R : Type} [CommRing R] (P : R[X]) {y : R[X]} (hy : y ^ 2 = 0) :
    P.comp (X + y) = P + derivative P * y := by
  have := eval_add_of_sq_eq_zero (P.map C) X y hy
  rw [eval_map, ← comp] at this
  rw [this, eval_map, derivative_map, eval_map]
  simp [eval₂_C_X]

theorem inverse_dual {B : Type} [CommRing B] (α : B) :
    Ring.inverse (inl 1 + inr α : DualNumber B) = inl 1 - inr α := by
  have h : (inl 1 + inr α : DualNumber B) * (inl 1 - inr α) = 1 := by ext <;> simp
  have h' : (inl 1 - inr α : DualNumber B) * (inl 1 + inr α) = 1 := by rw [mul_comm, h]
  exact Ring.inverse_unit ⟨_, _, h, h'⟩

theorem twChartBy_dual {B : Type} [CommRing B] {m : ℕ} (α β : B) (η₀ η' : Fin (m + 1) → B) (i : Fin (m + 1)) :
    (twChartBy (Ring.inverse (inl 1 + inr α : DualNumber B)) (inl 1 + inr β) (fun k => inl (η₀ k) + inr (η' k)) i).snd =
      (poly η' + β • (1 + poly η₀) - α • ((1 + X) * derivative (poly η₀))).coeff i := by
  rw [inverse_dual]
  let ι : B →+* DualNumber B := inlHom B B
  let e : DualNumber B := inr 1
  have he : e * e = 0 := by ext <;> simp [e]
  have hCe : C e * C e = 0 := by rw [← C_mul, he, C_0]
  have hi : ∀ x y : B, (inl x + inr y : DualNumber B) = ι x + e * ι y := by intro x y; ext <;> simp [e, ι]
  have hi' : (inl 1 - inr α : DualNumber B) = 1 - e * ι α := by ext <;> simp [e, ι]
  have hpoly : poly (fun k => inl (η₀ k) + inr (η' k)) = (poly η₀).map ι + C e * (poly η').map ι := by
    simp only [hi, poly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, C_add, C_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  set P₀ := (poly η₀).map ι
  set P₁ := (poly η').map ι
  set y : (DualNumber B)[X] := -(C e * (C (ι α) * (X + 1)))
  have hy : y ^ 2 = 0 := by
    have : y ^ 2 = (C e * C e) * (C (ι α) * (X + 1)) ^ 2 := by simp only [y]; ring
    rw [this, hCe, zero_mul]
  have hcomp : C (ι 1 - e * ι α) * (X + 1) - 1 = X + y := by simp only [y, map_one, C_sub, C_mul, C_1]; ring
  have hQ : (poly η' + β • (1 + poly η₀) - α • ((1 + X) * derivative (poly η₀))).map ι =
      P₁ + C (ι β) * (1 + P₀) - C (ι α) * ((1 + X) * derivative P₀) := by
    simp only [P₀, P₁, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, smul_eq_C_mul, map_C, Polynomial.map_one,
      map_X, derivative_map]
  have key : C (ι 1 + e * ι β) * (1 + (P₀ + C e * P₁).comp (X + y)) - 1 =
      P₀ + C e * (poly η' + β • (1 + poly η₀) - α • ((1 + X) * derivative (poly η₀))).map ι := by
    rw [hQ, add_comp, mul_comp, C_comp, comp_X_add _ hy, comp_X_add _ hy, map_one]
    simp only [y, C_add, C_mul, C_1]
    linear_combination (-(C (ι α) * (X + 1) * derivative P₁) - C (ι β) * C (ι α) * (X + 1) * derivative P₀ + C (ι β) * P₁ -
      C (ι β) * C e * C (ι α) * (X + 1) * derivative P₁) * hCe
  simp only [twChartBy]
  rw [hi 1 β, hi', ← map_one ι, hpoly, hcomp, key, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  simp [e, ι]

end dual

section chain
open TrivSqZeroExt
variable {n : ℕ}

theorem chain (C : Cut n) (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime]
    {Dd : Tgt O D n →ₗ[O] 𝒰 O D.K n ⧸ 𝔶} (hD : Dd ∈ Tan ((mkₐ O 𝔶).comp (triv O D)) ∅)
    {d : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n ⧸ 𝔶} (hS : ∀ x, Dd (inS O D x) = d x)
    {ψ : D.K.G → 𝒰 O D.K n ⧸ 𝔶} {s : WildPrime D.K → 𝒰 O D.K n ⧸ 𝔶} (hQ : ∀ a, Dd (inQ O D n (Ser.X O a)) = val ψ s a)
    {d₂ : 𝒰 O D.K C.k' →ₗ[O] 𝒰 O D.K n ⧸ 𝔶} (hd₂ : d₂ 1 = 0) (μ : 𝒰 O D.K n ⧸ 𝔶)
    (E : let P := (uS O D.K C.k').map ((mkₐ O 𝔶).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - μ * d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) }) :
    ∀ a, Dd (otherTw O D C (Ser.X O a)) = μ * d₂ (Ser.X O a) := by
  intro a
  dsimp only at E
  have hπ : IsLocalHom ((mkₐ O 𝔶).comp (triv O D)) := local_triv 𝔶
  have D1 : Dd 1 = 0 := by simpa using hD.1 1 1
  have mulD : ∀ x y, Dd (x * y) = ((mkₐ O 𝔶).comp (triv O D)) x * Dd y + ((mkₐ O 𝔶).comp (triv O D)) y * Dd x := hD.1
  have DsubM : ∀ {m : ℕ} (x : Tgt O D n) (i k : Fin (m + 1)), Dd (x - (1 : Mat m (Tgt O D n)) i k) = Dd x := by
    intro m x i k; rw [Matrix.one_apply]; split_ifs <;> simp [D1]
  have d₂subM : ∀ {m : ℕ} (x : 𝒰 O D.K C.k') (i k : Fin (m + 1)), d₂ (x - (1 : Mat m (𝒰 O D.K C.k')) i k) = d₂ x := by
    intro m x i k; rw [Matrix.one_apply]; split_ifs <;> simp [hd₂]
  have hπS : ∀ x, ((mkₐ O 𝔶).comp (triv O D)) (inS O D x) = mkₐ O 𝔶 x := mk_triv_inS 𝔶
  have hπQ1 : ∀ b, ((mkₐ O 𝔶).comp (triv O D)) (inQ O D n (1 + Ser.X O b)) = 1 := by
    intro b; rw [map_add, map_one, map_add, map_one, inQ_X, AlgHom.comp_apply, triv_inr, map_zero, add_zero]
  have hDQ1 : ∀ b, Dd (inQ O D n (1 + Ser.X O b)) = val ψ s b := by
    intro b; rw [map_add, map_one, map_add, D1, hQ, zero_add]
  have Dpow : ∀ (x : Tgt O D n) (N : ℕ), ((mkₐ O 𝔶).comp (triv O D)) x = 1 → Dd (x ^ N) = N * Dd x := by
    intro x N hx
    induction N with
    | zero => simp [D1]
    | succ N ih => rw [pow_succ, mulD, ih, map_pow, hx]; push_cast; ring
  have c00 : ∀ (v : WildPrime D.K) (g : Dec v.1), ((uS O D.K 0).c v g).y 0 0 = 1 + Ser.X O (.loc (.c v g (.y 0 0))) := by
    intro v g; simp [uS, Sol.of, Loc.of, ElementCoordinate.of]
  have x00 : ∀ g, ((uS O D.K 0).x g).y 0 0 = 1 + Ser.X O (.x g (.y 0 0)) := by
    intro g; simp [uS, Sol.of, ElementCoordinate.of]
  have j00 : ∀ v, ((uS O D.K 0).j v).y 0 0 = 1 + Ser.X O (.j v (.y 0 0)) := by
    intro v; simp [uS, Sol.of, ElementCoordinate.of]
  rw [otherTw_X, ← Summands₂.universalSolution_coord_eq_X (O := O) (D := D) (n := C.k') a]
  rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩
  ·
    show Dd (inS O D (C.other O D.K (uS O D.K C.k').w)) = μ * d₂ (uS O D.K C.k').w
    have e : d (C.other O D.K (uS O D.K C.k').w) - μ * d₂ (uS O D.K C.k').w = 0 := congrArg (fun P => P.w) E
    rw [hS]; linear_combination e
  ·
    show Dd (inQ O D n ((uS O D.K 0).δ v g 0) * inS O D (C.other O D.K ((uS O D.K C.k').δ v g i)) - 1) =
      μ * d₂ ((uS O D.K C.k').δ v g i - 1)
    have e : d (C.other O D.K ((uS O D.K C.k').δ v g i)) - μ * d₂ ((uS O D.K C.k').δ v g i) =
        ψ ↑g * mkₐ O 𝔶 (C.other O D.K ((uS O D.K C.k').δ v g i)) := congrArg (fun P => P.δ v g i) E
    rw [map_sub, map_sub, D1, hd₂, sub_zero, sub_zero, mulD, hS, hπS,
      show (uS O D.K 0).δ v g 0 = 1 + Ser.X O (.loc (.par (.δ v g 0))) from rfl, hπQ1, hDQ1]
    show 1 * _ + _ * (-ψ ↑g) = _
    linear_combination e
  ·
    show Dd (inS O D (C.other O D.K ((uS O D.K C.k').t j))) = μ * d₂ ((uS O D.K C.k').t j)
    have e : d (C.other O D.K ((uS O D.K C.k').t j)) - μ * d₂ ((uS O D.K C.k').t j) = 0 := congrArg (fun P => P.t j) E
    rw [hS]; linear_combination e
  ·
    simp only [Sol.co, Loc.co, ElementCoordinate.val, twSol, twBy, scale₃, Sol.map_toLoc, Loc.map_c, Sol.map_x, Sol.map_j, El.map_y,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have e : d (C.other O D.K (((uS O D.K C.k').c v g).y i k)) - μ * d₂ (((uS O D.K C.k').c v g).y i k) =
        ψ ↑g * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').c v g).y i k)) := congrArg (fun P => (P.c v g).y i k) E
    rw [DsubM, d₂subM, AlgHom.comp_apply, mulD, hS, hπS, c00, hπQ1, hDQ1]
    show 1 * _ + _ * (-ψ ↑g) = _
    linear_combination e
  ·
    show Dd (inQ O D n (((uS O D.K 0).c v g).y 0 0) ^ (C.k' - j.1) * inS O D (C.other O D.K (((uS O D.K C.k').c v g).e j))) =
      μ * d₂ (((uS O D.K C.k').c v g).e j)
    have e : d (C.other O D.K (((uS O D.K C.k').c v g).e j)) - μ * d₂ (((uS O D.K C.k').c v g).e j) =
        ((C.k' - j.1 : ℕ) : 𝒰 O D.K n ⧸ 𝔶) * ψ ↑g * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').c v g).e j)) :=
      congrArg (fun P => (P.c v g).e j) E
    rw [mulD, hS, hπS, c00, map_pow, hπQ1, one_pow, Dpow _ _ (hπQ1 _), hDQ1]
    show 1 * _ + _ * (_ * (-ψ ↑g)) = _
    linear_combination e
  ·
    simp only [Sol.co, Loc.co, ElementCoordinate.val, twSol, twBy, scale₃, Sol.map_toLoc, Loc.map_c, Sol.map_x, Sol.map_j, El.map_y,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have e : d (C.other O D.K (((uS O D.K C.k').x g).y i k)) - μ * d₂ (((uS O D.K C.k').x g).y i k) =
        ψ g * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').x g).y i k)) := congrArg (fun P => (P.x g).y i k) E
    rw [DsubM, d₂subM, AlgHom.comp_apply, mulD, hS, hπS, x00, hπQ1, hDQ1]
    show 1 * _ + _ * (-ψ g) = _
    linear_combination e
  ·
    show Dd (inQ O D n (((uS O D.K 0).x g).y 0 0) ^ (C.k' - j.1) * inS O D (C.other O D.K (((uS O D.K C.k').x g).e j))) =
      μ * d₂ (((uS O D.K C.k').x g).e j)
    have e : d (C.other O D.K (((uS O D.K C.k').x g).e j)) - μ * d₂ (((uS O D.K C.k').x g).e j) =
        ((C.k' - j.1 : ℕ) : 𝒰 O D.K n ⧸ 𝔶) * ψ g * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').x g).e j)) :=
      congrArg (fun P => (P.x g).e j) E
    rw [mulD, hS, hπS, x00, map_pow, hπQ1, one_pow, Dpow _ _ (hπQ1 _), hDQ1]
    show 1 * _ + _ * (_ * (-ψ g)) = _
    linear_combination e
  ·
    simp only [Sol.co, twSol, twBy, Sol.map_x, Sol.map_η, El.map_y, Matrix.map_apply]
    let δT := dv hD
    have hLv : ∀ x, δT.lift x = inl (((mkₐ O 𝔶).comp (triv O D)) x) + inr (Dd x) := fun _ => rfl
    have hL : ∀ x, Dd x = (δT.lift x).snd := fun x => by rw [hLv]; simp
    have : IsLocalHom δT.lift := ⟨fun x hu => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hLv] at hu
      simp only [fst_add, fst_inl, fst_inr, add_zero] at hu
      exact isUnit_of_map_unit _ x hu⟩
    have hη : (⇑δT.lift ∘ (Sol.map (⇑((inS O D).comp (C.other O D.K))) (uS O D.K C.k')).η v) =
        fun k => inl (mkₐ O 𝔶 (C.other O D.K ((uS O D.K C.k').η v k))) + inr (d (C.other O D.K ((uS O D.K C.k').η v k))) := by
      funext k
      show δT.lift (inS O D (C.other O D.K ((uS O D.K C.k').η v k))) = _
      rw [hLv, hπS, hS]
    have e : d (C.other O D.K ((uS O D.K C.k').η v i)) - μ * d₂ ((uS O D.K C.k').η v i) =
        (ψ (tau v.1) • (1 + poly fun k => mkₐ O 𝔶 (C.other O D.K ((uS O D.K C.k').η v k))) - ψ (frob v.1) •
          ((1 + Polynomial.X) * Polynomial.derivative (poly fun k => mkₐ O 𝔶 (C.other O D.K ((uS O D.K C.k').η v k))))).coeff i :=
      congrArg (fun P => P.η v i) E
    rw [hL, twChartBy_map, inverse_map, x00, x00, hLv, hLv, hπQ1, hπQ1, hDQ1, hDQ1, hη, twChartBy_dual]
    simp only [val]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_smul, ArtinAllFieldsProofs.TwoBlockLinking.poly_coeff]
    rw [Polynomial.coeff_sub, Polynomial.coeff_smul, Polynomial.coeff_smul] at e
    simp only [smul_eq_mul] at e ⊢
    linear_combination e
  ·
    simp only [Sol.co, Loc.co, ElementCoordinate.val, twSol, twBy, scale₃, Sol.map_toLoc, Loc.map_c, Sol.map_x, Sol.map_j, El.map_y,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have e : d (C.other O D.K (((uS O D.K C.k').j v).y i k)) - μ * d₂ (((uS O D.K C.k').j v).y i k) =
        s v * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').j v).y i k)) := congrArg (fun P => (P.j v).y i k) E
    rw [DsubM, d₂subM, AlgHom.comp_apply, mulD, hS, hπS, j00, hπQ1, hDQ1]
    show 1 * _ + _ * (-s v) = _
    linear_combination e
  ·
    show Dd (inQ O D n (((uS O D.K 0).j v).y 0 0) ^ (C.k' - j.1) * inS O D (C.other O D.K (((uS O D.K C.k').j v).e j))) =
      μ * d₂ (((uS O D.K C.k').j v).e j)
    have e : d (C.other O D.K (((uS O D.K C.k').j v).e j)) - μ * d₂ (((uS O D.K C.k').j v).e j) =
        ((C.k' - j.1 : ℕ) : 𝒰 O D.K n ⧸ 𝔶) * s v * mkₐ O 𝔶 (C.other O D.K (((uS O D.K C.k').j v).e j)) :=
      congrArg (fun P => (P.j v).e j) E
    rw [mulD, hS, hπS, j00, map_pow, hπQ1, one_pow, Dpow _ _ (hπQ1 _), hDQ1]
    show 1 * _ + _ * (_ * (-s v)) = _
    linear_combination e

end chain

section main
variable {n : ℕ}

def pointTangentKernel {R U : Type} [CommRing R] [CommRing U] [Algebra O R] [Algebra O U] (f : R →ₐ[O] U) (δ : R →ₗ[O] U)
    (h : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) : Ideal R where
  carrier := {r | f r = 0 ∧ δ r = 0}
  add_mem' {a b} ha hb := ⟨by rw [map_add, ha.1, hb.1, add_zero], by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨map_zero f, map_zero δ⟩
  smul_mem' c x hx := ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero], by rw [smul_eq_mul, h, hx.1, hx.2]; ring⟩

omit [IsScal p O] in
theorem mem_pointTangentKernel {R U : Type} [CommRing R] [CommRing U] [Algebra O R] [Algebra O U] {f : R →ₐ[O] U} {δ : R →ₗ[O] U}
    {h : ∀ a b, δ (a * b) = f a * δ b + f b * δ a} {r : R} : r ∈ pointTangentKernel f δ h ↔ f r = 0 ∧ δ r = 0 := Iff.rfl

theorem localAlg (𝔭 : Ideal (𝒰 O D.K n)) [h : 𝔭.IsPrime] : IsLocalHom (algebraMap O (𝒰 O D.K n ⧸ 𝔭)) := by
  have := Summands₂.mk_local (O := O) (D := D) h.ne_top
  refine ⟨fun a ha => ?_⟩
  have e : algebraMap O (𝒰 O D.K n ⧸ 𝔭) a = mkₐ O 𝔭 (algebraMap O _ a) := ((mkₐ O 𝔭).commutes a).symm
  rw [e] at ha
  have h3 := (isUnit_of_map_unit (mkₐ O 𝔭) _ ha).map (Ser.const O)
  rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h3

theorem const_twists {S : D.K.Lev} {X : Finset D.K.Prime} {r : 𝒰 O D.K 0} (hr : r ∈ twists O D S X) : Ser.const O r = 0 := by
  have : IsLocalHom (Ser.const O (σ := SCo D.K 0)) :=
    (Ser.isLocalHom_iff _).2 fun i => by rw [SerAux.const_X]; exact zero_mem _
  have hf : (fun i => Ser.const O (Ser.X O i)) = fun _ : SCo D.K 0 => (0 : O) := funext fun i => SerAux.const_X i
  have e1 : ElementCoordinate.of (fun _ : ElementCoordinate 0 => (0 : O)) = 1 := El.ext (by ext i k; simp [ElementCoordinate.of]) (by ext j; simp [ElementCoordinate.of])
  simp only [twists, Ser.cut, Submodule.mem_iInf] at hr
  exact hr O inferInstance inferInstance inferInstance (Ser.const O) inferInstance (by
    rw [hf]
    exact ⟨isSol_zero S, rfl, fun v g => by simp [Sol.of, Loc.of, Par.of], fun v g => e1, fun v _ g _ => e1⟩)

theorem triv_inQ_apply_of_mem_twists {S : D.K.Lev} {X : Finset D.K.Prime} {r : 𝒰 O D.K 0} (hr : r ∈ twists O D S X) :
    triv O D (n := n) (inQ O D n r) = 0 := by
  have e : (triv O D (n := n)).comp (inQ O D n) = (Algebra.ofId O _).comp (Ser.const O) :=
    Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inQ_X, triv_inr, AlgHom.comp_apply, SerAux.const_X, map_zero]
  rw [← AlgHom.comp_apply, e, AlgHom.comp_apply, const_twists hr, map_zero]

theorem main {A : D.Cls} {𝔶 : Ideal (𝒰 O D.K n)} (h : IsBase A 𝔶) (C : Cut n) (X : Finset D.K.Prime) (S : D.K.Lev)
    (U : IsUnobstructed₃ 𝔶 S)
    (TB : ∀ d₁ ∈ Tan ((mkₐ O 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)),
      ∀ d₂ ∈ Tan ((mkₐ O 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')),
      ∃ u ∉ 𝔶, ∃ d ∈ Tan (mkₐ O 𝔶) (sols O n S ∪ Set.range (toLoc O D.K n)), ∃ ψ ∈ S.homs (_ ⧸ 𝔶), ∃ s : WildPrime D.K → _ ⧸ 𝔶,
        (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (C.constituentSubMap O _ r) = mkₐ O 𝔶 u * d₁ r) ∧
        let P := (uS O D.K C.k').map ((mkₐ O 𝔶).comp (C.other O _))
        (uS O D.K C.k').map (fun r => d (C.other O _ r) - mkₐ O 𝔶 u * d₂ r) = { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) }) :
    ∀ d ∈ Tan ((mkₐ O (pt O D 𝔶)).comp (Φ O D C)) (srcIdeal O D C S ∪ Set.range (inL O D C)),
      ∃ d' ∈ Tan (mkₐ O (pt O D 𝔶)) (tgtIdeal O D C S X), ∃ u ≠ 0, ∀ a, d' (Φ O D C a) = u * d a := by
  intro d0 hd0
  haveI hprime := h.prime
  haveI : Nontrivial (𝒰 O D.K n ⧸ 𝔶) := Ideal.Quotient.nontrivial_iff.2 hprime.ne_top
  haveI : IsCNL (𝒰 O D.K n ⧸ 𝔶) := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) U.smooth.mem le_rfl hprime
  haveI := localAlg (O := O) (D := D) 𝔶
  haveI : AnalyticLocalRing O (𝒰 O D.K n ⧸ 𝔶) := AnalyticLocalRing.of_isCNL
  haveI := Summands₂.mk_local (O := O) (D := D) hprime.ne_top
  haveI hπ : IsLocalHom ((mkₐ O 𝔶).comp (triv O D)) := local_triv 𝔶
  have mk0 : ∀ {x}, x ∈ 𝔶 → mkₐ O 𝔶 x = 0 := fun hx => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hx
  have hsurj : Function.Surjective ((mkₐ O 𝔶).comp (triv O D)) := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective O 𝔶 y
    exact ⟨inS O D x, mk_triv_inS 𝔶 x⟩
  have hker : pt O D 𝔶 = RingHom.ker ((mkₐ O 𝔶).comp (triv O D)).toRingHom := by
    ext x
    rw [RingHom.mem_ker, pt, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  let e : (Tgt O D n ⧸ pt O D 𝔶) ≃ₐ[O] (𝒰 O D.K n ⧸ 𝔶) :=
    (Ideal.quotientEquivAlgOfEq O hker).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)
  have he : ∀ x, e (mkₐ O (pt O D 𝔶) x) = ((mkₐ O 𝔶).comp (triv O D)) x := fun x => by
    simp only [e, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_apply]
    rfl
  have he' : ∀ x, e.symm (((mkₐ O 𝔶).comp (triv O D)) x) = mkₐ O (pt O D 𝔶) x := fun x => by
    rw [← he, AlgEquiv.symm_apply_apply]
  let dt : Src O D C →ₗ[O] 𝒰 O D.K n ⧸ 𝔶 := e.toLinearMap ∘ₗ d0
  have hdt0 : ∀ a, dt a = e (d0 a) := fun _ => rfl
  have hdt : dt ∈ Tan (((mkₐ O 𝔶).comp (triv O D)).comp (Φ O D C)) ((srcIdeal O D C S : Set (Src O D C)) ∪ Set.range (inL O D C)) :=
    ⟨fun a b => by simp only [hdt0, hd0.1 a b, map_add, map_mul, AlgHom.comp_apply (mkₐ O (pt O D 𝔶)), he]; rfl,
      fun a ha => by rw [hdt0, hd0.2 a ha, map_zero]⟩
  have mS : ∀ {x}, x ∈ (srcIdeal O D C S : Set (Src O D C)) ∪ Set.range (inL O D C) → dt x = 0 := fun hx => hdt.2 _ hx
  have hF : IsLocalHom (((mkₐ O 𝔶).comp (triv O D)).comp (Φ O D C)) := Rep.local_comp _ _
  have eA : (((mkₐ O 𝔶).comp (triv O D)).comp (Φ O D C)).comp (inA O D C) = (mkₐ O 𝔶).comp (C.constituentSubMap O D.K) :=
    AlgHom.ext fun x => by simp
  have eB : (((mkₐ O 𝔶).comp (triv O D)).comp (Φ O D C)).comp (inB O D C) = (mkₐ O 𝔶).comp (C.other O D.K) :=
    AlgHom.ext fun x => by simp
  haveI : IsLocalHom ((mkₐ O 𝔶).comp (C.constituentSubMap O D.K)) := Rep.local_comp _ _
  haveI : IsLocalHom ((mkₐ O 𝔶).comp (C.other O D.K)) := Rep.local_comp _ _
  have hd₁ : dt ∘ₗ (inA O D C).toLinearMap ∈
      Tan ((mkₐ O 𝔶).comp (C.constituentSubMap O _)) (sols O C.k S ∪ Set.range (toLoc O D.K C.k)) := by
    have h1 : dt ∘ₗ (inA O D C).toLinearMap ∈ Tan ((mkₐ O 𝔶).comp (C.constituentSubMap O D.K)) ∅ := eA ▸ SerAux.tan_comp hdt _
    refine ⟨h1.1, ?_⟩
    rintro r (hr | ⟨x, rfl⟩)
    · exact mS (Or.inl (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.mem_map_of_mem _ hr))))))
    · haveI : IsLocalHom (((mkₐ O 𝔶).comp (C.constituentSubMap O D.K)).comp (toLoc O D.K C.k)) := Rep.local_comp _ _
      have := Ser.tan_ext _ (SerAux.tan_comp h1 (toLoc O D.K C.k)) (Submodule.zero_mem (Tan _ ∅)) fun a => by
        show dt (inA O D C (toLoc O D.K C.k (Ser.X O a))) = 0
        have k1 := mS (Or.inl (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))))
        rw [map_sub, mS (x := inL O D C _) (Or.inr ⟨_, rfl⟩), sub_zero] at k1
        exact k1
      exact LinearMap.congr_fun this x
  have hd₂ : dt ∘ₗ (inB O D C).toLinearMap ∈
      Tan ((mkₐ O 𝔶).comp (C.other O _)) (sols O C.k' S ∪ Set.range (toLoc O D.K C.k')) := by
    have h1 : dt ∘ₗ (inB O D C).toLinearMap ∈ Tan ((mkₐ O 𝔶).comp (C.other O D.K)) ∅ := eB ▸ SerAux.tan_comp hdt _
    refine ⟨h1.1, ?_⟩
    rintro r (hr | ⟨x, rfl⟩)
    · exact mS (Or.inl (Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)))))
    · haveI : IsLocalHom (((mkₐ O 𝔶).comp (C.other O D.K)).comp (toLoc O D.K C.k')) := Rep.local_comp _ _
      have := Ser.tan_ext _ (SerAux.tan_comp h1 (toLoc O D.K C.k')) (Submodule.zero_mem (Tan _ ∅)) fun a => by
        show dt (inB O D C (toLoc O D.K C.k' (Ser.X O a))) = 0
        have k1 := mS (Or.inl (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)))
        rw [map_sub, mS (x := inL O D C _) (Or.inr ⟨_, rfl⟩), sub_zero] at k1
        exact k1
      exact LinearMap.congr_fun this x
  obtain ⟨u, hu, d, hd, ψ, hψ, s, hw, hours, E⟩ := TB _ hd₁ _ hd₂
  have hf₀ : ∀ a, (((mkₐ O 𝔶).comp (triv O D)).comp (inQ O D n)) (Ser.X O a) = 0 := fun a => by
    rw [AlgHom.comp_apply, inQ_X, AlgHom.comp_apply, triv_inr, map_zero]
  haveI : IsLocalHom (((mkₐ O 𝔶).comp (triv O D)).comp (inQ O D n)) := Rep.local_comp _ _
  obtain ⟨ε, hε, hεv⟩ := rank_one (((mkₐ O 𝔶).comp (triv O D)).comp (inQ O D n)) hf₀ hψ hw s
  obtain ⟨Dd, hDd, hDX⟩ := Ser.exists_tan ((mkₐ O 𝔶).comp (triv O D))
    (Sum.elim (fun a => d (Ser.X O a)) fun b => ε (Ser.X O b))
  have hS : ∀ x, Dd (inS O D x) = d x := by
    have e1 : ((mkₐ O 𝔶).comp (triv O D)).comp (inS O D) = mkₐ O 𝔶 := AlgHom.ext fun x => mk_triv_inS 𝔶 x
    have h1 : Dd ∘ₗ (inS O D).toLinearMap ∈ Tan (mkₐ O 𝔶) ∅ := e1 ▸ SerAux.tan_comp hDd _
    have := Ser.tan_ext _ h1 hd fun a => by simp [inS_X, hDX]
    exact fun x => LinearMap.congr_fun this x
  have hQ' : ∀ y, Dd (inQ O D n y) = ε y := by
    have := Ser.tan_ext _ (SerAux.tan_comp hDd (inQ O D n)) hε fun a => by simp [inQ_X, hDX]
    exact fun y => LinearMap.congr_fun this y
  have hQ : ∀ a, Dd (inQ O D n (Ser.X O a)) = val ψ s a := fun a => by rw [hQ', hεv]
  have hd21 : (dt ∘ₗ (inB O D C).toLinearMap) 1 = 0 := by simpa using hd₂.1 1 1
  have hch := chain C 𝔶 hDd hS hQ hd21 (mkₐ O 𝔶 u) E
  have le1 : sols O n S ⊔ tIdeal O D n {C.edge} ≤ pointTangentKernel (mkₐ O 𝔶) d hd.1 := by
    refine sup_le (fun x hx => mem_pointTangentKernel.2 ⟨mk0 (U.smooth.mem hx), hd.2 x (Or.inl hx)⟩) (Ideal.span_le.2 ?_)
    rintro _ ⟨j, -, rfl⟩
    refine mem_pointTangentKernel.2 ⟨mk0 (U.ge (FlaggedLoci.mem_core (.zero j (Set.mem_univ _)))), ?_⟩
    rw [← FlaggedLoci.toLoc_t]; exact hd.2 _ (Or.inr ⟨_, rfl⟩)
  have le2 : tgtIdeal O D C S X ≤ pointTangentKernel ((mkₐ O 𝔶).comp (triv O D)) Dd hDd.1 := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun y hy => ?_)
    · have := mem_pointTangentKernel.1 (le1 hx)
      exact Ideal.mem_comap.2 (mem_pointTangentKernel.2 ⟨by rw [mk_triv_inS]; exact this.1, by rw [hS]; exact this.2⟩)
    · refine Ideal.mem_comap.2 (mem_pointTangentKernel.2 ⟨?_, by rw [hQ']; exact hε.2 y hy⟩)
      rw [AlgHom.comp_apply, triv_inQ_apply_of_mem_twists hy, map_zero]
  have key : ∀ a, Dd (Φ O D C a) = mkₐ O 𝔶 u * dt a := by
    have h2 : mkₐ O 𝔶 u • dt ∈ Tan (((mkₐ O 𝔶).comp (triv O D)).comp (Φ O D C)) ((srcIdeal O D C S : Set (Src O D C)) ∪ Set.range (inL O D C)) :=
      Submodule.smul_mem _ _ hdt
    have := Ser.tan_ext _ (SerAux.tan_comp hDd (Φ O D C)) h2 fun i => by
      rcases i with a | a | a
      · show Dd (Φ O D C (Ser.X O (Sum.inl a))) = mkₐ O 𝔶 u • dt (Ser.X O (Sum.inl a))
        rw [Φ_X, Sum.elim_inl, ← inL_X, mS (x := inL O D C _) (Or.inr ⟨_, rfl⟩), smul_zero, hS]
        exact hd.2 _ (Or.inr ⟨_, rfl⟩)
      · show Dd (Φ O D C (Ser.X O (Sum.inr (Sum.inl a)))) = mkₐ O 𝔶 u • dt (Ser.X O (Sum.inr (Sum.inl a)))
        rw [Φ_X, Sum.elim_inr, Sum.elim_inl, ← inA_X, hS, hours, smul_eq_mul]
        rfl
      · show Dd (Φ O D C (Ser.X O (Sum.inr (Sum.inr a)))) = mkₐ O 𝔶 u • dt (Ser.X O (Sum.inr (Sum.inr a)))
        rw [Φ_X, Sum.elim_inr, Sum.elim_inr, ← inB_X, hch, smul_eq_mul]
        rfl
    exact fun a => (LinearMap.congr_fun this a).trans (by rw [LinearMap.smul_apply, smul_eq_mul])
  refine ⟨e.symm.toLinearMap ∘ₗ Dd, ⟨fun a b => ?_, fun a ha => ?_⟩, e.symm (mkₐ O 𝔶 u), ?_, fun a => ?_⟩
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hDd.1 a b, map_add, map_mul, he']
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, (mem_pointTangentKernel.1 (le2 ha)).2, map_zero]
  · intro h0
    apply hu
    have := congrArg e h0
    rw [AlgEquiv.apply_symm_apply, map_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, key, hdt0, map_mul, AlgEquiv.symm_apply_apply]

end main

end ArtinAllFieldsProofs.RankOneTangentVector
