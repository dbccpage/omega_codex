import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FamilyPseudocharacter
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.VerticalErrorTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Polynomial

section tan
variable {O L U : Type} [CommRing O] [CommRing L] [CommRing U] [Algebra O L] [Algebra O U] {f : L →ₐ[O] U} {s : Set L} {d : L →ₗ[O] U}

theorem tan_one (hd : d ∈ Tan f s) : d 1 = 0 := by
  simpa using hd.1 1 1

theorem tan_algebraMap (hd : d ∈ Tan f s) (c : O) : d (algebraMap O L c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, tan_one hd, smul_zero]

theorem tan_pow (hd : d ∈ Tan f s) {a : L} (h : d a = 0) (m : ℕ) : d (a ^ m) = 0 := by
  induction m with
  | zero => simpa using tan_one hd
  | succ m ih => rw [pow_succ, hd.1, h, ih, mul_zero, mul_zero, add_zero]

theorem tan_sat {D : L →ₗ[O] L} (hD : D ∈ Tan (AlgHom.id O L) s) {J P : Ideal L} (q : P.IsPrime) (h : ∀ r ∈ J, D r ∈ J) :
    ∀ r ∈ sat J P, D r ∈ sat J P := by
  intro r hr
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (show r ∈ Ideal.span {r | ∃ u ∉ P, u * r ∈ J} from hr)
  · rintro x ⟨u, hu, hux⟩
    refine Ideal.subset_span ⟨u * u, fun e => (q.mem_or_mem e).elim hu hu, ?_⟩
    have e : u * u * D x = u * D (u * x) - D u * (u * x) := by
      rw [hD.1]; simp only [AlgHom.id_apply]; ring
    rw [e]
    exact J.sub_mem (J.mul_mem_left _ (h _ hux)) (J.mul_mem_left _ hux)
  · simp
  · intro x y _ _ a b; rw [map_add]; exact add_mem a b
  · intro c x hx a
    rw [smul_eq_mul, hD.1]
    simp only [AlgHom.id_apply]
    exact add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_right _ _ hx)

end tan

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}

section homs
variable {ξ : D.K.G → O} (h : ξ ∈ S.homs O)
include h

theorem homs_pKer {g : D.K.G} (hg : ↑g ∈ EisensteinLadder.pKer S) : ξ g = 0 :=
  h.2 g ((QuotientGroup.eq_one_iff g).1 (EisensteinLadder.toCl_pKer hg))

theorem homs_is {μ : Mark D.K} {g : D.K.G} (hμ : μ.IsConjugateAtLevel S g) : ξ μ.el = ξ g := by
  obtain ⟨x, hx⟩ := hμ
  have e := homs_pKer h hx
  have one : ξ 1 = 0 := by simpa using h.1 1 1
  have inv : ∀ y, ξ y⁻¹ = - ξ y := fun y => eq_neg_of_add_eq_zero_left (by rw [← h.1, inv_mul_cancel, one])
  rw [h.1, h.1, h.1, inv, inv] at e
  linear_combination e

theorem twist_T {d : 𝕋 O D.K n →ₗ[O] 𝕋 O D.K n} {s : Set (𝕋 O D.K n)} (hd : d ∈ Tan (AlgHom.id O (𝕋 O D.K n)) s)
    (e : (uT O D.K n).map d = (uT O D.K n).tw (algebraMap O _ ∘ ξ)) {g : D.K.G} (hg : ξ g = 0) :
    d ((uT O D.K n).T S g) = 0 := by
  unfold Dat.T
  split
  · next hh =>
    rw [Mark.tr_tw (f := AlgHom.id O (𝕋 O D.K n)) hd e _ (fun a c => by simp [h.1]), Function.comp_apply, homs_is h hh.choose_spec, hg, map_zero, zero_mul]
  · exact map_zero d

end homs

section nat
variable {R R' : Type} [CommRing R] [CommRing R']

theorem poly_map (f : R →+* R') (a : Fin (n + 1) → R) : (poly a).map f = poly (f ∘ a) := by
  simp [poly, Polynomial.map_sum]

theorem scalarTwistElement_map (f : R →+* R') (c : R) (g : El n R) : (scalarTwistElement c g).map f = scalarTwistElement (f c) (g.map f) := by
  ext <;> simp [scalarTwistElement, El.map]

theorem twChart_map (f : R →+* R') (ψ : D.K.G → R) (η : TamePrime D.K → Fin (n + 1) → R) (v : TamePrime D.K) :
    f ∘ twChart ψ η v = twChart (f ∘ ψ) (fun v => f ∘ η v) v := by
  funext i
  simp only [Function.comp_apply, twChart, ← Polynomial.coeff_map]
  simp [← Polynomial.derivative_map, poly_map, Function.comp_def]

theorem sol_tw_map (f : R →+* R') (ψ : D.K.G → R) (P : Sol D.K n R) : (P.tw ψ).map f = (P.map f).tw (f ∘ ψ) := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Sol.tw, Par.tw]
  · funext v g i; simp [Sol.tw, Par.tw]
  · funext j; simp [Sol.tw]
  · funext v g; simp [Sol.tw, scalarTwistElement_map]
  · funext g; simp [Sol.tw, scalarTwistElement_map]
  · funext v; exact twChart_map f ψ P.η v
  · funext v; ext <;> simp [Sol.tw]

theorem dat_tw_map (f : R →+* R') (ψ : D.K.G → R) (P : Dat D.K n R) : (P.tw ψ).map f = (P.map f).tw (f ∘ ψ) := by
  have hQ : ∀ v, (P.Q v).map f = (P.map f).Q v := fun v => by simp [Dat.Q, poly_map]; rfl
  refine Dat.ext ?_ ?_ ?_ ?_
  · simp [Dat.tw, Par.tw]
  · funext v g i; simp [Dat.tw, Par.tw]
  · funext v; exact twChart_map f ψ P.η v
  · funext v i
    simp [Dat.tw, ← hQ, ← Polynomial.coeff_map, ← Polynomial.derivative_map]

end nat

section coords
variable {B : Type} [CommRing B] [Algebra O B]

theorem entry_eq {σ : Type} {d d' : Ser O σ →ₗ[O] B} (h1 : d 1 = 0) (h1' : d' 1 = 0) {a : Prop} [Decidable a] {x : Ser O σ}
    (e : d ((if a then 1 else 0) + x) = d' ((if a then 1 else 0) + x)) : d x = d' x := by
  by_cases ha : a <;> simpa [ha, h1, h1'] using e

theorem apply_X_eq_of_uS_map_eq {d d' : 𝒰 O D.K n →ₗ[O] B} (h1 : d 1 = 0) (h1' : d' 1 = 0) (e : (uS O D.K n).map d = (uS O D.K n).map d') :
    ∀ i, d (Ser.X O i) = d' (Ser.X O i) := by
  rintro (((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩)
  · exact congrArg (fun P => P.w) e
  · have := congrArg (fun P => P.δ v g i) e
    simpa [uS, Sol.of, Loc.of, Par.of, h1, h1'] using this
  · exact congrArg (fun P => P.t j) e
  · have := congrArg (fun P => (P.c v g).y i k) e
    simp [uS, Sol.of, Loc.of, ElementCoordinate.of, Matrix.one_apply] at this
    exact entry_eq h1 h1' (a := i = k) (by simpa using this)
  · exact congrArg (fun P => (P.c v g).e j) e
  · have := congrArg (fun P => (P.x g).y i k) e
    simp [uS, Sol.of, ElementCoordinate.of, Matrix.one_apply] at this
    exact entry_eq h1 h1' (a := i = k) (by simpa using this)
  · exact congrArg (fun P => (P.x g).e j) e
  · exact congrArg (fun P => P.η v i) e
  · have := congrArg (fun P => (P.j v).y i k) e
    simp [uS, Sol.of, ElementCoordinate.of, Matrix.one_apply] at this
    exact entry_eq h1 h1' (a := i = k) (by simpa using this)
  · exact congrArg (fun P => (P.j v).e j) e

theorem apply_X_eq_of_uT_map_eq {d d' : 𝕋 O D.K n →ₗ[O] B} (h1 : d 1 = 0) (h1' : d' 1 = 0) (e : (uT O D.K n).map d = (uT O D.K n).map d') :
    ∀ i, d (Ser.X O i) = d' (Ser.X O i) := by
  rintro ((_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · exact congrArg (fun P => P.w) e
  · have := congrArg (fun P => P.δ v g i) e
    simpa [uT, Dat.of, Par.of, h1, h1'] using this
  · exact congrArg (fun P => P.η v i) e
  · exact congrArg (fun P => P.a v i) e

end coords

theorem exists_twistT (ψ : D.K.G → 𝕋 O D.K n) :
    ∃ d ∈ Tan (AlgHom.id O (𝕋 O D.K n)) ∅, (uT O D.K n).map d = (uT O D.K n).tw ψ := by
  let P := (uT O D.K n).tw ψ
  obtain ⟨d, hd, he⟩ := Ser.exists_tan (AlgHom.id O (𝕋 O D.K n)) (fun a => match a with
    | .par .w => P.w | .par (.δ v g i) => P.δ v g i | .η v i => P.η v i | .a v i => P.a v i)
  refine ⟨d, hd, Dat.ext ?_ ?_ ?_ ?_⟩
  · exact he (.par .w)
  · funext v g i; exact ((map_add d 1 _).trans (by rw [tan_one hd, zero_add])).trans (he (.par (.δ v g i)))
  · funext v i; exact he (.η v i)
  · funext v i; exact he (.a v i)

variable {ξ : D.K.G → O} {Dd : 𝒰 O D.K n →ₗ[O] 𝒰 O D.K n} (hD : Dd ∈ Tan (AlgHom.id O (𝒰 O D.K n)) ∅)
  (eD : (uS O D.K n).map Dd = (uS O D.K n).tw (algebraMap O _ ∘ ξ))
include hD eD

theorem twist_w : Dd (uS O D.K n).w = 0 := congrArg (fun P => P.w) eD

theorem twist_data {d : 𝕋 O D.K n →ₗ[O] 𝕋 O D.K n} (hd : d ∈ Tan (AlgHom.id O (𝕋 O D.K n)) ∅)
    (e : (uT O D.K n).map d = (uT O D.K n).tw (algebraMap O _ ∘ ξ)) (r : 𝕋 O D.K n) :
    Dd (data O D.K n r) = data O D.K n (d r) := by
  let f := data O D.K n
  have h₁ : Dd ∘ₗ f.toLinearMap ∈ Tan f ∅ := ⟨fun a b => by simp [f, hD.1], by simp⟩
  have h₂ : f.toLinearMap ∘ₗ d ∈ Tan f ∅ := ⟨fun a b => by simp [f, hd.1], by simp⟩
  refine LinearMap.congr_fun (Ser.tan_ext f h₁ h₂ (apply_X_eq_of_uT_map_eq (tan_one h₁) (tan_one h₂) ?_)) r
  calc (uT O D.K n).map ⇑(Dd ∘ₗ f.toLinearMap) = ((uT O D.K n).map f).map Dd := rfl
    _ = (uS O D.K n).dat.map Dd := by rw [map_data]
    _ = (uS O D.K n).dat.tw (algebraMap O _ ∘ ξ) := dat_tw (f := AlgHom.id O _) hD eD
    _ = ((uT O D.K n).map f).tw (algebraMap O _ ∘ ξ) := by rw [map_data]
    _ = ((uT O D.K n).tw (algebraMap O _ ∘ ξ)).map f := by
      rw [show ⇑f = ⇑(f : 𝕋 O D.K n →+* 𝒰 O D.K n) from rfl, dat_tw_map]
      congr 1; funext g; exact (f.commutes (ξ g)).symm
    _ = ((uT O D.K n).map d).map f := by rw [e]
    _ = (uT O D.K n).map ⇑(f.toLinearMap ∘ₗ d) := rfl

variable (hξ : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ g = 0)
include hξ

theorem twist_blockMap {b : ℕ} (hb : b + 2 * D.b ≤ n) (r : 𝔹 O D) : Dd (blockMap O D n b r) = 0 := by
  let f := blockMap O D n b
  have h₁ : Dd ∘ₗ f.toLinearMap ∈ Tan f ∅ := ⟨fun a c => by simp [f, hD.1], by simp⟩
  have ht : ∀ j, Dd ((uS O D.K n).t j) = 0 := fun j => congrArg (fun P => P.t j) eD
  have one := tan_one hD
  let K : Submonoid (𝒰 O D.K n) :=
    { carrier := {a | Dd a = 0}, one_mem' := one, mul_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq] at *; simp [hD.1, ha, hc] }
  have hy : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) i k, Dd (((uS O D.K n).c v g).y i k) = 0 := fun v g i k =>
    (congrArg (fun P => (P.c v g).y i k) eD).trans (by simp [Sol.tw, scalarTwistElement, hξ v v.2 g g.2])
  have hs : ∀ j, blockParameter₂ b (2 * D.b) (uS O D.K n).t j ∈ K := fun j => by
    simp only [blockParameter₂]; split
    · exact ht _
    · exact map_zero Dd
  have hw : ∀ i k, wt (blockParameter₂ b (2 * D.b) (uS O D.K n).t) i k ∈ K := fun i k => by
    refine Submonoid.prod_mem _ fun j _ => ?_
    split
    · exact hs j
    · exact one
  have hX : ∀ i, (Dd ∘ₗ f.toLinearMap) (Ser.X O i) = 0 := by
    have P := map_blockMap (O := O) (D := D) (n := n) hb
    rintro (_ | ⟨v, g, i⟩ | ⟨v, g, i, k⟩)
    · exact (congrArg Dd (congrArg (fun Q => Q.w) P)).trans (twist_w hD eD)
    · have e := congrArg (fun Q => Q.δ v g i) P
      simp [uB, Blk.of, Loc.block] at e
      have : Dd (f (Ser.X O (.δ v g i))) = Dd ((uS O D.K n).δ v g (sh b i)) := by
        rw [← e]; simp [f, one]
      refine this.trans ((congrArg (fun P => P.δ v g (sh b i)) eD).trans ?_)
      simp [Sol.tw, Par.tw, hξ v v.2 g g.2]
    · have e := congrArg (fun Q => Q.c v g i k) P
      simp [uB, Blk.of, Loc.block, Matrix.one_apply] at e
      refine (entry_eq (d' := 0) (tan_one h₁) rfl (a := i = k) ?_)
      simp only [LinearMap.zero_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_add]
      have : Dd ((if i = k then 1 else 0) + f (Ser.X O (.c v g i k))) = 0 := by
        rw [e]
        split
        · rw [toMat_apply]; exact K.mul_mem (hw i k) (hy v g _ _)
        · rw [Matrix.transpose_apply, toMat_apply]; exact K.mul_mem (hw k i) (hy v g _ _)
      simpa [apply_ite f, apply_ite Dd, one] using this
  exact LinearMap.congr_fun (Ser.tan_ext f h₁ (Tan f ∅).zero_mem fun i => by simpa using hX i) r

theorem twist_galois {b : ℕ} (hb : b + 2 * D.b ≤ n) {V : ℕ → Ideal (𝔹 O D)} {𝔶 : Ideal (𝒰 O D.K n)}
    (q : ((blk D b).locus 𝔶 S).IsPrime) (ht : ∀ r ∈ blockTriangularIdeal O D n b S, Dd r ∈ blockTriangularIdeal O D n b S) (m : ℕ) :
    ∀ r ∈ galois V 𝔶 b S m, Dd r ∈ galois V 𝔶 b S m := by
  refine tan_sat hD q fun r hr => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hr
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (ht x hx)) (Submodule.mem_sup_right ?_)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (show y ∈ Ideal.span (blockMap O D n b '' (V m : Set (𝔹 O D))) from hy)
  · rintro _ ⟨c, -, rfl⟩; simp [twist_blockMap hD eD hξ hb]
  · simp
  · intro x y _ _ a b; rw [map_add]; exact add_mem a b
  · intro c x hx a
    rw [smul_eq_mul, hD.1]
    simp only [AlgHom.id_apply]
    exact add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_right _ _ hx)

end ArtinAllFieldsProofs.VerticalErrorTwist
