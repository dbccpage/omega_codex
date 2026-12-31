import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TraitReduction.Operators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TraitReduction.ReducedRepresentation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Perfectness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.ComplexesToMatrices
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} {𝔯 : Rings p W} {L L' k 𝔅 : Type} [Field L] [CharZero L] [Field L'] [CharZero L'] [Field k] [Ring 𝔅] [Algebra k 𝔅] (P : Step C 𝔯 n M) (x : 𝔯.Λ →+* L)

theorem Step.exists_inner (disc : (P.at_ x).disc ≠ 0) : ∃ (h : ℕ) (m : C.D.Ops (n + 1) C.S 𝔯.R →+* Matrix (Fin h) (Fin h) L),
    (∀ (a : StageRingProduct 𝔯.R) (T : C.D.Ops (n + 1) C.S 𝔯.R), m (fun i => a i • T i) = x (𝔯.x a) • m T) ∧ (∃ c, x c ≠ 0 ∧ ∀ T i j, x c * m T i j ∈ x.range) ∧
    ∀ (L' : Type) [Field L'] (j : L →+* L') (w : C.D.Ops (n + 1) C.S 𝔯.R →₀ L'), P.Drops (j.comp x) (evalLetters id (P.op _ ⊥) w) ↔ evalLetters id (fun T => (m T).map j) w = 0 := by
  classical
  let K0s : Subfield L := Subfield.closure (Set.range x)
  have hx : ∀ a, x a ∈ K0s := fun a => Subfield.subset_closure ⟨a, rfl⟩
  let x0 : 𝔯.Λ →+* K0s := x.codRestrict K0s hx
  let ι : K0s →+* L := K0s.subtype
  have : CharZero K0s := ι.charZero
  let D : Subring K0s := x0.range
  have : IsNoetherianRing D := by
    have : IsNoetherianRing 𝔯.Λ := ArtinSoluble.CA.IsCNL.isNoetherianRing
    exact isNoetherianRing_range x0
  have frac : ∀ z : K0s, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a := by
    intro z
    have hsub : Subring.closure (Set.range x) = x.range := by rw [← RingHom.coe_range]; exact Subring.closure_eq _
    obtain ⟨y, hy, w, hw, hyw⟩ := Subfield.mem_closure_iff.1 z.2
    rw [hsub] at hy hw
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hw
    by_cases hb : x b = 0
    · refine ⟨0, D.zero_mem, 1, D.one_mem, one_ne_zero, Subtype.ext ?_⟩
      change (z : L) * 1 = 0
      rw [← hyw, hb, div_zero, zero_mul]
    · refine ⟨x0 a, ⟨a, rfl⟩, x0 b, ⟨b, rfl⟩, fun e => hb (congrArg Subtype.val e), Subtype.ext ?_⟩
      change (z : L) * x b = x a
      rw [← hyw, div_mul_cancel₀ _ hb]
  let gD : StageRingProduct 𝔯.R →+* D := x0.rangeRestrict.comp 𝔯.x
  have le : ∀ b : Bool, C.D.faces n 1 C.S ∅ ≤ C.D.faces n 1 C.S {b} := fun b _ => allow_le _ _ (Set.empty_subset {b})
  let u : D := (p : D) * gD P.y.disc
  have hu : u ≠ 0 := by
    intro h0
    apply disc
    have hd : (P.at_ x).disc = x (𝔯.x P.y.disc) := by
      simp [Step.at_, Datum.disc, Datum.map, Sh.disc, map_prod, map_sub]
    have h1 := congrArg (fun t : D => ((t : K0s) : L)) h0
    have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have h2 : (p : L) * x (𝔯.x P.y.disc) = 0 := by simpa [u, gD, x0] using h1
    rw [hd]
    exact (mul_eq_zero.1 h2).resolve_left hp
  have betti : ∃ rk : ℤ →₀ ℕ, ∀ i, ∃ k, ArtinAllFields.OperatorCalculus.RankAt (RingHom.id D) (u ^ k • 𝟙 ((ArtinAllFields.OperatorCalculus.tens gD).cx.obj (ArtinAllFieldsProofs.ComplexesToMatrices.stageProductComplex P ⊥))) i (rk i) :=
    ArtinAllFieldsProofs.ComplexesToMatrices.exists_rankAt_stageProduct P x0.rangeRestrict
  obtain ⟨s, d, ρ, I, hadd, hmul, hl, hr, ⟨c0, hc0D, hc0, hden⟩, hsm, key⟩ := ArtinAllFieldsProofs.ComplexesToMatrices.bridge D frac gD (ArtinAllFieldsProofs.ComplexesToMatrices.stageProductComplex P ⊥) (ArtinAllFieldsProofs.ComplexesToMatrices.phi P ⊥)
    (ArtinAllFieldsProofs.ComplexesToMatrices.phi_add P ⊥) (ArtinAllFieldsProofs.ComplexesToMatrices.phi_mul P ⊥) (fun b => ArtinAllFieldsProofs.ComplexesToMatrices.stageProductComplex P (C.D.faces n 1 C.S {b}))
    (ArtinAllFieldsProofs.ComplexesToMatrices.stageProductComplex P (C.D.faces n 1 C.S ∅)) (fun b => ArtinAllFieldsProofs.ComplexesToMatrices.rho P (le b))
    (fun b => ArtinAllFieldsProofs.ComplexesToMatrices.phi P (C.D.faces n 1 C.S {b})) (ArtinAllFieldsProofs.ComplexesToMatrices.phi P (C.D.faces n 1 C.S ∅))
    (fun b => ArtinAllFieldsProofs.ComplexesToMatrices.phi_add P (C.D.faces n 1 C.S {b})) (fun b => ArtinAllFieldsProofs.ComplexesToMatrices.phi_mul P (C.D.faces n 1 C.S {b}))
    (fun b T => by exact ArtinAllFieldsProofs.ComplexesToMatrices.phi_rho P (le b) (fun i => ⟨ArtinAllFieldsProofs.ComplexesToMatrices.faces_supp {b} i, ArtinAllFieldsProofs.ComplexesToMatrices.faces_supp ∅ i⟩) T) u hu betti
  obtain ⟨h, m0, hermitianMatrix_smul_apply, ⟨c, hcD, hc, hcm⟩, hm⟩ := ArtinAllFieldsProofs.ComplexesToMatrices.exists_inner_alg d ρ hadd hmul I hl hr D frac c0 hc0D hc0 hden
  refine ⟨h, (RingHom.mapMatrix ι).comp m0, ?_, ?_, ?_⟩
  · intro a T
    have h1 : m0 (fun i => a i • T i) = ((gD a : D) : K0s) • m0 T := hermitianMatrix_smul_apply T _ _ (hsm T _ a (ArtinAllFieldsProofs.ComplexesToMatrices.phi_smul P ⊥ a T))
    simp only [RingHom.comp_apply, h1]
    ext i j
    simp [RingHom.mapMatrix_apply]
    exact Or.inl rfl
  · obtain ⟨c', rfl⟩ := hcD
    refine ⟨c', fun e => hc (Subtype.ext e), fun T i j => ?_⟩
    obtain ⟨q, hq⟩ := hcm T i j
    exact ⟨q, by simpa [ι, x0, RingHom.mapMatrix_apply] using congrArg Subtype.val hq⟩
  · intro L' _ j w
    have hg : (j.comp x).comp 𝔯.x = (j.comp ι).comp (D.subtype.comp gD) := RingHom.ext fun _ => rfl
    refine Iff.trans ?_ ((key L' (j.comp ι) _ hg w).trans ((hm L' (j.comp ι) w).trans (Eq.congr_left ?_)))
    · exact Iff.intro (fun H e he => H e (fun b _ k v => he b k v)) (fun H e he => H e (fun b k v => he b (le b) k v))
    · rfl

theorem Step.exists_trait (f : 𝔯.Λ →+* k) (ch : (p : k) = 0) (disc : (P.at_ f).disc ≠ 0) (under : RingHom.ker x ≤ RingHom.ker f) {v : DeepModulusLetter C.S 𝔯.Λ → 𝔅} (inner : P.Inner x x f v)
    {z : List (DeepModulusLetter C.S 𝔯.Λ) →₀ k} (hz : ¬ IsNilpotent (evalWords id v z)) :
    ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : ArtinSoluble.CA.IsCNL 𝔒) (_ : CharZero 𝔒) (g : 𝔯.Λ →+* 𝔒) (j : k →+* ResidueField 𝔒)
      (h : ℕ) (v' : _ → Matrix (Fin h) (Fin h) (ResidueField 𝔒)), RingHom.ker g = RingHom.ker x ∧ (∀ a, residue 𝔒 (g a) = j (f a)) ∧
      P.Inner ((algebraMap 𝔒 (FractionRing 𝔒)).comp g) (algebraMap 𝔒 _) (residue 𝔒) v' ∧ ¬ IsNilpotent (evalWords j v' z) := by
  classical
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  let x₀ : 𝔯.Λ →+* FractionRing (𝔯.Λ ⧸ RingHom.ker x) :=
    (algebraMap (𝔯.Λ ⧸ RingHom.ker x) (FractionRing (𝔯.Λ ⧸ RingHom.ker x))).comp (Ideal.Quotient.mk (RingHom.ker x))
  let ιL : FractionRing (𝔯.Λ ⧸ RingHom.ker x) →+* L := IsFractionRing.lift (RingHom.kerLift_injective x)
  have hιL : ιL.comp x₀ = x := RingHom.ext fun a => by
    simp only [x₀, ιL, RingHom.comp_apply, IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
  have : CharZero (FractionRing (𝔯.Λ ⧸ RingHom.ker x)) := RingHom.charZero ιL
  have hx₀ : ∀ a, x₀ a = 0 ↔ x a = 0 := fun a => by
    rw [show x a = ιL (x₀ a) from (RingHom.congr_fun hιL a).symm, map_eq_zero_iff _ ιL.injective]
  have disc₀ : (P.at_ x₀).disc ≠ 0 := by
    rw [ArtinAllFieldsProofs.TraitOperators.disc_at]; intro h0
    rw [ArtinAllFieldsProofs.TraitOperators.disc_at] at disc
    exact disc (RingHom.mem_ker.1 (under (RingHom.mem_ker.2 ((hx₀ _).1 h0))))
  obtain ⟨h, m, -, ⟨c, hc0, hc⟩, hiff⟩ := P.exists_inner x₀ disc₀
  have key : ∀ (L' : Type) [Field L'] (j : FractionRing (𝔯.Λ ⧸ RingHom.ker x) →+* L') (y : 𝔯.Λ →+* L'), j.comp x₀ = y →
      ∀ w : C.D.Ops (n + 1) C.S 𝔯.R →₀ L', P.Drops y (evalLetters id (P.op y ⊥) w) ↔ evalLetters id (fun T => (m T).map j) w = 0 := by
    intro L' _ j y hy w; subst hy; exact hiff L' j w
  let κ : DeepModulusLetter C.S 𝔯.Λ → C.D.Ops (n + 1) C.S 𝔯.R := fun ν => C.katz 𝔯 _ ν.l
  let M : DeepModulusLetter C.S 𝔯.Λ → Matrix (Fin h) (Fin h) (FractionRing (𝔯.Λ ⧸ RingHom.ker x)) := fun ν => m (κ ν)
  have hMw : ∀ w : List (DeepModulusLetter C.S 𝔯.Λ), (w.map M).prod = m ((w.map κ).prod) := fun w => by
    rw [map_list_prod, List.map_map]; rfl
  have hevl : ∀ (L' : Type) [Field L'] (O : Type) [CommRing O] (j : FractionRing (𝔯.Λ ⧸ RingHom.ker x) →+* L')
      (a : O →+* L') (Q : List (DeepModulusLetter C.S 𝔯.Λ) →₀ O),
      evalLetters id (fun T => (m T).map j) (Q.sum fun w c => Finsupp.single (w.map κ).prod (a c)) = evalWords a (fun ν => (M ν).map j) Q := by
    intro L' _ O _ j a Q
    unfold evalLetters evalWords
    rw [Finsupp.sum_sum_index (by simp) (by intros; simp [add_smul])]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [Finsupp.sum_single_index (by simp), id]
    show _ • (m (List.map κ w).prod).map j = _
    rw [← hMw, ← RingHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl
  have rt : ∀ Q : List (DeepModulusLetter C.S 𝔯.Λ) →₀ 𝔯.Λ, evalWords x₀ M Q = 0 → evalWords f v Q = 0 := by
    intro Q hQ
    apply inner Q
    rw [ArtinAllFieldsProofs.TraitOperators.wordEval_op_eq_operatorCombination P x x κ Q, key L ιL x hιL, hevl L 𝔯.Λ ιL x Q]
    have e := ArtinAllFieldsProofs.TraitOperators.wordEval_comp_hom ιL.mapMatrix x₀ ιL (fun c X => by ext; simp) M Q
    rw [hQ, map_zero] at e
    rw [← e]; congr 1; funext a; exact (RingHom.congr_fun hιL a).symm
  have hc' : c ∉ RingHom.ker x := fun hm => hc0 ((hx₀ c).2 (RingHom.mem_ker.1 hm))
  have hden : ∀ (w : List (DeepModulusLetter C.S 𝔯.Λ)) i j, ∃ a : 𝔯.Λ, x₀ a = x₀ c * (w.map M).prod i j := fun w i j => by
    obtain ⟨a, ha⟩ := hc ((w.map κ).prod) i j
    exact ⟨a, by rw [hMw]; exact ha⟩
  obtain ⟨𝔒, i1, i2, i3, i4, g, j, ι𝔒, h', v', hkerg, hres, hι, hRT, hnil⟩ :=
    ArtinAllFieldsProofs.TraitOperators.exists_rep (p := p) (RingHom.ker x) f ch M v rt z hz c hc' hden
  have : CharZero (FractionRing 𝔒) := charZero_of_injective_ringHom ι𝔒.injective
  refine ⟨𝔒, i1, i2, i3, i4, RingHom.charZero (algebraMap 𝔒 (FractionRing 𝔒)), g, j, h', v', hkerg, hres, ?_, hnil⟩
  intro Q hQ
  apply hRT Q
  rw [ArtinAllFieldsProofs.TraitOperators.wordEval_op_eq_operatorCombination P _ (algebraMap 𝔒 (FractionRing 𝔒)) κ Q, key _ ι𝔒 _ hι, hevl] at hQ
  exact hQ

end ArtinAllFields.EF.BlockStep₂
