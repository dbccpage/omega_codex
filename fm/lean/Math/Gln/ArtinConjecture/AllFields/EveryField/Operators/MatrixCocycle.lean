import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CocycleInBasis
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

theorem Tm.exists_addChar (ι : ℂ →+* ℂ_[p]) {j : ℕ} (h : j.Prime) (cop : ¬ p ∣ j) : ∃ e : AddChar ℚ (Witt p), ∀ x, e x = 1 ↔ ¬ j ∣ x.den := by
  let Z : AddSubgroup ℚ := (Int.castAddHom ℚ).range
  have mem (n : ℕ) (x : ℚ) : n • x ∈ Z → x.den ∣ n := fun ⟨z, e⟩ => by
    rcases eq_or_ne n 0 with rfl | n0
    · exact dvd_zero _
    rw [show x = Rat.divInt z n by simp_all [Rat.divInt_eq_div, -Rat.divInt_ofNat]]
    exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
  let B : AddSubgroup ℚ :=
    { carrier := {x | ¬ j ∣ x.den}, zero_mem' := h.not_dvd_one, neg_mem' := id, add_mem' := fun a b d => h.not_dvd_mul a b (d.trans (Rat.add_den_dvd ..)) }
  have sp (x : ℚ) : ∃ y ∈ ArtinSoluble.L.Op.away j Z, x - y ∈ B := by
    obtain ⟨z, e, c, a, b⟩ := ArtinSoluble.L.Op.Tm.Full.split (Q := Z) (fun x => ⟨x.den, x.den_nz, x.num, by simp⟩) j x
    exact ⟨_, a, fun d => h.coprime_iff_not_dvd.1 c (d.trans (mem _ _ b))⟩
  choose f a b using sp
  let E : AddChar ℚ ℂ_[p] := ⟨fun x => ι (Complex.exp (x * (2 * Real.pi * Complex.I))), by simp, by simp [add_mul, Complex.exp_add]⟩
  have one (x) : E x = 1 ↔ x ∈ Z := (map_eq_one_iff ι ι.injective).trans (Complex.exp_eq_one_iff.trans (exists_congr fun n => by
    rw [mul_left_inj' Complex.two_pi_I_ne_zero, eq_comm]; norm_cast))
  have ker {x} (m : x ∈ ArtinSoluble.L.Op.away j Z) : E x = 1 ↔ x ∈ B := (one x).trans ⟨by rintro ⟨n, rfl⟩; exact h.not_dvd_one, fun d =>
    m.elim fun n m => ⟨_, (Rat.den_eq_one_iff _).1 ((h.coprime_pow_of_not_dvd d).eq_one_of_dvd (mem _ _ m))⟩⟩
  have key (x) : E (f x) = 1 ↔ x ∈ B := by rw [ker (a x), ← B.add_mem_cancel_left (b x), sub_add_cancel]
  refine ⟨⟨fun x => ⟨E (f x), Subring.le_topologicalClosure _ (Subring.subset_closure ?_)⟩, Subtype.ext ((key 0).2 B.zero_mem), fun x y => Subtype.ext ?_⟩,
    fun x => Subtype.ext_iff.trans (key x)⟩
  · obtain ⟨n, m⟩ := a x
    exact ⟨j ^ n, mt (Fact.out : p.Prime).dvd_of_dvd_pow cop, (E.map_nsmul_eq_pow ..).symm.trans ((one _).2 m)⟩
  · have := (ker (sub_mem (a (x + y)) (add_mem (a x) (a y)))).2 (by convert sub_mem (add_mem (b x) (b y)) (b (x + y)) using 1; ring)
    rw [E.map_sub_eq_div, E.map_add_eq_mul] at this
    exact eq_of_div_eq_one this

omit [Fintype P] [DecidableEq P] [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] in
theorem Tm.complex (_ : ArtinSoluble.L.Op.Frame Q K 𝒦) : IsTotallyComplex K := ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.1 fun h => by
  obtain ⟨x, d, m, e⟩ := Q.two
  have := sq_nonneg ((InfinitePlace.embedding_of_isReal h).comp (algebraMap k K) x)
  rw [← map_pow, e, map_neg, map_natCast] at this
  simp_all⟩

variable (F) in
theorem exists_stage (𝔭 : Periods Q) (X : ArtinSoluble.L.Op.Frame Q K 𝒦) {s μ} (eis : Q.IsEis s (𝔭.Ω s) μ) {j : ℕ} (h : j.Prime) (ne : j ≠ p) :
    ∃ 𝔰 : Stage Q K F, 𝔰.𝔭 = 𝔭 ∧ 𝔰.X = X ∧ 𝔰.j = j ∧ 𝔰.s = s ∧ 𝔰.μ = μ := by
  have cop : ¬ p ∣ j := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out h).1 d).symm
  obtain ⟨e, he⟩ := Tm.exists_addChar Q.ι h cop
  have B (N) : Module.Basis (Idx F N) k (SquareMatrix₁₃ N K) := (Matrix.stdBasis K _ _ |> (Module.finBasis k K).smulTower).reindex
    (Fintype.equivOfCardEq (by simp [Tm.finrank_k F X, Finset.sum_mul]))
  choose ρ hρ using fun N => ArtinSoluble.L.Op.ZetaOperatorExistence.exists_rep (B N)
  choose! κ hκ using fun N (h : N ≠ 0) => haveI : NeZero N := ⟨h⟩; haveI := Tm.nonempty_idx F N X; eis.exists_kernel (J := Idx F N) ⟨j, j, dvd_rfl, cop⟩
  exact ⟨⟨𝔭, s, μ, eis, X, j, h, cop, e, he, B, κ, hκ, fun N => (ρ N).comp ((MonoidHom.snd _ _).prod (.fst _ _)), fun N γ => hρ N γ.swap⟩, rfl, rfl, rfl, rfl, rfl⟩

namespace Stage
open Tm
open ArtinSoluble.L.Op (subs)
open ArtinSoluble.L.Op.ZetaOperatorConstruction (ex_comb ex_zero cob_ex ex_smul exists_rep)
variable (𝔰 : Stage Q K F) {t : List (MatrixSiteVertex k K N)} {φ φ' : SquareMatrix₁₃ N K → Witt p}

include 𝔰 in
variable (N) in
theorem card_idx : Fintype.card (Idx F N) = dimX K N := by
  have := Tm.complex 𝔰.X
  have e := (IsTotallyComplex.finrank K).symm.trans (𝔰.X.finrank_eq F)
  rw [dimX, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, mul_left_cancel₀ two_ne_zero e]
  simp [Finset.sum_mul, mul_assoc]

variable (N) in
theorem exists_act : ∃ ρ : Representation (Witt p) (GeneralLinearOver K N × GeneralLinearOver K N) (Dual F N), ∀ γ, ⇑(ρ γ) = 𝔰.act γ := 
  ⟨⟨⟨fun γ => ⟨⟨𝔰.act γ, fun _ _ => val_ext fun _ => by simp only [val_act, map_add]⟩, fun _ _ => val_ext fun _ => by simp only [val_act, map_smul]; rfl⟩,
    LinearMap.ext fun _ => val_ext fun _ => by simp [val_act, 𝔰.X.mulMat_one, 𝔈.pull_one]⟩, fun _ _ => LinearMap.ext fun _ => val_ext fun _ => by
      simp [val_act, 𝔰.X.mulMat_mul, 𝔈.pull_mul, 𝔰.X.isUnit_mulMat]⟩, fun _ => rfl⟩

theorem curveCocycle_lin (h : Good 𝔰.cut (subs Prod.snd t) φ) (h' : Good 𝔰.cut (subs Prod.snd t) φ') (c : Witt p) : 𝔰.curveCocycle t (c • φ + φ') = c • 𝔰.curveCocycle t φ + 𝔰.curveCocycle t φ' := by
  rw [curveCocycle_eq 𝔰 h, curveCocycle_eq 𝔰 h', curveCocycle_eq 𝔰 (φ := c • φ + φ') ((h.map (.mulLeft c)).add h')]
  funext α
  simpa [comp_def] using ex_comb (isK N 𝔰).1 (isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis N))
    (fun i => good_map_vertex_basis (φ := cond i φ φ') (t := t) (by cases i <;> assumption) (𝔰.basis N) (𝔰.ρ N)) (.id _ _) (cond · c 1) α

theorem curveCocycle_zero (h : Good 𝔰.cut (subs Prod.snd t) φ) (z : t.length ≠ dimX K N ∨ ⨅ v ∈ t, v.2 ≠ ⊥) : 𝔰.curveCocycle t φ = 0 := by
  refine (curveCocycle_eq 𝔰 h).trans (funext (ex_zero (isK N 𝔰).1 (isUnit_matrixInBasis_coordVector ..) (good_map_vertex_basis h _ _) ?_))
  refine z.elim (fun z => (isK N 𝔰).deg _ (by rwa [List.length_map, 𝔰.card_idx N])) fun z => (isK N 𝔰).rel _ ?_
  refine ne_bot_of_le_ne_bot ((Submodule.map_ne_bot_iff (e := (𝔰.basis N).equivFun)).2 z) (le_sInf ?_)
  rw [ArtinSoluble.L.Op.Ker.subs_map_eq_subs_comp]
  exact Set.forall_mem_image.2 fun v m => Submodule.map_mono (iInf₂_le v m)

theorem curveCocycle_closed (h : Good 𝔰.cut (subs Prod.snd t) φ) : cob (𝔰.curveCocycle · φ) t = 0 := by
  refine funext fun α => (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => Witt p) α) _ _).trans (.trans ?_ (cob_ex (isK N 𝔰) (isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis N)) (good_map_vertex_basis h (𝔰.basis N) (𝔰.ρ N)) α))
  rw [ArtinSoluble.Z.K.cob_map]
  exact ArtinSoluble.Z.K.cob_congr fun s l _ => congrFun (curveCocycle_eq 𝔰 (h.mono le_rfl (Set.image_mono fun _ h => l h))) α

omit [NeZero N] in
theorem good_act (h : Good 𝔰.cut (subs Prod.snd t) φ) (γ) : Good 𝔰.cut (subs Prod.snd (t.map (MatrixSiteVertex.act γ))) fun l => φ (γ.2⁻¹.val * l * γ.1.val) := by
  let e : SquareMatrix₁₃ N K ≃ₗ[k] SquareMatrix₁₃ N K := ⟨.mulLeftRight k (γ.2.val, γ.1⁻¹.val), fun l => γ.2⁻¹.val * l * γ.1.val, fun l => by simp [mul_assoc, -coe_units_inv],
    fun l => by simp [mul_assoc, -coe_units_inv]⟩
  refine (h.comp e.symm).mono le_rfl ?_
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨v, m', rfl⟩ := List.mem_map.1 m
  exact ⟨_, ⟨v, m', rfl⟩, (Submodule.map_equiv_eq_comap_symm e _).symm⟩

theorem curveCocycle_act (h : Good 𝔰.cut (subs Prod.snd t) φ) (γ) : 𝔰.curveCocycle (t.map (MatrixSiteVertex.act γ)) (fun l => φ (γ.2⁻¹.val * l * γ.1.val)) = 𝔰.act γ (𝔰.curveCocycle t φ) := by
  have g := good_act 𝔰 h γ
  have v : (t.map (MatrixSiteVertex.act γ)).map (vx (𝔰.basis N) (𝔰.ρ N)) = (t.map (vx (𝔰.basis N) (𝔰.ρ N))).map (𝔰.ρ N γ • ·) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun v _ => ArtinSoluble.L.Op.FramedVertex.ext (map_mul ..) ((Submodule.map_comp ..).symm.trans (.trans ?_ (Submodule.map_comp ..)))
    exact congrArg (v.2.map ·) (LinearMap.ext fun l => (𝔰.ρ_eq N γ l).symm)
  have u := isUnit_matrixInBasis_coordVector F 𝔰.X (𝔰.basis N)
  have u' : IsUnit (𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹)) := 𝔰.X.isUnit_mulMat ..
  have c : mx (cv F 𝔰.X) (𝔰.basis N) * (𝔰.ρ N γ).val.map Q.e = 𝔰.X.mulMat F (rat γ.2) (rat γ.1⁻¹) * mx (cv F 𝔰.X) (𝔰.basis N) :=
    ext_rat Q.e ((𝔰.basis N).equivFun.surjective.forall.2 fun l => by
      simp only [← mulVec_mulVec, map_mulVec', matrixInBasis_mulVec, 𝔰.ρ_eq, LinearEquiv.symm_apply_apply, mulMat_mulVec_coordVector])
  obtain ⟨n, ψ, r, gd, e⟩ := exists_rep (good_map_vertex_basis h (𝔰.basis N) (𝔰.ρ N))
  have e' : (fun x => ((fun l => φ (γ.2⁻¹.val * l * γ.1.val)) ∘ (𝔰.basis N).equivFun.symm) ((𝔰.ρ N γ).val *ᵥ x)) = φ ∘ (𝔰.basis N).equivFun.symm :=
    funext ((𝔰.basis N).equivFun.surjective.forall.2 fun l => by
      simp only [𝔰.ρ_eq, Function.comp_apply, LinearEquiv.symm_apply_apply, mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left])
  rw [curveCocycle_eq 𝔰 g, curveCocycle_eq 𝔰 h, v, funext (ex_smul (isK N 𝔰).1 u _ (v ▸ good_map_vertex_basis g _ _)), e', e, c]
  refine val_ext fun x => ?_
  rw [val_act, val_ex (isK N 𝔰).1 u gd, val_ex (isK N 𝔰).1 (u'.mul u) gd, 𝔈.pull_mul u' u]; rfl

end ArtinAllFields.EF.Op.Stage
