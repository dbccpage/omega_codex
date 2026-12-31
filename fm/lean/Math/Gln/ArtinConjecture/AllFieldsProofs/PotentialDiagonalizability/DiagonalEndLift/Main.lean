import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.BreuilKisinBaseChange
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.Tuples
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.CoefficientChange
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.DiagonalEndLift.TupleReduction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalDatumLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {V V' : Type} [CommRing V] [IsDomain V] [CommRing V'] [IsDomain V']

theorem sol_map {N N' : ℕ} (S : SpecialFibreDatum V n N) (S' : SpecialFibreDatum V' n N') (f : V →+* V') (hf : Function.Injective f)
    (hφ : ∀ x, f (S.φ x) = S'.φ (f x)) (g : S'.J → S.J) (hg : ∀ ψ, g (S'.prev ψ) = S.prev (g ψ))
    (h : S.Tp V) (h' : S'.Tp V') (hm : ∀ ψ, S'.mat h' ψ = (S.mat h (g ψ)).map f) (hs : S.Sol h) : S'.Sol h' := by
  obtain ⟨G, hG⟩ := hs
  let F : FractionRing V →+* FractionRing V' := IsFractionRing.map (K := FractionRing V) (L := FractionRing V') hf
  have hF : ∀ x, F (algebraMap V _ x) = algebraMap V' _ (f x) := fun x => by
    simp [F, IsFractionRing.map]
  have hc : F.comp S.φF = S'.φF.comp F := IsLocalization.ringHom_ext (nonZeroDivisors V) (RingHom.ext fun x => by
    simp [SpecialFibreDatum.φF, F, IsFractionRing.map, hφ])
  refine ⟨fun ψ => Matrix.GeneralLinearGroup.map F (G (g ψ)), fun ψ => ?_⟩
  have e := congrArg (·.map F) (hG (g ψ))
  simp only [Matrix.map_mul] at e
  show ((G (g (S'.prev ψ))).val.map F).map S'.φF = (G (g ψ)).val.map F * _
  rw [hg, hm, show ((S.mat h (g ψ)).map f).map (algebraMap V' (FractionRing V')) =
    ((S.mat h (g ψ)).map (algebraMap V (FractionRing V))).map F by ext i j; simp [hF]]
  refine Eq.trans ?_ e
  ext i j
  simp only [Matrix.map_apply]
  exact (RingHom.congr_fun hc _).symm

end

variable {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]

theorem lam_sub {d N : ℕ} (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁) (st : Fin N → SgK B.𝒦 E × ℕ) (τ : SgK B.𝒦 E)
    (c : Fin d) : lamOfK n (stSub b st) (b (τ, c)) = lamOfK n st τ := by
  funext l
  simp only [lamOfK, stSub]
  refine Finset.card_bij' (fun k _ => k.divNat) (fun i _ => finProdFinEquiv (i, c)) ?_ ?_ ?_ ?_
  all_goals intro k hk
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hk ⊢
  · exact ⟨hk.1.1, hk.2⟩
  · have : (finProdFinEquiv (k, c)).divNat = k ∧ (finProdFinEquiv (k, c)).modNat = c :=
      Prod.mk.injEq _ _ _ _ ▸ finProdFinEquiv.symm_apply_apply (k, c)
    rw [this.1, this.2]; exact ⟨⟨hk.1, rfl⟩, hk.2⟩
  · rw [← hk.1.2]; exact finProdFinEquiv.apply_symm_apply k
  · exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (k, c))

set_option maxHeartbeats 1600000 in
theorem lift (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (ϖ₁ : OE E₁) (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x)
    (X₁ : DistinguishedElementData B₁.𝒦 E₁) (hEE : E ≤ E₁) (hK : B.𝒦 ≤ B₁.𝒦) {m : ℕ}
    (b : SgK B.𝒦 E × Fin (m + 1) ≃ SgK B₁.𝒦 E₁)
    (hS : SplittingBaseChangeData X X₁ hEE hK b) (e : ℕ) (hx : B₁.x ^ e = B.x) {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ)
    (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) (ρ : LRep p n)
    (hP : X.ExactPositionPoint st h) (hd : (X.sf n st).IsDiagonalChain w (X.red st h)) (hA : IsAttachedToBreuilKisinPoint B.M ϖ X st h ρ) :
    ∃ t : Fin (N * (m + 1) + 1) → GL (Fin n) (IntegersTensorAinf E₁), X₁.ExactPositionPoint (stSub b st) t ∧
      (X₁.sf n (stSub b st)).IsDiagonalChain (wSub hEE w) (X₁.red (stSub b st) t) ∧
      (X.IsUnbrokenTuple st (X.red st h) → X₁.IsUnbrokenTuple (stSub b st) (X₁.red (stSub b st) t)) ∧
      IsAttachedToBreuilKisinPoint B₁.M ϖ₁ X₁ (stSub b st) t ρ := by
  obtain ⟨hh, hsol, hex⟩ := hP
  obtain ⟨v₀, hv₀⟩ := hd
  obtain ⟨E', fd, hE', δ, H, hD, hR, hAt⟩ := hA
  obtain ⟨S, hSm⟩ := exists_subalgebra_breuilKisin B₁.𝒦 E₁ X₁.u0 X₁.u1
  choose v hv hv' hp using hS.prod
  rw [← hS.u] at hv hv'
  have hfr : ∀ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u, tensorAinfInclusion hEE r ∈ S := fun r hr => (hSm _).2
    (inclusion_mem_breuilKisinCoeffSubmodule hK hEE X.u0 X.u1 X₁.u0 X₁.u1 (e := e) (by rw [hS.u, hX, hx]) hr)
  let uv : Fin N → SpecialFibreComponents E₁ → (Fl p)ˣ := fun j ψ => Units.map (PadicHodge.red ψ).toRingHom.toMonoidHom (v (st j).1)
  let F : SpecialFibreComponents E₁ → Fin (N + 1) → Fin n → (Fl p)ˣ := fun ψ i l =>
    ∏ j ∈ (Finset.univ.filter fun j : Fin N => (j : ℕ) < i),
      if ((w (ψ.comp (inc hEE)) j)⁻¹ l : Fin n).val < (st j).2 then uv j ψ else 1
  have huv : ∀ j ψ, (uv j ψ).val ∈ X₁.S ∧ (uv j ψ)⁻¹.val ∈ X₁.S := fun j ψ =>
    ⟨X₁.redS ψ _ (hv _), X₁.redS ψ _ (hv' _)⟩
  have hF : ∀ ψ i l, (F ψ i l).val ∈ X₁.S := fun ψ i l => by
    simp only [F, Units.coe_prod]
    refine prod_mem fun j _ => ?_
    split_ifs
    · exact (huv j ψ).1
    · exact one_mem _
  have F0 : ∀ ψ l, F ψ 0 l = 1 := fun ψ l => by simp [F]
  have Fs : ∀ ψ (j : Fin N) l, F ψ j.succ l = F ψ j.castSucc l *
      if ((w (ψ.comp (inc hEE)) j)⁻¹ l : Fin n).val < (st j).2 then uv j ψ else 1 := fun ψ j l => by
    have : (Finset.univ.filter fun i : Fin N => (i : ℕ) < (j.succ : Fin (N + 1))) =
        insert j (Finset.univ.filter fun i : Fin N => (i : ℕ) < (j.castSucc : Fin (N + 1))) := by
      ext i; simp [Fin.ext_iff]; omega
    simp only [F, this]
    rw [Finset.prod_insert (by simp), mul_comm]
  have hR0 : ∀ (j : Fin N) (l : Fin n), ∃ R : (IntegersTensorAinf E₁)ˣ, R.val ∈ S ∧ R⁻¹.val ∈ S ∧
      ∀ ψ, PadicHodge.red ψ R.val = (F ψ j.castSucc (w (ψ.comp (inc hEE)) j l)).val := fun j l => by
    obtain ⟨r, hr, hr1⟩ := X₁.liftS (fun ψ => (F ψ j.castSucc (w (ψ.comp (inc hEE)) j l)).val) fun ψ => hF _ _ _
    obtain ⟨r', hr', hrr⟩ := X₁.unitS r hr fun ψ => by rw [hr1]; exact Units.isUnit _
    exact ⟨⟨r, r', hrr, (mul_comm _ _).trans hrr⟩, (hSm _).2 hr, (hSm _).2 hr', hr1⟩
  choose R hR1 hR2 hR3 using hR0
  let U : Fin N → Fin n → (IntegersTensorAinf E₁)ˣ := fun j l => if l.val < (st j).2 then v (st j).1 else 1
  let L : Fin N → GL (Fin n) (IntegersTensorAinf E₁) := fun j => dgU (fun l => R j l * U j l)
  let Q : Fin N → GL (Fin n) (IntegersTensorAinf E₁) := fun j => dgU (fun l => (R j l)⁻¹)
  let hi : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E₁) := fun i => Matrix.GeneralLinearGroup.map (tensorAinfInclusion hEE).toRingHom (h i)
  let t' : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E₁) := fun i =>
    (Fin.cons 1 L : Fin (N + 1) → _) i * hi i * (Fin.snoc Q 1 : Fin (N + 1) → _) i
  let t : Fin (N * (m + 1) + 1) → GL (Fin n) (IntegersTensorAinf E₁) :=
    Fin.cons (t' 0) fun k => if k.modNat = Fin.last m then t' k.divNat.succ else 1
  have g' : ∀ i, IsInvertibleOverSubalgebra S (t' i) := by
    intro i
    refine IsInvertibleOverSubalgebra.mul (IsInvertibleOverSubalgebra.mul ?_ ⟨fun a c => hfr _ (hh i a c).1, fun a c => hfr _ (hh i a c).2⟩) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using IsInvertibleOverSubalgebra.one
      · simp only [Fin.cons_succ, L]
        refine IsInvertibleOverSubalgebra.dgU _ (fun l => ?_) fun l => ?_
        · simp only [Units.val_mul, U]; refine mul_mem (hR1 j l) ?_
          split_ifs
          · exact (hSm _).2 (hv _)
          · exact one_mem S
        · simp only [mul_inv_rev, Units.val_mul, U]; refine mul_mem ?_ (hR2 j l)
          split_ifs
          · exact (hSm _).2 (hv' _)
          · simpa using one_mem S
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using IsInvertibleOverSubalgebra.one
      · simp only [Fin.snoc_castSucc, Q]
        exact IsInvertibleOverSubalgebra.dgU _ (fun l => hR2 j l) fun l => by simpa using hR1 j l
  have gt : ∀ K, IsInvertibleOverSubalgebra S (t K) := by
    intro K
    refine Fin.cases ?_ (fun k => ?_) K
    · simpa [t] using g' 0
    · simp only [t, Fin.cons_succ]
      split_ifs
      · exact g' _
      · exact IsInvertibleOverSubalgebra.one
  have ht : ∀ K a c, (t K).val a c ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u ∧ (t K)⁻¹.val a c ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u := fun K a c =>
    ⟨(hSm _).1 ((gt K).1 a c), (hSm _).1 ((gt K).2 a c)⟩
  have hmat : X₁.mat (stSub b st) t = (X.mat st h).map (tensorAinfInclusion hEE) := by
    show _ = (X.mat st h).map (tensorAinfInclusion hEE).toRingHom
    have e1 : (fun K => (t K).val) = (Fin.cons (t' 0).val fun k =>
        if k.modNat = Fin.last m then (t' k.divNat.succ).val else 1) := by
      funext K
      refine Fin.cases ?_ (fun k => ?_) K
      · simp [t]
      · simp only [t, Fin.cons_succ]; split_ifs <;> simp
    simp only [DistinguishedElementData.mat, e1, stSub]
    rw [tup_subdivision_eq_tup_Dm_prod m (fun i => (t' i).val) (fun i c => X₁.ξ (b ((st i).1, c))) (fun i => (st i).2), tupleProduct_map]
    simp only [partialDiagonal_map]
    have e2 : (fun i => (t' i).val) = fun i => (Fin.cons 1 (fun j => (L j).val) : Fin (N + 1) → _) i *
        (h i).val.map (tensorAinfInclusion hEE).toRingHom * (Fin.snoc (fun j => (Q j).val) 1 : Fin (N + 1) → _) i := by
      funext i
      simp only [t', Units.val_mul]
      congr 1
      · congr 1
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [e2, tuple_telescope 1 _ _ _ _ (fun j => Dm n ((tensorAinfInclusion hEE).toRingHom (X.ξ (st j).1)) (st j).2) ?_, one_mul]
    intro j
    simp only [L, Q, dgU, Dm, Matrix.diagonal_mul_diagonal, U, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hp]
    congr 1
    funext l
    split_ifs
    · rw [Units.val_mul]
      calc _ = ((R j l)⁻¹.val * (R j l).val) * ((v (st j).1).val * ∏ c, X₁.ξ (b ((st j).1, c))) := by ring
        _ = _ := by simp
    · simp
  have hold : ∀ ψ : SpecialFibreComponents E₁, (X.mat st h).map (PadicHodge.red (ψ.comp (inc hEE))) = (X₁.mat (stSub b st) t).map (PadicHodge.red ψ) := by
    intro ψ; rw [hmat]; ext a c; simp [reduction_tensorAinfInclusion]
  have hsfmat : ∀ ψ : SpecialFibreComponents E₁, ((X₁.sf n (stSub b st)).mat (X₁.red (stSub b st) t) ψ).map X₁.S.subtype =
      ((X.sf n st).mat (X.red st h) (ψ.comp (inc hEE))).map X.S.subtype := fun ψ => by
    rw [mat_sub X₁ _ _ ht, mat_sub X _ _ hh, hold]
  have hlam : ∀ σ : Sg E₁, liftLam (lamOfK n (stSub b st)) σ =
      liftLam (lamOfK n st) (σ.comp (IntermediateField.inclusion hEE)) := fun σ => by
    obtain ⟨τ₁, hτ⟩ := lies_ex hE₁ σ
    obtain ⟨⟨τ, c⟩, rfl⟩ := b.surjective τ₁
    rw [liftLam_eq _ hτ, lam_sub, liftLam_eq _ (τ := τ)]
    intro x
    exact (congrArg σ (AlgHom.congr_fun (hS.emb τ c) x).symm).trans (hτ (IntermediateField.inclusion hK x))
  refine ⟨t, ⟨ht, ?_, ?_⟩, ?_, fun hu => ?_, ?_⟩
  · refine sol_map (X.sf n st) (X₁.sf n (stSub b st)) (Subring.inclusion hS.S) (Subring.inclusion_injective _)
      (fun _ => rfl) (fun ψ => ψ.comp (inc hEE)) (fun ψ => AlgHom.ext fun _ => rfl) _ _ (fun ψ => ?_) hsol
    exact Matrix.map_injective (f := X₁.S.subtype) Subtype.val_injective (hsfmat ψ)
  · rw [hmat]; exact exact_move hEE _ _ hlam _ hex
  · refine ⟨fun ψ l => ⟨(F ψ (Fin.last N) l).val * (v₀ (ψ.comp (inc hEE)) l).1,
      mul_mem (hF _ _ _) (hS.S (v₀ (ψ.comp (inc hEE)) l).2)⟩, fun (ψ : SpecialFibreComponents E₁) K => ?_⟩
    refine Matrix.map_injective (f := X₁.S.subtype) Subtype.val_injective ?_
    show _ = (dgT (wSub hEE w ψ) _ K).map X₁.S.subtype
    have dmap : ∀ {T T' : Type} [CommRing T] [CommRing T'] {M : ℕ} (f : T →+* T') (w : Fin M → Equiv.Perm (Fin n))
        (v : Fin n → T) (i : Fin (M + 1)), (dgT w v i).map f = dgT w (fun l => f (v l)) i := by
      intro T T' _ _ M f w v i
      have hpm : ∀ s : Equiv.Perm (Fin n), (pm T s).map f = pm T' s := fun s => by
        ext a c; simp only [pm, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
      simp only [dgT, Matrix.map_mul, hpm]
      congr 1
      split_ifs <;> simp [Matrix.diagonal_map]
    rw [dmap]
    refine (red_val X₁ (stSub b st) t ht ψ K).trans ?_
    show _ = dgT (wSub hEE w ψ) (fun l => (F ψ (Fin.last N) l).val * (v₀ (ψ.comp (inc hEE)) l).1) K
    set φ := ψ.comp (inc hEE) with hφ
    have key : ∀ i, (t' i).val.map (PadicHodge.red ψ) =
        dgT (w φ) (fun l => (F ψ (Fin.last N) l).val * (v₀ φ l).1) i := by
      intro i
      rw [← diagonalTuple_conj (w φ) (fun l => ((v₀ φ l).1 : Fl p)) (F ψ) i]
      simp only [t', Units.val_mul]
      show Matrix.map _ (PadicHodge.red ψ).toRingHom = _
      rw [Matrix.map_mul, Matrix.map_mul]
      congr 1
      · congr 1
        · refine Fin.cases ?_ (fun j => ?_) i
          · simp [F0]
          · simp only [Fin.cons_succ, L, dgU, U, Fs]
            rw [Matrix.diagonal_map (map_zero _)]
            congr 1; funext l
            simp only [Function.comp, Units.val_mul, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hR3,
              Equiv.Perm.inv_def, Equiv.symm_apply_apply, ← hφ]
            congr 1
            split_ifs <;> simp [uv]
        · have := red_val X st h hh φ i
          rw [show (X.red st h φ i).val = _ from hv₀ φ i, dmap] at this
          refine Eq.trans ?_ this.symm
          ext a c; simp [hi, reduction_tensorAinfInclusion, hφ]
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp only [Fin.snoc_castSucc, Q, dgU, if_neg (Fin.castSucc_lt_last j).ne]
          rw [Matrix.diagonal_map (map_zero _)]
          congr 1; funext l
          have := hR3 j l ψ
          exact (Units.inv_eq_of_mul_eq_one_right (u := Units.map (PadicHodge.red ψ).toRingHom.toMonoidHom (R j l))
            (a := (F ψ j.castSucc (w φ j l))⁻¹.val) (by simp [this, hφ]))
    refine Eq.trans ?_ (diagonalTuple_subdivide m (w φ) (fun l => (F ψ (Fin.last N) l).val * (v₀ φ l).1) (fun i => (t' i).val.map (PadicHodge.red ψ)) key K)
    refine Fin.cases ?_ (fun k => ?_) K
    · simp [t]
    · simp only [t, Fin.cons_succ]; split_ifs <;> simp [Matrix.map_one]
  · refine isUnbrokenTuple_transfer X X₁ hEE hS.S st (stSub b st) _ _ hsfmat (fun i ψ => ?_) hu
    refine ⟨∏ τ, PadicHodge.red ψ (v τ).val ^ sLeast i (lamOfK n st τ), ?_⟩
    rw [← Equiv.prod_comp b (fun τ₁ => PadicHodge.red ψ (X₁.ξ τ₁) ^ sLeast i (lamOfK n (stSub b st) τ₁)),
      Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    simp only [lam_sub, Finset.prod_pow, ← mul_pow, ← map_prod, ← map_mul, ← hp, reduction_tensorAinfInclusion]
  · obtain ⟨E'', fd'', h₁, δ₁, H₁, a1, a2, a3⟩ :=
      dat_move hE hE₁ hEE hK hS.M _ _ hlam (X.mat st h) fd hE' δ H hD hR ρ hAt
    exact ⟨E'', fd'', h₁, δ₁, H₁, hmat ▸ a1, a2, a3⟩

end ArtinAllFieldsProofs.DiagonalDatumLift
