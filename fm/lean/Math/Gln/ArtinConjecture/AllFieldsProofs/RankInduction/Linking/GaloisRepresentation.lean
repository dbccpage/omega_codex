import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.BaseModule
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.SelmerLifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingAlgebra.CoordinateMatrix
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingAlgebra.BlockProjection
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LinkingAlgebra.UnitHomomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ}
  {𝔶 : Ideal (𝒰 O D.K n)}

abbrev xk (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime] : Sol D.K n (Kap 𝔶) := (uS O D.K n).map (toKap 𝔶)

def xAlg (𝔶 : Ideal (𝒰 O D.K n)) [𝔶.IsPrime] (g : D.K.G) : MatrixVectorAlgebra n (Kap 𝔶) :=
  MatrixVectorAlgebra.mk ((xk 𝔶).x g).y fun j => ((xk 𝔶).x g).e j * tail j ((xk 𝔶).x g⁻¹).y

theorem xAlg_one [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) : xAlg 𝔶 1 = 1 := by
  obtain ⟨S₀, hS⟩ := h.level
  have hs0 : sols O n S₀.1 ≤ 𝔶 := le_trans (le_trans le_sup_left le_sup_left) hS
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_of_surjective_of_nontrivial (factor hs0) (factor_surjective hs0)
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  have hP : IsSol S₀.1 ((uS O D.K n).map (mkₐ O 𝔶)) := (sols_le_ker (mkₐ O 𝔶)).1 (hs0.trans (mkₐ_ker O 𝔶).ge)
  have t0 : ((uS O D.K n).map (mkₐ O 𝔶)).t = 0 := funext fun j => eq_zero_iff_mem.2
    (hS <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))
  have hx := ArtinAllFieldsProofs.ComplementaryBlockProjection.hom_map ((uS O D.K n).map (mkₐ O 𝔶)).x (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) hP.rep.one
    (fun g g' => by rw [hP.rep.mul, t0])
  have e : ∀ g, (xk 𝔶).x g = (((uS O D.K n).map (mkₐ O 𝔶)).x g).map (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := fun g => rfl
  have h1 : (xk 𝔶).x 1 = 1 := by rw [e]; exact hx.1
  have hm : ∀ g g', (xk 𝔶).x (g * g') = groupLaw₂ 0 ((xk 𝔶).x g) ((xk 𝔶).x g') := fun g g' => by rw [e, e, e]; exact hx.2 g g'
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.algOf_one (xk 𝔶).x h1
theorem xAlg_mul [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) (g g' : D.K.G) :
    xAlg 𝔶 (g * g') = xAlg 𝔶 g * xAlg 𝔶 g' := by
  obtain ⟨S₀, hS⟩ := h.level
  have hs0 : sols O n S₀.1 ≤ 𝔶 := le_trans (le_trans le_sup_left le_sup_left) hS
  have : IsCNL (𝒰 O D.K n ⧸ 𝔶) := isCNL_of_surjective_of_nontrivial (factor hs0) (factor_surjective hs0)
  have : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have : IsLocalHom (mkₐ O 𝔶) := ⟨(IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔶) mk_surjective).map_nonunit⟩
  have hP : IsSol S₀.1 ((uS O D.K n).map (mkₐ O 𝔶)) := (sols_le_ker (mkₐ O 𝔶)).1 (hs0.trans (mkₐ_ker O 𝔶).ge)
  have t0 : ((uS O D.K n).map (mkₐ O 𝔶)).t = 0 := funext fun j => eq_zero_iff_mem.2
    (hS <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))
  have hx := ArtinAllFieldsProofs.ComplementaryBlockProjection.hom_map ((uS O D.K n).map (mkₐ O 𝔶)).x (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) hP.rep.one
    (fun g g' => by rw [hP.rep.mul, t0])
  have e : ∀ g, (xk 𝔶).x g = (((uS O D.K n).map (mkₐ O 𝔶)).x g).map (algebraMap (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) := fun g => rfl
  have h1 : (xk 𝔶).x 1 = 1 := by rw [e]; exact hx.1
  have hm : ∀ g g', (xk 𝔶).x (g * g') = groupLaw₂ 0 ((xk 𝔶).x g) ((xk 𝔶).x g') := fun g g' => by rw [e, e, e]; exact hx.2 g g'
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.algOf_mul (xk 𝔶).x h1 hm g g'

def xRep [𝔶.IsPrime] (h : IsBase A 𝔶) {S : D.K.Lev} (hs : sols O n S ≤ 𝔶) : D.K.G →* MatrixVectorAlgebra n (Kap 𝔶) :=
  ⟨⟨xAlg 𝔶, xAlg_one h hs⟩, xAlg_mul h hs⟩

instance decidablePred_inCutBlock (C : Cut n) : DecidablePred (InCutBlock C) := fun i => by unfold InCutBlock; infer_instance

section Reps
variable (C : Cut n) {k : Type} [Field k]

abbrev EntryCentralTwistIndex (n : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ (Fin n ⊕ Unit)
def coord (q : MatrixVectorAlgebra n k × k) : EntryCentralTwistIndex n → k
  | .inl il => q.1.y il.1 il.2
  | .inr (.inl j) => q.1.u j
  | .inr (.inr _) => q.2
def basisV : EntryCentralTwistIndex n → MatrixVectorAlgebra n k × k
  | .inl il => (MatrixVectorAlgebra.e il.1 il.2, 0)
  | .inr (.inl j) => (MatrixVectorAlgebra.z j, 0)
  | .inr (.inr _) => (0, 1)
def adL (x : MatrixVectorAlgebra n k) (q : MatrixVectorAlgebra n k × k) : MatrixVectorAlgebra n k × k := (x * q.1 * Ring.inverse x, q.2)
def adMat (x : MatrixVectorAlgebra n k) : Matrix (EntryCentralTwistIndex n) (EntryCentralTwistIndex n) k := Matrix.of fun a b => coord (adL x (basisV b)) a

def edgeIndex : Fin n := ⟨C.edge, by have := C.sum; cases h : C.first <;> simp [Cut.edge, h] <;> omega⟩

abbrev IxH : Type := {il : Fin (n + 1) × Fin (n + 1) // ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2)} ⊕ (Unit ⊕ Unit)
abbrev IxB : Type := {il : Fin (n + 1) × Fin (n + 1) // (InCutBlock C il.1 ↔ InCutBlock C il.2)} ⊕ {j : Fin n // j ≠ edgeIndex C}

def coordH (q : MatrixVectorAlgebra n k × k) : IxH C → k
  | .inl il => q.1.y il.1.1 il.1.2
  | .inr (.inl _) => q.1.u (edgeIndex C)
  | .inr (.inr _) => q.2
def basisH : IxH C → MatrixVectorAlgebra n k × k
  | .inl il => (MatrixVectorAlgebra.e il.1.1 il.1.2, 0)
  | .inr (.inl _) => (MatrixVectorAlgebra.z (edgeIndex C), 0)
  | .inr (.inr _) => (∑ i : Fin (n + 1), if InCutBlock C i then 0 else MatrixVectorAlgebra.e i i, 1)
def coordB (q : MatrixVectorAlgebra n k × k) : IxB C → k
  | .inl il => q.1.y il.1.1 il.1.2 - if il.1.1 = il.1.2 ∧ ¬ InCutBlock C il.1.1 then q.2 else 0
  | .inr j => q.1.u j.1
def basisB : IxB C → MatrixVectorAlgebra n k × k
  | .inl il => (MatrixVectorAlgebra.e il.1.1 il.1.2, 0)
  | .inr j => (MatrixVectorAlgebra.z j.1, 0)

def hMat (x : MatrixVectorAlgebra n k) : Matrix (IxH C) (IxH C) k := Matrix.of fun a b => coordH C (adL x (basisH C b)) a
def bMat (x : MatrixVectorAlgebra n k) : Matrix (IxB C) (IxB C) k := Matrix.of fun a b => coordB C (adL x (basisB C b)) a

theorem adMat_one : adMat (1 : MatrixVectorAlgebra n k) = 1 := by
  let cLV : (MatrixVectorAlgebra n k × k) →ₗ[k] (EntryCentralTwistIndex n → k) :=
    { toFun := coord, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hδV : ∀ b, cLV (basisV b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨i, l⟩ | j | u <;> rcases b with ⟨i', l'⟩ | j' | u' <;>
      simp [cLV, coord, basisV, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have hinjV : ∀ q ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), ∀ q' ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), cLV q = cLV q' → q = q' := by
    intro q _ q' _ h
    exact Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => congrFun h (.inl (i, l))) fun j => congrFun h (.inr (.inl j)))
      (congrFun h (.inr (.inr ())))
  have eV : ∀ z, adMat z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLV basisV (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  rw [eV, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_one]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_one cLV basisV hδV
theorem adMat_mul (x y : MatrixVectorAlgebra n k) (hx : IsUnit x) (hy : IsUnit y) : adMat (x * y) = adMat x * adMat y := by
  let cLV : (MatrixVectorAlgebra n k × k) →ₗ[k] (EntryCentralTwistIndex n → k) :=
    { toFun := coord, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hδV : ∀ b, cLV (basisV b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨i, l⟩ | j | u <;> rcases b with ⟨i', l'⟩ | j' | u' <;>
      simp [cLV, coord, basisV, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have hinjV : ∀ q ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), ∀ q' ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), cLV q = cLV q' → q = q' := by
    intro q _ q' _ h
    exact Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => congrFun h (.inl (i, l))) fun j => congrFun h (.inr (.inl j)))
      (congrFun h (.inr (.inr ())))
  have eV : ∀ z, adMat z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLV basisV (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  rw [eV, eV, eV, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_mul x y hx hy]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_comp cLV basisV ⊤ (fun _ => Submodule.mem_top) hδV hinjV _ _ (fun _ _ => Submodule.mem_top)
theorem hMat_one : hMat C (1 : MatrixVectorAlgebra n k) = 1 := by
  let cLH : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxH C → k) :=
    { toFun := coordH C, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hE : basisH C (.inr (.inr ())) = (ArtinAllFieldsProofs.ComplementaryBlockProjection.idO (InCutBlock C), (1 : k)) := by
    simp only [basisH, ArtinAllFieldsProofs.ComplementaryBlockProjection.sum_ite_e_eq_idO]
  have hδH : ∀ b, cLH (basisH C b) = Pi.single b 1 := by
    intro b; funext a
    rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨⟩ | ⟨⟩
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;>
        simp [cLH, coordH, basisH, MatrixVectorAlgebra.e, Matrix.single_apply, Pi.single_apply, eq_comm]
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;> simp [cLH, coordH, basisH, MatrixVectorAlgebra.z, Pi.single_apply]
    · rw [hE]
      rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩
      · have hne : i ≠ l := fun e => hil (by subst e; exact Iff.rfl)
        simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hne]
      · simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO]
      · simp [cLH, coordH]
  have eH : ∀ z, hMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLH (basisH C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  rw [eH, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_one]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_one cLH (basisH C) hδH
theorem hMat_mul (x y : MatrixVectorAlgebra n k) (hx : IsUnit x) (hy : IsUnit y) : hMat C (x * y) = hMat C x * hMat C y := by
  have hconv : ∀ i m l : Fin (n + 1), (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) → (InCutBlock C i ↔ InCutBlock C l) →
      (InCutBlock C i ↔ InCutBlock C m) := by
    intro i m l hb hil
    have := C.sum
    simp only [InCutBlock, Fin.le_def] at hb hil ⊢
    cases hf : C.first <;> simp only [Cut.c, hf, cond_false, cond_true] at hb hil ⊢ <;> omega
  have hedge : ∀ j : Fin n, j.1 = C.edge ↔ ¬ (InCutBlock C j.castSucc ↔ InCutBlock C j.succ) := by
    intro j
    have := C.sum
    have := j.2
    simp only [InCutBlock, Fin.val_castSucc, Fin.val_succ]
    cases hf : C.first <;> simp only [Cut.c, Cut.edge, hf, cond_false, cond_true] <;> omega
  let cLH : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxH C → k) :=
    { toFun := coordH C, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hE : basisH C (.inr (.inr ())) = (ArtinAllFieldsProofs.ComplementaryBlockProjection.idO (InCutBlock C), (1 : k)) := by
    simp only [basisH, ArtinAllFieldsProofs.ComplementaryBlockProjection.sum_ite_e_eq_idO]
  have hδH : ∀ b, cLH (basisH C b) = Pi.single b 1 := by
    intro b; funext a
    rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨⟩ | ⟨⟩
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;>
        simp [cLH, coordH, basisH, MatrixVectorAlgebra.e, Matrix.single_apply, Pi.single_apply, eq_comm]
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;> simp [cLH, coordH, basisH, MatrixVectorAlgebra.z, Pi.single_apply]
    · rw [hE]
      rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩
      · have hne : i ≠ l := fun e => hil (by subst e; exact Iff.rfl)
        simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hne]
      · simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO]
      · simp [cLH, coordH]
  have eH : ∀ z, hMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLH (basisH C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  have hβH : ∀ b, (basisH C b : MatrixVectorAlgebra n k × k) ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge := by
    intro b
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub]
    rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨⟩ | ⟨⟩
    · refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · have : ¬ (i' = i ∧ l' = l) := fun ⟨a, b⟩ => hil' (by subst a b; exact iff_of_true hi hl)
        simp [basisH, MatrixVectorAlgebra.e, Matrix.single_apply, this]
      · have : ¬ (i' = i ∧ l' = l) := fun ⟨a, b⟩ => hil' (by subst a b; exact iff_of_false hi hl)
        simp [basisH, MatrixVectorAlgebra.e, Matrix.single_apply, this]
      · simp [basisH, MatrixVectorAlgebra.e]
    · refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · simp [basisH]
      · simp [basisH]
      · have : j ≠ edgeIndex C := fun e => hj (congrArg Fin.val e)
        simp [basisH, MatrixVectorAlgebra.z, Pi.single_apply, this]
    · rw [hE]
      refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hi]
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hi]
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO]
  have hinjH : ∀ q ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge, ∀ q' ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge,
      cLH q = cLH q' → q = q' := by
    intro q hq q' hq' h
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub] at hq hq'
    have hc : q.2 = q'.2 := congrFun h (.inr (.inr ()))
    refine Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_) hc
    · by_cases hil : (InCutBlock C i ↔ InCutBlock C l)
      · by_cases hi : InCutBlock C i
        · rw [hq.1 i l hi (hil.1 hi), hq'.1 i l hi (hil.1 hi)]
        · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
          rw [hq.2.1 i l hi hl, hq'.2.1 i l hi hl, hc]
      · exact congrFun h (.inl ⟨(i, l), hil⟩)
    · by_cases hj : j = edgeIndex C
      · subst hj; exact congrFun h (.inr (.inl ()))
      · have hj' : j.1 ≠ C.edge := fun e => hj (Fin.ext e)
        rw [hq.2.2 j hj', hq'.2.2 j hj']
  rw [eH, eH, eH, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_mul x y hx hy]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_comp cLH (basisH C) _ hβH hδH hinjH _ _ (fun q hq => ArtinAllFieldsProofs.ComplementaryBlockProjection.conj_mem hconv hedge y hy hq)
theorem bMat_one : bMat C (1 : MatrixVectorAlgebra n k) = 1 := by
  let cLB : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxB C → k) :=
    { toFun := coordB C
      map_add' := fun q q' => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
        · rfl
      map_smul' := fun r q => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; split_ifs <;> ring
        · rfl }
  have hδB : ∀ b, cLB (basisB C b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩ <;> rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨j', hj'⟩ <;>
      simp [cLB, coordB, basisB, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have eB : ∀ z, bMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLB (basisB C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  rw [eB, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_one]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_one cLB (basisB C) hδB
theorem bMat_mul (x y : MatrixVectorAlgebra n k) (hx : IsUnit x) (hy : IsUnit y) : bMat C (x * y) = bMat C x * bMat C y := by
  have hconv : ∀ i m l : Fin (n + 1), (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) → (InCutBlock C i ↔ InCutBlock C l) →
      (InCutBlock C i ↔ InCutBlock C m) := by
    intro i m l hb hil
    have := C.sum
    simp only [InCutBlock, Fin.le_def] at hb hil ⊢
    cases hf : C.first <;> simp only [Cut.c, hf, cond_false, cond_true] at hb hil ⊢ <;> omega
  have hedge : ∀ j : Fin n, j.1 = C.edge ↔ ¬ (InCutBlock C j.castSucc ↔ InCutBlock C j.succ) := by
    intro j
    have := C.sum
    have := j.2
    simp only [InCutBlock, Fin.val_castSucc, Fin.val_succ]
    cases hf : C.first <;> simp only [Cut.c, Cut.edge, hf, cond_false, cond_true] <;> omega
  let cLB : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxB C → k) :=
    { toFun := coordB C
      map_add' := fun q q' => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
        · rfl
      map_smul' := fun r q => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; split_ifs <;> ring
        · rfl }
  have hδB : ∀ b, cLB (basisB C b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩ <;> rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨j', hj'⟩ <;>
      simp [cLB, coordB, basisB, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have eB : ∀ z, bMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLB (basisB C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  have hker : ∀ q, cLB q = 0 ↔ q ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (InCutBlock C) C.edge := by
    intro q
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub]
    constructor
    · intro h
      refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · have := congrFun h (.inl ⟨(i, l), iff_of_true hi hl⟩)
        simpa [cLB, coordB, hi] using this
      · have := congrFun h (.inl ⟨(i, l), iff_of_false hi hl⟩)
        by_cases e : i = l
        · subst e; simpa [cLB, coordB, hi, sub_eq_zero] using this
        · simpa [cLB, coordB, hi, e] using this
      · have hj' : j ≠ edgeIndex C := fun e => hj (congrArg Fin.val e)
        simpa [cLB, coordB] using congrFun h (.inr ⟨j, hj'⟩)
    · rintro ⟨h1, h2, h3⟩
      funext a
      rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
      · by_cases hi : InCutBlock C i
        · have hl := hil.1 hi
          simp [cLB, coordB, h1 i l hi hl, hi]
        · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
          by_cases e : i = l
          · subst e; simp [cLB, coordB, h2 i i hi hl, hi]
          · simp [cLB, coordB, h2 i l hi hl, hi, e]
      · simp [cLB, coordB, h3 j (fun e => hj (Fin.ext e))]
  rw [eB, eB, eB, ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin_mul x y hx hy]
  exact ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_comp_q cLB (basisB C) hδB _ _
    (fun q hq => (hker _).2 (ArtinAllFieldsProofs.ComplementaryBlockProjection.conj_mem hconv hedge x hx ((hker q).1 hq)))

theorem isUnit_rep {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) (g : G) : IsUnit (X g) :=
  ⟨⟨X g, X g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩

def adjointTwistRep {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) : ArtinSoluble.MatRep G (EntryCentralTwistIndex n) k :=
  ⟨⟨fun g => adMat (X g), by show adMat (X 1) = 1; rw [map_one]; exact adMat_one⟩, fun g g' => by
    show adMat (X (g * g')) = adMat (X g) * adMat (X g'); rw [map_mul]; exact adMat_mul _ _ (isUnit_rep X g) (isUnit_rep X g')⟩
def rhoH {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) : ArtinSoluble.MatRep G (IxH C) k :=
  ⟨⟨fun g => hMat C (X g), by show hMat C (X 1) = 1; rw [map_one]; exact hMat_one C⟩, fun g g' => by
    show hMat C (X (g * g')) = hMat C (X g) * hMat C (X g'); rw [map_mul]; exact hMat_mul C _ _ (isUnit_rep X g) (isUnit_rep X g')⟩
def adjointBlockRep {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) : ArtinSoluble.MatRep G (IxB C) k :=
  ⟨⟨fun g => bMat C (X g), by show bMat C (X 1) = 1; rw [map_one]; exact bMat_one C⟩, fun g g' => by
    show bMat C (X (g * g')) = bMat C (X g) * bMat C (X g'); rw [map_mul]; exact bMat_mul C _ _ (isUnit_rep X g) (isUnit_rep X g')⟩

def jH : (IxH C → k) →ₗ[k] (EntryCentralTwistIndex n → k) :=
  { toFun := fun v a => match a with
      | .inl il => (if h : ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2) then v (.inl ⟨il, h⟩) else 0) +
          (if il.1 = il.2 ∧ ¬ InCutBlock C il.1 then v (.inr (.inr ())) else 0)
      | .inr (.inl j) => if j = edgeIndex C then v (.inr (.inl ())) else 0
      | .inr (.inr _) => v (.inr (.inr ()))
    map_add' := fun v w => by
      funext a; rcases a with il | j | u
      · simp only [Pi.add_apply]; split_ifs <;> ring
      · simp only [Pi.add_apply]; split_ifs <;> ring
      · rfl
    map_smul' := fun c v => by
      funext a; rcases a with il | j | u
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      · rfl }
def twoBlockCoordMap : (EntryCentralTwistIndex n → k) →ₗ[k] (IxB C → k) :=
  { toFun := fun v b => match b with
      | .inl il => v (.inl il.1) - if il.1.1 = il.1.2 ∧ ¬ InCutBlock C il.1.1 then v (.inr (.inr ())) else 0
      | .inr j => v (.inr (.inl j.1))
    map_add' := fun v w => by
      funext b; rcases b with il | j
      · simp only [Pi.add_apply]; split_ifs <;> ring
      · rfl
    map_smul' := fun c v => by
      funext b; rcases b with il | j
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      · rfl }
def jHTranspose : (EntryCentralTwistIndex n → k) →ₗ[k] (IxH C → k) :=
  { toFun := fun y h => match h with
      | .inl il => y (.inl il.1)
      | .inr (.inl _) => y (.inr (.inl (edgeIndex C)))
      | .inr (.inr _) => (∑ i : Fin (n + 1), if InCutBlock C i then 0 else y (.inl (i, i))) + y (.inr (.inr ()))
    map_add' := fun v w => by
      funext h; rcases h with il | u | u
      · rfl
      · rfl
      · simp only [Pi.add_apply]
        rw [← add_add_add_comm, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    map_smul' := fun c v => by
      funext h; rcases h with il | u | u
      · rfl
      · rfl
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring }

theorem seq_exact {G : Type} [Group G] (X : G →* MatrixVectorAlgebra n k) :
    Function.Injective (jH C (k := k)) ∧ Function.Surjective (twoBlockCoordMap C (k := k)) ∧
    LinearMap.range (jH C (k := k)) = LinearMap.ker (twoBlockCoordMap C (k := k)) ∧
    (∀ g x, jH C ((rhoH C X).lin g x) = (adjointTwistRep X).lin g (jH C x)) ∧ (∀ g x, twoBlockCoordMap C ((adjointTwistRep X).lin g x) = (adjointBlockRep C X).lin g (twoBlockCoordMap C x)) ∧
    ∀ (x : IxH C → k) (y : EntryCentralTwistIndex n → k), jH C x ⬝ᵥ y = x ⬝ᵥ jHTranspose C y := by
  have hconv : ∀ i m l : Fin (n + 1), (i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i) → (InCutBlock C i ↔ InCutBlock C l) →
      (InCutBlock C i ↔ InCutBlock C m) := by
    intro i m l hb hil
    have := C.sum
    simp only [InCutBlock, Fin.le_def] at hb hil ⊢
    cases hf : C.first <;> simp only [Cut.c, hf, cond_false, cond_true] at hb hil ⊢ <;> omega
  have hedge : ∀ j : Fin n, j.1 = C.edge ↔ ¬ (InCutBlock C j.castSucc ↔ InCutBlock C j.succ) := by
    intro j
    have := C.sum
    have := j.2
    simp only [InCutBlock, Fin.val_castSucc, Fin.val_succ]
    cases hf : C.first <;> simp only [Cut.c, Cut.edge, hf, cond_false, cond_true] <;> omega
  let cLV : (MatrixVectorAlgebra n k × k) →ₗ[k] (EntryCentralTwistIndex n → k) :=
    { toFun := coord, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hδV : ∀ b, cLV (basisV b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨i, l⟩ | j | u <;> rcases b with ⟨i', l'⟩ | j' | u' <;>
      simp [cLV, coord, basisV, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have hinjV : ∀ q ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), ∀ q' ∈ (⊤ : Submodule k (MatrixVectorAlgebra n k × k)), cLV q = cLV q' → q = q' := by
    intro q _ q' _ h
    exact Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => congrFun h (.inl (i, l))) fun j => congrFun h (.inr (.inl j)))
      (congrFun h (.inr (.inr ())))
  have eV : ∀ z, adMat z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLV basisV (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  let cLH : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxH C → k) :=
    { toFun := coordH C, map_add' := fun q q' => by funext a; rcases a with _ | _ | _ <;> rfl,
      map_smul' := fun r q => by funext a; rcases a with _ | _ | _ <;> rfl }
  have hE : basisH C (.inr (.inr ())) = (ArtinAllFieldsProofs.ComplementaryBlockProjection.idO (InCutBlock C), (1 : k)) := by
    simp only [basisH, ArtinAllFieldsProofs.ComplementaryBlockProjection.sum_ite_e_eq_idO]
  have hδH : ∀ b, cLH (basisH C b) = Pi.single b 1 := by
    intro b; funext a
    rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨⟩ | ⟨⟩
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;>
        simp [cLH, coordH, basisH, MatrixVectorAlgebra.e, Matrix.single_apply, Pi.single_apply, eq_comm]
    · rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩ <;> simp [cLH, coordH, basisH, MatrixVectorAlgebra.z, Pi.single_apply]
    · rw [hE]
      rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩
      · have hne : i ≠ l := fun e => hil (by subst e; exact Iff.rfl)
        simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hne]
      · simp [cLH, coordH, ArtinAllFieldsProofs.ComplementaryBlockProjection.idO]
      · simp [cLH, coordH]
  have eH : ∀ z, hMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLH (basisH C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  have hβH : ∀ b, (basisH C b : MatrixVectorAlgebra n k × k) ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge := by
    intro b
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub]
    rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨⟩ | ⟨⟩
    · refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · have : ¬ (i' = i ∧ l' = l) := fun ⟨a, b⟩ => hil' (by subst a b; exact iff_of_true hi hl)
        simp [basisH, MatrixVectorAlgebra.e, Matrix.single_apply, this]
      · have : ¬ (i' = i ∧ l' = l) := fun ⟨a, b⟩ => hil' (by subst a b; exact iff_of_false hi hl)
        simp [basisH, MatrixVectorAlgebra.e, Matrix.single_apply, this]
      · simp [basisH, MatrixVectorAlgebra.e]
    · refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · simp [basisH]
      · simp [basisH]
      · have : j ≠ edgeIndex C := fun e => hj (congrArg Fin.val e)
        simp [basisH, MatrixVectorAlgebra.z, Pi.single_apply, this]
    · rw [hE]
      refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hi]
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO, hi]
      · simp [ArtinAllFieldsProofs.ComplementaryBlockProjection.idO]
  have hinjH : ∀ q ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge, ∀ q' ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge,
      cLH q = cLH q' → q = q' := by
    intro q hq q' hq' h
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub] at hq hq'
    have hc : q.2 = q'.2 := congrFun h (.inr (.inr ()))
    refine Prod.ext (MatrixVectorAlgebra.ext (Matrix.ext fun i l => ?_) fun j => ?_) hc
    · by_cases hil : (InCutBlock C i ↔ InCutBlock C l)
      · by_cases hi : InCutBlock C i
        · rw [hq.1 i l hi (hil.1 hi), hq'.1 i l hi (hil.1 hi)]
        · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
          rw [hq.2.1 i l hi hl, hq'.2.1 i l hi hl, hc]
      · exact congrFun h (.inl ⟨(i, l), hil⟩)
    · by_cases hj : j = edgeIndex C
      · subst hj; exact congrFun h (.inr (.inl ()))
      · have hj' : j.1 ≠ C.edge := fun e => hj (Fin.ext e)
        rw [hq.2.2 j hj', hq'.2.2 j hj']
  let cLB : (MatrixVectorAlgebra n k × k) →ₗ[k] (IxB C → k) :=
    { toFun := coordB C
      map_add' := fun q q' => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.fst_add, MatrixVectorAlgebra.add_y, Matrix.add_apply, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
        · rfl
      map_smul' := fun r q => by
        funext a; rcases a with il | j
        · simp only [coordB, Prod.smul_fst, MatrixVectorAlgebra.smul_y, Matrix.smul_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; split_ifs <;> ring
        · rfl }
  have hδB : ∀ b, cLB (basisB C b) = Pi.single b 1 := by
    intro b; funext a
    rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩ <;> rcases b with ⟨⟨i', l'⟩, hil'⟩ | ⟨j', hj'⟩ <;>
      simp [cLB, coordB, basisB, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]
  have eB : ∀ z, bMat C z = ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf cLB (basisB C) (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin z) := fun z => rfl
  have hker : ∀ q, cLB q = 0 ↔ q ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (InCutBlock C) C.edge := by
    intro q
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub]
    constructor
    · intro h
      refine ⟨fun i l hi hl => ?_, fun i l hi hl => ?_, fun j hj => ?_⟩
      · have := congrFun h (.inl ⟨(i, l), iff_of_true hi hl⟩)
        simpa [cLB, coordB, hi] using this
      · have := congrFun h (.inl ⟨(i, l), iff_of_false hi hl⟩)
        by_cases e : i = l
        · subst e; simpa [cLB, coordB, hi, sub_eq_zero] using this
        · simpa [cLB, coordB, hi, e] using this
      · have hj' : j ≠ edgeIndex C := fun e => hj (congrArg Fin.val e)
        simpa [cLB, coordB] using congrFun h (.inr ⟨j, hj'⟩)
    · rintro ⟨h1, h2, h3⟩
      funext a
      rcases a with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
      · by_cases hi : InCutBlock C i
        · have hl := hil.1 hi
          simp [cLB, coordB, h1 i l hi hl, hi]
        · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
          by_cases e : i = l
          · subst e; simp [cLB, coordB, h2 i i hi hl, hi]
          · simp [cLB, coordB, h2 i l hi hl, hi, e]
      · simp [cLB, coordB, h3 j (fun e => hj (Fin.ext e))]
  have hJ : ∀ r ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge, jH C (cLH r) = cLV r := by
    intro r hr
    rw [ArtinAllFieldsProofs.ComplementaryBlockProjection.mem_hSub] at hr
    funext a
    rcases a with ⟨i, l⟩ | j | ⟨⟩
    · by_cases hil : (InCutBlock C i ↔ InCutBlock C l)
      · by_cases hi : InCutBlock C i
        · simp [jH, cLH, cLV, coordH, coord, hil, hi, hil.1 hi, hr.1 i l hi (hil.1 hi)]
        · have hl : ¬ InCutBlock C l := fun h => hi (hil.2 h)
          by_cases e : i = l
          · subst e; simp [jH, cLH, cLV, coordH, coord, hi, hr.2.1 i i hi hl]
          · simp [jH, cLH, cLV, coordH, coord, hil, hi, hr.2.1 i l hi hl, e]
      · have hne : i ≠ l := fun e => hil (by subst e; exact Iff.rfl)
        simp [jH, cLH, cLV, coordH, coord, hil, hne]
    · by_cases hj : j = edgeIndex C
      · subst hj; simp [jH, cLH, cLV, coordH, coord]
      · simp [jH, cLH, cLV, coordH, coord, hj, hr.2.2 j (fun e => hj (Fin.ext e))]
    · simp [jH, cLH, cLV, coordH, coord]
  have hQ : ∀ r, twoBlockCoordMap C (cLV r) = cLB r := by
    intro r; funext b; rcases b with _ | _ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w h
    have e := fun (a : EntryCentralTwistIndex n) => congrFun h a
    funext b
    rcases b with ⟨⟨i, l⟩, hil⟩ | ⟨⟩ | ⟨⟩
    · change ¬ (InCutBlock C i ↔ InCutBlock C l) at hil
      have hne : ¬ (i = l ∧ ¬ InCutBlock C i) := fun ⟨e, _⟩ => hil (by subst e; exact Iff.rfl)
      simpa [jH, hil, hne] using e (.inl (i, l))
    · simpa [jH] using e (.inr (.inl (edgeIndex C)))
    · simpa [jH] using e (.inr (.inr ()))
  · intro w
    refine ⟨Sum.elim (fun il => if h : (InCutBlock C il.1 ↔ InCutBlock C il.2) then w (.inl ⟨il, h⟩) else 0)
      (Sum.elim (fun j => if h : j ≠ edgeIndex C then w (.inr ⟨j, h⟩) else 0) fun _ => 0), ?_⟩
    funext b
    rcases b with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
    · change (InCutBlock C i ↔ InCutBlock C l) at hil
      simp [twoBlockCoordMap, hil]
    · simp [twoBlockCoordMap, hj]
  · ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      funext b
      rcases b with ⟨⟨i, l⟩, hil⟩ | ⟨j, hj⟩
      · change (InCutBlock C i ↔ InCutBlock C l) at hil
        simp [twoBlockCoordMap, jH, hil]
      · simp [twoBlockCoordMap, jH, hj]
    · intro hy
      refine ⟨Sum.elim (fun il => y (.inl il.1)) (Sum.elim (fun _ => y (.inr (.inl (edgeIndex C)))) fun _ => y (.inr (.inr ()))), ?_⟩
      funext a
      rcases a with ⟨i, l⟩ | j | ⟨⟩
      · by_cases hil : (InCutBlock C i ↔ InCutBlock C l)
        · have := congrFun hy (.inl ⟨(i, l), hil⟩)
          simp only [twoBlockCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, sub_eq_zero] at this
          simp [jH, hil, this]
        · have hne : ¬ (i = l ∧ ¬ InCutBlock C i) := fun ⟨e, _⟩ => hil (by subst e; exact Iff.rfl)
          simp [jH, hil, hne]
      · by_cases hj : j = edgeIndex C
        · subst hj; simp [jH]
        · have := congrFun hy (.inr ⟨j, hj⟩)
          simp only [twoBlockCoordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          simp [jH, hj, this]
      · simp [jH]
  · intro g v
    rw [ArtinSoluble.MatRep.lin_apply, ArtinSoluble.MatRep.lin_apply]
    change jH C (Matrix.mulVec (hMat C (X g)) v) = Matrix.mulVec (adMat (X g)) (jH C v)
    have hx := isUnit_rep X g
    have hs : (∑ b, v b • basisH C b : MatrixVectorAlgebra n k × k) ∈ ArtinAllFieldsProofs.ComplementaryBlockProjection.hSub (R := k) (InCutBlock C) C.edge :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hβH b)
    have hv : jH C v = cLV (∑ b, v b • basisH C b) := by
      rw [← hJ _ hs, ArtinAllFieldsProofs.ComplementaryBlockProjection.c_sum cLH (basisH C) hδH]
    rw [eH, ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_mulVec, hJ _ (ArtinAllFieldsProofs.ComplementaryBlockProjection.conj_mem hconv hedge _ hx hs), hv, eV,
      ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_mulVec_c cLV basisV ⊤ (fun _ => Submodule.mem_top) hδV hinjV _ Submodule.mem_top]
  · intro g y
    rw [ArtinSoluble.MatRep.lin_apply, ArtinSoluble.MatRep.lin_apply]
    change twoBlockCoordMap C (Matrix.mulVec (adMat (X g)) y) = Matrix.mulVec (bMat C (X g)) (twoBlockCoordMap C y)
    have hx := isUnit_rep X g
    obtain ⟨r, rfl⟩ : ∃ r, cLV r = y := ⟨_, ArtinAllFieldsProofs.ComplementaryBlockProjection.c_sum cLV basisV hδV y⟩
    rw [eV, ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_mulVec_c cLV basisV ⊤ (fun _ => Submodule.mem_top) hδV hinjV _ Submodule.mem_top, hQ, hQ, eB,
      ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_mulVec_q cLB (basisB C) hδB _
        (fun q hq => (hker _).2 (ArtinAllFieldsProofs.ComplementaryBlockProjection.conj_mem hconv hedge _ hx ((hker q).1 hq)))]
  · intro v y
    have h1 : ∑ il : Fin (n + 1) × Fin (n + 1), jH C v (.inl il) * y (.inl il) =
        (∑ il : {il : Fin (n + 1) × Fin (n + 1) // ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2)}, v (.inl il) * y (.inl il.1)) +
          v (.inr (.inr ())) * ∑ i : Fin (n + 1), if InCutBlock C i then 0 else y (.inl (i, i)) := by
      simp only [jH, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib, dite_mul, zero_mul, ite_mul]
      congr 1
      · rw [← Fintype.sum_subtype_add_sum_subtype (fun il : Fin (n + 1) × Fin (n + 1) => ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2))]
        conv_rhs => rw [← add_zero (∑ il : {il : Fin (n + 1) × Fin (n + 1) // ¬ (InCutBlock C il.1 ↔ InCutBlock C il.2)},
          v (.inl il) * y (.inl il.1))]
        congr 1
        · exact Finset.sum_congr rfl fun il _ => dif_pos il.2
        · exact Finset.sum_eq_zero fun il _ => dif_neg il.2
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : InCutBlock C i <;> simp [hi, ite_and, Finset.sum_ite_eq]
    have h2 : ∑ j : Fin n, jH C v (.inr (.inl j)) * y (.inr (.inl j)) = v (.inr (.inl ())) * y (.inr (.inl (edgeIndex C))) := by
      simp [jH, ite_mul, Finset.sum_ite_eq']
    rw [dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h2]
    simp only [Fintype.sum_unique, PUnit.default_eq_unit, jH, jHTranspose, LinearMap.coe_mk, AddHom.coe_mk]
    ring
end Reps

section Cond
variable {K : Subgroup (𝔾 p)} {A₀ k : Type} [CommRing A₀] [Field k] [Algebra A₀ k] {σ : Type} (v : σ → Place p)

def selmerLocalCondition (ρ : ArtinSoluble.MatRep K (EntryCentralTwistIndex n) k) (W Z U : Set (Place p)) : Submodule k (∀ i, ρ.localOneCocycles A₀ (v i)) where
  carrier := {x | ∀ i, (v i ∈ W → (x i).1 ∈ ρ.localOneCoboundaries (v i)) ∧ (v i ∈ Z → ∀ g, (x i).1 g (.inr (.inr ())) = 0) ∧
    (v i ∈ U → ∀ g : ArtinSoluble.Tate.Loc K (v i), (g : 𝔾 p) ∈ (v i).I → (x i).1 g = 0)}
  add_mem' := fun {x y} hx hy i => ⟨fun h => add_mem ((hx i).1 h) ((hy i).1 h), fun h g => by
    simp only [Pi.add_apply, Submodule.coe_add, (hx i).2.1 h g, (hy i).2.1 h g, add_zero], fun h g hg => by
    simp only [Submodule.coe_add, Pi.add_apply, (hx i).2.2 h g hg, (hy i).2.2 h g hg, add_zero]⟩
  zero_mem' := fun i => ⟨fun _ => zero_mem _, fun _ g => rfl, fun _ g _ => rfl⟩
  smul_mem' := fun c {x} hx i => ⟨fun h => Submodule.smul_mem _ c ((hx i).1 h), fun h g => by
    simp only [Pi.smul_apply, Submodule.coe_smul, (hx i).2.1 h g, smul_zero], fun h g hg => by
    simp only [Submodule.coe_smul, Pi.smul_apply, (hx i).2.2 h g hg, smul_zero]⟩

def condL₂ (C : Cut n) (ρ : ArtinSoluble.MatRep K (EntryCentralTwistIndex n) k) (ρ₂ : ArtinSoluble.MatRep K (IxB C) k)
    (L : Submodule k (∀ i, ρ.localOneCocycles A₀ (v i))) : Submodule k (∀ i, ρ₂.localOneCocycles A₀ (v i)) where
  carrier := {x₂ | ∃ x ∈ L, ∀ i, (x₂ i).1 = fun g => twoBlockCoordMap C ((x i).1 g)}
  add_mem' := fun {a b} ⟨x, hx, ha⟩ ⟨y, hy, hb⟩ => ⟨x + y, add_mem hx hy, fun i => by
    funext g; simp only [Pi.add_apply, Submodule.coe_add, ha i, hb i, map_add]⟩
  zero_mem' := ⟨0, zero_mem _, fun i => by funext g; simp⟩
  smul_mem' := fun c {a} ⟨x, hx, ha⟩ => ⟨c • x, Submodule.smul_mem _ c hx, fun i => by
    funext g; simp only [Pi.smul_apply, Submodule.coe_smul, ha i, map_smul]⟩

theorem mem_selmerLocalCondition_of_coboundary {K : Subgroup (𝔾 p)} {A₀ k : Type} [CommRing A₀] [Field k] [Algebra A₀ k] {σ : Type} (v : σ → Place p)
    (X : K →* MatrixVectorAlgebra n k) (W Z U : Set (Place p)) (hU : ∀ i, v i ∈ U → ∀ g : K, (g : 𝔾 p) ∈ (v i).I → X g = 1)
    (x : ∀ i, ArtinSoluble.MatRep.localOneCocycles A₀ (adjointTwistRep X) (v i))
    (hx : ∀ i, (x i).1 ∈ (adjointTwistRep X).localOneCoboundaries (v i)) : x ∈ selmerLocalCondition (A₀ := A₀) v (adjointTwistRep X) W Z U := fun i => ⟨fun _ => hx i, fun _ g => by
  obtain ⟨m, hm⟩ := hx i
  rw [← hm]
  simp only [ArtinSoluble.cobd_apply, ArtinSoluble.MatRep.lin_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [adjointTwistRep, adMat, coord, adL, basisV, ArtinSoluble.MatRep.loc], fun h g hg => by
  obtain ⟨m, hm⟩ := hx i
  rw [← hm]
  funext a
  simp only [ArtinSoluble.cobd_apply, ArtinSoluble.MatRep.lin_apply, ArtinSoluble.MatRep.loc, ArtinSoluble.MatRep.res, ArtinSoluble.MatRep.pull_apply]
  rw [show (adjointTwistRep X) (Subgroup.inclusion inf_le_right g) = 1 by
    show adMat (X _) = 1; rw [hU i h _ hg]; exact adMat_one]
  simp⟩
end Cond

section Dual
variable [𝔶.IsPrime]

end Dual

end ArtinAllFieldsProofs.TwoBlockLinking
