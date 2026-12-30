import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.GaugeEquation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalField.TorsionFree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.DualNumberNormalField
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing TrivSqZeroExt
open scoped ArtinAllFields.EF.RankInduction₂.Summands₂

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

section dual
variable {R : Type} [CommRing R]

def scaleHom [Algebra O R] (s : R) : DualNumber R →ₐ[O] DualNumber R where
  toFun x := inl x.fst + inr (s * x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp [snd_mul]; ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; ring
  commutes' c := by
    have h0 : (algebraMap O (DualNumber R) c).snd = 0 := rfl
    ext <;> simp [h0]

@[simp] theorem scaleHom_fst [Algebra O R] (s : R) (x : DualNumber R) : (scaleHom (O := O) s x).fst = x.fst := by simp [scaleHom]
@[simp] theorem scaleHom_snd [Algebra O R] (s : R) (x : DualNumber R) : (scaleHom (O := O) s x).snd = s * x.snd := by simp [scaleHom]

theorem inr_mem_max [IsLocalRing R] (x : R) : (inr x : DualNumber R) ∈ maximalIdeal (DualNumber R) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]
  simp

instance dual_algebraMap_local [Algebra O R] [IsLocalRing R] [IsLocalHom (algebraMap O R)] :
    IsLocalHom (algebraMap O (DualNumber R)) :=
  ⟨fun c h => (IsLocalHom.map_nonunit (f := algebraMap O R) c) (by
    have := (isUnit_iff_isUnit_fst.1 h); exact this)⟩
end dual

section BlockFacts
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem co_map (P : Blk D R) (f : R →+* R') (a : BlockCoordinate D) : (P.map f).co a = f (P.co a) := by
  cases a with
  | w => rfl
  | δ v g i => simp [Blk.co]
  | c v g i k => simp [Blk.co, Matrix.sub_apply, Matrix.one_apply]

theorem coord_universalBlock (a : BlockCoordinate D) : (uB O D).co a = Ser.X O a := by
  cases a with
  | w => rfl
  | δ v g i => simp [Blk.co, uB, Blk.of]
  | c v g i k => simp [Blk.co, uB, Blk.of, Matrix.sub_apply, Matrix.add_apply]

theorem map_map (P : Blk D R) (f : R → R') (g : R' → R'') : (P.map f).map g = P.map (g ∘ f) := rfl

theorem map_f (P : Blk D R) (f : R →+* R') (v : DistinguishedWildPrimes D) (g : Dec v.1.1) : (P.map f).f v g = f (P.f v g) := by
  simp [Blk.f, Blk.map, Matrix.trace, map_sum, map_sub]

theorem triangularBlockIdeal_le_ordinaryBlockIdeal : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := by
  have bl : blks O D ≤ maximalIdeal (𝔹 O D) := by
    have : Nontrivial (𝔹 O D ⧸ blks O D) := inferInstance
    exact le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 this)
  have hX : ∀ a, Ser.X O a ∈ maximalIdeal (𝔹 O D) := fun a => Ser.X_mem a
  have c_mem : ∀ v g i k, i ≠ k → (uB O D).c v g i k ∈ maximalIdeal (𝔹 O D) := fun v g i k h => by
    simpa [uB, Blk.of, Matrix.add_apply, Matrix.one_apply, h] using hX (.c v g i k)
  have le : ordinaryBlockIdeal O D ⊔ Ideal.span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} ≤ maximalIdeal (𝔹 O D) := by
    refine sup_le (sup_le bl (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
    · rintro r (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩)
      · exact hX .w
      · exact c_mem v g i k (fun e => by subst e; unfold Out at o; split_ifs at o <;> exact lt_irrefl _ o)
      · simpa [uB, Blk.of, Matrix.add_apply] using sub_mem (hX (.c v g i i)) (hX (.δ v g i))
    · rintro r ⟨v, g, i, k, h, rfl⟩; exact c_mem v g i k h
  intro r hr
  exact Ideal.subset_span ⟨1, fun m => (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ (le m) isUnit_one),
    by rw [one_mul]; exact hr⟩

theorem delta_sub_epow_mem (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N) (h : ℤ) (hw : (blk D 0).wt v i = some h)
    (hg : g.1.1 ∈ v.1.1.place.I) : (uB O D).δ v g i - epow O g.1 h ∈ blks O D := by
  simp only [blks, Submodule.mem_iInf, RingHom.mem_ker]
  intro B _ _ _ f _ hf
  rw [map_sub, show f (epow O g.1 h) = epow O g.1 h from f.commutes _]
  have := hf.wt v g i h hw hg
  simp only [Blk.map_δ] at this
  rw [this, sub_self]
end BlockFacts

section conj
variable {R : Type} [CommRing R] {n : ℕ}

def epsilonMatrix (X : Mat n R) : Mat n (DualNumber R) := X.map inr

theorem epsilonMatrix_mul_epsilonMatrix (X Y : Mat n R) : epsilonMatrix X * epsilonMatrix Y = 0 := by
  ext i k <;> simp [epsilonMatrix, Matrix.mul_apply]

theorem conj_inv (X : Mat n R) : (1 + epsilonMatrix X) * (1 - epsilonMatrix X) = 1 := by
  rw [mul_sub, mul_one, add_mul, one_mul, epsilonMatrix_mul_epsilonMatrix]; abel

theorem conj_inv' (X : Mat n R) : (1 - epsilonMatrix X) * (1 + epsilonMatrix X) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, epsilonMatrix_mul_epsilonMatrix]; abel

theorem fst_conj (X : Mat n R) (C : Mat n (DualNumber R)) :
    ((1 - epsilonMatrix X) * C * (1 + epsilonMatrix X)).map fst = C.map fst := by
  ext i k
  simp [Matrix.mul_apply, epsilonMatrix, fst_sum, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, apply_ite fst, ite_mul,
    mul_ite]

theorem snd_conj (X : Mat n R) (C : Mat n (DualNumber R)) (i k : Fin (n + 1)) :
    (((1 - epsilonMatrix X) * C * (1 + epsilonMatrix X)) i k).snd = (C i k).snd + (C.map fst * X - X * C.map fst) i k := by
  have : (1 - epsilonMatrix X) * C * (1 + epsilonMatrix X) = C + C * epsilonMatrix X - epsilonMatrix X * C - epsilonMatrix X * C * epsilonMatrix X := by noncomm_ring
  rw [this]
  simp [Matrix.mul_apply, epsilonMatrix, Matrix.sub_apply, Matrix.add_apply, snd_sum, snd_mul, fst_sum, fst_mul, mul_comm]
  ring

theorem mul_mem_of_right {I : Ideal R} (A B : Mat n R) (h : ∀ i k, B i k ∈ I) (i k) : (A * B) i k ∈ I := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (h b k)
theorem mul_mem_of_left {I : Ideal R} (A B : Mat n R) (h : ∀ i k, A i k ∈ I) (i k) : (A * B) i k ∈ I := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ (h i b)

variable (D) in
def conjBlk (P : Blk D (DualNumber R)) (X : DistinguishedWildPrimes D → Mat (2 * D.b) R) : Blk D (DualNumber R) :=
  ⟨P.w, P.δ, fun v g => (1 - epsilonMatrix (X v)) * P.c v g * (1 + epsilonMatrix (X v))⟩

theorem IsCont.finsum' {A T X ι : Type} [CommRing A] [TopologicalSpace T] [AddCommGroup X] [Module A X]
    (s : Finset ι) (f : ι → T → X) (h : ∀ i, IsCont A (f i)) : IsCont A fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCont.const (A := A) (T := T) (0 : X)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem isBlk_conj [Algebra O R] {P : Blk D (DualNumber R)} (hP : IsBlk O P) (X : DistinguishedWildPrimes D → Mat (2 * D.b) R) :
    IsBlk O (conjBlk D P X) where
  chr := hP.chr
  wt := hP.wt
  mul v g h := by
    show (1 - epsilonMatrix (X v)) * P.c v (g * h) * (1 + epsilonMatrix (X v)) =
      ((1 - epsilonMatrix (X v)) * P.c v g * (1 + epsilonMatrix (X v))) * ((1 - epsilonMatrix (X v)) * P.c v h * (1 + epsilonMatrix (X v)))
    rw [hP.mul]
    calc (1 - epsilonMatrix (X v)) * (P.c v g * P.c v h) * (1 + epsilonMatrix (X v))
        = (1 - epsilonMatrix (X v)) * P.c v g * 1 * P.c v h * (1 + epsilonMatrix (X v)) := by simp only [mul_one, mul_assoc]
      _ = (1 - epsilonMatrix (X v)) * P.c v g * ((1 + epsilonMatrix (X v)) * (1 - epsilonMatrix (X v))) * P.c v h * (1 + epsilonMatrix (X v)) := by
          rw [conj_inv]
      _ = _ := by simp only [mul_assoc]
  cont v i k := by
    show IsCont (DualNumber R) fun g => ((1 - epsilonMatrix (X v)) * P.c v g * (1 + epsilonMatrix (X v))) i k
    simp only [Matrix.mul_apply]
    refine IsCont.finsum' _ _ fun b => ?_
    refine IsCont.mul ?_ (IsCont.const _)
    refine IsCont.finsum' _ _ fun a => ?_
    exact IsCont.mul (IsCont.const _) (hP.cont v a b)
end conj

theorem co_conj_mem {R : Type} [CommRing R] [IsLocalRing R] (P : Blk D (DualNumber R)) (X : DistinguishedWildPrimes D → Mat (2 * D.b) R)
    (h : ∀ a, P.co a ∈ maximalIdeal (DualNumber R)) (a : BlockCoordinate D) : (conjBlk D P X).co a ∈ maximalIdeal (DualNumber R) := by
  cases a with
  | w => exact h .w
  | δ v g i => exact h (.δ v g i)
  | c v g i k =>
    have E : ∀ i k, epsilonMatrix (X v) i k ∈ maximalIdeal (DualNumber R) := fun i k => inr_mem_max _
    have e : (1 - epsilonMatrix (X v)) * P.c v g * (1 + epsilonMatrix (X v)) - 1 =
        (P.c v g - 1) + (P.c v g * epsilonMatrix (X v) - epsilonMatrix (X v) * P.c v g - epsilonMatrix (X v) * P.c v g * epsilonMatrix (X v)) := by noncomm_ring
    show (((1 - epsilonMatrix (X v)) * P.c v g * (1 + epsilonMatrix (X v))) - 1) i k ∈ _
    rw [e, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply]
    refine add_mem (h (.c v g i k)) (sub_mem (sub_mem (mul_mem_of_right _ _ E i k) (mul_mem_of_left _ _ E i k))
      (mul_mem_of_right _ _ E i k))

theorem exists_gauge {R : Type} [CommRing R] [IsDomain R] [Algebra O R] [IsCNL R] [IsLocalHom (algebraMap O R)]
    (j : 𝔹 O D →ₐ[O] R) [IsLocalHom j] (hj : RingHom.ker j = ordinaryBlockComponent O D)
    (φ : 𝔹 O D →ₐ[O] DualNumber R) (hφ : ∀ x, (φ x).fst = j x) (hb : blks O D ≤ RingHom.ker φ)
    (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) (hp : (p : R) ≠ 0) :
    ∃ s : R, s ≠ 0 ∧ ∃ φ' : 𝔹 O D →ₐ[O] DualNumber R, (∀ x, (φ' x).fst = j x) ∧ blks O D ≤ RingHom.ker φ' ∧
      (φ' (uB O D).w).snd = s * (φ (uB O D).w).snd ∧
      (∀ v g, (φ' ((uB O D).f v g)).snd = s * (φ ((uB O D).f v g)).snd) ∧
      ∀ v i k, Out (up v.1.1) i k → (φ' ((uB O D).c v (γ v) i k)).snd = 0 := by
  classical
  have jz : ∀ x ∈ ordinaryBlockComponent O D, j x = 0 := fun x hx => by
    have : x ∈ RingHom.ker j := hj ▸ hx
    exact this
  let M : DistinguishedWildPrimes D → Mat (2 * D.b) R := fun v => ((uB O D).c v (γ v)).map j
  let C : DistinguishedWildPrimes D → Mat (2 * D.b) R := fun v => ((uB O D).c v (γ v)).map fun x => (φ x).snd
  have hM : ∀ v i k, Out (up v.1.1) i k → M v i k = 0 := fun v i k o =>
    jz _ (triangularBlockIdeal_le_ordinaryBlockIdeal (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, γ v, i, k, .inl ⟨o, rfl⟩⟩))))
  have diag : ∀ v i, ∃ h : ℤ, (blk D 0).wt v.1 i.1 = some h ∧ M v i i = algebraMap O R (epow O (γ v).1 h : O) := by
    intro v i
    refine ⟨_, FlaggedLoci.blk_wt.2 ⟨⟨v.2, Nat.zero_le _, by simpa using i.2⟩, rfl⟩, ?_⟩
    have e1 : (uB O D).c v (γ v) i i - (uB O D).δ v (γ v) i ∈ ordinaryBlockComponent O D :=
      triangularBlockIdeal_le_ordinaryBlockIdeal (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨v, γ v, i, i, .inr rfl⟩)))
    have e2 := triangularBlockIdeal_le_ordinaryBlockIdeal (Ideal.mem_sup_left (delta_sub_epow_mem (O := O) v (γ v) i _
      (FlaggedLoci.blk_wt.2 ⟨⟨v.2, Nat.zero_le _, by simpa using i.2⟩, rfl⟩) (hγ v).1))
    have := jz _ (add_mem e1 e2)
    simp only [sub_add_sub_cancel, map_sub, sub_eq_zero] at this
    show j ((uB O D).c v (γ v) i i) = _
    rw [this]
    simp [epow, Algebra.algebraMap_self]
  have hd : ∀ v (i k : Fin (2 * D.b + 1)), i ≠ k → M v i i ≠ M v k k := by
    intro v i k hik
    obtain ⟨h, hi, ei⟩ := diag v i
    obtain ⟨h', hk, ek⟩ := diag v k
    rw [ei, ek, Ne, ← sub_eq_zero, ← map_sub]
    exact algebraMap_ne_zero hp (epow_sub_ne_zero v (γ v) (hγ v).2 hik hi hk)
  choose s hs X hX using fun v => exists_gauge_int (up v.1.1) (M v) (C v) (hM v) (hd v)
  have := Fintype.ofFinite (DistinguishedWildPrimes D)
  let S : R := ∏ v, s v
  let X' : DistinguishedWildPrimes D → Mat (2 * D.b) R := fun v => (∏ w ∈ Finset.univ.erase v, s w) • X v
  have hS : S ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hs v
  have φloc : IsLocalHom φ := ⟨fun x h => by
    have := isUnit_iff_isUnit_fst.1 h
    rw [hφ] at this; exact IsLocalHom.map_nonunit x this⟩
  let φs : 𝔹 O D →ₐ[O] DualNumber R := (scaleHom (O := O) S).comp φ
  have φsf : ∀ x, (φs x).fst = j x := fun x => by simp [φs, hφ]
  have φss : ∀ x, (φs x).snd = S * (φ x).snd := fun x => by simp [φs]
  have φsloc : IsLocalHom φs := ⟨fun x h => by
    have := isUnit_iff_isUnit_fst.1 h
    rw [φsf] at this; exact IsLocalHom.map_nonunit x this⟩
  have hblockShape : IsBlk O ((uB O D).map φs) := by
    refine (blks_le_ker_iff_isBlk φs).1 fun x hx => ?_
    have : φ x = 0 := hb hx
    show φs x = 0
    simp [φs, this]
  let P0 := (uB O D).map φs
  let Q := conjBlk D P0 X'
  have hcoeffMemMaximal : ∀ a, P0.co a ∈ maximalIdeal (DualNumber R) := fun a => by
    have e := co_map (uB O D) (φs : 𝔹 O D →+* DualNumber R) a
    rw [coord_universalBlock] at e
    show ((uB O D).map φs).co a ∈ _
    erw [e]
    exact (Ser.isLocalHom_iff φs).1 φsloc a
  have Qmem : ∀ a, Q.co a ∈ maximalIdeal (DualNumber R) := co_conj_mem P0 X' hcoeffMemMaximal
  let φ' : 𝔹 O D →ₐ[O] DualNumber R := Blk.hom O Q
  have hXa : ∀ a, φ' (Ser.X O a) = Q.co a := fun a => Ser.ev_X Qmem a
  have φ'loc : IsLocalHom φ' := (Ser.isLocalHom_iff φ').2 fun a => by rw [hXa]; exact Qmem a
  have eQ : (uB O D).map φ' = Q := Blk.map_hom Qmem
  have Qblk : IsBlk O Q := isBlk_conj hblockShape X'
  let fA : DualNumber R →ₐ[O] R := fstHom O R R
  have fAloc : IsLocalHom fA := ⟨fun x h => isUnit_iff_isUnit_fst.2 h⟩
  have cmploc : IsLocalHom (fA.comp φ') := ⟨fun x h => φ'loc.map_nonunit x (fAloc.map_nonunit _ h)⟩
  have cmp : fA.comp φ' = j := by
    have l1 := Blk.hom_map (fA.comp φ')
    have l2 := Blk.hom_map j
    rw [← l1, ← l2]
    congr 1
    show ((uB O D).map φ').map fA = (uB O D).map j
    rw [eQ]
    refine Blk.ext ?_ ?_ ?_
    · exact φsf _
    · funext v g i; exact φsf _
    · funext v g
      show ((1 - epsilonMatrix (X' v)) * P0.c v g * (1 + epsilonMatrix (X' v))).map fst = ((uB O D).c v g).map j
      rw [fst_conj]; ext i k; exact φsf _
  refine ⟨S, hS, φ', fun x => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun F : 𝔹 O D →ₐ[O] R => F x) cmp
    simpa [fA] using this
  · exact (blks_le_ker_iff_isBlk φ').2 (eQ ▸ Qblk)
  · have : φ' (uB O D).w = Q.w := by rw [← eQ]; rfl
    rw [this]; exact φss _
  · intro v g
    have : φ' ((uB O D).f v g) = Q.f v g := by
      rw [← eQ]; exact (map_f (uB O D) (φ' : 𝔹 O D →+* DualNumber R) v g).symm
    rw [this]
    have tr : Q.f v g = P0.f v g := by
      show Matrix.trace ((1 - epsilonMatrix (X' v)) * P0.c v g * (1 + epsilonMatrix (X' v))) - _ = Matrix.trace (P0.c v g) - _
      rw [Matrix.trace_mul_cycle, conj_inv, one_mul]; rfl
    have tr' : P0.f v g = φs ((uB O D).f v g) := map_f (uB O D) (φs : 𝔹 O D →+* DualNumber R) v g
    rw [tr, tr']
    exact φss _
  · intro v i k o
    have : φ' ((uB O D).c v (γ v) i k) = Q.c v (γ v) i k := by rw [← eQ]; rfl
    rw [this]
    show (((1 - epsilonMatrix (X' v)) * P0.c v (γ v) * (1 + epsilonMatrix (X' v))) i k).snd = 0
    rw [snd_conj]
    have e1 : (P0.c v (γ v) i k).snd = S * C v i k := φss _
    have e2 : (P0.c v (γ v)).map fst = M v := by ext a b; exact φsf _
    rw [e1, e2]
    have ht : S = (∏ w ∈ Finset.univ.erase v, s w) * s v := (Finset.prod_erase_mul _ _ (Finset.mem_univ v)).symm
    have := hX v i k o
    simp only [X', Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [ht]; linear_combination (∏ w ∈ Finset.univ.erase v, s w) * this

end ArtinAllFieldsProofs.DualNumberNormalField
