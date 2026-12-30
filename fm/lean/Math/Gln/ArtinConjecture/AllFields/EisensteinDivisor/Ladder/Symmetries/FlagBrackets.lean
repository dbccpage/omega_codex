import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.BaseRing
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FlagBrackets
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R B : Type} [CommRing O] [IsCoef p O] [CommRing R] [CommRing B]
  {Th : Theory E O} {n : ℕ} {S : F.Lev} {b : Frame F}

def dirs (P : GPt F n B) (y : B →+* R) (s : B) : Submodule R ((F.G → Fin n → R) × (F.Prime → Mat n R)) where
  carrier := {x | ∃ d ∈ Der y ∅, d s = 0 ∧ ∀ c, d (P.coord c) = GPt.coord ⟨0, fun g => ⟨0, x.1 g⟩, x.2, 0⟩ c}
  zero_mem' := ⟨0, zero_mem _, rfl, fun c => by cases c <;> rfl⟩
  add_mem' := fun ⟨d, a, z, e⟩ ⟨d', a', z', e'⟩ => ⟨d + d', add_mem a a', by simp [z, z'], fun c => by
    rw [Pi.add_apply, e, e']; cases c <;> simp [GPt.coord]⟩
  smul_mem' r _ := fun ⟨d, a, z, e⟩ => ⟨r • d, Submodule.smul_mem _ _ a, by simp [z], fun c => by
    rw [Pi.smul_apply, e]; cases c <;> simp [GPt.coord]⟩

def Col (P : GPt F n B) (s : B) (v : F.Prime) (i l : Fin (n + 1)) : Prop := ∃ δ : Derivation ℤ B B, δ s = 0 ∧
  ∀ c, δ (P.coord c) = GPt.coord ⟨0, fun _ => ⟨0, 0⟩, fun w a e => if w = v then if e = l then P.k v a i else 0 else 0, 0⟩ c

variable {P : GPt F n B} {s : B} {v : F.Prime} {i m l : Fin (n + 1)}

theorem Col.trans (h : Col P s v i m) (h' : Col P s v m l) (ne : i ≠ l) : Col P s v i l := by
  obtain ⟨d, z, e⟩ := h
  obtain ⟨d', z', e'⟩ := h'
  refine ⟨⁅d, d'⁆, by simp [Derivation.commutator_apply, z, z'], fun c => ?_⟩
  rw [Derivation.commutator_apply, e, e']
  have k a c := e (.k v a c)
  have k' a c := e' (.k v a c)
  simp only [GPt.coord] at k k'
  cases c <;> simp [GPt.coord, apply_ite d, apply_ite d', k, k', ne]

theorem chain {r : Fin (n + 1) → Fin (n + 1) → Prop} (h : ∀ j : Fin n, r j.castSucc j.succ) (t : ∀ i m l, r i m → r m l → i ≠ l → r i l)
    (lt : i < l) : r i l := by
  induction l using Fin.induction with
  | zero => simp at lt
  | succ j ih =>
    obtain rfl | k := (Fin.le_castSucc_iff.2 lt).eq_or_lt
    exacts [h j, t _ _ _ (ih k) (h j) lt.ne]

theorem single_eq (k : Mat n R) : Pi.single (M := fun _ => Mat n R) v (k * Matrix.single i l 1) =
    fun w a e => if w = v then if e = l then k a i else 0 else 0 := by
  ext w a e; split_ifs with h h' <;> simp [*]

theorem exists_strict {u} {k K : Mat n R} (h : IsUni (!u) k) (hK : ∀ i l, ¬ Out u i l → K i l = 0) :
    ∃ X, K = k * X ∧ ∀ i l, ¬ Out u i l → X i l = 0 := by
  let w (i : Fin (n + 1)) : ℤ := if u then -i else i
  have o i l : Out u i l ↔ w i < w l := by cases u <;> simp [Out, w]
  have tri : k.BlockTriangular w := fun i l lt => h.1 i l (by cases u <;> simpa [Out, w] using lt)
  have det : k.det = 1 := by
    rw [← Finset.prod_eq_one (s := .univ) fun i _ => h.2 i]
    cases u
    exacts [Matrix.det_of_upperTriangular fun i l lt => h.1 i l lt, Matrix.det_of_lowerTriangular _ fun i l lt => h.1 i l lt]
  have := k.invertibleOfIsUnitDet (by simp [det])
  refine ⟨k⁻¹ * K, by simp, fun i l e => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun m _ => ?_⟩
  by_cases c : Out u m l
  · exact mul_eq_zero_of_left (Matrix.blockTriangular_inv_of_blockTriangular tri (by rw [o] at c e; omega)) _
  · exact mul_eq_zero_of_right _ (hK _ _ c)

theorem exists_descend {T : Set B} {d : B → B ⧸ Ideal.span T} (hd : d ∈ Der (Ideal.Quotient.mk _) T) :
    ∃ δ : Derivation ℤ (B ⧸ Ideal.span T) (B ⧸ Ideal.span T), ∀ a, δ (Ideal.Quotient.mk _ a) = d a := by
  let f : B →+ _ := .mk' d hd.1
  have z a (h : a ∈ Ideal.span T) : d a = 0 := by
    induction h using Submodule.span_induction with
    | mem a h => exact hd.2.2 a h
    | zero => exact f.map_zero
    | add a c _ _ x y => rw [hd.1, x, y, add_zero]
    | smul a c m x => simp [hd.2.1, x, Ideal.Quotient.eq_zero_iff_mem.2 m]
  let g : B ⧸ Ideal.span T →+ B ⧸ Ideal.span T := QuotientAddGroup.lift _ f z
  exact ⟨.mk' g.toIntLinearMap (Ideal.Quotient.mk_surjective.forall₂.2 hd.2.1), fun _ => rfl⟩

theorem der_nat {y : B →+* R} {d} (hd : d ∈ Der y ∅) (n : ℕ) : d n = 0 := by
  induction n with
  | zero => simpa using hd.1 0 0
  | succ n ih => rw [Nat.cast_succ, hd.1, ih]; simpa using hd.2.1 1 1

theorem der_one {y : B →+* R} {d} (hd : d ∈ Der y ∅) : d ((1 : Mat n B) i l) = 0 := by
  simpa [Matrix.one_apply] using der_nat hd (if i = l then 1 else 0)

theorem flag_mem (𝒜 : Base O (n + 1) b S) {s : 𝒜.A} {c : ℕ} (flag : ∀ α d, 𝒜.IsFlagDer α d → (c : 𝒜.A ⧸ 𝒜.root α) ∣ d s)
    {y : 𝒜.A →+* R} (hc : (c : R) = 0) (ht : y (𝒜.P.t (.last n)) = 0) (wild : Wild v) (triv : ∀ g ∈ Dec v, ((𝒜.P.map y).x g).y = 1)
    {K : Mat (n + 1) R} (hK : ∀ i l, ¬ Out (up v) i l → K i l = 0) : (0, Pi.single v K) ∈ dirs 𝒜.P y s := by
  let T : Set 𝒜.A := {a | a = c ∨ a = 𝒜.P.t (.last n) ∨ ∃ g ∈ Dec v, ∃ i l, a = (𝒜.P.x g).y i l - (1 : Mat _ _) i l}
  let q := Ideal.Quotient.mk (Ideal.span T)
  have q0 {a} (h : a ∈ T) : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)
  have uni {R : Type} [CommRing R] (f : 𝒜.A →+* R) : IsUni (!up v) ((𝒜.P.map f).k v) :=
    ⟨fun i l h => by simp [((InitialPoints₂.isLocPt 𝒜).uni v).1 i l h], by simp [((InitialPoints₂.isLocPt 𝒜).uni v).2]⟩
  have loc g (hg : g ∈ Dec v) i l : q ((𝒜.P.loc v g).y i l) = (1 : Mat _ _) i l := by
    have e : ((𝒜.P.map q).x g).y = 1 := by
      ext i l; simpa [sub_eq_zero, Matrix.one_apply] using q0 (.inr (.inr ⟨g, hg, i, l, rfl⟩))
    change ((𝒜.P.loc v g).map q).y i l = _
    rw [← GPt.loc_map, GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, e, orderMul_one]
    refine congrFun₂ (?_ : triangularAlgebraMul _ (uinv _ _) _ = 1) i l
    exact congrArg El.y ((uni q).uinv _).2.1
  have simple (α : Root F (n + 1)) (e : α.v = v) : Col (𝒜.P.map q) (q s) v α.k α.i := by
    subst e
    obtain ⟨d, hd, -⟩ := InitialPoints₂.existsUnique_flagDer 𝒜 α
    have lt := α.j.castSucc_lt_succ
    let f : 𝒜.A ⧸ 𝒜.root α →+* 𝒜.A ⧸ Ideal.span T := Ideal.Quotient.factor (sup_le (Ideal.span_le.2 (by
      rintro _ (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) <;> refine Ideal.Quotient.eq_zero_iff_mem.1 (?_ : q _ = 0)
      · simp [GPt.δ, loc g hg]
      · exact (loc g hg.1 _ _).trans (Matrix.one_apply_ne (by unfold Root.i Root.k; split_ifs <;> omega))))
      (Ideal.span_mono (Set.singleton_subset_iff.2 (.inr (.inl rfl)))))
    have fq a : f (Ideal.Quotient.mk _ a) = q a := rfl
    have co c := (GPt.coord_map ..).symm.trans (congrArg (·.coord c) hd.flag)
    obtain ⟨δ, e⟩ := exists_descend (T := T) (d := f ∘ d) ⟨by simp [hd.der.1], by simp [hd.der.2.1, fq, q], fun a h => by
      suffices d a = 0 by simp [this]
      obtain rfl | rfl | ⟨g, -, i, l, rfl⟩ := h
      exacts [der_nat hd.der c, co (.t _), ((AddMonoidHom.mk' d hd.der.1).map_sub _ _).trans (sub_eq_zero.2 ((co (.y g i l)).trans (der_one hd.der).symm))]⟩
    refine ⟨δ, (e s).trans (zero_dvd_iff.1 (q0 (.inl rfl) ▸ map_dvd f (flag α d hd))), fun c => ?_⟩
    rw [GPt.coord_map]
    refine (e _).trans ?_
    rw [Function.comp_apply, co, GPt.flagVec, triangularAlgebraMul_eq_mul_of_triangular _ (uni _).1 (fun i l o => Matrix.single_apply_of_ne _ _ _ _ _ (by
      rintro ⟨rfl, rfl⟩; unfold Root.i Root.k Out at o; cases h : up α.v <;> simp [h, lt.not_gt] at o)), single_eq]
    cases c <;> simp [GPt.coord, apply_ite f, fq]
  have col i l (o : Out (up v) i l) : Col (𝒜.P.map q) (q s) v i l := by
    have h j := simple ⟨v, wild, j⟩ rfl
    simp only [Root.i, Root.k, Out] at h o
    split_ifs at h o
    exacts [chain (r := fun l i => Col _ _ v i l) h (fun _ _ _ a c ne => c.trans a ne.symm) o, chain h (fun _ _ _ => Col.trans) o]
  let f := Ideal.Quotient.lift (Ideal.span T) y fun _ h => (Ideal.span_le (I := RingHom.ker y)).2 (by
    rintro _ (rfl | rfl | ⟨g, hg, i, l, rfl⟩)
    exacts [by simpa, ht, by simpa [sub_eq_zero, Matrix.one_apply] using congrFun₂ (triv g hg) i l]) h
  have fq a : f (q a) = y a := rfl
  obtain ⟨X, rfl, hX⟩ := exists_strict (uni y) hK
  change X ∈ (dirs 𝒜.P y s).comap (LinearMap.inr R _ _ ∘ₗ LinearMap.single R (fun _ => Mat (n + 1) R) v ∘ₗ LinearMap.mulLeft R ((𝒜.P.map y).k v))
  rw [show X = ∑ i, ∑ l, X i l • Matrix.single i l (1 : R) by simpa using X.matrix_eq_sum_single]
  refine sum_mem fun i _ => sum_mem fun l _ => ?_
  by_cases o : Out (up v) i l
  swap; · rw [hX i l o, zero_smul]; exact zero_mem _
  obtain ⟨δ, z, e⟩ := col i l o
  refine Submodule.smul_mem _ _ (?_ : (0, Pi.single v (_ * _)) ∈ dirs 𝒜.P y s)
  rw [single_eq]
  refine ⟨fun a => f (δ (q a)), ⟨by simp, by simp [fq], nofun⟩, by simp [z], fun c => ?_⟩
  simp only [← GPt.coord_map _ q, e]
  cases c <;> simp [GPt.coord, apply_ite f, fq]

end ArtinAllFields.EisensteinLadder.FlagBrackets
