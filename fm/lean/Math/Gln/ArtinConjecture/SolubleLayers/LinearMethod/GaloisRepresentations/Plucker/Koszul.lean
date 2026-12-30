import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Rep.PluckerModels
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R ν ι κ m n : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype m] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R} {z : Place p} {X Y : ι → R}

theorem exists_of_split {D : Matrix m n R} {C} (h : HasModel A W T Z Q ℓ z D C) (hc : Fintype.card m + Fintype.card κ = Fintype.card n)
    (L : Matrix ι m R) (e : Matrix m ι R) (h1 : L * e = 1) (h2 : ∀ i j, (L * D) i j = X i * C (.inr i) j + Y i * C (.inl i) j) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n ⊕ κ ⊕ ι) R) (s f : Matrix ι (Fin n ⊕ κ ⊕ ι) R),
      HasModel A W T Z Q ℓ z (fromRows B (diagonal X * f + diagonal Y * s)) (fromRows s f) := by
  have key (N : Type) [AddCommGroup N] [Module R N] (x : _ → N) :
      mvec (fromRows (fromCols D e) (fromCols (L * D) 0)) x = 0 ↔ mvec D (x ∘ .inl) = 0 ∧ x ∘ .inr = 0 := by
    rw [rows_eq_zero, cols_zero, mvec_fromCols]
    refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => by rw [matVec_mul, a, b]; simp only [← matVecLin_apply, map_zero]; simp⟩
    have c := congrArg (matVecLin N L) a
    rw [map_add, map_zero, matVecLin_apply, matVecLin_apply, ← matVec_mul, ← matVec_mul, h1, matVec_one,
      show mvec (L * D) (x ∘ .inl) = 0 from funext b, zero_add] at c
    rw [c, ← matVecLin_apply e, map_zero, add_zero] at a
    exact ⟨a, c⟩
  have H : HasModel A W T Z Q ℓ z (fromRows (fromCols D e) (fromCols (L * D) 0)) (fromCols C 0) := by
    obtain ⟨u, P, hC⟩ := h
    use fun t => fromCols (u t) 0
    simp only [Presents, key, cols_zero]
    refine ⟨fun N _ _ _ _ => (P N).comp (f := (· ∘ Sum.inl)) ⟨fun _ a => a.1, fun x a y b c => ?_,
      fun x a => ⟨Sum.elim x 0, ⟨a, rfl⟩, rfl⟩⟩, fun N _ _ _ _ x a => hC N _ a.1⟩
    ext (j | j)
    exacts [congrFun c j, congrFun (a.2.trans b.2.symm) j]
  have f := (Fintype.equivFin m).symm
  have g : Fin (Fintype.card m) ⊕ κ ⊕ ι ≃ n ⊕ ι := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨_, (fromCols D e).submatrix f g, (fromCols C 0).submatrix .inl g, (fromCols C 0).submatrix .inr g, ?_⟩
  convert (H.reindex g).congr (D' := (fromRows (fromCols D e) (fromCols (L * D) 0)).submatrix (f.sumCongr (.refl ι)) g)
    (fun N _ _ x => by simp only [funext_iff]; exact (f.sumCongr (.refl ι)).forall_congr fun _ => Iff.rfl) using 1
  · ext (i | i) j
    · rfl
    · cases k : g j <;> simp [k, h2]
  · ext (i | i) j <;> rfl

variable (hℓ : ∀ i, IsLineMat (W (inK K (Q i).τ)) (W (inK K (Q i).φ)) (ℓ i) (X i) (Y i))
include hℓ

theorem exists_hasModel {d} (hZ : C.Gal.Defect K S Z z d) (hW : W.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q)
    (hκ : Fintype.card κ = Fintype.card ν * d) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n ⊕ κ ⊕ ι) R) (s f : Matrix ι (Fin n ⊕ κ ⊕ ι) R),
      HasModel A W (S ∪ primes K Q) Z Q ℓ z (fromRows B (diagonal X * f + diagonal Y * s)) (fromRows s f) := by
  classical
  obtain ⟨l, k, _, _, s, f, D, u, c, P, hD, hu⟩ := C.Gal.Koszul₄.exists_koszulModel' hZ hW hQ hZ.mem
  choose e he _ using fun i => (hℓ i).exists_unit
  let L (k : Type) (f : ι → k) (ℓ : ι → ν → R) : Matrix ι (k × ν) R := of fun i j => if j.1 = f i then ℓ i j.2 else 0
  have hL (N k : Type) [Fintype k] [AddCommGroup N] [Module R N] (f) (x : k × ν → N) (i) :
      mvec (L k f ℓ) x i = dot (ℓ i) fun a => x (f i, a) := by
    simp [mvec, dot_apply, L, Fintype.sum_prod_type]
  have hL' (k : Type) [Fintype k] : ∀ f (x : k × ν → R) i, (L k f ℓ *ᵥ x) i = ℓ i ⬝ᵥ fun a => x (f i, a) := hL R k
  have H : HasModel A W (S ∪ primes K Q) Z Q ℓ z D (fromRows (L k s ℓ) (L k f ℓ)) := ⟨u, P, fun N _ _ _ _ x hx => by
    ext (i | i)
    exacts [(hL N k s x i).trans (congrArg _ (hu N x hx i).1.symm), (hL N k f x i).trans (congrArg _ (hu N x hx i).2.symm)]⟩
  refine exists_of_split H (by simp [hκ, ← c]; ring) (L _ .inr ℓ) (L _ .inr e)ᵀ ?_ fun i j => ?_
  · ext i j
    refine (hL' (l ⊕ ι) .inr (L _ .inr e j) i).trans ?_
    by_cases h : i = j <;> simp [L, h, he, Matrix.one_apply]
  · have (x : _) : ((L (l ⊕ ι) .inr ℓ * D) *ᵥ x) i = X i * (L k f ℓ *ᵥ x) i + Y i * (L k s ℓ *ᵥ x) i := by
      simp only [← mulVec_mulVec, hL', hD, dotProduct_sub, dotProduct_mulVec, vecMul_sub, vecMul_one, (hℓ i).vecMul_τ,
        (hℓ i).vecMul_φ, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      ring
    simpa using this (Pi.single j 1)

theorem strict {B : Matrix m n R} {s f : Matrix ι n R} {u} (P : Presents (W.H1 A T Z) (fromRows B (diagonal X * f + diagonal Y * s)) u)
    (hC : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] (x : n → N),
      mvec (fromRows B (diagonal X * f + diagonal Y * s)) x = 0 → mvec (fromRows s f) x = coords K Q ℓ z fun t => mvec (u t) x)
    (hZ : IsStable K Z) (hz : z ∈ Z) (hW : W.IsRep A T) (hQ : IsNew K Z Q) {D}
    (hD : D = fromBlocks (fromRows B f) (fromRows 0 (diagonal Y)) (-s) (diagonal X)) :
    ∃ v, Presents (W.H1 A T (Z ∪ primes K Q)) D v ∧ ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N]
      (x : _ → N), mvec D x = 0 → ∀ t ∈ Z ×ˢ Z, mvec (v t) x = mvec (u t) (x ∘ .inl) := by
  have ms (N : Type) [AddCommGroup N] [Module R N] (x : _ → N) : mvec D x = 0 ↔
      mvec (fromRows B (diagonal X * f + diagonal Y * s)) (x ∘ .inl) = 0 ∧ ∀ i,
      mvec (fromRows s f) (x ∘ .inl) (.inl i) = X i • x (.inr i) ∧ mvec (fromRows s f) (x ∘ .inl) (.inr i) = -(Y i • x (.inr i)) := by
    have : mvec D x = Sum.elim (Sum.elim (mvec B (x ∘ .inl)) fun i => mvec f (x ∘ .inl) i + Y i • x (.inr i))
        fun i => -mvec s (x ∘ .inl) i + X i • x (.inr i) := by ext ((i | i) | i) <;> simp [hD, diagonal_apply, mvec]
    rw [this, rows_eq_zero]
    simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_add_eq_zero, C.Gal.Koszul₄.mvec_diagonal_mul_add]
    simp only [add_eq_zero_iff_eq_neg]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun i => by rw [b, c]; module⟩, fun i => ⟨c i, b i⟩⟩,
      fun ⟨⟨a, _⟩, c⟩ => ⟨⟨a, fun i => (c i).2⟩, fun i => (c i).1⟩⟩
  refine (presents_of_rel (fun N _ _ x b => (Z ×ˢ Z).indicator b = (fun t => mvec (u t) (x ∘ .inl)) ∧
    ∀ i, dot (ℓ i) (b ((Q i).w, z)) = x (.inr i)) ?_ ?_).imp fun _ h => ⟨h.1, fun N _ _ _ _ x hx t ht =>
      (Set.indicator_of_mem ht _).symm.trans (congrFun (h.2 N x hx).1 t)⟩
  · intro N N' _ _ _ _ _ _ _ _ f x b hb hr
    refine ⟨IsSymbol.map hb ((f.compLeft ν).restrictScalars A) fun g x => funext (map_matVec f _ x), ?_, fun i => ?_⟩
    · ext t i
      refine Eq.trans ?_ ((congrArg (fun c => f (c t i)) hr.1).trans (map_matVec f _ _ _))
      by_cases h : t ∈ Z ×ˢ Z <;> simp [h]
    · simp [← hr.2, dot_apply]
  intro N _ _ _ _
  have bij := bijOn_strict (hW.cobd (M := N)) hZ hz hQ
  have bl := fun i => isBlock_tensor (N := N) (hℓ i)
  simp only [ms]
  refine ⟨fun x ⟨hx, e⟩ => ?_, fun b hb => ?_, fun x x' hx hx' b hb b' hb' r r' => ⟨?_, ?_⟩⟩
  · have a : IsSymbol A (W.tensor N) _ Z _ := (P N).mapsTo hx
    rw [hC N _ hx] at e
    choose v h1 h2 h3 using fun i => (bl i).exists_coboundary ((commute (hQ.deep i)).map (W.tensor N))
      (rel (a.cocycle (stable hZ) hz) (hQ.deep i)) _ (e i).1 (e i).2
    obtain ⟨b, hb, e⟩ := bij.surjOn (a := (_, v)) ⟨a, fun i => ⟨(h2 i).symm, (h3 i).symm⟩⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    exact ⟨b, hb, e1, h1⟩
  · obtain ⟨a, e⟩ := bij.mapsTo hb
    obtain ⟨x, hx, e1⟩ := (P N).surjOn a
    dsimp only at e e1
    refine ⟨Sum.elim x fun i => dot (ℓ i) (b ((Q i).w, z)), ⟨hx, fun i => ?_⟩, e1.symm, fun _ => rfl⟩
    rw [Sum.elim_comp_inl, hC N x hx, e1]
    simp only [coords, Sum.elim_inl, Sum.elim_inr, e, map_sub, MatRep.tensor_apply, dot_matVec, (hℓ i).vecMul_τ,
      (hℓ i).vecMul_φ, map_smul, LinearMap.smul_apply]
    constructor <;> module
  · rintro rfl
    have e := r.1.trans r'.1.symm
    refine bij.injOn hb hb' (Prod.ext e (funext fun i => sub_eq_zero.1 ((bl i).ker_inj _ (by simp [r.2, r'.2]) ?_)))
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact ((bij.mapsTo hb).2 i).2.symm.trans ((congrFun e _).trans ((bij.mapsTo hb').2 i).2)
  · rintro rfl
    ext (j | i)
    · exact congrFun ((P N).injOn hx.1 hx'.1 (r.1.symm.trans r'.1)) j
    · rw [← r.2, ← r'.2]

omit hℓ

theorem det_comb [DecidableEq n] [DecidableEq κ] (B : Matrix n (n ⊕ κ ⊕ ι) R) (U : Matrix κ _ R) (s f : Matrix ι _ R) :
    (fromRows B (fromRows U (diagonal X * f + diagonal Y * s))).det =
      ∑ J : Finset ι, (fromRows B (fromRows U (.of (J.piecewise f s)))).det * ((∏ i ∈ J, X i) * ∏ i ∈ Jᶜ, Y i) := by
  obtain ⟨F, hF⟩ : ∃ F : MultilinearMap R (fun _ : ι => n ⊕ κ ⊕ ι → R) R, ∀ g, (fromRows B (fromRows U (.of g))).det = F g :=
    ⟨((detRowAlternating (n := n ⊕ κ ⊕ ι) (R := R)).toMultilinearMap.currySum B).currySum U, fun _ => rfl⟩
  rw [show diagonal X * f + diagonal Y * s = .of ((fun i => X i • f i) + fun i => Y i • s i) by ext; simp, hF, F.map_add_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  have := F.map_smul_univ (J.piecewise X Y) (J.piecewise f s)
  rw [Finset.prod_piecewise, Finset.univ_inter] at this
  rw [hF]
  refine (congrArg _ (funext fun w => ?_)).trans (this.trans (mul_comm _ _))
  by_cases h : w ∈ J <;> simp [Finset.piecewise, h]

theorem stable_tame (h : IsLevel K S) : IsStable K (S \ pPlaces p) :=
  fun g hg w hw => ⟨h.stable g hg w hw.1, mt Place.smul_mem_pPlaces.1 hw.2⟩

theorem tame_union (h : IsLevel K S) (hQ : IsNew K S Q) : S \ pPlaces p ∪ primes K Q = (S ∪ primes K Q) \ pPlaces p := by
  rw [Set.union_diff_distrib]; congr 1
  exact Set.ext fun w => iff_self_and.2 fun a b => hQ.disjoint h.stable a (h.pPlaces_subset b)

theorem defect (hK : TotallyComplex K.toSubgroup) (h : IsLevel K S) (hz : z ∈ S \ pPlaces p) :
    C.Gal.Defect K S (S \ pPlaces p) z (K.toSubgroup.index / 2) :=
  ⟨hK, h, stable_tame h, fun _ a => a.1, hz, 0, Fin.elim0, ⟨fun i => i.elim0, fun _ a => (a.1.2 a.2).elim, fun i => i.elim0⟩, by simp⟩

end ArtinSoluble.L.Rep.PluckerModels
