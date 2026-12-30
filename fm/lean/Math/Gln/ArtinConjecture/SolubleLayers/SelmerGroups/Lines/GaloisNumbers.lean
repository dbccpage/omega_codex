import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.MatrixExistence
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GaloisForms.Plucker
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Level
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

namespace ArtinSoluble.MatRep
open Matrix Lines Charts

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R} {X Y : ι → R} {M : GalMat R ι}

theorem exists_isGalMat (hp : p ≠ 2) (hb : IsBalanced E K S Z) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat (ρ (inK K (Q i).τ)) (ρ (inK K (Q i).φ)) (ℓ i) (X i) (Y i)) :
    ∃ M, ρ.IsGalMat A S Z Q ℓ X Y M := Lines.exists_galMat hb hρ hQ hℓ

theorem IsGalMat.selIdeal_eq (hM : ρ.IsGalMat A S Z Q ℓ X Y M) (hb : IsBalanced E K S Z)
    (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat (ρ (inK K (Q i).τ)) (ρ (inK K (Q i).φ)) (ℓ i) (X i) (Y i)) :
    ρ.selmerDetIdeal A (S ∪ primes K Q) (Z ∪ primes K Q) = Ideal.span {M.form X Y} :=  by
  rw [← M.det_strict]
  exact (presents_strict hM hb.stable hρ (hQ.anti fun _ a => (hb.upper a).1) hℓ).choose_spec.symbolIdeal_eq

theorem IsGalMat.map [Algebra A' R'] (hM : ρ.IsGalMat A S Z Q ℓ X Y M) (hb : IsBalanced E K S Z)
    (hρ : ρ.IsRep A (S ∪ primes K Q)) (f : R →+* R') (j : A →+* A') [IsLocalHom j]
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    (ρ.map f).IsGalMat A' S Z Q (fun i => f ∘ ℓ i) (f ∘ X) (f ∘ Y) (M.map f) := by
  obtain ⟨u, P, z, hz, H, e⟩ := hM
  algebraize [f, j, f.comp (algebraMap A R)]
  have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  have k : fromRows (M.map f).B ((M.map f).rows (f ∘ X) (f ∘ Y)) = (fromRows M.B (M.rows X Y)).map f := by
    ext (i | i) j <;> simp [GalMat.rows]
  rw [IsGalMat, k]
  refine ⟨fun t => (u t).map f, (hρ.base R').presents_H1_extend A' (balanced_relaxed hb Q).level.toIsPrimeSet hb.stable
    (P.base_symbol R'), z, hz, H.map f, (congrArg (Matrix.map · f) e).trans ?_⟩
  rw [Matrix.map_add _ (map_add f), Matrix.map_mul]; congr 1
  ext (i | i) j <;> exact f.map_dotProduct _ _

namespace Lined

theorem map [Algebra A' R'] (h : ρ.Lined A E S Z Q ℓ) (f : R →+* R') (j : A →+* A') [IsLocalHom j]
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) : (ρ.map f).Lined A' E S Z Q fun i => f ∘ ℓ i := by
  algebraize [f, j, f.comp (algebraMap A R)]
  have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  exact ⟨h.odd, h.bal, (h.rep.base R').extend A', h.new, fun i => by simpa using (h.line i).map f⟩

theorem comp (h : ρ.Lined A E S Z Q ℓ) (e : ι' ↪ ι) : ρ.Lined A E S Z (Q ∘ e) (ℓ ∘ e) := 
  ⟨h.odd, h.bal, h.rep, h.new.comp e, fun _ => h.line _⟩

theorem sf_coboundary_eq_zero (h : ρ.Lined A E S Z Q ℓ) (v : ν → R) : sf K Q ℓ (cobd ρ.lin v) = 0 := by
  ext (i | i) <;> simp [dotProduct_mulVec, rep_τ h, rep_φ h]

theorem exists_cocycleMap (h : ρ.Lined A E S Z Q ℓ) (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) :
    ∃ c : (Fin M.n ⊕ ι → R) →ₗ[R] K.toSubgroup → ν → R, (∀ x, M.B *ᵥ x = 0 → sf K Q ℓ (c x) = M.C *ᵥ x) ∧
      (∀ x, M.B *ᵥ x = 0 → c x ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z) ∧
      (∀ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, ∃ x v, M.B *ᵥ x = 0 ∧ k = c x + cobd ρ.lin v) ∧
      ((∀ z ∈ Z, localInv ρ.lin z = ⊥) → ∀ x, M.B *ᵥ x = 0 → c x ∈ LinearMap.range (cobd ρ.lin) → x = 0) := by
  obtain ⟨n, v, hv⟩ := h.bal.isPrimeSet.exists_reps
  obtain ⟨z, hz⟩ := E.nonempty_Pbar.mono h.bal.lower
  obtain ⟨o, -⟩ := hv.surj z hz
  have ho := hv.mem o
  have st := stable h.bal.stable
  obtain ⟨u, P, hC⟩ := hasModel h hM ho
  refine ⟨LinearMap.pi fun g => (u (v o, g • v o)).mulVecLin, fun x hx => (hC R x hx).symm, fun x hx => ?_, fun k hk => ?_,
    fun hr x hx ⟨y, hy⟩ => (P R).injOn hx (mulVec_zero _) ?_⟩
  · have a : IsSymbol A ρ.lin _ Z _ := (P R).mapsTo hx
    exact ⟨a.cocycle st ho, a.mem_trivialOn st ho⟩
  · choose y hy using fun i => hk.2 _ (hv.mem i)
    obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hk.1 (h.rep.mono Set.subset_union_left).cobd
      (Selmer.mem_iff_of_reps hv h.bal.stable) (fun i j g => hv.inj i j g g.2) y hy
    obtain ⟨x, hx, rfl⟩ := (P R).surjOn hb
    exact ⟨x, y o, hx, funext fun g => (eq_sub_iff_add_eq.1 (e o o g)).symm⟩
  · have a : IsSymbol A ρ.lin _ Z _ := (P R).mapsTo hx
    have key : ∀ z ∈ Z, mvec (u (z, v o)) x = y := fun z hz => sub_eq_zero.1 ((hr z hz).le fun g hg => by
      have := a.cocycle_eq st ho hz g
      rw [hg] at this
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact ((congrFun hy g).trans this).symm)
    funext ⟨z, z'⟩
    refine Eq.trans ?_ (mulVec_zero _).symm
    by_cases hz : z ∈ Z ∧ z' ∈ Z
    · exact (a.eq_sub ho hz.1 hz.2).trans (sub_eq_zero.2 ((key _ hz.1).trans (key _ hz.2).symm))
    · exact a.zero _ _ hz

theorem exists_galMat (h : ρ.Lined A E S Z Q ℓ) :
    ∃ M, ρ.IsGalMat A S Z Q ℓ 0 0 M ∧ M.vec = ρ.galVec A S Z Q ℓ ∧ M.image = ρ.lineSpace A S Z Q ℓ := by
  have H : ∃ M, ρ.IsGalMat A S Z Q ℓ 0 0 M :=
    exists_isGalMat h.odd h.bal (h.rep.mono Set.subset_union_left) h.new fun i => rep_τ h i ▸ h.line i
  obtain ⟨c, c1, c2, c3, -⟩ := h.exists_cocycleMap H.choose_spec
  refine ⟨_, H.choose_spec, by rw [galVec, dif_pos H], le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, c2 x hx, c1 x hx⟩
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨x, v, hx, rfl⟩ := c3 k hk
    exact ⟨x, hx, by rw [map_add, h.sf_coboundary_eq_zero, add_zero, c1 x hx]; rfl⟩

theorem nonempty (h : ρ.Lined A E S Z Q ℓ) : Z.Nonempty := E.nonempty_Pbar.mono h.bal.lower

theorem galVec_eq_of_hasModel [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) {z} (hz : z ∈ Z) {B : Matrix ι' (ι' ⊕ ι) R} {C}
    (H : HasModel A ρ (S ∪ primes K Q) Z Q ℓ z B C) :
    ∃ u : Rˣ, ∀ a, ρ.galVec A S Z Q ℓ a = u * (fromRows B (C.submatrix a id)).det := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  rw [← e]
  exact DetForm.exists_unit (H.exists_factor (hasModel h hM hz)) ((hasModel h hM hz).exists_factor H)

theorem galVec_eq [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) :
    ∃ u : Rˣ, ∀ a, ρ.galVec A S Z Q ℓ a = u * M.vec a := 
  h.galVec_eq_of_hasModel h.nonempty.some_mem (hasModel h hM h.nonempty.some_mem)

theorem galVec_map [IsLocalRing R'] [Algebra A' R'] (h : ρ.Lined A E S Z Q ℓ) (f : R →+* R') (j : A →+* A')
    [IsLocalHom j] (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    ∃ u : R'ˣ, ∀ a, (ρ.map f).galVec A' S Z Q (fun i => f ∘ ℓ i) a = u * f (ρ.galVec A S Z Q ℓ a) := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  have := hM.map h.bal (h.rep.mono Set.subset_union_left) f j hf
  rw [show ⇑f ∘ (0 : ι → R) = 0 from funext fun _ => map_zero f] at this
  simpa only [GalMat.vec_map, e] using (h.map f j hf).galVec_eq this

theorem selIdeal_eq (h : ρ.Lined A E S Z Q ℓ) : ρ.selmerDetIdeal A S Z = Ideal.span {ρ.galVec A S Z Q ℓ Sum.inl} := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨u, P, -⟩ := (hasModel h hM hz).shrink h hz id subset_rfl Set.subset_union_left h.new.not_mem
    fun w hw _ => Set.mem_iUnion.1 hw
  rw [← e]; exact P.symbolIdeal_eq

theorem galVec_comp [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) (e : ι' ↪ ι) :
    ∃ u : Rˣ, ∀ a, ρ.galVec A S Z (Q ∘ e) (ℓ ∘ e) a =
      u * ρ.galVec A S Z Q ℓ (Function.extend e (Sum.map e e ∘ a) Sum.inl) := by
  classical
  obtain ⟨M, hM, hv, -⟩ := h.exists_galMat
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨u, P, hC⟩ := (hasModel h hM hz).shrink (T := S ∪ primes K (Q ∘ e)) h hz (Subtype.val (p := (· ∉ Set.range e)))
    Set.subset_union_left (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨e i, subset_rfl⟩))
    (fun k a => k.2 ((Set.mem_iUnion.1 (a.resolve_left (h.new.not_mem _))).imp fun i ⟨g, hg, a⟩ => h.new.inj _ _ g hg a))
    fun w hw a => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      exact ⟨⟨i, by rintro ⟨j, rfl⟩; exact a (.inr (Set.mem_iUnion.2 ⟨j, hi⟩))⟩, hi⟩
  have H : HasModel A ρ _ Z (Q ∘ e) (ℓ ∘ e) z _ (M.C.submatrix (Sum.map e e) id) :=
    ⟨u, P, fun N _ _ _ _ x hx => funext fun i => (congrFun (hC N x hx) (Sum.map e e i)).trans (by cases i <;> rfl)⟩
  let g : (Fin M.n ⊕ {i // i ∉ Set.range e}) ⊕ ι' ≃ Fin M.n ⊕ ι := (Equiv.sumAssoc _ _ _).trans (.sumCongr (.refl _)
    ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (.ofInjective e e.injective) (.refl _)).trans (.sumCompl (· ∈ Set.range e)))))
  refine ((h.comp e).galVec_eq_of_hasModel hz (H.reindex g)).imp fun u hu a => ?_
  rw [hu, ← hv, GalMat.vec, ← det_submatrix_equiv_self g]
  congr 2
  ext ((i | i) | i) j
  · rfl
  · exact congrArg (M.C · (g j)) (Function.extend_apply' (Sum.map e e ∘ a) Sum.inl i.1 i.2).symm
  · exact congrArg (M.C · (g j)) (e.injective.extend_apply (Sum.map e e ∘ a) Sum.inl i).symm

theorem galVec_comp_embedding [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) (e : ι' ↪ ι) :
    ∃ u : Rˣ, ∀ J, ρ.galVec A S Z (Q ∘ e) (ℓ ∘ e) (sel J) = u * ρ.galVec A S Z Q ℓ (sel (J.map e)) := by
  refine (h.galVec_comp e).imp fun u hu J => ?_
  rw [hu]; congr 2; funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    by_cases hj : j ∈ J <;> simp [e.injective.extend_apply, sel, hj]
  · rw [Function.extend_apply' _ _ _ hi, sel, if_neg fun a => hi ((Finset.mem_map.1 a).imp fun _ => And.right)]

theorem galVec_union [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) {T : Set (Place p)} (hT : IsStable K T)
    {v : ι' → Place p} (hv : IsReps K T v) (hw : ∀ i, v i ∉ S ∪ primes K Q) {φ : ι' → K.toSubgroup}
    (hφ : ∀ i, (v i).IsFrob K (φ i)) :
    ∃ u : Rˣ, ∀ a, ρ.galVec A (S ∪ T) (Z ∪ T) Q ℓ a = u * ((∏ i, (1 - ρ (φ i)).det) * ρ.galVec A S Z Q ℓ a) := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨u, P, hC⟩ := hasModel h hM hz
  have hb := balanced_relaxed h.bal Q
  have hd : ∀ w ∈ T, w ∉ S ∪ primes K Q := fun w a => by
    obtain ⟨i, g, hg, rfl⟩ := hv.surj w a
    exact mt (hb.level.stable.smul_mem_iff hg).1 (hw i)
  have hP : IsPrimeSet K T := ⟨hT, (Set.finite_range fun i => (v i).char).subset (by
    rintro _ ⟨w, a, rfl⟩
    obtain ⟨i, g, hg, rfl⟩ := hv.surj w a
    exact ⟨i, by simp⟩)⟩
  have h' : ρ.Lined A E (S ∪ T) (Z ∪ T) Q ℓ := ⟨h.odd, balanced_union h.bal hP fun w a b => hd w a (.inl b),
    h.rep.mono Set.subset_union_left, ⟨h.new.deep, fun i a => a.elim (h.new.not_mem i)
      fun a => hd _ a (.inr (h.new.isReps.mem i)), h.new.inj⟩, h.line⟩
  have eT : (S ∪ T ∪ primes K Q) \ (S ∪ primes K Q) = T := by
    rw [Set.union_right_comm]; exact Set.ext fun w => ⟨fun a => a.1.resolve_left a.2, fun a => ⟨.inr a, hd w a⟩⟩
  obtain ⟨N, u', P', hu'⟩ := Selmer.presents_level hb.level.stable (balanced_relaxed h'.bal Q).level.stable hb.stable
    (fun _ a => (hb.upper a).1) (Set.union_subset_union_left _ Set.subset_union_left) h.nonempty
    (h.rep.mono Set.subset_union_left) (by rwa [eT]) hφ P
  rw [eT] at P'
  have H : HasModel A ρ _ (Z ∪ T) Q ℓ z _ (fromCols M.C 0) := ⟨u', P', fun N _ _ _ _ x hx => by
    rw [← fromRows_fromCols_eq_fromBlocks, rows_eq_zero, cols_zero] at hx
    simp only [cols_zero, hC N _ hx.1, coords, fun g => hu' (z, _) ⟨hz, stable hb.stable g z hz⟩]⟩
  let g : (Fin M.n ⊕ ν × ι') ⊕ ι ≃ (Fin M.n ⊕ ι) ⊕ ν × ι' :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl _) (.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  refine (h'.galVec_eq_of_hasModel (.inl hz) (H.reindex g)).imp fun u hu a => ?_
  rw [hu, ← e, mul_comm _ (M.vec a), GalMat.vec, ← det_blockDiagonal, ← det_fromBlocks_zero₁₂ _ N,
    ← det_submatrix_equiv_self g]
  congr 2
  ext ((i | i) | i) j <;> rfl

theorem galVec_add_prime [IsLocalRing R] (h : ρ.Lined A E S Z Q ℓ) {w : Place p} (hw : w ∉ S ∪ primes K Q)
    {φ : K.toSubgroup} (hφ : w.IsFrob K φ) :
    ∃ u : Rˣ, ∀ a, ρ.galVec A (S ∪ w.prime K) (Z ∪ w.prime K) Q ℓ a = u * ((1 - ρ φ).det * ρ.galVec A S Z Q ℓ a) := by
  simpa using h.galVec_union (ι' := Unit) (Place.isPrimeSet_prime K w).stable (v := fun _ => w)
    ⟨fun _ => Place.mem_prime_self _ _, fun _ a => ⟨(), a⟩, fun _ _ _ _ _ => rfl⟩ (fun _ => hw) fun _ => hφ

theorem mem_range_cobd (h : ρ.Lined A E S Z Q ℓ) {a : ι → ι ⊕ ι} (ha : IsUnit (ρ.galVec A S Z Q ℓ a))
    {k : K.toSubgroup → ν → R} (hk : k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z) (h0 : ∀ i, sf K Q ℓ k (a i) = 0) :
    k ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  obtain ⟨c, c1, -, c3, -⟩ := h.exists_cocycleMap hM
  obtain ⟨x, v, hx, rfl⟩ := c3 k hk
  rw [map_add, h.sf_coboundary_eq_zero, add_zero, c1 x hx] at h0
  rw [← e] at ha
  obtain ⟨H, -, -, h3, -⟩ := M.exists_basis _ ha
  rw [← h3 x hx, show M.C.submatrix a id *ᵥ x = 0 from funext h0]; simp

theorem exists_chart (h : ρ.Lined A E S Z Q ℓ) {J : Finset ι} (hJ : IsUnit (ρ.galVec A S Z Q ℓ (sel J))) :
    ∃ G : Matrix ι ι R, ρ.lineSpace A S Z Q ℓ = graph J G ∧
      ρ.galVec A S Z Q ℓ = ρ.galVec A S Z Q ℓ (sel J) • pluckerVector₂ (frame J G) := by
  obtain ⟨M, -, e, e'⟩ := h.exists_galMat
  rw [← e] at hJ
  rw [← e, ← e']
  exact (M.exists_chart J hJ).imp fun _ a => ⟨a.1, funext a.2⟩

theorem det_ne_zero_iff [IsDomain R] (h : ρ.Lined A E S Z Q ℓ) (hr : ∀ z ∈ Z, localInv ρ.lin z = ⊥)
    (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) (g : Matrix ι _ R) (P : (ι ⊕ ι → R) → Prop) (hP : ∀ x, g *ᵥ x = 0 ↔ P (M.C *ᵥ x)) :
    (fromRows M.B g).det ≠ 0 ↔ ∀ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, P (sf K Q ℓ k) →
      k ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨c, c1, c2, c3, c4⟩ := h.exists_cocycleMap hM
  have key : ∀ x, fromRows M.B g *ᵥ x = 0 ↔ M.B *ᵥ x = 0 ∧ P (sf K Q ℓ (c x)) := fun x => by
    exact (rows_eq_zero M.B g x).trans (and_congr_right fun hx => by rw [c1 x hx, ← hP, funext_iff]; rfl)
  simp only [Ne, ← exists_mulVec_eq_zero_iff, key, not_exists, not_and', not_not]
  refine ⟨fun H k hk h0 => ?_, fun H x hx => c4 hr x hx.1 (H _ (c2 x hx.1) hx.2)⟩
  obtain ⟨x, v, hx, rfl⟩ := c3 k hk
  rw [map_add, h.sf_coboundary_eq_zero, add_zero] at h0
  simp [H x ⟨hx, h0⟩]

theorem galVec_ne_zero_iff [IsDomain R] (h : ρ.Lined A E S Z Q ℓ) (hr : ∀ z ∈ Z, localInv ρ.lin z = ⊥) (a : ι → ι ⊕ ι) :
    ρ.galVec A S Z Q ℓ a ≠ 0 ↔ ∀ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, (∀ i, sf K Q ℓ k (a i) = 0) →
      k ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  rw [← e]; exact h.det_ne_zero_iff hr hM _ (fun v => ∀ i, v (a i) = 0) fun _ => funext_iff

theorem form_ne_zero_iff [IsDomain R] (h : ρ.Lined A E S Z Q ℓ) (hr : ∀ z ∈ Z, localInv ρ.lin z = ⊥) (x y : ι → R) :
    ∑ J, ρ.galVec A S Z Q ℓ (sel J) * ((∏ i ∈ J, x i) * ∏ i ∈ Jᶜ, y i) ≠ 0 ↔
      ∀ k ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, (∀ i, x i * sf K Q ℓ k (.inr i) + y i * sf K Q ℓ k (.inl i) = 0) →
        k ∈ LinearMap.range (cobd ρ.lin) := by
  obtain ⟨M, hM, e, -⟩ := h.exists_galMat
  rw [← e, ← M.form_eq]
  exact h.det_ne_zero_iff hr hM _ (fun v => ∀ i, x i * v (.inr i) + y i * v (.inl i) = 0) fun v =>
    funext_iff.trans (forall_congr' fun i => (mvec_rows_apply x y v i).congr_left)

end Lined
end ArtinSoluble.MatRep
