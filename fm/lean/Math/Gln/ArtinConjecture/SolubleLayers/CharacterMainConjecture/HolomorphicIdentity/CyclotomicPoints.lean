import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalRelations
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.PoleDeterminantForm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
noncomputable section
namespace ArtinSoluble.C.Gal.CyclotomicPoints
open Matrix Lines Koszul₄
open Pole (fm detForm_eq_det_fromRows)
variable {p : ℕ} [Fact p.Prime] {A R O κ ι σ V n k : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [CommRing O] [Algebra A R] [Field κ] [CharZero κ] [Algebra A κ]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  {K : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p} {ρ : MatRep K.toSubgroup Unit R} {π : MatRep K.toSubgroup Unit κ}

theorem exists_multilinear_eq_fm (e : k ≃ n ⊕ σ) (G : Matrix n k R) : ∃ f : MultilinearMap R (fun _ : σ => k → R) R, ∀ l, fm e G (of l) = f l :=
  ⟨(detRowAlternating.toMultilinearMap.domDomCongr e).currySum G, fun _ => rfl⟩

theorem detForm_diagonal_eq_expansion_form (e : k ≃ n ⊕ σ) (G : Matrix n k R) (X Y) (s f : Matrix σ k R) :
    fm e G (diagonal X * f + diagonal Y * s) = Expansion.form (fun J => fm e G (of fun i => if i ∈ J then f i else s i)) X Y := by
  obtain ⟨m, h⟩ := exists_multilinear_eq_fm e G
  rw [show diagonal X * f + diagonal Y * s = of ((fun i => X i • f i) + fun i => Y i • s i) by ext; simp [-of_add_of], h, m.map_add_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [h]
  rw [mul_comm, show Expansion.mono X Y J = ∏ i, J.piecewise X Y i by simp [Finset.prod_piecewise]; rfl, ← smul_eq_mul, ← m.map_smul_univ]
  exact congrArg m (funext fun i => by by_cases h : i ∈ J <;> simp [h])

theorem fm_ne_zero_iff_kernel_trivial (e : k ≃ n ⊕ σ) (G : Matrix n k κ) (l) : fm e G l ≠ 0 ↔ ∀ x, G *ᵥ x = 0 → l *ᵥ x = 0 → x = 0 := by
  have a (x) : (fromRows G l).submatrix e id *ᵥ x = 0 ↔ G *ᵥ x = 0 ∧ l *ᵥ x = 0 := by
    simp only [funext_iff]; exact (e.forall_congr_right (q := fun i => (fromRows G l *ᵥ x) i = 0)).trans Sum.forall
  simp only [fm, Ne, ← exists_mulVec_eq_zero_iff, a, not_exists]; exact forall_congr' fun _ => by tauto

theorem det_mul_fm_comm (e : k ≃ n ⊕ σ) {G : Matrix n k κ} {x : Matrix k σ κ} (h : G * x = 0) (l l' : Matrix σ k κ) : (l' * x).det * fm e G l = (l * x).det * fm e G l' := by
  by_cases! z : ∀ l, fm e G l = 0
  · simp [z]
  obtain ⟨l₀, z⟩ := z
  obtain ⟨H, inv⟩ : ∃ H : Matrix k n κ, G * H = 1 := ⟨((fromRows G l₀).submatrix e id)⁻¹.submatrix id (e.symm ∘ .inl), ext fun i j => by
    simpa [mul_apply, one_apply] using congr($(mul_nonsing_inv _ z.isUnit) (e.symm (.inl i)) (e.symm (.inl j)))⟩
  have a (l : Matrix σ k κ) : (l * x).det = fm e G l * ((fromCols H x).submatrix id e).det := by
    rw [fm, ← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self, fromRows_mul_fromCols, h, inv]; simp
  rw [a, a]; ring

theorem det_border (M : Matrix k k R) (E : Matrix k V R) (C L : Matrix V k R) (α : V → R) (h : diagonal α * C = L * M) :
    (∏ i, α i) * (fromBlocks M E C 0).det = (-(L * E)).det * M.det := by
  have := det_mul (fromBlocks 1 0 (-L) (diagonal α)) (fromBlocks M E C 0)
  simpa [fromBlocks_multiply, h, mul_comm] using this.symm

def shuffle : (n ⊕ ι ⊕ σ) ⊕ V ≃ (n ⊕ ι ⊕ V) ⊕ σ := .ofBijective
  (Sum.elim (Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun i => .inl (.inr (.inl i))) .inr)) fun i => .inl (.inr (.inr i)))
  (by simp [Function.Bijective, Function.Injective, Function.Surjective])

theorem map_comb {G : Type} (f : R →+* O) (U : G → k → R) (c : G →₀ R) :
    f ∘ Finsupp.linearCombination R U c = Finsupp.linearCombination O (fun g => f ∘ U g) (c.mapRange f f.map_zero) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]; ext; simp [Finsupp.sum]

theorem symbol_eq_zero (hZ : IsStable K Z) (hz : z ∈ Z) (reg : ∀ v ∈ Z, localInv π.lin v = ⊥) {b} (a : b ∈ π.H1 A T Z κ)
    (h : (fun g : K.toSubgroup => b (z, g • z)) ∈ LinearMap.range (cobd π.lin)) : b = 0 := by
  have st := Lines.stable hZ
  change IsSymbol A π.lin _ Z b at a
  obtain ⟨y, hy⟩ := h
  have key (w) (hw : w ∈ Z) : b (w, z) = y := sub_eq_zero.1 ((reg w hw).le fun g hg => by
    have := a.cocycle_eq st hz hw g
    rw [hg] at this
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact ((congrFun hy g).trans this).symm)
  obtain rfl := (key z hz).symm.trans (a.self z)
  exact a.ext (π.H1 A T Z κ).zero_mem st hz (congrFun (hy.symm.trans (map_zero _))) fun w hw => ⟨1, by simpa using key w hw⟩

variable [CA.IsCNL R] [IsLocalHom (algebraMap A R)] (y : R →ₐ[A] κ)

theorem exists_xi {B : Matrix n (n ⊕ ι ⊕ σ) R} {s f u} (M : IsModel R T Z z Q ρ B s f u) (hT : IsLevel K T) (hZ : IsPrimeSet K Z) (hz : z ∈ Z) (hρ : ρ.IsRep R T)
    (hQ : IsNew K Z Q) (eπ : π = ρ.map y.toRingHom) (rep : π.IsRep A T) (line : ∀ i, π (inK _ (Q i).τ) = 1 ∧ π (inK _ (Q i).φ) = 1)
    (reg : ∀ v ∈ Z, localInv π.lin v = ⊥) {r : V → 𝔾 p →₀ R} {a : Matrix V n R} {b : Matrix V σ R} {E : Matrix n V κ}
    (hr : (.of fun i => Finsupp.linearCombination R (row K z u) (r i)) = a * B + b * kos Q ρ s f) (hE : a.map y * E = 1)
    (j : R →+* O) (x : O →+* κ) (onto : Function.Surjective x) (xj : ∀ a, x (j a) = y a) (c : ι ⊕ V → 𝔾 p →₀ O) (α β : V → O) (β0 : ∀ i, x (β i) ≠ 0)
    (rel : ∀ i, α i • c (.inr i) - β i • (r i).mapRange j j.map_zero ∈ Submodule.span O (.range (c ∘ .inl)))
    (cyc : ∀ i, IsCycle π ⊤ ((c i).mapRange x x.map_zero)) {C : Set _} (hC : ∀ h, h ∈ C ↔ h ∈ π.selmerCocyclesTrivialOn A T Z ∧ ∀ i, evalChainOnCocycle ((c i).mapRange x x.map_zero) h = 0) :
    ∃ (Δ : (ι → 𝔾 p) → R) (e : O) (D : Finset σ → O), IsGal R ρ T (Z ∪ primes K Q) z Δ ∧ x e ≠ 0 ∧
      (∏ i, α i) * Expansion.form D (j ∘ Koszul₄.X Q ρ) (j ∘ Koszul₄.Y Q ρ) = e * app (j ∘ Δ) (c ∘ .inl) ∧
      (∀ J, x (D J) ≠ 0 ↔ ∀ h ∈ C, (∀ i, sf K Q 1 h (Charts.sel J i) = 0) → h ∈ LinearMap.range (cobd π.lin)) ∧
      ∀ h : σ → _, (∀ j, h j ∈ C) → ∀ J J', (of fun i j => sf K Q 1 (h j) (Charts.sel J' i)).det * x (D J) =
        (of fun i j => sf K Q 1 (h j) (Charts.sel J i)).det * x (D J') := by
  obtain ⟨E, rfl⟩ : ∃ E' : Matrix n V O, E'.map x = E := ⟨E.map (Function.surjInv onto), ext fun _ _ => Function.surjInv_eq onto _⟩
  have xj' {m m' : Type} (N : Matrix m m' R) : (N.map j).map x = N.map y := ext fun _ _ => xj _
  obtain ⟨U, hU⟩ : ∃ U, Finsupp.linearCombination O (fun g => j ∘ row K z u g) = U := ⟨_, rfl⟩
  let G := fromBlocks (B.map j) E (of fun i => U (c i)) 0
  let l (J : Finset σ) : Matrix σ (_ ⊕ V) O := of fun i => if i ∈ J then fromCols (f.map j) 0 i else fromCols (s.map j) 0 i
  refine ⟨_, (-(diagonal β * a.map j * E)).det, fun J => fm shuffle G (l J), isGal M hZ.stable hz hρ hQ, ?_, ?_, ?_⟩
  · rw [det_neg, Matrix.mul_assoc, det_mul, det_diagonal, map_mul, map_mul, x.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, xj', hE]
    simp [Finset.prod_eq_zero_iff, β0]
  · choose γ hγ using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (rel i)
    rw [← detForm_diagonal_eq_expansion_form]
    convert det_border (fromRows (B.map j) (fromRows (of fun i => U (c (.inl i))) ((kos Q ρ s f).map j))) (fromRows E 0) (of fun i => U (c (.inr i)))
      (fromCols (diagonal β * a.map j) (fromCols (of γ) (diagonal β * b.map j))) α ?_ using 2
    · refine congrArg det ?_; ext ((i | i | i) | i) (m | m) <;> simp [show ⇑(shuffle (n := n) (ι := ι) (σ := σ) (V := V)) = _ from Equiv.coe_ofBijective _ _, G]
    · simp [fromCols_mul_fromRows]
    · obtain ⟨m, hm⟩ := exists_multilinear_eq_fm (((Equiv.refl n).sumCongr (.sumComm ι σ)).trans (Equiv.sumAssoc ..).symm) (fromRows (B.map j) ((kos Q ρ s f).map j))
      replace hm (v) : (fromRows (B.map j) (fromRows (of v) ((kos Q ρ s f).map j))).det = m v := .trans (congrArg det (by ext (i | i | i) _ <;> rfl)) (hm v)
      rw [hm, ← hU]
      refine .trans (congrArg (app · _) (funext fun g => ?_)) (app_multilinear m _ (c ∘ .inl))
      rw [← hm, Function.comp_apply, j.map_det, RingHom.mapMatrix_apply, fromRows_map, fromRows_map]; rfl
    · rw [fromCols_mul_fromRows, fromCols_mul_fromRows, add_left_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.map_mul, ← Matrix.map_mul,
        ← Matrix.map_add _ j.map_add, ← hr]
      ext i m
      rw [Matrix.add_apply, diagonal_mul, diagonal_mul]
      have := map_comb j (row K z u) (r i)
      rw [hU] at this
      simpa [← this, mul_apply] using congr(U $(eq_add_of_sub_eq (hγ i).symm) m)
  have xD (J) : x (fm shuffle G (l J)) = fm shuffle (G.map x) ((l J).map x) := by rw [fm, x.map_det, fm, ← fromRows_map]; rfl
  have ρy (g) : y (ρ g () ()) = π g () () := eπ ▸ rfl
  obtain ⟨bij, sf'⟩ := at_point y M hT hZ.stable eπ rep (by simp [ρy, line])
  let co (v : (n ⊕ ι ⊕ σ) ⊕ V → κ) (g : K.toSubgroup) := (u (z, g • z)).map y *ᵥ (v ∘ .inl)
  have ker (v) : G.map x *ᵥ v = 0 ↔ (B.map y *ᵥ (v ∘ .inl) = 0 ∧ v ∘ .inr = 0) ∧ ∀ i, evalChainOnCocycle ((c i).mapRange x x.map_zero) (co v) = 0 := by
    have dot (c) : x ∘ U c ⬝ᵥ v ∘ .inl = evalChainOnCocycle (c.mapRange x x.map_zero) (co v) := by
      rw [← hU, map_comb]; simp only [Function.comp_def, xj]; exact row_dot (fun t => (u t).map y) _ _
    simp only [G, fromBlocks_map, xj', fromBlocks_mulVec, Matrix.map_zero _ x.map_zero, zero_mulVec, add_zero, ← dot]
    rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]
    refine ⟨fun ⟨h, k⟩ => ⟨?_, congrFun k⟩, fun h => ⟨by simp [h.1], funext h.2⟩⟩
    replace k (i) : x ∘ U (c i) ⬝ᵥ v ∘ .inl = 0 := congrFun k i
    have : (a.map y * B.map y) *ᵥ (v ∘ .inl) = 0 := funext fun i => by
      let φ : (𝔾 p →₀ O) →ₛₗ[x] κ := ⟨⟨fun c => x ∘ U c ⬝ᵥ v ∘ .inl, by simp⟩, fun _ _ => by simp [-Fintype.sum_sum_type, dotProduct, Finset.mul_sum, mul_assoc]⟩
      have := (Submodule.span_le (p := φ.ker)).2 (Set.range_subset_iff.2 fun _ => k _) (rel i)
      rw [LinearMap.mem_ker, map_sub, map_smulₛₗ, map_smulₛₗ, show φ (c _) = 0 from k _, smul_zero, zero_sub, neg_eq_zero, smul_eq_zero_iff_right (β0 i)] at this
      refine .trans (congrArg (· ⬝ᵥ v ∘ .inl) (?_ : _ = x ∘ U _)) this
      rw [← hU, ← map_comb, show Finsupp.linearCombination R (row K z u) (r i) = _ from congrFun hr i]
      ext m; simp [xj, mul_apply (M := b), mul_apply (M := a), mul_apply (M := a.map y), ρy, line]
    have z := congrArg (a.map y *ᵥ ·) h
    simp only [mulVec_add, mulVec_mulVec, this, hE, zero_add, one_mulVec, mulVec_zero] at z
    exact ⟨by simpa [z] using h, z⟩
  have sel {v} (h : G.map x *ᵥ v = 0) (w J i) : sf K Q 1 (co v + cobd π.lin w) (Charts.sel J i) = ((l J).map x *ᵥ v) i := by
    have := sf' _ ((ker v).1 h).1.1 i
    by_cases m : i ∈ J
    · simpa [l, co, m, Charts.sel, sf, cobd, line, mulVec, dotProduct, xj, row] using this.2
    · simpa [l, co, m, Charts.sel, sf, cobd, line, mulVec, dotProduct, xj, row] using this.1
  have lift (h) (m : h ∈ C) : ∃ v w, G.map x *ᵥ v = 0 ∧ h = co v + cobd π.lin w := by
    obtain ⟨b, hb, w, e⟩ := exists_symbol hZ hz rep ((hC h).1 m).1
    obtain ⟨v, hv, rfl⟩ := bij.surjOn hb
    replace e : co (Sum.elim v 0) = h - cobd π.lin w := funext e
    exact ⟨Sum.elim v 0, w, (ker _).2 ⟨⟨hv, rfl⟩, fun i => by rw [e, (cyc i).evalChainOnCocycle_sub, ((hC h).1 m).2]⟩, eq_add_of_sub_eq e.symm⟩
  simp only [xD, fm_ne_zero_iff_kernel_trivial]
  refine ⟨fun J => ⟨fun H h m k => ?_, fun H v g k => ?_⟩, fun h m J J' => ?_⟩
  · obtain ⟨v, w, g, rfl⟩ := lift h m
    obtain rfl := H v g (funext fun i => (sel g w J i).symm.trans (k i))
    exact ⟨w, funext fun _ => by simp [co]⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := (ker v).1 g
    have a : IsSymbol A π.lin _ Z _ := bij.mapsTo h1
    have st := Lines.stable hZ.stable
    have := symbol_eq_zero hZ.stable hz reg (bij.mapsTo h1) (H (co v) ((hC _).2 ⟨⟨a.cocycle st hz, a.mem_trivialOn st hz⟩, h3⟩) fun i => by simpa [k] using sel g 0 J i)
    exact funext (Sum.rec (congrFun (bij.injOn h1 (mulVec_zero _) (this.trans (funext fun _ => (mulVec_zero _).symm)))) (congrFun h2))
  · choose v w g e using fun j => lift _ (m j)
    simp only [e, sel (g _)]
    exact det_mul_fm_comm shuffle (x := (of v)ᵀ) (ext fun i j => congrFun (g j) i) _ _

end ArtinSoluble.C.Gal.CyclotomicPoints
