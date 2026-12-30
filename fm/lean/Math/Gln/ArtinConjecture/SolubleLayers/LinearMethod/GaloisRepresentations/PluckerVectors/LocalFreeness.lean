import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.KernelFrame
noncomputable section
namespace ArtinSoluble.L.Rep.Vec
open Matrix Lines IsLocalRing Tate
variable {p : ℕ} {K : LimitField p} {A R E ν κ m n : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup E] [Module R E]
  [Fintype ν] {S T : Set (Place p)} {w : Place p} {c : Chain K R ν}

variable (R) in
def val (h : K.toSubgroup → ν → E) : Chain K R ν →ₗ[R] E := Finsupp.lsum R fun g => Fintype.linearCombination R (h g)

def row (U : K.toSubgroup → Matrix ν n R) : Chain K R ν →ₗ[R] n → R := Finsupp.lsum R fun g => (U g).vecMulLinear

theorem val_apply (h : K.toSubgroup → ν → E) (c) : val R h c = ∑ g ∈ c.support, ∑ j, c g j • h g j := rfl

theorem row_apply (U : K.toSubgroup → Matrix ν n R) (c) : row U c = ∑ g ∈ c.support, c g ᵥ* U g := rfl

@[simp] theorem row_single (U : K.toSubgroup → Matrix ν n R) (g a) : row U (.single g a) = a ᵥ* U g := by simp [row]

theorem row_mul [Fintype n] (U : K.toSubgroup → Matrix ν n R) (C : Matrix n m R) (c) : row (fun g => U g * C) c = row U c ᵥ* C := by
  simp [row_apply, sum_vecMul]

theorem val_moduleMulVec [Fintype n] (U : K.toSubgroup → Matrix ν n R) (x : n → E) (c : Chain K R ν) :
    val R (fun g => mvec (U g) x) c = ∑ j, row U c j • x j := by
  simp only [val_apply, row_apply, mvec, Finset.sum_apply, vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem add_moduleMulVec [Fintype n] (B C : Matrix m n R) (x : n → E) : mvec (B + C) x = mvec B x + mvec C x := by
  ext; simp [mvec, add_smul, Finset.sum_add_distrib]

theorem moduleMulVec_zero [Fintype n] (B : Matrix m n R) : mvec B (0 : n → E) = 0 := (matVecLin E B).map_zero

variable [DecidableEq ν] {W : MatRep K.toSubgroup ν R}

theorem mvec_sub_one_eq_tensor_sub (g) (y : ν → E) : mvec (W g - 1) y = W.tensor E g y - y :=
  eq_sub_of_add_eq (by simpa using (add_moduleMulVec (R := R) (m := ν) (n := ν) (W g - 1) 1 y).symm)

theorem val_cycle [Fintype n] (hc : IsCycle W w c) {h : K.toSubgroup → ν → E} (U : K.toSubgroup → Matrix ν n R) (y x)
    (H : ∀ g : K.toSubgroup, g • w = w → h g = W.tensor E g y - y + mvec (U g) x) : val R h c = ∑ j, row U c j • x j := by
  have : val R h c = val R (fun g => mvec (W g - 1) y) c + val R (fun g => mvec (U g) x) c := by
    simp only [val_apply, ← Finset.sum_add_distrib, ← smul_add, mvec_sub_one_eq_tensor_sub]
    exact Finset.sum_congr rfl fun g hg => by rw [H g (hc.mem g hg)]; rfl
  simp [this, val_moduleMulVec, show row (R := R) (ν := ν) (n := ν) (fun g => W g - 1) c = 0 from hc.zero]

theorem inclusion_subgroupRetraction_of_smul_eq {g : K.toSubgroup} (h : g • w = w) : toK (inK (w.D ⊓ K.toSubgroup) g) = g := by
  rw [inK_of_mem (K := w.D ⊓ K.toSubgroup) ⟨h, g.2⟩]; rfl

variable (A W) in
structure IsFrame [Fintype n] (U : Loc K.toSubgroup w → Matrix ν n R) : Prop where
  mem : ∀ x, (fun g => U g *ᵥ x) ∈ W.localOneCocycles A w
  cycle : ∀ a, ∃ c, IsCycle W w c ∧ row (fun g => U (inK _ g)) c = a
  span : ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] h, IsContCocycle A ((W.loc w).tensor E) ∅ h →
    ∃ y x, ∀ g, h g = W.tensor E (toK g) y - y + mvec (U g) x

theorem reps_through (hT : IsPrimeSet K T) {u : κ → Place p} (h1 : ∀ i, u i ∈ T) (h2 : ∀ i j, u j ∈ (u i).prime K → u j = u i) :
    ∃ (n : ℕ) (v : Fin n → Place p), IsReps K T v ∧ ∀ i, ∃ j, v j = u i := by
  obtain ⟨n, v, hv⟩ := hT.exists_reps
  have : ∀ j, ∃ x ∈ (v j).prime K, x ∈ T ∧ ∀ i, u i ∈ (v j).prime K → u i = x := fun j => by
    by_cases h : ∃ i, u i ∈ (v j).prime K
    · obtain ⟨i, h⟩ := h
      exact ⟨_, h, h1 i, fun k hk => h2 i k (by rwa [Place.prime_eq_of_mem h])⟩
    · exact ⟨_, Place.mem_prime_self _ _, hv.mem j, fun i hi => (h ⟨i, hi⟩).elim⟩
  choose x a b e using this
  have eq := fun j => Place.prime_eq_of_mem (a j)
  refine ⟨n, x, { mem := b, surj := fun w hw => (hv.surj w hw).imp fun j h => (eq j).ge h, inj := fun i j g hg h => ?_ },
    fun i => (hv.surj _ (h1 i)).imp fun j h => (e j i h).symm⟩
  obtain ⟨g, hg, h⟩ := ((eq j).symm.trans ((Place.prime_eq_of_mem ⟨g, hg, h⟩).trans (eq i))).le (Place.mem_prime_self _ _)
  exact hv.inj i j g hg h

theorem indep_comp [DecidableEq κ] [DecidableEq n] {e : κ → Chain K R ν} (h : Indep A W e) {s : n → κ} (hs : Function.Injective s) :
    Indep A W (e ∘ s) := by
  obtain ⟨v, a, b, c⟩ := h
  exact ⟨fun i => v (s i), fun _ => a _, fun _ _ => b _ _, fun i => (c (s i)).imp fun h H =>
    ⟨H.1, fun j e => (H.2 _ e).trans (by simp only [hs.eq_iff])⟩⟩

variable [Fact p.Prime] [CA.IsCNL A] [IsLocalRing R]

theorem exists_free (hW : W.IsRep A S) (h2 : localInv ((W.base (ResidueField R)).tate A).lin w = ⊥) :
    ∃ V : Loc K.toSubgroup w → Matrix ν (Fin ((1 + Dual.pDeg K w) * Fintype.card ν)) R, (∀ x, (fun g => V g *ᵥ x) ∈ W.localOneCocycles A w) ∧
      (∀ a, ∃ c : Chain K R ν, (∀ g ∈ c.support, (g : 𝔾 p) ∈ w.D) ∧ row (fun g => V (inK _ g)) c = a) ∧
      ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] h, IsContCocycle A ((W.loc w).tensor E) ∅ h →
        ∃ x, ∀ g, mvec (V g) x = h g := by
  obtain ⟨m, n, D, u, u', P, P', e⟩ := hW.exists_presents_local w
  obtain ⟨C, hC⟩ := KernelFrame.exists_left_inv (residue R) Dᵀ fun v hv => by
    have hv : mvec Dᵀ v = 0 := (matVec_map_algebraMap (R' := ResidueField R) _ v).symm.trans hv
    refine (P' (ResidueField R)).injOn hv (moduleMulVec_zero _) (Eq.trans (h2.le fun g hg => ?_) (moduleMulVec_zero _).symm)
    rw [MatRep.tate_base]
    exact (MatRep.base_tensor _ _).trans ((P' (ResidueField R)).mapsTo hv g hg)
  obtain ⟨N, C, L, -, DN, LN, one⟩ := KernelFrame.exists_isKer (ι := Fin ((1 + Dual.pDeg K w) * Fintype.card ν)) D Cᵀ
    (by simpa using congrArg transpose hC) (by simpa using e)
  refine ⟨fun g => u g * N, fun x => ?_, fun a => ?_, fun E _ _ _ _ h hh => ?_⟩
  · simpa using (P R).mapsTo (x := N *ᵥ x) (by simp [DN])
  · let φ : RowCoker D →ₗ[R] _ := Submodule.liftQ _ N.vecMulLinear (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => congrFun DN i))
    have : ⊤ ≤ ((Finsupp.supported (ν → R) R {g : K.toSubgroup | (g : 𝔾 p) ∈ w.D}).map (row fun g => u (inK _ g) * N)).comap φ := by
      rw [← P.span_univ, Submodule.span_le]
      rintro _ ⟨g, i, rfl⟩
      refine ⟨.single (toK g) (Pi.single i 1), Finsupp.single_mem_supported _ _ g.2.1, ?_⟩
      rw [row_single, single_one_vecMul, show inK (w.D ⊓ K.toSubgroup) (toK g) = g from inK_coe _ g]; rfl
    obtain ⟨c, h, e⟩ := this (x := Submodule.mkQ _ (a ᵥ* L)) trivial
    exact ⟨c, fun g hg => h hg, e.trans (by simp [φ, LN])⟩
  · obtain ⟨x, hx : _ = _, rfl⟩ := (P E).surjOn hh
    have := congr(mvec $one x)
    rw [add_moduleMulVec, matVec_mul, hx, moduleMulVec_zero, zero_add, matVec_one, matVec_mul] at this
    exact ⟨mvec L x, fun g => by rw [matVec_mul, this]⟩

theorem exists_frame (hW : W.IsRep A S)
    (h : localInv (W.base (ResidueField R)).lin w = ⊥ ∧ localInv ((W.base (ResidueField R)).tate A).lin w = ⊥) :
    ∃ U : Loc K.toSubgroup w → Matrix ν (Fin (Dual.pDeg K w * Fintype.card ν)) R, IsFrame A W U := by
  obtain ⟨V, v1, v2, v3⟩ := exists_free hW h.2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin ((1 + Dual.pDeg K w) * Fintype.card ν)) ν R, ∀ g, V g * C = W (toK g) - 1 := by
    choose x hx using fun j : ν => v3 R _ (loc_mem (hW.cobd (Pi.single j (1 : R))) w)
    exact ⟨of fun i j => x j i, fun g => Matrix.ext fun i j => (congrFun (hx j g) i).trans (by simp [Tate.loc, one_apply, Pi.single_apply])⟩
  obtain ⟨L, hL⟩ := KernelFrame.exists_left_inv (residue R) C fun v hv => h.1.le fun g hg => by
    have hv : mvec C v = 0 := (matVec_map_algebraMap (R' := ResidueField R) _ v).symm.trans hv
    refine (MatRep.base_tensor _ _).trans (sub_eq_zero.1 ?_)
    rw [← mvec_sub_one_eq_tensor_sub, ← inclusion_subgroupRetraction_of_smul_eq hg, ← hC, matVec_mul, hv, moduleMulVec_zero]
  obtain ⟨N, L, H, -, CN, HN, one⟩ := KernelFrame.exists_isKer (ι := Fin (Dual.pDeg K w * Fintype.card ν)) Cᵀ Lᵀ
    (by simpa using congrArg transpose hL) (by simp [add_mul])
  apply_fun transpose at CN HN one
  simp only [transpose_mul, transpose_transpose, transpose_add, transpose_one, transpose_zero] at CN HN one
  refine ⟨fun g => V g * Hᵀ, fun x => by simpa using v1 (Hᵀ *ᵥ x), fun a => ?_, fun E _ _ _ _ h hh => ?_⟩
  · obtain ⟨c, s, e⟩ := v2 (a ᵥ* Nᵀ)
    refine ⟨c, ⟨s, Eq.trans (b := row (fun g => V (inK _ g) * C) c) ?_ (by simp [row_mul, e, CN])⟩, by simp [row_mul, e, HN]⟩
    rw [row_apply]
    exact Finset.sum_congr rfl fun g hg => by rw [hC, inclusion_subgroupRetraction_of_smul_eq (s g hg)]
  · obtain ⟨x, hx⟩ := v3 E h hh
    refine ⟨mvec Lᵀ x, mvec Nᵀ x, fun g => ?_⟩
    rw [← mvec_sub_one_eq_tensor_sub, ← hC, ← matVec_mul, ← matVec_mul, ← add_moduleMulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, one,
      Matrix.mul_one, hx]

variable (hK : TotallyComplex K.toSubgroup)
include hK

omit [DecidableEq ν] in
theorem sum_deg [Fintype n] {v : n → Place p} (hv : IsReps K (pPlaces p) v) : ∑ j, Dual.pDeg K (v j) * Fintype.card ν = 2 * half K ν := by
  rw [← Finset.sum_mul, Selmer.sum_pDeg_level (isLevel_pPlaces _) hv, half, mul_left_comm, Nat.mul_div_cancel' (Selmer.two_dvd_index hK), mul_comm]

variable (hW : W.IsRep A S)
  (hp : ∀ w ∈ pPlaces p, localInv (W.base (ResidueField R)).lin w = ⊥ ∧ localInv ((W.base (ResidueField R)).tate A).lin w = ⊥)
include hW hp

theorem exists_basis : ∃ e : Fin (2 * half K ν) → Chain K R ν, Indep A W e := by
  obtain ⟨n, v, hv⟩ := (isLevel_pPlaces K.toSubgroup).toIsPrimeSet.exists_reps (K := K)
  choose U hU using fun j => exists_frame hW (hp _ (hv.mem j))
  choose c hc e using fun j i => (hU j).cycle (Pi.single i 1)
  have : Indep A W fun t : Σ j, Fin (Dual.pDeg K (v j) * Fintype.card ν) => c t.1 t.2 := by
    refine ⟨fun t => v t.1, fun t => ⟨hv.mem _, hc _ _⟩, fun s t ⟨g, hg, h⟩ => congrArg v (hv.inj _ _ g hg h).symm, ?_⟩
    rintro ⟨j, a⟩
    refine ⟨_, (hU j).mem (Pi.single a 1), ?_⟩
    rintro ⟨i, b⟩ h
    obtain rfl : i = j := hv.inj _ _ 1 (one_mem _) (by simpa using h)
    have := e i b
    rw [row_apply] at this
    simp only [Finsupp.sum, dotProduct_mulVec, ← sum_dotProduct, this]
    simp [Pi.single_apply, eq_comm]
  exact ⟨_, indep_comp this (Fintype.equivFinOfCardEq (by simpa using sum_deg hK hv)).symm.injective⟩

theorem exists_formula {e : Fin (2 * half K ν) → Chain K R ν} (he : Indep A W e) (hw : w ∈ pPlaces p) :
    ∃ U : K.toSubgroup → Matrix ν (Fin (2 * half K ν)) R, ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower A R E] J h,
      IsContCocycle A (W.tensor E) J h → ∃ y, ∀ g : K.toSubgroup, g • w = w → h g = W.tensor E g y - y + mvec (U g) fun i => val R h (e i) := by
  obtain ⟨u, h1, h2, h3⟩ := he
  obtain ⟨n, v, hv, hs⟩ := reps_through (K := K) (isLevel_pPlaces _).toIsPrimeSet (fun i => (h1 i).1) h2
  choose s hs using hs
  obtain rfl : (fun i => v (s i)) = u := funext hs
  choose U hU using fun j => exists_frame hW (hp _ (hv.mem j))
  have cyc (j) (i : {i // s i = j}) : IsCycle W (v j) (e i) := by obtain ⟨i, rfl⟩ := i; exact (h1 i).2
  let a (j) : Matrix {i // s i = j} _ R := of fun i => row (fun g => U j (inK _ g)) (e i)
  have (j) (i : {i // s i = j}) : ∃ x, ∀ k, (a j *ᵥ x) k = (1 : Matrix _ _ R) k i := by
    obtain ⟨i, rfl⟩ := i
    obtain ⟨h, hh, d⟩ := h3 i
    obtain ⟨y, x, H⟩ := (hU _).span R h hh
    refine ⟨x, fun k => (val_cycle (cyc _ k) (h := fun g => h (inK _ g)) (fun g => U _ (inK _ g)) y x fun g hg => ?_).symm.trans
      ((d k (congrArg v k.2)).trans (by simp [one_apply, Subtype.ext_iff]))⟩
    rw [H, inclusion_subgroupRetraction_of_smul_eq hg]
  choose b hb using this
  have ab (j) : a j * (of (b j))ᵀ = 1 := Matrix.ext fun k i => hb j i k
  have le (j) : Fintype.card {i // s i = j} ≤ Dual.pDeg K (v j) * Fintype.card ν := by
    simpa using card_le_of_surjective R (a j).mulVecLin fun y => ⟨(of (b j))ᵀ *ᵥ y, by simp [ab]⟩
  obtain ⟨j, t, ht, rfl⟩ := hv.surj w hw
  lift t to K.toSubgroup using ht
  have eq := (Finset.sum_eq_sum_iff_of_le fun j _ => le j).1
    (by rw [sum_deg hK hv, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv s), Fintype.card_fin]) j (Finset.mem_univ _)
  have ba := (mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq eq)).1 (ab j)
  let π : Matrix {i // s i = j} (Fin (2 * half K ν)) R := submatrix 1 Subtype.val id
  refine ⟨fun g => W t * U j (inK _ (t⁻¹ * g * t : K.toSubgroup)) * (of (b j))ᵀ * π, fun E _ _ _ _ J h hh => ?_⟩
  obtain ⟨y, x, H⟩ := (hU j).span E _ (loc_mem hh _)
  replace H (g : K.toSubgroup) (hg : g • v j = v j) : h g = W.tensor E g y - y + mvec (U j (inK _ g)) x := by
    simpa only [Tate.loc, inclusion_subgroupRetraction_of_smul_eq hg] using H (inK _ g)
  have hx : (mvec π fun i => val R h (e i)) = mvec (a j) x := funext fun i =>
    (congrFun (matVec_one (R := R) fun i => val R h (e i)) i).trans (val_cycle (cyc j i) _ y x H)
  refine ⟨W.tensor E t y - h t, fun g (hg : g • t • v j = t • v j) => ?_⟩
  have k := hh.mul t (t⁻¹ * g * t)
  have tg : t * (t⁻¹ * g * t) = g * t := by group
  rw [H (t⁻¹ * g * t) (by rw [mul_smul, mul_smul, hg, inv_smul_smul]), map_add, map_sub, ← Module.End.mul_apply, ← _root_.map_mul, tg,
    hh.mul, _root_.map_mul, Module.End.mul_apply] at k
  rw [matVec_mul, hx, ← matVec_mul, Matrix.mul_assoc, ba, Matrix.mul_one, matVec_mul, eq_sub_of_add_eq k, map_sub, ← MatRep.tensor_apply]
  abel

end ArtinSoluble.L.Rep.Vec
