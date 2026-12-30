import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Points
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Summands₂
open Ideal.Quotient (mkₐ eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {C : Cut n}
  {R B U : Type} [CommRing R] [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] {W : WildPrime D.K → ℕ → Option ℤ}

theorem map_err {R' : Type} [CommRing R'] (f : R →+* R') (A : Dat D.K k R) (v) (η : Fin (n + 1) → R) (i) : f (err A v η i) = err (A.map f) v (fun i => f (η i)) i := by
  rw [err, map_sub, ← Polynomial.coeff_map, Polynomial.map_modByMonic _ (mon_Q ..).monic, ← Q_map, map_poly]; rfl
theorem err_comp (f : B →ₐ[O] U) (y : 𝒰 O D.K k →ₐ[O] B) (v) (η : Fin (n + 1) → B) (i) :
    f (err (pt y).dat v η i) = err (pt (f.comp y)).dat v (fun i => f (η i)) i := by rw [dat_comp]; exact map_err f.toRingHom ..
theorem err_sub (P : Sol D.K n R) (v i) : err (P.sub c k).dat v (P.η v) i = 0 := by rw [err, Q_dat]; exact sub_self _

def rs {k'} (A : Dat D.K k R) (A' : Dat D.K k' R) (v : TamePrime D.K) : R := (A.Q v).resultant (A'.Q v) (k + 1) (k' + 1)

open Polynomial in
theorem solve {R' : Type} [CommRing R'] (ε : R →+* R') {k'} (e : k + k' + 1 = n) (A : Dat D.K k R) (A' : Dat D.K k' R) (v) (η : Fin (n + 1) → R)
    (h : ∀ i, ∃ m, ε m = 0 ∧ err A v η i = rs A A' v * m) (h' : ∀ i, ∃ m, ε m = 0 ∧ err A' v η i = rs A A' v * m) :
    ∃ ξ : Fin (n + 1) → R, (∀ i, ε (ξ i) = ε (η i)) ∧ (∀ i, err A v ξ i = 0) ∧ ∀ i, err A' v ξ i = 0 := by
  choose m z h using h
  choose m' z' h' using h'
  have q := mon_Q A v; have q' := mon_Q A' v
  obtain ⟨a, a', -, -, r : _ = Polynomial.C (rs A A' v)⟩ := exists_mul_add_mul_eq_C_resultant _ _ q.le q'.le (.inl k.succ_ne_zero)
  have M : Summands₂.Mon n (A.Q v * A'.Q v) := ⟨(natDegree_mul_le_of_le q.le q'.le).trans (by omega), by
    rw [show n + 1 = k + 1 + (k' + 1) by omega, coeff_mul_add_eq_of_natDegree_le q.le q'.le, q.top, q'.top, mul_one]⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A'.Q v * a' * poly m + A.Q v * a * poly m' := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := dvd_modByMonic_sub Z (A.Q v * A'.Q v)
  have ps (x : Fin (n + 1) → R) : poly (fun i => η i - x i) = poly η - poly x := by simp [poly, sub_mul]
  unfold err at h h' ⊢
  refine ⟨fun i => η i - (Z %ₘ (A.Q v * A'.Q v)).coeff i, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [map_sub, ← coeff_map, map_modByMonic _ M.monic]; simp [hZ, poly, Polynomial.map_sum, z, z']
  · rw [ps, M.poly_mod, sub_modByMonic, coeff_sub, q.mod_eq (P := Z %ₘ (A.Q v * A'.Q v)) (r := Polynomial.C (rs A A' v) * poly m) (a * (poly m' - poly m) + A'.Q v * w)
      (fun i l => by simp [coeff_poly_of_lt _ l]) (by linear_combination -hw - hZ - poly m * r), coeff_C_mul, coeff_poly]
    linear_combination h i
  · rw [ps, M.poly_mod, sub_modByMonic, coeff_sub, q'.mod_eq (P := Z %ₘ (A.Q v * A'.Q v)) (r := Polynomial.C (rs A A' v) * poly m') (a' * (poly m - poly m') + A.Q v * w)
      (fun i l => by simp [coeff_poly_of_lt _ l]) (by linear_combination -hw - hZ - poly m' * r), coeff_C_mul, coeff_poly]
    linear_combination h' i

variable (O C) in
def rsU (v : TamePrime D.K) : 𝒰 O D.K n := rs (pt (subMap O D.K n C.c C.k)).dat (pt (subMap O D.K n C.c' C.k')).dat v
theorem map_resultant_point (f : B →ₐ[O] U) {k'} (y : 𝒰 O D.K k →ₐ[O] B) (y' : 𝒰 O D.K k' →ₐ[O] B) (v) :
    f (rs (pt y).dat (pt y').dat v) = rs (pt (f.comp y)).dat (pt (f.comp y')).dat v := by
  rw [dat_comp, dat_comp, rs, rs, Q_map, Q_map, Polynomial.resultant_map_map]; rfl

open Polynomial in
theorem universalResultant_ne_zero {L : Type} [Field L] [Algebra O L] (f : 𝒰 O D.K n →ₐ[O] L) (t : ∀ j, f ((uS O D.K n).t j) = 0) {v : TamePrime D.K}
    (s : Function.Injective fun i => f (((uS O D.K n).x (frob v.1)).y i i)) : f (rsU O C v) ≠ 0 := by
  have q {k} (P : Sol D.K k L) (t : ∀ j, P.t j = 0) : P.dat.Q v = ∏ i, (X - Polynomial.C ((P.x (frob v.1)).y i i - 1)) := by
    rw [Q_dat, Matrix.charpoly_of_upperTriangular]
    · simp [Sol.mat, toMat_apply]
    intro i l (a : l < i)
    rw [Matrix.sub_apply, Sol.mat, toMat_apply, wt_update P.t (j := ⟨l, by omega⟩) ⟨le_rfl, a⟩]; simp [t, a.ne']
  have d {k} (A : Dat D.K k L) : (A.Q v).natDegree = k + 1 := natDegree_eq_of_degree_eq_some (mon_Q A v).degree
  have Q {c k} (h : c + k ≤ n) : (pt (f.comp (subMap O D.K n c k))).dat.Q v =
      ∏ i : Fin (k + 1), (X - Polynomial.C (f (((uS O D.K n).x (frob v.1)).y (sh c i) (sh c i)) - 1)) := by
    rw [pt_comp, pt, map_subMap h]; exact q _ fun j => (congrArg f (blockParameter_eq h ..)).trans (t _)
  have ne {k k'} (A : Dat D.K k L) (A' : Dat D.K k' L) (h : IsCoprime (A.Q v) (A'.Q v)) : rs A A' v ≠ 0 := by
    have := resultant_ne_zero _ _ h; rwa [d, d] at this
  rw [rsU, map_resultant_point]; apply ne; rw [Q (cut_le C), Q (cut_le' C)]
  refine .prod_left fun i _ => .prod_right fun l _ => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e => ?_).isUnit
  have := s (sub_left_inj.1 e)
  rw [Fin.ext_iff, sh_val (cut_le C), sh_val (cut_le' C)] at this
  have := spec C; omega

theorem exists_res {A : D.Cls} {𝔶 : Ideal (𝒰 O D.K n)} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (C : Cut n) :
    ∃ u ∉ sum C 𝔶, ∀ v : TamePrime D.K, v.1 ∈ S.primes → rsU O C v ∣ u := by
  have := y.prime
  refine ⟨∏ v ∈ S.primes.subtype (¬ Wild ·), rsU O C v, fun h => ?_, fun v m => Finset.dvd_prod_of_mem _ (Finset.mem_subtype.2 m)⟩
  obtain ⟨v, m, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
  rw [Ideal.mem_comap, rsU, map_resultant_point, sumMap_sub (half₁ C), sumMap_sub (half₂ C)] at h
  have key {B : Type} [CommRing B] [Algebra O B] (𝔭 : Ideal B) [𝔭.IsPrime] : ∃ (L : Type) (_ : Field L) (_ : Algebra O L) (f : B →ₐ[O] L), ∀ r, f r = 0 ↔ r ∈ 𝔭 :=
    ⟨𝔭.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom O B _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨L, _, _, f, z⟩ := key 𝔶
  obtain ⟨_, l⟩ := y.level
  exact universalResultant_ne_zero f (fun j => (z _).2 (l (FlaggedLoci.mem_core (.zero j trivial)))) (fun i l e => by_contra fun n =>
    y.sep ((hS.mem _ (S.mem_primes.1 (Finset.mem_subtype.1 m))).resolve_left v.2) n ((z _).1 (by rwa [map_sub, sub_eq_zero]))) ((z _).2 h)

variable {u : 𝒰 O D.K n} (hu : ∀ v : TamePrime D.K, v.1 ∈ S.primes → rsU O C v ∣ u)
include hu

theorem lift_pair [IsCNL U] [Res O U] {φ : U →+* R} {E E' : Ext O φ} {x : 𝒰 O D.K n →ₐ[O] U} {θ} (H : E.Hom E' θ (φ (x u))) (kx : sums O C b S ≤ RingHom.ker x)
    {y₁ : 𝒰 O D.K C.k →ₐ[O] E.B} {y₂ : 𝒰 O D.K C.k' →ₐ[O] E.B} (k₁ : (part D b C.c).all O _ S ≤ RingHom.ker y₁) (k₂ : (part D b C.c').all O _ S ≤ RingHom.ker y₂)
    (e₁ : E.ε.comp y₁ = x.comp (subMap O D.K n C.c C.k)) (e₂ : E.ε.comp y₂ = x.comp (subMap O D.K n C.c' C.k')) :
    ∃ y : 𝒰 O D.K n →ₐ[O] E'.B, sums O C b S ≤ RingHom.ker y ∧ E'.ε.comp y = x ∧ y.comp (subMap O D.K n C.c C.k) = θ.comp y₁ ∧
      y.comp (subMap O D.K n C.c' C.k') = θ.comp y₂ := by
  have key (v : TamePrime D.K) : ∃ η : Fin (n + 1) → E'.B, (v.1 ∉ S.primes → η = 0) ∧ (∀ i, E'.ε (η i) = (pt x).η v i) ∧
      (∀ i, err (pt (θ.comp y₁)).dat v η i = 0) ∧ ∀ i, err (pt (θ.comp y₂)).dat v η i = 0 := by
    by_cases m : v.1 ∈ S.primes; swap
    · have z {k} {P : Sol D.K k E'.B} (s : IsSol S P) (i) : err P.dat v (0 : Fin (n + 1) → _) i = 0 := by simp [err, poly, Sol.dat, s.η_zero v m]
      exact ⟨0, fun _ => rfl, by simp [(sums_good kx).sol.η_zero v m], z (good (ker_comp k₁ θ)).sol, z (good (ker_comp k₂ θ)).sol⟩
    choose η hη using fun i => E.sur ((pt x).η v i)
    obtain ⟨w, hw⟩ := hu v m
    have z {c k} (h : c + k ≤ n) {y : 𝒰 O D.K k →ₐ[O] E.B} (e : E.ε.comp y = x.comp (subMap O D.K n c k)) (i) :
        ∃ m, E'.ε m = 0 ∧ err (pt (θ.comp y)).dat v (fun i => θ (η i)) i = rs (pt (θ.comp y₁)).dat (pt (θ.comp y₂)).dat v * m := by
      obtain ⟨m, a⟩ := (E.ker (err (pt y).dat v η i)).1 (by rw [err_comp, e, pt_sub _ h, funext hη, err_sub])
      refine ⟨_, E'.ε_ι (φ (x w) * m), ?_⟩
      rw [← err_comp, ← a, H.ι, E'.mul, map_resultant_point, H.over e₁, H.over e₂, hw, map_mul x, map_mul φ, mul_assoc, rsU, map_resultant_point]
    obtain ⟨ξ, a, r⟩ := solve E'.ε.toRingHom C.sum _ _ v _ (z (cut_le C) e₁) (z (cut_le' C) e₂)
    exact ⟨ξ, fun n => (n m).elim, fun i => (a i).trans ((H.ε _).trans (hη i)), r⟩
  choose η z e r₁ r₂ using key
  obtain ⟨y, a, b, c, d, -⟩ := lift_sum E'.ε kx (ker_comp k₁ θ) (ker_comp k₂ θ) (H.over e₁) (H.over e₂) η e z r₁ r₂
  exact ⟨y, a, b, c, d⟩

theorem smooth_of_parts {𝔭 : Ideal (𝒰 O D.K n)} (q : 𝔭.IsPrime) (l : sums O C b S ≤ 𝔭) (nu : u ∉ 𝔭)
    (H : ∀ c k, Half C c k → SmoothAt (Algebra.ofId O _) ⊥ ((part D b c).all O k S) (summand 𝔭 c k)) : SmoothAt (Algebra.ofId O _) ⊥ (sums O C b S) 𝔭 := by
  refine smooth_of_lift (H _ _ (half₁ C)).cnl (isCNL_quotient_of_all_le le_sup_left (ne_top_of_le_ne_top q.ne_top l)) q l bot_le ?_
  intro U V _ _ _ _ _ _ φ E x g ne kx _ _
  obtain ⟨u₁, n₁, E₁, θ₁, h₁, y₁, k₁, e₁, -⟩ := E.lift (H _ _ (half₁ C)) _ (sums_part kx (half₁ C)) g bot_le (Subsingleton.elim ..)
  obtain ⟨u₂, n₂, E₂, θ₂, h₂, y₂, k₂, e₂, -⟩ := E₁.lift (H _ _ (half₂ C)) _ (sums_part kx (half₂ C)) (θ₁.comp g) bot_le (Subsingleton.elim ..)
  obtain ⟨E', θ, h⟩ := E₂.scale (φ (x u))
  obtain ⟨y, k, e, -⟩ := lift_pair hu h kx (ker_comp k₁ θ₂) k₂ (h₂.over e₁) e₂
  exact ⟨_, mul_ne_zero (ne _ nu) (mul_ne_zero (ne _ n₂) (ne _ n₁)), E', _, (h₁.comp h₂).comp h, y, k, e, Subsingleton.elim ..⟩

theorem exists_field [IsCNL U] [Res O U] {x : 𝒰 O D.K n →ₐ[O] U} (kx : sums O C b S ≤ RingHom.ker x) {δ} (hδ : δ ∈ Tan (.id O (𝒰 O D.K C.k')) ∅)
    (st : ∀ r ∈ (part D b C.c').all O _ S, δ r ∈ (part D b C.c').all O C.k' S) :
    ∃ d ∈ Tan x (sums O C b S), (∀ r, d (subMap O D.K n C.c C.k r) = 0) ∧ ∀ r, d (subMap O D.K n C.c' C.k' r) = x u * x (subMap O D.K n C.c' C.k' (δ r)) := by
  obtain ⟨E, s, hs, -⟩ := exists_ext (φ := .id U) Function.surjective_id (.id O U) Function.surjective_id (l := fun _ => 0) ⟨by simp, by simp, fun _ h => h⟩
  obtain ⟨E', θ, h⟩ := E.scale (x u)
  have k₂ {r} (m) : x (subMap O D.K n C.c' C.k' r) = 0 := sums_part kx (half₂ C) m
  obtain ⟨y₂, hy⟩ := E.add_der (s.comp (x.comp (subMap O D.K n C.c' C.k'))) (ψ := (x.comp (subMap O D.K n C.c' C.k')).toRingHom)
    (d := fun r => x (subMap O D.K n C.c' C.k' (δ r))) ⟨by simp, by simp [hδ.1]⟩ (fun _ => hs _) (by simp [SerAux.tan_const hδ])
  obtain ⟨y, k, e, a, a'⟩ := lift_pair hu (y₂ := y₂) (x := x) h kx (ker_comp (sums_part kx (half₁ C)) s) (fun r m => by simp [hy, k₂ m, k₂ (st r m)])
    (AlgHom.ext fun _ => hs _) (AlgHom.ext fun _ => by simp [hy, hs])
  simp only [AlgHom.ext_iff, AlgHom.comp_apply] at e a a'
  obtain ⟨d, hd, iff⟩ := E'.sub_der (θ.comp (s.comp x)) y (ψ := x.toRingHom) (by simp [h.ε, hs]) (by simp [h.ε, hs, e])
  obtain ⟨d', m, eq⟩ := hd.tan (s := sums O C b S) (fun _ => by simp [iff]) fun r m => by simp [iff, show y r = 0 from k m, show x r = 0 from kx m]
  exact ⟨d', m, fun r => by simp [eq, iff, a], fun r => by simp [eq, iff, a', hy, h.ι]⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
