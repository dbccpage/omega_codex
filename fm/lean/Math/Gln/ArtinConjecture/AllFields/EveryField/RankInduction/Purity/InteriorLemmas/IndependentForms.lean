import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InteriorLemmas.TriangularMinors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InteriorLemmas.DeepPrimeRelations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Filter
open Polynomial hiding map_div
variable {p : ℕ} [Fact p.Prime] {O R B k : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing B] [Field k] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}
  {𝔶 : Ideal (𝒰 O D.K n)} {f : 𝒰 O D.K n →+* R}

def rp (f : 𝒰 O D.K n →+* R) (g : D.K.G) : El n R := ((uS O D.K n).x g).map f
theorem pointRep_map (φ : R →+* B) (g) : (rp f g).y.map φ = (rp (φ.comp f) g).y := rfl

theorem unit_of {y : Mat n (𝒰 O D.K n)} {i} (m : (y - 1) i i ∈ maximalIdeal _) : IsUnit (y i i) :=
  isUnit_of_mem_nonunits_one_sub_self _ (show _ ∈ maximalIdeal _ by rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_mem_comm_iff] at m)
theorem diag_unit (g i) : IsUnit (((uS O D.K n).x g).y i i) := unit_of (Rep.universalSolution_coord_mem_maximalIdeal (.x g (.y i i)))
theorem pointRep_diag_ne_zero (f : 𝒰 O D.K n →+* k) (g i) : (rp f g).y i i ≠ 0 := ((diag_unit g i).map f).ne_zero

theorem p_mem {σ : Type} [IsLocalRing B] (β : Ser O σ →+* B) [IsLocalHom β] : (p : B) ∈ maximalIdeal B := by
  simpa only [map_natCast] using map_nonunit β p (Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem))

theorem map_poly (φ : R →+* B) (a : Fin (n + 1) → R) : (poly a).map φ = poly (φ ∘ a) := by simp [poly, Polynomial.map_sum]
theorem map_Q (φ : R →+* B) (P : Dat D.K n R) (v) : (P.Q v).map φ = (P.map φ).Q v := by simp [Dat.Q, map_poly, Dat.map]

variable (f) in
theorem dat_eq : (uT O D.K n).map (f.comp (data O D.K n).toRingHom) = ((uS O D.K n).map f).dat := by rw [Sol.dat_map, ← map_data]; rfl

variable (f) in
theorem Q_eq (v) : ((uT O D.K n).Q v).map (f.comp (data O D.K n).toRingHom) = (toMat (f ∘ (uS O D.K n).t) ((rp f (frob v.1)).y - 1)).charpoly := by
  nontriviality R
  have a (t : Fin n → R) (y : Mat n R) : toMat t (y - 1) = toMat t y - 1 := ((toMatLin t).map_sub y 1).trans (congrArg (toMat t y - ·) (toMat_one t))
  have b (y : Mat n R) : (X ^ (n + 1) + poly fun i : Fin (n + 1) => y.charpoly.coeff i) = y.charpoly := by
    have := y.charpoly_monic.as_sum
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range] at this
    rw [poly, ← this]
  have c (P : Sol D.K n R) : P.dat.Q v = (P.mat (frob v.1) - 1).charpoly := b (P.mat (frob v.1) - 1)
  rw [map_Q, dat_eq, c]; exact congrArg Matrix.charpoly (a _ _).symm

section
variable (l : sols O n S ≤ RingHom.ker f)
include l

theorem exists_sol : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (π : 𝒰 O D.K n →+* B) (φ : B →+* R), IsLocalHom π ∧ IsSol S ((uS O D.K n).map π) ∧ φ.comp π = f :=
  ⟨_ ⧸ sols O n S, inferInstance, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.lift _ f l, .of_surjective _ Ideal.Quotient.mk_surjective, InnerPoints.sol_mk le_rfl, rfl⟩

theorem pointRep_mul₂ (g h) : rp f (g * h) = groupLaw₂ (f ∘ (uS O D.K n).t) (rp f g) (rp f h) := by
  obtain ⟨B, _, _, π, φ, _, s, rfl⟩ := exists_sol l
  exact (congrArg (El.map φ) (s.rep.mul g h)).trans (map_groupMul ..)

theorem pointRep_eq_one_of_mem_pKer {g : D.K.G} (m : ↑g ∈ EisensteinLadder.pKer S) : rp f g = 1 := by
  obtain ⟨B, _, _, π, φ, _, s, rfl⟩ := exists_sol l
  exact (congrArg (El.map φ) (s.pKer (p_mem π) (fun a => by rw [Rep.sol_co_map]; exact map_nonunit π _ (Rep.universalSolution_coord_mem_maximalIdeal a)) m)).trans (El.map_one φ)

theorem pointRep_one₂ : rp f 1 = 1 := pointRep_eq_one_of_mem_pKer l (EisensteinLadder.pKer S).one_mem

theorem omul_rp_frame_comm (v : WildPrime D.K) (g : Dec v.1) : triangularAlgebraMul (f ∘ (uS O D.K n).t) (rp f g).y (((uS O D.K n).j v).y.map f) =
    triangularAlgebraMul (f ∘ (uS O D.K n).t) (((uS O D.K n).j v).y.map f) (((uS O D.K n).c v g).y.map f) := by
  obtain ⟨B, _, _, π, φ, _, s, rfl⟩ := exists_sol l
  have := congrArg (El.map φ) (s.frame v g)
  rw [map_groupMul, map_groupMul] at this; exact congrArg El.y this

omit l in
theorem charted (s : IsSol S ((uS O D.K n).map f)) {v : TamePrime D.K} (d : Deep v.1) : ∃ x : Dec v.1 →* Ot (f ∘ (uS O D.K n).t),
    Charted d (((uT O D.K n).Q v).map (f.comp (data O D.K n).toRingHom)) ((poly ((uT O D.K n).η v)).map (f.comp (data O D.K n).toRingHom)) x ∧
    ∀ (φ : R →+* B) g (q : R[X]), x g = aeval (x (fr _) - 1) q → (rp (φ.comp f) g).y = orderEval (φ.comp f ∘ (uS O D.K n).t) ((rp (φ.comp f) (frob v.1)).y - 1) (q.map φ) := by
  refine ⟨⟨⟨fun g => Ot.of _ (rp f g).y, congrArg El.y s.rep.one⟩, fun g h => congrArg El.y (s.rep.mul g h)⟩, ⟨?_, ?_, ?_⟩, fun φ g q e => ?_⟩
  · have : IsCont R fun g => (rp f g).y - 1 := IsCont.pi fun i => IsCont.pi fun j => s.rep.cont (.y i j)
    exact (((this.add (.const 1)).congr fun _ => sub_add_cancel ..).map (Ot.of _).toLinearMap).comp continuous_subtype_val
  · rw [Q_eq]; exact Ot.aeval_charpoly _ ((rp f (frob v.1)).y - 1)
  · rw [map_poly, show _ ∘ (uT O D.K n).η v = _ from congrArg (·.η v) (dat_eq f)]
    have (t : Fin n → R) (η y) : Ot.of t (1 + orderPolyShift t η y) = 1 + aeval (Ot.of t y - 1) (poly η) := by simp [orderPolyShift, poly, ← Algebra.smul_def]
    exact (congrArg (Ot.of _) (s.chart v)).trans (this ..)
  · rw [← pointRep_map, show (rp f g).y = orderEval (f ∘ (uS O D.K n).t) ((rp f (frob v.1)).y - 1) q from e, map_orderEval, Matrix.map_sub _ (map_sub φ), Matrix.map_one _ φ.map_zero φ.map_one]; rfl

theorem rp_mul_comm_of_deep {v} (d : Deep v) (g h : Dec v) : (rp f (g.1 * h.1)).y = (rp f (h.1 * g.1)).y := by
  obtain ⟨B, _, _, π, φ, _, s, rfl⟩ := exists_sol l
  obtain ⟨x, c, e⟩ := charted (B := R) s (v := ⟨v, d.not_wild⟩) d
  choose q hq using exists_poly₀ d (.id B) (.id B) (Matrix.charpoly_monic _) (η := (poly ((uT O D.K n).η ⟨v, d.not_wild⟩)).map (π.comp (data O D.K n).toRingHom))
    (Q := (toMat (π ∘ (uS O D.K n).t) ((rp π (frob v)).y - 1)).charpoly) (x := x) (y := x) (by simpa only [Q_eq, Polynomial.map_id] using c) (by simpa only [Q_eq, Polynomial.map_id] using c)
  rw [pointRep_mul₂ l, pointRep_mul₂ l, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, e φ _ _ (hq g).1, e φ _ _ (hq h).1, ← orderEval_mul, ← orderEval_mul, mul_comm]

variable (f) in
structure Eig {v : D.K.Prime} (d : Dec v → Fin (n + 1) → R) : Prop where
  ch : (toMat (f ∘ (uS O D.K n).t) ((rp f (frob v)).y - 1)).charpoly = ∏ i, (X - Polynomial.C (d (fr v) i - 1))
  ex : ∀ g : Dec v, ∃ q, (rp f g).y = orderEval (f ∘ (uS O D.K n).t) ((rp f (frob v)).y - 1) q ∧ ∀ i, d g i = q.eval (d (fr v) i - 1)

theorem eig [IsCNL B] {β : 𝕋 O D.K n →+* B} [IsLocalHom β] {δ} (N : Numbers S ((uT O D.K n).map β) δ) (v : TamePrime D.K) (m : v.1 ∈ S.primes) (dp : Deep v.1) :
    (∀ (g : Dec v.1) i, β.IsIntegralElem (δ i (S.loc v.1.place g.1))) ∧ ∀ (M : Type) [CommRing M] (ι : M →+* B) (ψ : M →+* R) γ (d : Dec v.1 → Fin (n + 1) → M),
      Function.Injective ι → ι.comp γ = β → ψ.comp γ = f.comp (data O D.K n).toRingHom → (∀ g i, ι (d g i) = δ i (S.loc v.1.place g.1)) → Eig f fun g i => ψ (d g i) := by
  have mo : ((uT O D.K n).Q v).Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have rt (i) : (((uT O D.K n).Q v).map β).eval ((δ i (S.loc v.1.place (frob v.1))).1 - 1) = 0 := by
    rw [map_Q, N.roots v m, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have ex (g : Dec v.1) : ∃ q : (𝕋 O D.K n)[X], (rp f g).y = orderEval (f ∘ (uS O D.K n).t) ((rp f (frob v.1)).y - 1) (q.map (f.comp (data O D.K n).toRingHom)) ∧
      ∀ i, (δ i (S.loc v.1.place g.1)).1 = (q.map β).eval ((δ i (S.loc v.1.place (frob v.1))).1 - 1) := by
    obtain ⟨B', _, _, π, φ, _, s, rfl⟩ := exists_sol l
    obtain ⟨x, c, e⟩ := charted (B := R) s dp
    obtain ⟨y, hy⟩ : ∃ y : Dec v.1 →* (Fin (n + 1) → B), ∀ g i, y g i = δ i (S.loc v.1.place g.1) :=
      ⟨MonoidHom.pi fun i => ((Units.coeHom B).comp (δ i)).comp (.mk' (fun g => S.loc v.1.place g.1) fun g h => S.loc_mul ⟨g.2, g.1.2⟩ ⟨h.2, h.1.2⟩), fun _ _ => rfl⟩
    have ev (q : B[X]) (i) : aeval (y (fr _) - 1) q i = q.eval ((δ i (S.loc v.1.place (frob v.1))).1 - 1) := by simp [hy]
    have ct (i) : IsCont B fun a => (δ i a).1 := isCont_char_iff.2 fun r =>
      let ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := δ i) (p_mem β) (N.small i) r
      Filter.mem_of_superset U.mem_nhds_one hU
    have cl : Continuous fun g : Dec v.1 => S.loc v.1.place g.1 := by
      have c : Continuous fun g : Dec v.1 => (⟨g.1.1, Subgroup.mem_inf.2 ⟨g.2, g.1.2⟩⟩ : ↥(v.1.place.D ⊓ D.K.G)) := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      simpa only [Function.comp_def] using (S.continuous_loc (w := v.1.place)).comp c
    obtain ⟨q, a, b⟩ := exists_poly dp (y := y) _ β mo c ⟨.pi fun i => ((ct i).comp cl).congr fun g => (hy g i).symm, funext fun i => (ev _ i).trans (rt i),
      funext fun i => by rw [Pi.add_apply, ev, hy, map_poly]; exact N.chart v m i⟩ g
    exact ⟨q, by rw [e φ _ _ a, Polynomial.map_map]; rfl, fun i => by rw [← ev, ← b, hy]⟩
  choose q a b using ex
  refine ⟨fun g i => ?_, fun M _ ι ψ γ d inj eι eψ hd => ⟨?_, fun g => ⟨_, a g, fun i => ?_⟩⟩⟩
  · let := β.toAlgebra
    rw [b, eval_map]
    exact adjoin_le_integralClosure (R := 𝕋 O D.K n) ⟨_, mo, (eval_map ..).symm.trans (rt i)⟩ (aeval_mem_adjoin_singleton _ _)
  · have : ((uT O D.K n).Q v).map γ = ∏ i, (X - Polynomial.C (d (fr _) i - 1)) := Polynomial.map_injective ι inj <| by
      rw [Polynomial.map_map, eι, map_Q, N.roots v m]; simp [Polynomial.map_prod, hd]
    rw [← Q_eq, ← eψ, ← Polynomial.map_map, this]; simp [Polynomial.map_prod]
  · have : d g i = (q g).eval₂ γ (d (fr _) i - 1) := inj (by rw [hom_eval₂, eι, hd, b, eval_map, map_sub, map_one, hd])
    rw [this, hom_eval₂, eψ, eval_map, map_sub, map_one]
end

theorem heis_rp {f : 𝒰 O D.K n →+* k} (l : sols O n S ≤ RingHom.ker f) (z : f ∘ (uS O D.K n).t = 0) (j) :
    Heis (fun g => ll j (rp f g).y) (fun g => bb j (rp f g).y) (fun g => cc j (rp f g).y) fun g => ee j (rp f g) :=
  heis j (pointRep_one₂ l) (z ▸ pointRep_mul₂ l) (pointRep_diag_ne_zero f)

theorem isOpen_th {f : 𝒰 O D.K n →+* k} (l : sols O n S ≤ RingHom.ker f) (z : f ∘ (uS O D.K n).t = 0) (a : Fin n → k) :
    IsOpen {g | (∀ j, ll j (rp f g).y ≠ 1) ∧ ∑ j, a j * th j (rp f g) (rp f g) ≠ 0} := by
  obtain ⟨B, _, _, π, φ, _, s, e⟩ := exists_sol l
  let := φ.toAlgebra
  have ct (a : ElementCoordinate n) : IsCont B fun g => a.val (rp f g) := ((s.rep.cont a).map (Algebra.linearMap B k)).congr fun g => by subst e; exact (Rep.val_map φ _ a).symm
  have cy (i j) : IsCont B fun g => (rp f g).y i j := ((ct (.y i j)).add (.const ((1 : Mat n k) i j))).congr fun _ => sub_add_cancel ..
  have ci (i) : IsCont B fun g => ((rp f g).y i i)⁻¹ := ((cy i i).comp continuous_inv).congr fun g => eq_inv_of_mul_eq_one_right <| by
    rw [← orderMul_zero_diag, ← groupMul_y_eq_algebraMul, ← z, ← pointRep_mul₂ l, mul_inv_cancel, pointRep_one₂ l]; simp
  have cd (i j m) : IsCont B fun g => (rp f g).y i j / (rp f g).y m m := ((cy i j).mul (ci m)).congr fun _ => (div_eq_mul_inv ..).symm
  have ce (j : Fin n) : IsCont B fun g => ee j (rp f g) := by
    simp only [ee, minor_zero, div_eq_mul_inv, ← Finset.prod_inv_distrib]; exact (ct (.e j)).mul (.prod _ fun i _ => ci i)
  have cl (j : Fin n) : IsCont B fun g => 1 - ll j (rp f g).y := .sub (.const _) (cd _ _ _)
  have c : IsCont B fun g => ∑ j, a j * (ee j (rp f g) * (1 - ll j (rp f g).y) + cc j (rp f g).y * bb j (rp f g).y) * ∏ i ∈ Finset.univ.erase j, (1 - ll i (rp f g).y) :=
    .sum _ fun j _ => ((IsCont.const _).mul (((ce j).mul (cl j)).add ((cd _ _ _).mul (cd _ _ _)))).mul (.prod _ fun i _ => cl i)
  refine (congrArg IsOpen (Set.ext fun g => ?_)).mp (((IsCont.prod .univ fun j _ => cl j).isOpen_ne 0).and (c.isOpen_ne 0))
  have pr : ∏ j, (1 - ll j (rp f g).y) ≠ 0 ↔ ∀ j, ll j (rp f g).y ≠ 1 := by simp only [Finset.prod_ne_zero_iff, sub_ne_zero, ne_comm (a := (1 : k)), Finset.mem_univ, true_implies]
  refine (and_congr_right fun h => ?_).trans (and_congr_left' pr)
  rw [Iff.comm, ← mul_ne_zero_iff_right h, Finset.sum_mul]
  refine (Eq.congr_left (Finset.sum_congr rfl fun j m => ?_)).not
  rw [← Finset.mul_prod_erase _ _ m, th]; field_simp [Finset.prod_ne_zero_iff.1 h j m]

variable (y : IsBase A 𝔶)
include y

theorem t_mem (j) : (uS O D.K n).t j ∈ 𝔶 := y.level.elim fun _ h => h <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _))

theorem rp_frob_diag_injective {f : 𝒰 O D.K n →+* k} (le : RingHom.ker f ≤ 𝔶) {v : D.K.Prime} (a : v.place ∈ A.set) : Function.Injective fun i => (rp f (frob v)).y i i :=
  fun _ _ e => by_contra fun ne => y.sep a ne (le ((RingHom.sub_mem_ker_iff f).2 e))

theorem diagRatio_frob_ne_one {f : 𝒰 O D.K n →+* k} (le : RingHom.ker f ≤ 𝔶) {v : D.K.Prime} (a : v.place ∈ A.set) (j) : ll j (rp f (frob v)).y ≠ 1 :=
  div_ne_one_of_ne ((rp_frob_diag_injective y le a).ne Fin.castSucc_lt_succ.ne)

theorem th_indep {f : 𝒰 O D.K n →+* k} (l : sols O n S ≤ RingHom.ker f) (e : RingHom.ker f = 𝔶) {γ} (ne : ∀ j, ll j (rp f γ).y ≠ 1) {a : Fin n → k}
    (z : ∀ h ∈ commutator D.K.G, ∑ j, a j * th j (rp f (γ * h)) (rp f (γ * h)) = 0) (j) : a j = 0 := by
  obtain ⟨v, hv, -⟩ := StableLevel.exists_frob A S (g := 1) (map_one _)
  have ind {a b c d} (h : ∀ g, (rp f g).y a a * (rp f g).y b b = (rp f g).y c c * (rp f g).y d d) : a.1 = c ∨ a.1 = d := by
    by_contra! ne
    obtain ⟨g, -, m⟩ := y.indep v hv (i := Pi.single a 1 + Pi.single b 1) (j := Pi.single c 1 + Pi.single d 1) fun e => by simpa [Fin.val_ne_iff.1 ne.1, Fin.val_ne_iff.1 ne.2] using congrFun e a
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib] at m
    exact m (e.le ((RingHom.sub_mem_ker_iff f).2 (by simpa [Pi.single_apply, rp] using h g)))
  have sp {r s} (ne : r ≠ s) (c : k) : ∃ g, (rp f g).y r s / (rp f g).y j.succ j.succ ≠ c * (1 - ll j (rp f g).y) := by
    by_contra! h
    obtain ⟨u, hu, m⟩ := InnerPoints.exists_span y.prime y.spans
    have := Submodule.span_induction (p := fun (x : Mat n (𝒰 O D.K n)) _ => f (x r s) = c * (f (x j.succ j.succ) - f (x j.castSucc j.castSucc))) (by
      rintro _ ⟨g, rfl⟩
      have := h g
      rwa [ll, one_sub_div (pointRep_diag_ne_zero f _ _), ← mul_div_assoc, div_left_inj' (pointRep_diag_ne_zero f _ _)] at this) (by simp)
      (fun _ _ _ _ a b => by simp only [Matrix.add_apply, map_add, a, b]; ring) (fun _ _ _ a => by simp only [Matrix.smul_apply, smul_eq_mul, map_mul, a]; ring)
      (m (.of fun i k => if i = k then 0 else 1))
    exact hu (e.le (by simpa [ne] using this))
  refine heis_indep (heis_rp l (funext fun j => e.ge (t_mem y j))) (fun i j h => ?_) (fun i j h => ?_) ne z j (sp Fin.castSucc_lt_succ.ne) (sp Fin.castSucc_lt_succ.ne')
  · simpa [Fin.val_inj] using ind fun g => (div_eq_div_iff (pointRep_diag_ne_zero f g _) (pointRep_diag_ne_zero f g _)).1 (congrFun h g)
  · have h (g) := eq_of_div_eq_one ((div_mul_div_comm ..).symm.trans (h g))
    have a := ind h
    have b := ind fun g => (mul_comm ..).trans (h g)
    simp only [Fin.val_succ, Fin.val_castSucc] at a b; omega

theorem th_span [CharP k p] {f : 𝒰 O D.K n →+* k} (l : sols O n S ≤ RingHom.ker f) (e : RingHom.ker f = 𝔶) :
    Submodule.span k ((fun v j => th j (rp f (frob v)) (rp f (frob v))) '' {v | v.place ∈ A.set ∧ S.toCl (frob v) ∈ DeepPrimeGenerators.pows p S.LevelClassGroup}) = ⊤ := by
  have z : f ∘ (uS O D.K n).t = 0 := funext fun j => e.ge (t_mem y j)
  by_contra h
  obtain ⟨a, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top h)
  obtain ⟨a, rfl⟩ := (dotProductEquiv k (Fin n)).surjective a
  obtain ⟨v, hv, -⟩ := StableLevel.exists_frob A S (g := 1) (map_one _)
  have H := heis_rp l z
  have reg (j) : ll j (rp f (frob v ^ p)).y ≠ 1 := fun h => diagRatio_frob_ne_one y e.le hv j (frobenius_inj k p ((((H j).hom.map_pow _ _).symm.trans h).trans (map_one _).symm))
  refine ne ((LinearEquiv.map_eq_zero_iff _).2 (funext (th_indep y l e reg fun h m => by_contra fun nz => ?_)))
  obtain ⟨w, hw, -, m, -⟩ := far_frob (A := A) S ((isOpen_th l z a).inter ((DeepPrimeGenerators.isOpen_pows (p := p) S.LevelClassGroup).preimage (map_continuous S.toCl)))
    (fun g m x => by
      obtain ⟨g, rfl⟩ := mul_right_surjective x g
      rw [mul_assoc, mul_inv_cancel_right]
      refine ⟨⟨fun j => ((H j).swap (m.1.1 j)).1, (Finset.sum_congr rfl fun j _ => congrArg (a j * ·) ((H j).swap (m.1.1 j)).2).trans_ne m.1.2⟩, ?_⟩
      rw [Set.mem_preimage, map_mul, mul_comm, ← map_mul]; exact m.2)
    (fun g m x k => by simpa only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, pointRep_mul₂ l, pointRep_eq_one_of_mem_pKer l k, groupMul_one, map_mul, EisensteinLadder.toCl_pKer k, mul_one] using m)
    ⟨frob v ^ p * h, ⟨⟨fun j => by rw [(H j).ml, (H j).der m, mul_one]; exact reg j, nz⟩, by
      rw [Set.mem_preimage, map_mul, show S.toCl h = 1 from Abelianization.commutator_subset_ker S.toCl.toMonoidHom m, mul_one, map_pow]; exact ⟨_, rfl⟩⟩,
      D.K.ε.ker.mul_mem (D.K.ε.ker.pow_mem (x := frob v) ((deep_of_mem hv).2 ⟨frob_mem v, (frob v).2⟩) p) (Abelianization.commutator_subset_ker _ m)⟩
  exact m.1.2 (le (Submodule.subset_span ⟨w, ⟨hw, m.2⟩, rfl⟩))

def form (f : 𝒰 O D.K n →+* k) (g : Els S) (j : Fin n) : k := ∑ v : S.primes, if Wild v.1 then 0 else th j (rp f (frob v.1)) (rp f (g v))

omit y in
theorem far_cls : ∀ᶠ S in far A, ∀ v : S.primes, ¬ Wild v.1 → v.1.place ∈ A.set := far_isLevel.mono fun S h v => (h.1.mem _ (S.mem_primes.1 v.2)).resolve_left

theorem exists_form (u : ∀ a ∉ 𝔶, IsUnit (f a)) (cl : ∀ v : S.primes, ¬ Wild v.1 → v.1.place ∈ A.set) (g : Els S) (j) :
    ∃ r, ∀ (k : Type) [Field k] (φ : R →+* k), φ r = form (φ.comp f) g j := by
  have iv {a : R} (h : IsUnit a) {k : Type} [Field k] (φ : R →+* k) : φ (Ring.inverse a) = (φ a)⁻¹ := by obtain ⟨a, rfl⟩ := h; simp
  have d (g i) : IsUnit ((rp f g).y i i) := (diag_unit g i).map f
  let T (a b : El n R) := b.e j * ∏ i : Fin (n + 1) with j.1 < i.1, Ring.inverse (b.y i i) +
    b.y j.succ j.castSucc * Ring.inverse (b.y j.succ j.succ) * (a.y j.castSucc j.succ * Ring.inverse (a.y j.succ j.succ - a.y j.castSucc j.castSucc))
  refine ⟨∑ v : S.primes, if Wild v.1 then 0 else T (rp f (frob v.1)) (rp f (g v)), fun k _ φ => (map_sum ..).trans (Finset.sum_congr rfl fun v _ => ?_)⟩
  split_ifs with w
  · exact φ.map_zero
  have s : IsUnit ((rp f (frob v.1)).y j.succ j.succ - (rp f (frob v.1)).y j.castSucc j.castSucc) := by
    have := u _ (y.sep (cl v w) (Fin.castSucc_lt_succ (i := j)).ne')
    rwa [map_sub] at this
  rw [th, bb, ll, one_sub_div (pointRep_diag_ne_zero _ _ _), div_div_div_cancel_right₀ (pointRep_diag_ne_zero _ _ _)]
  simp only [T, map_add, map_mul, map_prod, iv s, iv (d _ _), map_sub, ee, cc, minor_zero, div_eq_mul_inv, Finset.prod_inv_distrib]; rfl

theorem forms : ∀ᶠ S in far A, ∃ g : Fin n → Els S, (∀ i, g i ∈ tame S ∧ ar S (g i) = 1) ∧
    ∀ (k : Type) [Field k] (f : 𝒰 O D.K n →+* k), RingHom.ker f ≤ 𝔶 → (Matrix.of fun i => form f (g i)).det ≠ 0 := by
  have := y.prime
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : CommRing R) (_ : Algebra (𝒰 O D.K n) R), IsLocalization.AtPrime R 𝔶 ∧ IsLocalRing R :=
    ⟨Localization.AtPrime 𝔶, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨f, hf, e⟩ : ∃ f, (residue R).comp (algebraMap (𝒰 O D.K n) R) = f ∧ RingHom.ker f = 𝔶 :=
    ⟨_, rfl, Ideal.ext fun a => (residue_eq_zero_iff _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff R 𝔶 a)⟩
  obtain ⟨⟨S, lv⟩, hS⟩ := y.level
  have l : sols O n S ≤ RingHom.ker f := le_trans (le_trans le_sup_left le_sup_left) (hS.trans e.ge)
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    simpa using e.ge (hS <| Ideal.mem_sup_left <| Ideal.mem_sup_right <| Ideal.subset_span (Cond.Eqn.modp (p : O) trivial IsScal.p_mem))
  have bas {k : Type} [Field k] {s : Set (Fin n → k)} (h : Submodule.span k s = ⊤) : ∃ M : Matrix (Fin n) (Fin n) k, M.det ≠ 0 ∧ ∀ i, M i ∈ s :=
    let b := Module.Basis.ofSpan h.ge
    let e := (Pi.basisFun k (Fin n)).indexEquiv b
    ⟨.of (b ∘ e), ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (b.linearIndependent.comp e e.injective))).ne_zero,
      fun i => Module.Basis.ofSpan_subset h.ge ⟨e i, rfl⟩⟩
  obtain ⟨M, ne, h⟩ := bas (th_span y l e)
  choose v hv hM using h
  filter_upwards [far_cls, far_L1, far_ge lv, eventually_all.2 fun i => StableLevel.far_mem (hv i).1] with T cl l1 le mem
  have H := heis_rp l (funext fun j => e.ge (t_mem y j))
  have ex := exists_rel (V := Fin n → ResidueField R) (fun x => by ext; simp) le l1 (fun v g j => if Wild v then 0 else th j (rp f (frob v)) (rp f g))
    (fun v g m => by ext; simp [pointRep_eq_one_of_mem_pKer l m]) fun v m w g h => funext fun j => by
      have a : v.place ∈ A.set := cl ⟨v, m⟩ w
      have c := congrArg (bb j) (rp_mul_comm_of_deep l (deep_of_mem a) h (fr v))
      simp only [Pi.add_apply, if_neg w, th, (H j).me, (H j).mc, (H j).mb] at c ⊢
      linear_combination cc j (rp f g).y * ((1 - ll j (rp f (frob v)).y)⁻¹ * c - bb j (rp f h).y * mul_inv_cancel₀ (sub_ne_zero.2 (diagRatio_frob_ne_one y e.le a j).symm))
  choose g tm rel hg using fun i => ex ⟨v i, mem i⟩ (deep_of_mem (hv i).1) (fr _) (hv i).2
  refine ⟨g, fun i => ⟨tm i, rel i⟩, fun k _ f' le => ?_⟩
  choose r hr using exists_form y (f := algebraMap _ R) (fun a m => IsLocalization.map_units (M := 𝔶.primeCompl) R ⟨a, m⟩) cl
  have dt (k : Type) [Field k] (φ : R →+* k) : (Matrix.of fun i => form (φ.comp (algebraMap (𝒰 O D.K n) R)) (g i)).det = φ (Matrix.of fun i => r (g i)).det := by
    rw [φ.map_det]; exact congrArg _ (Matrix.ext fun i j => (hr (g i) j k φ).symm)
  rw [← IsLocalization.lift_comp (M := 𝔶.primeCompl) (S := R) (g := f') fun a => Ne.isUnit fun z => a.2 (le z), dt]
  refine (IsUnit.map _ ((residue_ne_zero_iff_isUnit _).1 ?_)).ne_zero
  rw [← dt, hf]
  refine (congrArg _ (Matrix.ext fun i j => ?_)).trans_ne ne
  have := congrFun (hg i) j
  rw [Finset.sum_apply, if_neg (deep_of_mem (hv i).1).not_wild] at this
  exact this.trans (congrFun (hM i) j)

variable [IsLocalRing R] (le : RingHom.ker ((residue R).comp f) ≤ 𝔶) (z : residue R ∘ f ∘ (uS O D.K n).t = 0) {v : D.K.Prime} {d : Dec v → Fin (n + 1) → R}

variable (f d) in
structure Sorted : Prop where
  wild : ∀ (w : Wild v) g i, d g i = f ((uS O D.K n).δ ⟨v, w⟩ g i)
  deep : ¬ Wild v → Eig f d ∧ ∀ i, residue R (d (fr v) i) = residue R ((rp f (frob v)).y i i)

section
include le z

theorem exists_sort (a : v.place ∈ A.set) (h : Eig f d) : ∃ σ : Equiv.Perm (Fin (n + 1)), (Eig f fun g i => d g (σ i)) ∧ ∀ g i, residue R (d g (σ i)) = residue R ((rp f g).y i i) := by
  have ex (i) : ∃ m, residue R ((rp f (frob v)).y i i) = residue R (d (fr v) m) := by
    have := congrArg (fun q : R[X] => (q.map (residue R)).eval (residue R ((rp f (frob v)).y i i) - 1)) h.ch
    beta_reduce at this
    rw [← Matrix.charpoly_map, map_toMat, z, Matrix.charpoly_of_upperTriangular _ fun a b (l : b < a) => (by
      rw [toMat_apply, wt_update (j := ⟨b, by omega⟩) _ ⟨le_rfl, l⟩]; simp), eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [toMat_apply])] at this
    simpa [Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using this.symm
  choose σ hσ using ex
  obtain ⟨σ, rfl⟩ : ∃ e : Equiv.Perm (Fin (n + 1)), ⇑e = σ :=
    ⟨.ofBijective σ (Finite.injective_iff_bijective.1 fun i j e => rp_frob_diag_injective y le a ((hσ i).trans (by rw [e]; exact (hσ j).symm))), rfl⟩
  refine ⟨σ, ⟨h.ch.trans (Equiv.prod_comp σ _).symm, fun g => (h.ex g).imp fun _ e => ⟨e.1, fun _ => e.2 _⟩⟩, fun g i => ?_⟩
  obtain ⟨q, a, b⟩ := h.ex g
  rw [a, b]; exact (map_orderEval_diag _ z q i (by simp [hσ])).symm

theorem local_cut (all : Cond.all O n {} S ≤ RingHom.ker f) (cl : ¬ Wild v → v.place ∈ A.set) (h : Sorted f d) (g : Dec v) :
    ∏ i, d g i = (toMat (f ∘ (uS O D.K n).t) (rp f g).y).det ∧ ∀ j : Fin n, ∃ c,
      ∏ i : Fin (n + 1) with j.1 < i.1, d g i = (rp f g).a (f ∘ (uS O D.K n).t) j * (1 + f ((uS O D.K n).t j) * c) ∧
      ((Wild v → g = 1) → residue R c = if Wild v then 0 else th j (rp ((residue R).comp f) (frob v)) (rp ((residue R).comp f) g)) := by
  have l : sols O n S ≤ _ := le_sup_left.trans all
  by_cases w : Wild v
  · have eq {r} (e : Cond.Eqn O {} (uS O D.K n).toLoc r) : f r = 0 := all (Ideal.mem_sup_right e.mem)
    have dg (i) : ((uS O D.K n).c ⟨v, w⟩ g).y.map f i i = d g i := ((RingHom.sub_mem_ker_iff f).1 (eq (.chr ⟨v, w⟩ g i))).trans (h.wild w g i).symm
    have := conj_tri (residue R) z (x := rp f g) (y := ((uS O D.K n).c ⟨v, w⟩ g).y.map f) (K := ((uS O D.K n).j ⟨v, w⟩).y.map f) (up := up v)
      (fun i k o => eq (.tri ⟨v, w⟩ g i k o)) (pointRep_diag_ne_zero ((residue R).comp f) g)
      (fun i => ((unit_of (y := ((uS O D.K n).j ⟨v, w⟩).y) (Rep.universalSolution_coord_mem_maximalIdeal (.j ⟨v, w⟩ (.y i i)))).map ((residue R).comp f)).ne_zero) (omul_rp_frame_comm l ⟨v, w⟩ g)
    simp only [dg] at this
    refine ⟨this.1, fun j => (this.2 j).imp fun c e => ⟨e.1, fun o => ?_⟩⟩
    obtain rfl := o w
    have o : ((uS O D.K n).c ⟨v, w⟩ 1).y.map f = 1 := by
      obtain ⟨B, _, _, π, φ, _, s, rfl⟩ := exists_sol l
      exact congrArg El.y ((congrArg (El.map φ) (s.comp ⟨v, w⟩).one).trans (El.map_one φ))
    rw [e.2 (by rw [o, Matrix.one_apply_ne Fin.castSucc_lt_succ.ne])]; simp [w, pointRep_one₂ l]
  obtain ⟨h, o⟩ := h.deep w
  obtain ⟨K, hK, e⟩ := exists_diag (residue R) z h.ch (by simp [o]) fun i j e => rp_frob_diag_injective y le (cl w) (by simp only [map_sub, o, sub_left_inj] at e; exact e)
  have cj (g : Dec v) : triangularAlgebraMul (f ∘ (uS O D.K n).t) (rp f g).y K = triangularAlgebraMul (f ∘ (uS O D.K n).t) K (.diagonal (d g)) := by
    obtain ⟨q, a, b⟩ := h.ex g
    rw [a, e, funext b]
  have := conj_tri (residue R) z (x := rp f g) (up := true) (fun i k o => Matrix.diagonal_apply_ne (d g) (ne_of_gt o)) (pointRep_diag_ne_zero ((residue R).comp f) g) hK (cj g)
  simp only [Matrix.diagonal_apply_eq] at this
  refine ⟨this.1, fun j => (this.2 j).imp fun c e => ⟨e.1, fun _ => ?_⟩⟩
  rw [e.2 (Matrix.diagonal_apply_ne _ Fin.castSucc_lt_succ.ne), if_neg w]
  refine congrArg (fun x : ResidueField R => ee j ((rp f g).map (residue R)) + cc j ((rp f g).y.map (residue R)) * x) (eq_div_of_mul_eq (sub_ne_zero.2 (diagRatio_frob_ne_one y le (cl w) j).symm) ?_)
  have b := congrArg (fun x : Mat n R => bb j (x.map (residue R))) (cj (fr v))
  simp only [map_orderMul, z, pointRep_map] at b
  rw [cocycle_identity_orderMul j (y := K.map (residue R)) hK, cocycle_identity_orderMul j (y := (Matrix.diagonal (d (fr v))).map (residue R)) fun i => (by rw [Matrix.map_apply, Matrix.diagonal_apply_eq, o]; exact pointRep_diag_ne_zero ((residue R).comp f) _ i),
    show bb j ((Matrix.diagonal (d (fr v))).map (residue R)) = 0 by simp [bb, Fin.castSucc_lt_succ.ne]] at b
  linear_combination -b

theorem global_cut (all : Cond.all O n {} S ≤ RingHom.ker f) (cl : ∀ v : S.primes, ¬ Wild v.1 → v.1.place ∈ A.set) {d : ∀ v : S.primes, Dec v.1 → _}
    (h : ∀ v, Sorted f (d v)) (J) (g) (rel : ar S g = 1) : ∃ c : Fin n → R, ∏ v, ∏ i ∈ J, d v (g v) i - 1 = ∑ j, c j * (sg J j * f ((uS O D.K n).t j)) ∧
      (g ∈ tame S → ∀ j, residue R (c j) = form ((residue R).comp f) g j) := by
  have l : sols O n S ≤ _ := le_sup_left.trans all
  choose dt c hc rc using fun v => local_cut y le z all (cl v) (h v) (g v)
  have gl (χ : El n R → R) (o : χ 1 = 1) (m : ∀ a b, χ (groupLaw₂ (f ∘ (uS O D.K n).t) a b) = χ a * χ b) : ∏ v, χ (rp f (g v)) = 1 := by
    obtain ⟨ω, e⟩ := descend (S := S) (fun g => χ (rp f g)) (fun _ _ => by rw [pointRep_mul₂ l, m]) fun _ k => by rw [pointRep_eq_one_of_mem_pKer l k, o]
    simp only [← e]; rw [← map_prod, ← ar_eq_prod_toCl, rel, map_one]
  choose w fw hw using fun j => prod_one_add (residue R) (fun v => f ((uS O D.K n).t j) * c v j) (fun _ => (map_mul ..).trans (mul_eq_zero_of_left (congrFun z j) _)) .univ
  obtain ⟨c', r, e⟩ := prod_set (residue R) z (u := fun i => ∏ v, d v (g v) i) (c := fun j => ∑ v, c v j * w j v)
    (by rw [Finset.prod_comm]; simp only [dt]; exact gl (fun x => (toMat (f ∘ (uS O D.K n).t) x.y).det) (by simp) (by simp [toMat_orderMul]))
    (fun j => by
      rw [Finset.prod_comm]
      simp only [hc, Finset.prod_mul_distrib, gl (·.a (f ∘ (uS O D.K n).t) j) (a_one ..) fun _ _ => a_groupMul .., one_mul, hw, Finset.mul_sum, mul_assoc, Function.comp_apply]) J
  refine ⟨c', by rw [Finset.prod_comm]; exact e, fun t j => ?_⟩
  rw [r, map_sum]; exact Finset.sum_congr rfl fun v _ => by rw [map_mul, fw, mul_one, rc v j (t v)]
end

theorem far_jump : ∀ᶠ S in far A, ∀ (R : Type) [CommRing R] [IsLocalRing R] (f : 𝒰 O D.K n →+* R) (d : ∀ v : S.primes, Dec v.1 → _), RingHom.ker ((residue R).comp f) ≤ 𝔶 →
    residue R ∘ f ∘ (uS O D.K n).t = 0 → Cond.all O n {} S ≤ RingHom.ker f → (∀ v, Sorted f (d v)) → ∀ (J : Finset (Fin (n + 1))) (N : Ideal R) (V : Set (Els S)),
      (∀ g ∈ V, ar S g = 1) → (∀ g ∈ tame S, ar S g = 1 → g ∈ V) →
      ((∀ g ∈ V, ∏ v, ∏ i ∈ J, d v (g v) i - 1 ∈ N) ↔ ∀ j : Fin n, ¬ (j.castSucc ∈ J ↔ j.succ ∈ J) → f ((uS O D.K n).t j) ∈ N) := by
  filter_upwards [forms y, far_cls] with S ⟨g, hg, ne⟩ cl R _ _ f d le z all h J N V sub sup
  choose c e r using global_cut y le z all cl h J
  have sgn (j : Fin n) (t : R) : (¬ (j.castSucc ∈ J ↔ j.succ ∈ J) → t ∈ N) ↔ sg J j * t ∈ N := by
    by_cases a : j.castSucc ∈ J <;> by_cases b : j.succ ∈ J <;> simp [sg, a, b]
  simp only [sgn]
  refine ⟨fun m j => ?_, fun m g k => by rw [e g (sub g k)]; exact N.sum_mem fun j _ => N.mul_mem_left _ (m j)⟩
  have key (M : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (u : IsUnit M.det) (m : ∀ i, M.mulVec x i ∈ N) : x j ∈ N := by
    rw [← Matrix.one_mulVec x, ← M.nonsing_inv_mul u, ← Matrix.mulVec_mulVec]; exact show ∑ i, M⁻¹ j i * M.mulVec x i ∈ N from N.sum_mem fun i _ => N.mul_mem_left _ (m i)
  refine key (.of fun i => c _ (hg i).2) (fun j => sg J j * f ((uS O D.K n).t j)) ((residue_ne_zero_iff_isUnit _).1 ?_) fun i => ?_
  · rw [RingHom.map_det]; exact (congrArg _ (Matrix.ext fun i => r _ (hg i).2 (hg i).1)).trans_ne (ne _ _ le)
  · have := m _ (sup _ (hg i).1 (hg i).2)
    rwa [e _ (hg i).2] at this

end ArtinAllFields.EF.RankInduction₂.Purity₃.TriangularConjugateMinors
