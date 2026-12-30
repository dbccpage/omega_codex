import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SubalgebraShapes
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.RegularElements
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function
open scoped Matrix
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {k : LimitField p} {Λ B R R' κ J : Type} [CommRing Λ] [CommRing B]
  [CommRing R] [CommRing R'] [Field κ] [Fintype J] {d : Exp J n} [Algebra Λ R] [Algebra Λ R'] [Algebra B κ] {N : Shape n} {t : Fin n → R} {l : J → R}
  {f : R →+* R'} {X : Pl D J n R'} {Q : Pl D J n R} {L : Loc D.K n R}

variable (d N t l) in
def Near (x y : Mat n R) : Prop := ∃ z, z - 1 ∈ N.set R ∧ x = scaledMul d t l z y

theorem Near.map {x y} (h : Near d N t l x y) (f : R →+* R') : Near d N (f ∘ t) (f ∘ l) (x.map f) (y.map f) := by
  obtain ⟨z, ⟨a, e⟩, rfl⟩ := h
  exact ⟨z.map f, ⟨f ∘ a, by simp [← N.map_emb f f.map_zero, e, Matrix.map_sub]⟩, map_scaledMul f⟩

theorem near_iff {ok : d.Ok} {x y : (ScaledMatrixAlgebra ok t l)ˣ} : Near d N t l (mx x.1) (mx y.1) ↔ mx (x * y⁻¹).1 - 1 ∈ N.set R :=
  ⟨fun ⟨z, m, e⟩ => by rwa [Units.val_mul, show x.1 = ScaledMatrixAlgebra.of ok t l z * y from e, Units.mul_inv_cancel_right], fun m => ⟨_, m, by simp [← underlyingMatrix_mul]⟩⟩

variable (S H k Λ d Q) in
structure Fine : Prop where
  pl : IsPlainSolution d H Λ S Q
  unit : ∀ v, IsScaledMulUnit d Q.t Q.l (Q.j v).y
  unr : Unr S k Q

variable (S H k Λ d N f X Q L) in
structure Task : Prop where
  x : Fine S H k Λ d X
  q : Fine S H k Λ d Q
  loc : IsPlainLocalData d H Λ L Q.l
  t : Q.t = L.t
  eL : L.map f = X.toLoc
  el : f ∘ Q.l = X.l
  c : ∀ v g, Near d N L.t Q.l (L.c v g).y (Q.c v g).y
  r : ∀ g, Near d N X.t X.l (X.r g) ((Q.r g).map f)
  j : ∀ v, Near d N X.t X.l (X.j v).y ((Q.j v).y.map f)

variable (S H Λ d N f X Q L) in
structure Done (Y : Pl D J n R) : Prop where
  pl : IsPlainSolution d H Λ S Y
  map : Y.map f = X
  eL : Y.toLoc = L
  el : Y.l = Q.l
  r : ∀ g, Near d N Y.t Y.l (Y.r g) (Q.r g)
  j : ∀ v, Near d N Y.t Y.l (Y.j v).y (Q.j v).y

theorem GroupValuedSolution.hom {G : Type} [Group G] [MulDistribMulAction (𝔾 p) G] {c r j} (h : GroupValuedSolution (G := G) S H c r j) (cx : IsHomomorphismSubgroupPair D H k)
    (triv : ∀ g ∈ D.E.E, ∀ x : G, g • x = x) : ∃ s : k.toSubgroup →* G, ∀ g : k.toSubgroup, r g = s g :=
  ⟨.mk' (r ·) fun a b => (h.mul _ (cx.eq.le a.2).1 _ (cx.eq.le b.2).1).trans (by rw [triv _ (cx.eq.le a.2).2]), fun _ => rfl⟩

theorem GroupValuedSolution.comm {G : Type} [Group G] [MulDistribMulAction (𝔾 p) G] {c r j} (h : GroupValuedSolution (G := G) S H c r j) (cx : IsHomomorphismSubgroupPair D H k)
    (triv : ∀ g ∈ D.E.E, ∀ x : G, g • x = x) {v : D.K.Prime} (d : Deep v) : r (frob v) * r (tau v) = r (tau v) * r (frob v) := by
  obtain ⟨s, e⟩ := h.hom cx triv
  simp only [show ∀ g : D.K.G, r g = _ from fun g => e (Subgroup.inclusion cx.le g), ← map_mul, Framed.tau_comm d]

variable (ok : d.Ok)

variable (D t l) in
def Acts [MulDistribMulAction (𝔾 p) (ScaledMatrixAlgebra ok t l)ˣ] : Prop := ∀ (g : 𝔾 p) (x : (ScaledMatrixAlgebra ok t l)ˣ), mx (g • x).1 = star D d t l g (mx x.1)

variable {ok} in
theorem dunit (x : (ScaledMatrixAlgebra ok t l)ˣ) : IsScaledMulUnit d t l (mx x.1) := (isScaledMulUnit_iff ok).2 x.isUnit

variable (D t l) in
theorem exists_acts : ∃ _ : MulDistribMulAction (𝔾 p) (ScaledMatrixAlgebra ok t l)ˣ, Acts D t l ok := by
  choose s e using fun (g : 𝔾 p) (x : (ScaledMatrixAlgebra ok t l)ˣ) => exists_unit ok (ok.unit_star (D := D) (g := g) (dunit x))
  exact ⟨{ smul := s
           one_smul x := Units.ext ((e 1 x).trans (star_of_mem (one_mem _)))
           mul_smul g h x := show s _ _ = s _ (s _ _) from Units.ext (eq_of_mx_eq (by rw [e, e, e, ok.star_star (dunit x)]))
           smul_one g := Units.ext ((e g 1).trans ok.star_one)
           smul_mul g x y := show s _ _ = s _ _ * s _ _ from Units.ext (eq_of_mx_eq (by simp only [e, Units.val_mul, underlyingMatrix_mul, ok.star_mul (dunit x) (dunit y)])) }, e⟩

namespace Acts
variable {ok} [MulDistribMulAction (𝔾 p) (ScaledMatrixAlgebra ok t l)ˣ] (a : Acts D t l ok)
include a

theorem triv (g) (m : g ∈ D.E.E) (x : (ScaledMatrixAlgebra ok t l)ˣ) : g • x = x := Units.ext ((a g x).trans (star_of_mem m))
theorem tr {g} (m : g ∉ D.E.E) (x : (ScaledMatrixAlgebra ok t l)ˣ) : mx (g • x).1 = (mx x⁻¹.1)ᵀ :=
  (a g x).trans (ok.star_eq m (by rw [← ok.transpose, ← underlyingMatrix_mul, Units.inv_mul, underlyingMatrix_one, Matrix.transpose_one]))

theorem exists_globalSolution (h : Fine S H k Λ d Q) (et : Q.t = t) (el : Q.l = l) : ∃ c r j, GroupValuedSolution (G := (ScaledMatrixAlgebra ok t l)ˣ) S H c r j ∧
    (∀ v g, mx (c v g).1 = (Q.c v g).y) ∧ (∀ g, mx (r g).1 = Q.r g) ∧ ∀ v, mx (j v).1 = (Q.j v).y := by
  subst et el
  choose c ec using fun v g => exists_unit ok (h.pl.unit_c v g)
  choose r er using fun g => exists_unit ok (h.pl.unit_r ok g)
  choose j ej using fun v => exists_unit ok (h.unit v)
  have e (x y : (ScaledMatrixAlgebra ok Q.t Q.l)ˣ) : x = y ↔ mx x.1 = mx y.1 := Units.ext_iff
  refine ⟨c, r, j, ?_, ec, er, ej⟩
  constructor <;> simp only [e, Units.val_mul, underlyingMatrix_mul, a _ _, ec, er, ej]
  exacts [h.pl.junk, h.pl.mul, h.pl.unr, h.pl.frame, h.pl.j_link]

theorem quot (nm : N.Normal d t l) : ∃ (G : Type) (_ : Group G) (_ : MulDistribMulAction (𝔾 p) G) (q : (ScaledMatrixAlgebra ok t l)ˣ →* G),
    (∀ (g : 𝔾 p) x, q (g • x) = g • q x) ∧ ∀ x, q x = 1 ↔ mx x.1 - 1 ∈ N.set R := by
  refine exists_quot { carrier := {x : (ScaledMatrixAlgebra ok t l)ˣ | mx x.1 - 1 ∈ N.set R}, one_mem' := ⟨0, by simp [underlyingMatrix_one]⟩, mul_mem' := nm.mul _ _
                       inv_mem' := fun {x} => nm.inv _ _ x.mul_inv } ⟨fun x m y => ?_⟩ fun g x m => ?_
  · have : mx (y.1 * ((x.1 - 1) * y⁻¹.1)) ∈ N.set R := nm.conj _ _ y.mul_inv _ m
    rwa [sub_mul, mul_sub, one_mul, Units.mul_inv, ← mul_assoc] at this
  by_cases h : g ∈ D.E.E
  · rwa [a.triv g h]
  show mx _ - 1 ∈ N.set R
  simpa [a.tr h] using nm.tr _ (nm.inv _ (mx x⁻¹.1) x.mul_inv m)
end Acts

variable (Λ t l) in
theorem exists_alg : ∃ (_ : Algebra Λ (ScaledMatrixAlgebra ok t l)) (tr : ScaledMatrixAlgebra ok t l →ₗ[Λ] ScaledMatrixAlgebra ok t l), (∀ x, mx (tr x) = (mx x)ᵀ) ∧
    ∀ {T : Type} [TopologicalSpace T] (h : T → ScaledMatrixAlgebra ok t l), IsCont Λ h ↔ ∀ i k, IsCont Λ fun t => mx (h t) i k := by
  let _ : Module Λ (ScaledMatrixAlgebra ok t l) := (inferInstance : Module Λ (Mat n R))
  have e (a : Λ) (x : ScaledMatrixAlgebra ok t l) : a • x = algebraMap Λ R a • x := (algebraMap_smul R a (mx x)).symm
  exact ⟨.ofModule (fun a x y => by rw [e, e, smul_mul_assoc]) (fun a x y => by rw [e, e, mul_smul_comm]),
    (Matrix.transposeLinearEquiv (Fin (n + 1)) (Fin (n + 1)) Λ R).toLinearMap, fun _ => rfl, fun h =>
    ⟨fun c i k => (IsCont.apply (h := fun t i k => mx (h t) i k) c i).apply k, fun c => IsCont.pi (h := fun t i k => mx (h t) i k) fun i => .pi (c i)⟩⟩

include ok in
set_option maxHeartbeats 800000 in
theorem Task.step [IsCNL Λ] (T : Task S H k Λ d N f X Q L) (cx : IsHomomorphismSubgroupPair D H k) (lev : D.IsLevel A.set S) (two : IsUnit (2 : B)) (two' : IsUnit (2 : Λ))
    {res : R' →+* κ} {ε} (sm : EF.Smo.Small Λ B f res ε) (nm : N.Normal d L.t Q.l) (un : IsUnobstructedInSubalgebra S k B d N (X.map res))
    (sep : ∀ v ∈ S.primes, ¬ Wild v → ((X.map res).charpoly d (frob v)).Separable) : ∃ Y, Done S H Λ d N f X Q L Y := by
  have := sm.isLocalHom
  have et : f ∘ L.t = X.t := congrArg Loc.t T.eL
  have dp (v) (m : v ∈ S.primes) (w : ¬ Wild v) : Deep v := A.isDeep ((lev.mem _ (S.mem_primes.1 m)).resolve_left w) _
  obtain ⟨_, a⟩ := exists_acts D L.t Q.l ok
  obtain ⟨_, a'⟩ := exists_acts D X.t X.l ok
  obtain ⟨F, eF⟩ := exists_ringHom_mx_eq_map ok f et T.el
  obtain ⟨ρ, eρ⟩ := exists_ringHom_mx_eq_map ok res (t := X.t) (l := X.l) rfl rfl
  obtain ⟨E, eE⟩ : ∃ E : ScaledMatrixAlgebra ok (res ∘ X.t) (res ∘ X.l) →+ ScaledMatrixAlgebra ok L.t Q.l, ∀ m, mx (E m) = (mx m).map ε := ⟨ε.mapMatrix (m := Fin (n + 1)) (n := Fin (n + 1)), fun _ => rfl⟩
  have iE : Injective E := fun x y h => eq_of_mx_eq (Matrix.map_injective sm.inj (by simpa only [eE] using congrArg mx h))
  have dc (i m k) : scaledStructureConst d (res ∘ X.t) (res ∘ X.l) i m k = res (f (scaledStructureConst d L.t Q.l i m k)) := by simp [scaledStructureConst, map_cst, ← et, ← T.el]
  have left (x m) : x * E m = E (ρ (F x) * m) := eq_of_mx_eq (by ext; simp only [eE, underlyingMatrix_mul, eρ, eF, dmul_apply_eq_sum, Matrix.map_apply, sm.mul, map_sum, map_mul, dc])
  have right (x m) : E m * x = E (m * ρ (F x)) := eq_of_mx_eq <| by
    ext; simp only [eE, underlyingMatrix_mul, eρ, eF, dmul_apply_eq_sum, Matrix.map_apply, map_sum, dc]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_right_comm, sm.mul, f.map_mul, res.map_mul, mul_right_comm]
  have FE (m) : F (E m) = 0 := eq_of_mx_eq (by rw [eF, eE]; exact Matrix.ext fun _ _ => sm.zero _)
  obtain ⟨U, eU⟩ : ∃ U : (ScaledMatrixAlgebra ok L.t Q.l)ˣ →* (ScaledMatrixAlgebra ok X.t X.l)ˣ, ∀ x, (U x).1 = F x := ⟨Units.map F.toMonoidHom, fun _ => rfl⟩
  have unit (x) (y : (ScaledMatrixAlgebra ok X.t X.l)ˣ) (h : F x = y) : ∃ z, U z = y ∧ z.1 = x := by
    obtain ⟨z, e⟩ := exists_unit ok (ok.unit_of_map (t := L.t) (l := Q.l) (y := mx x) f (by rw [← eF, h, et, T.el]; exact dunit y))
    exact ⟨z, Units.ext (by rw [eU, eq_of_mx_eq e, h]), e⟩
  obtain ⟨G, _, _, q, eq, kq⟩ := a.quot nm
  have near (x y) : q x = q y ↔ Near d N L.t Q.l (mx x.1) (mx y.1) := by rw [near_iff, ← kq, map_mul, map_inv, mul_inv_eq_one]
  let ι := (ScaledMatrixAlgebra.of ok (res ∘ X.t) (res ∘ X.l)).toLinearMap ∘ₗ N.emb
  have ee (m) : mx (E (ι m)) = N.emb (ε ∘ m) := (eE _).trans (N.map_emb ε ε.map_zero m)
  have ker (x) : U.prod q x = 1 ↔ ∃ m, x.1 = 1 + E (ι m) := by
    rw [MonoidHom.prod_apply, Prod.mk_eq_one, kq, Units.ext_iff, eU]
    refine ⟨fun ⟨h, b, e⟩ => ?_, fun ⟨m, e⟩ => ⟨by simp [e, FE], _, (ee m).symm.trans (eq_sub_of_add_eq' e.symm)⟩⟩
    have z : f ∘ b = 0 := LeftInverse.injective N.co_emb (by simp [← N.map_emb f f.map_zero, e, Matrix.map_sub, ← eF, h, underlyingMatrix_one])
    choose m hm using fun i => (sm.ker (b i)).1 (congrFun z i)
    exact ⟨m, eq_add_of_sub_eq' (eq_of_mx_eq (by rw [ee, show ε ∘ m = b from funext hm, e]; rfl))⟩
  obtain ⟨cX, rX, jX, gX, ecX, erX, ejX⟩ := a'.exists_globalSolution T.x rfl rfl
  obtain ⟨cQ, rQ, jQ, gQ, ecQ, erQ, ejQ⟩ := a.exists_globalSolution T.q T.t rfl
  obtain ⟨sX, hX⟩ := gX.hom cx a'.triv
  obtain ⟨sQ, hQ⟩ := gQ.hom cx a.triv
  obtain ⟨c, ec⟩ : ∃ c : ∀ v : WildPrime D.K, Dec v.1 →* (ScaledMatrixAlgebra ok L.t Q.l)ˣ, ∀ v g, mx (c v g).1 = (L.c v g).y := by
    choose c e using fun v g => exists_unit ok (T.loc.unit_c v g)
    exact ⟨fun v => .mk' (c v) fun g h => Units.ext (eq_of_mx_eq (by simp only [Units.val_mul, underlyingMatrix_mul, e, T.loc.c_mul])), e⟩
  obtain ⟨s, fs, cs⟩ := Sha.exists_section (B := Λ) (h := fun g : k.toSubgroup => N.co (mx (rX g * (U (rQ g))⁻¹).1 - 1)) (by
    simp only [hQ, ← map_inv]
    simp only [← hQ, Units.val_mul, underlyingMatrix_mul, eU, eF, erX, erQ]
    exact .pi fun i => (isCont_dmul (y := fun g : k.toSubgroup => (Q.r g⁻¹.1).map f) (cx.cont T.x.pl)
      (fun i j => ((cx.cont T.q.pl i j).comp continuous_inv).map (AlgHom.toLinearMap ⟨f, sm.alg⟩)) (N.row i) (N.col i)).sub (.const _))
    ((AlgHom.toLinearMap ⟨f, sm.alg⟩).compLeft N.ι) sm.onto.comp_left
  have (x : (ScaledMatrixAlgebra ok X.t X.l)ˣ) (y) (h : Near d N X.t X.l (mx x.1) (mx (U y).1)) :
      ∃ z, U z = x ∧ q z = q y ∧ mx z.1 = scaledMul d L.t Q.l (1 + N.emb (s (N.co (mx (x * (U y)⁻¹).1 - 1)))) (mx y.1) := by
    obtain ⟨b, e⟩ := near_iff.1 h
    rw [← e, N.co_emb]
    obtain ⟨z, u, v⟩ := unit (ScaledMatrixAlgebra.of ok _ _ (1 + N.emb (s b))) (x * (U y)⁻¹) <| eq_of_mx_eq <| by
      rw [eF, underlyingMatrix_of, Matrix.map_add _ f.map_add, N.map_emb f f.map_zero, show f ∘ s b = b from fs b, e]; simp
    exact ⟨z * y, by simp [u], by rw [map_mul, (kq z).2 ⟨s b, by rw [v, underlyingMatrix_of, add_sub_cancel_left]⟩, one_mul], by rw [Units.val_mul, v]; rfl⟩
  choose! z hz using this
  have hr (g) := hz (rX g) (rQ g) (by rw [eU, eF, erX, erQ]; exact T.r g)
  have hj (v) := hz (jX v) (jQ v) (by rw [eU, eF, ejX, ejQ]; exact T.j v)
  have Fr (g) : F (z (rX g) (rQ g)) = rX g := by rw [← eU, (hr g).1]
  have chart (v : TamePrime D.K) (x y) (hx : F x = rX (tau v.1)) (hy : F y = rX (frob v.1)) :
      ∃ η m, f ∘ η = X.η v ∧ x - E m = 1 + ∑ i, η i • (y - 1) ^ i.1 ∧ (x - E m) * y = y * (x - E m) := by
    obtain ⟨η, e⟩ := sm.onto.comp_left (X.η v)
    have h : mx (F (x - (1 + ∑ i, η i • (y - 1) ^ i.1))) = 0 := (map_sub F _ _).trans <| sub_eq_zero.2 <| eq_of_mx_eq <| by
      rw [hx, erX, eF, mx_one_add_sum_smul_pow, map_chart, ← eF, hy, erX, et, T.el, T.x.pl.chart, ← e]; rfl
    rw [eF] at h
    choose m hm using fun i k => (sm.ker _).1 (congrFun₂ h i k)
    refine ⟨η, ScaledMatrixAlgebra.of ok _ _ (.of m), e, ?_⟩
    rw [show E (ScaledMatrixAlgebra.of ok _ _ (.of m)) = x - (1 + ∑ i, η i • (y - 1) ^ i.1) from (eE _).trans (Matrix.ext hm), sub_sub_cancel]
    exact ⟨rfl, (Commute.one_left y).add_left (.sum_left _ _ _ fun i _ => (((Commute.refl y).sub_left (.one_left y)).pow_left _).smul_left _)⟩
  have reg (v : D.K.Prime) (m : v ∈ S.primes) (w : ¬ Wild v) : Regular n κ (ρ (rX (frob v))) := regular _ (by rw [eρ, erX]; exact sep v m w)
  obtain ⟨π, no, ad⟩ := un
  have ad (g : k.toSubgroup) (m) : ι (π g m) = ρ (rX g) * (ι m * ρ (rX g)⁻¹.1) := eq_of_mx_eq <| by
    rw [underlyingMatrix_mul, underlyingMatrix_mul, eρ, eρ, erX, hX, ← map_inv, ← hX, erX]; exact (ad g m).symm
  obtain ⟨_, tr, etr, ct⟩ := exists_alg Λ L.t Q.l ok
  have cemb {T : Type} [TopologicalSpace T] {h : T → N.ι → R} (c : IsCont Λ h) (i k) : IsCont Λ fun t => N.emb (h t) i k :=
    c.map ((Matrix.entryLinearMap R R i k ∘ₗ N.emb).restrictScalars Λ)
  obtain ⟨r, j, g, qr, qj, cr⟩ := GroupValuedSolution.correct cx lev no two two' a.triv tr (fun x => (a.tr (fun h => D.c_notMem ⟨D.c_mem, h⟩) x).trans (etr _).symm)
    (E.comp ι.toAddMonoidHom) (iE.comp (LeftInverse.injective N.co_emb)) (fun a b => by simp [left, FE])
    (fun T _ h => by
      simp only [ct, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, ee]
      exact ⟨fun c => cemb (.pi fun i => (sm.cont _).1 (c.apply i)),
        fun c => .pi fun i => (sm.cont _).2 ((c (N.row i) (N.col i)).congr fun t => congrFun (N.co_emb (ε ∘ h t)) i)⟩)
    (U.prod q) (fun g x => Prod.ext (show U _ = g • U x from Units.ext (eq_of_mx_eq (by
      rw [a', eU, eU, eF, eF, a, ok.map_star f (dunit x), et, T.el]))) (eq g x)) ker
    (c := c) (fun v m g h e => Units.ext (eq_of_mx_eq (by rw [a, ec, ec]; exact (T.loc.link v m g h e).1)))
    (fun v => by simpa only [ct, ec] using T.loc.c_cont v) (fun g => z (rX g) (rQ g)) (fun v => z (jX v) (jQ v))
    (by
      have u (v g) : U (c v g) = cX v g := Units.ext (eq_of_mx_eq (by rw [eU, eF, ec, ecX, ← T.eL]; rfl))
      have w (v g) : q (c v g) = q (cQ v g) := by rw [near, ec, ecQ]; exact T.c v g
      simpa only [MonoidHom.prod_apply, hr, hj, u, w] using gX.prod (gQ.map q eq))
    (by simp only [ct, hr, erQ]; exact isCont_dmul (fun i k => (IsCont.const _).add (cemb cs i k)) (cx.cont T.q.pl))
    (fun g i m => by
      simp only [hX, hQ, map_mul, (hX i).symm.trans (Units.val_eq_one.1 ((erX i).trans (T.x.unr i m))),
        (hQ i).symm.trans (Units.val_eq_one.1 ((erQ i).trans (T.q.unr i m))), mul_one])
    (fun g m => show _ * E (ι m) = E (ι _) * _ by rw [left, right, Fr, ad, mul_assoc, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one])
    fun v m w => by
      obtain ⟨η, b, -, -, cm⟩ := chart ⟨v, w⟩ _ _ (Fr _) (Fr _)
      obtain ⟨o, ho⟩ := (ker (z (rX (frob v)) (rQ (frob v)) * z (rX (tau v)) (rQ (tau v)) * (z (rX (tau v)) (rQ (tau v)) * z (rX (frob v)) (rQ (frob v)))⁻¹)).1 <| by
        rw [map_mul, map_inv, mul_inv_eq_one]
        simp only [MonoidHom.prod_apply, map_mul, hr]
        simp only [Prod.mk_mul_mk, ← map_mul, gX.comm cx a'.triv (dp v m w), gQ.comm cx a.triv (dp v m w)]
      obtain ⟨_, ⟨b, rfl⟩, e⟩ := Regular.remove (n := n) (ρ := ρ.comp F) iE left right (fun m => by simp [FE])
        (x := z (rX (tau v)) (rQ (tau v))) (y := z (rX (frob v)) (rQ (frob v))) (by rw [RingHom.comp_apply, Fr]; exact reg v m w) (LinearMap.range ι)
        (by rintro _ ⟨m, rfl⟩; simp only [RingHom.comp_apply, ← eU, map_inv, hr]; exact ⟨_, ad ⟨_, cx.le (frob v).2⟩ m⟩) ⟨o, rfl⟩ ((Units.mul_inv_eq_iff_eq_mul _).1 ho) cm
      obtain ⟨x, -, ex⟩ := unit (1 + E (ι b)) 1 (by simp [FE])
      exact ⟨x * z (rX (tau v)) (rQ (tau v)), by rw [map_mul, (ker x).2 ⟨b, ex⟩, one_mul], Units.ext (by simpa only [Units.val_mul, ex] using e)⟩
  simp only [MonoidHom.prod_apply, hr, hj, Prod.mk.injEq] at qr qj
  have Fr (g) : F (r g) = rX g := by rw [← eU, (qr g).1]
  have (v : TamePrime D.K) : ∃ η, f ∘ η = X.η v ∧ (r (tau v.1)).1 = 1 + ∑ i, η i • ((r (frob v.1)).1 - 1) ^ i.1 ∧ (v.1 ∉ S.primes → η = 0) := by
    by_cases h : v.1 ∈ S.primes
    swap
    · exact ⟨0, by ext; simp [T.x.pl.η_zero v h], by simp [g.unr (tau v.1) ⟨_, mt S.mem_primes.2 h, (isTau_tau v.2).1.1.1⟩], fun _ => rfl⟩
    obtain ⟨η, m, e, x, cm⟩ := chart v _ _ (Fr _) (Fr _)
    rw [sub_mul, mul_sub, ← Units.val_mul, ← Units.val_mul, g.comm cx a.triv (dp _ h v.2), sub_right_inj, left, right, Fr] at cm
    obtain ⟨b, rfl⟩ := (reg _ h v.2).centralizerPolynomial m (iE cm).symm
    have es (b) (y : ScaledMatrixAlgebra ok L.t Q.l) : ε b • y = E (b • ρ (F y)) := eq_of_mx_eq (by ext; simp [eE, underlyingMatrix_smul, eρ, eF, mul_comm (ε b), sm.mul, mul_comm b])
    refine ⟨fun i => η i + ε (b i), by ext; simp [← e, sm.zero], ?_, (absurd h ·)⟩
    simp only [eq_add_of_sub_eq x, add_smul, Finset.sum_add_distrib, es, map_pow, map_sub, map_one, Fr, map_sum, add_assoc]
  choose η fη ch η0 using this
  have fr (g) : (mx (r g).1).map f = X.r g := by rw [← eF, Fr, erX]
  have m {x y : (ScaledMatrixAlgebra ok L.t Q.l)ˣ} (h : x = y) : mx x.1 = mx y.1 := h ▸ rfl
  refine ⟨⟨⟨L, fun g => ⟨mx (r g).1, 0⟩, η, fun v => ⟨mx (j v).1, 0⟩⟩, Q.l, fun g => mx (r g).1⟩,
    ⟨T.loc, fun x h => m (g.junk x h), fun x h y k => (m (g.mul x h y k)).trans (by rw [Units.val_mul, underlyingMatrix_mul, a]), (ct _).1 cr, fun _ => rfl, fun x h => m (g.unr x h),
      fun v => (congrArg mx (ch v)).trans (mx_one_add_sum_smul_pow _), η0, fun _ => rfl, fun v x => (m (g.frame v x)).trans (by rw [Units.val_mul, underlyingMatrix_mul, ec]),
      fun v h => (m (g.j_link v h)).trans (by rw [Units.val_mul, underlyingMatrix_mul, a])⟩,
    ?_, rfl, rfl, fun g => erQ g ▸ (near _ _).1 (qr g).2, fun v => ejQ v ▸ (near _ _).1 (qj v).2⟩
  show Pl.mk (Sol.mk ..) .. = ⟨⟨X.toLoc, X.x, X.η, X.j⟩, X.l, X.r⟩
  rw [Pl.mk.injEq, Sol.mk.injEq]
  refine ⟨⟨T.eL, funext fun g => ?_, funext fη, funext fun v => El.ext ?_ ?_⟩, T.el, funext fr⟩
  · rw [T.x.pl.x]; exact El.ext (fr g) (funext fun _ => f.map_zero)
  · rw [← ejX, ← (qj v).1, eU, eF]; rfl
  · rw [T.x.pl.j_e]; exact funext fun _ => f.map_zero

end ArtinAllFields.EF.LocalAtP.Smo
