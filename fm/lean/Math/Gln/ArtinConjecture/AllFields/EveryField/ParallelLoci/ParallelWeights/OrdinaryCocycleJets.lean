import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.MatrixDeformations
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.CocycleLowerBound
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.Places
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP LocalAtP.Lo Module
open scoped Classical Matrix
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} (A : D.Cls) (O Λ : Type) {κ : Type} [CommRing O] [PComplete p O] [CommRing Λ] [IsCNL Λ] [Field κ] [CharZero κ]
  [IsAlgClosed κ] [Algebra Λ κ] [Algebra O κ] (S : D.K.Lev) (b : ℕ) (P : Pl D Empty n κ)

structure Generic : Prop where
  u : Unit' P.t P.l
  pm : (p : Λ) ∈ nonunits Λ
  lev : D.IsLevel A.set S
  sol : IsPlainSolution 0 D.F Λ S P
  cond : (RankInduction₂.blk D b).ideal O P.toLoc = ⊥
  unr : ∀ g ∈ inertiaOff D.F.toSubgroup S.set, g.1 ∈ D.E.E → P.r g = 1
  uj : ∀ v, IsScaledMulUnit 0 P.t P.l (P.j v).y
  spans : Submodule.span κ (.range fun g : D.Γ => P.r g) = ⊤
  sep : ∀ v : D.K.Prime, v.place ∈ A.set → (toMat P.t (P.r (frob v))).charpoly.Separable
  dist : ∀ (v : BaseWildPrime D) i k, k < i → ∃ g, (P.c v.1 g).y i i ≠ (P.c v.1 g).y k k

def toF : D.K.G →* D.F.toSubgroup := Subgroup.inclusion D.K_le_F
theorem continuous_toF : Continuous (toF (D := D)) := continuous_subtype_val.subtype_mk _

variable {Λ} in
theorem cont_mat {T : Type} [TopologicalSpace T] (y : T → Mat n κ) (a : ∀ i k, IsCont Λ (y · i k)) : IsCont Λ y :=
  IsCont.pi (X := Fin (n + 1) → κ) (h := y) fun i => .pi (a i)

namespace Generic
variable {A O Λ S b P} (G : Generic A O Λ S b P)
include G

theorem ur (g) : IsScaledMulUnit 0 P.t P.l (P.r g) := G.sol.unit_r isAssociativeExponents_zero g
theorem r_mul_eq_dmul (g h : D.K.G) : P.r ↑(g * h) = scaledMul 0 P.t P.l (P.r g) (P.r h) :=
  (G.sol.mul _ (D.K_le_F g.2) _ (D.K_le_F h.2)).trans (congrArg _ (star_of_mem (D.K.le g.2)))
theorem atv (v) : Lo.At (RankInduction₂.blk D b) v O Λ fun g => (P.c v g).y := (of_isPlLoc G.sol.toIsPlainLocalData G.cond).1.loc v
theorem upper (v : BaseWildPrime D) (g) : (P.c v.1 g).y.BlockTriangular id := mem_up.1 (v.isUp ▸ (G.atv v).tri g)

def π : Representation κ D.F.toSubgroup (Mat n κ) where
  toFun g := G.u.ad (P.r g) * G.u.sg D g
  map_one' := LinearMap.ext fun x => by simp [G.sol.junk 1, Unit'.sg]
  map_mul' g h := LinearMap.ext fun x => by simp [G.sol.mul _ g.2 _ h.2, Unit'.twistedAction_mul₅, Unit'.ad_mul, G.u.sg_ad_eq_ad_star_sg D _ (G.ur _)]
def ρ : D.K.G →* Mat n κ := ⟨⟨fun g => G.u.μ (P.r g), by simp [G.sol.junk 1]⟩, fun g h => by simp only [G.r_mul_eq_dmul, Unit'.μ_mul]⟩
theorem π_E {g : D.F.toSubgroup} (e : g.1 ∈ D.E.E) (x) : G.π g x = G.u.ad (P.r g) x := by simp [π, Unit'.sg, e]
theorem π_K (g x) : G.π (toF g) x = G.u.ad (P.r g) x := G.π_E (D.K.le g.2) x
theorem π_ρ (g x) : G.π (toF g) x * G.ρ g = G.ρ g * x := by rw [π_K]; exact G.u.ad_μ (G.ur _) x
theorem span_ρ : Submodule.span κ (G.ρ '' {g | eps p g = 1}) = ⊤ := by
  rw [eq_top_iff, ← G.u.μ.range, ← Submodule.map_top, ← G.spans, Submodule.map_span]
  exact Submodule.span_mono (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨⟨g, D.Γ_le_K g.2⟩, g.2.2, rfl⟩)

theorem cont_μ : IsCont Λ fun g : D.F.toSubgroup => G.u.μ (P.r g) :=
  (cont_mat (fun g : D.F.toSubgroup => P.r g) G.sol.cont).map (G.u.μ.toLinearMap.restrictScalars Λ)

theorem cont (x) : IsCont Λ (G.π · x) := by
  have c : IsCont Λ fun g : D.F.toSubgroup => if g.1 ∈ D.E.E then (1 : Λ) else 0 :=
    (IsCont.of_isLocallyConstant (LocallyConstant.charFn Λ D.E.E.isClopen).2).comp continuous_subtype_val
  let σ : D.F.toSubgroup := ⟨_, D.c_mem⟩
  have k (x) := c.smul ((G.cont_μ.mul (.const x)).mul (G.cont_μ.comp continuous_inv))
  have v {g : D.F.toSubgroup} (e : g.1 ∈ D.E.E) (x) : G.u.μ (P.r g) * x * G.u.μ (P.r ↑g⁻¹) = G.π g x := by
    rw [G.π_E e, Unit'.ad_eq, Matrix.inv_eq_right_inv]
    simpa [G.sol.junk 1, star_of_mem e] using congrArg G.u.μ (G.sol.mul _ g.2 _ g⁻¹.2).symm
  refine ((k x).add ((k (G.π σ⁻¹ x)).comp (continuous_mul_const σ))).congr fun g => ?_
  have m : (g * σ).1 ∈ D.E.E ↔ g.1 ∉ D.E.E := (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).trans (iff_false_right fun h => D.c_notMem ⟨D.c_mem, h⟩)
  by_cases e : g.1 ∈ D.E.E
  · rw [if_pos e, if_neg (m.not_left.2 e), v e]; simp
  · rw [if_neg e, if_pos (m.2 e), v (m.2 e)]; simp

abbrev Z := contCocycles Λ G.π {g ∈ inertiaOff D.F.toSubgroup S.set | G.π g = 1}
def z (h : D.F.toSubgroup → Mat n κ) (v : WildPrime D.K) (x : Mat n κ) (g : Dec v.1) : Mat n κ := (G.u.adE (G.uj v)).symm (h (toF g.1) - (G.π (toF g.1) x - x))
theorem ad_z (h v x g) : G.u.ad (P.j v).y (G.z h v x g) = h (toF g.1) - (G.π (toF g.1) x - x) := (G.u.adE (G.uj v)).apply_symm_apply _
theorem π_j (v : WildPrime D.K) (g : Dec v.1) (x) : G.π (toF g.1) (G.u.ad (P.j v).y x) = G.u.ad (P.j v).y (G.u.ad (P.c v g).y x) := by
  rw [π_K, ← Unit'.ad_mul, ← Unit'.ad_mul]; exact congrArg (G.u.ad · x) (G.sol.frame v g)

def Ord (h : D.F.toSubgroup → Mat n κ) (v : WildPrime D.K) (x : Mat n κ) : Prop :=
  (∀ g, (G.z h v x g).BlockTriangular id) ∧ ∀ a (i : Fin (n + 1)), (RankInduction₂.blk D b).wt v i ≠ none → G.z h v x (inertiaGenerator v a) i i = 0

variable {h : D.F.toSubgroup → Mat n κ}
theorem cocycle_eq_zero_of_mem_inertiaOff (hh : h ∈ G.Z) (g) (m : g ∈ inertiaOff D.K.G S.set) : h (toF g) = 0 :=
  hh.unr _ ⟨m, LinearMap.ext fun x => by simp [π_K, G.sol.unr g m]⟩

section
variable {R : Type} [CommRing R] [Algebra κ R] [Algebra Λ R] [IsScalarTower Λ κ R] [Algebra O R] [IsScalarTower O κ R] {e : R} (sq : e * e = 0)

theorem cont_jet {T : Type} [TopologicalSpace T] {y x : T → Mat n κ} (a : ∀ i k, IsCont Λ (y · i k)) (c : IsCont Λ x) (i k) : IsCont Λ fun g => G.u.jet e (y g) (x g) i k :=
  have d := (c.mul ((cont_mat y a).map (G.u.μ.toLinearMap.restrictScalars Λ))).map (G.u.μ.symm.toLinearMap.restrictScalars Λ)
  ((a i k).map (IsScalarTower.toAlgHom Λ κ R).toLinearMap).add ((IsCont.const e).mul ((d.map (Matrix.entryLinearMap Λ κ i k)).map (IsScalarTower.toAlgHom Λ κ R).toLinearMap))

include sq
theorem at_jet (hh : h ∈ G.Z) (v : BaseWildPrime D) {x} (o : G.Ord h v x) : Lo.At (RankInduction₂.blk D b) v.1 O Λ fun g => G.u.jet e (P.c v.1 g).y (G.z h v x g) := by
  have cz : IsCont Λ (G.z h v x) := ((hh.cont.sub ((G.cont x).sub (.const x))).comp (continuous_toF.comp continuous_subtype_val)).map
    ((G.u.adE (G.uj v)).symm.toLinearMap.restrictScalars Λ)
  have mul (a c) : G.z h v x (a * c) = G.z h v x a + G.u.ad (P.c v.1 a).y (G.z h v x c) := (G.u.adE (G.uj v)).injective (by
    change G.u.ad _ _ = G.u.ad _ _
    simp only [map_add, ← G.π_j, G.ad_z, Subgroup.coe_mul, map_mul, hh.mul, map_sub, End.mul_apply]; abel)
  obtain ⟨t, w⟩ := o
  generalize G.z h v x = z at *
  have y := G.atv v
  have add (i a c) : z (a * c) i i = z a i i + z c i i := by
    rw [mul, Unit'.ad_eq, G.u.μ_up (G.upper v a), Matrix.inv_eq_right_inv ((y.mul a a⁻¹).symm.trans (by rw [mul_inv_cancel, y.one])), Matrix.add_apply,
      diag_mul ((G.upper v _).mul (t _)) (G.upper v _), diag_mul (G.upper v _) (t _), mul_right_comm, ← y.diag, mul_inv_cancel, y.one]; simp
  have ci (i) : IsCont Λ (z · i i) := cz.map (Matrix.entryLinearMap Λ κ i i)
  have tors (i) := add_tors G.pm (ci i) (add i)
  have tr (g) : (G.u.jet e (P.c v.1 g).y (z g)).BlockTriangular id := fun i k l => by
    simp [G.u.jet_up e (G.upper v g) (t g), G.upper v g l, (t g).mul (G.upper v g) l]
  have dg {g i} (k : z g i i = 0) : G.u.jet e (P.c v.1 g).y (z g) i i = algebraMap κ R ((P.c v.1 g).y i i) := by
    simp [G.u.jet_up e (G.upper v g) (t g), diag_mul (t g) (G.upper v g), k]
  refine ⟨fun g => v.isUp ▸ mem_up.2 fun i k l => ?_, ?_, fun a c => ?_, G.cont_jet y.cont cz, fun g i m => ?_, fun g i k s m => ?_, by simp [RankInduction₂.blk, Across], nofun, nofun⟩
  · exact tr g l
  · rw [y.one, show z 1 = 0 by simpa [y.one] using mul 1 1, Unit'.jet_one]
  · rw [mul, y.map_mul_eq_omul P.t, ← dmul_zero_exp_eq_omul (l := P.l), ← G.u.jet_mul sq (G.sol.unit_c ..), dmul_zero_exp_eq_omul, triangularAlgebraMul_eq_mul_of_triangular _ (mem_up.2 (tr a)) (mem_up.2 (tr c))]
  · rw [dg (tors i g m), y.tors g i m, map_one]
  · rw [dg ((inertiaGenerator_spec₂ v.1).2 (MonoidHom.mk' (fun g => Multiplicative.ofAdd (z g i i)) (add i)).ker (ci i).isClosed_zero (tors i) (fun a => w a i (by simp [s])) g m),
      y.wt g i k s m, epow, epow, ← IsScalarTower.algebraMap_apply]

theorem exists_sol (f : R →ₐ[κ] κ) (lf : IsLocalHom f.toRingHom) (hh : h ∈ G.Z) (hc : h ⟨_, D.c_mem⟩ = 0) (o : ∀ v : BaseWildPrime D, ∃ x, G.Ord h v x) :
    ∃ Q : Pl D Empty n R, IsPlainSolution 0 D.F Λ S Q ∧ (RankInduction₂.blk D b).ideal O Q.toLoc = ⊥ ∧ Q.map f = P ∧
      ∀ g, (Q.mat g).trace = algebraMap κ R (G.ρ g).trace + e * algebraMap κ R (h (toF g) * G.ρ g).trace := by
  choose! x o using fun v (e : base D v = v) => o ⟨v, e⟩
  have fe : f e = 0 := by simpa using congrArg f sq
  have fj (y x) : (G.u.jet e y x).map f = y := by ext; simp [Unit'.jet, fe]
  have fa {X : Type} (t : X → κ) : f ∘ algebraMap κ R ∘ t = t := funext fun _ => f.commutes _
  let t := algebraMap κ R ∘ P.t
  let l := algebraMap κ R ∘ P.l
  obtain ⟨r, hr, junk⟩ : ∃ r : 𝔾 p → Mat n R, (∀ g m, r g = G.u.jet e (P.r g) (h ⟨g, m⟩)) ∧ ∀ g ∉ D.F.toSubgroup, r g = 1 :=
    ⟨fun g => if m : g ∈ D.F.toSubgroup then G.u.jet e (P.r g) (h ⟨g, m⟩) else 1, fun _ m => dif_pos m, fun _ m => dif_neg m⟩
  have rK (g : D.K.G) : r g = G.u.jet e (P.r g) (h (toF g)) := hr ..
  have fr (g) : (r g).map f = P.r g := by
    by_cases m : g ∈ D.F.toSubgroup
    · rw [hr g m, fj]
    · simp [junk g m, G.sol.junk g (.inl m)]
  have mul (a) (m : a ∈ D.F.toSubgroup) (c) (k : c ∈ D.F.toSubgroup) : r (a * c) = scaledMul 0 t l (r a) (LocalAtP.star D 0 t l a (r c)) := by
    rw [hr a m, hr c k, hr _ (mul_mem m k), G.u.jet_star sq (G.ur _), G.u.jet_mul sq (G.ur _)]
    exact congrArg₂ _ (G.sol.mul a m c k) (hh.mul ⟨a, m⟩ ⟨c, k⟩)
  have mulK (a : D.K.G) (c k) := (mul a (D.K_le_F a.2) c k).trans (congrArg _ (star_of_mem (D.K.le a.2)))
  have unr (g) (m : g ∈ inertiaOff D.K.G S.set) : r g = 1 := by rw [rK, G.sol.unr g m, G.cocycle_eq_zero_of_mem_inertiaOff hh g m, Unit'.jet_one]
  have ch (v : TamePrime D.K) : ∃ η : Fin (n + 1) → R, r (tau v.1) = 1 + ∑ i, η i • (scaledMul 0 t l (r (frob v.1) - 1))^[i] 1 ∧ (v.1 ∉ S.primes → η = 0) ∧ f ∘ η = P.η v := by
    by_cases m : v.1 ∈ S.primes
    swap; · exact ⟨0, by simpa using unr _ ⟨_, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩, fun _ => rfl, by ext; simp [G.sol.η_zero v m]⟩
    have a := (G.lev.mem _ (S.mem_primes.1 m)).resolve_left v.2
    have fm (g) : f.toRingHom.mapMatrix (toMat t (r g)) = toMat P.t (P.r g) := (map_toMat ..).trans (congrArg₂ _ (fa _) (fr g))
    have c : Commute ((G.u.up R).μ (r (tau v.1))) ((G.u.up R).μ (r (frob v.1))) := by
      rw [commute_iff_eq, ← Unit'.μ_mul, ← Unit'.μ_mul, ← mulK _ _ (D.K_le_F (frob v.1).2), ← mulK _ _ (D.K_le_F (tau v.1).2),
        ((A.isDeep a D.K.G).commute ⟨tau_mem v.2, (tau v.1).2⟩ ⟨frob_mem v.1, (frob v.1).2⟩ (g := (tau v.1).1) (x := (frob v.1).1)).eq]
    obtain ⟨η, k⟩ := exists_chart f.toRingHom (fun a => ⟨_, f.commutes a⟩) (M := toMat t (r (frob v.1))) (fm _ ▸ G.sep _ a) (c.sub_left (.one_left _))
    rw [sub_eq_iff_eq_add'] at k
    refine ⟨η, (G.u.up R).μ.injective (k.trans (toMat_chart ..).symm), absurd m, funext (Fintype.linearIndependent_iffₛ.1 (pow_indep (G.sep _ a)) _ _ (add_left_cancel (a := 1) ?_))⟩
    have sm (a : R) (y : Mat n R) : f.toRingHom.mapMatrix (a • y) = f a • f.toRingHom.mapMatrix y := by ext; simp
    rw [← toMat_chart P.t P.l (P.η v), ← G.sol.chart, ← fm (tau v.1), ← (G.u.up R).μ_eq, k]
    simp only [map_add, map_one, map_sum, sm, map_pow, map_sub, fm, Function.comp]
  choose η chart η0 fη using ch
  let y : TriangularComponentFamily D n R := fun v g => G.u.jet e (P.c v g).y (if base D v = v then G.z h v (x v) g else 0)
  have fl : Lo.Flag (RankInduction₂.blk D b) O Λ t y := ⟨nofun, nofun, fun v => by
    by_cases m : base D v = v
    · simpa only [y, if_pos m] using G.at_jet sq hh ⟨v, m⟩ (o v m)
    have k (y) : G.u.jet e y 0 = y.map (algebraMap κ R) := by simp [Unit'.jet]
    have a := G.atv v
    simp only [y, if_neg m]
    exact ⟨fun g i j o => by simp [k, a.tri g i j o], by simp [a.one], by simp [k, a.mul], G.cont_jet a.cont (.const 0), fun g i m => by simp [k, a.tors g i m],
      fun g i j s m => by simp [k, a.wt g i j s m, epow, ← IsScalarTower.algebraMap_apply], by simp [RankInduction₂.blk, Across], nofun, nofun⟩⟩
  have loc : (parLoc (Lo.flag t y)).map f = P.toLoc := by
    obtain ⟨-, a, c⟩ := of_isPlLoc G.sol.toIsPlainLocalData G.cond
    rw [parLoc_map _ (map_zero f), flag_map _ (map_zero f), fa, show (fun v g => (y v g).map f) = ys P.toLoc from funext₂ fun _ _ => fj .., c, parLoc, a, c]
  let j (v) := G.u.jet e (P.j v).y (-x v)
  have uj (v) : IsScaledMulUnit 0 t l (j v) := G.u.jet_unit sq (G.uj v)
  have one : r 1 = 1 := (rK 1).trans (by simp [G.sol.junk 1, show h 1 = 0 by simpa using hh.mul 1 1])
  refine ⟨⟨⟨Lo.flag t (Lo.par y), fun g => ⟨r g, 0⟩, η, fun v => ⟨scaledMul 0 t l (r (carry D v)) (LocalAtP.star D 0 t l (carry D v) (j (base D v))), 0⟩⟩, l, r⟩,
    ⟨(fl.parallel par_blk).isPlLoc par_par, ?_, mul, fun i k => (G.cont_jet (e := e) G.sol.cont hh.cont i k).congr fun g => (congrFun₂ (hr g g.2) i k).symm, fun _ => rfl,
      unr, chart, η0, fun _ => rfl, fun v g => ?_, fun v _ => ?_⟩, (fl.parallel par_blk).ideal,
    Pl.ext ?_ ?_ (fa _) ?_ (funext fun g => ?_) (funext fη) (funext fun v => El.ext ?_ ?_) (fa _) (funext fr),
    fun g => (congrArg (fun y => (toMat t y).trace) (rK g)).trans (G.u.jet_trace e)⟩
  · rintro g (m | rfl | rfl)
    exacts [junk g m, one, (hr _ D.c_mem).trans ((congrArg₂ _ (G.sol.junk _ (by simp)) hc).trans (G.u.jet_one e))]
  · have k (g : Dec (base D v).1) : scaledMul 0 t l (j (base D v)) (y _ g) = scaledMul 0 t l (r g.1) (j (base D v)) := by
      rw [rK, G.u.jet_mul sq (G.uj _), G.u.jet_mul sq (G.ur _), if_pos (base_base v), G.ad_z, π_K, map_neg]
      exact congrArg₂ _ (G.sol.frame _ g).symm (by abel)
    change scaledMul 0 t l (r g.1) (scaledMul 0 t l _ _) = scaledMul 0 t l (scaledMul 0 t l _ _) (Lo.par y v g)
    rw [← fl.star_eq (l := l), isAssociativeExponents_zero.assoc, ← isAssociativeExponents_zero.star_mul (uj _) (G.u.jet_unit sq (G.sol.unit_c ..)), k,
      isAssociativeExponents_zero.star_mul (rK _ ▸ G.u.jet_unit sq (G.ur _) : IsScaledMulUnit 0 t l (r (pull v g).1)) (uj _), ← isAssociativeExponents_zero.assoc, ← isAssociativeExponents_zero.assoc,
      ← mulK _ _ (Lo.carry_spec v).1, ← mul _ (Lo.carry_spec v).1 _ (D.K_le_F (pull v g).1.2), pull_iff.1 rfl]
  · simp only [show carry D (base D v) = 1 from if_pos (base_base v), base_base, one, isAssociativeExponents_zero.one_mul, star_of_mem (one_mem _)]; rfl
  · exact congrArg (·.w) loc
  · exact congrArg (·.δ) loc
  · exact congrArg (·.c) loc
  · rw [G.sol.x]; exact El.ext (fr g) (funext fun _ => map_zero f)
  · refine (map_scaledMul (f := f.toRingHom) ..).trans (.trans ?_ (G.sol.j_link v (Lo.carry_spec v).1).symm)
    rw [isAssociativeExponents_zero.map_star (u := uj _)]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, t, l, fa, fr, j, fj]
  · rw [G.sol.j_e]; exact funext fun _ => map_zero f

end

def tr : (D.F.toSubgroup → Mat n κ) →ₗ[κ] TamePrime D.K → κ :=
  ⟨⟨fun h v => (h (toF (frob v.1)) * G.ρ (frob v.1)).trace, fun _ _ => by ext; simp [add_mul]⟩, fun _ _ => by ext; simp⟩

theorem cobd_mem (x) : cobd G.π x ∈ G.Z := IsContCocycle.cobd (G.cont x) fun g m => by simp [m.2]

theorem of_tr (hh : h ∈ G.Z) (z : G.tr h = 0) : ∃ x, cobd G.π x = h := by
  let d (g) := h (toF g) * G.ρ g
  have m (a c) : d (a * c) = d a * G.ρ c + G.ρ a * d c := by simp only [d, map_mul, hh.mul, add_mul, ← mul_assoc, π_ρ]
  have hK : IsContCocycle Λ (G.π.comp toF) (inertiaOff D.K.G S.set) fun g => h (toF g) := ⟨fun a c => hh.mul (toF a) (toF c), hh.cont.comp continuous_toF, G.cocycle_eq_zero_of_mem_inertiaOff hh⟩
  have r : MatRep.IsRep Λ G.ρ S.set := ⟨G.pm, fun i k => (G.cont_μ.comp continuous_toF).map (Matrix.entryLinearMap Λ κ i k), fun g m => by simp [ρ, G.sol.unr g m]⟩
  obtain ⟨x, e⟩ := exists_inner G.ρ (top_unique (G.span_ρ.ge.trans (Submodule.span_mono (Set.image_subset_range ..)))) d m fun g => by
    obtain ⟨v, a, k, i, hk, hi, e⟩ := exists_frob_conj S g
    have c (a c) : (d (a * c)).trace = (d (c * a)).trace := by rw [m, m, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (d a), Matrix.trace_mul_comm (d c)]; exact add_comm _ _
    have : (d (frob v.1)).trace = 0 := congrFun z v
    rw [e, c, inv_mul_cancel_left, m, m] at this
    simpa [d, hK.unr i hi, r.unr i hi, hK.ramKer S.isLevel.stable hk, r.ramKer S.isLevel.stable hk] using this
  have mul := (sub_mem hh (G.cobd_mem x)).mul
  have zero (g) : (h - cobd G.π x) (toF g) = 0 := ((Group.isUnit g).map G.ρ).mul_left_eq_zero.1 (by simpa [sub_mul, π_ρ, sub_eq_zero] using e g)
  suffices ∃ y, cobd G.π y = h - cobd G.π x from this.elim fun y e => ⟨y + x, by rw [map_add, e, sub_add_cancel]⟩
  generalize h - cobd G.π x = c at mul zero
  let Q := D.F.toSubgroup ⧸ D.K.G.subgroupOf D.F.toSubgroup
  have := Fintype.ofFinite Q
  have k (g : D.F.toSubgroup) (q : Q) : c (g • q).out = c g + G.π g (c q.out) := by
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (D.K.G.subgroupOf D.F.toSubgroup) (g * q.out)
    rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, e, mul, show c a = 0 from zero ⟨_, a.2⟩, map_zero, add_zero, mul]
  refine ⟨(Fintype.card Q : κ)⁻¹ • -∑ q : Q, c q.out, ?_⟩
  rw [map_smul, inv_smul_eq_iff₀ (by simp)]
  funext g
  have := (MulAction.bijective g).sum_comp fun q : Q => c q.out
  simp only [k, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, cobd_apply, map_neg, map_sum, Pi.smul_apply] at this
  rw [cobd_apply, map_neg, map_sum, ← this, Pi.smul_apply]; module

theorem fix_le (g : D.F.toSubgroup) (e : g.1 ∉ D.E.E) (sq : g.1 * g.1 = 1) : finrank κ (LinearMap.ker (G.π g - 1)) + (n + 1) ≤ finrank κ (tri n κ true) := by
  have s : (P.r g)ᵀ = P.r g := by
    have := congrArg (scaledMul 0 P.t P.l · (P.r g)ᵀ) (G.sol.mul g g.2 g g.2)
    simpa only [sq, G.sol.junk 1 (by simp), isAssociativeExponents_zero.one_mul, isAssociativeExponents_zero.assoc, isAssociativeExponents_zero.comm (isAssociativeExponents_zero.mul_star e (G.ur g)), isAssociativeExponents_zero.mul_one] using this
  obtain ⟨f, inj, anti⟩ : ∃ f : LinearMap.ker (G.π g - 1) →ₗ[κ] Mat n κ, Function.Injective f ∧ ∀ x, -(f x)ᵀ = f x := by
    refine ⟨G.u.μ.symm.toLinearMap ∘ₗ LinearMap.mulRight κ (G.u.μ (P.r g)) ∘ₗ Submodule.subtype _, G.u.μ.symm.injective.comp
      (((Matrix.isUnit_iff_isUnit_det _).2 (G.u.det (G.ur g))).mul_left_injective.comp Subtype.val_injective), fun x => G.u.μ.injective ?_⟩
    have : G.u.ad (P.r g) (G.u.sg D g x) = x := sub_eq_zero.1 x.2
    rw [map_neg, ← Unit'.τ_μ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    simpa [Unit'.τ_mul, s, Unit'.sg, e, G.u.ad_μ (G.ur g)] using congrArg (· * G.u.μ (P.r g)) this
  let F : Mat n κ →ₗ[κ] tri n κ true := ⟨⟨fun x => ⟨.of fun i k => if k < i then 0 else x i k, mem_up.2 fun _ _ l => if_pos l⟩,
    fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩
  refine le_trans (by simp) (LinearMap.finrank_le_finrank_of_injective (f := F ∘ₗ f.coprod (Matrix.diagonalLinearMap _ κ κ)) ((injective_iff_map_eq_zero _).2 fun ⟨x, d⟩ z => ?_))
  have k (i k) : (if k < i then 0 else f x i k + if i = k then d i else 0) = 0 := congrArg (·.1 i k) z
  have : f x = 0 := by
    ext i j
    have a : -f x j i = f x i j := congrFun₂ (anti x) i j
    rcases lt_trichotomy i j with l | rfl | l
    · simpa [l.ne, l.not_gt] using k i j
    · exact CharZero.neg_eq_self_iff.1 a
    · simpa [← a, l.ne, l.not_gt] using k j i
  exact Prod.ext ((map_eq_zero_iff f inj).1 this) (funext fun i => by simpa [this] using k i i)

theorem exists_ord (ψ : ℤ_[p] →+* Λ) {m} {w : Fin m → TamePrime D.K} (hw : Reps S w) : ∃ W ≤ G.Z, FiniteDimensional κ W ∧
    finrank κ (Mat n κ) + (∑ v : BaseWildPrime D, v.1.1.place.locDeg D.K.G + m) * (n + 1) ≤ finrank κ W ∧ ∀ h ∈ W, ∀ v : BaseWildPrime D, ∃ x, ∀ g, G.z h v x g ∈ tri n κ true := by
  have all (v : BaseWildPrime D) (Φ : D.F.toSubgroup → Prop) : (∀ g : Tate.Loc D.F.toSubgroup v.1.1.place, Φ (Tate.toK g)) ↔ ∀ g : Dec v.1.1, Φ (toF g.1) :=
    ⟨fun h g => h ⟨g.1.1, g.2, D.K_le_F g.1.2⟩, fun h g => h ⟨⟨g.1, (D.split v.1.2 g.2).2⟩, g.2.1⟩⟩
  let B (v : BaseWildPrime D) := (tri n κ true).map (G.u.adE (G.uj v.1)).toLinearMap
  have mem (v : BaseWildPrime D) (x) : G.u.ad (P.j v.1).y x ∈ B v ↔ x.BlockTriangular id := (G.u.adE (G.uj v.1)).injective.mem_set_image.trans mem_up
  have un (g : D.F.toSubgroup) (m : g ∈ inertiaOff D.F.toSubgroup S.set) (e : Subtype.val g ∈ D.E.E) : G.π g = 1 := LinearMap.ext fun x => by simp [G.π_E e, G.unr g m e]
  have inv (g x) : G.π (toF g)⁻¹ x = G.ρ g⁻¹ * x * G.ρ g := by rw [← π_ρ, mul_assoc, ← map_mul]; simp
  refine (exists_selmer_subspace (K := D.F) (π := G.π) ψ D.E.E (by have := D.B.seven_le; omega) (fun g => by simpa [mul_assoc] using D.real g⁻¹) (Setting.Cls.Level.isLevel (A := A) ⟨S, G.lev⟩) hw
    (fun j => (w j).2) G.pm G.cont (fun g m => ⟨un _ (m.imp fun _ h => ⟨h.1, mul_mem h.2 h.2⟩) (Subgroup.mul_self_mem_of_index_two D.E.index_eq _), un g m⟩) B (N := n + 1)
    (fun v => Nat.mul_le_mul_left _ ((G.u.adE (G.uj v.1)).finrank_map_eq (tri n κ true)).ge) (fun v => (all v fun g => ∀ x ∈ B v, G.π g x ∈ B v).2 ?_) (fun v x k => ?_)
    (fun g => G.fix_le _ (by simpa [mul_assoc] using D.E.complex g⁻¹) (by simp [mul_assoc]; simp [← mul_assoc (complexConjugation p), complexConjugation_sq₂])) (fun l k => ?_) fun j => ?_).imp
    fun W ⟨le, fd, dim, k⟩ => ⟨le, fd, by simpa only [pDeg_wild, Fintype.card_fin] using dim, fun h m v => (k h m v).imp fun x k g =>
      (Submodule.mem_map_equiv _).1 ((all v fun g => h g - (G.π g x - x) ∈ B v).1 k g)⟩
  · rintro g _ ⟨x, t, rfl⟩
    change G.π _ (G.u.ad _ x) ∈ _
    rw [π_j, mem, Unit'.ad_eq, G.u.μ_up (G.upper v g), Matrix.inv_eq_right_inv (((G.atv v).mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, (G.atv v).one]))]
    exact ((G.upper v _).mul (mem_up.1 t)).mul (G.upper v _)
  · obtain ⟨x, rfl⟩ : ∃ y, G.u.ad (P.j v.1).y y = x := (G.u.adE (G.uj v.1)).surjective x
    refine (mem ..).2 (blockTriangular_of_commutator _ (G.upper v) (G.dist v) fun g => ?_)
    have := (all v fun g => G.π g (G.u.ad (P.j v.1).y x) - G.u.ad (P.j v.1).y x ∈ B v).1 k g
    rw [π_j, ← map_sub, mem] at this
    have e := G.u.ad_μ (G.sol.unit_c v.1 g) x
    rw [G.u.μ_up (G.upper v g)] at e
    rw [← e, ← sub_mul]; exact this.mul (G.upper v g)
  · replace k (g x) : epsChar _ Λ κ (toF g) * l (x * G.ρ g) = l (G.ρ g * x) := by
      rw [← k (toF g) (G.ρ g * x), inv, ← mul_assoc (G.ρ _), ← map_mul G.ρ]; simp
    have c (x) : l ∘ₗ LinearMap.mulLeft κ x = l ∘ₗ LinearMap.mulRight κ x := LinearMap.ext_on G.span_ρ (by
      rintro _ ⟨g, e, rfl⟩; simpa [epsChar_eq_one (g := toF g) e] using k g x)
    obtain ⟨g, -, e⟩ := D.exists_witness D.E.v_mem
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ : G.ρ g ∣ y := ((Group.isUnit g).map G.ρ).dvd
    have := k g x
    rw [epsChar_eq G.pm ψ, show (toF g).1 = g.1 from rfl, e, show l (x * G.ρ g) = l (G.ρ g * x) from LinearMap.congr_fun (c x) _] at this
    simpa [add_mul, NeZero.ne p] using this
  · have a : (w j).1.place ∈ A.set := (G.lev.mem _ (hw.mem (.inr j))).resolve_left (w j).2
    let T := (LinearMap.mul κ (Mat n κ)).compr₂ (Matrix.traceLinearMap _ κ κ)
    have li := (pow_indep (M := G.ρ (frob (w j).1)) (G.sep _ a)).map' T (LinearMap.ker_eq_bot.2 fun _ _ e => Matrix.ext_iff_trace_mul_right.2 (LinearMap.congr_fun e))
    refine ⟨_, (Fintype.card_fin _).ge.trans (finrank_span_eq_card li).ge, fun l m g d x => ?_⟩
    rw [epsChar_eq_one (A.split _ a d).2, Units.val_one, one_mul]
    obtain ⟨g, rfl⟩ : ∃ a, toF a = g := ⟨⟨g, D.Γ_le_K (A.split _ a d)⟩, rfl⟩
    refine LinearMap.eqOn_span (f := LinearMap.applyₗ _) (g := LinearMap.applyₗ x) (Set.forall_mem_range.2 fun i => ?_) m
    have c : Commute g (frob (w j).1) := Subtype.ext ((A.isDeep a D.K.G).commute ⟨d, g.2⟩ ⟨frob_mem _, (frob _).2⟩)
    change (_ ^ _ * G.π _ x).trace = (_ ^ _ * x).trace
    rw [inv, ← mul_assoc, Matrix.trace_mul_cycle, (((c.map G.ρ).sub_right (.one_right _)).pow_right _).eq, mul_assoc, ← mul_assoc (G.ρ g), ← map_mul]; simp

theorem exists_traces (ψ : ℤ_[p] →+* Λ) {m} {w : Fin m → TamePrime D.K} (hw : Reps S w) : ∃ U : Submodule κ (TamePrime D.K → κ), Fintype.card (Var D n b m) ≤ finrank κ U ∧
    ∀ u ∈ U, ∃ h ∈ G.Z, h ⟨_, D.c_mem⟩ = 0 ∧ (∀ v : BaseWildPrime D, ∃ x, G.Ord h v x) ∧ G.tr h = u := by
  obtain ⟨W, le, fd, dim, k⟩ := G.exists_ord ψ hw
  have lin (v : BaseWildPrime D) : ∃ z : Dec v.1.1 → W →ₗ[κ] Mat n κ, (∀ h : W, ∃ x, ∀ g, G.z h v x g = z g h) ∧ ∀ g, (tri n κ true).comap (z g) = ⊤ := by
    choose x t using fun h : W => k h h.2 v
    obtain ⟨X, e⟩ : ∃ X : W →ₗ[κ] Mat n κ, ∀ i, X (finBasis κ W i) = x (finBasis κ W i) := ⟨_, (finBasis κ W).constr_basis κ _⟩
    exact ⟨fun g => (G.u.adE (G.uj v)).symm.toLinearMap ∘ₗ LinearMap.proj (toF g.1) ∘ₗ (W.subtype - cobd G.π ∘ₗ X), fun h => ⟨X h, fun _ => rfl⟩,
      fun g => (Submodule.eq_top_iff_forall_basis_mem (finBasis κ W)).2 fun i => by have := t (finBasis κ W i) g; rwa [← e] at this⟩
  choose z ez t using lin
  let Φ : W →ₗ[κ] {a : WeightVariableIndex D n // ¬ (RankInduction₂.blk D b).wt a.1.1.1 a.2 = none} → κ := .pi fun a => Matrix.entryLinearMap κ κ a.1.2 a.1.2 ∘ₗ z a.1.1.1 (inertiaGenerator _ a.1.1.2)
  let ι := W.subtype ∘ₗ (LinearMap.ker Φ).subtype
  refine ⟨LinearMap.range (G.tr ∘ₗ ι), ?_, ?_⟩
  · have h₁ := (Submodule.equivMapOfInjective ι (Subtype.val_injective.comp Subtype.val_injective) (LinearMap.ker (G.tr ∘ₗ ι))).finrank_eq.le.trans
      ((Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun h z => by exact G.of_tr (le h.1.2) z)).trans (cobd G.π).finrank_range_le)
    have h₂ := (LinearMap.range Φ).finrank_le
    have h₃ := Fintype.card_congr (Equiv.sumCompl fun a : WeightVariableIndex D n => (RankInduction₂.blk D b).wt a.1.1.1 a.2 = none)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, finrank_pi] at h₂ h₃ ⊢
    linarith [Φ.finrank_range_add_finrank_ker, (G.tr ∘ₗ ι).finrank_range_add_finrank_ker]
  rintro _ ⟨⟨h, zero⟩, rfl⟩
  obtain ⟨y, e⟩ : ∃ y, (h.1 + cobd G.π y) ⟨_, D.c_mem⟩ = 0 := by
    have sq : (⟨_, D.c_mem⟩ * ⟨_, D.c_mem⟩ : D.F.toSubgroup) = 1 := Subtype.ext (complexConjugation_sq₂ ..)
    generalize (⟨_, D.c_mem⟩ : D.F.toSubgroup) = c at *
    have := (le h.2).mul c c
    rw [sq, show h.1 1 = 0 by simpa using (le h.2).mul 1 1] at this
    exact ⟨(2⁻¹ : κ) • h.1 c, by rw [Pi.add_apply, cobd_apply, map_smul]; linear_combination (norm := module) (-2⁻¹ : κ) • this⟩
  refine ⟨_, add_mem (le h.2) (G.cobd_mem y), e, fun v => ?_, (map_add ..).trans (add_eq_left.2 (funext fun v => by simp [tr, sub_mul, π_ρ, Matrix.trace_mul_comm y]))⟩
  obtain ⟨x, k⟩ := ez v h
  replace k (g) : G.z (h.1 + cobd G.π y) v (x + y) g = z v g h := .trans (congrArg (G.u.adE (G.uj v)).symm (by rw [Pi.add_apply, cobd_apply, map_add]; abel)) (k g)
  exact ⟨x + y, fun g => k g ▸ mem_up.1 ((t v g).ge (x := h) trivial), fun a i ne => k _ ▸ congrFun zero ⟨(⟨v, a⟩, i), ne⟩⟩

end Generic
end ArtinAllFields.EF.ParallelLoci.ParallelWeights
