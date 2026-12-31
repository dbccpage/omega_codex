import Gln.GaussianModel.Cohomology.Field.Defs
noncomputable section
namespace GaussianCohomology
open Filter Topology Function GaussianFoundations.Laurent
variable {k ι L F : Type} [CommRing k] {R : ι → Type} [∀ i, OpField (R i)] [OpField L] [OpField F] (U : Ultrafilter ι)

structure IsFieldProd (π : (∀ i, R i) →+* L) : Prop where
  surjective : Surjective π
  tendsto (x) : Tendsto (‖x ·‖) U (𝓝 ‖π x‖)
  map_copy (g : GaussianFoundations.Laurent.Sym) (x) : π (fun i => g • x i) = g • π x

variable [Countable ι]

theorem isFieldProd_ultraPower : IsFieldProd U (UltraPower.mk (F := F) U) :=
  ⟨UltraPower.mk_surjective U, UltraPower.tendsto_rank U, fun _ _ => (UltraPower.smul_mk ..).symm⟩

namespace FieldProd

theorem lies_pi {S} {x : ∀ i, R i} : Lies S x ↔ ∀ i, Lies S (x i) := by
  refine ⟨fun h i => h.of fun _ e => congrFun e i, fun h => ?_⟩
  choose T l c f using h
  exact ⟨_, Set.iUnion_subset l, Set.countable_iUnion c, fun g h => funext fun i => f i g fun s m => h s (Set.mem_iUnion_of_mem i m)⟩

local instance instMulSemiringActionSymForall_gaussianModel : MulSemiringAction GaussianFoundations.Laurent.Sym (∀ i, R i) where
  smul_one g := funext fun _ => smul_one g
  smul_mul g _ _ := funext fun _ => smul_mul' g _ _

omit [Countable ι] in
theorem tendsto_limUnder (x : ∀ i, R i) : Tendsto (‖x ·‖) U (𝓝 (limUnder U (‖x ·‖))) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (U.map (‖x ·‖))
    (univ_mem' (f := U.1) fun i => ⟨norm_nonneg (x i), rank_le_one _⟩)).imp fun _ => And.right

theorem apart_apply {x y : ∀ i, R i} (h : x ⫫ y) (i) : x i ⫫ y i := h.imp fun _ h => ⟨lies_pi.1 h.1 i, lies_pi.1 h.2 i⟩

variable (R) in
def preField : PreField (∀ i, R i) where
  rank x := limUnder U (‖x ·‖)
  one := Tendsto.limUnder_eq (by simp)
  add_le x y := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) ((tendsto_limUnder U x).add (tendsto_limUnder U y)) fun _ => norm_add_le ..
  mul_le_left _ _ := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) (tendsto_limUnder U _) fun _ => rank_mul_le_left ..
  mul_le_right _ _ := le_of_tendsto_of_tendsto' (tendsto_limUnder U _) (tendsto_limUnder U _) fun _ => rank_mul_le_right ..
  add {e f} a b c d := (((tendsto_limUnder U e).add (tendsto_limUnder U f)).congr fun i =>
    (rank_add (congrFun a i) (congrFun b i) (congrFun c i) (congrFun d i)).symm).limUnder_eq
  regular x ε p := by
    choose y e using fun i => OpField.regular (x i)
    replace e : x * y * x = x := funext e
    exact ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y), (Tendsto.limUnder_eq (by simp [← mul_assoc, e])).trans_lt p⟩
  lies _ := lies_pi.2 fun _ => Nominal.lies _
  commute h := funext fun i => (apart_apply h i).commute
  tensor {e f} _ _ h := (((tendsto_limUnder U e).mul (tendsto_limUnder U f)).congr fun i => (apart_apply h i).rank_mul.symm).limUnder_eq
  exists_fraction := by
    choose x _ h using fun i => exists_idempotent (R i) (r := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨x, by simp only [h, tendsto_const_nhds.limUnder_eq]; norm_num⟩
  swaps g T x c f := by
    choose θ u l e using fun i => OpField.swaps g T (x · i) c f
    exact ⟨θ, Pi.isUnit_iff.2 u, lies_pi.2 l, fun n => funext fun i => e i n⟩

variable (R) in
def _root_.GaussianCohomology.FieldProd : Type := (preField R U).Completion

instance : OpField (FieldProd R U) := (preField R U).instOpFieldCompletion

def mk : (∀ i, R i) →+* FieldProd R U := (preField R U).of

theorem tendsto_rank (x : ∀ i, R i) : Tendsto (‖x ·‖) U (𝓝 ‖mk U x‖) := by convert tendsto_limUnder U x using 2; exact (preField R U).rank_of x

theorem mk_surjective : Surjective (mk (R := R) U) := fun w => by
  have dense : DenseRange (mk (R := R) U) := (preField R U).denseRange_of
  choose x d using fun n : ℕ => dense.exists_dist_lt w (ε := 1 / 2 ^ n) (by positivity)
  let y (n : ℕ) : ∀ i, R i := n.rec (x 0) fun n y i => if dist (y i) (x (n + 1) i) ≤ 4 / 2 / 2 ^ n then x (n + 1) i else y i
  have s (n i) : y (n + 1) i = if dist (y n i) (x (n + 1) i) ≤ 4 / 2 / 2 ^ n then x (n + 1) i else y n i := rfl
  have t (x y : ∀ i, R i) : Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (mk U x) (mk U y))) := by simpa [dist_eq_norm] using tendsto_rank U (x - y)
  have e (n) : mk U (y n) = mk U (x n) := by
    induction n with
    | zero => rfl
    | succ n e =>
      refine dist_eq_zero.1 (tendsto_nhds_unique (t ..) (tendsto_nhds_of_eventually_eq
        (((t (y n) (x (n + 1))).eventually_le_const ?_).mono fun i h => dist_eq_zero.2 ((s n i).trans (ite_eq_left h)))))
      have := d (n + 1)
      grw [← n.le_add_right 1] at this
      · rw [e]; exact ((dist_triangle_left _ _ w).trans_lt (add_lt_add (d n) this)).trans_eq (by ring)
      · norm_num
  have c (i n) : dist (y n i) (y (n + 1) i) ≤ 4 / 2 / 2 ^ n := by rw [s]; split_ifs with h; exacts [h, by simp; positivity]
  choose v l using fun i => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (c i))
  refine ⟨v, dist_le_zero.1 (ge_of_tendsto' ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 5) fun n => ?_)⟩
  have := le_of_tendsto' (t (y n) v) fun i => dist_le_of_le_geometric_two_of_tendsto (c i) (l i) n
  grw [dist_triangle_left _ _ (mk U (y n)), this, e, dist_comm, d]; exact le_of_eq (by ring)

variable (R) in
theorem isFieldProd : IsFieldProd U (mk (R := R) U) := ⟨mk_surjective U, tendsto_rank U, (preField R U).of_smul⟩

attribute [irreducible] mk FieldProd

variable [∀ i, Algebra k (R i)] [Algebra k F]

instance (priority := 90) instAlgebra : Algebra k (FieldProd R U) := ((mk U).comp (algebraMap k (∀ i, R i))).toAlgebra' fun c z =>
  (Apart.of_fixed (z := z) fun g => ((isFieldProd R U).map_copy g _).symm.trans (congrArg _ (funext fun _ => RamanujanBound.smul_algebraMap g c))).commute

instance instIsScalarTower {K : Type} [CommRing K] [Algebra k K] [∀ i, Algebra K (R i)] [∀ i, IsScalarTower k K (R i)] : IsScalarTower k K (FieldProd R U) :=
  .of_algebraMap_eq fun c => congrArg (mk U) (IsScalarTower.algebraMap_apply k K _ c)

variable (k R) in
def lim : (∀ i, R i) →ₐ[k] FieldProd R U := ⟨mk U, fun _ => rfl⟩

theorem lim_apply (x) : lim k R U x = mk U x := rfl

def emb (φ : ∀ i, F →ₒ[k] R i) : F →ₒ[k] FieldProd R U where
  toRingHom := (mk U).comp (RingHom.pi fun i => (φ i).toRingHom)
  map_smul' g x := (congrArg (mk U) (funext fun i => (φ i).map_copy g x)).trans ((isFieldProd R U).map_copy g _)
  norm_map' x := tendsto_nhds_unique (tendsto_rank U fun i => φ i x) (by simp)
  commutes' c := congrArg (mk U) (funext fun i => (φ i).commutes' c)

theorem emb_apply (φ : ∀ i, F →ₒ[k] R i) (x) : emb U φ x = lim k R U fun i => φ i x := rfl

theorem exists_ofPower (φ : ∀ i, F →ₒ[k] R i) :
    ∃ ψ : UltraPower F U →ₒ[k] FieldProd R U, ∀ x, ψ (ultraMk k F U x) = lim k R U fun i => φ i (x i) :=
  let ⟨ψ, e⟩ := OpHom.exists_extension (A := ι → F) (i := UltraPower.mk U) (UltraPower.denseRange_mk U) (fun g x => (UltraPower.smul_mk U g x).symm)
    ((mk U).comp (RingHom.pi fun i => (φ i).toRingHom.comp (Pi.evalRingHom _ i)))
    (fun g x => (congrArg (mk U) (funext fun i => (φ i).map_copy g (x i))).trans ((isFieldProd R U).map_copy g _))
    fun x => tendsto_nhds_unique (tendsto_rank U fun i => φ i (x i)) (by simpa using UltraPower.tendsto_rank U x)
  ⟨⟨ψ, fun c => (e fun _ => algebraMap k F c).trans ((emb U φ).commutes' c)⟩, e⟩

def ofPower (φ : ∀ i, F →ₒ[k] R i) : UltraPower F U →ₒ[k] FieldProd R U := (exists_ofPower U φ).choose

@[simp] theorem ofPower_mk (φ : ∀ i, F →ₒ[k] R i) (x) : ofPower U φ (ultraMk k F U x) = lim k R U fun i => φ i (x i) :=
  (exists_ofPower U φ).choose_spec x

@[simp] theorem ofPower_comp (φ : ∀ i, F →ₒ[k] R i) : (ofPower U φ).comp (toUltraPower k F U) = emb U φ :=
  Emb.ext fun x => ofPower_mk U φ fun _ => x

end FieldProd

theorem IsFieldProd.lies {U} {π : (∀ i, R i) →+* L} (h : IsFieldProd U π) {S x} (l : ∀ i, Lies S (x i)) : Lies S (π x) :=
  (FieldProd.lies_pi.2 l).of fun g e => (h.map_copy g x).symm.trans (congrArg π e)

end GaussianCohomology
