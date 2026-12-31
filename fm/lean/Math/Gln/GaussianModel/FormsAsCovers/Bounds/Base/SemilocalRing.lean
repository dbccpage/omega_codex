import Gln.GaussianModel.FormsAsCovers.Bounds.Base.Transversality
import Gln.GaussianModel.FormsAsCovers.Bounds.Base.GenericPoint
import Gln.GaussianModel.Foundations.Places.Values

noncomputable section
namespace FormsAsCovers.Bound.Base
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub FormsAsCovers.Tuples
open GaussianFoundations.Galois (SubField)

section
variable {L : Lin} [Tensor L] {k : SubField L} (F : SubField L) (E : Set (Point k)) {x : Op L}

def localRing : Subring (Op L) := opsOf F.toClass ⊓ ⨅ p ∈ E, integers p.val

variable {F E}

theorem mem_localRing : x ∈ localRing F E ↔ F x.graph ∧ ∀ p ∈ E, x ∈ integers p.val := by simp only [localRing, Subring.mem_inf, Subring.mem_iInf]; rfl

theorem const_mem (le : k ≤ F) (h : k x.graph) : x ∈ localRing F E := mem_localRing.2 ⟨le h, fun p _ => p.mem h⟩

theorem isUnit_of_mul {y : Op L} (h : IsUnit (x * y)) : IsUnit x := isUnit_of_ker <| rk_eq_zero.1 <| by
  rw [Op.rk_ker, ← Op.rk_range, top_unique ((Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 h).2).ge.trans Op.range_mul_le)]; simp

theorem inv_mem {u : (Op L)ˣ} (h : F u.1.graph) : F u⁻¹.1.graph := by rw [Op.graph_of_inverse u.mul_inv u.inv_mul]; exact F.relSymm h

variable [Complete L] (rich : k.Rich) (le : k ≤ F) (s : k.Swaps F)
include rich le

theorem hasSpectators : Hall.HasSpectators (localRing F E) := fun μ _ _ _ ι _ b => by
  have := rich_lin_of_rich rich
  obtain ⟨e, mul, sum⟩ := Rich.exists_matrix_units k.lin μ
  obtain ⟨S, c, o⟩ := exists_on_family fun i => (b i).1.graph
  obtain ⟨g, l⟩ := Hall.exists_smul_off (fun i j => Op.mapHom k.incl.toHom (e i j)) c
  let ρ : Op k.lin →+* localRing F E := ((MulSemiringAction.toRingHom _ _ g).comp (Op.mapHom k.incl.toHom)).codRestrict _ fun x =>
    const_mem le (by simpa using k.perm_mem g (by simp : k (k.incl x.graph)))
  have u := Hall.IsUnits.map ⟨mul, sum⟩ ρ
  exact ⟨_, u.mul, u.sum, fun i j a => Subtype.ext (Op.tensor ⟨S, Op.lies_iff.2 (o a), (l.apply i).apply j⟩).1⟩

include s

theorem exists_const (m : F x.graph) : ∃ q : Op L, k q.graph ∧ ∃ z ∈ localRing F E, (q - x) * z = 1 := by
  obtain ⟨q, c, t⟩ := exists_transverse rich le s m (by simp)
  have u : IsUnit (q - x) := isUnit_of_ker <| bot_unique fun v m => unit_fun_eq.2 <|
    congrFun ((t (.generic k)).le (x := Sum.elim (fun _ => v ()) fun _ => x (v ()))
      ⟨mem_graph.2 rfl, mem_graph.2 (sub_eq_zero.1 (Op.mem_ker.1 m))⟩) (.inl ())
  exact ⟨q, c, ↑u.unit⁻¹, mem_localRing.2 ⟨inv_mem ((opsOf F.toClass).sub_mem (le c) m), fun p _ => inverse_mem (p.has c) u.mul_val_inv (t p)⟩, u.mul_val_inv⟩

theorem localises (all : ∀ x : Op L, F x.graph) : Localises ((IsUnit.submonoid (Op L)).comap (localRing F E).subtype) (localRing F E).subtype := by
  refine ⟨fun _ m => m, fun x => ?_, fun e => ⟨1, one_mem _, by rw [Subtype.ext e]⟩⟩
  obtain ⟨q, c, z, m, e⟩ := exists_const (E := E) rich le s (all x)
  have u := isUnit_of_mul (e ▸ isUnit_one)
  exact ⟨⟨z, m⟩, (u.unit.isUnit_units_mul z).1 (e ▸ isUnit_one), ⟨q * z - 1, sub_mem (mul_mem (const_mem le c) m) (one_mem _)⟩,
    show x * z = q * z - 1 by rw [← e]; noncomm_ring⟩

theorem isLocal {y : localRing F E} (central : ∀ a, Commute y a) (unit : IsUnit y.1) : IsLocal y := by
  have u {d e : localRing F E} {n} (h : d * e = y ^ n) : IsUnit d.1 := isUnit_of_mul (y := e.1) (by rw [← Subring.coe_mul, h]; exact unit.pow n)
  refine ⟨central, fun a b h => Subtype.ext (unit.mul_left_cancel (congrArg Subtype.val h)), fun {d e n} h => Subtype.ext ((u h).mul_left_cancel
    (congrArg Subtype.val (show d * (e * d) = d * y ^ n by rw [← mul_assoc, h, (central d).pow_left n]))), fun {f n} ⟨_, h⟩ a => ?_⟩
  obtain ⟨q, c, z, m, e⟩ := exists_const (E := E) (x := -(↑(u h.symm).unit⁻¹ * a.1)) rich le s
    ((opsOf F.toClass).neg_mem ((opsOf F.toClass).mul_mem (inv_mem f.2.1) a.2.1))
  refine ⟨⟨q, const_mem le c⟩, ⟨z, m⟩, Subtype.ext ?_⟩
  simpa [← mul_assoc, mul_add, add_comm] using congrArg (f.1 * ·) e.symm

theorem isFirm {Λ : Type} [Ring Λ] {𝔹 : Flat.Band Λ} {j : Λ →+* localRing F E} (l : Localises 𝔹.G j) (unit : IsUnit (j 𝔹.y).1) : 𝔹.IsFirm :=
  l.isFirm (isLocal rich le s (l.central 𝔹.central) unit)

end

def Point.ofPlace {L : Lin} [World L] [Sheaves L] [Places L] {k : SubField L} (h : k.toClass ≤ Neutral) (v : L.Place) : Point k :=
  ⟨Places.Fib v, Places.val v, Places.val_perm v, fun f _ m => Places.val_map v f (h m)⟩

theorem isFirm_places {L : Lin} [World L] [Sheaves L] [Places L] {k F : SubField L} (h : k.toClass ≤ Neutral) (pack : k.HasPackings) (le : k ≤ F) (s : k.Swaps F)
    (E : Set L.Place) {y : localRing F (Point.ofPlace h '' E)} (central : ∀ a, Commute y a) (unit : IsUnit y.1) (Z) :
    Flat.Band.IsFirm ⟨y, central, IsUnit.submonoid _, Z⟩ := isFirm ⟨pack, s.mono le_rfl le⟩ le s .self unit

end FormsAsCovers.Bound.Base
