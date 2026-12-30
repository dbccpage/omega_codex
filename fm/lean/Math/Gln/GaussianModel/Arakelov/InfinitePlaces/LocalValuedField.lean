import Gln.GaussianModel.Arakelov.InfinitePlaces.ValuedSpecialisation
import Gln.GaussianModel.Arakelov.Places.Main
import Gln.GaussianModel.Arakelov.Lattices.IntegralMatrices
import Gln.GaussianModel.QuaternionForms.ValuedField.ConvergenceInMeasure.Main

noncomputable section
namespace Arakelov.Arch
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground
open QuaternionForms (VField VComplete rks OpsIn Special)
open Arakelov.Places (Over powers spot)
open Maass.Reduction.ValuationRanks.Valuations (pol pol_neutral)
open RankTwoForms.Planes (Adm)
variable [Ground] {v : L.Place} (o : Over none v) {x y : Ops} {s t ε : ℝ} {E : Type} [VField E]

def depth (s : ℝ) (x : Ops) : ℝ := (powers o).r s (toMap x)

theorem rk_toMap (x : Ops) : rk (toMap x).range = ‖x‖ := by
  rw [show (toMap x).range = (toMap x).graph.map .snd by ext; rw [Lin.Sub.mem_map_snd]; simp, graph_toMap]; rfl

theorem depth_nonneg (s x) : 0 ≤ depth o s x := (powers o).r_nonneg ..
theorem depth_le (s x) : depth o s x ≤ ‖x‖ := rk_toMap x ▸ (powers o).r_le_rk ..
@[gcongr] theorem depth_mono (x) (l : s ≤ t) : depth o s x ≤ depth o t x := (powers o).monotone_r _ l
theorem depth_add (s x y) : depth o s (x + y) ≤ depth o s x + depth o s y := by simpa [depth] using (powers o).r_add ..
theorem depth_mul (s t x y) : depth o (s + t) (x * y) ≤ depth o s x + depth o t y := by rw [depth, toMap_mul, add_comm s, add_comm (depth ..)]; exact (powers o).r_comp ..
@[simp] theorem depth_smul (g : Laurent.Sym) (s x) : depth o s (g • x) = depth o s x :=
  (congrArg _ (Lin.Map.graph_injective ((graph_smul ..).trans (Hom.map_graph ..)))).trans ((powers o).r_perm _ _ g)
theorem depth_neutral (h : (toMap x).Mor 0 fun _ => 0) : depth o 0 x ≤ 0 := ((powers o).r_at_zero _).trans_le (pol_neutral (Lin.Map.mor_zero_iff.1 h)).le
theorem depth_const (t : R) : depth o 0 (toOps (const t)) ≤ 0 := depth_neutral o (Lin.Map.mor_zero_iff.2 (by change Neutral _; rw [graph_toOps, graphIn_const]; exact (Integers.constants L).incl_mem _))
theorem depth_one : depth o 0 1 ≤ 0 := depth_neutral o (Lin.Map.mor_zero_iff.2 (by simpa using! Class.HasMap.one))

theorem exists_pure (s) : ∃ u : Opsˣ, depth o s u ≤ 0 ∧ depth o (-s) u⁻¹.1 ≤ 0 :=
  ⟨⟨toMap.symm (powers o s • 1), toMap.symm ((powers o s)⁻¹ • 1), toMap.injective (by simp [smul_smul, (powers o).ne_zero]), toMap.injective (by simp [smul_smul, (powers o).ne_zero])⟩,
    by simpa [depth] using depth_one o⟩

theorem exists_smith (s a) : ∃ c, c * a * c = c ∧ depth o (-s) c ≤ 0 ∧ ‖a * c * a‖ = depth o s a ∧ ∀ t ≥ s, depth o t (a - a * c * a) + depth o s a ≤ depth o t a := by
  obtain ⟨c, -, h⟩ := (powers o).exists_smith .top (a := toMap a) trivial s
  obtain ⟨c, rfl⟩ := toMap.surjective c
  use c
  simp only [← toMap.injective.eq_iff, ← rk_toMap, depth, eq_sub_of_add_eq (toMap_add (x := a - a * c * a) (y := a * c * a)).symm, sub_add_cancel, toMap_mul]
  generalize toMap a = a, toMap c = c at h
  refine ⟨Lin.Map.ext h.inv, h.r_inv, h.rk_eq, fun t l => le_sub_iff_add_le.1 (le_of_eq (.trans (congrArg _ ?_) (min_eq_right l ▸ h.r_high t)))⟩
  ext1; simp

def tight : Subring Ops where
  carrier := {x | ∀ ε > 0, ∃ s, depth o s x ≤ ε}
  zero_mem' _ p := ⟨0, (depth_le ..).trans (by simp [p.le])⟩
  one_mem' _ p := ⟨0, (depth_one o).trans p.le⟩
  neg_mem' {x} := by simp [depth, eq_neg_of_add_eq_zero_left ((toMap_add (x := -x) (y := x)).symm.trans (by simp))]
  add_mem' h k ε p := have ⟨⟨s, h⟩, t, k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
    ⟨min s t, (depth_add ..).trans (add_halves ε ▸ add_le_add ((depth_mono o _ inf_le_left).trans h) ((depth_mono o _ inf_le_right).trans k))⟩
  mul_mem' h k ε p := have ⟨⟨s, h⟩, t, k⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p)); ⟨s + t, by grw [depth_mul, h, k, add_halves]⟩

variable {o} in
theorem tight_of_le (h : depth o s x ≤ 0) : x ∈ tight o := fun _ p => ⟨s, h.trans p.le⟩

variable (E) in
structure Local where
  hom : tight o →+* Eᵐᵒᵖ
  smul {g : Laurent.Sym} {x y : tight o} : g • x.1 = y → g • (hom x).unop = (hom y).unop
  le (x : tight o) (s) : depth o s x ≤ rks s (hom x).unop
  ge (x : tight o) {s t} : s < t → rks s (hom x).unop ≤ depth o t x

theorem exists_local : ∃ (E : Type) (_ : VField E) (_ : VComplete E), Nonempty (Local o E) := by
  have := (QuaternionForms.Global.hasProducts_large constants_le).lin
  obtain ⟨K, _, ψ, onto, const⟩ : ∃ (K : Type) (_ : QuaternionForms.CField K) (ψ : K →ₒ Op L), Function.Surjective ψ ∧ ∀ c ∈ QuaternionForms.consts K, Neutral (ψ c).graph :=
    let K := QuaternionForms.Global.ops (⊤ : Galois.SubField L) le_top; ⟨K.Field, _, K.incl, fun _ => K.exists_incl (by simp [K]), fun _ => K.incl_mem_consts.2⟩
  obtain ⟨k, _, z, χ, p, -⟩ := Special.exists_of_point (.of ψ) (Integers.point v) fun c m => QuaternionForms.HasValue.exists_iff.2 <| by
    change (val v _).comap _ = _
    rw [OpsIn.coe_of, ← val_comap v _ (const c m)]; simp
  let e : K ≃ Ops := (Equiv.ofBijective ψ ⟨ψ.injective, onto⟩).trans (GaussianCohomology.Mirror.of : _ ≃+ Ops).toEquiv
  have mul (a b) : e (a * b) = e b * e a := congrArg GaussianCohomology.Mirror.of (map_mul ψ ..)
  have add (a b) : e (a + b) = e a + e b := congrArg GaussianCohomology.Mirror.of (map_add ψ ..)
  have one : e 1 = 1 := congrArg GaussianCohomology.Mirror.of (map_one ψ)
  have norm (a) : ‖e a‖ = ‖a‖ := ψ.norm_map' a
  have smul (g : Laurent.Sym) (a) : e (g • a) = g • e a := congrArg GaussianCohomology.Mirror.of (ψ.map_smul' ..)
  have graph (a) : (toMap (e a)).graph = (ψ a).graph := graph_toMap
  clear_value e
  have fin {a} : a ∈ z.finite ↔ depth o 0 (e a) ≤ 0 := by
    rw [← z.pol_eq_zero, p.pol_eq, (depth_nonneg ..).ge_iff_eq', depth, (powers o).r_at_zero, pol, graph]; rfl
  have sub (a b) : e (a - b) = e a - e b := by rw [eq_sub_iff_add_eq, ← add, sub_add_cancel]
  obtain ⟨D, eq⟩ : ∃ D : Depths z, ∀ s a, D.r s a = depth o s (e a) := by
    refine ⟨⟨fun s a => depth o s (e a), fun _ _ => depth_nonneg .., fun s a => (depth_le o s _).trans (norm a).le, fun _ _ _ => depth_mono o _, by simp only [add, depth_add, implies_true],
      fun s t _ _ => by rw [mul, add_comm s, add_comm (depth ..)]; exact depth_mul .., by simp [smul], fin, fun {_ a} h l => ?_, fun s => ?_, fun s a => ?_⟩, fun _ _ => rfl⟩
    · have k := (p a 0).1 <| .trans (congrArg _ (graph a).symm) (Eq.trans ((powers o).hasValue_zero h l) (by ext; simp [Lin.Sub.mem_iff_rel, funext_iff, Unique.forall_iff]))
      exact ⟨k.1, norm_eq_zero.1 (by rw [← χ.rank_map, k.2, ← map_zero χ, χ.rank_map, norm_zero])⟩
    · obtain ⟨u, h⟩ := exists_pure o s
      exact ⟨⟨e.symm u, e.symm u⁻¹.1, e.injective (by simp [mul, one]), e.injective (by simp [mul, one])⟩, by simpa using h⟩
    simpa only [← e.injective.eq_iff, ← norm, mul, sub, mul_assoc] using e.surjective.exists.1 (exists_smith o s (e a))
  obtain ⟨E, _, _, φ, h⟩ := D.exists_field
  let i (x : tight o) : D.scale.tight.Ty := .mk (e.symm x) (D.mem_tight.2 (by simp only [eq, e.apply_symm_apply]; exact x.2))
  simp only [eq] at h
  have back (x) : e (i x) = x := e.apply_symm_apply _
  have ext {a b : D.scale.tight.Ty} (h : e a = e b) : φ a = φ b := congrArg φ (Subtype.ext (e.injective h))
  exact ⟨E, _, ‹_›, .mk' ⟨⟨fun x => .op (φ (i x)), congrArg MulOpposite.op ((ext (by simp [back, one])).trans (map_one φ))⟩, fun _ _ => congrArg MulOpposite.op ((ext (by simp [back, mul])).trans (map_mul φ ..))⟩
    fun _ _ => congrArg MulOpposite.op ((ext (by simp [back, add])).trans (map_add φ ..)), fun k => (φ.map_smul' ..).symm.trans (ext (by simp [smul, back, k])),
    fun x s => back x ▸ (h _ s).1, fun x s t l => back x ▸ (h _ s).2 t l⟩

namespace Local
variable {o} (𝔏 : Local o E)

theorem lies {S} {x : tight o} (h : Lies S x.1) : Lies S (𝔏.hom x).unop := h.of fun _ => 𝔏.smul
theorem norm_le (x) : ‖𝔏.hom x‖ ≤ ‖x.1‖ := le_of_tendsto' (QuaternionForms.tendsto_rks_atTop (𝔏.hom x).unop) fun s => (𝔏.ge x (lt_add_one s)).trans (depth_le ..)
theorem le_v {x : tight o} (h : depth o s x ≤ 0) : s ≤ QuaternionForms.v (𝔏.hom x).unop := QuaternionForms.le_v_iff_rks.2 fun _ l => ((𝔏.ge x l).trans h).antisymm (QuaternionForms.rks_nonneg ..)

end Local

theorem toMap_number {x : τ → Qbar} (h : Adm x) : toMap (number x) = Pascal.num matrices x := by
  obtain ⟨𝔉, -⟩ := RankTwoForms.Planes.Frame.exists_fresh (.N τ) matrices Set.countable_empty
  simpa [number_eq 𝔉 h] using! 𝔉.scalar_eq _ h

variable [Plain]

theorem depth_legs {m} (h : m ∈ Legs.sized (matrices.SizeAt (spot none) (-s • spot none))) : depth o s (admissibleSiteAction.op m) ≤ 0 := by
  obtain ⟨x, size, eq⟩ := (Places.exists_numbers none).choose_spec s
  obtain ⟨D, le, mor⟩ := Lattice.exists_mor (D := 0) (Legs.mul_mem h (Legs.const_mem size) fun p q => (p.mul q).mono (le_of_eq (by module)))
  obtain ⟨_, value⟩ := (o.avoids le).value mor
  rw [admissibleSiteAction.op_mul (Legs.sized_imp h (·.adm)) (Legs.const_mem size.adm), toMap_mul, admissibleSiteAction_const size.adm, toMap_number size.adm,
    ← eq, ← Places.scalar_smul] at value
  exact value.pol_eq.le

end Arakelov.Arch
