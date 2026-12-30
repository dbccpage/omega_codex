import Gln.GaussianModel.AllRanks.Laplacian.Consequences
import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.Main

noncomputable section
namespace Grand.FunField
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Laplace Setting FunField.System

variable {E : Type} [VField E] [HasPure E] {n : ℕ} [NeZero n] (F : FunField (lin E) (FarGroup n)) [F.Line] [F.Closed]

def laplacian : Ball.Laplacian n F.Rat F.Space where
  shift := F.shift
  shift_zero := F.space.shift_zero
  shift_add := F.space.shift_add
  scale := F.scale
  scale_shift := F.space.scale_shift
  zero := F.zero
  scale_zero := F.space.scale_zero
  dense_shift := denseRange_pt (Ω := setting F)
  inf := F.inf
  shift_inf := F.space.shift_inf
  zero_ne := F.space.zero_ne
  tor := (stage F).tor.toRatLinearMap
  continuous_tor := continuous_shift_tor (Ω := setting F)
  eq_zero {u} h := Grand.shift.injective (F.tor_injective (F.point_injective (by simpa using h)))
  D := F.cappedLattices.domain
  Δ := (setting F).Δ
  dense := (setting F).dense_domain
  one_mem := CappedLatticeSystems.const_mem 1
  Δ_one := Δ_const (Ω := setting F) 1
  sup_mem h := CappedLatticeSystems.sup_mem h (zero_mem _)
  symm := Δ_symm (Ω := setting F)
  nonneg := Δ_nonneg (Ω := setting F)
  orth := Δ_orth (Ω := setting F)
  shift_mem a h := (Δ_shift (Ω := setting F) a h).1
  Δ_shift a g h := (Δ_shift (Ω := setting F) a h).2 g
  scale_mem k h := (Δ_scale (Ω := setting F) k h).1
  Δ_scale k g h := (Δ_scale (Ω := setting F) k h).2 g
  unit := ⟨16, fun S _ => Setting.unit (Ω := setting F) S⟩
  poles b k _ := Setting.poles (Ω := setting F) b k
  polar_inf {U} u ε p := by
    obtain ⟨c, -, -, m, l, -⟩ := exists_cell F univ_mem one_pos one_pos
    obtain ⟨b, T⟩ := c.sys.exists_trims (c.top_le c.α.mass) (τ := 3 / 4) (by norm_num) (by norm_num)
    obtain ⟨C, h⟩ := T.bounded (Z := {F.inf}) (U := U) (c.top_le _) (fun _ => c.onto_top c.pos.le (m ▸ l)) (by simp) (by rwa [nhdsSet_singleton])
    simpa only [mem_singleton_iff, forall_eq] using polar (Ω := setting F) (Z := {F.inf}) (fun k => (cap_deg T.le k).le) h (fun k => forall_eq.2 (by
      have := T.le_cap k F.inf k.cast_nonneg (by simp)
      rw [tail_eq_one rfl (by rw [c.emb_top, emb_infty, c.sys_B, F.var.infty_K c.mem])] at this
      linarith)) p
  polar_tor := by
    obtain ⟨K, k, v⟩ := (contact F).covers
    obtain ⟨K', c, H⟩ := (stage F).c_le
    refine ⟨_, Grand.shift.continuous.tendsto 0 k, K', c, fun U u ε p => ?_⟩
    obtain ⟨C, h⟩ := H U u
    obtain ⟨g, m, a, b, l⟩ := polar (Ω := setting F) (Z := (fun g => (F.point (F.tor g)).space) '' K) (fun k => (cap_deg (contact F).trims.le k).le) h
      (fun k => forall_mem_image.2 fun g m => (contact F).le_cap (two_inv_lt_one.trans_eq (v.tail m _).symm) k.cast_nonneg (by simp)) p
    exact ⟨g, m, a, fun u i => by simpa using b _ ⟨Grand.shift u, i, rfl⟩, l⟩

@[simp] theorem laplacian_shift : F.laplacian.shift = F.shift := rfl
@[simp] theorem laplacian_scale : F.laplacian.scale = F.scale := rfl
@[simp] theorem laplacian_zero : F.laplacian.zero = F.zero := rfl
@[simp] theorem laplacian_inf : F.laplacian.inf = F.inf := rfl
@[simp] theorem laplacian_tor (u) : F.laplacian.tor u = F.tor (Grand.shift u) := rfl
theorem laplacian_D : F.laplacian.D = F.cappedLattices.domain := rfl
theorem laplacian_Δ : F.laplacian.Δ = (setting F).Δ := rfl

end Grand.FunField
