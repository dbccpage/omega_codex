import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.TwistedAverage
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.ParahoricCongruenceSubgroup
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.IwahoriFactorisation
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix SymplecticTransfer Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n i c : ℕ} {σ : LocalCorrespondence.Irr x n} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

abbrev pq (σ : LocalCorrespondence.Irr x n) (i : ℕ) : σ.V →ₗ[ℂ] Jac σ i := (JacquetKernel σ i).mkQ
theorem jacquetProjection_unipotent (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V) : pq σ i (σ.π (RamanujanSelberg.uni u) a) = pq σ i a :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨u, a, rfl⟩)
theorem pq_apply_of_mem_NO {g : GL (Fin n) x.K} (hg : g ∈ NO (x := x) i) (a : σ.V) : pq σ i (σ.π g a) = pq σ i a := by
  obtain ⟨u, -, rfl⟩ := mem_integralUnipotent_iff.1 hg
  exact jacquetProjection_unipotent u a
theorem fixed_map_conj {H : Subgroup (GL (Fin n) x.K)} {v : σ.V} (hv : FixesVector σ.π H v) (g : GL (Fin n) x.K) :
    FixesVector σ.π (H.map (MulAut.conj g).toMonoidHom) (σ.π g v) := by
  rintro _ ⟨h, hh, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, hv h hh]
theorem exists_fix (a : σ.V) : ∃ M, ∀ M', M ≤ M' → FixesVector σ.π (PrincipalCongruenceSubgroupGL x.v (Fin n) M') a := by
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (v := x.v) (U := {g : GL (Fin n) x.K | σ.π g a = a})
    ((σ.smooth a).mem_nhds (by simp))
  exact ⟨M, fun M' h g hg => hM g (principalCongruenceSubgroupGL_anti h hg)⟩
theorem ep_antitone {c d : ℕ} (h : c ≤ d) : ep x d ≤ ep x c := pow_le_pow_of_le_one (inv_residueCard_pos₂ _).le (inv_residueCard_lt_one₂ _).le h
theorem SS_antitone {c d : ℕ} (h : c ≤ d) : ParahoricCongruenceSet x n i d ⊆ ParahoricCongruenceSet x n i c :=
  fun _ hg => ⟨hg.1, fun a b => (hg.2 a b).trans (ep_antitone h)⟩

def EJs (σ : LocalCorrespondence.Irr x n) (i c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) : Submodule ℂ σ.V where
  carrier := ParahoricEigenvectors σ i c ϖ χ
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg, smul_add]
  zero_mem' g _ := by rw [map_zero, smul_zero]
  smul_mem' r _ ha g hg := by rw [map_smul, ha g hg, smul_comm]
theorem mem_congruenceEigenspace_iff (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {v : σ.V} :
    v ∈ EJs σ i c ϖ χ ↔ ∀ g ∈ ParahoricCongruenceSet x n i c, σ.π g v = χ (secondBlockDet i g) • v :=
  ⟨fun h g hg => h g ((mem_parahoricCongruence_iff_congruenceSet hw hc).2 hg), fun h g hg => h g ((mem_parahoricCongruence_iff_congruenceSet hw hc).1 hg)⟩
theorem fixed_integralUnipotent_of_mem_congruenceEigenspace (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ EJs σ i c ϖ χ) : FixesVector σ.π (NO (x := x) i) v :=
  fun g hg => by rw [(mem_congruenceEigenspace_iff hw hc).1 hv g (mem_congruenceSet_of_integralUnipotent c hg).1, (mem_congruenceSet_of_integralUnipotent c hg).2, map_one, one_smul]

abbrev ConjugatedIntegralUnipotent (x : LocalCorrespondence.LF) (n i : ℕ) (t : x.Kˣ) : Subgroup (GL (Fin n) x.K) :=
  (NO (x := x) i).map (MulAut.conj ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i t))).toMonoidHom
def TT (σ : LocalCorrespondence.Irr x n) (i : ℕ) (ϖ : x.Kˣ) : Module.End ℂ σ.V :=
  avL σ.π (NO (x := x) i) (ConjugatedIntegralUnipotent x n i ϖ) (fin_lev (lp_lev ϖ)) * σ.π ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ))
theorem star_eq (l : GL (Fin n) x.K) (v : σ.V) :
    ArtinGalois.ParahoricJacquetModule.star σ i l v = CosetSum₄ σ.π (NO (x := x) i) ((NO (x := x) i).map (MulAut.conj l).toMonoidHom) (σ.π l v) :=
  finsum_congr fun q => by rw [map_mul]; rfl
theorem TT_apply (v : σ.V) : TT σ i ϖ v = CosetSum₄ σ.π (NO (x := x) i) (ConjugatedIntegralUnipotent x n i ϖ) (σ.π ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)) v) := by
  rw [TT, Module.End.mul_apply, cosetSumLinear_apply]
theorem zOp_eq : centralBlockOperator σ i ϖ = TT σ i ϖ := funext fun v => by
  rw [TT_apply]; exact star_eq _ v

theorem TT_down (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ EJs σ i (c + 1) ϖ χ) :
    TT σ i ϖ v ∈ EJs σ i c ϖ χ := by
  have hw := hχ.1
  rw [mem_congruenceEigenspace_iff hw hc]
  intro g hg
  have hv' := (mem_congruenceEigenspace_iff hw (hc.trans (Nat.le_succ c))).1 hv
  have hf := fin_lev (x := x) (lp_lev (n := n) (i := i) ϖ)
  have hF : FixesVector σ.π (ConjugatedIntegralUnipotent x n i ϖ) (σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) v) := fixed_map_conj (fixed_integralUnipotent_of_mem_congruenceEigenspace hw (hc.trans (Nat.le_succ c)) hv) (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)
  let N := NO (x := x) (n := n) i
  have hS : ∀ q : N ⧸ (ConjugatedIntegralUnipotent x n i ϖ).subgroupOf N, g * (Quotient.out q : N) ∈ ParahoricCongruenceSet x n i c :=
    fun q => congruenceSet_mul_mem hg (mem_congruenceSet_of_integralUnipotent c (Quotient.out q).2).1
  choose u l m hu hl hm he hd using fun q => decomp hw hc (hS q)
  rw [TT_apply, map_cosetSum₃ hf, CosetSum₄, smul_finsum]
  refine finsum_eq_of_bijective (fun q => QuotientGroup.mk (⟨u q, hu q⟩ : N)) ?_ fun q => ?_
  · refine Finite.injective_iff_bijective.1 fun a b h => ?_
    have h := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
    obtain ⟨k, hk, e⟩ := Subgroup.mem_map.1 h
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    refine mem_map_lev (lp_lev ϖ) ((Quotient.out a)⁻¹ * Quotient.out b).2 ?_
    have hma := ((hm a).2.2 ϖ le_rfl).1
    have hmb := ((hm b).2.2 ϖ le_rfl).1
    have hc1 : 1 ≤ c + 1 := Nat.le_add_left 1 c
    have key := (congruenceSet_mul_mem (congruenceSet_mul_mem (congruenceSet_mul_mem (congruenceSet_mul_mem (congruenceSet_inv_mem hc1 hma) (congruenceSet_inv_mem hc1 (hl a).2)) (mem_congruenceSet_of_integralUnipotent (c + 1) hk).1)
      (hl b).2) hmb).1
    convert key using 1
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at e
    have ea := eq_mul_inv_of_mul_eq (lp_comm (hl a).1 ϖ)
    have eb := eq_mul_inv_of_mul_eq (lp_comm (hl b).1 ϖ)
    have h0 : ((Quotient.out a : N) : GL (Fin n) x.K)⁻¹ * (Quotient.out b : N) =
        (g * (Quotient.out a : N))⁻¹ * (g * (Quotient.out b : N)) := by group
    have ek : k = (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * ((u a)⁻¹ * u b) * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) := by rw [← e]; group
    rw [Subgroup.coe_mul, Subgroup.coe_inv, h0, he a, he b, ek]
    have la : (l a)⁻¹ * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ = (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * (l a)⁻¹ := by rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, lp_comm (hl a).1]
    have lb : (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) * l b = l b * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) := (lp_comm (hl b).1 ϖ).symm
    calc _ = (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * (m a)⁻¹ * (l a)⁻¹ * ((u a)⁻¹ * u b) * l b * m b * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) := by group
      _ = (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * (m a)⁻¹ * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) * ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * (l a)⁻¹) * ((u a)⁻¹ * u b) * (l b * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)) * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * m b * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) := by group
      _ = (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * (m a)⁻¹ * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) * ((l a)⁻¹ * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹) * ((u a)⁻¹ * u b) * ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) * l b) * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)⁻¹ * m b * (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) := by rw [la, lb]
      _ = _ := by group
  · obtain ⟨hm1, hm2⟩ := (hm q).2.2 ϖ le_rfl
    have e1 : σ.π (m q) (σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) v) = σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) v := by
      have := hv' _ hm1
      rw [hm2, map_one, one_smul] at this
      conv_rhs => rw [← this]
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      congr 2; group
    have e2 : χ (secondBlockDet i (l q)) = χ (secondBlockDet i g) := by
      rw [← hd q, psi_mul hχ hc hg (mem_congruenceSet_of_integralUnipotent c (Quotient.out q).2).1, (mem_congruenceSet_of_integralUnipotent c (Quotient.out q).2).2, map_one, mul_one]
    have e3 : σ.π (l q) (σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) v) = χ (secondBlockDet i g) • σ.π (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ) v := by
      rw [← Module.End.mul_apply, ← map_mul, lp_comm (hl q).1, map_mul, Module.End.mul_apply, hv' _ (hl q).2,
        map_smul, e2]
    rw [rep hF, ← Module.End.mul_apply, ← map_mul, he q, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      e1, e3, map_smul]

theorem congruenceEigenspace_mono (hw : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {d : ℕ} (h : c ≤ d) : EJs σ i c ϖ χ ≤ EJs σ i d ϖ χ :=
  fun _ hv => (mem_congruenceEigenspace_iff hw (hc.trans h)).2 fun g hg => (mem_congruenceEigenspace_iff hw hc).1 hv g (SS_antitone h hg)
theorem chi_mono (hχ : IsChi c ϖ χ) {d : ℕ} (h : c ≤ d) : IsChi d ϖ χ :=
  ⟨hχ.1, hχ.2.1, fun u hu => hχ.2.2 u ((val_le hχ.1 _ _).2 (((val_le hχ.1 _ _).1 hu).trans (ep_antitone h)))⟩
theorem TT_mem (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {v : σ.V} (hv : v ∈ EJs σ i c ϖ χ) : TT σ i ϖ v ∈ EJs σ i c ϖ χ :=
  TT_down hχ hc (congruenceEigenspace_mono hχ.1 hc (Nat.le_succ c) hv)
theorem TT_descend (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) : ∀ (d : ℕ) {v : σ.V}, v ∈ EJs σ i (c + d) ϖ χ →
    (TT σ i ϖ ^ d) v ∈ EJs σ i c ϖ χ
  | 0, _, hv => by simpa using hv
  | d + 1, v, hv => by
    rw [pow_succ, Module.End.mul_apply]
    exact TT_descend hχ hc d (TT_down (chi_mono hχ (Nat.le_add_right c d)) (hc.trans (Nat.le_add_right c d)) hv)

theorem norm_uniformizer_pow₄ (hw : RamanujanSelberg.Unif x.v ϖ) (m : ℕ) : ‖((ϖ ^ m : x.Kˣ) : x.K)‖ = ep x m := by
  rw [Units.val_pow_eq_pow_val, norm_pow, norm_pi hw]
theorem TT_pow (hw : RamanujanSelberg.Unif x.v ϖ) {v : σ.V} (hv : FixesVector σ.π (NO (x := x) i) v) :
    ∀ m : ℕ, (TT σ i ϖ ^ m) v = CosetSum₄ σ.π (NO (x := x) i) (ConjugatedIntegralUnipotent x n i (ϖ ^ m)) (σ.π ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ m))) v)
  | 0 => by
    have h1 : (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ 0)) = 1 := by rw [pow_zero]; exact lp_one
    have : ConjugatedIntegralUnipotent x n i (ϖ ^ 0) = NO i := by
      rw [ConjugatedIntegralUnipotent, h1, map_one]; exact Subgroup.map_id _
    rw [pow_zero, Module.End.one_apply, this, h1, map_one, Module.End.one_apply,
      cosetSum_of_fixed (fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open 0) (fun g hg => (mem_congruenceSet_of_integralUnipotent 0 hg).1.1) inf_le_left) hv,
      Subgroup.subgroupOf_self, Subgroup.index_top, Nat.cast_one, one_smul]
  | m + 1 => by
    set z := (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i ϖ)
    set z' := (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ m))
    have e : (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ (m + 1))) = z * z' := by
      rw [pow_succ']; exact lp_mul _ _
    have emap : (ConjugatedIntegralUnipotent x n i (ϖ ^ m)).map (MulAut.conj z).toMonoidHom = ConjugatedIntegralUnipotent x n i (ϖ ^ (m + 1)) := by
      rw [ConjugatedIntegralUnipotent, ConjugatedIntegralUnipotent, Subgroup.map_map, e, map_mul]; rfl
    have hle : ConjugatedIntegralUnipotent x n i (ϖ ^ m) ≤ NO i := map_lp_le ((norm_uniformizer_pow₄ hw m).trans_le (ep_level_le_one m))
    rw [pow_succ', Module.End.mul_apply, TT_pow hw hv m, TT_apply, cosetSum_conj₂ z (fin_lev (lp_lev _)) (fixed_map_conj hv _), emap,
      ← Module.End.mul_apply, ← map_mul, ← e]
    refine cosetSum_trans (fin_lev (lp_lev ϖ)) ?_ (map_lp_le ((norm_pi hw).trans_le (inv_residueCard_lt_one₂ _).le))
      (emap ▸ Subgroup.map_mono hle) (fixed_map_conj hv _)
    obtain ⟨M, hM⟩ := small (lp_lev (x := x) (n := n) (i := i) (ϖ ^ (m + 1)))
    exact fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open M)
      (fun g hg => (mem_congruenceSet_of_integralUnipotent 0 (map_lp_le ((norm_pi hw).trans_le (inv_residueCard_lt_one₂ _).le) hg)).1.1)
      ((inf_le_inf_right _ (map_lp_le ((norm_pi hw).trans_le (inv_residueCard_lt_one₂ _).le))).trans hM)

theorem TT_kill (hw : RamanujanSelberg.Unif x.v ϖ) {v : σ.V} (hv : FixesVector σ.π (NO (x := x) i) v) (h0 : pq σ i v = 0) :
    ∃ m, (TT σ i ϖ ^ m) v = 0 := by
  have hf : ∀ M, Finite (NO (x := x) (n := n) i ⧸ (NO (x := x) i ⊓ PrincipalCongruenceSubgroupGL x.v (Fin n) M).subgroupOf (NO i)) :=
    fun M => fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open M) (fun g hg => (mem_congruenceSet_of_integralUnipotent 0 hg).1.1) le_rfl
  have key : ∀ a ∈ JacquetKernel σ i, ∀ᶠ m in atTop, ∀ᶠ M in atTop,
      avL σ.π (NO (x := x) i) (NO i ⊓ PrincipalCongruenceSubgroupGL x.v (Fin n) M) (hf M) (σ.π ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ m))) a) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, b, rfl⟩ := ha
      have : ∀ p, ∀ᶠ m : ℕ in atTop, ep x m * ‖u p‖ ≤ 1 := fun p => by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_residueCard_pos₂ x.v).le (inv_residueCard_lt_one₂ x.v)).mul_const ‖u p‖
        rw [zero_mul] at this
        exact this.eventually (eventually_le_nhds one_pos)
      filter_upwards [eventually_all.2 this] with m hm
      set z := (ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ m))
      have hu : z * RamanujanSelberg.uni u * z⁻¹ ∈ NO (x := x) i := mem_integralUnipotent_iff.2 ⟨_, fun p => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_uniformizer_pow₄ hw]; exact hm p, conj_uni _ u⟩
      obtain ⟨M0, hM0⟩ := exists_fix (σ.π z b)
      filter_upwards [eventually_ge_atTop M0] with M hM
      have e : σ.π z (σ.π (RamanujanSelberg.uni u) b) = σ.π (z * RamanujanSelberg.uni u * z⁻¹) (σ.π z b) := by
        simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
      rw [map_sub, map_sub, e, cosetSumLinear_apply, cosetSumLinear_apply, cosetSum_apply_of_comm (hf M) integralUnipotent_comm (fun g hg => hM0 M hM g hg.2) hu, sub_self]
    | zero => exact Eventually.of_forall fun m => Eventually.of_forall fun M => by rw [map_zero, map_zero]
    | add a b _ _ ha hb =>
      filter_upwards [ha, hb] with m h1 h2
      filter_upwards [h1, h2] with M g1 g2
      rw [map_add, map_add, g1, g2, add_zero]
    | smul r a _ ha =>
      filter_upwards [ha] with m h1
      filter_upwards [h1] with M g1
      rw [map_smul, map_smul, g1, smul_zero]
  obtain ⟨m, hm⟩ := (key v ((Submodule.Quotient.mk_eq_zero _).1 h0)).exists
  obtain ⟨M1, hM1⟩ := small (lp_lev (x := x) (n := n) (i := i) (ϖ ^ m))
  obtain ⟨M, hM, hge⟩ := (hm.and (eventually_ge_atTop M1)).exists
  refine ⟨m, ?_⟩
  rw [TT_pow hw hv]
  have hle : ConjugatedIntegralUnipotent x n i (ϖ ^ m) ≤ NO i := map_lp_le ((norm_uniformizer_pow₄ hw m).trans_le (ep_level_le_one m))
  have hL : NO (x := x) i ⊓ PrincipalCongruenceSubgroupGL x.v (Fin n) M ≤ ConjugatedIntegralUnipotent x n i (ϖ ^ m) :=
    (inf_le_inf_left _ (principalCongruenceSubgroupGL_anti hge)).trans hM1
  have hfix := fixed_map_conj hv ((ArtinGalois.CyclicBaseChangeInputs.lp (n := n) i (ϖ ^ m)))
  have hfH : Finite (ConjugatedIntegralUnipotent x n i (ϖ ^ m) ⧸ (NO (x := x) i ⊓ PrincipalCongruenceSubgroupGL x.v (Fin n) M).subgroupOf (ConjugatedIntegralUnipotent x n i (ϖ ^ m))) :=
    fin_open integralGLSubgroup_compact (principalCongruenceSubgroupGL_open M) (fun g hg => (mem_congruenceSet_of_integralUnipotent 0 (hle hg)).1.1) (inf_le_inf_right _ hle)
  rw [cosetSumLinear_apply, ← cosetSum_trans (fin_lev (lp_lev _)) hfH hle hL (fun g hg => hfix g (hL hg)), cosetSum_of_fixed hfH hfix,
    ← cosetSumLinear_apply (fin_lev (lp_lev _)), map_smul, cosetSumLinear_apply, smul_eq_zero] at hM
  exact hM.resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)

end ArtinGaloisProofs.f41
