import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Members
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GluingCocyclesOnGraphOfGroups

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology MulAction

variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

namespace MayerVietoris
variable {G : GraphOfGroups p P} {V : OpenNormalSubgroup P} {t : Character p V.toSubgroup}

theorem coe_piece (v : G.Vertex) (γ : P) (x : (G.level V v).toSubgroup) : (G.piece V v γ x).1 = γ * x.1.1 * γ⁻¹ := rfl

theorem eq_zero (ht : IsOpen (t.ker : Set V.toSubgroup)) (ramified : G.IsRamified t) (f : cohomology t)
    (zero : ∀ v γ, f.1 ∘ G.piece V v γ = 0) : f = 0 := by
  have moves (v) (γ : P) : ∃ x : V.toSubgroup, γ⁻¹ * x * γ ∈ G.group v ∧ t x ≠ 1 := by
    obtain ⟨-, _, n, _, _, _, e, hn, -⟩ := G.isPuncturedGroup v
    obtain ⟨b, rfl⟩ := e ⟨0, hn⟩
    obtain ⟨x, n, hx, ne⟩ := ramified b γ
    exact ⟨x, by simpa [hx, mul_assoc] using pow_mem (G.gen_mem b) n, ne⟩
  have unit {x} (ne : t x ≠ 1) : 1 - (t x).val ≠ 0 := sub_ne_zero.2 fun h => ne (Units.ext h.symm)
  obtain ⟨c, rfl⟩ := cohomologyClass_surjective ht (DFunLike.ne_iff.2 ((moves G.root 1).imp fun _ h => h.2)) f
  choose y mem ne using moves
  obtain ⟨z, hz⟩ : ∃ z : G.Vertex → P → PadicAlgCl p, ∀ {v} {γ : P} {x : V.toSubgroup}, γ⁻¹ * x * γ ∈ G.group v → t x ≠ 1 →
      z v γ = c.1 x / (1 - (t x).val) := by
    refine ⟨fun v γ => c.1 (y v γ) / (1 - (t (y v γ)).val), fun {v γ x} hx h => ?_⟩
    have range {x : V.toSubgroup} (hx : γ⁻¹ * x * γ ∈ G.group v) : ∃ a, G.piece V v γ a = x :=
      ⟨⟨⟨_, hx⟩, V.isNormal'.conj_mem' _ x.2 γ⟩, Subtype.ext (by simp [coe_piece, mul_assoc])⟩
    obtain ⟨a, ha⟩ := range hx
    obtain ⟨b, hb⟩ := range (mem v γ)
    have := congrFun (zero v γ) (a * b * a⁻¹ * b⁻¹)
    simp only [Function.comp_apply, map_mul, map_inv, ha, hb, Pi.zero_apply] at this
    rw [cohomologyClass_apply ht c (by simp), c.2.2.apply_commutator] at this
    exact (div_eq_div_iff (unit (ne v γ)) (unit h)).2 (by linear_combination -this)
  have act (v γ) (u : V.toSubgroup) : z v (u * γ) = t u * z v γ + c.1 u := by
    rw [hz (x := u * y v γ * u⁻¹) (by simpa [mul_assoc] using mem v γ) (by simp [ne]), hz (mem v γ) (ne v γ),
      c.2.2.apply_conj, show t (u * y v γ * u⁻¹) = t (y v γ) by simp]
    field [unit (ne v γ)]
  refine (cohomologyClass_eq_iff ht).2 fun x hx => ?_
  suffices z G.root (x * 1) = z G.root 1 by
    rw [act] at this
    simpa [hx] using this
  refine G.eq_of_connected z (fun v => continuous_iff_continuousAt.2 fun γ => ?_) (fun v γ d hd => ?_) (fun e γ => ?_) ..
  · have embedding : IsOpenEmbedding fun u : V.toSubgroup => u * γ :=
      (Homeomorph.mulRight γ).isOpenEmbedding.comp V.isOpen.isOpenEmbedding_subtypeVal
    simpa using (embedding.continuousAt_iff (g := z v) (x := 1)).1
      ((((Character.continuous_val ht).mul continuous_const).add c.2.1).congr fun u => (act v γ u).symm).continuousAt
  · rw [hz (mem v γ) (ne v γ), hz (by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hd) (mem v γ)) hd) (ne v γ)]
  · obtain ⟨x, n, hx, ne⟩ := ramified (e, true) γ
    rw [hz ?_ ne, hz (by simpa [hx, mul_assoc] using pow_mem (G.gen_mem (e, true)) n) ne]
    rw [hx, G.gen_true_eq_inv_conj_gen_false, inv_pow, conj_pow]
    simpa [mul_assoc] using pow_mem (G.gen_mem (e, false)) n

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem exists_extension {K : Subgroup P} (hK : IsOpen (K : Set P)) {v : G.Vertex} {φ : K.subgroupOf (G.group v) → PadicAlgCl p}
    (cont : Continuous φ) (add : ∀ x y, φ (x * y) = φ x + φ y)
    (edges : ∀ x b (n : ℤ), ∀ d ∈ G.group v, G.vertex b = v → x.1.1 = d * G.gen b ^ n * d⁻¹ → φ x = 0) :
    ∃ C : P → P ⧸ K → PadicAlgCl p, IsCocycle C ∧ (∀ x, C x.1.1 (1 : P) = φ x) ∧
      ∀ w (ξ : P ⧸ K), ∀ x ∈ G.group w, x • ξ = ξ → (w = v → ∀ d ∈ G.group v, (d : P ⧸ K) ≠ ξ) → C x ξ = 0 := by
  classical
  have := QuotientGroup.discreteTopology hK
  have := compactSpace_of_isOpen (V := K.subgroupOf (G.group v)) (hK.preimage continuous_subtype_val)
  let A := (AddMonoidHom.mk' (fun x : Additive _ => φ x.toMul) fun _ _ => add _ _).range
  have : CompactSpace A := isCompact_iff_compactSpace.1 (isCompact_range cont)
  have stabilizer (x : G.group v) : x ∈ K.subgroupOf (G.group v) ↔ x • ((1 : P) : P ⧸ K) = (1 : P) := by
    simp [Subgroup.mem_subgroupOf, Subgroup.smul_def, QuotientGroup.eq]
  obtain ⟨c, hc, value, support⟩ := exists_isCocycle (A := A) _ stabilizer (φ := fun x => ⟨φ x, x, rfl⟩) (cont.subtype_mk _)
    fun x y => Subtype.ext (add x y)
  let c' : ∀ w, G.group w → P ⧸ K → A := Pi.single v c
  have zero (b) (n : ℤ) (ξ : P ⧸ K) (h : G.gen b ^ n • ξ = ξ) : c' _ (⟨_, G.gen_mem b⟩ ^ n) ξ = 0 := by
    obtain ne | rfl := ne_or_eq (G.vertex b) v
    · simp [c', ne]
    simp only [c', Pi.single_eq_same]
    by_contra ne
    obtain ⟨d, hd : d • ξ = _⟩ := mem_orbit_symm.1 (not_imp_comm.1 (support _ ξ) ne)
    have h : (⟨_, G.gen_mem b⟩ ^ n : G.group _) • ξ = ξ := h
    rw [← hc.apply_conj h d, hd] at ne
    exact ne ((value ⟨_, (stabilizer _).2 (by rw [← hd, mul_smul, inv_smul_smul, mul_smul, h])⟩).trans
      (Subtype.ext (edges _ b n d d.2 rfl rfl)))
  obtain ⟨C, hC, eq⟩ := G.exists_isCocycle (c := c')
    (fun a => tendsto_subtype_rng.2 (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        ((PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one)).mul_const a.1))
    (fun w => by obtain ne | rfl := ne_or_eq w v <;> simp [c', *, IsCocycle.zero]) fun e n ξ h => by
      rw [zero _ n ξ h, zero, add_zero]
      rw [G.gen_true_eq_inv_conj_gen_false, inv_zpow, conj_zpow, inv_smul_eq_iff, mul_smul, inv_smul_smul, mul_smul, h]
  refine ⟨fun x ξ => C x ξ, ⟨continuous_pi fun ξ => (continuous_pi_iff.1 hC.1 ξ).subtype_val, by simp [hC.2]⟩,
    fun x => by simp [eq v x _ ((stabilizer _).1 x.2), c', value], fun w ξ x hx h away => ?_⟩
  simp only [eq w ⟨x, hx⟩ ξ h]
  obtain ne | rfl := ne_or_eq w v
  · simp [c', ne]
  · simpa [c'] using support _ ξ fun ⟨d, hd⟩ => away rfl d d.2 (by simpa [Subgroup.smul_def] using hd)

omit [CompactSpace P] [TotallyDisconnectedSpace P] in
theorem exists_corestriction {s : Character p P} (hs : IsOpen (s.ker : Set P)) [Fintype (P ⧸ s.ker)]
    {C : P → P ⧸ s.ker → PadicAlgCl p} (hC : IsCocycle C) :
    ∃ f ∈ cohomology s, ∀ x, s x = 1 → f x = ∑ a, QuotientGroup.kerLift s a * C x a := by
  let c : crossedHoms s := ⟨fun x => s x * ∑ a, QuotientGroup.kerLift s a * C x a, (Character.continuous_val hs).mul
    (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_pi_iff.1 hC.1 a)), fun x y => by
      dsimp only
      rw [← Equiv.sum_comp (.mulLeft (y : P ⧸ s.ker)) fun a => QuotientGroup.kerLift s a * C x a]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Fintype.sum_congr _ _ (QuotientGroup.forall_mk.2 fun a => ?_)
      simp [hC.2]
      ring⟩
  exact ⟨_, (cohomologyClass hs c).2, fun x hx => by simp [cohomologyClass_apply hs c hx, c, hx]⟩

theorem exists_class (ht : IsOpen (t.ker : Set V.toSubgroup)) (ramified : G.IsRamified t) (v : G.Vertex)
    (f₀ : (G.level V v).toSubgroup → PadicAlgCl p) (h₀ : f₀ ∈ cohomology (t.comp (G.piece V v 1))) :
    ∃ f ∈ cohomology t, f ∘ G.piece V v 1 = f₀ ∧ ∀ w γ, ¬(w = v ∧ γ ∈ V.toSubgroup ⊔ G.group v) → f ∘ G.piece V w γ = 0 := by
  classical
  have := compactSpace_of_isOpen (V := V.toSubgroup) V.isOpen
  have := t.ker.quotient_finite_of_isOpen ht
  have := Fintype.ofFinite (V.toSubgroup ⧸ t.ker)
  obtain ⟨cont, outside, add, conj⟩ := mem_cohomology.1 h₀
  obtain ⟨K, hK, le, mem⟩ : ∃ K : Subgroup P, IsOpen (K : Set P) ∧ K ≤ V.toSubgroup ∧ ∀ x : V.toSubgroup, x.1 ∈ K ↔ t x = 1 :=
    ⟨t.ker.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ ht, Subgroup.map_subtype_le _,
      fun _ => Subgroup.mem_map_iff_mem V.toSubgroup.subtype_injective⟩
  have mem' (x : (G.level V v).toSubgroup) : x.1.1 ∈ K ↔ t (G.piece V v 1 x) = 1 := by simp [← mem, coe_piece]
  let j : K.subgroupOf (G.group v) →* (G.level V v).toSubgroup := Subgroup.inclusion fun _ h => le h
  obtain ⟨C, hC, value, zero⟩ := exists_extension hK (φ := f₀ ∘ j) (cont.comp (continuous_subtype_val.subtype_mk _))
    (fun x y => add (j x) ((mem' _).1 x.2) (j y) ((mem' _).1 y.2)) <| by
      rintro x b n d hd rfl (hx : (j x).1.1 = _)
      obtain ⟨y, m, hy, ne⟩ := ramified b d
      obtain ⟨y, rfl⟩ : ∃ y', G.piece V (G.vertex b) 1 y' = y :=
        ⟨⟨⟨y, hy ▸ mul_mem (mul_mem hd (pow_mem (G.gen_mem b) m)) (inv_mem hd)⟩, y.2⟩, Subtype.ext (by simp [coe_piece])⟩
      rw [coe_piece, one_mul, inv_one, mul_one] at hy
      have := conj y (j x)
      rw [show y * j x * y⁻¹ = j x by ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv, hx, hy]; group] at this
      exact eq_zero_of_mul_eq_self_left (mt Units.val_eq_one.1 ne) this.symm
  have eq_iff (a b : V.toSubgroup) : (a.1 : P ⧸ K) = b.1 ↔ t a = t b :=
    QuotientGroup.eq.trans ((mem (a⁻¹ * b)).trans (by simp [inv_mul_eq_one]))
  obtain ⟨ι, hι⟩ : ∃ ι : V.toSubgroup ⧸ t.ker → P ⧸ K, ∀ a : V.toSubgroup, ι a = a.1 :=
    ⟨fun a => a.out.1, fun a => (eq_iff _ _).2 (congrArg (QuotientGroup.kerLift t) (QuotientGroup.out_eq' (a : _ ⧸ t.ker)))⟩
  obtain ⟨f, hf, sum⟩ := exists_corestriction ht (C := fun x a => C x (ι a))
    ⟨continuous_pi fun a => (continuous_pi_iff.1 hC.1 _).comp continuous_subtype_val,
      fun x y => QuotientGroup.forall_mk.2 fun a => by rw [Quotient.smul_mk, hι, hι]; exact hC.2 ..⟩
  have away {w γ x} (hx : t (G.piece V w γ x) = 1) (a : V.toSubgroup)
      (h : w = v → ∀ d ∈ G.group v, (γ * d : P) ≠ (a.1 : P ⧸ K)) : C (G.piece V w γ x) a.1 = 0 := by
    have fixed : x.1.1 • γ⁻¹ • (a.1 : P ⧸ K) = γ⁻¹ • (a.1 : P ⧸ K) := by
      rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul]
      exact (eq_iff (G.piece V w γ x * a) a).2 (by simp [hx])
    rw [← zero w _ _ x.1.2 fixed fun e d hd => mt eq_inv_smul_iff.1 (h e d hd), ← hC.apply_conj fixed γ, smul_inv_smul, coe_piece]
  let S : Finset (V.toSubgroup ⧸ t.ker) := {a | ∃ d, (G.piece V v 1 d : _ ⧸ t.ker) = a}
  have card : (S.card : PadicAlgCl p) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((Finset.mem_filter_univ _).2 ⟨1, rfl⟩))
  have mem_level {d : P} {a : V.toSubgroup} (h : (d : P ⧸ K) = a.1) : d ∈ V.toSubgroup :=
    (mul_mem_cancel_left (inv_mem a.2)).1 (le (QuotientGroup.eq.1 h.symm))
  refine ⟨(S.card : PadicAlgCl p)⁻¹ • f, Submodule.smul_mem _ _ hf, funext fun x => (inv_mul_eq_iff_eq_mul₀ card).2 ?_,
    fun w γ h => funext fun x => mul_eq_zero_of_right _ ?_⟩
  · obtain hx | hx := ne_or_eq (t (G.piece V v 1 x)) 1
    · rw [hf.1.2.1 _ hx, outside x hx, mul_zero]
    rw [sum _ hx, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Fintype.sum_congr _ _ fun a => ?_
    split_ifs with h
    · obtain ⟨d, rfl⟩ := h
      obtain ⟨x, rfl : d * x * d⁻¹ = _⟩ := (MulAut.conj d).surjective x
      have hx : x.1.1 ∈ K := (mem' x).2 (by simpa using hx)
      rw [conj, hι]
      refine congrArg _ (.trans ?_ (value ⟨x, hx⟩))
      simpa [coe_piece] using hC.apply_conj (x := x.1.1) (ξ := ((1 : P) : P ⧸ K)) (by simpa [QuotientGroup.eq]) d
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      rw [hι, away hx a fun _ d hd e => h ⟨⟨⟨d, hd⟩, mem_level (one_mul d ▸ e)⟩,
        QuotientGroup.kerLift_injective t ((eq_iff _ _).1 (by simpa [coe_piece] using e))⟩, mul_zero]
  · obtain hx | hx := ne_or_eq (t (G.piece V w γ x)) 1
    · exact hf.1.2.1 _ hx
    refine (sum _ hx).trans (Fintype.sum_eq_zero _ (QuotientGroup.forall_mk.2 fun a => ?_))
    rw [hι, away hx a fun hw d hd e => h ⟨hw, by simpa using Subgroup.mul_mem_sup (mem_level e) (inv_mem hd)⟩, mul_zero]

end MayerVietoris

theorem mayerVietoris : MayerVietoris p := fun _ _ _ _ _ _ _ _ _ ht ramified =>
  ⟨fun f hf zero => congrArg Subtype.val (MayerVietoris.eq_zero ht ramified ⟨f, hf⟩ zero), MayerVietoris.exists_class ht ramified⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
