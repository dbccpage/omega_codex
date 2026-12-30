import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
open Filter Topology Matrix
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (yG)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfinitePresentationProperty PwA ProfiniteInt₂ chA ex)

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

section coordinates
variable {n N : ℕ} {x : Fin n → F} {f : F → ℚ_[p]}

theorem apply_one (hf : f ∈ filledH1 p x) : f 1 = 0 := by simpa using hf.2.1 1 1

theorem apply_inv (hf : f ∈ filledH1 p x) (u : F) : f u⁻¹ = -f u :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.2.1, inv_mul_cancel, apply_one hf])

variable (b : Module.Basis (Fin N) ℚ_[p] (filledH1 p x))

def cls (u : F) : Fin N → ℚ_[p] := fun i => (b i).1 u

theorem coe_equivFun_symm (c : Fin N → ℚ_[p]) :
    (b.equivFun.symm c).1 = fun u => c ⬝ᵥ cls b u := by
  ext
  simp [dotProduct, cls]

theorem exists_dotProduct_cls (hf : f ∈ filledH1 p x) : ∃ c, ∀ u, c ⬝ᵥ cls b u = f u := by
  obtain ⟨c, hc⟩ := b.equivFun.symm.surjective ⟨f, hf⟩
  exact ⟨c, congrFun ((coe_equivFun_symm b c).symm.trans (congrArg Subtype.val hc))⟩

theorem dotProduct_cls_mem (c : Fin N → ℚ_[p]) : (fun u => c ⬝ᵥ cls b u) ∈ filledH1 p x :=
  coe_equivFun_symm b c ▸ Subtype.prop _

theorem mem_of_dotProduct {W : Submodule ℚ_[p] (Fin N → ℚ_[p])} {z : Fin N → ℚ_[p]}
    (h : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ z = 0) : z ∈ W := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W z).1 fun φ hφ => ?_
  obtain ⟨c, rfl⟩ := (dotProductEquiv ℚ_[p] (Fin N)).surjective φ
  exact h c ((Submodule.mem_dualAnnihilator _).1 hφ)

theorem mem_of_cls_mem {W : Submodule ℚ_[p] (Fin N → ℚ_[p])} (h : ∀ u, cls b u ∈ W)
    (z : Fin N → ℚ_[p]) : z ∈ W := mem_of_dotProduct fun c hc => by
  have : b.equivFun.symm c = 0 :=
    Subtype.ext ((coe_equivFun_symm b c).trans (funext fun u => hc _ (h u)))
  rw [b.equivFun.symm.map_eq_zero_iff.1 this, zero_dotProduct]

theorem apply_cyclotomic_power [IsTopologicalGroup F] (hf : f ∈ filledH1 p x) {y w : F}
    {σ : LocalGroup p} (h : PwA y (chA p σ) w) : f w = cyclotomic σ * f y := by
  obtain ⟨e, he, rfl, rfl⟩ := h
  let a (n : ℕ) : ℕ := ex (chA p σ) ⟨n.factorial, n.factorial_pos⟩
  have hdvd (m : ℕ) (hm : 0 < m) : ∀ᶠ n : ℕ in atTop, m ∣ n.factorial :=
    (eventually_ge_atTop m).mono fun _ => Nat.dvd_factorial hm
  have hfull : Tendsto (fun n => (a n : ProfiniteInt₂)) atTop (𝓝 (chA p σ)) :=
    tendsto_subtype_rng.2 <| tendsto_pi_nhds.2 fun m => tendsto_nhds_of_eventually_eq <|
      (hdvd m m.2).mono fun n hn =>
        (@ZMod.natCast_val _ _ _ ⟨n.factorial_ne_zero⟩ _).trans
          ((chA p σ).2 m ⟨_, n.factorial_pos⟩ hn)
  have hadic : Tendsto (fun n => (a n : ℚ_[p])) atTop (𝓝 (cyclotomic σ)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ k)
    refine (hdvd (p ^ k) (NeZero.pos _)).mono fun n hn => lt_of_le_of_lt ?_ hk
    have h := (AbsoluteGrothendieck.NodalCurveGraphOfGroups.profiniteCyclotomicChar_spec σ ⟨_, n.factorial_pos⟩ ζ ((hζ.pow_eq_one_iff_dvd _).2 hn)).symm.trans
      (cyclotomicCharacter.spec p σ.toRingEquiv ζ hζ.pow_eq_one)
    rw [(hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
      ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h
    change dist (a n : ℤ_[p]) (cyclotomicCharacter _ p σ.toRingEquiv).val ≤ _
    rwa [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast]
  have hnat (m : ℕ) : f (e (.ofAdd (m : ProfiniteInt₂))) = m * f (e (.ofAdd 1)) := by
    induction m with
    | zero => simp [apply_one hf]
    | succ m ih => simp [hf.2.1, ih, add_mul]
  exact tendsto_nhds_unique
    ((((hf.1.comp (he.comp continuous_ofAdd)).tendsto _).comp hfull).congr fun n => hnat _)
    (hadic.mul_const _)

end coordinates

theorem exists_compact_addSubgroup {S : Set ℚ_[p]} (hS : IsCompact S) :
    ∃ B : AddSubgroup ℚ_[p], CompactSpace B ∧ ∀ s ∈ S, s ∈ B := by
  obtain ⟨R, hR, h⟩ := hS.isBounded.subset_closedBall_lt 0 0
  exact ⟨(IsUltrametricDist.closedBall_openAddSubgroup ℚ_[p] hR).toAddSubgroup,
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 R), h⟩

variable [CompactSpace F] {k : ℕ} {G : CuspidalGraphOfGroups F k 0} {x : Fin 0 → F} (hG : ProfinitePresentationProperty G)
include hG

theorem exists_extension (hD : ∀ v, IsClosed (G.D v : Set F)) (f : ∀ v, filledH1 p (yG G v)) :
    ∃ l ∈ filledH1 p x, ∀ v (d : G.D v), l d = (f v).1 d := by
  have (v : Fin (G.r + 1)) : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (hD v).isCompact
  obtain ⟨B, _, hB⟩ := exists_compact_addSubgroup
    (isCompact_iUnion fun v => isCompact_range (f v).2.1)
  have : T2Space (Multiplicative B) := inferInstanceAs (T2Space B)
  let φ (v) : G.D v →* Multiplicative B :=
    .mk' (fun d => .ofAdd ⟨(f v).1 d, hB _ (Set.mem_iUnion.2 ⟨v, d, rfl⟩)⟩)
      fun u w => Subtype.ext ((f v).2.2.1 u w)
  have hφ (b) : φ _ (G.yD b) = 1 := Subtype.ext <| show (f _).1 (G.yD b) = 0 by
    simpa only [yG, CuspidalGraphOfGroups.yD, Equiv.apply_symm_apply] using (f (G.vx b)).2.2.2 ((G.ev _).symm ⟨b, rfl⟩)
  obtain ⟨⟨ψ, q⟩, ⟨hψ, -, h, -⟩, -⟩ := hG (Multiplicative B) φ 1
    (fun v => continuous_ofAdd.comp ((f v).2.1.subtype_mk _)) fun e => by simp [hφ]
  refine ⟨fun u => (ψ u).toAdd.1, ⟨(continuous_toAdd.comp hψ).subtype_val, by simp, (·.elim0)⟩,
    fun v d => ?_⟩
  exact congrArg (·.toAdd.1) ((h v d).trans (mul_inv_cancel_comm _ _))

theorem eq_zero_of_coboundary {l : F → ℚ_[p]} (hl : l ∈ filledH1 p x)
    (hD : ∀ v (d : G.D v), l d = 0) (c : Fin (G.r + 1) → ℚ_[p])
    (ht : ∀ e, l (G.t e) = c (G.vt e) - c (G.vo e)) (u : F) : l u = 0 := by
  obtain ⟨B, _, hB⟩ := exists_compact_addSubgroup
    ((isCompact_range hl.1).union (Set.finite_range fun v => c v - c 0).isCompact)
  have : T2Space (Multiplicative B) := inferInstanceAs (T2Space B)
  let ψ : F →* Multiplicative B :=
    .mk' (fun u => .ofAdd ⟨l u, hB _ (.inl ⟨u, rfl⟩)⟩) fun u w => Subtype.ext (hl.2.1 u w)
  let q (v) : Multiplicative B := .ofAdd ⟨c v - c 0, hB _ (.inr ⟨v, rfl⟩)⟩
  have h : (ψ, q) = (1, 1) := by
    refine (hG (Multiplicative B) 1 1 (fun _ => continuous_const) fun _ => by simp).unique
      ⟨continuous_ofAdd.comp (hl.1.subtype_mk _), Subtype.ext (sub_self (c 0)), fun v d => ?_,
        fun e => Subtype.ext ((ht e).trans ?_)⟩ ⟨continuous_const, rfl, by simp, by simp⟩
    · rw [mul_inv_cancel_comm]
      exact Subtype.ext (hD v d)
    · change _ = c (G.vt e) - c 0 + 0 + -(c (G.vo e) - c 0)
      ring
  exact congrArg (fun a : (F →* Multiplicative B) × _ => (a.1 u).toAdd.1) h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
