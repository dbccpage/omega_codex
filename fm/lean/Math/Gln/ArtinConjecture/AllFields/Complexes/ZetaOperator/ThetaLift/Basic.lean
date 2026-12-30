import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.CorrespondenceLifts
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.ConnectingMap
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Collar
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx

namespace CorrespondenceFibre₃.Valid
open Function
open Lc (IsSch)
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
variable {R G Γ 𝔾 I J B : Type} [CommRing R] [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] [AddCommGroup B] [Module R B]
  {C : CorrespondenceFibre₃ G Γ 𝔾 I} {Ψ : Sys R Γ J B} {V V' U : Subgroup 𝔾} {𝒮 : Submodule R B} {φ : 𝔾 → B} {act : Γ → J → J} {e : ℤ}
  {P : Subgroup G} {𝔎 : Fib P I} (v : C.Valid) (F : Cut.Face C.𝔉 𝔎) (w : Ψ.Valid)
include v F

protected theorem piece : (C.piece 𝔎).Valid := ⟨F.valid, v.comm⟩

include w

theorem isFace (k : ∀ s, Ψ.sub s = 𝒮) : IsFace C.𝔉 𝔎 Prod.fst (·, 1) (C.tot Ψ) ((C.piece 𝔎).tot Ψ) (schwartzOnQuotient C.V 𝒮) :=
  ⟨v.fib, F, v.tot w, (v.piece F).tot w, fun _ _ => rfl,
    fun γ => ⟨γ.1, fun _ => rfl, fun m => ⟨(⟨_, m⟩, γ.2), congrArg (Prod.map · _) (F.act ⟨_, m⟩).symm, rfl⟩⟩,
    fun γ φ => by simpa only [k] using v.act_mem_schwartzOnQuotient w γ (s := []) (φ := φ), by simp [k], by simp +contextual [k],
    fun t nb _ m => mem_null.2 (.inr ((mem_null.1 m).resolve_left nb)), fun _ _ k => mem_null.2 (.inl k)⟩

theorem isFace_cov : IsFace C.𝔉 𝔎 Prod.fst id (C.cov R Ψ.act) ((C.piece 𝔎).cov R Ψ.act) (schwartzOnQuotient C.V ⊤) :=
  have h := v.isFace F (valid_triv w) fun _ => rfl
  ⟨v.fib, F, v.cov (valid_triv w), (v.piece F).cov (valid_triv w), fun _ _ => rfl,
    fun γ => ⟨γ, fun _ => rfl, fun m => ⟨⟨_, m⟩, congrArg (Prod.map · _) (F.act ⟨_, m⟩).symm, rfl⟩⟩, fun _ => h.st _, h.sub, h.sub', h.null, h.bd⟩

theorem toFace_of (k : ∀ s, Ψ.sub s = 𝒮) {t} (m : φ ∈ (C.tot Ψ).sub t) :
    C.toFace Ψ 𝔎 (Sys.of _ t φ) = (-1 : ℤ) ^ t.length • (cob (C.onFace Ψ 𝔎 · φ) t - d (C.onFace Ψ 𝔎 t φ)) := (v.isFace F w k).conn_of m

theorem isHom_toFace (k : ∀ s, Ψ.sub s = 𝒮) : IsHom (-1) (C.toFace Ψ 𝔎) := (v.isFace F w k).isHom

end CorrespondenceFibre₃.Valid

open Lc
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  {W : Type} [AddCommGroup W] [Module R W]

theorem comm_one (a b : GA K 1) : Commute a b := Units.ext (Matrix.ext (by simp [mul_apply, mul_comm]))

theorem comm_off (a : GA K n) : ∀ u ∈ congruenceAwayFromPlaces p n S, Commute (part S a) u := by rintro _ ⟨u, -, rfl⟩; exact part_commute _ _ disjoint_compl_right _ _

theorem valid_one : (one X S O).Valid := ⟨Cut.valid_tits, fun _ _ _ => comm_one _ _⟩

theorem valid_prod {G G' I I' : Type} [Group G] [Group G'] {𝔉 : Fib G I} {𝔊 : Fib G' I'} (v : 𝔉.Valid) (w : 𝔊.Valid) : (𝔉.prod 𝔊).Valid :=
  ⟨fun _ => Prod.ext (v.act_one _) (w.act_one _), fun _ _ _ => Prod.ext (v.act_mul ..) (w.act_mul ..),
    fun _ _ e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e)),
    fun _ _ l => And.imp (v.admissibleAnti₂ (List.map_subset _ l)) (w.admissibleAnti₂ (List.map_subset _ l)),
    fun _ _ l => Or.imp (v.bd_anti (List.map_subset _ l)) (w.bd_anti (List.map_subset _ l)),
    fun γ _ k => by simpa [Function.comp_def] using And.imp (v.admissibleAct γ.1 _) (w.admissibleAct γ.2 _) k,
    fun γ _ k => by simpa [Function.comp_def] using Or.imp (v.bd_act γ.1 _) (w.bd_act γ.2 _) k⟩

theorem valid_lev : (lev n X S O).Valid :=
  ⟨valid_prod Cut.valid_fib Cut.valid_tits, fun _ _ m => Prod.ext (comm_off _ _ m.1) (comm_one _ _)⟩

theorem valid_big : (big n X S O).Valid := ⟨Cut.valid_fib, fun γ u m => by
  refine (sup_le ?_ ?_ : _ ≤ Subgroup.centralizer {levi (right n X S γ)}) m _ rfl
  · rintro _ ⟨u, -, rfl⟩ _ rfl
    exact Commute.map (x := right n X S γ) (y := (1, u)) (Prod.ext (by simp) (comm_one _ _).eq) levi
  · rintro u m _ rfl
    exact part_levi S (X.emb γ.1, γ.2) ▸ comm_off _ u m⟩

theorem face_faceFib (n0 : n ≠ 0) (b : Bool) : Cut.Face (big n X S O).𝔉 (faceFib n K b) := Cut.face_cut n0 <| by
  have k := mem_endSub (K := K) b (x := Pi.single (Fin.last n) 1)
  cases b
  · exact .inl ⟨rfl, fun e => by simp [e] at k⟩
  · exact .inr ⟨rfl, fun e => by simp [e] at k⟩

theorem valid_line : (line X S χ).Valid :=
  ⟨one_mul, mul_assoc, by simp, fun _ => IsLinearMap.isLinearMap_smul _, by simp, by simp [mul_assoc], by simp, by simp, by simp, by simp⟩

theorem valid_base : (base χ H).Valid :=
  have v : H.low.Valid := BorelIwasawa.valid_sys X
  ⟨by simp [baseAct], by simp [baseAct, mul_smul, mul_assoc], fun γ i e => Prod.ext (v.free _ _ (congrArg Prod.fst e)) (mul_eq_right.1 (congrArg Prod.snd e)),
    fun γ => (chr X S χ γ.2 • (v.lin γ.1).mk').isLinear, by intros; ext; simp, by intros; ext; simp [mul_smul, mul_assoc], by simp,
    fun _ _ ne l => v.null_anti (by simpa) (List.map_subset _ l), fun γ _ f m => Submodule.smul_mem _ _ (v.sub_act γ.1 [] f m),
    fun γ s f m => Submodule.smul_mem _ _ (by simpa [baseAct, Function.comp_def] using v.null_act γ.1 _ f m)⟩

theorem chr_part (t) : chr X S χ (part S t) = chr X S χ t := by simp [chr, cls_part, part_part]

variable (sm : IsLastVectorLevel X S χ O)
include sm

theorem IsLastVectorLevel.avg_sum {C : Set (GA K 1)} (c : IsCompact C) : ∃ T : Finset (GA K 1 ⧸ O.comap (part S)), ∀ (W : Type) [AddCommGroup W] [Module R W] (φ : _ → W),
    (∀ t ∉ C, φ t = 0) → avg X S χ O φ = ∑ x ∈ T, chr X S χ x.out • φ (part S x.out) := by
  have := QuotientGroup.discreteTopology (N := O.comap (part S)) (sm.isOpen.preimage (continuous_part S))
  refine ⟨(c.image (QuotientGroup.continuous_mk (N := O.comap (part S)))).finite_of_discrete.toFinset, fun W _ _ φ z =>
    finsum_eq_sum_of_support_subset _ fun x n => (Set.Finite.mem_toFinset _).2 ⟨_, not_imp_comm.1 (z _) (right_ne_zero_of_smul n),
      (QuotientGroup.eq.2 (by simp [part_part])).trans x.out_eq⟩⟩

theorem IsLastVectorLevel.avg_comb {φ ψ : GA K 1 → W} (a : HasCompactSupport φ) (b : HasCompactSupport ψ) (r : R) :
    avg X S χ O (r • φ + ψ) = r • avg X S χ O φ + avg X S χ O ψ := by
  obtain ⟨T, e⟩ := sm.avg_sum (a.union b)
  rw [e, e, e]
  · simp [Finset.smul_sum, Finset.sum_add_distrib, smul_comm r]
  all_goals simp +contextual [image_eq_zero_of_notMem_tsupport (f := φ), image_eq_zero_of_notMem_tsupport (f := ψ)]

theorem IsLastVectorLevel.avg_shift {φ : GA K 1 → W} (inv : ∀ u ∈ O, ∀ t, φ (t * u) = φ t) (h) :
    avg X S χ O (fun t => chr X S χ h • φ (t * part S h)) = avg X S χ O φ := finsum_eq_of_bijective (h • ·) (MulAction.bijective h) fun x => by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (O.comap (part S)) (h • x.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  simp only [e, smul_eq_mul, (comm_one h _).eq, map_mul, inv _ u.2, (chr_part _).symm.trans (sm.triv _ u.2), mul_one, mul_smul]

end ArtinAllFields.Zeta.ZetaThetaLift
