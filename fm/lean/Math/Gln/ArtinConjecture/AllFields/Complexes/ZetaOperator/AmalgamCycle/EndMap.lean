import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.CoefficientPairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.AlexanderWhitney
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.LeviCoefficients
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
open scoped TensorProduct
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {a : GA K n × GA K 1} {T : Set (Fin (n + 1))} {f : GA K n → H.W}

theorem pairing_of (m : f ∈ H.atLat a) {s φ} (k : φ ∈ (cover X S χ a T).sub s) : pg H f ((cover X S χ a T).of s φ) = Sys.of _ s fun z => φ z.2 • f z.1 := by
  rw [pg, (isMap_pairing m).map_of k, List.map_id]

theorem smul_mem_mir_sub_of_mem_cover_sub (m : f ∈ H.atLat a) {s φ} (ne : s ≠ []) (k : φ ∈ (cover X S χ a T).sub s) : (fun z => φ z.2 • f z.1) ∈ (H.mir χ a T).sub s := by
  simpa only [List.map_id] using (isMap_pairing m).sub s ne φ k

theorem pg_inc_comm (m : f ∈ H.atLat a) (x : (cover X S χ a T).Ch) : pg H f (inc _ (cover X S χ a .univ) x) = inc _ _ (pg H f x) := by
  have i : (H.mir χ a T).IsMap (H.mir χ a .univ) id id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl,
    fun s _ => by by_cases h : AmalgamFibre.Ok X S a T s; simp [h, admissible_univ h]; simp [h], by simp⟩
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s φ k =>
    by_cases ne : s = []; simp [ne]
    rw [inc_of k, pairing_of m k, pairing_of m (sub_univ _ k), i.map_of (smul_mem_mir_sub_of_mem_cover_sub m ne k), List.map_id]; rfl

def toOne (h : GA K 1) : (unitSys X S χ).Ch →ₗ[R] (X.one S χ).Ch := Sys.map _ _ .plain (· • point (n := 0) X S χ (1, h))

theorem point_mem (c : IsChar p S fun _ : Fin 1 => χ) (a : GA K n × GA K 1) : point X S χ a ∈ X.ps R S fun _ : Fin 1 => χ := by
  convert End.delta_mem (X := X) c a.2 using 1
  ext t; simp only [point, End.delta, eq_comm (b := (a.2 : End.Lat p S)), QuotientGroup.eq]; exact if_congr .rfl rfl rfl

theorem isMap_toOne (c : IsChar p S fun _ : Fin 1 => χ) (h) : (unitSys X S χ).IsMap (X.one S χ) Subtype.val .plain (· • point (n := 0) X S χ (1, h)) :=
  ⟨fun _ _ => Vx.ext rfl (Set.image_empty _).symm, fun _ _ => ⟨by simp [add_smul], by simp [mul_smul]⟩, fun u _ _ x _ => by
    ext t
    simp only [Side.sys_ρ, Pi.smul_apply, point, Lat.fixes_iff (fixes_one.2 u.2)]
    split_ifs <;> simp [toH, X.cls_emb]; ring, fun _ _ _ _ => Submodule.smul_mem _ _ (point_mem c _), by simp⟩

theorem exists_endMap (h : H.Ok χ) (κ : X.KroneckerData R) (b) : ∃ (c : Rˣ) (F : Module.End R (H.low.Ch ⊗[R] (X.one S χ).Ch)), Htpy R 0 F id ∧
    ∀ a, ∃ G : (H.mir χ a {endPos n b}).Ch →ₗ[R] _, Htpy R (-(deg K * n : ℕ)) (H.endMap χ b ∘ₗ H.mirrorChainMap χ a {endPos n b} _) G ∧
      ∀ e, IsSec S χ a _ κ e → ∀ f ∈ H.atLat a, ∀ s (w : (unitSys X S χ).Ch), G (pg H f (sl e s (c.val • w))) = F (Sys.of _ s f ⊗ₜ toOne a.2 w) := by
  obtain ⟨c, hc⟩ := toLevi_mirrorChainMap h κ b
  obtain ⟨F, hF, ez⟩ := exists_alexanderWhitney_eilenbergZilber (Φ := H.low) (Ψ := X.one S χ) X.valid_sys X.valid_sys
  obtain ⟨v, aw, eq⟩ := h.kunneth
  refine ⟨c⁻¹, F, hF, fun a => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ₗ (H.mir χ a {endPos n b}).cap _ AmalgamVertex.levi (deg K * n) (H.valCap χ a κ) := ⟨_, rfl⟩
  refine ⟨c.val • G, (((hc a).left eq.1).cast (add_zero _)).congr fun x => by simp [hG, Side.endMap], fun e he f m s w => ?_⟩
  have o t x : toOne a.2 ((unitSys X S χ).of t x) = Sys.of _ (t.map .plain) (x • point X S χ a) := (isMap_toOne h.toIsChar a.2).map_of trivial
  let A : List (CoveringVertex n K) → _ := AlexanderWhitney fun t u => H.low.of (t.map Prod.fst) f ⊗ₜ[R] toOne a.2 (gen X S χ u)
  have u : IsTwistedInvariantCochain X S χ A := ⟨rfl, fun u k r => (map_alexanderWhitney₂ (DistribSMul.toAddMonoidHom _ (χ (toH S u) : R)) _ _).trans <| by
    simp only [AW_list_map, DistribSMul.toAddMonoidHom_apply, ← TensorProduct.tmul_smul, ← map_smul, uInv_gen.inv u k, List.map_map]; rfl⟩
  have key r : G (pg H f (e r)) = A r := by
    rw [← he.sec _ A rfl u.inv]
    induction e r using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t φ k =>
      by_cases ne : t = []; simp only [ne, Sys.of_nil, map_zero]
      refine .trans ?_ ((u.toInv h.lev).C_of h.lev k).symm
      have z : H.valCap χ a κ (t.drop (t.length - (deg K * n + 1))) (fun z => φ z.2 • f z.1) =
          fun z => ((val S a κ (t.drop (t.length - (deg K * n + 1))) φ : R) • point X S χ a) z.2 • f z.1 := by
        ext1 z; simp only [Hyp.valCap]
        rw [val_vec h.lev κ ((valid_cov h.lev).sub_anti (by have := List.length_pos_of_ne_nil ne; simp; omega) (List.drop_subset _ _) k),
          smul_comm, smul_smul]; rfl
      rw [pairing_of m k, hG, LinearMap.comp_apply, (Hyp.isCocycle_valCap χ a _ κ h).cap_of (H.mir_valid_of_isLev χ a _ h.lev) v (smul_mem_mir_sub_of_mem_cover_sub m ne k), z,
        aw _ f m.1 _ (Submodule.smul_mem _ _ (point_mem h.toIsChar a))]
      simp only [cupCoveringVertex, cup, A, End.alexanderWhitney_eq_sum₂, Finset.smul_sum, ← TensorProduct.tmul_smul, ← map_smul]
      simp only [gen, of_one, o, List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl
  simp only [map_smul, LinearMap.smul_apply, smul_smul, Units.inv_mul, Units.mul_inv, one_smul]
  induction w using Sys.Ch.ind with
  | add x y a b => simp only [map_add, TensorProduct.tmul_add, a, b]
  | of t x _ =>
    rw [(sec_uInv h.lev he).sl_of, ← of_one]
    simp only [map_smul, TensorProduct.tmul_smul, map_eilenbergZilber₂, key, o, one_smul]
    rw [ez _ _ f m.1 _ (point_mem h.toIsChar a)]
    conv_rhs => rw [← s.map_id, eilenbergZilber_list_map]
    simp only [A, AW_list_map, gen, o, one_smul, List.map_map]; rfl

end ArtinAllFields.Zeta.AmalgamCycle
