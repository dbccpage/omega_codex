import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.ToricScaling
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.MajorantPlaces
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Main

namespace FormsAsCovers.Infinity.Phase
open GaussianFoundations Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph Filter
open FormsAsCovers.Powers.Joint (detGL detGL_mem absDet_detGL)
open RamanujanBound.Cusp (GA)
variable {n : ℕ} [HasField n] {P : Type} [PairPlaces n P]

theorem adeleInclusion_base (r) : adeleInclusion (base n) r = adeleInclusion n r := (adeleInclusion_eq (base n) r).trans (adeleInclusion_eq n r).symm

noncomputable abbrev carry (g : GA (frank n) (Fld n)) : Pair n → Pair n := Pair.move ⟨_, restrictScalarsGL_mem n g⟩ ⟨_, detGL_mem g⟩ (absDet_detGL g)

theorem carry_inv (g) (p : Pair n) : carry g⁻¹ (carry g p) = p := Pair.ext (by simp) (by simp)

theorem val_carry (g) (p : Pair n) : (carry g p).val = p.val.comp (Powers.Joint.act g⁻¹) :=
  AddMonoidHom.ext fun _ => by simp only [Pair.val, AddMonoidHom.comp_apply, Powers.Joint.act_apply, AddMonoidHom.coprod_apply, Pair.move_chain, Pair.move_det,
    Chain.smul_val, map_inv]

theorem isPoly_iff {H : P → ℝ} : Graph.IsPoly H ↔ ∃ Δ, IsPolytope Δ ∧ (fun p : P => Δ (pair p).val) = H := by
  classical
  constructor
  · rintro ⟨s, ne, u, e⟩
    choose! φ k using fun v m => PairPlaces.exists_exponent (u v m)
    exact ⟨_, .fun_finsetSup' ne fun v _ => isPolytope_unit (φ v), funext fun p => ((e p).trans (Finset.sup'_congr ne rfl (k · · p))).symm⟩
  · rintro ⟨_, ⟨s, ne, rfl⟩, rfl⟩
    exact ⟨_, ne.image fun φ p => (pair p).val φ, Finset.forall_mem_image.2 fun φ _ =>
      add_mem ((PairPlaces.chains P).unit φ.1.val) ((PairPlaces.dets P).unit φ.2.val), fun p => by rw [Finset.sup'_image]; rfl⟩

structure IsAction (F : GA (frank n) (Fld n) → P → P) : Prop where
  pair_eq (g p) : pair (F g p) = carry g (pair p)
  inv (g) : F g⁻¹ ∘ F g = id
  scales (g) : Scales (F g) (absDet (resGL n g) ^ frank n)⁻¹

theorem exists_isAction {L : Lin} [World L] [Arith L] [NeZero n] {J : Joined L n} {S} (cov : J.IsCovariant) (r : Realises P J.numbers S) (keeps : KeepsWeak P)
    (maps : ∀ g, Set.MapsTo (carry g) S S) : ∃ F : _ → P → P, IsAction F := by
  suffices ∀ g, ∃ F : P → P, (∀ p, pair (F p) = carry g (pair p)) ∧ Scales F (absDet (resGL n g) ^ frank n)⁻¹ by
    choose F e s using this
    exact ⟨F, e, fun g => funext fun p => r.injective (by simp only [Function.comp_apply, e, carry_inv, id]), s⟩
  intro g
  obtain ⟨R, a, b⟩ := ((eventually_stretches (resGL n g)⁻¹).and (eventually_stretches (detGL n g)⁻¹)).exists
  obtain ⟨F, e, convex⟩ := r.symmetry.choose_spec a b (maps g) (fun _ _ => Chain.smul_val ..) fun _ _ => Chain.smul_val ..
  replace e (p) := (e p).1
  obtain ⟨C, le⟩ := keeps a b
  have comp (Δ : Val (Joint n) → ℝ) : (fun p : P => Δ (pair p).val) ∘ F = fun p => Δ ((pair p).val.comp (Powers.Joint.act g⁻¹)) := by
    ext p; simp only [Function.comp_apply, e, val_carry]
  refine ⟨F, e, scales_of_poly (inv_pos.2 (pow_pos (absDet_pos _) _)) (fun h => ?_) convex
    (fun p => le p _ (fun _ => by rw [e]; exact Chain.smul_val ..) fun _ => by rw [e]; exact Chain.smul_val ..) fun h => ?_⟩
  · obtain ⟨Δ, q, rfl⟩ := isPoly_iff.1 h
    exact isPoly_iff.2 ⟨_, q.comp _, (comp Δ).symm⟩
  obtain ⟨j, u, q, rfl, rfl⟩ := h.exists_prod
  choose Δ q eq using fun i => isPoly_iff.1 (q i)
  have := cov g⁻¹ (∏ i, .of (Δ i))
  simp only [map_prod, Chow.map_of _ (q _).toric, map_inv, inv_pow] at this
  simpa only [← eq, comp, r.computes fun i => (q i).toric] using (r.computes fun i => ((q i).comp _).toric).trans this

end FormsAsCovers.Infinity.Phase
