import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.ProperOnRays
noncomputable section
namespace ArtinSoluble.X.SimplicialFan
open ArtinGalois.TFan
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Group G] {act : G →* (E ≃L[ℝ] E)} {Ω S : Set E}

namespace Scale

theorem exists_weight (pr : ProperOnRays act Ω) (χ : G →* ℝ) (pos : ∀ γ, 0 < χ γ) :
    ∃ ρ : E → ℝ, (∀ x, 0 < ρ x) ∧ ∀ x ∈ Ω, ∀ γ, ∀ t > (0 : ℝ), ρ (t • act γ x) = χ γ * ρ x := by
  let R (γ : G) (x y : E) := ∃ t > (0 : ℝ), act γ x = t • y
  have one (x) : R 1 x x := ⟨1, one_pos, by rw [map_one, one_smul]; rfl⟩
  have mul {γ δ x y z} : R γ x y → R δ y z → R (δ * γ) x z := fun ⟨s, p, a⟩ ⟨t, q, b⟩ =>
    ⟨s * t, mul_pos p q, by rw [mul_smul, ← b, ← map_smul, ← a, map_mul]; rfl⟩
  have inv {γ x y} : R γ x y → R γ⁻¹ y x := fun ⟨s, p, a⟩ =>
    ⟨s⁻¹, inv_pos.2 p, by rw [eq_inv_smul_iff₀ p.ne', ← map_smul, ← a, map_inv]; exact (act γ).symm_apply_apply x⟩
  have st {γ x} (m : x ∈ Ω) (h : R γ x x) : χ γ = 1 := by
    refine (χ.isOfFinOrder (finite_powers.1 ((pr.2 {x} (by simpa) isCompact_singleton).subset ?_))).eq_one (pos γ).le
    rintro _ ⟨n, rfl : γ ^ n = _⟩
    refine ⟨x, rfl, x, rfl, ?_⟩
    induction n with
    | zero => rw [pow_zero]; exact one x
    | succ n ih => rw [pow_succ]; exact mul h ih
  let s : Setoid E := ⟨fun x y => ∃ γ, R γ x y, fun x => ⟨1, one x⟩, fun ⟨_, h⟩ => ⟨_, inv h⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, mul h k⟩⟩
  choose c hc using show ∀ x, ∃ γ, R γ (Quotient.mk s x).out x from Quotient.mk_out
  refine ⟨fun x => χ (c x), fun _ => pos _, fun x m γ t p => ?_⟩
  have r : R γ x (t • act γ x) := ⟨t⁻¹, inv_pos.2 p, (inv_smul_smul₀ p.ne' _).symm⟩
  have k := hc (t • act γ x)
  rw [← Quotient.sound (s := s) ⟨γ, r⟩] at k
  have := st m (mul (inv (mul k (inv r))) (hc x))
  rwa [map_mul, map_inv, mul_inv_eq_one₀ (pos _).ne', map_mul, map_inv, eq_inv_mul_iff_mul_eq₀ (pos _).ne', eq_comm] at this

variable {ρ : E → ℝ} (pos : ∀ x, 0 < ρ x) (g : List E)
include pos

theorem comb_map (P : ℝ → Prop) (h : ∀ a, P a → ∀ b, 0 < b → P (a * b)) (x : E) :
    (∃ w : _ → ℝ, (∀ i, P (w i)) ∧ x = ∑ i, w i • (g.map fun v => ρ v • v).get i) ↔ ∃ w : _ → ℝ, (∀ i, P (w i)) ∧ x = ∑ i, w i • g.get i := by
  let e := finCongr (g.length_map fun v => ρ v • v)
  constructor <;> rintro ⟨w, p, rfl⟩
  · exact ⟨fun i => w (e.symm i) * ρ (g.get i), fun i => h _ (p _) _ (pos _), Fintype.sum_equiv e _ _ fun i => by simp [e, mul_smul]⟩
  · exact ⟨fun i => w (e i) * (ρ (g.get (e i)))⁻¹, fun i => h _ (p _) _ (inv_pos.2 (pos _)),
      Fintype.sum_equiv e.symm _ _ fun i => by simp [e, mul_smul, (pos _).ne']⟩

theorem cone_map : coneOf (g.map fun v => ρ v • v) = coneOf g := Set.ext (comb_map pos g (0 ≤ ·) fun _ a _ b => mul_nonneg a b.le)
theorem open_map : openConeOf (g.map fun v => ρ v • v) = openConeOf g := Set.ext (comb_map pos g (0 < ·) fun _ a _ => mul_pos a)

theorem simplicialFan_smul (o : OpenCone Ω) {F} (h : IsSimplicialFan Ω F) : IsSimplicialFan Ω (List.map (fun v => ρ v • v) '' F) where
  gens := Set.forall_mem_image.2 fun g m => by
    obtain ⟨ne, li, mem⟩ := h.gens g m
    refine ⟨by simpa, ?_, List.forall_mem_map.2 fun v m => o.2.2.2.2.1 v (mem v m) _ (pos v)⟩
    refine (congrArg (fun v : _ → E => LinearIndependent ℝ v) (funext fun i => ?_)).mp
      ((li.units_smul fun i => .mk0 _ (pos (g.get i)).ne').comp _ (finCongr (g.length_map fun v => ρ v • v)).injective)
    simp
  face := Set.forall_mem_image.2 fun g m l k lt => ⟨_, h.face g m (by simpa using l) k (by simpa using lt), (List.eraseIdx_map ..).symm⟩
  cover x m := by
    obtain ⟨g, ⟨m, c⟩, u⟩ := h.cover x m
    refine ⟨_, ⟨⟨g, m, rfl⟩, (open_map pos g).ge c⟩, ?_⟩
    rintro _ ⟨⟨k, m, rfl⟩, c⟩
    rw [u k ⟨m, (open_map pos k).le c⟩]
  locfin x m := (h.locfin x m).imp fun N => .imp_right fun f => (f.image (List.map fun v => ρ v • v)).subset <| by
    rintro _ ⟨⟨g, m, rfl⟩, c⟩
    exact ⟨g, ⟨m, cone_map pos g ▸ c⟩, rfl⟩

end Scale

theorem fan_of_unimodular {𝒱 : Set (Set E)} (o : OpenCone Ω) (pr : ProperOnRays act Ω) (adm : AdmCover act Ω 𝒱)
    (h : ∀ a : G →* (E ≃L[ℝ] E), ProperOn a Ω → AdmCover a Ω 𝒱 → (∀ γ, |LinearMap.det (a γ).toLinearEquiv.toLinearMap| = 1) →
      ∃ F, IsSimplicialFan Ω F ∧ ArtinGalois.TFan.Inv a F ∧ FanSubordinate F 𝒱) : ∃ F, IsSimplicialFan Ω F ∧ ArtinGalois.TFan.Inv act F ∧ FanSubordinate F 𝒱 := by
  have ⟨_, _, ⟨x₀, m₀⟩, z, sm, _⟩ := o
  have : Nontrivial E := ⟨x₀, 0, ne_of_mem_of_not_mem m₀ z⟩
  obtain ⟨χ, p, det⟩ : ∃ χ : G →* ℝ, (∀ γ, 0 < χ γ) ∧ ∀ γ, χ γ ^ Module.finrank ℝ E = |LinearMap.det (act γ).toLinearMap| := by
    let d : G →* ℝ := LinearMap.det.comp (.comp ⟨⟨fun e : E ≃L[ℝ] E => e.toLinearMap, rfl⟩, fun _ _ => rfl⟩ act)
    exact ⟨⟨⟨fun γ => |d γ| ^ (Module.finrank ℝ E : ℝ)⁻¹, by simp⟩, fun _ _ => by simp [Real.mul_rpow]⟩,
      fun γ => Real.rpow_pos_of_pos (abs_pos.2 (d.toHomUnits γ).ne_zero) _, fun γ => Real.rpow_inv_natCast_pow (abs_nonneg _) Module.finrank_pos.ne'⟩
  have q (γ) := inv_pos.2 (p γ)
  obtain ⟨a, ha⟩ : ∃ a : G →* (E ≃L[ℝ] E), ∀ γ x, a γ x = (χ γ)⁻¹ • act γ x := by
    refine ⟨.mk' (fun γ => (act γ).trans (LinearEquiv.smulOfNeZero ℝ E _ (q γ).ne').toContinuousLinearEquiv) fun γ δ => ?_, fun _ _ => rfl⟩
    ext x
    change (χ (γ * δ))⁻¹ • act (γ * δ) x = (χ γ)⁻¹ • act γ ((χ δ)⁻¹ • act δ x)
    rw [map_smul, map_mul, map_mul, mul_inv, mul_smul]; rfl
  have mem (γ x) (m : x ∈ Ω) : a γ x ∈ Ω := ha γ x ▸ sm _ (pr.1 γ x m) _ (q γ)
  have im (γ V) (m : V ∈ 𝒱) : act γ '' V = a γ '' V := by
    apply subset_antisymm <;> rintro _ ⟨x, k, rfl⟩
    exacts [⟨_, (adm.1 V m).2.2 x k _ (p γ), by simp [ha, (p γ).ne']⟩, ⟨_, (adm.1 V m).2.2 x k _ (q γ), by simp [ha]⟩]
  obtain ⟨F, fan, inv, sub⟩ := h a
    ⟨mem, fun K s c => (pr.2 K s c).subset fun γ ⟨y, ⟨x, m, e⟩, k⟩ => ⟨x, m, y, k, _, p γ, by rw [← e, ha, smul_inv_smul₀ (p γ).ne']⟩⟩
    ⟨adm.1, fun γ V m => im γ V m ▸ adm.2.1 γ V m, adm.2.2⟩ fun γ => by
      rw [show (a γ).toLinearMap = (χ γ)⁻¹ • (act γ).toLinearMap from LinearMap.ext (ha γ), LinearMap.det_smul, abs_mul, ← det, abs_pow, abs_of_pos (q γ),
        ← mul_pow, inv_mul_cancel₀ (p γ).ne', one_pow]
  obtain ⟨ρ, pos, hρ⟩ := Scale.exists_weight pr χ p
  have e (γ) {g v} (m : g ∈ F) (k : v ∈ g) : act γ (ρ v • v) = ρ (a γ v) • a γ v := by
    rw [ha, hρ v ((fan.gens g m).2.2 v k) γ _ (q γ), mul_comm, mul_smul, smul_inv_smul₀ (p γ).ne', map_smul]
  have el (γ) {g} (m : g ∈ F) : (g.map fun v => ρ v • v).map (act γ) = (g.map (a γ)).map fun v => ρ v • v := by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun _ => e γ m
  have back {g : List E} (m : ∀ v ∈ g, v ∈ Ω) : (g.map fun v => ρ v • v).map (fun v => (ρ v)⁻¹ • v) = g := by
    refine List.map_map.trans ((List.map_congr_left fun v k => ?_).trans g.map_id)
    have := hρ v (m v k) 1 _ (pos v)
    rw [map_one, map_one, one_mul] at this
    exact (congrArg (fun t : ℝ => t⁻¹ • ρ v • v) this).trans (inv_smul_smul₀ (pos v).ne' v)
  refine ⟨_, Scale.simplicialFan_smul pos o fan, ⟨fun γ => ?_, fun γ => ?_⟩, ?_⟩ <;> rintro _ ⟨g, m, rfl⟩
  · obtain ⟨k, n, perm⟩ := inv.1 γ g m
    exact ⟨_, ⟨k, n, rfl⟩, el γ m ▸ perm.map _⟩
  · refine fun perm => List.forall_mem_map.2 fun v k => ?_
    have s := (fan.gens g m).2.2
    have := perm.map fun v => (ρ v)⁻¹ • v
    rw [el γ m, back s, back (List.forall_mem_map.2 fun v k => mem γ v (s v k))] at this
    rw [e γ m k, inv.2 γ g m this v k]
  · rw [Scale.cone_map pos]; exact sub g m

end ArtinSoluble.X.SimplicialFan
