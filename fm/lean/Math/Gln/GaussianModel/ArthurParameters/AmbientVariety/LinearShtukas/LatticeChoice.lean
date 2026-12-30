import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.HodgeSystems
import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.TangentSeparation

set_option backward.isDefEq.respectTransparency false

namespace ArthurParameters.Carrier

open RamanujanBound Matrix Cartan Chevalley Ground Filter
open scoped MatrixGroups

variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) (w : List C.Node)

theorem integral_of_const {𝔊 : Ground} (x : 𝔊.F.K) (m : algebraMap _ _ x ∈ (𝔊.disc 𝔊.k).pow 0) : x ∈ (algebraMap 𝔊.F.O _).range := by
  obtain rfl | ne := eq_or_ne x 0; · exact zero_mem _
  obtain h | ⟨y, e⟩ := ValuationRing.isInteger_or_isInteger 𝔊.F.O x; · exact h
  obtain ⟨z, h⟩ : ∃ z : 𝔊.Δ 𝔊.k, algebraMap _ (𝔊.L 𝔊.k) z = algebraMap _ _ x := by simpa using (Disc.mem_pow _).1 m
  have u : IsUnit (algebraMap _ (𝔊.Δ 𝔊.k) y) := .of_mul_eq_one z ((𝔊.disc _).injective (by rw [map_mul, h, ← algebraMap_field, e, ← map_mul]; simp [ne]))
  obtain ⟨y, rfl⟩ : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit y).1 fun z =>
    Δ.irreducible_t.not_isUnit (isUnit_of_dvd_unit (map_dvd _ (𝔊.F.residue_eq_zero.1 z)) u)
  exact ⟨y⁻¹.1, by rw [map_units_inv, e, inv_inv]⟩

theorem scale_le_of_eq {F : Local} {N : ℕ} {g h : GL (Fin N) F.K} {M : Matrix (Fin N) (Fin N) F.O} (e : h.1 * M.map (algebraMap _ F.K) = F.ϖ • g.1) :
    (g • Lat.std F.O F.K N).scale 1 ≤ h • Lat.std F.O F.K N := Lat.scale_one_le.2 <| (MulAction.surjective g).forall.2 fun x m => by
  rw [Lat.mem_smul, inv_smul_smul, Lat.mem_std] at m
  rw [Lat.mem_smul, show F.ϖ • g • x = h • (M.map (algebraMap _ F.K) *ᵥ x) from (smul_mulVec ..).symm.trans (e ▸ (mulVec_mulVec ..).symm), inv_smul_smul, Lat.mem_std]
  choose y k using m
  exact fun i => ⟨(M *ᵥ y) i, by simp [mulVec, dotProduct, k]⟩

theorem exists_inside [HasForms] [Nonempty n] {small radius : ℕ} (roomy : 100 * (small + w.length + 1) ≤ radius) :
    ∀ᶠ r in atTop, ∀ (𝔊 : Ground) [Formal.IsLocallyFinite 𝔊.k 𝔊.p], 𝔊.r = r → 4 ≤ 𝔊.F₀.f →
      (∀ g ∈ G.scheme (𝔊.L 𝔊.k), (𝔊.disc 𝔊.k).Within (G.stride * w.length) (g⁻¹ * 𝔊.σ g) →
        ∃ γ ∈ G.points 𝔊.F.K, G.Joined (𝔊.disc 𝔊.k) small (𝔊.const _ γ) g) →
      ∃ 𝔖 : Setup G 𝔊 w, 𝔖.small = small ∧ 𝔖.radius = radius ∧ Nonempty (Inside 𝔖) := by
  have two : 2 ≤ breadth G w := by unfold breadth pad; omega
  have pos := Fintype.card_pos (α := n)
  have key (i : ℕ) (le : i ≤ 1) := eventually_embedding n (4 * breadth G w + 2 * (5 * (G.stride * radius))) (j := breadth G w * Fintype.card n + i)
    (by positivity) (by nlinarith [Nat.zero_le (G.stride * radius * Fintype.card n)])
  filter_upwards [key 0 zero_le_one, key 1 le_rfl, eventually_ge_atTop (100 * (G.stride * radius))]
  rintro _ B E large 𝔊 _ rfl four joined
  obtain ⟨Γ, Γ', p, deep⟩ := G.exists_pair (O := 𝔊.F.O) (O₀ := 𝔊.F₀.O) (e := (big n 𝔊.basisK).equivFun) (p := 𝔊.p) (D := 4)
    (ne := pow_ne_zero (100 * (G.stride * radius)) (irreducible_unif 𝔊.F.O).ne_zero)
  have : IsSmallLattice Γ' := ⟨p.cocompact', p.far⟩
  refine ⟨⟨small, joined, radius, roomy, large, four, Γ, p.toIsLattice, fun δ m γ _ h => ?_⟩, rfl, rfl,
    ⟨Γ', fun δ m => res_eq_toK δ ▸ ((p.mem_iff δ).1 m).2, fun e m g a h b ⟨M, k⟩ => ?_,
      (Linear.nonempty_hodge two four (B 𝔊 Γ' rfl four).some (E 𝔊 Γ' rfl four).some).some⟩⟩
  · have key {δ : GL n 𝔊.F.K} {l} (h : (𝔊.disc 𝔊.k).Bounded l (𝔊.const _ (γ⁻¹ * δ * γ))) (a b : n) :
        algebraMap _ _ (algebraMap _ 𝔊.F.K (𝔊.F.ϖ ^ l)) * ((𝔊.const 𝔊.k γ)⁻¹ * 𝔊.const 𝔊.k δ * 𝔊.const 𝔊.k γ).1 a b ∈ (𝔊.disc 𝔊.k).pow 0 := by
      rw [map_mul, map_mul, map_inv] at h
      rw [algebraMap_field, map_pow]; exact Disc.mul_mem _ ((Disc.map_mem_iff _ l).2 dvd_rfl) (h a b)
    refine deep.eq_one (algebraMap _ (𝔊.L 𝔊.k)) _ integral_of_const (𝔊.const _ γ) m ?_
    rintro _ (rfl | rfl); exacts [key h.1, key (by simpa [mul_assoc] using h.2)]
  obtain ⟨δ, m, e⟩ := p.near _ (inv_mem m) h b g a <| le_trans (Lat.scale_anti (a := 1) (by simp)) <| by
    rw [res_eq_toK, res_eq_toK]
    refine (scale_le_of_eq (h := e⁻¹.toGL * toK h) (M := M) ?_).trans_eq (mul_smul ..)
    rw [Units.val_mul, mul_assoc, k, map_inv, mul_smul_comm]; exact congrArg _ (e.toGL.inv_mul_cancel_left _)
  exact ⟨_, inv_mem m, by rw [map_inv, ← res_eq_toK, e, map_inv, inv_inv]⟩

end ArthurParameters.Carrier
