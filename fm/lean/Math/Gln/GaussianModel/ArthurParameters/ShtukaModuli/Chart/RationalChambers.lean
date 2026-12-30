import Gln.GaussianModel.ArthurParameters.ShtukaModuli.BallPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

theorem const_mem_I (D : Disc 𝔊.F.O 𝔊.F.K) [D.IsField] (t : D.t = 𝔊.F.ϖ) {g} (m : g ∈ G.points 𝔊.F.K) :
    𝔊.const 𝔊.k g ∈ G.I (𝔊.disc 𝔊.k) ↔ g ∈ G.I D := by
  have : D.Maps (𝔊.disc 𝔊.k) (algebraMap _ _) := ⟨Units.ext (by simp [← D.map_t, algebraMap_field, t]), fun c => ⟨_, algebraMap_field c⟩⟩
  rw [← G.pos_eq_one _ (const_mem m), ← G.pos_eq_one _ (G.points_le_scheme m), ← this.pos G (G.points_le_scheme m)]; rfl

theorem exists_chain {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] {D : Disc Δ L} {i} (m : i ∈ G.I D) (u μ) {j} (l : j ≤ u.length) :
    ∃ ν, (G.chain D u ν j)⁻¹ * i * G.chain D u μ j ∈ G.I D := by
  induction j with
  | zero => simpa
  | succ j ih =>
    obtain ⟨ν, p⟩ := ih (by omega)
    obtain ⟨a, i', q, e⟩ := G.exists_affineRootSL2_mul_iwahori D u[j] p (μ j)
    refine ⟨Function.update ν j a, ?_⟩
    rw [G.chain_succ _ _ _ l, G.chain_succ _ _ _ l, G.chain_congr D (μ' := ν) fun _ h => ⟨rfl, Function.update_of_ne h.ne ..⟩]
    simpa [← inv_mul_eq_of_eq_mul e, mul_assoc] using q

namespace Setup
variable (𝔖)

def Site : Type := DoubleCoset.Quotient (𝔖.Γ.subgroupOf (G.points 𝔊.F.K) : Set (G.points 𝔊.F.K))
  ((G.I (𝔊.disc 𝔊.k)).comap ((𝔊.const 𝔊.k).comp (G.points 𝔊.F.K).subtype))

variable {𝔖} in
def Site.γ (c : 𝔖.Site) : G.points 𝔊.F.K := Quotient.out c

theorem exists_site {g} (m : g ∈ G.points 𝔊.F.K) : ∃ δ ∈ 𝔖.Γ, ∃ c : 𝔖.Site, 𝔊.const _ ((δ * c.γ)⁻¹ * g) ∈ G.I (𝔊.disc 𝔊.k) := by
  let c : 𝔖.Site := DoubleCoset.mk _ _ ⟨g, m⟩
  obtain ⟨δ, p, i, q, e⟩ := (DoubleCoset.eq (a := c.γ) (b := ⟨g, m⟩)).1 c.out_eq
  exact ⟨δ, p, c, by rwa [show g = δ.1 * c.γ * i from congr($e), inv_mul_cancel_left]⟩

variable {𝔖} in
theorem Site.unique {c d : 𝔖.Site} {δ} (m : δ ∈ 𝔖.Γ) (h : 𝔊.const _ ((δ * c.γ.1)⁻¹ * d.γ.1) ∈ G.I (𝔊.disc 𝔊.k)) : c = d ∧ δ = 1 := by
  obtain rfl : c = d := c.out_eq.symm.trans (.trans ((DoubleCoset.eq (a := c.γ) (b := d.γ)).2
    ⟨⟨δ, 𝔖.lattice.le m⟩, m, (⟨δ, 𝔖.lattice.le m⟩ * c.γ)⁻¹ * d.γ, h, (mul_inv_cancel_left ..).symm⟩) d.out_eq)
  exact ⟨rfl, 𝔖.deep δ m _ c.γ.2 (by simpa [mul_assoc] using (within_of_mem h).inv.mono (Nat.zero_le _))⟩

instance : Finite 𝔖.Site := by
  obtain ⟨S, fin, sub, h⟩ := 𝔖.lattice.cocompact
  choose δ m s ms k mk e using fun c : 𝔖.Site => h _ c.γ.2
  have := fin.to_subtype
  refine .of_injective (fun c => ((⟨s c, ms c⟩ : S), GeneralLinearGroup.map (IsLocalRing.residue _) (k c))) fun c d p =>
    (Site.unique (mul_mem (m d) (inv_mem (m c))) ?_).1
  obtain ⟨p, q⟩ := Prod.mk.inj p
  rw [show (δ d * (δ c)⁻¹ * c.γ.1)⁻¹ * d.γ.1 = GeneralLinearGroup.map (algebraMap _ _) ((k c)⁻¹ * k d) by
    rw [e, e, show s c = s d from congr($p)]; simp [mul_assoc]]
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul] at q
  refine ⟨const_mem (G.map_mem_points _ (mul_mem (inv_mem (mk c)) (mk d))), fun a b => Disc.pow_anti _ (k := (1 : ℕ)) (by dsimp only; split <;> simp) ?_⟩
  generalize (k c)⁻¹ * k d = g at q
  convert ((𝔊.disc 𝔊.k).map_mem_iff 1).2 ((pow_one _).dvd.trans (map_dvd (algebraMap _ (𝔊.Δ 𝔊.k)) (𝔊.F.residue_eq_zero (c := (g.1 - 1) a b).1 ?_)))
  · simp [← algebraMap_field, Ground.const, one_apply]
  · simpa [sub_eq_zero, one_apply] using congr($q a b)

instance : Fintype 𝔖.Site := .ofFinite _

end Setup

namespace Path
variable (z : Path 𝔊.k 𝔖)

theorem exists_translate {δ} (m : δ ∈ G.points 𝔊.F.K) : ∃ y : Path 𝔊.k 𝔖, ∀ j, y.ch j = 𝔊.const _ δ * z.ch j :=
  have ⟨γ, p, q⟩ := z.near
  ⟨⟨{ z.toShtuka with frame := 𝔊.const _ δ * z.frame, scheme := mul_mem (const_mem m) z.scheme, near := ⟨_, mul_mem m p, by simpa [mul_assoc] using q⟩ },
    by simpa [Shtuka.ch, Shtuka.rel, mul_assoc] using z.frob⟩, by simp [Shtuka.ch, Shtuka.rel, mul_assoc]⟩

theorem exists_site : ∃ δ ∈ 𝔖.Γ, ∃ c : 𝔖.Site, G.Joined (𝔊.disc 𝔊.k) 𝔖.small (𝔊.const _ c.γ) (𝔊.const _ δ * z.ch 0) := by
  obtain ⟨γ, m, u, μ, l, h⟩ := 𝔖.joined (z.ch 0) (mul_mem (G.map_mem_scheme _ z.scheme) (mul_mem z.mem.1 (one_mem _))) (by
    convert ((within_σ (G.within_chain _ w z.μ w.length)).mul (within_of_mem z.mem)).inv using 1
    rw [eq_inv_mul_of_mul_eq ((z.ch_eq _).symm.trans z.frob)]; simp [Shtuka.ch, Shtuka.rel, mul_assoc])
  obtain ⟨δ, p, c, i⟩ := 𝔖.exists_site m
  obtain ⟨ν, q⟩ := exists_chain i u μ le_rfl
  exact ⟨_, inv_mem p, c, u, ν, l, by simpa [mul_assoc] using mul_mem q h⟩

end Path
end ArthurParameters.Carrier
