import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.LocalForms
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Star
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K : Fld E} [B.Over K.G] {ι R R' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {X S₀ S T : K.Lev}
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {N : Subgroup G} {𝔈 : Edge p G} {d : G →* Multiplicative ℤ_[p]} (m : An.Two.Maps 𝔈 R d)

variable (d x) in
def twoRep (π : K.G →* G) : MatRep K.G ι (𝕀 R G) :=
  (universalTwist K.ε π x).twist ((Units.map (algebraMap R⟦X⟧ (𝕀 R G)).toMonoidHom).comp ((onePow R).comp (d.comp π)))⁻¹

theorem twoRep_map (π : K.G →* G) : (twoRep x d π).map (An.Two.Aux.tw R d) = universalTwist K.ε π x := MonoidHom.ext fun g => Matrix.ext fun i l => by
  change An.Two.Aux.tw R d (algebraMap R⟦X⟧ (𝕀 R G) (onePow R (d (π g)))⁻¹.1 * universalTwist K.ε π x g i l) = _
  simp only [Tr.universalTwist_apply_eq_of_mul_onePow, map_mul (An.Two.Aux.tw R d), An.Two.Aux.tw_alg, An.Two.Aux.tw_of, ← mul_assoc]
  rw [← map_mul, Units.inv_mul, map_one, one_mul]

theorem Tr.xi_auto {Λ A A' : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing A] [CommRing A'] {φ : Λ →+* Λ} (bij : Function.Bijective φ)
    {ρ ρ' : MatRep K.G ι Λ} (r : ρ.map φ = ρ') (h : ρ'.IsRep Λ T.set) (ne : (tames T).Nonempty) (f : Λ →+* A) (g : Λ →+* A') (a : A' →+* A)
    (sq : ∀ x, a (g x) = f (φ x)) (c : Conds B K ι A') (cy : ∀ v, IsCond f (cpt ρ' v) (c.map a v)) {u θ b} (hu : IsUnit u)
    (e : θ = f u * b * xi f ρ' T (c.map a)) : ∃ w, IsUnit w ∧ θ = f w * b * a (xi g ρ T c) := by
  subst r
  have rep : ρ.IsRep Λ T.set := by
    let e := RingEquiv.ofBijective φ bij
    have := IsLocalHom.of_surjective e.symm.toRingHom e.symm.surjective
    convert h.localHom e.symm.toRingHom
    ext g i l; exact (e.symm_apply_apply _).symm
  have := IsLocalHom.of_surjective _ bij.2
  obtain ⟨w, k⟩ := xi_map (B := B) rep ne φ
  refine ⟨_, hu.mul w.isUnit, ?_⟩
  rw [e, k _ f (c.map a) fun v => (cy v).cycle, map_xi, show a.comp g = f.comp φ from RingHom.ext sq, map_mul]
  ring

theorem sim_two (h : Small T x) (π : T.LevelClassGroup →ₜ* G) (hN : localIn (π.comp T.toCl) (pPlaces p) ≤ N) (c : Conds B K ι (An.Two 𝔈 R))
    (supp : ∀ v i a, Supp N (m.mc (c v i a)))
    (pos : ∀ v, IsPos t ((algebraMap R _).comp j) (inc R G) (cpt (universalTwist K.ε (π.comp T.toCl).toMonoidHom x) v) (c.map m.mc v)) :
    Sim N (push _ π (Xi B t j x T)) (m.mc (xi (An.Two.of 𝔈 R) (twoRep x d (π.comp T.toCl).toMonoidHom) T c)) := by
  obtain ⟨u, b, hu, hb, s, e⟩ := Tr.sim_xi h π hN (c.map m.mc) supp pos
  obtain ⟨w, hw, k⟩ := Tr.xi_auto B (An.Two.Aux.tw_bij R d) (twoRep_map (x := x) (π.comp T.toCl).toMonoidHom) (Tr.isRep_universalTwist_of_small h π) h.tame
    (inc R G) (An.Two.of 𝔈 R) m.mc (fun a => by rw [m.mc_of, An.Two.Aux.tw]) c (fun v => (pos v).toIsCond) hu e
  exact ⟨w, b, hw, hb, s, k⟩

theorem Sim.two (hd : ∀ g, ((d g).toAdd : ℚ_[p]) = (𝔈.ℓ g).toAdd) (gen : ∀ g, ∃ h ∈ N, d h = d g) (hN : 𝔈.D ≤ N) (cl : IsClosed (N : Set G))
    (sat : ∀ g, g ^ p ∈ N → g ∈ N) {θ Ξ} (h : Sim N (m.mc θ) (m.mc Ξ)) (γ : G →ₜ* Multiplicative ℤ_[p]) (hγ : ∀ g ∈ N, γ g = 1)
    (prim : IsPrimitive (push _ γ (m.mc Ξ))) :
    ∃ u a b, IsUnit u ∧ b * θ = An.Two.of 𝔈 R u * a * Ξ ∧ ∀ e ∈ [a, b], IsUnit (m.mc e) ∧ Supp N (m.mc e) := by
  have := IsFiniteZpModule.subgroup N cl
  obtain ⟨ρ, hρ⟩ := Tr.exists_retraction cl sat
  obtain ⟨l, un, su, lin, nat⟩ := Tr.exists_form ρ hρ γ hγ prim
  have mc (a) : m.mc (An.Two.of 𝔈 R a) = inc R G (An.Two.Aux.tw R d a) := m.mc_of a
  have sur := (An.Two.Aux.tw_bij R d).2
  let C := (push (𝕆 R) (Tr.incl N)).range
  have lin' (b) (k : b ∈ C) := lin b (Tr.supp_iff.2 k)
  have alg (a : R⟦X⟧) : inc R G (algebraMap _ _ a) ∈ C := by rw [inc, mapCoeff_algebraMap]; exact C.algebraMap_mem _
  have c₁ (a : R⟦X⟧) : m.mc (An.Two.of 𝔈 R (algebraMap _ _ a)) ∈ C := by rw [mc, An.Two.Aux.tw_alg]; exact alg a
  have c₂ {g} (k : g ∈ 𝔈.D) : m.mc (An.Two.of 𝔈 R (Iwasawa.of _ g - 1)) ∈ C := by
    simp only [mc, map_sub, map_one, An.Two.Aux.tw_of, map_mul]
    exact sub_mem (mul_mem (alg _) ⟨Iwasawa.of _ ⟨g, hN k⟩, (push_of ..).trans (mapCoeff_of ..).symm⟩) (one_mem _)
  have lift : ∀ x, ∃ y, m.mc y = l (m.mc x) := by
    refine Tr.exists_lift_ring m.mc C.toSubring l lin' ((An.Two.Aux.diagonalIdeal 𝔈 R).map (An.Two.of 𝔈 R))
      (Bdry.isAdicComplete (I := An.Two.Aux.diagonalIdeal 𝔈 R) (An.Two.Aux.elt 𝔈 R) (IsNoetherian.noetherian _))
      (Ideal.map_le_of_le_comap (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_))) ?_ fun x => ?_
    · rintro _ ⟨a, k, rfl⟩
      exact Ideal.subset_span ⟨Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ k)), c₁ (algebraMap R _ a)⟩
    · rintro _ ⟨g, k, rfl⟩
      exact Ideal.subset_span ⟨Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (of_sub_one_mem_augIdeal k)), c₂ k.1⟩
    · rw [Ideal.map_map, show m.mc.comp (An.Two.of 𝔈 R) = (inc R G).comp (An.Two.Aux.tw R d) from RingHom.ext mc]
      exact An.Two.Aux.map_mc R hd
    obtain ⟨i, e, a, n, k⟩ : ∃ i, An.Two.of 𝔈 R (An.Two.Aux.elt 𝔈 R) * i = 1 ∧ ∃ (a : _) (n : ℕ),
        x - An.Two.of 𝔈 R a * i ^ n ∈ (An.Two.Aux.diagonalIdeal 𝔈 R).map (An.Two.of 𝔈 R) := ⟨_, Bdry.T_mul_inv (An.Two.Aux.diagonalIdeal 𝔈 R) _, Bdry.approx_one x⟩
    obtain ⟨y, hy⟩ : ∃ y, l (m.mc (An.Two.of 𝔈 R a)) = m.mc (An.Two.of 𝔈 R y) := by simp only [mc]; exact sur.exists.1 (nat _ (𝕆.of R) _)
    refine ⟨_, An.Two.of 𝔈 R y * i ^ n, k, (((IsUnit.of_mul_eq_one _ e).pow n).map m.mc).mul_left_cancel ?_⟩
    have c (y) : An.Two.of 𝔈 R (An.Two.Aux.elt 𝔈 R) ^ n * (y * i ^ n) = y := by rw [mul_left_comm, ← mul_pow, e, one_pow, mul_one]
    rw [← lin', ← map_mul, ← map_mul, c, c, hy]
    rw [map_pow, map_mul, map_mul]
    exact pow_mem (mul_mem (c₁ _) (c₂ 𝔈.γ_mem)) n
  obtain ⟨u, β, hu, hβ, s, e⟩ := h
  obtain ⟨u, rfl⟩ := sur u
  obtain ⟨u, rfl⟩ := (IsLocalHom.of_surjective _ sur).1 _ hu
  obtain ⟨b, hb⟩ := lift Ξ
  obtain ⟨a, ha⟩ := lift (An.Two.of 𝔈 R u⁻¹.1 * θ)
  have sa : Supp N (m.mc a) := ha ▸ su _
  rw [← mc] at e
  rw [map_mul, e, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, u.inv_mul, map_one, map_one, one_mul, lin _ s] at ha
  refine ⟨u, a, b, u.isUnit, m.mc_injective hd ?_, List.forall_mem_cons.2 ⟨⟨ha ▸ hβ.mul un, sa⟩, List.forall_mem_singleton.2 (hb ▸ ⟨un, su _⟩)⟩⟩
  simp only [map_mul, ha, hb, e]; ring

end ArtinAllFields.EF.MC
