import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion

open scoped NumberField Matrix TensorProduct Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace GaloisComparison
variable {m l : ℕ} [Fact l.Prime] {H : Subgroup G}

theorem fld_of_nhds {S : Set G} (h : S ∈ 𝓝[H] (1 : G)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → g ∈ S := by
  obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨N, hN, h⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU
  exact ⟨N, hN, fun g a b => hs ⟨h b, a⟩⟩

theorem loc_ker {ρ : Rep m (Ol l)} (h : IsRep H ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → red ρ g = 1 := by
  have hc := h.2.continuousWithinAt H.one_mem
  have h1 : (gen ρ 1).val = 1 := by rw [h.1.gen.one]; rfl
  have hU : {X : Matrix (Fin m) (Fin m) (Ql l) | ∀ i j, ‖X i j - (1 : Matrix _ _ (Ql l)) i j‖ < 1}
      ∈ nhds (gen ρ 1).val := by
    refine IsOpen.mem_nhds ?_ (by simp [h1])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨N, hN, hs⟩ := fld_of_nhds (hc hU)
  refine ⟨N, hN, fun g hg hg' => ?_⟩
  ext i j
  have h2 : (ρ g).val i j - (1 : Matrix _ _ (Ol l)) i j ∈ IsLocalRing.maximalIdeal (Ol l) := by
    rw [Valuation.mem_maximalIdeal_iff]
    have := hs g hg hg' i j
    rw [← PadicAlgCl.valuation_coe] at this
    convert (show _ < (1 : NNReal) from by exact_mod_cast this) using 2
    by_cases hij : i = j <;> simp [gen, Matrix.one_apply, hij]
  have h3 := (IsLocalRing.residue_eq_zero_iff _).2 h2
  rw [map_sub, sub_eq_zero] at h3
  simpa [red, Matrix.one_apply, apply_ite] using h3

theorem flag_ker (hm : 1 ≤ m) {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (h : IsRep H ρ)
    (hF : Flag H ρ χ) (hn : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ H, χ g ^ n = 1) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → χ g = 1 := by
  obtain ⟨n, hn, hp⟩ := hn
  obtain ⟨hχ, X, hX⟩ := hF
  let o : Fin m := ⟨0, hm⟩
  let f : G → Ql l := fun g => (X.val * (gen ρ g).val * X⁻¹.val) o o
  have hf : ∀ g ∈ H, f g = χ g := fun g hg => by simpa [f, o] using (hX g hg).2 o
  have hc : ContinuousOn f H :=
    (by fun_prop : Continuous fun Y : Matrix (Fin m) (Fin m) (Ql l) =>
      (X.val * Y * X⁻¹.val) o o).comp_continuousOn h.2
  have hfin : {c : Ql l | c ^ n = 1 ∧ c ≠ 1}.Finite := by
    classical
    refine (Polynomial.nthRoots n (1 : Ql l)).toFinset.finite_toSet.subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hn] using hc.1
  obtain ⟨N, hN, hs⟩ := fld_of_nhds (hc.continuousWithinAt H.one_mem
    (hfin.isClosed.isOpen_compl.mem_nhds (by simp [hf 1 H.one_mem, hχ.one])))
  refine ⟨N, hN, fun g a b => Units.ext (by_contra fun e => hs g a b ⟨?_, ?_⟩)⟩
  · rw [hf g a]; simpa using congrArg Units.val (hp g a)
  · rw [hf g a]; exact e

theorem flag_one {H' : Subgroup G} {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (hF : Flag H ρ χ)
    (hH : H' ≤ H) (h1 : ∀ g ∈ H', χ g = 1) : Flag H' ρ 1 := by
  obtain ⟨-, X, hX⟩ := hF
  exact ⟨fun _ _ _ _ => by simp, X, fun g hg => by simpa [h1 g hg] using hX g (hH hg)⟩

theorem prop72_triv {W : World m} (h : TrivialResidualLiftGeometry W) (k : Fld) (P : Ideal Zb) (ρ ρ' : Rep m (Ol l))
    (a1 : FiniteDimensional ℚ k) (a2 : P.IsMaximal) (a3 : AutomorphyLiftingStatement.loc k P ≤ Gal (cyc l))
    (a4 : IsRep (AutomorphyLiftingStatement.loc k P) ρ) (a5 : IsRep (AutomorphyLiftingStatement.loc k P) ρ')
    (a6 : ∀ g ∈ AutomorphyLiftingStatement.loc k P, red ρ g = 1) (a7 : ∀ g ∈ AutomorphyLiftingStatement.loc k P, red ρ' g = 1)
    (a8 : Flag (AutomorphyLiftingStatement.loc k P) ρ 1) (a9 : Flag (AutomorphyLiftingStatement.loc k P) ρ' 1) : W.sim l k P ρ ρ' := by
  obtain ⟨E, T, _, _, x₁, x₂, hE, hs⟩ := h l k P ρ ρ' a1 a2 a3 a4 a5 a6 a7 a8 a9
  refine hs (LiftingRingComputation.prop72Bar E (Ql l) T x₁ x₂ fun E' hE' => ?_)
  obtain ⟨O, _, _, _, j, ε, Z, _, _, S, _, π, f, z₁, z₂, -, -, b1, b2, b3, b4, b5, b6, b7, b8⟩ :=
    hE E' hE'
  obtain ⟨-, -, 𝔭, p1, p2, p3⟩ :=
    LiftingRingComputation.prop72 (AutomorphyLiftingStatement.loc k P) O m (l : O) ε Z S (RingHom.ker π) f b1 b2 b3 b4 b6
  exact ⟨𝔭.map π, Ideal.map_isPrime_of_surjective b5 p2, Ideal.map_le_iff_le_comap.2 (b7 ▸ p3 z₁),
    Ideal.map_le_iff_le_comap.2 (b8 ▸ p3 z₂)⟩

theorem prop72_of {m : ℕ} {W : World m} {Q : ℕ → ℕ} (hm : 1 ≤ m) (L : Local' W Q) :
    ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) ρ ρ' χ χ', FiniteDimensional ℚ k →
    P.IsMaximal → IsRep (AutomorphyLiftingStatement.loc k P) ρ → IsRep (AutomorphyLiftingStatement.loc k P) ρ' →
    Iso (AutomorphyLiftingStatement.loc k P) (red ρ) (red ρ') → Flag (AutomorphyLiftingStatement.loc k P) ρ χ → Flag (AutomorphyLiftingStatement.loc k P) ρ' χ' →
    (∃ n : ℕ, 0 < n ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, χ g ^ n = 1) →
    (∃ n : ℕ, 0 < n ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P, χ' g ^ n = 1) → W.sim l k P ρ ρ' := by
  intro l _ k P ρ ρ' χ χ' hk hP r r' e F F' n n'
  obtain ⟨N₁, f₁, h₁⟩ := loc_ker r
  obtain ⟨N₂, f₂, h₂⟩ := loc_ker r'
  obtain ⟨N₃, f₃, h₃⟩ := flag_ker hm r F n
  obtain ⟨N₄, f₄, h₄⟩ := flag_ker hm r' F' n'
  have fc := fd_cyc (Fact.out : l.Prime).pos
  let k' : Fld := k ⊔ (cyc l ⊔ (N₁ ⊔ (N₂ ⊔ (N₃ ⊔ N₄))))
  have fk : FiniteDimensional ℚ k' := fd_sup hk (fd_sup fc (fd_sup f₁ (fd_sup f₂ (fd_sup f₃ f₄))))
  have hle : AutomorphyLiftingStatement.loc k' P ≤ AutomorphyLiftingStatement.loc k P := loc_mono le_sup_left
  have hg : ∀ g ∈ AutomorphyLiftingStatement.loc k' P, g ∈ Gal (cyc l) ∧ g ∈ Gal N₁ ∧ g ∈ Gal N₂ ∧ g ∈ Gal N₃ ∧
      g ∈ Gal N₄ := fun g hg => by
    have := loc_le hg
    simp only [k', mem_Gal_sup] at this
    exact this.2
  exact L.sim_down l k k' P ρ ρ' le_sup_left fk r r' e (prop72_triv L.geom72 k' P ρ ρ' fk hP
    (fun g a => (hg g a).1) (r.mono hle) (r'.mono hle) (fun g a => h₁ g (hle a) (hg g a).2.1)
    (fun g a => h₂ g (hle a) (hg g a).2.2.1) (flag_one F hle fun g a => h₃ g (hle a) (hg g a).2.2.2.1)
    (flag_one F' hle fun g a => h₄ g (hle a) (hg g a).2.2.2.2))

end GaloisComparison
