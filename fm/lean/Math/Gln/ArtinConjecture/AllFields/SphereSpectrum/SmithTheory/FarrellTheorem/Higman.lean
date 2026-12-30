import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.HigmanLemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Nakayama
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Far
variable {p : ℕ} [Fact p.Prime] {G Z : Type} [Group G] [Fintype G] [AddCommGroup Z] (ρ : Representation ℤ G Z)

theorem exists_fixed (pg : IsPGroup p G) (char : ∀ x : Z, p • x = 0) (S : AddSubgroup Z) {x : Z} (hx : ∀ g, ρ g x ∈ S) (ne : x ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ g, ρ g y = y := by
  let U := AddSubgroup.closure (Set.range fun g => ρ g x)
  have st (g) : U ≤ U.comap (ρ g).toAddMonoidHom := (AddSubgroup.closure_le _).2 <| by
    rintro _ ⟨h, rfl⟩; exact AddSubgroup.subset_closure ⟨g * h, by simp⟩
  let _ : MulAction G U :=
    { smul := fun g y => ⟨ρ g y, st g y.2⟩
      one_smul := fun y => Subtype.ext (show ρ 1 y = y by simp)
      mul_smul := fun g h y => Subtype.ext (show ρ (g * h) y = ρ g (ρ h y) by simp) }
  have ch (y : U) : p • y = 0 := Subtype.ext (char _)
  have : Finite U := AddCommGroup.finite_of_fg_torsion _ fun y => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p, (Fact.out : p.Prime).pos, ch y⟩
  have o := addOrderOf_eq_prime (ch ⟨x, AddSubgroup.subset_closure ⟨1, by simp⟩⟩) fun h => ne (congrArg Subtype.val h)
  obtain ⟨y, h1, h2⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point U (o ▸ addOrderOf_dvd_natCard _) (a := 0)
    fun g => Subtype.ext (map_zero (ρ g))
  exact ⟨y, (AddSubgroup.closure_le S).2 (Set.range_subset_iff.2 hx) y.2, fun h => h2 (Subtype.ext h.symm), fun g => congrArg Subtype.val (h1 g)⟩

theorem higman (pg : IsPGroup p G) (char : ∀ x : Z, p • x = 0) (h : ∀ x, (∀ g, ρ g x = x) → ∃ y, ∑ g, ρ g y = x) :
    ∃ φ : Z →+ Z, ∀ x, ∑ g, ρ g (φ (ρ g⁻¹ x)) = x := by
  obtain ⟨σ, hσ⟩ := ArtinSoluble.R.Higman.gen_inv char char ρ.norm.toAddMonoidHom
  simp only [LinearMap.toAddMonoidHom_coe, ArtinSoluble.R.Glue.norm_apply] at hσ
  obtain ⟨T, hT⟩ : ∃ T : Z →ₗ[ℤ] Z, ∀ x, T x = ∑ g, ρ g (σ (ρ g⁻¹ x)) := ⟨∑ g, ρ g ∘ₗ σ.toIntLinearMap ∘ₗ ρ g⁻¹, by simp⟩
  have eqv (g x) : T (ρ g x) = ρ g (T x) := by rw [hT, hT, ← Equiv.sum_comp (Equiv.mulLeft g)]; simp
  have fix (x) (hx : ∀ g, ρ g x = x) : T x = x := by
    simp only [hT, hx]; obtain ⟨y, rfl⟩ := h x hx; exact hσ y
  have su (x) : ∃ y, T y = x := (ArtinSoluble.R.Glue.onto_of_norms pg ρ ρ char char T eqv
    (fun x hx => (h x hx).imp fun y hy => by rw [ArtinSoluble.R.Glue.norm_apply, hy, fix x hx]) x).imp fun _ h => h.1
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun x hx => by
    by_contra ne
    obtain ⟨y, y1, y2, y3⟩ := exists_fixed ρ pg char T.toAddMonoidHom.ker (by simp [eqv, hx]) ne
    exact y2 ((fix y y3).symm.trans y1)
  choose U hU using su
  have e (g x) : U (ρ g x) = ρ g (U x) := inj (by simp [eqv, hU])
  exact ⟨σ.comp (.mk' U fun _ _ => inj (by simp [hU])), fun x => by simp [e, ← hT, hU]⟩

theorem higman_of_index (char : ∀ x : Z, p • x = 0) (P : Subgroup G) [Fintype P] (ind : ¬ p ∣ P.index)
    (h : ∃ φ : Z →+ Z, ∀ x, ∑ g : P, ρ g (φ (ρ g.1⁻¹ x)) = x) : ∃ φ : Z →+ Z, ∀ x, ∑ g, ρ g (φ (ρ g⁻¹ x)) = x := by
  classical
  obtain ⟨φ, h⟩ := h
  have hp : p.Prime := Fact.out
  obtain ⟨T, hT, -⟩ := P.exists_isComplement_left 1
  have e (x) : ∑ g, ρ g (φ (ρ g⁻¹ x)) = P.index • x := by
    have b : Function.Bijective fun z : T × P => z.1.1 * z.2.1 := hT
    rw [← b.sum_comp, Fintype.sum_prod_type, ← hT.card_left]
    simp only [mul_inv_rev, map_mul, Module.End.mul_apply, ← map_sum, h]
    simp
  obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.coprime_iff_not_dvd.2 ind).symm hp.one_lt
  refine ⟨k • φ, fun x => ?_⟩
  simp only [AddMonoidHom.nsmul_apply, map_nsmul, ← Finset.smul_sum, e]
  rw [smul_smul, mul_comm, nsmul_eq_mod_nsmul _ (char x), hk, one_smul]

end ArtinAllFields.SphereSpectrum.SmithTheory.Far
