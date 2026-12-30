import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.HallDecomposition
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.Reindexing
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open Reindexing
theorem imprimitive_comap {R Γ Q V : Type} [CommRing R] [Group Γ] [Group Q] [AddCommGroup V] [Module R V] (ρ τ : Representation R Γ V) (σ : Representation R Q V)
    (θ : Γ →* Q) (hθ : Function.Surjective θ) (h : ∀ g, ρ g = σ (θ g) * τ g) {n : ℕ} {K : Fin n → Subgroup Q} {L : Fin n → Subgroup Γ} (hL : ∀ i g, g ∈ L i ↔ θ g ∈ K i)
    {U : Fin n → Submodule R V} (hI : Im σ K U) (hτ : ∀ i g, (U i).map (τ g) ≤ U i) : Im ρ L U := by
  have h1 : ∀ i g, (U i).map (ρ g) = (U i).map (σ (θ g)) := fun i g => by
    rw [h, Module.End.mul_eq_comp, Submodule.map_comp, st τ (H := ⊤) (fun g _ => hτ i g) trivial]
  refine ⟨fun i g hg => h1 i g ▸ hI.1 i _ ((hL i g).1 hg), ?_⟩
  have h2 : ∀ i, Function.Bijective fun x : Γ ⧸ L i => (θ x.out : Q ⧸ K i) := fun i => by
    have h3 : ∀ x y : Γ, (θ x : Q ⧸ K i) = θ y ↔ (x : Γ ⧸ L i) = y := fun x y => by
      rw [QuotientGroup.eq, QuotientGroup.eq, hL, map_mul, map_inv]
    refine ⟨fun x y e => by simpa using (h3 _ _).1 e, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨z, rfl⟩ := hθ z
    exact ⟨z, (h3 _ _).2 (QuotientGroup.out_eq' _)⟩
  refine reidx hI.2 _ (Equiv.sigmaCongrRight fun i => Equiv.ofBijective _ (h2 i)).bijective fun x => ?_
  rw [h1]
  exact tr σ (hI.1 x.1) (QuotientGroup.out_eq' _)
theorem monomialityImplication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.MonomialityImplication := by
  intro m1 m5 l _ R _ _ _ _ G _ H N _ d f hN hF hQ hf hfN
  obtain ⟨π, π', b, p1, p2, p3, p4, p5, p6⟩ := HallDecomposition.split R _ hQ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation R H (Fin d → R), ∀ g, ρ g = Matrix.toLin' (f g.1) :=
    ⟨⟨⟨fun g => Matrix.toLin' (f g.1), by simp [hf.1, Module.End.one_eq_id]⟩, fun x y => by
      simp only [Subgroup.coe_mul, hf.2 _ x.2 _ y.2, Matrix.toLin'_mul, Module.End.mul_eq_comp]⟩, fun _ => rfl⟩
  obtain ⟨ρQ, hρQ⟩ : ∃ ρQ : Representation R (H ⧸ N.subgroupOf H) (Fin d → R), ∀ g : H, ρQ g = ρ g :=
    ⟨QuotientGroup.lift _ ρ fun g hg => by
      rw [MonoidHom.mem_ker, hρ, hfN g.1 hg, Matrix.toLin'_one, Module.End.one_eq_id], fun _ => rfl⟩
  let σ : Representation R π.range (Fin d → R) := ρQ.comp π.range.subtype
  let τ : Representation R H (Fin d → R) := (ρQ.comp π').comp (QuotientGroup.mk' _)
  let θ : H →* π.range := π.rangeRestrict.comp (QuotientGroup.mk' _)
  have hθ : Function.Surjective θ := π.rangeRestrict_surjective.comp (QuotientGroup.mk'_surjective _)
  have h1 : ∀ g, ρ g = σ (θ g) * τ g := fun g => by rw [← hρQ, ← p1 g, map_mul]; rfl
  have h2 : ∀ x g, σ x * τ g = τ g * σ x := by
    rintro ⟨_, x, rfl⟩ g
    exact (map_mul ρQ _ _).symm.trans ((congrArg ρQ (p2 x g)).trans (map_mul ρQ _ _))
  have h3 : ∀ g, τ (g ^ b) = 1 := fun g => by
    show ρQ (π' (QuotientGroup.mk' _ (g ^ b))) = 1
    rw [map_pow, map_pow, p6, map_one]
  have h4 : ∀ g : H, g.1 ∈ N → θ g = 1 ∧ τ g = 1 := fun g hg => by
    have : QuotientGroup.mk' (N.subgroupOf H) g = 1 := (QuotientGroup.eq_one_iff g).2 hg
    simp only [θ, τ, MonoidHom.comp_apply, this, map_one, and_self]
  clear_value σ τ θ
  obtain ⟨n, K, χ, e, m, hχ, h⟩ := m1 l π.range inferInstance
  obtain ⟨c, hc⟩ := (p3.pow m).exists_left_inv
  obtain ⟨hI, hs⟩ := h R _ σ c hc
  obtain ⟨U, hI, hτ, hs⟩ : ∃ U, Im σ K U ∧ (∀ i g, ∀ v ∈ U i, τ g v ∈ U i) ∧ ∀ i, ∀ g ∈ K i, ∀ v ∈ U i, σ g v = algebraMap _ R (χ i g) • v := by
    refine ⟨_, hI, ?_, ?_⟩
    · rintro i g _ ⟨v, rfl⟩
      have := Fintype.ofFinite π.range
      refine ⟨τ g v, ?_⟩
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum]
      simp only [smul_mul_assoc, mul_smul_comm, h2]
    · rintro i g hg _ ⟨v, rfl⟩
      exact congrArg (· v) (hs i g hg)
  clear h
  choose k β using free σ hI
  replace β := fun i => (β i).some
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ i, H →* Matrix (Fin (k i)) (Fin (k i)) R, ∀ i g, μ i g = LinearMap.toMatrix (β i) (β i) ((τ g).restrict (hτ i g)) :=
    ⟨fun i => (LinearMap.toMatrixAlgEquiv (β i)).toMonoidHom.comp (τ.subrepresentation (U i) fun g => hτ i g), fun _ _ => rfl⟩
  have hμ1 : ∀ i g, τ g = 1 → μ i g = 1 := fun i g hg => by
    rw [hμ, ← LinearMap.toMatrix_id (β i)]; congr 1; ext v : 2
    show τ g v = v
    rw [hg]; rfl
  let H' : Fin n → Subgroup G := fun i => ((K i).comap θ).map H.subtype
  have hH : ∀ i, H' i ≤ H := fun i => Subgroup.map_subtype_le _
  have hsub : ∀ i, (H' i).subgroupOf H = (K i).comap θ := fun i => Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  have hL : ∀ i (g : H), g.1 ∈ H' i ↔ θ g ∈ K i := fun i g => SetLike.ext_iff.1 (hsub i) g
  have hx : ∀ i, (H' i).relIndex H = (K i).index := fun i => by rw [Subgroup.relIndex, hsub, Subgroup.index_comap_of_surjective _ hθ]
  obtain ⟨j, hj⟩ : ∃ j : G → H, ∀ g : H, j g = g := ⟨fun g => if h : g ∈ H then ⟨g, h⟩ else 1, fun g => dif_pos g.2⟩
  have j1 : j 1 = 1 := hj 1
  have j2 : ∀ i, ∀ g ∈ H' i, ∀ h ∈ H' i, j (g * h) = j g * j h := fun i g hg h hh =>
    (hj (⟨g, hH i hg⟩ * ⟨h, hH i hh⟩)).trans (by rw [hj ⟨g, hH i hg⟩, hj ⟨h, hH i hh⟩])
  have j3 : ∀ i, ∀ g ∈ H' i, θ (j g) ∈ K i := fun i g hg => by rw [hj ⟨g, hH i hg⟩]; exact (hL i _).1 hg
  have c1 : ∀ i, χ i 1 = 1 := fun i => by simpa [o1] using congrFun (congrFun (hχ i).1 0) 0
  have c2 : ∀ i, ∀ x ∈ K i, ∀ a : ℕ, χ i (x ^ a) = χ i x ^ a := fun i x hx a => by
    induction a with
    | zero => simpa using c1 i
    | succ a ih =>
      rw [pow_succ, pow_succ, ← ih]
      simpa [o1] using congrFun (congrFun ((hχ i).2 _ ((K i).pow_mem hx a) _ hx) 0) 0
  refine ⟨n, H', fun i g => χ i (θ (j g)), k, fun i g => μ i (j g), fun i => ⟨fun g hg => ?_, hH i, ?_, ⟨⟨?_, fun g hg h hh => ?_⟩, ⟨?_, fun g hg h hh => ?_⟩,
    _, b, p3, p4, p5, fun g hg => ⟨?_, ?_⟩⟩, fun g hg => ?_⟩, m5 R G H d f ρ n H' U k β _ (fun g v => by rw [hρ]; rfl) (fun i => ?_)
      (imprimitive_comap ρ τ σ θ hθ h1 hL hI ?_) fun i g hg a => ?_⟩
  · refine (hL i ⟨g, hN hg⟩).2 ?_
    rw [(h4 _ hg).1]; exact (K i).one_mem
  · rw [hx]; exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (K i).index_dvd_card) p3
  · show o1 (χ i) (θ (j 1)) = 1
    rw [j1, map_one, (hχ i).1]
  · show o1 (χ i) (θ (j _)) = o1 (χ i) (θ (j g)) * o1 (χ i) (θ (j h))
    rw [j2 i g hg h hh, map_mul, (hχ i).2 _ (j3 i g hg) _ (j3 i h hh)]
  · show μ i (j 1) = 1
    rw [j1, map_one]
  · show μ i (j _) = _
    rw [j2 i g hg h hh, map_mul]
  · show χ i (θ (j g)) ^ _ = 1
    rw [← c2 i _ (j3 i g hg), pow_card_eq_one', c1]
  · show μ i (j g) ^ _ = 1
    rw [← map_pow, hμ1 i _ (h3 _)]
  · show χ i (θ (j g)) = 1 ∧ μ i (j g) = 1
    rw [hj ⟨g, hN hg⟩, (h4 _ hg).1]
    exact ⟨c1 i, hμ1 i _ (h4 _ hg).2⟩
  · rw [hx]; exact Subgroup.index_ne_zero_of_finite
  · rintro i g _ ⟨v, hv, rfl⟩; exact hτ i g v hv
  · have h5 := congrArg Subtype.val ((β i).sum_repr ((τ g).restrict (hτ i g) (β i a)))
    rw [h1, Module.End.mul_apply, hs i _ ((hL i g).1 hg) _ (hτ i g _ (β i a).2)]
    simp only [sc, hj, hμ, Matrix.smul_apply, LinearMap.toMatrix_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    congr 1
    rw [Submodule.coe_sum] at h5
    exact h5.symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
