import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
namespace SymmSquareMultisetIdentities
theorem pairs_div (s a : Multiset ℂ) : pairs (· / ·) s a = AutomorphicTensorProduct.tens s (a.map (·⁻¹)) := by
  simp [pairs, AutomorphicTensorProduct.tens, Multiset.map_map, div_eq_mul_inv]
theorem pairs_sub (s a : Multiset ℂ) : pairs (· - ·) s a = sums s (a.map (-·)) := by
  simp [pairs, sums, Multiset.map_map, sub_eq_add_neg]
theorem tens_add (u w t : Multiset ℂ) : AutomorphicTensorProduct.tens (u + w) t = AutomorphicTensorProduct.tens u t + AutomorphicTensorProduct.tens w t := by
  simp [AutomorphicTensorProduct.tens]
theorem sums_add (u w t : Multiset ℂ) : sums (u + w) t = sums u t + sums w t := by
  simp [sums]
theorem pc2 (x y z : ℂ) : Multiset.powersetCard 2 ({x, y, z} : Multiset ℂ) = {{y, z}, {x, z}, {x, y}} := by
  have hz : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hz]
  rw [Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 0,
    Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 0, Multiset.powersetCard_cons 0]
  have p1 : Multiset.powersetCard 1 (0 : Multiset ℂ) = 0 := rfl
  have p2 : Multiset.powersetCard 2 (0 : Multiset ℂ) = 0 := rfl
  simp [p1, p2]
  simp only [← Multiset.singleton_add]
  abel
theorem exteriorSquareProducts_triple (x y z : ℂ) : exteriorSquareProducts {x, y, z} = {y * z, x * z, x * y} := by
  rw [exteriorSquareProducts, pc2]
  simp
theorem exteriorSquareSums_triple (x y z : ℂ) : exteriorSquareSums {x, y, z} = {y + z, x + z, x + y} := by
  rw [exteriorSquareSums, pc2]
  simp
theorem tens_three {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    AutomorphicTensorProduct.tens {x, y, z} {x, y, z} = sym2 {x, y, z} + ({x, y, z} : Multiset ℂ).map fun w => ({x, y, z} : Multiset ℂ).prod * w⁻¹ := by
  have e1 : x * (y * z) * x⁻¹ = y * z := by field_simp
  have e2 : x * (y * z) * y⁻¹ = x * z := by field_simp
  have e3 : x * (y * z) * z⁻¹ = x * y := by field_simp
  have c1 : y * x = x * y := mul_comm _ _
  have c2 : z * x = x * z := mul_comm _ _
  have c3 : z * y = y * z := mul_comm _ _
  rw [sym2, exteriorSquareProducts_triple]
  simp only [AutomorphicTensorProduct.tens, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton,
    Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_singleton, e1, e2, e3, c1, c2, c3, sq]
  simp only [← Multiset.singleton_add, Multiset.add_assoc]
  abel
theorem sums_three (x y z : ℂ) :
    sums {x, y, z} {x, y, z} = symmetricSquareSums {x, y, z} + ({x, y, z} : Multiset ℂ).map fun w => ({x, y, z} : Multiset ℂ).sum - w := by
  have e1 : x + (y + z) - x = y + z := by ring
  have e2 : x + (y + z) - y = x + z := by ring
  have e3 : x + (y + z) - z = x + y := by ring
  have c1 : y + x = x + y := add_comm _ _
  have c2 : z + x = x + z := add_comm _ _
  have c3 : z + y = y + z := add_comm _ _
  have d1 : x + x = 2 * x := (two_mul _).symm
  have d2 : y + y = 2 * y := (two_mul _).symm
  have d3 : z + z = 2 * z := (two_mul _).symm
  rw [symmetricSquareSums, exteriorSquareSums_triple]
  simp only [sums, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_singleton,
    Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_singleton, e1, e2, e3, c1, c2, c3, d1, d2, d3]
  simp only [← Multiset.singleton_add, Multiset.add_assoc]
  abel
theorem card_tens (s t : Multiset ℂ) : Multiset.card (AutomorphicTensorProduct.tens s t) = Multiset.card s * Multiset.card t := by
  simp [AutomorphicTensorProduct.tens, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
theorem card_sums (s t : Multiset ℂ) : Multiset.card (sums s t) = Multiset.card s * Multiset.card t := by
  simp [sums, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
theorem tens_self_eq_symmetricSquareProducts_add {a : Multiset ℂ} (hc : Multiset.card a = 3) (h0 : ∀ x ∈ a, x ≠ 0) :
    AutomorphicTensorProduct.tens a a = sym2 a + a.map fun w => a.prod * w⁻¹ := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 hc
  exact tens_three (h0 x (by simp)) (h0 y (by simp)) (h0 z (by simp))
theorem sums_self_eq_symmetricSquareSums_add {a : Multiset ℂ} (hc : Multiset.card a = 3) : sums a a = symmetricSquareSums a + a.map fun w => a.sum - w := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 hc
  exact sums_three x y z
theorem sym_of {a b : Multiset ℂ} (hc : Multiset.card a = 3) (h0 : ∀ x ∈ a, x ≠ 0)
    (h : b + (a.map fun w => a.prod * w⁻¹) = AutomorphicTensorProduct.tens a a) : b = sym2 a := by
  rw [tens_self_eq_symmetricSquareProducts_add hc h0] at h
  exact add_right_cancel h
theorem eq_symmetricSquareSums_of_add_eq_sums {a b : Multiset ℂ} (hc : Multiset.card a = 3) (h : b + (a.map fun w => a.sum - w) = sums a a) : b = symmetricSquareSums a := by
  rw [sums_self_eq_symmetricSquareSums_add hc] at h
  exact add_right_cancel h
theorem v21 {a b : Multiset ℂ} (hc : Multiset.card a = 3) (h0 : ∀ x ∈ a, x ≠ 0)
    (h : b + (a + AutomorphicTensorProduct.tens (a.map fun w => a.prod * w⁻¹) (a.map (·⁻¹))) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.tens a a) (a.map (·⁻¹))) :
    b + a = pairs (· / ·) (sym2 a) a := by
  rw [tens_self_eq_symmetricSquareProducts_add hc h0, tens_add, ← add_assoc] at h
  rw [pairs_div]
  exact add_right_cancel h
theorem add_eq_pairs_sub_sym2_of_card_three {a b : Multiset ℂ} (hc : Multiset.card a = 3)
    (h : b + (a + sums (a.map fun w => a.sum - w) (a.map (-·))) = sums (sums a a) (a.map (-·))) :
    b + a = pairs (· - ·) (symmetricSquareSums a) a := by
  rw [sums_self_eq_symmetricSquareSums_add hc, sums_add, ← add_assoc] at h
  rw [pairs_sub]
  exact add_right_cancel h
theorem sym2_inv (a : Multiset ℂ) : sym2 (a.map (·⁻¹)) = (sym2 a).map (·⁻¹) := by
  simp only [sym2, exteriorSquareProducts, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_add, Function.comp_def, inv_pow]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => Multiset.prod_map_inv' x)
theorem symmetricSquareSums_map_neg (a : Multiset ℂ) : symmetricSquareSums (a.map (-·)) = (symmetricSquareSums a).map (-·) := by
  simp only [symmetricSquareSums, exteriorSquareSums, Multiset.powersetCard_map, Multiset.map_map, Multiset.map_add, Function.comp_def, mul_neg]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => Multiset.sum_map_neg' x)
theorem dual_div (a s : Multiset ℂ) : pairs (· / ·) (s.map (·⁻¹)) (a.map (·⁻¹)) = pairs (· / ·) a s := by
  simp only [pairs, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  rw [Multiset.bind_map_comm]
  refine congrArg _ (funext fun x => Multiset.map_congr rfl fun y _ => ?_)
  simp [div_eq_mul_inv, mul_comm]
theorem dual_sub (a s : Multiset ℂ) : pairs (· - ·) (s.map (-·)) (a.map (-·)) = pairs (· - ·) a s := by
  simp only [pairs, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  rw [Multiset.bind_map_comm]
  refine congrArg _ (funext fun x => Multiset.map_congr rfl fun y _ => ?_)
  ring
end SymmSquareMultisetIdentities
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
def FieldModelCorrespondence {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (σ : k ≃+* F) (pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k) : Prop :=
  (∀ v, SymplecticTransfer.qv (pl v) = RamanujanSelberg.q v) ∧ (∀ v x, x ∈ (pl v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) ∧
  (∀ f : RamanujanSelberg.Form F, ∃ π : UC k, π.1.1 = f.n ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.sph π (pl v) ∧ sa π (pl v) = a) ∧
    ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.inf π (τ.comp (σ : k →+* F)) = l) ∧
  ∀ S : Multiset (UC k), ∃ S' : RamanujanSelberg.RealIsobaricSum F, S'.Unitary ∧ S'.rank = (S.map fun π => π.1.1).sum ∧
    (∀ v, AllSphericalAt S (pl v) → S'.HasIsobaricSatakeParameters v (saI S (pl v))) ∧ ∀ τ, S'.HasIsobaricInfinitesimalCharacter τ (inI S (τ.comp (σ : k →+* F)))
def FieldModelCorrespondenceExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F), ∃ pl, FieldModelCorrespondence σ pl
def TotallyRealOrCMModelExists : Prop := ForallTotallyRealOrCM fun F _ _ => ∃ (k : Fld) (_ : NumberField k), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k ∧ Nonempty (k ≃+* F)
def CMQuadraticExtensionModelExists : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsCMField F] [Field K] [NumberField K] [Algebra F K]
  (σ : K ≃ₐ[F] K), Module.finrank F K = 2 → σ ≠ 1 → ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (s : _) (σ' : k' ≃+* k')
    (η : Hecke k) (C : CycExt k k' 2 s σ' η) (e : k ≃+* F) (e' : k' ≃+* K), IsCMField k ∧
    (∀ x, e' (incl C.le x) = algebraMap F K (e x)) ∧ ∀ x, e' (σ' x) = σ (e' x)
def TemperedRankAtMostFive : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → ∀ π : UC k, π.1.1 ≤ 5 → Tm {π}
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
open ArtinSatoTate (sa saI)
namespace SymmSquareMultisetIdentities
theorem rank_sa (pk : PlK) {k : Fld} [NumberField k] (S : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) (hp : AllSphericalAt S v) :
    (S.map fun π => π.1.1).sum = Multiset.card (saI S v) := by
  rw [saI, Multiset.card_bind]
  congr 1
  exact Multiset.map_congr rfl fun π h => (((pk k).2.2 π).2 v (hp π h)).2.1.symm
theorem has_of {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F} {pl : RamanujanSelberg.Pl F ≃ RamanujanSelberg.Pl k}
    (hc : FieldModelCorrespondence σ pl) (f : RamanujanSelberg.Form F) (π : UC k) (hs : ∀ v a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.sph π (pl v) ∧ sa π (pl v) = a)
    (hi : ∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.inf π (τ.comp (σ : k →+* F)) = l) (S : Multiset (UC k)) (N : ℕ)
    (hN : (S.map fun π => π.1.1).sum = N) (R R' : Multiset ℂ → Multiset ℂ → Prop)
    (h1 : ∀ v, RamanujanSelberg.sph π v → AllSphericalAt S v ∧ R (sa π v) (saI S v))
    (h2 : ∀ τ, Multiset.card (RamanujanSelberg.inf π τ) = f.n → R' (RamanujanSelberg.inf π τ) (inI S τ)) : HasLift f N R R' := by
  obtain ⟨S', u, r, s, i⟩ := hc.2.2.2 S
  refine ⟨S', r.trans hN, u, fun v a h => ?_, fun τ l h => ?_⟩
  · obtain ⟨p, e⟩ := hs v a h
    obtain ⟨q1, q2⟩ := h1 _ p
    exact ⟨_, s v q1, e ▸ q2⟩
  · have e := hi τ l h
    have c := RamanujanSelberg.ParameterCardinality.inf_card h
    exact ⟨_, i τ, e ▸ h2 _ (e ▸ c)⟩
end SymmSquareMultisetIdentities
open SymmSquareMultisetIdentities in
theorem sym2GL3 (A : A1) (t5 : TemperedRankAtMostFive) (du : Dua) (pk : PlK) (ce : FieldModelCorrespondenceExists) (mf : TotallyRealOrCMModelExists) : CyclicBaseChange.SymmetricSquareAdjointLiftsGL3 := fun F _ _ hF f hn => by
  obtain ⟨k, _, hk, ⟨σ⟩⟩ := mf F hF
  obtain ⟨pl, hc⟩ := ce F k σ
  obtain ⟨π, hr, hs, hi⟩ := hc.2.2.1 f
  have h3 : π.1.1 = 3 := hr.trans hn
  obtain ⟨π', hr', hs', hi'⟩ := (du k).1 π
  have h3' : π'.1.1 = 3 := hr'.trans h3
  obtain ⟨⟨S1, a1, b1⟩, ⟨S2, a2, b2⟩, ⟨S3, a3, b3⟩⟩ := A k hk π h3 (t5 k hk π (by omega))
  obtain ⟨-, -, ⟨S4, a4, b4⟩⟩ := A k hk π' h3' (t5 k hk π' (by omega))
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v₀, hv⟩ := ((pk k).2.2 π).1.exists
  have P := fun (ρ : UC k) (h : ρ.1.1 = 3) v (p : RamanujanSelberg.sph ρ v) =>
    (show Multiset.card (sa ρ v) = 3 ∧ ∀ x ∈ sa ρ v, x ≠ 0 from
      ⟨(((pk k).2.2 ρ).2 v p).2.1.trans h, (((pk k).2.2 ρ).2 v p).2.2⟩)
  have c0 := (P π h3 v₀ hv).1
  have hv' := (hs' v₀).1.2 hv
  have c0' := (P π' h3' v₀ hv').1
  refine ⟨has_of hc f π hs hi S1 6 ?_ _ _ (fun v p => ⟨(a1 v p).1, ?_⟩) fun τ c => ?_,
    has_of hc f π hs hi S2 8 ?_ _ _ (fun v p => ⟨(a2 v p).1, ?_⟩) fun τ c => ?_,
    has_of hc f π hs hi S3 15 ?_ _ _ (fun v p => ⟨(a3 v p).1, ?_⟩) fun τ c => ?_,
    has_of hc f π hs hi S4 15 ?_ _ _ (fun v p => ⟨(a4 v ((hs' v).1.2 p)).1, ?_⟩) fun τ c => ?_⟩
  · have e := congrArg Multiset.card (a1 v₀ hv).2
    simp only [Multiset.card_add, Multiset.card_map, card_tens, c0] at e
    rw [rank_sa pk S1 v₀ (a1 v₀ hv).1]
    omega
  · exact sym_of (P π h3 v p).1 (P π h3 v p).2 (a1 v p).2
  · exact eq_symmetricSquareSums_of_add_eq_sums (c.trans hn) (b1 τ)
  · have e := congrArg Multiset.card (a2 v₀ hv).2
    simp only [Multiset.card_add, Multiset.card_map, card_tens, c0, Multiset.card_singleton] at e
    rw [rank_sa pk S2 v₀ (a2 v₀ hv).1]
    omega
  · show _ = _
    rw [pairs_div]
    exact (a2 v p).2
  · show _ = _
    rw [pairs_sub]
    exact b2 τ
  · have e := congrArg Multiset.card (a3 v₀ hv).2
    simp only [Multiset.card_add, Multiset.card_map, card_tens, c0] at e
    rw [rank_sa pk S3 v₀ (a3 v₀ hv).1]
    omega
  · exact v21 (P π h3 v p).1 (P π h3 v p).2 (a3 v p).2
  · exact add_eq_pairs_sub_sym2_of_card_three (c.trans hn) (b3 τ)
  · have e := congrArg Multiset.card (a4 v₀ hv').2
    simp only [Multiset.card_add, Multiset.card_map, card_tens, c0'] at e
    rw [rank_sa pk S4 v₀ (a4 v₀ hv').1]
    omega
  · have p' := (hs' v).1.2 p
    have h := v21 (P π' h3' v p').1 (P π' h3' v p').2 (a4 v p').2
    rw [(hs' v).2 p, sym2_inv, dual_div] at h
    exact h
  · have c' : Multiset.card (RamanujanSelberg.inf π' τ) = 3 := by
      rw [hi' τ, Multiset.card_map]
      exact c.trans hn
    have h := add_eq_pairs_sub_sym2_of_card_three c' (b4 τ)
    rw [hi' τ, symmetricSquareSums_map_neg, dual_sub] at h
    exact h
open SymmSquareMultisetIdentities in
theorem frobSchur (fs : FrobeniusSchurSign) (du : Dua) (pk : PlK) (mb : DirichletMeanRules₂) (ce : FieldModelCorrespondenceExists) (mf : TotallyRealOrCMModelExists) : CyclicBaseChange.FrobSchur := fun F _ _ hF f χ a c hχ h => by
  obtain ⟨k, _, hk, ⟨σ⟩⟩ := mf F hF
  obtain ⟨pl, hq, -, hf, -⟩ := ce F k σ
  obtain ⟨π, hr, hs, -⟩ := hf f
  obtain ⟨ω, hw, hsω, -⟩ := hf χ
  obtain ⟨-, -, -, D4, -⟩ := du k
  obtain ⟨ψ, hU, hψ⟩ := D4 ω (hw.trans hχ)
  have E : ∀ᶠ w in cofinite, sa π w = a (pl.symm w) ∧ cx ψ w = c (pl.symm w) ∧ ∀ z ∈ a (pl.symm w), ‖z‖ = 1 := by
    filter_upwards [pl.symm.injective.tendsto_cofinite.eventually h, hψ] with w h1 h4
    obtain ⟨g1, g2, g3⟩ := h1
    have e1 := (hs _ _ g1).2
    have e2 := (hsω _ _ g2).2
    rw [pl.apply_symm_apply] at e1 e2
    rw [e2] at h4
    exact ⟨e1, (Multiset.singleton_inj.1 h4).symm, g3⟩
  have sI : ∀ v, saI {π} v = sa π v := fun v => by simp [saI]
  have hT : Tm {π} := E.mono fun w g z hz => by
    rw [sI, g.1] at hz
    exact g.2.2 z hz
  obtain ⟨ε, m, s1, s0⟩ := fs k hk π ψ hT hU
  have m' : HasPlaceMean (fun w => c (pl.symm w) * ((a (pl.symm w)).map (· ^ 2)).sum) ε :=
    (mb _ _ (pk k).1).1 _ _ _ (E.mono fun w g => by rw [p2, sI, g.1, g.2.1, mul_comm]) m
  have D : IsTwistedSelfDual π (cx ψ) ↔ ∀ᶠ v in cofinite, (a v).map (c v * ·) = (a v).map (·⁻¹) := by
    constructor
    · intro d
      refine (pl.injective.tendsto_cofinite.eventually (d.and E)).mono fun v g => ?_
      obtain ⟨g1, g2, g3, -⟩ := g
      rw [pl.symm_apply_apply] at g2 g3
      rwa [g2, g3] at g1
    · intro d
      refine ((pl.symm.injective.tendsto_cofinite.eventually d).and E).mono fun w g => ?_
      obtain ⟨g1, g2, g3, -⟩ := g
      rwa [g2, g3]
  refine ⟨ε, ?_, ?_⟩
  · have e : (fun s : ℝ => (∑' v, c v * ((a v).map (· ^ 2)).sum * ((RamanujanSelberg.q v ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ)) =
        fun s : ℝ => (∑' w, c (pl.symm w) * ((a (pl.symm w)).map (· ^ 2)).sum * ((((SymplecticTransfer.qv w : ℝ)) ^ (-s) : ℝ) : ℂ)) / (Real.log (s - 1)⁻¹ : ℝ) := by
      funext s
      congr 1
      rw [← Equiv.tsum_eq pl]
      refine tsum_congr fun v => ?_
      rw [pl.symm_apply_apply, hq v]
    rw [e]
    exact m'
  · by_cases d : IsTwistedSelfDual π (cx ψ)
    · rw [if_pos (D.1 d)]
      rcases s1 d with rfl | rfl <;> norm_num
    · rw [if_neg (fun x => d (D.2 x)), s0 d]
      norm_num
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace FieldModels
theorem aut_eq {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] (h2 : Module.finrank F K = 2)
    (a b : K ≃ₐ[F] K) (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  by_contra c
  have l := AlgEquiv.card_le (F := F) (K := K)
  have t : ({1, a, b} : Finset (K ≃ₐ[F] K)).card = 3 := Finset.card_eq_three.2 ⟨1, a, b, ha.symm, hb.symm, c, rfl⟩
  have u := Finset.card_le_univ ({1, a, b} : Finset (K ≃ₐ[F] K))
  omega
theorem exQ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (h2 : Module.finrank F K = 2) :
    ∃ (k k' : Fld) (_ : NumberField k) (_ : NumberField k') (e : k ≃+* F) (e' : k' ≃+* K) (le : k ≤ k'),
      (∀ x, e' (incl le x) = algebraMap F K (e x)) ∧ (Gal k').relIndex (Gal k) = 2 := by
  let i : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let j : F →ₐ[ℚ] Qb := i.comp (algebraMap F K).toRatAlgHom
  let s : K ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  let t : F ≃ₐ[ℚ] j.fieldRange := AlgEquiv.ofInjectiveField j
  have n1 : NumberField j.fieldRange := NumberField.of_ringEquiv F _ t.toRingEquiv
  have n2 : NumberField i.fieldRange := NumberField.of_ringEquiv K _ s.toRingEquiv
  have le : j.fieldRange ≤ i.fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F K x, rfl⟩
  refine ⟨j.fieldRange, i.fieldRange, n1, n2, t.symm.toRingEquiv, s.symm.toRingEquiv, le, fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := t.surjective x
    show s.symm (incl le (t y)) = algebraMap F K (t.symm (t y))
    rw [t.symm_apply_apply, AlgEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  · have := Subgroup.relIndex_mul_index (Gal_anti le)
    rw [WeilDeligneTheory.gal_index, WeilDeligneTheory.gal_index, ← t.toLinearEquiv.finrank_eq, ← s.toLinearEquiv.finrank_eq,
      ← Module.finrank_mul_finrank ℚ F K, h2, mul_comm] at this
    exact mul_left_cancel₀ Module.finrank_pos.ne' this
end FieldModels
open FieldModels in
theorem FieldModels.cm_quadratic_extension_model_exists : CMQuadraticExtensionModelExists := fun F K _ _ _ _ _ _ σ h2 hσ => by
  obtain ⟨k, k', n1, n2, e, e', le, he, hi⟩ := exQ (F := F) (K := K) h2
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have nm : GalOver k k' := ⟨le, fun g hg h hh => by
    have N : ((Gal k').subgroupOf (Gal k)).Normal := Subgroup.normal_of_index_eq_two hi
    have := N.conj_mem ⟨h, Gal_anti le hh⟩ (Subgroup.mem_subgroupOf.2 hh) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.1 this⟩
  obtain ⟨s, σ', η, C⟩ := CMBaseChange.cyc_of le Nat.prime_two nm hi
  have fix : ∀ x : k, σ' (incl le x) = incl le x := fun x =>
    Subtype.ext ((C.res _).trans (mem_Gal.1 C.mem x x.2))
  let τ : K ≃ₐ[F] K := AlgEquiv.ofRingEquiv (f := (e'.symm.trans σ').trans e') fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he y]
    simp [fix]
  have ht : ∀ x, τ x = e' (σ' (e'.symm x)) := fun x => rfl
  have hτ : τ ≠ 1 := fun c => by
    obtain ⟨ξ, h1, h3⟩ := C.hom
    have f : ∀ a : k', σ' a = a := fun a => e'.injective (by
      have := ht (e' a)
      rw [c] at this
      simpa using this.symm)
    have m : s ∈ Gal k' := mem_Gal.2 fun x hx => by
      rw [← C.res ⟨x, hx⟩, f]
    have := (h1 ⟨s, C.mem⟩).2 m
    rw [h3] at this
    exact absurd this (by decide)
  have eq := aut_eq h2 τ σ hτ hσ
  refine ⟨k, k', n1, n2, s, σ', η, C, e, e', GT.Tr.cm_of e, he, fun x => ?_⟩
  rw [← eq, ht]
  simp
end CyclicBaseChange.A
end
end
