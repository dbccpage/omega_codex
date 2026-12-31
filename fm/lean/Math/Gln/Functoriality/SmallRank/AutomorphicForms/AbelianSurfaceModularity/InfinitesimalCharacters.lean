import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Filter
open EllipticTateModule (IsQuadraticExtensionFld normOfPlaceUnder IsOpenKernelHom)
open scoped Classical Matrix
noncomputable section
namespace AbelianSurfaceModularity.TensorInfinitesimalCharacters
open IsobaricTensorProduct
variable {k : Fld} [NumberField k]
theorem inf_iff {S : RamanujanSelberg.RealIsobaricSum k} (u : S.Unitary) (τ : k →+* ℂ) (a : Multiset ℂ) :
    S.HasIsobaricInfinitesimalCharacter τ a ↔ ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.HasInfinitesimalCharacter τ (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  have e : ∀ (i : Fin S.r) (c : Multiset ℂ), c.map (fun z : ℂ => z + (S.x i : ℂ)) = c := fun i c => by
    rw [u i]; simp
  simp only [RamanujanSelberg.RealIsobaricSum.HasIsobaricInfinitesimalCharacter, e]
theorem uni_inf {J : Type} [Fintype J] {T : J → RamanujanSelberg.RealIsobaricSum k} (u : ∀ i, (T i).Unitary) (τ : k →+* ℂ) (a : J → Multiset ℂ)
    (h : ∀ i, (T i).HasIsobaricInfinitesimalCharacter τ (a i)) : (uni T).HasIsobaricInfinitesimalCharacter τ (∑ i, a i) := by
  simp only [fun i => inf_iff (u i) τ (a i)] at h
  choose b hb hab using h
  refine (inf_iff (S := uni T) (fun _ => rfl) τ _).2 ⟨fun t => b _ ((Fintype.equivFin _).symm t).2, fun t => hb _ _, ?_⟩
  exact (Finset.sum_congr rfl fun i _ => hab i).trans ((Fintype.sum_sigma fun s : (Σ i, Fin (T i).r) => b s.1 s.2).symm.trans
    ((Fintype.equivFin (Σ i, Fin (T i).r)).symm.sum_comp fun s => b s.1 s.2).symm)
def multisetOfSums (a b : Multiset ℂ) : Multiset ℂ := a.bind fun z => b.map (z + ·)
def multisetSumsLeftHom (b : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun a := multisetOfSums a b
  map_zero' := Multiset.zero_bind _
  map_add' _ _ := Multiset.add_bind _ _ _
def multisetSumsRightHom (a : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun b := multisetOfSums a b
  map_zero' := by simp [multisetOfSums]
  map_add' _ _ := by simp [multisetOfSums, Multiset.bind_add]
theorem tenA_sum_sum_eq_sum_prod {J J' : Type} [Fintype J] [Fintype J'] (b : J → Multiset ℂ) (c : J' → Multiset ℂ) :
    multisetOfSums (∑ i, b i) (∑ j, c j) = ∑ p : J × J', multisetOfSums (b p.1) (c p.2) := by
  rw [Fintype.sum_prod_type]
  exact (map_sum (multisetSumsLeftHom _) b _).trans (Finset.sum_congr rfl fun i _ => map_sum (multisetSumsRightHom (b i)) c _)
theorem tenA_map_neg_map_neg (a b : Multiset ℂ) : multisetOfSums (a.map (-·)) (b.map (-·)) = (multisetOfSums a b).map (-·) := by
  simp only [multisetOfSums, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  congr 1; funext z; congr 1; funext y; ring
theorem tens' (h : TR k ∨ IsCMSubfield₂ k) (f f' : RamanujanSelberg.Form k) (hf : f'.IsTemperedAtAlmostAllPlaces) : ∃ S : RamanujanSelberg.RealIsobaricSum k, S.rank = f.n * f'.n ∧ S.Unitary ∧
    (∀ w a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → S.HasIsobaricSatakeParameters w (a.bind fun z => a'.map (z * ·))) ∧
    ∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ f.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ f'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (multisetOfSums l l') := by
  obtain ⟨F, _, _, _, _, t⟩ := tw h
  obtain ⟨S, h1, -, h3⟩ := (SolubleTowers.towers F k t).1 f f'
  obtain ⟨u, v, i⟩ := h3 (Or.inr hf)
  exact ⟨S, h1, u, v, i⟩
theorem mat_one {K : Type} [Field K] [CharZero K] {n m : ℕ} (M : Matrix (Fin n) (Fin n) K) (hm : 0 < m) (h : M ^ m = 1)
    (hc : M.charpoly = (X - 1) ^ n) : M = 1 := by
  have h0 : aeval M ((X - 1 : K[X]) ^ n) = 0 := by rw [← hc]; exact Matrix.aeval_self_charpoly M
  obtain ⟨Q, hQ⟩ : ∃ Q : K[X], Q = ∑ i ∈ Finset.range m, X ^ i := ⟨_, rfl⟩
  have hq : (X - 1) * Q = X ^ m - 1 := by rw [hQ]; exact mul_geom_sum _ _
  have h1 : aeval M ((X - 1) * Q) = 0 := by rw [hq]; simp [h]
  have he : eval 1 Q = m := by simp [hQ, eval_finsetSum]
  obtain ⟨R, hR⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : K)) (p := Q)
  rw [he, C_1] at hR
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have c1 : C (m : K)⁻¹ * C (m : K) = 1 := by rw [← C_mul, inv_mul_cancel₀ hm', C_1]
  have cop : IsCoprime (X - 1 : K[X]) Q := ⟨-C (m : K)⁻¹ * R, C (m : K)⁻¹, by linear_combination c1 + C (m : K)⁻¹ * hR⟩
  obtain ⟨a, b, e⟩ := cop.pow_left (m := n)
  have e2 : (X - 1 : K[X]) = ((X - 1) * a) * (X - 1) ^ n + b * ((X - 1) * Q) := by linear_combination (-(X - 1 : K[X])) * e
  have e3 := congrArg (aeval M) e2
  simp only [map_add, map_mul (aeval M) _ ((X - 1 : K[X]) ^ n), map_mul (aeval M) b, h0, h1, mul_zero, add_zero] at e3
  simpa [sub_eq_zero] using e3
theorem one_of_uni {l n : ℕ} [Fact l.Prime] {r : Rep n (Ql l)} {g : G} (hz : IsOpenKernelHom (Gal k) r) (hg : g ∈ Gal k)
    (hc : (r g).val.charpoly = (X - 1) ^ n) : r g = 1 := by
  obtain ⟨h, N, fN, hN⟩ := hz
  obtain ⟨m, hm, -, hgm⟩ := (Gal N).exists_pow_mem_of_index_ne_zero (WeilDeligneTheory.gal_fi fN).index_ne_zero g
  have h1 := hN _ ⟨pow_mem hg m, hgm⟩
  rw [hom_pow h hg] at h1
  exact Units.ext (mat_one _ hm (by rw [← Units.val_pow_eq_pow_val, h1]; rfl) hc)
end AbelianSurfaceModularity.TensorInfinitesimalCharacters
