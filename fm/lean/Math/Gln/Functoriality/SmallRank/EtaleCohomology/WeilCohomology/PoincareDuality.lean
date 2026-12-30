import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Kunneth
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.AdicCohomology
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X Y : SmallScheme₂}
theorem poincareFunctionalPadic_inj {d : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (N : ℕ) (ρ : TorsionEtaleCohomology l X (N + 1) 0)
    (h : ∀ x : TorsionEtaleCohomology l X (N + 1) (2 * d), poincareFunctionalPadic d N f (mulN (2 * d) (Nat.add_zero _) x ρ) = 0) : ρ = 0 := by
  have hperf := (poincareFunctional_spec l d N).1 f (good_of_smoothProper (natCast_Qb_ne_zero (l := l)).isUnit hf N)
  have : levelCohomologyEquiv X (N + 1) 0 ρ = 0 := by
    refine perf_inj hperf ((2 * d : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega) _ fun w => ?_
    have := h ((levelCohomologyEquiv X (N + 1) (2 * d)).symm w)
    rw [poincareFunctionalPadic_apply, levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply] at this
    exact this
  simpa using this
theorem limitPoincareFunctional_perf_core {d : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (M : ℕ) (r₀ : TorsionEtaleCohomology l X M 0)
    (hr : ∀ x₀ : TorsionEtaleCohomology l X M (2 * d), limitPoincareFunctional l d f M (mulN (2 * d) (Nat.add_zero _) x₀ r₀) = 0) : r₀ = 0 := by
  obtain ⟨N, hMN, hN⟩ := (limitPoincareFunctional_ev (l := l) hf M).exists
  obtain ⟨s, hs⟩ := exists_zn_r_section (l := l) hMN
  obtain ⟨r, hr'⟩ := (he0 X (Zn l (N + 1))).surjective ((he0 X (Zn l M) r₀).map s)
  have hv : ∀ p, he0 X (Zn l (N + 1)) r p = s (he0 X (Zn l M) r₀ p) := fun p => by rw [hr']; rfl
  have hred : red X hMN 0 r = r₀ := by
    apply (he0 X (Zn l M)).injective; ext q
    exact (he0_map (Zn.r hMN) r q).trans (by rw [hv, (hs _).1])
  have h0 : (l : ℤ_[l]) ^ (N + 1 - M) • r = 0 := poincareFunctionalPadic_inj hf N _ fun x => by
    rw [map_smul, map_smul]
    apply pow_smul_eq_zero_of_zn_r_eq_zero hMN
    rw [← hN, red_mul, hred]
    exact hr _
  apply (he0 X (Zn l M)).injective; ext q
  rw [map_zero]
  refine (hs _).2 ?_
  rw [← hv, ← LocallyConstant.smul_apply, ← map_smul, h0, map_zero]; rfl
theorem limitPoincareFunctional_perf {d : ℕ} ⦃X : SmallScheme₂⦄ (f : X ⟶ Sp Qb) (hf : UnitarySimilitudeShimura.SP d f) (m : ℕ) :
    ∃ t' : EtaleHypercohomology (done (ZMod (l ^ (m + 1))) X) (2 * d) →ₗ[_] ZMod (l ^ (m + 1)),
      Perfect t' ∧ ∀ x, t' (levelCohomologyEquiv X (m + 1) (2 * d) x) = limitPoincareFunctional l d f (m + 1) x := by
  have := neZero_prime_pow₄ (l := l) (m + 1)
  let t' : EtaleHypercohomology (done (ZMod (l ^ (m + 1))) X) (2 * d) →ₗ[ZMod (l ^ (m + 1))] ZMod (l ^ (m + 1)) :=
    { toFun := fun w => limitPoincareFunctional l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm w)
      map_add' := fun w w' => by rw [map_add, map_add]; rfl
      map_smul' := fun c w => by
        have hc : (PadicInt.toZModPow (m + 1) (c.val : ℤ_[l]) : ZMod (l ^ (m + 1))) = c := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hs : (levelCohomologyEquiv X (m + 1) (2 * d)).symm (c • w) = (c.val : ℤ_[l]) • (levelCohomologyEquiv X (m + 1) (2 * d)).symm w := by
          apply (levelCohomologyEquiv X (m + 1) (2 * d)).injective
          rw [levelCohomologyEquiv_smul, hc, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        rw [hs, map_smul]
        exact congrArg (fun a : ZMod (l ^ (m + 1)) => HMul.hMul (β := ZMod (l ^ (m + 1))) a _) hc }
  refine ⟨t', perfect_of_inj (natCast_Qb_ne_zero (l := l)) (good_of_smoothProper (natCast_Qb_ne_zero (l := l)).isUnit hf m) rfl t' ?_,
    fun x => ?_⟩
  · intro r hr
    have h0 := limitPoincareFunctional_perf_core hf (m + 1) ((levelCohomologyEquiv X (m + 1) 0).symm r) fun x₀ => by
      have h1 := hr (levelCohomologyEquiv X (m + 1) (2 * d) x₀)
      have h2 : t' (levelCohomologyEquiv X (m + 1) (2 * d) (mulN (2 * d) (Nat.add_zero _) x₀ ((levelCohomologyEquiv X (m + 1) 0).symm r))) = 0 := by
        rw [levelCohomologyEquiv_mul, AddEquiv.apply_symm_apply]; exact h1
      change limitPoincareFunctional l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm (levelCohomologyEquiv X (m + 1) (2 * d) _)) = 0 at h2
      rwa [AddEquiv.symm_apply_apply] at h2
    have := congrArg (levelCohomologyEquiv X (m + 1) 0) h0
    rwa [AddEquiv.apply_symm_apply, map_zero] at this
  · change limitPoincareFunctional l d f (m + 1) ((levelCohomologyEquiv X (m + 1) (2 * d)).symm (levelCohomologyEquiv X (m + 1) (2 * d) x)) = _
    rw [AddEquiv.symm_apply_apply]
theorem TrFam.nonempty (l : ℕ) [Fact l.Prime] (d : ℕ) : Nonempty (TrFam l d) :=
  ⟨{ t := limitPoincareFunctional l d
     perf := fun _ f hf n => limitPoincareFunctional_perf f hf n
     red := fun _ _ hf n m e x => limitPoincareFunctional_red hf n m e x
     tr := fun _ _ f c hf hc n x => limitPoincareFunctional_tr f c hf hc n x
     gal := fun _ f hf g γ hγ n x => limitPoincareFunctional_gal f hf g γ hγ n x }⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime] {X : SmallScheme₂}
def castCohomologyDegree {Λ : Type} [CommRing Λ] {K : D Λ X} {m m' : ℤ} (e : m = m') (x : EtaleHypercohomology K m) : EtaleHypercohomology K m' := e ▸ x
theorem castCohomologyDegree_comp {Λ : Type} [CommRing Λ] {m m' i k : ℤ} (e : m = m') (y : EtaleHypercohomology (done Λ X) m) (x : EtaleHypercohomology (done Λ X) i)
    (h : m' + i = k) : (castCohomologyDegree e y).comp x (𝟙 X) k (Category.id_comp _) h =
      y.comp x (𝟙 X) k (Category.id_comp _) (e ▸ h) := by subst e; rfl
theorem padic_ext {a b : ℤ_[l]} (h : ∀ n, PadicInt.toZModPow (n + 1) a = PadicInt.toZModPow (n + 1) b) : a = b := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [← PadicInt.zmod_cast_comp_toZModPow n (n + 1) n.le_succ, RingHom.comp_apply, RingHom.comp_apply, h]
theorem TrFam.families {d : ℕ} (T : TrFam l d) {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) :
    ∃ (N : ℕ) (r : ℕ → ℕ) (a : ∀ i, Fin (r i) → IntegralAdicCohomology l X i) (b : ∀ i, Fin (r i) → IntegralAdicCohomology l X (2 * d - i))
      (B : ∀ i, IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X (2 * d - i) →ₗ[ℤ_[l]] ℤ_[l]), ∀ i (h : i ≤ 2 * d),
      (∀ n x y, (PadicInt.toZModPow n (B i x y) : ZMod (l ^ n)) =
        T.t f n (mulN _ (Nat.add_sub_cancel' h) (x.1 n) (y.1 n))) ∧
      (∀ p q, B i (a i q) (b i p) = if p = q then (l : ℤ_[l]) ^ N else 0) ∧
      (∀ n (y : TorsionEtaleCohomology l X n i), (l : ℤ_[l]) ^ N • y ∈ Submodule.span ℤ_[l] (Set.range fun p => (a i p).1 n)) ∧
      ∀ U : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i, (l : ℚ_[l]) ^ N * LinearMap.trace ℚ_[l] _ (U.baseChange ℚ_[l]) =
        ∑ p, (B i (U (a i p)) (b i p) : ℚ_[l]) := by
  have fin := allFin_of_smoothProper (l := l) hf
  have key : ∀ i, ∃ (B : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X (2 * d - i) →ₗ[ℤ_[l]] ℤ_[l]) (N₀ : ℕ), ∀ N ≥ N₀,
      ∃ (r : ℕ) (a : Fin r → IntegralAdicCohomology l X i) (b : Fin r → IntegralAdicCohomology l X (2 * d - i)), ∀ (h : i ≤ 2 * d),
      (∀ n x y, (PadicInt.toZModPow n (B x y) : ZMod (l ^ n)) =
        T.t f n (mulN _ (Nat.add_sub_cancel' h) (x.1 n) (y.1 n))) ∧
      (∀ p q, B (a q) (b p) = if p = q then (l : ℤ_[l]) ^ N else 0) ∧
      (∀ n (y : TorsionEtaleCohomology l X n i), (l : ℤ_[l]) ^ N • y ∈ Submodule.span ℤ_[l] (Set.range fun p => (a p).1 n)) ∧
      ∀ U : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i, (l : ℚ_[l]) ^ N * LinearMap.trace ℚ_[l] _ (U.baseChange ℚ_[l]) =
        ∑ p, (B (U (a p)) (b p) : ℚ_[l]) := by
    intro i
    by_cases h : i ≤ 2 * d
    · obtain ⟨⟨B, B'⟩, ⟨h₁, h₂⟩, -⟩ := T.exists_pairing hf (Nat.add_sub_cancel' h)
      have n₁ := fin.nondeg i (2 * d - i) (fun n => (mulN _ (Nat.add_sub_cancel' h)).compr₂ (T.t f n))
        (fun n x hx => T.nondeg₁ hf _ x hx) B h₁ B' h₂
      have n₂ := fin.nondeg (2 * d - i) i (fun n => ((mulN _ (Nat.add_sub_cancel' h)).compr₂ (T.t f n)).flip)
        (fun n x hx => T.nondeg₂ hf _ x hx) B.flip (fun n x y => h₁ n y x) B'.flip (fun x y => h₂ y x)
      obtain ⟨N₀, hN⟩ := fin.dual_families i (2 * d - i) B.flip B'.flip (fun x y => h₂ y x) n₂ n₁
      refine ⟨B, N₀, fun N e => ?_⟩
      obtain ⟨r, a, b, p₁, p₂, p₃⟩ := hN N e
      exact ⟨r, a, b, fun _ => ⟨h₁, p₁, p₂, p₃⟩⟩
    · exact ⟨0, 0, fun N _ => ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩⟩
  choose B N₀ hB using key
  have : ∀ i, ∃ (r : ℕ) (a : Fin r → IntegralAdicCohomology l X i) (b : Fin r → IntegralAdicCohomology l X (2 * d - i)), ∀ (h : i ≤ 2 * d), _ := fun i =>
    if h : i ≤ 2 * d then
      hB i ((Finset.range (2 * d + 1)).sup N₀) (Finset.le_sup (f := N₀) (Finset.mem_range.2 (Nat.lt_succ_of_le h)))
    else ⟨0, Fin.elim0, Fin.elim0, fun h' => absurd h' h⟩
  choose r a b H using this
  exact ⟨_, r, a, b, B, H⟩
theorem trace_of_levels {d : ℕ} {f : X ⟶ Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) (U : ∀ i, IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X i)
    (u : ∀ n (i : ℤ), Module.End (ZMod (l ^ (n + 1))) (EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) i))
    (hu : ∀ n i x, levelCohomologyEquiv X (n + 1) i ((U i x).1 (n + 1)) = u n i (levelCohomologyEquiv X (n + 1) i (x.1 (n + 1)))) (M c : ℕ)
    (H : ∀ n (t : EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) (2 * d) →ₗ[_] ZMod (l ^ (n + 1))) (_ : Perfect t) (ι : ℕ → Type)
      [∀ i, Fintype (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) i)
      (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done (ZMod (l ^ (n + 1))) X) (2 * d - i)) (σ : ZMod (l ^ (n + 1))),
      (∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done _ X) i, σ • x ∈ Submodule.span (ZMod (l ^ (n + 1))) (Set.range (a i))) →
      (∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 _) _) = if j = j' then σ else 0) →
      σ ^ M * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, t ((b i j).comp (u n i (a i j)) (𝟙 _) _) =
        σ ^ M * (σ * c)) :
    ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[l] _ ((U i).baseChange ℚ_[l]) = c := by
  obtain ⟨T⟩ := TrFam.nonempty l d
  obtain ⟨N, r, a, b, B, hB⟩ := T.families hf
  have e : ∀ i, i ≤ 2 * d → (((2 * d - i : ℕ) : ℤ)) = 2 * d - i := fun i h => by push_cast [h]; ring
  have main : ((l : ℤ_[l]) ^ N) ^ M * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, B i (U i (a i j)) (b i j) =
      ((l : ℤ_[l]) ^ N) ^ M * ((l : ℤ_[l]) ^ N * c) := by
    refine padic_ext fun n => ?_
    obtain ⟨t, ht, htt⟩ := T.perf f hf n
    have pair : ∀ i (h : i ≤ 2 * d) (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l X (2 * d - i)),
        t ((castCohomologyDegree (e i h) (levelCohomologyEquiv X (n + 1) _ (y.1 (n + 1)))).comp (levelCohomologyEquiv X (n + 1) i (x.1 (n + 1))) (𝟙 _) _) =
          PadicInt.toZModPow (n + 1) (B i x y) := by
      intro i h x y
      rw [castCohomologyDegree_comp, (hB i h).1, ← htt, levelCohomologyEquiv_mul]; rfl
    have := H n t ht (fun i => Fin (r i)) (fun i j => levelCohomologyEquiv X (n + 1) i ((a i j).1 (n + 1)))
      (fun i j => if h : i ≤ 2 * d then castCohomologyDegree (e i h) (levelCohomologyEquiv X (n + 1) _ ((b i j).1 (n + 1))) else 0)
      ((l : ZMod (l ^ (n + 1))) ^ N) ?_ ?_
    · simp only [map_mul, map_pow, map_sum, map_natCast, map_neg, map_one]
      rw [← this]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have h : i ≤ 2 * d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos h, ← hu, pair i h]
    · intro i h x
      obtain ⟨x, rfl⟩ := (levelCohomologyEquiv X (n + 1) i).surjective x
      have h1 := (hB i h).2.2.1 (n + 1) x
      have h2 : ((l : ZMod (l ^ (n + 1))) ^ N) • levelCohomologyEquiv X (n + 1) i x = levelCohomologyEquiv X (n + 1) i ((l : ℤ_[l]) ^ N • x) := by
        rw [levelCohomologyEquiv_smul]; simp
      rw [h2]
      obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
      rw [← hs, map_sum]
      exact Submodule.sum_mem _ fun j _ => by
        rw [levelCohomologyEquiv_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro i h j j'
      rw [dif_pos h, pair i h, (hB i h).2.1]
      split_ifs <;> simp
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have m2 := congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) (mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _
    (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))) main)
  apply mul_left_cancel₀ (pow_ne_zero N hl)
  have m3 : ((l : ℚ_[l]) ^ N) * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i *
      LinearMap.trace ℚ_[l] _ ((U i).baseChange ℚ_[l]) =
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * ∑ j, (B i (U i (a i j)) (b i j) : ℚ_[l]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (hB i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2.2.2]; ring
  rw [m3]
  simpa using m2
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]

theorem tmul_eq_smul_one_tmul_padic (a : ℚ_[l]) {M : Type} [AddCommGroup M] [Module ℤ_[l] M] (m : M) :
    a ⊗ₜ[ℤ_[l]] m = a • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem padic_bilinear_apply_eq_of_one_tmul {M N : Type} [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup N] [Module ℤ_[l] N]
    (F G : ℚ_[l] ⊗[ℤ_[l]] M →ₗ[ℚ_[l]] ℚ_[l] ⊗[ℤ_[l]] N →ₗ[ℚ_[l]] ℚ_[l])
    (h : ∀ x y, F (1 ⊗ₜ x) (1 ⊗ₜ y) = G (1 ⊗ₜ x) (1 ⊗ₜ y)) (x : ℚ_[l] ⊗[ℤ_[l]] M)
    (y : ℚ_[l] ⊗[ℤ_[l]] N) : F x y = G x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a' y =>
      rw [tmul_eq_smul_one_tmul_padic a, tmul_eq_smul_one_tmul_padic a', map_smul, map_smul, LinearMap.smul_apply, map_smul,
        map_smul, LinearMap.smul_apply, h]

def traceFamilyPairing {d : ℕ} (T : TrFam l d) {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) (i j : ℕ) :
    RationalAdicCohomology l X i →ₗ[ℚ_[l]] RationalAdicCohomology l X j →ₗ[ℚ_[l]] ℚ_[l] :=
  if h : UnitarySimilitudeShimura.SP d f ∧ i + j = 2 * d then (T.exists_pairing h.1 h.2).exists.choose.2 else 0

theorem traceFamilyPairing_spec {d : ℕ} (T : TrFam l d) {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ}
    (h : i + j = 2 * d) : ∃ B : IntegralAdicCohomology l X i →ₗ[ℤ_[l]] IntegralAdicCohomology l X j →ₗ[ℤ_[l]] ℤ_[l],
      (∀ n x y, (PadicInt.toZModPow n (B x y) : ZMod (l ^ n)) = T.t f n (mulN _ h (x.1 n) (y.1 n))) ∧
      ∀ x y, traceFamilyPairing T f i j (1 ⊗ₜ x) (1 ⊗ₜ y) = (B x y : ℚ_[l]) := by
  rw [traceFamilyPairing, dif_pos ⟨hf, h⟩]
  exact ⟨_, (T.exists_pairing hf h).exists.choose_spec.1, (T.exists_pairing hf h).exists.choose_spec.2⟩

theorem traceFamilyPairing_tr_left {d : ℕ} (T : TrFam l d) {X Y : UnitarySimilitudeShimura.SmallScheme₃} (f : Y ⟶ UnitarySimilitudeShimura.Sp Qb) (c : X ⟶ Y) {i j : ℕ}
    (hf : UnitarySimilitudeShimura.SP d f) (hc : UnitarySimilitudeShimura.IsFiniteEtale c) (h : i + j = 2 * d) (x : IntegralAdicCohomology l X i) (y : IntegralAdicCohomology l Y j) :
    traceFamilyPairing T f i j (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) i) x) (1 ⊗ₜ y) =
      traceFamilyPairing T (c ≫ f) i j (1 ⊗ₜ x) (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull c (Zn l n) j) y) := by
  have := hc.1
  have := hc.2
  obtain ⟨BY, hY1, hY2⟩ := traceFamilyPairing_spec T hf h
  obtain ⟨BX, hX1, hX2⟩ := traceFamilyPairing_spec T (sp_comp_of_fe hf c hc) h
  rw [hY2, hX2]
  refine congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [hY1, hX1, IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply, tr_mulN, T.tr f c hf hc]

theorem traceFamilyPairing_tr_right {d : ℕ} (T : TrFam l d) {X Y : UnitarySimilitudeShimura.SmallScheme₃} (f : Y ⟶ UnitarySimilitudeShimura.Sp Qb) (c : X ⟶ Y) {i j : ℕ}
    (hf : UnitarySimilitudeShimura.SP d f) (hc : UnitarySimilitudeShimura.IsFiniteEtale c) (h : i + j = 2 * d) (x : IntegralAdicCohomology l Y i) (y : IntegralAdicCohomology l X j) :
    traceFamilyPairing T f i j (1 ⊗ₜ x) (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.tr c (Zn l n) j) y) =
      traceFamilyPairing T (c ≫ f) i j (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull c (Zn l n) i) x) (1 ⊗ₜ y) := by
  have := hc.1
  have := hc.2
  obtain ⟨BY, hY1, hY2⟩ := traceFamilyPairing_spec T hf h
  obtain ⟨BX, hX1, hX2⟩ := traceFamilyPairing_spec T (sp_comp_of_fe hf c hc) h
  rw [hY2, hX2]
  refine congrArg (fun z : ℤ_[l] => (z : ℚ_[l])) (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [hY1, hX1, IntegralAdicCohomology.tr_apply, IntegralAdicCohomology.pull_apply, mulN_tr, T.tr f c hf hc]

theorem traceFamilyPairing_nondegenerate {d : ℕ} (T : TrFam l d) {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ}
    (h : i + j = 2 * d) (x : RationalAdicCohomology l X i) (hx : ∀ y, traceFamilyPairing T f i j x y = 0) : x = 0 := by
  obtain ⟨B, h1, h2⟩ := traceFamilyPairing_spec T hf h
  exact AllFin.nondeg (allFin_of_smoothProper hf) i j (fun n => (mulN _ h).compr₂ (T.t f n))
    (fun n x hx => T.nondeg₁ hf h x hx) B h1 _ h2 x hx

variable (l) in
theorem adic_poincare_duality : ∀ d : ℕ, ∃ b : ∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (_ : X ⟶ UnitarySimilitudeShimura.Sp Qb) (i j : ℕ),
    (W l).H X i →ₗ[ℚ_[l]] (W l).H X j →ₗ[ℚ_[l]] ℚ_[l],
    (∀ {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp Qb) i j, UnitarySimilitudeShimura.SP d f → i + j = 2 * d → ∀ x, (∀ y, b f i j x y = 0) → x = 0) ∧
    ∀ {X Y : UnitarySimilitudeShimura.SmallScheme₃} (f : Y ⟶ UnitarySimilitudeShimura.Sp Qb) (c : X ⟶ Y) i j, UnitarySimilitudeShimura.SP d f → UnitarySimilitudeShimura.IsFiniteEtale c → i + j = 2 * d →
      (∀ x y, b f i j ((W l).tr c i x) y = b (c ≫ f) i j x ((W l).pull c j y)) ∧
      ∀ x y, b f i j x ((W l).tr c j y) = b (c ≫ f) i j ((W l).pull c i x) y := by
  intro d
  obtain ⟨T⟩ := TrFam.nonempty l d
  refine ⟨fun {X} f i j => traceFamilyPairing T f i j, ?_, ?_⟩
  · exact fun f i j hf h x hx => traceFamilyPairing_nondegenerate T hf h x hx
  · intro X Y f c i j hf hc h
    constructor
    · intro x y
      exact padic_bilinear_apply_eq_of_one_tmul ((traceFamilyPairing T f i j).comp ((W l).tr c i))
        ((traceFamilyPairing T (c ≫ f) i j).compl₂ ((W l).pull c j)) (fun x y => traceFamilyPairing_tr_left T f c hf hc h x y) x y
    · intro x y
      exact padic_bilinear_apply_eq_of_one_tmul ((traceFamilyPairing T f i j).compl₂ ((W l).tr c j))
        ((traceFamilyPairing T (c ≫ f) i j).comp ((W l).pull c i)) (fun x y => traceFamilyPairing_tr_right T f c hf hc h x y) x y

end EtaleCohomologyTheory
end
end
