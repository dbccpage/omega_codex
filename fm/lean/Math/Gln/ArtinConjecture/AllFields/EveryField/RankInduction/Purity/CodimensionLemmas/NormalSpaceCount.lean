import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
open ArtinSoluble.CA IsLocalRing Module LocalRingUniversalProperty
variable {O R B K τ W : Type} [CommRing O] [CommRing R] [CommRing B] [Field K] {I : Ideal R}

theorem exists_stalk [IsNoetherianRing (R ⧸ I)] (g : R →+* K) (l : I ≤ RingHom.ker g) : ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : IsNoetherianRing L) (φ : R →+* L)
    (ψ : L →+* K), IsGerm I (RingHom.ker g) φ ∧ (∀ r, ψ (φ r) = g r) ∧ ringKrullDim L = codim I (RingHom.ker g) := by
  have pr := RingHom.ker_isPrime g
  have su := Ideal.Quotient.mk_surjective (I := I)
  have := Ideal.map_isPrime_of_surjective su (I.mk_ker.le.trans l)
  have mem (r) := Ideal.mem_quotient_iff_mem l (x := r)
  unfold codim
  generalize Ideal.map (Ideal.Quotient.mk I) (RingHom.ker g) = q at *
  obtain ⟨L, _, _, _, _, _⟩ := VerticalConstants.exists_stalk q
  refine ⟨L, ‹_›, ‹_›, ‹_›, (algebraMap _ L).comp (Ideal.Quotient.mk I), IsLocalization.lift (M := q.primeCompl) (g := Ideal.Quotient.lift I g l) fun ⟨y, m⟩ => ?_,
    ⟨pr, (IsLocalization.AtPrime.isUnit_to_map_iff L q _).trans (mem _).not, fun x => ?_, fun {r} => ?_⟩, fun r => IsLocalization.lift_eq .., IsLocalization.AtPrime.ringKrullDim_eq_height q L⟩
  · obtain ⟨y, rfl⟩ := su y; exact .mk0 _ ((mem y).not.1 m)
  · obtain ⟨⟨r, u, m⟩, e⟩ := IsLocalization.surj q.primeCompl x
    obtain ⟨r, rfl⟩ := su r; obtain ⟨u, rfl⟩ := su u
    exact ⟨r, u, (mem u).not.1 m, (mul_comm ..).trans e⟩
  · simp only [sat_iff pr, RingHom.comp_apply, IsLocalization.map_eq_zero_iff q.primeCompl, Subtype.exists, su.exists, Ideal.mem_primeCompl_iff, mem, exists_prop,
      ← map_mul, Ideal.Quotient.eq_zero_iff_mem]

theorem exists_normalFormPairs [IsNoetherianRing (R ⧸ I)] (g : R →+* K) {q} (e : RingHom.ker g = q) (l : I ≤ q) : ∃ (n : ℕ) (ν : Fin n → q →ₛₗ[g] K), codim I q ≤ n ∧
    (∀ i (r : q), r.1 ∈ I → ν i r = 0) ∧ ∀ j, ∃ r, ∀ i, ν i r = 0 ↔ i ≠ j := by
  subst e
  obtain ⟨L, _, _, _, φ, ψ, G, e, dim⟩ := exists_stalk g l
  obtain ⟨χ, hχ⟩ : ∃ χ : ResidueField L →+* K, ∀ r, χ (residue L (φ r)) = g r :=
    ⟨Ideal.Quotient.lift _ ψ (show _ ≤ RingHom.ker ψ from G.max ▸ Ideal.map_le_iff_le_comap.2 fun r m => (e r).trans m), e⟩
  let b := finBasis (ResidueField L) (CotangentSpace L)
  let c : RingHom.ker g →ₛₗ[φ] maximalIdeal L := φ.toSemilinearMap.restrict fun r m u => G.unit.1 u m
  have sm (r x i) : χ (b.repr (φ r • x) i) = g r * χ (b.repr x i) := by rw [← algebraMap_smul (ResidueField L), map_smul, ← hχ, ← map_mul]; rfl
  refine ⟨_, fun i => ⟨⟨fun r => χ (b.repr (Ideal.toCotangent _ (c r)) i), by simp only [map_add, Finsupp.add_apply, implies_true]⟩, fun r x => ?_⟩, ?_, fun i r m => ?_, fun j => ?_⟩
  · simp only [c.map_smulₛₗ, (Ideal.toCotangent _).map_smul, sm, smul_eq_mul]
  · rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact WithBot.coe_le_coe.1 (dim.ge.trans (ringKrullDim_le_spanFinrank_maximalIdeal L))
  · simp [show c r = 0 from Subtype.ext (G.zero m)]
  obtain ⟨x, hx⟩ := Ideal.toCotangent_surjective _ (b j)
  obtain ⟨r, u, (n : g u ≠ 0), e⟩ := G.surj x
  have m : r ∈ RingHom.ker g := G.unit.not_left.1 (e ▸ Ideal.mul_mem_left _ (φ u) x.2)
  refine ⟨⟨r, m⟩, fun i => ?_⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk, show c ⟨r, m⟩ = φ u • x from Subtype.ext e.symm, (Ideal.toCotangent _).map_smul, sm, hx]
  simp [n, Finsupp.single_apply_eq_zero]

theorem exists_gens [IsNoetherianRing (R ⧸ I)] (g : R →+* K) {q} (e : RingHom.ker g = q) (l : I ≤ q) (reg : RegAt I q) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → R), Fintype.card ι = codim I q ∧ (∀ i, a i ∈ q) ∧ ∀ r ∈ q, ∃ u ∉ q, ∃ c : ι → R, u * r - ∑ i, c i * a i ∈ I := by
  subst e
  obtain ⟨L, _, _, _, φ, -, G, -, dim⟩ := exists_stalk g l
  obtain ⟨s, c, e⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal L).fg_of_isNoetherianRing
  choose a u un h using G.assoc
  refine ⟨s, inferInstance, (a ·), WithBot.coe_injective ?_, fun x => G.unit.not_left.1 fun k => e.le (Submodule.subset_span x.2) ((h x).symm ▸ (un _).mul k), fun r m => ?_⟩
  · rw [← dim, Fintype.card_coe, c]; exact (isRegularLocalRing_iff L).1 (G.regAt.1 reg)
  have le : maximalIdeal L ≤ (I ⊔ .span (.range fun x : s => a x)).map φ := e.ge.trans <| Ideal.span_le.2 fun x m => by
    rw [h x]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨x, m⟩, rfl⟩)))
  obtain ⟨u, n, m⟩ := (sat_iff G.prime).1 ((G.mem_map le_sup_left).1 (le fun u => G.unit.1 u m))
  obtain ⟨y, my, z, mz, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 mz
  exact ⟨u, n, c, by simpa [← e]⟩

theorem exists_proj {ι T : Type} [Fintype ι] (v : ι → T → K) :
    ∃ pr : (T → K) →ₗ[K] ι → K, ∀ (c : ι → K) (x : T → K), (∀ r, x r = ∑ i, v i r * c i) → pr x = 0 → ∀ r, x r = 0 := by
  let L := Fintype.linearCombination K v
  obtain ⟨s, e⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨pr, rfl⟩ := s.exists_extend
  refine ⟨pr, fun c x h z r => ?_⟩
  have : L (pr x) = x := congrArg Subtype.val (LinearMap.congr_fun e ⟨x, c, by ext; simp [L, Fintype.linearCombination_apply, h, mul_comm]⟩)
  rw [← this, z, map_zero]; rfl

variable [IsDomain B] [Algebra B K] [IsFractionRing B K]

theorem exists_integral [IsNoetherianRing (R ⧸ I)] (g : R →+* B) {q : Ideal R} (ν : q →ₛₗ[(algebraMap B K).comp g] K) (z : ∀ r : q, r.1 ∈ I → ν r = 0) :
    ∃ μ : q →ₛₗ[g] B, ∀ r, μ r = 0 ↔ ν r = 0 := by
  have : IsNoetherian R (R ⧸ I) := 
    (LinearMap.isNoetherian_iff_of_bijective (⟨.id _, Algebra.smul_def⟩ : R ⧸ I →ₛₗ[Ideal.Quotient.mk I] R ⧸ I) Function.bijective_id).2 ‹_›
  obtain ⟨n, a, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (LinearMap.range (I.mkQ ∘ₗ q.subtype)))
  choose x hx using fun i => e.le (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨u, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) fun i => ν (x i)
  choose y hy using h
  have ex (r) : ∃ b, algebraMap B K b = u.1 • ν r := by
    obtain ⟨c, k⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (e.ge ⟨r, rfl⟩)
    simp only [← hx, ← map_smul, ← map_sum] at k
    rw [← sub_eq_zero.1 ((ν.map_sub _ _).symm.trans (z (∑ i, c i • x i - r) (Ideal.Quotient.eq.1 k)))]
    exact ⟨∑ i, g (c i) * y i, by simp [hy, Finset.smul_sum]⟩
  choose μ h using ex
  have inj := IsFractionRing.injective B K
  exact ⟨⟨⟨μ, fun _ _ => inj (by simp [h])⟩, fun _ _ => inj (by simp [h])⟩, fun r => (map_eq_zero_iff _ inj).symm.trans <| by
    rw [LinearMap.coe_mk, AddHom.coe_mk, h]; simp⟩

variable {p : ℕ} [Fact p.Prime] [IsScal p O] [CharZero B] [IsCNL B] [Algebra O B] [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower B K W] [FiniteDimensional K W]

include p in
theorem codim_le {V X : Ideal (Ser O τ)} [IsNoetherianRing (_ ⧸ V)] [IsNoetherianRing (_ ⧸ X)] (f : Ser O τ →ₐ[O] B) (s : Ser O τ →ₐ[O] Ser O τ) [IsLocalHom (f.comp s)]
    (lV : V ≤ RingHom.ker f) (lX : X ≤ RingHom.ker (f.comp s)) (reg : RegAt V (RingHom.ker f)) (ℓ : (Ser O τ → B) →ₗ[B] W)
    (H : ∀ d ∈ Tan (f.comp s) X, ℓ d = 0 → ∃ d' ∈ Tan f V, ∃ u ≠ 0, ∀ r, d' (s r) = u * d r) :
    codim X (RingHom.ker (f.comp s)) ≤ codim V (RingHom.ker f) + finrank K W := by
  have ker (f : Ser O τ →ₐ[O] B) : RingHom.ker ((algebraMap B K).comp f.toRingHom) = RingHom.ker f := RingHom.ker_comp_of_injective _ (IsFractionRing.injective B K)
  obtain ⟨n, ν, le, z, dual⟩ := exists_normalFormPairs _ (ker _) lX
  have ex (i) : ∃ d ∈ Tan (f.comp s) X, ∀ r : RingHom.ker (f.comp s), d r = 0 ↔ ν i r = 0 := by
    obtain ⟨μ, h⟩ := exists_integral _ (ν i) (z i)
    have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective lX)
    obtain ⟨d, t, u, ne, e⟩ := exists_tan_of_normal (p := p) (f.comp s) μ
    have k (r : RingHom.ker (f.comp s)) : d r = 0 ↔ ν i r = 0 := by rw [e, mul_eq_zero_iff_left ne, h]
    exact ⟨d, ⟨t.1, fun r m => (k ⟨r, lX m⟩).2 (z _ _ m)⟩, k⟩
  choose d t hd using ex
  obtain ⟨ι, _, a, card, (ma : ∀ i, f (a i) = 0), gen⟩ := exists_gens _ (ker _) lV reg
  choose u nu c hc using fun r : RingHom.ker (f.comp s) => gen (s r) r.2
  obtain ⟨pr, hpr⟩ := exists_proj (K := K) fun i r => algebraMap B K (f (c r i)) / algebraMap B K (f (u r))
  suffices LinearIndependent B fun i => (pr fun r => algebraMap B K (d i r), ℓ (d i)) by
    rw [← card]; exact le.trans (mod_cast by simpa using ((LinearIndependent.iff_fractionRing B K).1 this).fintype_card_le_finrank)
  refine Fintype.linearIndependent_iff.2 fun x e j => ?_
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, ← pr.map_smul_of_tower, ← ℓ.map_smul, ← map_sum] at e
  obtain ⟨d', t', w, nw, k⟩ := H (∑ i, x i • d i) (sum_mem fun i _ => Submodule.smul_mem _ _ (t i)) (by rw [LinearMap.coe_sum]; exact e.2)
  obtain ⟨r, h⟩ := dual j
  simp only [← hd] at h
  have := hpr (fun i => algebraMap B K (d' (a i)) / algebraMap B K w) _ (fun r => ?_) e.1 r
  · rw [Finset.sum_apply, Fintype.sum_eq_single j fun i n => by simp [(h i).2 n]] at this
    simpa [h] using this
  have := congrArg (algebraMap B K) (sub_eq_zero.1 ((d'.map_sub _ _).symm.trans (t'.2 _ (hc r))))
  simp only [map_sum, t'.1, ma, show f (s r) = 0 from r.2, zero_mul, add_zero, map_mul, k] at this
  simp only [div_mul_div_comm, ← Finset.sum_div, ← this, ← mul_assoc]
  rw [mul_div_cancel_left₀ _ (by simpa [nw] using nu r)]; simp [Algebra.smul_def]

end ArtinAllFields.EF.RankInduction₂.Purity₃.CodimensionLemmas
