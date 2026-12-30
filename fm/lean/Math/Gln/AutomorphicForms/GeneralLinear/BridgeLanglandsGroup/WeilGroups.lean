import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Basic

open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies
open ReciprocityAllWeights.RankinSelbergTransfers (Integral Whole integral_whole)
open LocalLanglandsTheory (Qb GQ)

variable {C Ω E T : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] [Field E] [NumberField E] [CommRing T] [TopologicalSpace T]
  {Ψ : C ≃+* ℂ} {Θ : Ω ≃+* Qb} {k : Dic Ψ} {ι : E → T} {ε : T} {Φ : T ≃+* RamanujanSelberg.Ad E} (F : Frame ι ε Φ)

def placeEquiv₃ : RamanujanSelberg.Pl E ≃ Place ε := .ofBijective (fun v => ⟨(pe Φ v, v.asIdeal.absNorm), F.place.2 ⟨v, rfl, rfl⟩⟩)
  ⟨fun _ _ h => pe_injective₃ (congrArg (·.1.1) h), fun v => (F.place.1 v.2).imp fun _ h => Subtype.ext (Prod.ext h.1.symm h.2.symm)⟩
theorem Ae_iff_eventually_cofinite {p : Place ε → Prop} {p' : RamanujanSelberg.Pl E → Prop} (h : ∀ v, p (placeEquiv₃ F v) ↔ p' v) : ForAllButFinitelyMany p ↔ ∀ᶠ v in cofinite, p' v :=
  ae_iff (placeEquiv₃ F).symm fun v => by rw [← h, Equiv.apply_symm_apply]

variable {D : LocalLanglandsTheory.Datum} {N : Datum C Ω D.Z} (M : Match Θ k D N) {κ : E → Ω} {η : E →+* Qb} (hκ : ∀ a, Θ (κ a) = η a) {n : ℕ} (ρ : D.Z → Mat n C)
include M
theorem loc_eq (p : Primes) (x g : D.Z) (c : SU2 C) : N.loc p x g (N.s p c) = D.loc (pr p) x (D.gal g) (su k c) := by
  rw [Datum.loc, LocalLanglandsTheory.Datum.loc, M.w, M.s, map_mul, map_mul, map_inv]
theorem loc_one (p : Primes) (x g : D.Z) : N.loc p x g 1 = D.loc (pr p) x (D.gal g) 1 := by
  rw [Datum.loc, LocalLanglandsTheory.Datum.loc, M.w, map_mul, map_mul, map_inv, map_one]
theorem isImageOfIdeal_galois_prime (p : Primes) (x : D.Z) : IsImageOfIdeal Θ (fun a => N.P p (N.gal x a)) (D.prime (pr p) x) := fun a => by
  refine (M.P p _).trans ⟨fun ⟨y, h, e⟩ => ⟨(D.gal x)⁻¹ • y, ?_, ?_⟩, fun ⟨y, h, e⟩ => ⟨D.gal x • y, h, ?_⟩⟩
  · exact show D.gal x • (D.gal x)⁻¹ • y ∈ _ by rwa [smul_inv_smul]
  · exact (D.gal x).symm_apply_eq.2 (e.trans (M.gal x a))
  · exact (congrArg (D.gal x) e).trans (M.gal x a).symm
include hκ
theorem h_iff (g : D.Z) : N.H κ g ↔ D.H η g := forall_congr' fun a => by rw [← Θ.injective.eq_iff, M.gal, hκ]
theorem weil_iff (v : RamanujanSelberg.Pl E) (p : Primes) (x g : D.Z) (m : ℕ) : N.Weil ι κ (placeEquiv₃ F v) p x g m ↔ D.Weil η v (pr p) x (D.gal g) (-m) := by
  have e (a : 𝓞 E) : (RamanujanBridge.Small (pe Φ v * ι a) ↔ N.P p (N.gal x (κ a))) ↔ (a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom η a ∈ D.prime (pr p) x) :=
    iff_congr ((F.small v a).trans (v.valuation_lt_one_iff_mem a)) ((isImageOfIdeal_galois_prime M p x).mem (hκ a))
  refine and_congr ⟨fun h a => (e a).1 (h a ((integral_whole _).2 a.2)), fun h a t => (e ⟨a, (integral_whole _).1 t⟩).2 (h _)⟩ (and_congr (h_iff M hκ g) ?_)
  rw [deg_iff (isImageOfIdeal_galois_prime M p x) (M.gal g), Int.subNatNat_eq_coe, Nat.cast_zero, zero_sub]
  rfl
theorem isRep_iff : N.IsRep κ ρ ↔ D.IsRep η fun g => mm Ψ (ρ g) := by
  have e : N.H κ = D.H η := funext fun g => propext (h_iff M hκ g)
  have a : ρ 1 = diagonalMatrix (fun _ => 1) ↔ mm Ψ (ρ 1) = 1 := by rw [← (mm_injective Ψ).eq_iff, matrixMap_one]
  have b (g h) : ρ (g * h) = mul (ρ g) (ρ h) ↔ mm Ψ (ρ (g * h)) = mm Ψ (ρ g) * mm Ψ (ρ h) := by rw [← (mm_injective Ψ).eq_iff, matrixMap_mul]
  have c (g) : mul (adj (ρ g)) (ρ g) = diagonalMatrix (fun _ => 1) ↔ (mm Ψ (ρ g))ᴴ * mm Ψ (ρ g) = 1 := by rw [← (mm_injective Ψ).eq_iff, matrixMap_mul, mm_adj_eq_conjTranspose k, matrixMap_one]
  have d := (isInducing_mm₂ k.iso).continuousOn_iff (f := ρ) (s := {g | D.H η g})
  exact ⟨fun h => ⟨a.1 h.1, fun x y p q => (b x y).1 (h.2 x y (e ▸ p) (e ▸ q)), fun x p => (c x).1 (h.3 x (e ▸ p)), d.1 (e ▸ h.4)⟩,
    fun h => ⟨a.2 h.1, fun x y p q => (b x y).2 (h.2 x y (e ▸ p) (e ▸ q)), fun x p => (c x).2 (h.3 x (e ▸ p)), e ▸ d.2 h.4⟩⟩
theorem unr_iff (v : RamanujanSelberg.Pl E) (a : FiniteList C) : N.Unr ι κ ρ (placeEquiv₃ F v) a ↔ D.Unr η (fun g => mm Ψ (ρ g)) v (lm Ψ a) := by
  simp only [Datum.Unr, LocalLanglandsTheory.Datum.Unr, pr.surjective.forall, D.onto.forall, (su k).surjective.forall, weil_iff F M hκ, loc_eq M, ← Ψ.injective.eq_iff, map_tr, map_finiteSum,
    pow_eq, map_pow, lm_sum]
theorem factor_iff (v : RamanujanSelberg.Pl E) (b : FiniteList (C × ℕ)) : N.Factor ι κ ρ (placeEquiv₃ F v) b ↔ D.Factor η (fun g => mm Ψ (ρ g)) v (lm (Prod.map Ψ id) b) := by
  have e (t : C) : mm Ψ (diagonalMatrix fun a : Fin 2 => if a.val = 0 then t else cj t) = !![Ψ t, 0; 0, conj (Ψ t)] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [mm, diagonalMatrix, k.cj]
  simp only [Datum.Factor, LocalLanglandsTheory.Datum.Factor, lm_all, pr.surjective.forall, D.onto.forall, (su k).surjective.forall, (mm_surjective Ψ).forall, Ψ.surjective.forall, weil_iff F M hκ,
    loc_eq M, loc_one M, ← Ψ.injective.eq_iff, ← (mm_injective Ψ).eq_iff, map_tr, map_finiteSum, pow_eq, map_pow, lm_sum, matrixMap_mul, mm_adj_eq_conjTranspose k, map_mul, k.cj, k.nrm, e, specialUnitary_val, map_one,
    Complex.ofReal_eq_one, Prod.map_fst, Prod.map_snd, id, Finset.sum_range, Nat.cast_zero, neg_zero]
omit M hκ in
theorem all_real (k : Dic Ψ) {p : C → Prop} : (∀ t, Fn.im t = 0 → p t) ↔ ∀ t : ℝ, p (Ψ.symm t) :=
  ⟨fun h t => h _ (Ψ.injective (by simp [k.im])), fun h t e => by
    have : (Ψ t).im = 0 := by simpa [k.im] using congrArg Ψ e
    exact Ψ.symm_apply_eq.2 (Complex.ext rfl this.symm : ((Ψ t).re : ℂ) = Ψ t) ▸ h (Ψ t).re⟩
theorem signs_iff [Sp C] (k' : Dic' Ψ) (μ : FiniteList C) : N.Signs κ ρ μ ↔ D.Signs η (fun g => mm Ψ (ρ g)) (lm Ψ μ) := by
  simp only [Datum.Signs, LocalLanglandsTheory.Datum.Signs, all_real k]
  simp only [ExistsUnique, (st k.iso).surjective.forall, h_iff M hκ, M.j, M.ι, ← Ψ.injective.eq_iff, map_tr, map_finiteSum, lm_sum, k'.exp, k'.pi, k.nrm, k.re, k.im, k.i, map_mul,
    map_add, nat_eq, RingEquiv.apply_symm_apply, st_val, ← Complex.ofReal_exp, Complex.ofReal_inj, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Nat.cast_ofNat, map_ofNat]

end GeneralLinearForms.CompletedLFunctionComparison
