import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WeilPairing.NonvanishingPeriods
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open WeilPairingLegendre
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) {n : Type} [Fintype n] [DecidableEq n]
variable {y : k}

theorem disc_val (h : y ∈ disc X) {w : Pl k} (hw : w ∉ X.conn) : w.valuation k y ≤ 1 := by
  obtain ⟨a, a1, a2⟩ := h w hw
  have h1 : w.valuation k (a * y) ≤ 1 := w.valuation_le_one (K := k) (⟨_, (mem_std X).1 a2 ()⟩ : 𝓞 k)
  rwa [map_mul, (w.valuation_le_one (K := k) a).eq_of_not_lt (mt (w.valuation_lt_one_iff_mem a).1 a1), one_mul] at h1

theorem disc_int (h : y ∈ disc X) (l : ∀ σ ∈ X.Φ, ‖X.ι (σ y)‖ ≤ 1) : IsIntegral ℤ y := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k y fun w =>
    (em (w ∈ X.conn)).elim (fun ⟨σ, a, b⟩ => (Ad.norm_le_one b y).1 (l σ a)) (disc_val X h)
  exact a.2

theorem disc_tor (h : y ∈ disc X) : ∀ᶠ r in atTop, y ∈ tor X r := by
  filter_upwards [eventually_all.2 fun σ : k →+* ℂ => (geom p ‖X.ι (σ y)‖).eventually_le_const one_pos] with r hr
  exact ⟨h, disc_int X (y := p ^ r * y) (by simpa using (disc X).nsmul_mem h (p ^ r)) fun σ _ => by simpa [WeilPairingLegendre.norm_p, mul_comm] using hr σ⟩

theorem card_Tor (hX : X.mixed = ∅) (r : ℕ) : Fintype.card (Tor X r) ≤ (p ^ r) ^ X.Φ.card := by
  obtain ⟨c, hc⟩ := exists_conj X
  have key {y z : k} (hy : y ∈ disc X) (hz : z ∈ disc X) (i : IsIntegral ℤ (y + c z)) : IsIntegral ℤ y := disc_int X hy fun σ hσ => by
    obtain ⟨w, hw, -⟩ := Ad.existsUnique_induces X.ι (ComplexEmbedding.conjugate σ)
    have := (Ad.norm_le_one hw z).2 (disc_val X hz fun m => hX.subset ⟨m, _, fun a => (X.type σ).1 a hσ, hw⟩)
    have := (complexPadicIntegers X.ι).sub_mem (norm_int X i σ) this
    rwa [map_add, hc, show ComplexEmbedding.conjugate σ z = star (σ z) from rfl, add_sub_cancel_right] at this
  have cc (y) : c (c y) = y := (Classical.arbitrary (k →+* ℂ)).injective (by simp [hc])
  have deg : Module.finrank ℚ k = X.Φ.card + X.Φ.card := by
    rw [← Embeddings.card k ℂ, ← X.Φ.card_add_card_compl]
    exact congrArg _ (Finset.card_bijective ComplexEmbedding.conjugate star_involutive.bijective fun σ => by simp [X.type])
  have card : Nat.card (𝓞 k ⧸ Ideal.span {algebraMap ℤ (𝓞 k) (p ^ r)}) = (p ^ r) ^ X.Φ.card * (p ^ r) ^ X.Φ.card := by
    refine (Ideal.absNorm_span_singleton _).trans ?_
    rw [Algebra.norm_algebraMap, RingOfIntegers.rank, deg, ← pow_add]; simp
  have := Nat.finite_of_card_ne_zero (card.trans_ne (by simp [hp.out.ne_zero]))
  rw [← Nat.mul_self_le_mul_self_iff, ← card, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  obtain ⟨f, hf⟩ : ∃ f : Tor X r × Tor X r → 𝓞 k, ∀ a, algebraMap _ k (f a) = p ^ r * a.1.out.1 + c (p ^ r * a.2.out.1) :=
    ⟨fun a => ⟨_, IsIntegral.add a.1.out.2.2 (map_isIntegral_int c a.2.out.2.2)⟩, fun _ => rfl⟩
  refine Nat.card_le_card_of_injective (fun a => Ideal.Quotient.mk _ (f a)) fun a b e => ?_
  obtain ⟨z, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)
  have i : IsIntegral ℤ (a.1.out.1 - b.1.out.1 + c (a.2.out.1 - b.2.out.1)) := by
    refine (congrArg _ (mul_left_cancel₀ (a := (p : k) ^ r) (by simp [hp.out.ne_zero]) ?_)).mpr z.isIntegral_coe
    have := congrArg (algebraMap _ k) e
    simp only [map_sub, hf, map_mul, map_pow, map_natCast] at this ⊢
    linear_combination this
  have d (a b : Tor X r) : a.out.1 - b.out.1 ∈ disc X := (disc X).sub_mem a.out.2.1 b.out.2.1
  have j := map_isIntegral_int c i
  rw [map_add, cc, add_comm] at j
  exact Prod.ext (a.1.out_eq.symm.trans ((mk_eq_iff _ _).2 (key (d _ _) (d _ _) i))) (a.2.out_eq.symm.trans ((mk_eq_iff _ _).2 (key (d _ _) (d _ _) j)))

variable {G : (Unit × X.Φ → ℂ) → ℂ}

theorem mean_le (hX : X.mixed = ∅) (r : ℕ) (h : G ∈ loc X) : ‖X.ι ((Fintype.card (Tor X r) : ℂ)⁻¹ * ∑ a : Tor X r, G (pt X a.out))‖ ≤ 1 := by
  classical
  obtain ⟨c, c0, fn⟩ := Fn.isFn h
  have mem (y : k) : y ∈ tor X r ↔ y ∈ disc X ∧ emb X.Φ ((((p : 𝓞 k) ^ r : 𝓞 k) : k) • fun _ => y) ∈ stdLat X.Φ Unit :=
    and_congr_right' (by simp [mem_std, mem_integralClosure_iff])
  have := X.norm_trace_le c fn (a := p ^ r) (by simp [hp.out.ne_zero]) (x := 0) (c0 (map_zero _)) (Finset.univ.image fun (a : Tor X r) _ => a.out.1)
    (Finset.forall_mem_image.2 fun a _ => (mem _).1 a.out.2) fun y a b => by
      let z : tor X r := ⟨y (), (mem _).2 ⟨a, b⟩⟩
      refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (Submodule.Quotient.mk z)), (mem_std X).2 fun _ => (mk_eq_iff z _).1 rfl⟩, fun y' ⟨m, e⟩ => ?_⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
      rw [(mk_eq_iff z a).2 ((mem_std X).1 e ())]
  rw [Finset.sum_image fun a _ b _ e => Quotient.out_injective (Subtype.ext (congrFun e ()))] at this
  simp only [zero_add] at this
  have le : ‖X.ι (Fintype.card (Tor X r) : ℂ)⁻¹‖ ≤ (p ^ r) ^ X.Φ.card := by
    rw [map_inv₀, norm_inv, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Padic.valuation_natCast, _root_.zpow_neg, inv_inv]
    exact_mod_cast (Nat.le_of_dvd Fintype.card_pos pow_padicValNat_dvd).trans (card_Tor X hX r)
  rw [map_mul]
  exact (norm_mul_le_of_le le this).trans (by simp [WeilPairingLegendre.norm_p, hp.out.ne_zero])

theorem exists_addChar_eq_expTrace (r : ℕ) (χ : AddChar (Tor X r) ℂ) : ∃ a : 𝓞 k, ∀ y : tor X r, χ (Submodule.Quotient.mk y) = etr (a * y.1) := by
  have surj : Function.Surjective fun y : tor X r => (Submodule.Quotient.mk y : Tor X r) := Submodule.Quotient.mk_surjective _
  have (a : 𝓞 k) : ∃ ψ : AddChar (Tor X r) ℂ, ∀ y : tor X r, ψ (Submodule.Quotient.mk y) = etr (-(a * y.1)) := by
    have e (y : tor X r) : etr (-(a * (Submodule.Quotient.mk y : Tor X r).out.1)) = etr (-(a * y.1)) := eq_of_div_eq_one (by
      rw [← AddChar.map_sub_eq_div, neg_sub_neg, ← mul_sub, etr_eq_one_of_isIntegral (a.isIntegral_coe.mul ((mk_eq_iff y _).1 rfl))])
    exact ⟨⟨fun q => etr (-(a * q.out.1)), (e 0).trans (by simp),
      surj.forall₂.2 fun y z => (e (y + z)).trans (by simp only [e, Submodule.coe_add, mul_add, neg_add, AddChar.map_add_eq_mul])⟩, e⟩
  choose ψ hψ using this
  obtain ⟨h, H⟩ := WeilPairingLegendre.exists_fourier X
  obtain ⟨A, _, a, card, z⟩ := H r
  have : ∑ i, ∑ q, (χ * ψ (a i)) q ≠ 0 := by
    rw [Finset.sum_comm, Fintype.sum_eq_single 0 (surj.forall.2 fun y ne => ?_)]
    · simp [card, hp.out.ne_zero]
    simp only [AddChar.mul_apply, hψ, ← Finset.mul_sum, z y y.2.2 fun i => ne ((Submodule.Quotient.mk_eq_zero _).2 i), mul_zero]
  obtain ⟨i, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  refine ⟨a i, fun y => eq_of_div_eq_one ?_⟩
  rw [div_eq_mul_inv, ← AddChar.map_neg_eq_inv, ← hψ]
  exact DFunLike.congr_fun (AddChar.sum_ne_zero_iff_eq_zero.1 ne) _

theorem der_le_one (hX : X.mixed = ∅) (h : G ∈ loc X) (per : ∀ z, ∀ l ∈ stdLat X.Φ Unit, G (z + l) = G z) (σ) :
    ‖X.ι (der (dir X σ) G 0)‖ ≤ ‖X.Ω σ‖ := by
  classical
  obtain ⟨P⟩ := X.nonempty_params
  obtain ⟨C, hC⟩ := der_near X σ
  have pos := norm_pos_iff.2 (Ω_ne_zero X σ)
  obtain ⟨r, r1, r2⟩ := (((geom p C).eventually_le_const pos).and ((geom p ‖X.ι (P.ω σ)‖).eventually_le_const pos)).exists
  have near {u v : ℂ_[p]} (a : ‖u - v‖ ≤ ‖X.Ω σ‖) (b : ‖v‖ ≤ ‖X.Ω σ‖) : ‖u‖ ≤ ‖X.Ω σ‖ := by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have (χ : AddChar (Tor X r) ℂ) : ∃ E ∈ loc X, (∀ y : tor X r, E (pt X y) = χ (Submodule.Quotient.mk y)) ∧ ‖X.ι (der (dir X σ) E 0)‖ ≤ ‖X.Ω σ‖ := by
    obtain ⟨a, ha⟩ := exists_addChar_eq_expTrace X r χ
    obtain ⟨E, m, v⟩ : ∃ E ∈ loc X, ∀ y ∈ tor X r, E (pt X y) = etr (a * y) :=
      ⟨_, (chr_loc X r).comp (loc X).one_mem (.mulLeft ℂ (pt X a)) (forall_pt X fun y i => by simpa [pt_mul, pt_mem] using a.isIntegral_coe.mul i) (by simp),
        fun y hy => by rw [Function.comp, LinearMap.mulLeft_apply, pt_mul, chr_pt]; rw [mul_left_comm]; exact a.isIntegral_coe.mul hy.2⟩
    have e : E 0 = 1 := by simpa using v 0 (zero_mem _)
    exact ⟨E, m, fun y => by rw [v y y.2, ha], near ((hC r E a m a.isIntegral_coe (by simpa [e] using v)).trans r1)
      (by simpa [e, pos] using norm_int X a.isIntegral_coe σ)⟩
  choose E m v b using this
  obtain ⟨c, hc⟩ : ∃ c : AddChar (Tor X r) ℂ → ℂ, ∀ χ, c χ = (Fintype.card (Tor X r) : ℂ)⁻¹ * ∑ a : Tor X r, G (pt X a.out) * χ (-a) := ⟨_, fun _ => rfl⟩
  have le (χ) : ‖X.ι (c χ)‖ ≤ 1 := by
    simpa only [hc, Pi.mul_apply, v, Submodule.Quotient.mk_out, AddChar.inv_apply] using mean_le X hX r (mul_mem h (m χ⁻¹))
  have := close X P (r := r) h ((loc X).sum_mem (t := .univ) fun χ _ => Fn.smul (m χ) (le χ)) (fun y hy => by
    lift y to tor X r using hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, hc, mul_assoc, Finset.sum_mul, ← AddChar.map_add_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero]
    simpa [mul_comm (G _)] using per (pt X (Submodule.Quotient.mk y : Tor X r).out) _ ((pt_mem X).2 ((mk_eq_iff y _).1 rfl))) σ
  rw [dist_eq_norm] at this
  refine near (this.trans r2) ?_
  rw [der, (HasFDerivAt.sum (u := .univ) fun χ _ => (Fn.an (m χ) (z := 0) rfl).differentiableAt.hasFDerivAt.const_smul (c χ)).fderiv,
    ContinuousLinearMap.sum_apply, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos.le fun χ _ => by simpa using norm_mul_le_of_le (le χ) (b χ)

end ArtinSoluble.Z.K.Katz
