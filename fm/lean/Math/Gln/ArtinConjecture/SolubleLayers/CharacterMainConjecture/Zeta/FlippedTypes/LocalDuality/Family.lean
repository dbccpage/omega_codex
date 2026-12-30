import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Exponential
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Leg.Lin
open PadicHodge (Qp Γ epsL)
open Rec IsLocalRing FamDual Filter
variable {p : ℕ} [Fact p.Prime] (L : Leg p) (z : P.Roots p) (a b : L.𝒢)

def den (χ : Rec.Char p L.𝒢) : ℂ_[p] := (χ.toC a - 1) * (χ.toC b - L.A.eps.toC b)

lemma continuous_val {Λ T : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [TopologicalSpace T] (φ : Λ →+* ℂ_[p]) (le : ∀ a, ‖φ a‖ ≤ 1)
    (lt : ∀ a ∈ maximalIdeal Λ, ‖φ a‖ < 1) {h : T → Λ} (c : IsCont Λ h) : Continuous fun t => φ (h t) := Metric.continuous_iff'.2 fun t ε e => by
  let J : Ideal Λ := ⟨⟨⟨{a | ‖φ a‖ < ε}, fun a b => by simpa using Ser.add_lt' a b⟩, by simpa⟩,
    fun a x h => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (le a)).trans_lt h⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal Λ) (J := J)
    (fun a h => (exists_pow_lt_of_lt_one e (lt a h)).imp fun n h => by simpa [J] using h) (IsNoetherian.noetherian _)
  exact (isCont_self_iff.1 c n t).mono fun _ h => by rw [dist_eq_norm, ← map_sub]; exact hn h

lemma val_unique {χ : Rec.Char p L.𝒢} (φ ψ : Iwasawa ℤ_[p] L.𝒢 →+* padicComplexIntegers₄ p) (h0 : ∀ a : ℤ_[p], (φ (algebraMap _ _ a)).1 = ψ (algebraMap _ _ a))
    (h1 : ∀ g, (φ (Iwasawa.of _ g)).1 = χ.toC g) (h2 : ∀ g, (ψ (Iwasawa.of _ g)).1 = χ.toC g) (x) : (φ x).1 = ψ x := by
  obtain ⟨g₀, m⟩ := IwasawaFamilies.exists_max χ
  obtain ⟨J, _, hp, -, h⟩ := IwasawaFamilies.exists_ideal {φ (Iwasawa.of _ g₀) - 1}
  rw [Iwasawa.ringHom_ext' (F := φ) (F' := ψ) J hp (fun g => J.mem_of_dvd (a := φ (Iwasawa.of _ g₀) - 1) (IwasawaFamilies.dvd_iff.2 (by simpa [h1] using m g))
    (h _ (by simp) (by simpa [h1] using χ.norm_sub_one g₀))) (fun a => Subtype.ext (h0 a)) fun g => Subtype.ext ((h1 g).trans (h2 g).symm)]

lemma isChar {χ : Rec.Char p L.𝒢} {μ : Γ p → (Qp p)ˣ} (h : ∀ g : L.K.fixingSubgroup, μ g = χ (L.A.gal g)) : P.IsChar L.K.fixingSubgroup μ :=
  ⟨fun a x b y => (h (⟨a, x⟩ * ⟨b, y⟩)).trans (by rw [map_mul, map_mul, ← h, ← h]), continuousOn_iff_continuous_restrict.2
    ((Units.continuous_val.comp (χ.comp L.A.gal).continuous).congr fun g => congrArg Units.val (h g).symm)⟩

set_option maxHeartbeats 600000 in
theorem exists_star : ∃ (n : ℕ) (e : Fin n → Γ p → Iwasawa ℤ_[p] L.𝒢) (e' : Fin n → Rec.Char p L.𝒢 → Γ p → ℂ_[p]) (u : Γ p → ℂ_[p]),
    (∀ l, L.IsCoc (e l)) ∧ (∀ l, L.A.IsFamCocycle (e' l)) ∧ (∀ s, ∃ v ∈ CompletedUnramifiedIntegers p L.K, v * u s = 1) ∧
    ∀ (χ : Rec.Char p L.𝒢) (μ : Γ p → (Qp p)ˣ) (f : Iwasawa ℤ_[p] L.𝒢 →ₐ[ℤ_[p]] Qp p), (∀ g : L.K.fixingSubgroup, μ g = χ (L.A.gal g)) →
      (∀ g, f (Iwasawa.of _ g) = χ g) → χ a ≠ 1 → χ b ≠ L.A.eps b → ∀ k, HasIntegerWeights ((L.A.eps / χ).on L.A.art) k →
      ∀ s h, IsExp L.K z (L.A.toGal (L.A.eps / χ)) s (k (Rec.emb L.K s)) h → ∀ g ∈ Rec.comm L.K,
        ∑ l, expStar z μ s (f ∘ e l) * e' l (L.A.eps / χ) g = u s * den L a b χ * h g := by
  have : Finite (ResidueField (Iwasawa ℤ_[p] L.𝒢)) := .of_injective _
    ((PadicInt.residueField (p := p)).injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] L.𝒢 : Iwasawa ℤ_[p] L.𝒢 →+* ℤ_[p])).injective)
  have : CA.IsCNL (Iwasawa ℤ_[p] L.𝒢) := {}
  have := Nonempty.intro (Iwasawa.aug ℤ_[p] L.𝒢)
  obtain ⟨φ, mem, h1, h2, h3⟩ : ∃ φ : Rec.Char p L.𝒢 → Iwasawa ℤ_[p] L.𝒢 →+* ℂ_[p], (∀ x, (φ · x) ∈ iwasawaFunctionRing₂ L.𝒢 (CompletedUnramifiedIntegers p L.K)) ∧
      (∀ g χ, φ χ (Iwasawa.of _ g) = χ.toC g) ∧ (∀ (a : ℤ_[p]) χ, φ χ (algebraMap _ _ a) = algebraMap _ (Qp p) a) ∧ ∀ χ, ∀ a ∈ maximalIdeal _, ‖φ χ a‖ < 1 :=
    let ⟨Φ, h⟩ := Demushkin₂.exists_hom L.K L.𝒢; ⟨fun χ => (Pi.evalRingHom _ χ).comp ((Subring.subtype _).comp Φ), fun x => (Φ x).2, h⟩
  obtain ⟨a, rfl⟩ := L.A.gal_surj a
  obtain ⟨b, rfl⟩ := L.A.gal_surj b
  obtain ⟨X, hX, cont⟩ : ∃ X : L.K.fixingSubgroup →* Iwasawa ℤ_[p] L.𝒢, (∀ g, X g = Iwasawa.of _ (L.A.gal g)) ∧ IsCont (Iwasawa ℤ_[p] L.𝒢) X := by
    refine ⟨(Iwasawa.of ℤ_[p]).comp L.A.gal.toMonoidHom, fun _ => rfl, ((isCont_char_iff (χ := Iwasawa.univChar ℤ_[p] L.𝒢)).2 fun j => ?_).comp L.A.gal.continuous⟩
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar L.𝒢 _ (PComplete.mem_maximalIdeal p ℤ_[p]) j
    rw [Iwasawa.maximalIdeal_eq]; exact eventually_of_mem U.mem_nhds_one hU
  have h4 (χ g) : φ χ (FamDual.cyc _ _ g) = L.A.eps.toC (L.A.gal g) := (h2 _ χ).trans (congrArg (fun u : (Qp p)ˣ => (u.1 : ℂ_[p])) (L.A.eps_gal g)).symm
  have h5 (χ g) : φ χ (FamDual.dag X g) = L.A.toGal (L.A.eps / χ) g := by
    rw [UnitDeterminants.toGal_eq g.2, dagger_apply, map_mul, h4, hX, h1, div_eq_mul_inv, IwasawaFamilies.toC_mul, ← zpow_neg_one χ, IwasawaFamilies.toC_zpow, zpow_neg_one, map_inv]
  have res (χ x) (h : φ χ x = 1) : residue _ x = 1 := by
    rw [← map_one (residue _), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact fun u => (u.map (φ χ)).ne_zero (by simp [h])
  have one (g) := res 1 (X g) (by rw [hX, h1, IwasawaFamilies.toC_one])
  obtain ⟨n, E, E', u, c, c', H⟩ := exists_exp z L.A.odd L.K.fixingSubgroup_isOpen (PComplete.mem_maximalIdeal p _) X cont one
    (fun g => by rw [← mul_dagger_eq_cyclotomic X, map_mul, one, one_mul]; exact res L.A.eps _ (by rw [h5, UnitDeterminants.toGal_eq g.2, div_self', IwasawaFamilies.toC_one])) a b
  have ex (E : L.K.fixingSubgroup → Iwasawa ℤ_[p] L.𝒢) := Subtype.val_injective.extend_apply E 0
  refine ⟨n, fun l => Function.extend Subtype.val (E l) 0, fun l χ g => φ (L.A.eps / χ) (Function.extend Subtype.val (E' l) 0 g),
    fun s => φ 1 (algebraMap ℤ_[p] _ (u s)), fun l => ⟨fun a b => ?_, fun j => ?_⟩, fun l => ⟨fun χ => ⟨fun a ha b hb => ?_, ?_⟩, fun g _ => ?_⟩,
    fun s => ⟨φ 1 (algebraMap ℤ_[p] _ (u s)⁻¹.1), iwasawaFunctionRing₂.apply_mem (mem _) (by simp), by simp only [← map_mul, Units.inv_mul, map_one]⟩, ?_⟩
  · dsimp only; rw [← Subgroup.coe_mul, ex, ex, ex, (c l).mul, hX, smul_eq_mul]
  · simp only [ex, IsLocallyConstant.iff_eventually_eq, Ideal.Quotient.eq]
    rw [jacobson_eq_maximalIdeal _ bot_ne_top]; exact isCont_self_iff.1 (c l).cont j
  · lift a to L.K.fixingSubgroup using ha
    lift b to L.K.fixingSubgroup using hb
    simp only [← Subgroup.coe_mul, ex, (c' l).mul, smul_eq_mul, map_add, map_mul, h5, div_div_cancel]
  · exact continuousOn_iff_continuous_restrict.2 (continuous_val _ (fun x => iwasawaFunctionRing₂.norm_le (mem x) _) (h3 _) ((c' l).cont.congr fun g => (ex _ g).symm))
  · simpa only [zpow_neg_one, div_eq_mul_inv] using iwasawaFunctionRing₂.twist_mem (mem _) L.A.eps_mem (-1)
  rintro χ μ f hμ hf na nb k hk s h ⟨-, μ', c, Ω, hμ', w, e, hc⟩ g hg
  have val (x) : φ χ x = f x := val_unique L (χ := χ) ((φ χ).codRestrict (padicComplexIntegers₄ p) fun x => iwasawaFunctionRing₂.norm_le (mem x) χ)
    (((algebraMap (Qp p) ℂ_[p]).comp f.toRingHom).codRestrict (padicComplexIntegers₄ p) fun x => (PadicComplex.norm_extends p _).trans_le (D.BoundaryPointRing.pt_norm_le f x))
    (fun a => (h2 a χ).trans (congrArg (algebraMap (Qp p) ℂ_[p]) (f.commutes a).symm)) (h1 · χ) (fun g => congrArg (algebraMap (Qp p) ℂ_[p]) (hf g)) x
  have dμ (g : L.K.fixingSubgroup) : (epsL / μ : Γ p → (Qp p)ˣ) g = (L.A.eps / χ) (L.A.gal g) := by rw [Pi.div_apply, hμ, ← L.A.eps_gal]; rfl
  have e : IsExpAt z L.K.fixingSubgroup (epsL / μ) s c Ω := by
    obtain ⟨j, n, x, y, e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨j, n, x, y, e1, by rw [(L.A.hasWts_iff dμ).1 hk, ← w, e2], e3, e4, e5, e6, fun g m => ?_⟩
    rw [← e7 g m, hμ', dμ ⟨g, m⟩, Ab.toGal, dif_pos m]
  obtain ⟨m, g1⟩ := UnitDeterminants.comm_ker (A := L.A) (χ := L.A.eps / χ) hg
  lift g to L.K.fixingSubgroup using m
  have d : (f ((X a - 1) * (X b - FamDual.cyc _ _ b)) : ℂ_[p]) = den L (L.A.gal a) (L.A.gal b) χ := by
    rw [← val]; simp only [map_mul, map_sub, map_one, hX, h1, h4, den]
  have inj := (algebraMap (Qp p) ℂ_[p]).injective
  simp only [div_div_cancel, ex, val]
  rw [H f μ (isChar L hμ) (fun g => by rw [hμ, hX, hf]) (fun e => ?_) s c Ω e (e.mem z L.A.odd L.K.fixingSubgroup_isOpen (isChar L dμ)) g
    (inj ((val _).symm.trans ((h5 _ _).trans g1))), hc g g.2, h2, UniformSpace.Completion.coe_mul, UniformSpace.Completion.coe_mul, d]
  · ring
  rw [e] at d
  exact (mul_eq_zero.1 d.symm).elim (fun e => na (Units.ext (inj (sub_eq_zero.1 e)))) fun e => nb (Units.ext (inj (sub_eq_zero.1 e)))

theorem exists_comm : ∃ (n : ℕ) (x : Fin n → Rec.comm L.K) (e : Fin n → Rec.Char p L.𝒢 → Γ p → ℂ_[p]), (∀ l, L.A.IsFamCocycle (e l)) ∧
    ∀ χ h, IsCocycle L.K (L.A.toGal χ) h → ∀ g ∈ Rec.comm L.K, ∑ l, h (x l) * e l χ g = den L a b χ * h g := by
  obtain ⟨R⟩ := L.A.exists_pres rfl
  obtain ⟨a, rfl⟩ := L.A.gal_surj a
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (R.span_r.ge (Submodule.subset_span ⟨b, rfl⟩))
  obtain ⟨t, m, ht⟩ : ∃ t : Rec.Char p L.𝒢 → Fin _ → ℂ_[p], (∀ v : Rec.Char p L.𝒢 → Fin _ → ℂ_[p], (∀ i, (v · i) ∈ iwasawaFunctionRing₂ L.𝒢 (CompletedUnramifiedIntegers p L.K)) →
      (fun χ => v χ ⬝ᵥ t χ) ∈ iwasawaFunctionRing₂ L.𝒢 (CompletedUnramifiedIntegers p L.K)) ∧ ∀ χ, R.r χ ⬝ᵥ t χ = χ.toC b - L.A.eps.toC b :=
    ⟨fun χ i => (t i).1 χ, fun v h => by simp only [dotProduct]; rw [← Finset.sum_fn]; exact sum_mem fun i _ => mul_mem (h i) (t i).2,
      fun χ => Eq.trans (by rw [Finset.sum_apply, dotProduct_comm]; rfl) (congrFun ht χ)⟩
  refine ⟨_, fun l => ⟨a * R.x l * a.1⁻¹ * (R.x l)⁻¹, Subgroup.commutator_mem_commutator a.2 (R.x_mem l)⟩,
    fun l χ g => R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l, fun l => ⟨fun χ => ?_, fun g _ =>
      Subring.sub_mem _ (Subring.mul_mem _ (m _ R.r_mem) (R.foxDerivative_mem g l)) (Subring.mul_mem _ (m (R.fox · g) (R.foxDerivative_mem g)) (R.r_mem l))⟩, fun χ h c g hg => ?_⟩
  · rw [R.iff, show (fun g => R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l) ∘ R.x = Pi.single l (R.r χ ⬝ᵥ t χ) - R.r χ l • t χ by
      ext i; simp [R.foxDerivative_generator, Pi.single_apply, mul_comm, eq_comm]]
    simp [dotProduct_sub, mul_comm]
  obtain ⟨m, g1⟩ := UnitDeterminants.comm_ker (A := L.A) (χ := χ) hg
  have k {h} (c : IsCocycle L.K (L.A.toGal χ) h) : ∑ l, h (R.x l) * (R.r χ ⬝ᵥ t χ * R.fox χ g l - R.fox χ g ⬝ᵥ t χ * R.r χ l) = R.r χ ⬝ᵥ t χ * h g := by
    change h ∘ R.x ⬝ᵥ ((R.r χ ⬝ᵥ t χ) • R.fox χ g - (R.fox χ g ⬝ᵥ t χ) • R.r χ) = _
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_dotProduct, ((R.iff _ _).1 c).1, ← ((R.iff _ _).1 c).2 g m]; simp
  simp only [UnitDeterminants.apply_comm c a.2 (R.x_mem _)]
  simp only [sub_mul (_ * _), mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [k c, k UnitDeterminants.isCocycle_characterCochain, ht, den, UnitDeterminants.cb, UnitDeterminants.cb, g1, UnitDeterminants.toGal_eq a.2]; ring
end ArtinSoluble.C.Zeta.Flip.Leg.Lin
