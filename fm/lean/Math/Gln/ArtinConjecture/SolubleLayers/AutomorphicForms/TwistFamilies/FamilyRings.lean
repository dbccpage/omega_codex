import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.IwasawaFunctions
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}
  {A B T σ : Type} [CommRing A] [CA.IsCNL A] [CommRing B] [CA.IsCNL B] [TopologicalSpace T] [Fintype σ] {y y' : T → A}

def IsAdicContinuous₂ (y : T → A) : Prop := ∀ (k : ℕ) t, ∀ᶠ s in 𝓝 t, y s - y t ∈ maximalIdeal A ^ k

theorem IsAdicContinuous₂.mul (h : IsAdicContinuous₂ y) (h' : IsAdicContinuous₂ y') : IsAdicContinuous₂ fun t => y t * y' t := fun k t => ((h k t).and (h' k t)).mono fun _ m => Ideal.mul_sub_mul_mem _ m.1 m.2
theorem IsAdicContinuous₂.map (h : IsAdicContinuous₂ y) (j : A →+* B) [IsLocalHom j] : IsAdicContinuous₂ fun t => j (y t) := fun k t => (h k t).mono fun _ m => by
  rw [← map_sub]; exact Ideal.le_comap_pow j k (by rwa [maximalIdeal_comap])
theorem IsAdicContinuous₂.res (h : IsAdicContinuous₂ y) (j : ResidueField A → B) : IsAdicContinuous₂ fun t => j (residue A (y t)) := fun k t => (h 1 t).mono fun s m => by
  simp [show residue A (y s) = residue A (y t) from Ideal.Quotient.eq.2 (by simpa using m)]
theorem IsAdicContinuous₂.cont (h : IsAdicContinuous₂ y) {x : A →+* Qp p} (pt : IsPt (maximalIdeal A) x) : Continuous fun t => x (y t) := Metric.continuous_iff'.2 fun t ε pos => by
  let J : Ideal A := ⟨⟨⟨{a | ‖x a‖ < ε}, fun a b => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)⟩, by simpa⟩,
    fun c a (m : ‖x a‖ < ε) => by simpa using (mul_le_of_le_one_left (norm_nonneg _) (pt.le c)).trans_lt m⟩
  obtain ⟨k, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := J) (fun a m =>
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (pt.lt a m)).eventually_lt_const pos).exists.imp fun n l => by simpa [J]) (IsNoetherian.noetherian _)
  exact (h k t).mono fun s m => by rw [dist_eq_norm, ← map_sub]; exact le m

theorem pt_comp {x : A →+* Qp p} (pt : IsPt (maximalIdeal A) x) (j : B →+* A) [IsLocalHom j] : IsPt (maximalIdeal B) (x.comp j) :=
  ⟨pt.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩, fun _ => pt.le _, fun a m => pt.lt _ (map_nonunit j a m)⟩

variable (A) in
theorem exists_double : ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (s : A →+* Λ) (i j : Λ →+* A), Function.LeftInverse i s ∧ Function.LeftInverse j s ∧
    (∀ a b, i a = i b → j a = j b → a = b) ∧ ∀ a b, residue A a = residue A b → ∃ c, i c = a ∧ j c = b := by
  let Λ := AlgHom.equalizer ((Algebra.ofId A (ResidueField A)).comp (.fst A A A)) ((Algebra.ofId A _).comp (.snd A A A))
  let i : Λ →+* A := (RingHom.fst A A).comp Λ.val.toRingHom
  have : IsLocalHom i := ⟨by
    rintro ⟨⟨a, b⟩, e : residue A a = residue A b⟩ (⟨a, rfl⟩ : IsUnit a)
    obtain ⟨b, rfl⟩ := IsUnit.of_map (residue A) b (e ▸ a.isUnit.map _)
    exact isUnit_iff_exists_inv.2 ⟨⟨(a⁻¹.1, b⁻¹.1), show residue A a⁻¹.1 = residue A b⁻¹.1 by simp [e]⟩, by ext <;> simp⟩⟩
  have := i.domain_isLocalRing
  exact ⟨Λ, _, CA.isCNL_of_finite_of_isLocalRing (algebraMap A Λ) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite A Λ.toSubmodule))), algebraMap _ _, i,
    (RingHom.snd A A).comp Λ.val.toRingHom, fun _ => rfl, fun _ => rfl, fun _ _ a b => Subtype.ext (Prod.ext a b), fun a b e => ⟨⟨(a, b), e⟩, rfl, rfl⟩⟩

theorem exists_glue (M N : H →* Matrix (Fin d) (Fin d) A) (cM : ∀ a b, IsAdicContinuous₂ (M · a b)) (cN : ∀ a b, IsAdicContinuous₂ (N · a b)) (e : ∀ g a b, residue A (M g a b) = residue A (N g a b)) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (s : A →+* Λ) (i j : Λ →+* A) (τ : _), Function.LeftInverse i s ∧ Function.LeftInverse j s ∧
      IsMat (maximalIdeal Λ) H τ ∧ ∀ (g : H) a b, i (τ g a b) = M g a b ∧ j (τ g a b) = N g a b := by
  obtain ⟨Λ, _, _, s, i, j, hi, hj, ext, ex⟩ := exists_double A
  choose t ht using fun g a b => ex _ _ (e g a b)
  obtain ⟨τ, h⟩ : ∃ τ : Γ p → Matrix (Fin d) (Fin d) Λ, ∀ (g : H) a b, i (τ g a b) = M g a b ∧ j (τ g a b) = N g a b := by
    obtain ⟨τ, rfl⟩ := Subtype.val_injective.surjective_comp_right t; exact ⟨τ, ht⟩
  refine ⟨Λ, _, ‹_›, s, i, j, τ, hi, hj, ⟨?_, fun g m g' m' => ?_, fun a b k g m => ?_⟩, h⟩
  · ext a b; rw [← H.coe_one]; apply ext <;> simp only [h] <;> simp [Matrix.one_apply]
  · lift g to H using m; lift g' to H using m'
    ext a b; rw [← H.coe_mul]; apply ext <;> simp only [h, map_mul, Matrix.mul_apply, map_sum]
  have z (a : A) (h : ∀ n : ℕ, a ∈ maximalIdeal A ^ n) : a = 0 :=
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 h)
  obtain ⟨n, le⟩ := CA.chevalley (fun n : ℕ => (maximalIdeal A ^ n).comap i ⊓ (maximalIdeal A ^ n).comap j)
    (Antitone.directed_ge fun _ _ l _ m => ⟨Ideal.pow_le_pow_right l m.1, Ideal.pow_le_pow_right l m.2⟩) (bot_unique fun a m =>
    ext a 0 ((z _ fun n => (Ideal.mem_iInf.1 m n).1).trans i.map_zero.symm) ((z _ fun n => (Ideal.mem_iInf.1 m n).2).trans j.map_zero.symm)) k
  lift g to H using m
  exact (eventually_nhds_subtype_iff (H : Set (Γ p)) g _).1 (((cM a b n g).and (cN a b n g)).mono fun (x : H) m => le (by simpa [h] using m))

variable (E : IntermediateField ℚ_[p] (Qp p)) [fin : FiniteDimensional ℚ_[p] E]

def O : Subalgebra ℤ_[p] (Qp p) where
  carrier := {a | a ∈ E ∧ ‖a‖ ≤ 1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, Phase.nmul a.2 b.2⟩
  add_mem' a b := ⟨add_mem a.1 b.1, Phase.norm_add_le_of_le_ultrametric₄ a.2 b.2⟩
  algebraMap_mem' a := ⟨E.algebraMap_mem a, (norm_algebraMap' (Qp p) a.1).trans_le a.2⟩

instance : Module.Finite ℤ_[p] (O E) := let ⟨_, fg, le⟩ := exists_fg E
  Module.Finite.of_fg (fg.of_le fun a m => le a m.1 m.2 : (O E).toSubmodule.FG)
instance : CA.IsCNL (O E) := have : CA.IsCNL ℤ_[p] := {}; CA.isCNL_of_finite_of_isDomain (algebraMap ℤ_[p] _) (RingHom.finite_algebraMap.2 inferInstance)
instance : IsLocalRing (O E) := CA.IsCNL.isLocalRing
instance : IsNoetherianRing (O E) := CA.IsCNL.isNoetherianRing
instance : IsAdicComplete (maximalIdeal (O E)) (O E) := (inferInstance : CA.IsCNL (O E)).3
theorem completeNoetherianLocal_powerSeries : CA.IsCNL (MvPowerSeries σ A) := {}

theorem mem_max {a : O E} : a ∈ maximalIdeal _ ↔ ‖a.1‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not, isUnit_iff_exists_inv]
  exact ⟨fun ⟨b, e⟩ => le_trans (by simp [← norm_mul, ← Subalgebra.coe_mul, e]) (mul_le_of_le_one_right (norm_nonneg a.1) b.2.2), fun h =>
    ⟨⟨a.1⁻¹, inv_mem a.2.1, by simpa using inv_le_one_of_one_le₀ h⟩, Subtype.ext (mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le h)))⟩⟩
theorem p_mem : (p : O E) ∈ maximalIdeal _ := (mem_max E).2 Log.norm_p_lt
theorem pt_O : IsPt (maximalIdeal _) (O E).val.toRingHom := ⟨⟨E, fin, (·.2.1)⟩, (·.2.2), fun _ => (mem_max E).1⟩

instance : Finite (ResidueField (O E)) :=
  have : IsLocalHom (algebraMap ℤ_[p] (O E)) := ⟨fun a => Function.mtr fun n => (mem_max E).2 ((norm_algebraMap' (Qp p) a.1).trans_lt (PadicInt.not_isUnit_iff.1 n))⟩
  ResidueField.finite_of_finite (R := ℤ_[p]) (.of_injective _ PadicInt.residueField.injective)

theorem continuous_O {y : T → O E} (c : Continuous fun t => (y t).1) : IsAdicContinuous₂ y := fun k t => by
  have n : (p : Qp p) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  refine (Metric.continuous_iff'.1 c t _ (norm_pos_iff.2 n)).mono fun s l => Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow (p_mem E) k)
  rw [dist_eq_norm] at l
  exact ⟨⟨(y s - y t).1 / p ^ k, div_mem (y s - y t).2.1 (pow_mem (natCast_mem E p) k), (norm_div _ _).trans_le (div_le_one_of_le₀ l.le (norm_nonneg _))⟩,
    Subtype.ext (mul_div_cancel₀ _ n).symm⟩

variable (σ) in
open MvPowerSeries in
theorem exists_disc : ∃ (A : Type) (_ : CommRing A) (_ : CA.IsCNL A) (_ : Finite (ResidueField A)) (c : O E →+* A) (_ : IsLocalHom c) (x : Chars p σ → A →+* Qp p)
    (u : Multiplicative (σ → ℤ_[p]) →* A), IsDisc x ∧ IsAdicContinuous₂ u ∧ (∀ g, residue A (u g) = 1) ∧ (∀ χ a, x χ (c a) = a) ∧ ∀ χ g, x χ (u g) = χ g := by
  classical
  have : CA.IsCNL (MvPowerSeries σ (O E)) := completeNoetherianLocal_powerSeries
  have := this.3
  have : IsLocalHom (constantCoeff : MvPowerSeries σ (O E) →+* _) := ⟨fun _ => isUnit_iff_constantCoeff.2⟩
  let φ := MvPowerSeries.map (σ := σ) (O E).val.toRingHom
  have co (a m) : (φ a).coeff m ∈ E ∧ ‖(φ a).coeff m‖ ≤ 1 := (a.coeff m).2
  have sum (a) (χ : Chars p σ) : HasSum (fun m => (φ a).coeff m * Disc.mon (Qp p) χ m) (ev (φ a) χ) := by
    rw [Disc.ev_eq]; exact (TatePairingIwasawaCycle.summable_of_mem E (co a · |>.1) ⟨1, (co a · |>.2)⟩ χ).hasSum
  obtain ⟨x, hx⟩ : ∃ x : Chars p σ → _ →+* Qp p, ∀ a χ, x χ a = ev (φ a) χ := by
    have e (a) (χ : Chars p σ) : algebraMap _ ℂ_[p] (ev (φ a) χ) = ev (MvPowerSeries.map (algebraMap _ ℂ_[p]) (φ a)) χ := by
      rw [← ((sum a χ).map _ (continuous_algebraMap _ ℂ_[p])).tsum_eq, Disc.ev_eq]; simp [Disc.mon]
    have b (a) : Bdd (MvPowerSeries.map (algebraMap _ ℂ_[p]) (φ a)) := ⟨1, fun m => (norm_algebraMap' _ _).trans_le (co a m).2⟩
    have inj := (algebraMap (Qp p) ℂ_[p]).injective
    exact ⟨fun χ => .mk' ⟨⟨fun a => ev (φ a) χ, by simp⟩, fun _ _ => inj ((e _ χ).trans (by simp only [map_mul, Disc.mul_ev (b _) (b _), e]))⟩
      fun _ _ => inj ((e _ χ).trans (by simp only [map_add, Disc.add_ev (b _) (b _), ← e]; rfl)), fun _ _ => rfl⟩
  simp only [← hx] at sum
  have xC (χ a) : x χ (C a) = a := by simp [hx, φ]
  have xX (χ i) : x χ (MvPowerSeries.X i) = coord χ i := by rw [hx, map_X, X_def, Disc.ev_monomial]; simp [Disc.mon, Finsupp.single_apply]
  have le (χ a) : ‖x χ a‖ ≤ 1 := hx a χ ▸ Disc.norm_ev_le (co a · |>.2) χ
  have pt (χ) : IsPt (maximalIdeal _) (x χ) := by
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := Set.range (coord χ)) fun x _ => Algebra.IsIntegral.isIntegral x
    obtain ⟨F, fin, l⟩ : ∃ F : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] F ∧ E ⊔ .adjoin _ (Set.range (coord χ)) ≤ F :=
      ⟨E ⊔ .adjoin _ (Set.range (coord χ)), inferInstance, le_rfl⟩
    rw [sup_le_iff, IntermediateField.adjoin_le_iff] at l
    have : FiniteDimensional ℚ_[p] F.toSubalgebra.toSubmodule := fin
    refine ⟨⟨F, fin, fun a => F.toSubalgebra.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (sum a χ) (.of_forall fun _ =>
      F.sum_mem fun m _ => mul_mem (l.1 (co a m).1) (prod_mem fun s _ => pow_mem (l.2 ⟨s, rfl⟩) _))⟩, le χ, fun a m => ?_⟩
    obtain ⟨g, e, -⟩ := Iwasawa.Adic.exists_decomp a
    have add (a b : Qp p) (h : ‖a‖ < 1) (k : ‖b‖ < 1) := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h k)
    rw [e, map_add, map_sum, xC]
    refine add _ _ ((mem_max E).1 (map_nonunit constantCoeff a m)) (Finset.sum_induction _ (‖·‖ < 1) add (by simp) fun i _ => ?_)
    rw [map_mul, norm_mul, xX]; exact mul_lt_one_of_nonneg_of_lt_one_right (le χ _) (norm_nonneg _) (Disc.coord_lt χ i)
  have : IsLocalHom (C : O E →+* MvPowerSeries σ _) := ⟨fun _ u => by simpa using u.map constantCoeff⟩
  obtain ⟨u, c, one, gen⟩ := (IsFreeFamily.of_hom (p := p) (ι := σ) (g := fun i => .ofAdd (Pi.single i 1)) (.id _) fun _ => rfl).exists_char (maximalIdeal (MvPowerSeries σ (O E)))
    (by simpa only [map_natCast] using map_nonunit (C (σ := σ)) _ (p_mem E)) (fun i => 1 + .X i) (by simp [isUnit_iff_constantCoeff, -isUnit_map_iff])
  have ct : IsAdicContinuous₂ fun g => (u g).1 := fun k t => by
    obtain ⟨U, h⟩ := c k
    exact (((continuous_const_mul t⁻¹).tendsto' t 1 (by simp)).eventually U.mem_nhds_one).mono fun s m => by simpa [mul_sub] using Ideal.mul_mem_left _ (u t).1 (h _ m)
  refine ⟨_, _, ‹_›, .of_injective _ (ResidueField.map (constantCoeff : MvPowerSeries σ (O E) →+* _)).injective, C, ‹_›, x, (Units.coeHom _).comp u,
    ⟨pt, E, φ, fin, fun a => ⟨co a, hx a⟩⟩, ct, fun g => Ideal.Quotient.eq.2 (one g), xC, fun χ => ?_⟩
  exact TatePairingIwasawaCycle.torus_induction (P := fun g => x χ (u (.ofAdd g)) = χ (.ofAdd g)) (isClosed_eq (ct.cont (pt χ)) (TatePairingIwasawaCycle.cont χ)) (by simp)
    (fun i => by simp [gen, xX, coord]) fun a b h k => by simp [h, k]

end ArtinSoluble.X.CohomologyInFamilies.CharacterExtensions
