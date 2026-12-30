import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.CocycleForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_division_by_prime_pow_homs : ∃ f : ℕ → Multiplicative ℤ_[p] →* Multiplicative (PadicQuotientModule p), ∀ j x, (f j x = 1 ↔ (p : ℤ_[p]) ^ j ∣ x.toAdd) ∧ f j x = f (j + 1) x ^ p := by
  have z : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨fun j => (((1 : Submodule ℤ_[p] ℚ_[p]).mkQ.comp (LinearMap.toSpanSingleton _ _ ((p : ℚ_[p]) ^ j)⁻¹))).toAddMonoidHom.toMultiplicative, fun j x => ⟨?_, ?_⟩⟩
  · refine (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_one.trans (exists_congr fun y => ?_))
    change (y : ℚ_[p]) = (x.toAdd : ℚ_[p]) * _ ↔ _
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ z), eq_comm, mul_comm]
    exact ⟨fun h => PadicInt.ext (by simpa using h), fun h => by rw [h]; simp⟩
  · refine congrArg ofAdd ((congrArg (1 : Submodule ℤ_[p] ℚ_[p]).mkQ ?_).trans (map_nsmul (1 : Submodule ℤ_[p] ℚ_[p]).mkQ p _))
    change (x.toAdd : ℚ_[p]) * _ = p • ((x.toAdd : ℚ_[p]) * _)
    rw [nsmul_eq_mul]
    field_simp
    ring
theorem exists_continuous_log_injective_on_principal_units (p2 : p ≠ 2) : ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u : ℤ_[p]ˣ, ‖(u : ℤ_[p]) - 1‖ < 1 → f u = 1 → u = 1 := by
  obtain ⟨lg, l⟩ := (padic_log_existence p).1
  obtain ⟨f, c, e⟩ := NumberFieldCase₂.exists_continuous_log_hom_padicInt_units l
  refine ⟨f, c, fun u h o => ?_⟩
  obtain ⟨n, n0, k⟩ := isOfFinOrder_iff_pow_eq_one.1 ((((padic_log_existence p).2 lg l).2.1 _ ((NumberFieldCase₂.norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units u))).1 (by rw [← e, o, toAdd_one, map_zero]))
  obtain ⟨a, b, s, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.out.ne_one
  have := emultiplicity_unit_pow_sub_one_eq_add p2 ((PadicInt.norm_lt_one_iff_dvd _).1 h) s a
  rw [Units.val_pow_eq_pow_val, NumberFieldCase₂.isometry_padicIntToPadicComplex.injective ((map_pow _ _ _).trans (k.trans (map_one _).symm)), sub_self, emultiplicity_zero, eq_comm] at this
  exact unit_eq_one_of_emultiplicity_sub_one_eq_top (by simpa using this)
variable {m : ℕ} {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N]
omit hp in
theorem lt_comp_of_ker_le_of_subset {A A' A'' : Type} [CommGroup A] [CommGroup A'] [CommGroup A''] {f : A →* A'} {g : A →* A''} (h : ∀ x, g x = 1 → f x = 1) {d : Ideal (𝓞 F) → A} {T T'} (s : T ⊆ T')
    (l : ComponentsTrivialAt m (fun q => g (d q)) T') : ComponentsTrivialAt m (fun q => f (d q)) T := l.imp fun _ k ν I a b => by
  rw [idealExtension_map]; exact h _ ((idealExtension_map _ _ _).symm.trans (k ν I a fun v n => b v (mt (@s v) n)))
theorem exists_local_symbols_of_padicInt_character [IsAlgClosure F N] (rm : ReciprocityAllExponents) (lj : LocalCompatibilityAllPowers) (lr : LR) (le : ExtensionAndNorm) (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) (z : ∃ ζ : F, IsPrimitiveRoot ζ p) (θ : (N ≃ₐ[F] N) →* Multiplicative ℤ_[p]) (c : Continuous θ)
    (un : ∀ q : Ideal (𝓞 N), q.IsMaximal → (m : 𝓞 N) ∉ q → q.inertia (N ≃ₐ[F] N) ≤ θ.ker) {w : Ideal (𝓞 N)} (pw : IsPlaceOver₃ m w) (g₀ : stabilizer (N ≃ₐ[F] N) w) (o : θ g₀ = ofAdd 1) θ'
    (e : θ' = θ.comp (stabilizer _ w).subtype) : ∃ S : ℕ → 𝓞 N → Multiplicative (PadicQuotientModule p), (∀ j a a', memTowerLayer θ' 0 a → memTowerLayer θ' 0 a' → S j (a * a') = S j a * S j a') ∧ (∀ j a, memTowerLayer θ' 0 a → S j a = S (j + 1) a ^ p) ∧
      (∀ n b, memTowerLayer θ' n b → S n (conjugateProductHom g₀ (p ^ n) b) = 1) ∧ ∃ a, memTowerLayer θ' 0 a ∧ S 1 a ≠ 1 := by
  classical
  subst e
  obtain ⟨f, hf⟩ := exists_division_by_prime_pow_homs (p := p)
  obtain ⟨d, hd⟩ := ((holdsFE F N).2 _ m θ).2 un
  let r : ∀ j, Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ j)) := fun j => (PadicInt.toZModPow j).toAddMonoidHom.toMultiplicative
  have hr : ∀ j x, r j x = 1 ↔ (p : ℤ_[p]) ^ j ∣ x.toAdd := fun j x => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
  have ch : ∀ j, (r j).comp θ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[F] N) := fun j => by
    change IsOpen (((r j).comp θ).ker : Set (N ≃ₐ[F] N))
    convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_ne_zero (-j : ℤ) (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℝ) ≠ 0))).preimage (continuous_toAdd.comp c) using 1
    refine Set.ext fun g => (hr j _).trans ?_
    exact Ideal.mem_span_singleton.symm.trans ((PadicInt.norm_le_pow_iff_mem_span_pow _ j).symm.trans mem_closedBall_zero_iff.symm)
  have fd : ∀ {A : Type} [CommGroup A] (u : _ →* A), Fd m (u.comp θ) fun q => u (d q) := fun u g q a b t => congrArg u (hd g q a b t)
  have lt : ∀ j, ComponentsTrivialAt m (fun q => f j (d q)) ∅ := fun j => lt_comp_of_ker_le_of_subset (fun x k => (hf j x).1.2 ((hr j x).1 k)) (Set.empty_subset _) (rm p m F N p2 pm m0 z j _ (ch j) _ (fd _))
  choose R _ hR using fun j => lr p m F N p2 pm m0 z _ _ (lt j)
  choose l1 _ l2 using fun j => hR j w pw
  have hn : ∀ {a}, memTowerLayer (θ.comp (stabilizer _ w).subtype) 0 a ↔ a ∈ NonzeroDecompositionFixedIntegers F w := and_congr_right fun _ => ⟨fun h g k => h ⟨g, k⟩ (by simp), fun h g _ => h g g.2⟩
  refine ⟨fun j => R j w, fun j a a' h h' => ((l2 j a (hn.1 h)).2.2 a' (hn.1 h')).1, fun j a h => (((l2 j a (hn.1 h)).1 _).1 ?_).symm, fun n b h => ?_, by_contra fun n => ?_⟩
  · refine (((l2 (j + 1) a (hn.1 h)).1 _).2 rfl).imp fun _ k ν I s t u => ?_
    beta_reduce
    rw [← k ν I s t u, idealExtension_map, idealExtension_map, (hf j _).2]
  swap
  · have := (hr 1 _).1 (lj p m F N p2 pm m0 z 1 _ (ch 1) _ w (fd _) pw (lt_comp_of_ker_le_of_subset (fun x k => (hr 1 x).2 ((hf 1 x).1.1 k)) le_rfl ((l1 1).2 fun a h => by_contra fun k => n ⟨a, hn.2 h, k⟩)) g₀.2)
    rw [o, pow_one] at this
    exact PadicInt.prime_p.not_dvd_one this
  obtain ⟨E, _, k⟩ := exists_finiteDimensional_fixingSubgroup_eq _ (ch n)
  have : NumberField E := .of_module_finite F E
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  have mE : ∀ g, g ∈ E.fixingSubgroup ↔ (p : ℤ_[p]) ^ n ∣ (θ g).toAdd := fun g => k ▸ hr n _
  have rE : ∀ s, (p : ℤ_[p]) ^ n ∣ (θ (rs E s)).toAdd := fun s => (mE _).1 (range_galoisRestrictScalars E ▸ ⟨s, rfl⟩)
  have ui : ∀ i < p ^ n, ∀ i' < p ^ n, (p : ℤ_[p]) ^ n ∣ (i : ℤ_[p]) - i' → i = i' := fun i a i' a' u => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at u
    rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt a'] at u
  have tp : ∀ i : ℕ, (θ (g₀.1 ^ i)).toAdd = i := fun i => by simp [o]
  have bE : b ∈ NonzeroDecompositionFixedIntegers E w := ⟨h.1, fun g s => h.2 ⟨rs E g, s⟩ (rE g)⟩
  obtain ⟨a1, a2⟩ := (le p m F N p2 pm m0 z _ E w ((Finset.range (p ^ n)).image (g₀.1 ^ ·)) pw).2 _ (lt n)
  have lo := a2 (Finset.forall_mem_image.2 fun i _ => (g₀ ^ i).2) (fun g _ => by
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 ((θ g).toAdd.appr_lt n)), ?_⟩, ?_⟩
    · simpa [mE, o, neg_add_eq_sub] using Ideal.mem_span_singleton.1 (PadicInt.appr_spec n _)
    · simp only [Finset.mem_image, Finset.mem_range, mE]
      rintro _ ⟨⟨i, a, rfl⟩, u⟩
      rw [ui i a _ ((θ g).toAdd.appr_lt n) (by simpa [o, neg_add_eq_sub] using (Ideal.mem_span_singleton.1 (PadicInt.appr_spec n (θ g).toAdd)).sub u)]) b bE (R n w (conjugateProductHom g₀ (p ^ n) b)) (by
    rw [Finset.prod_image fun i a i' a' u => ui i (Finset.mem_range.1 a) i' (Finset.mem_range.1 a') (by rw [← tp i, ← tp i', show g₀.1 ^ i = g₀.1 ^ i' from u]; simp)]
    exact conjugateProductHom_apply (g₀ := g₀) _ b ▸ ((l2 n _ (hn.1 (h.nm (g₀ := g₀) o).1)).1 _).2 rfl)
  obtain ⟨R', -, a3⟩ := lr p m E N p2 pm m0 (z.elim fun _ z => ⟨_, z.map_of_injective (algebraMap F E).injective⟩) _ _ a1
  obtain ⟨-, _, a4⟩ := a3 w pw
  refine (((a4 b bE).1 _).1 lo).trans (((a4 b bE).1 _).1 ⟨0, fun ν I s _ _ => idealExtension_mem_subgroup _ ⊥ fun q t u => ?_⟩).symm
  obtain ⟨Q, t', rfl⟩ := exists_isMaximal_comap_eq E N q
  obtain ⟨g, v⟩ := (holdsFE E N).1 Q t'
  refine ((holdsNF F N E _ m _ _ (fd (f n))).1 g Q t' (fun x => t.ne_top (top_le_iff.1 (s.1.2.ge.trans (sup_le u ?_)))) v).trans ((hf n _).1.2 (rE g))
  simpa using x
end ProPGrothendieck.RestrictedRamification.B
