import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}

@[simp] theorem toT_cK_eq_inv (g : D.GK) : D.toT S (D.cK g) = (D.toT S g)⁻¹ := toTor_conj rfl

theorem exists_toT_eq (hS : IsPrimeSet D.K S) (t : D.T S) :
    ∃ g : D.GK, (g : 𝔾 p) ∈ D.K1 ∧ eps p g = 1 ∧ D.toT S g = t := by
  have := D.zpFinite_T hS
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (D.T S)
  have sq : ∀ t : D.T S, ∃ s, s * s = t := fun t => by
    obtain ⟨u, hu⟩ := (TorusCoord.isUnit_two D.p_ne_two).exists_right_inv
    refine ⟨e.symm (.ofAdd (u • (e t).toAdd)), ?_⟩
    rw [← map_mul, ← ofAdd_add, ← add_smul, ← two_mul, hu]; simp
  obtain ⟨t, rfl⟩ := sq t
  obtain ⟨t, rfl⟩ := sq t
  obtain ⟨a, ha, rfl⟩ : ∃ a : D.GK, (a : 𝔾 p) ∈ D.Kω ∧ D.toT S a = t := by
    obtain ⟨t, rfl⟩ := sq t
    obtain ⟨a, rfl⟩ := toTor_surjective t
    exact ⟨a * a, D.mem_Kω.2 ⟨(a * a).2, by simp⟩, map_mul _ _ _⟩
  obtain ⟨b, hb, e⟩ : ∃ b : D.GK, (b : 𝔾 p) ∈ D.K1 ∧ D.toT S b = D.toT S a * D.toT S a := by
    have hσ := D.K_le_F D.σ_mem_K
    refine ⟨D.σK * a * D.σK⁻¹ * a, D.mem_K1.2 ⟨mul_mem (D.conj_mem_Kω hσ ha) ha, ?_⟩, by simp⟩
    simp [D.rot_mul_Kω (D.conj_mem_Kω hσ ha) (D.K_le_F a.2), D.rot_conj hσ ha]
  exact ⟨b * (D.cK b)⁻¹, mul_mem hb (inv_mem (D.conj_mem_K1 D.c_mem_F hb)), by simp, by simp [e]⟩

theorem exists_toΓ_eq (t : D.Γ) : ∃ g : D.GK, (g : 𝔾 p) ∈ D.K1 ∧ eps p g = 1 ∧ D.toΓ g = t :=
  D.exists_toT_eq (isLevel_pPlaces _).toIsPrimeSet t

instance instNontrivialΓ : Nontrivial D.Γ := by
  obtain ⟨g, a, -, h⟩ := D.local_rank D.E.v_mem (n := 1) (by have := D.seven_le; omega)
  exact ⟨D.toΓ (g 0), 1, fun e => (h 0 0).1 (by rw [e, map_one]) rfl⟩

theorem toGamma_conjK_eq_one (hg : g ∈ D.F) {x : D.GK} (hx : D.toΓ x = 1) : D.toΓ (D.conjGaloisGroupK g hg x) = 1 := by
  refine toTor_eq_one.2 fun a ha => toTor_eq_one.1 hx (fun x => a (D.conjGaloisGroupK g hg x))
    ⟨ha.continuous.comp (D.conjGaloisGroupK g hg).continuous, fun _ _ => by rw [map_mul, ha.map_mul],
      fun w hw y hy => ha.unram (g • w) (by simpa using hw) _ (Place.conj_mem_I_smul.2 hy), fun y z e => ?_⟩
  let k : D.GK := ⟨_, D.c_central g hg⟩
  have : k * D.conjGaloisGroupK g hg z = D.cK (D.conjGaloisGroupK g hg y) * k := by ext; simp [k, e, mul_assoc]
  have h := congrArg a this
  rw [ha.map_mul, ha.map_mul, ha.conj _ (D.cK _) rfl] at h
  linear_combination h

theorem goodElt_conj (hg : g ∈ D.F) : D.IsNontrivialInGamma (g * x * g⁻¹) ↔ D.IsNontrivialInGamma x := by
  have key : ∀ g ∈ D.F, ∀ x, D.IsNontrivialInGamma (g * x * g⁻¹) → D.IsNontrivialInGamma x := fun g hg x ⟨h, hne⟩ => by
    have hx : x ∈ D.K := by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) h
    exact ⟨hx, fun e => hne (D.toGamma_conjK_eq_one hg e)⟩
  exact ⟨key g hg x, fun h => key g⁻¹ (inv_mem hg) _ (by simpa [mul_assoc] using h)⟩

theorem Aux.goodElt_coe (g : D.GK) : D.IsNontrivialInGamma g ↔ D.toΓ g ≠ 1 := ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

theorem goodElt_pow (hx : x ∈ D.K) {n : ℕ} (hn : n ≠ 0) : D.IsNontrivialInGamma (x ^ n) ↔ D.IsNontrivialInGamma x := by
  lift x to D.GK using hx
  rw [← Subgroup.coe_pow, Aux.goodElt_coe, Aux.goodElt_coe, map_pow, Ne, pow_eq_one_iff_left hn]

theorem isOpen_goodElt : IsOpen {g | D.IsNontrivialInGamma g} := by
  convert D.K.isOpen.isOpenMap_subtype_val _ ((isOpen_compl_singleton (x := 1)).preimage D.toΓ.continuous) using 1
  exact Set.ext fun g => ⟨fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩, fun ⟨y, h, e⟩ => e ▸ ⟨y.2, h⟩⟩

theorem exists_goodElt (hg : g ∈ D.K) (U : LimitField p) : ∃ x ∈ U, x ∈ D.K1 ∧ eps p x = 1 ∧ D.IsNontrivialInGamma (g * x) := by
  by_cases h : D.IsNontrivialInGamma g
  · exact ⟨1, one_mem _, one_mem _, map_one _, by simpa using h⟩
  lift g to D.GK using hg
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨y, h1, h2, rfl⟩ := D.exists_toΓ_eq t
  obtain ⟨n, hn, -, hU⟩ := U.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero (y : 𝔾 p)
  refine ⟨_, hU, pow_mem h1 n, by simp [h2], (Aux.goodElt_coe D (g * y ^ n)).2 ?_⟩
  rw [Aux.goodElt_coe, not_not] at h
  rwa [map_mul, h, one_mul, map_pow, Ne, pow_eq_one_iff_left hn.ne']

theorem good_iff (hw : w ∉ pPlaces p) (hφ : w.IsFrob D.K φ) : D.Good w ↔ D.IsNontrivialInGamma φ := by
  refine ⟨fun ⟨_, g, hg, hK, hne⟩ => ⟨hφ.mem, fun e => ?_⟩, fun h => ⟨hw, φ, hφ.mem_D, h⟩⟩
  obtain ⟨y, hy, rfl⟩ := hφ.D_le (H := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _))
    (D.K.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage D.toΓ.continuous))
    (fun x hx => ⟨⟨x, hx.2⟩, toTor_inertia hw hx.1, rfl⟩) ⟨_, e, rfl⟩ ⟨hg, hK⟩
  exact hne hy

theorem toT_eq_one_of_inert (hw : w ∉ S) (hx : x ∈ D.K) (hD : D.c * x ∈ w.D) {g : D.GK} (hg : (g : 𝔾 p) ∈ w.D) :
    D.toT S g = 1 := by
  lift x to D.GK using hx
  have : D.toT S (D.cK (x * g * x⁻¹) * g⁻¹) = 1 :=
    toTor_inertia hw (by simpa [mul_assoc] using Place.commutator_mem_I hD hg)
  rw [map_mul, toT_cK_eq_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_inv, ← pow_two,
    pow_eq_one_iff_left two_ne_zero] at this
  exact inv_eq_one.1 this

theorem good_smul (hg : g ∈ D.F) : D.Good (g • w) ↔ D.Good w := by
  have key : ∀ g ∈ D.F, ∀ w, D.Good w → D.Good (g • w) := fun g hg w ⟨h, x, hx, hgood⟩ =>
    ⟨by simpa using h, _, Place.conj_mem_D_smul.2 hx, (D.goodElt_conj hg).2 hgood⟩
  exact ⟨fun h => by simpa using key _ (inv_mem hg) _ h, key g hg w⟩

variable {D} in
theorem Good.split (h : D.Good w) : w.Split D.Kc D.K := fun x hx => by
  obtain ⟨hw, g, hg, hK, hne⟩ := h
  exact (D.mem_Kc.1 hx.2).resolve_right fun h => hne (D.toT_eq_one_of_inert hw h (by simpa using hx.1) hg)

theorem c_notMem_prime_of_split (h : w.Split D.Kc D.K) : D.c • w ∉ w.prime D.K := fun ⟨g, hg, e⟩ => by
  have := h (x := g⁻¹ * D.c) ⟨Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]),
    D.Kc.mul_mem (D.Kc.inv_mem (D.setting_le_conjugationFixedField hg)) D.conjugation_mem_conjugationFixedField⟩
  exact D.c_notMem_K (by simpa using mul_mem hg this)

variable {D} in
theorem Good.c_notMem_prime (h : D.Good w) : D.c • w ∉ w.prime D.K := D.c_notMem_prime_of_split h.split

theorem c_notMem_prime_of_mem_pPlaces (h : w ∈ pPlaces p) : D.c • w ∉ w.prime D.K :=
  D.c_notMem_prime_of_split fun _ hx => D.K1_le_K (D.K1_split w h ⟨hx.1, D.basicData_Kc_le_F hx.2⟩)

theorem R_good (h : w ∈ D.R) : D.Good w :=
  let ⟨g, hg, hne⟩ := D.R_good' w h
  ⟨(D.R_deep w h).1.not_mem_pPlaces, g, hg, g.2, hne⟩

theorem isGoodModulus_basePlaces : D.IsGoodModulus D.pR :=
  ⟨⟨(isLevel_pPlaces _).union (D.R_primeSet.mono D.K_le_F), Set.subset_union_right⟩,
    fun _ h h' => D.R_good (h.resolve_left h'), fun w h h' => D.R_deep w (h.resolve_left h')⟩

theorem conjStable_basePlaces : D.CStable D.pR := fun w h =>
  h.imp Place.smul_mem_pPlaces.2 (D.R_primeSet.stable _ D.c_mem_F w)

variable {D} in
theorem CStable.isStable (h : D.CStable S) (hS : IsStable D.K S) : IsStable D.Kc S := fun g hg w hw =>
  (D.mem_Kc.1 hg).elim (hS g · w hw) fun k => by simpa [mul_smul] using h _ (hS _ k w hw)

end ArtinSoluble.R.Setting
