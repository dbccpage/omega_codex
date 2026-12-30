import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalReciprocity
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField WithZero Filter
noncomputable section
namespace WeilDeligneTheory.F
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A]
lemma globalArtinMap_spec₂ (h : GlobRec) (k : Fld) [NumberField k] : IsPhiG k (globalArtinMap₂ k) :=
  Classical.epsilon_spec (h k).1.exists
lemma hecke_eq {χ : Gal k →* A} {μ : IdeleGroup₄ k →* A} (h : ∀ a g, globalArtinMap₂ k a = toAb g → μ a = (χ g)⁻¹) :
    hecke k χ = μ := MonoidHom.ext fun a => by
  obtain ⟨g, e⟩ := toAb_surj (globalArtinMap₂ k a)
  rw [h a g e]
  exact Classical.epsilon_spec (p := fun μ : IdeleGroup₄ k →* A =>
    ∀ (a : IdeleGroup₄ k) (g : Gal k), globalArtinMap₂ k a = toAb g → μ a = (χ g)⁻¹) ⟨μ, h⟩ a g e
section top
variable [TopologicalSpace A] [T2Space A] {χ : Gal k →* A}
lemma hecke_lift (h : Continuous χ) : ∃ F : Ab (Gal k) →* A, Continuous F ∧ (∀ g, F (toAb g) = χ g) ∧
    ∀ a, hecke k χ a = (F (globalArtinMap₂ k a))⁻¹ := by
  obtain ⟨F, h1, h2⟩ := ab_lift χ h
  exact ⟨F, h1, h2, fun a => by
    rw [hecke_eq (μ := (F.comp (globalArtinMap₂ k))⁻¹) fun a g e => by simp [e, h2]]; rfl⟩
lemma hecke_spec (h : Continuous χ) (a) (g) (e : globalArtinMap₂ k a = toAb g) : hecke k χ a = (χ g)⁻¹ := by
  obtain ⟨F, -, h2, h3⟩ := hecke_lift h
  rw [h3, e, h2]
lemma hecke_loc (hc : CFT) (h : Continuous χ) (v P hP ho) (w : WW k P) (g : Gal k) (a) (e : (g : G) = w)
    (ha : IsLocalIdeleAtFinitePlace v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) a) : hecke k χ a = χ g := by
  rw [hecke_spec h a g⁻¹ (((globalArtinMap_spec₂ hc.gr k).2.1 v P hP ho _ a _ ha
    (localArtinMap_weilReciprocityMap hc ⟨k, inferInstance, v, P, hP, ho⟩ w)).trans
    (congrArg toAb (Subtype.ext (congrArg Inv.inv e.symm)))), map_inv, inv_inv]
end top
lemma conj_sq {v : InfinitePlace k} {c : G} (h : IsConjAt k v c) : c * c = 1 := by
  obtain ⟨φ, -, h⟩ := h
  ext z; exact φ.injective (by simp [h])
lemma hecke_surj (h : CFT) (μ : IdeleGroup₄ k →* A) (h1 : IsOpen (μ.ker : Set (IdeleGroup₄ k))) (h2 : μ.ker.FiniteIndex)
    (h3 : ∀ u, μ (principalIdele₄ k u) = 1) : ∃ (χ : Gal k →* A) (N : Fld), FiniteDimensional ℚ N ∧
      (∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) ∧ hecke k χ = μ := by
  obtain ⟨L, hL, e⟩ := h.ge k μ.ker h1 h2 (by rintro _ ⟨u, rfl⟩; exact h3 u)
  obtain ⟨k1, k2⟩ := (h.gr k).2.2 L hL
  have := hL.2.1
  choose a g' ea hg using k2
  have key : ∀ (b) (t g : Gal k), globalArtinMap₂ k b = toAb t → (t : G)⁻¹ * g ∈ Gal L → μ (a g) = μ b :=
    fun b t g eb ht => by
      have := (e _).2 ((k1 (b⁻¹ * a g) (t⁻¹ * g' g) (by rw [map_mul, map_inv, eb, ea]; rfl)).1
        (by simpa [mul_assoc] using mul_mem ht (inv_mem (hg g))))
      rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm] at this
  refine ⟨MonoidHom.mk' (fun g => (μ (a g))⁻¹) fun s t => ?_, L, this, fun g hg => ?_,
    hecke_eq fun b g eb => ?_⟩
  · rw [key (a s * a t) (g' s * g' t) _ (by rw [map_mul, ea, ea]; rfl), map_mul, mul_inv]
    have := mul_mem (mul_mem (hL.2.2 _ (inv_mem (g' t).2) _ ((g' s)⁻¹ * s).2) (hg s)) (hg t)
    simpa [mul_assoc] using this
  · exact inv_eq_one.2 ((key 1 1 g (map_one _) (by simpa using hg)).trans (map_one _))
  · exact ((inv_inv _).trans (key b g g eb (by simp))).symm
end WeilDeligneTheory.F
namespace WeilDeligneTheory
theorem hecke' (h : CFT) (_hW : T.Weil) : T.Hecke where
  spec k _ A _ _ _ _ χ hχ := ⟨by
      obtain ⟨Φ, h1, -, h3⟩ := F.hecke_lift hχ
      exact ((h1.comp (F.globalArtinMap_spec₂ h.gr k).1).inv).congr fun a => (h3 a).symm,
    fun u => by simpa using F.hecke_spec hχ _ 1 ((h.gr k).2.1 u), F.hecke_spec hχ, F.hecke_loc h hχ⟩
  surj _ _ _ _ := F.hecke_surj h
theorem hecke_inf (h : GlobRec) (k : Fld) [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A]
    [T2Space A] {χ : Gal k →* A} (hχ : Continuous χ) :
    (∀ v (b : ℝˣ), (0 < (b : ℝ) → hecke k χ ((Pi.mulSingle v b, 1), 1) = 1) ∧ ((b : ℝ) < 0 →
      ∀ c : Gal k, IsConjAt k v.1 c → hecke k χ ((Pi.mulSingle v b, 1), 1) = χ c)) ∧
    ∀ z, hecke k χ ((1, z), 1) = 1 := by
  obtain ⟨-, -, h1, h2⟩ := F.globalArtinMap_spec₂ h k
  refine ⟨fun v b => ⟨fun hb => by simpa using F.hecke_spec hχ _ 1 ((h1 v b).1 hb), fun hb c hc => ?_⟩,
    fun z => by simpa using F.hecke_spec hχ _ 1 (h2 z)⟩
  rw [F.hecke_spec hχ _ c ((h1 v b).2 hb c hc), inv_eq_iff_mul_eq_one, ← map_mul,
    show c * c = 1 from Subtype.ext (F.conj_sq hc), map_one]
end WeilDeligneTheory
