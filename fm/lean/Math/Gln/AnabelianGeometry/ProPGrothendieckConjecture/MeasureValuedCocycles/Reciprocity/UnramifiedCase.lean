import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.HomomorphismReadingFrobenius
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.ClassGroupIndex

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField UniqueFactorizationMonoid
open scoped Pointwise

private theorem exists_character_ker_fixes_rootsOfUnity (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (m : ℕ) (hm : m ≠ 0) :
    ∃ χ : (Ω ≃ₐ[K] Ω) →* (ZMod m)ˣ, IsOpen (χ.ker : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ g, χ g = 1 ↔ ∀ z : Ω, z ^ m = 1 → g z = z := by
  have : NeZero m := ⟨hm⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  have h0 : ζ ^ (hζ.autToPow K 1 : ZMod m).val = ζ := hζ.autToPow_spec K 1
  have h1 : ∀ g : Ω ≃ₐ[K] Ω, hζ.autToPow K g = 1 ↔ g ζ = ζ := fun g => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hζ.autToPow_spec K g, h, ← map_one (hζ.autToPow K), h0]
    · rw [← map_one (hζ.autToPow K)]
      exact Units.ext (ZMod.val_injective m (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [h0, hζ.autToPow_spec K g, h])))
  refine ⟨hζ.autToPow K, ?_, fun g => (h1 g).trans ⟨fun h z hz => ?_, fun h => h ζ hζ.pow_eq_one⟩⟩
  · convert stabilizer_isOpen_of_isIntegral (K := K) ζ using 1
    ext g
    exact h1 g
  · obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, h]

private theorem exists_subgroup_ker_inf_ker_le {G B C : Type} [Group G] [CommGroup B] [CommGroup C] (ψ : G →* B) (χ : G →* C) (t x : G)
    (h : ∀ i j : ℤ, χ (t ^ i * x ^ j) = 1 → ψ (t ^ i * x ^ j) = 1) :
    ∃ U : Subgroup G, t ∈ U ∧ x ∈ U ∧ ψ.ker ⊓ χ.ker ≤ U ∧ ∀ g ∈ U, χ g = 1 → ψ g = 1 := by
  refine ⟨(Subgroup.zpowers (ψ.prod χ t) ⊔ Subgroup.zpowers (ψ.prod χ x)).comap (ψ.prod χ), Subgroup.mem_sup_left (Subgroup.mem_zpowers _),
    Subgroup.mem_sup_right (Subgroup.mem_zpowers _), fun g hg => ?_, fun g hg h1 => ?_⟩
  · have : ψ.prod χ g = 1 := Prod.ext hg.1 hg.2
    rw [Subgroup.mem_comap, this]; exact Subgroup.one_mem _
  · obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, e⟩ := Subgroup.mem_sup.1 hg
    simp only [← map_zpow, ← map_mul] at e
    exact (congrArg Prod.fst e).symm.trans (h i j ((congrArg Prod.snd e).trans h1))

theorem reciprocity_unramified_case_of_lemmas : AmbiguousClasses → AuxiliaryCharacterLemma → ArtinMapKernel → NormFrobeniusCompatibility → FrobeniusGeneration → FrobeniusElementProperties → UnramifiedTotallyComplex := by
  intro hAC hAX hKE _ hON hFE p _ K Ω _ _ _ _ _ _ r ψ d ho hd hi ν hν
  classical
  obtain ⟨H, hH, hB⟩ := exists_classGroup_subgroup_card_range_le_index hAC ψ ho hi
  let c : Ideal (𝓞 K) → ClassGroup (𝓞 K) ⧸ H := fun q => QuotientGroup.mk' H (idealClassOrOne q)
  have hc : ∀ a : 𝓞 K, om c (Ideal.span {a}) = 1 := fun a => by rw [idealExtension_map, k_span, map_one]
  have hB' : ∀ g, ψ g = 1 → ∀ q k, q.IsMaximal → actsAsFrobeniusPow g q k → c (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k = 1 := fun g hg q k hq hP => by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hB g hg q k hq hP)
  choose I hI hI' using k_onto (K := K) p
  have hJ : IsNonzeroCoprimeIdeal p (Ideal.span {ν} * ∏ y, I y) :=
    idealCoprime_mul_iff.2 ⟨hν, Finset.prod_induction _ (IsNonzeroCoprimeIdeal p) (fun _ _ a b => idealCoprime_mul_iff.2 ⟨a, b⟩) (Ideal.one_eq_top (R := 𝓞 K) ▸ idealCoprime_top p) fun y _ => hI y⟩
  set J := Ideal.span {ν} * ∏ y, I y with hJe
  have hX : ∀ v : Ideal (𝓞 K), ∃ x : (Ω ≃ₐ[K] Ω) × Ideal (𝓞 Ω), v.IsMaximal → x.2.IsMaximal ∧ x.2.comap (algebraMap (𝓞 K) (𝓞 Ω)) = v ∧ IsFrobeniusElementAt x.1 x.2 := fun v => by
    by_cases hv : v.IsMaximal
    · obtain ⟨w, hw, e⟩ := gal_over K Ω v
      obtain ⟨g, hg⟩ := (hFE K Ω).1 w hw
      exact ⟨(g, w), fun _ => ⟨hw, e, hg⟩⟩
    · exact ⟨(1, ⊥), fun h => absurd h hv⟩
  choose X hX using hX
  have hp : ∀ v, v.IsMaximal → J ≤ v → (p : 𝓞 Ω) ∉ (X v).2 := fun v hv hl h => (idealCoprime_iff.1 hJ).2 v hv hl (by
    rw [← (hX v hv).2.1, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨⟨_, g₀, rfl⟩, hg₀⟩ := IsCyclic.exists_generator (α := ψ.range)
  obtain ⟨m, t, hm, ht, hS⟩ := hAX p K Ω r ψ ((normalizedFactors J).toFinset.image X) g₀ ho fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    have := (mem_normalizedFactors_iff_isMaximal_and_le hJ.1).1 (Multiset.mem_toFinset.1 hv)
    exact ⟨(hX v this.1).1, hp v this.1 this.2, (hX v this.1).2.2⟩
  obtain ⟨χ, hχ, hχ'⟩ := exists_character_ker_fixes_rootsOfUnity K Ω m hm
  have hR : ∀ v, v.IsMaximal → J ≤ v → ∃ (U : Subgroup (Ω ≃ₐ[K] Ω)) (ρ : U →* ClassGroup (𝓞 K) ⧸ H), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ t ∈ U ∧ agreesOnFrobeniusPowers m c U ρ ∧
      ∃ h : (X v).1 ∈ U, ρ ⟨_, h⟩ = c v := fun v hv hl => by
    obtain ⟨h1, h2⟩ := hS (X v) (Finset.mem_image_of_mem X (Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff_isMaximal_and_le hJ.1).2 ⟨hv, hl⟩)))
    obtain ⟨U, a1, a2, a3, a4⟩ := exists_subgroup_ker_inf_ker_le ψ χ t (X v).1 fun i j h => h2 i j ((hχ' _).1 h)
    have hU : IsOpen (U : Set (Ω ≃ₐ[K] Ω)) := Subgroup.isOpen_mono a3 (ho.inter hχ)
    obtain ⟨ρ, hρ⟩ := exists_hom_ur_R hKE hFE hm c hc U hU fun g hg h => hB' g (a4 g hg ((hχ' _).2 h))
    refine ⟨U, ρ, hU, a1, hρ, a2, ?_⟩
    rw [hρ.1 ⟨_, a2⟩ _ 1 (hX v hv).1 h1 (actsAsFrobeniusPow_one_iff.2 (hX v hv).2.2), pow_one, (hX v hv).2.1]
  have hker : ∀ (U : Subgroup (Ω ≃ₐ[K] Ω)) (ρ : U →* ClassGroup (𝓞 K) ⧸ H), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) → agreesOnFrobeniusPowers m c U ρ → ∀ g : U, ψ g = 1 → ρ g = 1 :=
    fun U ρ hU hρ g hg => agreesOnFrobeniusPowers_unique hON hm χ.ker hU ho hχ (fun g hg => (hχ' g).1 hg) hρ (ρ' := 1)
      ⟨fun g q k hq _ hP => (hB' g g.2 q k hq hP).symm, fun _ _ => rfl⟩ g g.2 hg
  by_cases h0 : Ideal.span {ν} = ⊤
  · rw [h0, idealExtension_top₂]
  obtain ⟨v₀, hv₀, hl₀⟩ := Ideal.exists_le_maximal _ h0
  obtain ⟨U₀, ρ₀, hU₀, ht₀, hρ₀, -⟩ := hR v₀ hv₀ (Ideal.mul_le_left.trans hl₀)
  set γ := ρ₀ ⟨t, ht₀⟩ with hγ
  have hZ : ∀ L, J ≤ L → ∃ a : ℤ, ψ t ^ a = om d L ∧ γ ^ a = om c L := fun L hL => by
    obtain ⟨a, ha⟩ := idealExtension_mem_subgroup (fun q => (d q, c q)) (Subgroup.zpowers (ψ t, γ)) (I := L) fun v hv hl => by
      obtain ⟨U, ρ, hU, htU, hρ, hx, e⟩ := hR v hv (hL.trans hl)
      obtain ⟨a, ha⟩ := hg₀ ⟨ψ (X v).1, _, rfl⟩
      have ha' : ψ t ^ a = ψ (X v).1 := by rw [ht]; exact congrArg Subtype.val ha
      refine ⟨a, Prod.ext ?_ ?_⟩
      · have := hd _ _ (hX v hv).1 (hp v hv (hL.trans hl)) (hX v hv).2.2
        rw [(hX v hv).2.1] at this
        exact ha'.trans this.symm
      · have b1 := agreesOnFrobeniusPowers_unique hON hm χ.ker hU₀ hU hχ (fun g hg => (hχ' g).1 hg) hρ₀ hρ t ht₀ htU
        have b2 := hker U ρ hU hρ (⟨t, htU⟩ ^ a * ⟨_, hx⟩⁻¹) (by simp [ha'])
        rw [map_mul, map_inv, mul_inv_eq_one, map_zpow, e, ← b1] at b2
        exact b2
    exact ⟨a, (congrArg Prod.fst ha).trans (idealExtension_map (MonoidHom.fst _ _) (fun q => (d q, c q)) L).symm, (congrArg Prod.snd ha).trans (idealExtension_map (MonoidHom.snd _ _) (fun q => (d q, c q)) L).symm⟩
  have o1 : orderOf (ψ t) = Nat.card ψ.range := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg₀, ht]
    exact Subgroup.orderOf_coe (⟨ψ g₀, g₀, rfl⟩ : ψ.range)
  have o2 : orderOf γ = H.index := orderOf_eq_card_of_forall_mem_zpowers fun y => by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H y
    obtain ⟨a, -, ha⟩ := hZ (I y) (Ideal.le_of_dvd (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)) _))
    exact ⟨a, ha.trans (by rw [idealExtension_map, hI'])⟩
  have o3 : orderOf γ ∣ orderOf (ψ t) := orderOf_dvd_of_pow_eq_one (by
    rw [hγ, ← map_pow]
    exact hker U₀ ρ₀ hU₀ hρ₀ _ (by simp [pow_orderOf_eq_one]))
  have o4 : orderOf γ = orderOf (ψ t) := Nat.eq_of_dvd_of_lt_two_mul (orderOf_pos _).ne' o3 (by
    have := orderOf_pos (ψ t); omega) |>.symm
  obtain ⟨a, h1, h2⟩ := hZ _ Ideal.mul_le_left
  rw [hc, ← orderOf_dvd_iff_zpow_eq_one, o4, orderOf_dvd_iff_zpow_eq_one] at h2
  exact h1.symm.trans h2
end ProPGrothendieck.MeasureValuedCocycles
