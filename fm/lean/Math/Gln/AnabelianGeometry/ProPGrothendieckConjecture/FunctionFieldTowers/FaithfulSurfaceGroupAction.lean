import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.AbsoluteGaloisSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion

theorem rk_many (p : ℕ) [Fact p.Prime] {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (π : G →* F) (hb : SurfSys p ⊤ g a b) (hπ : Continuous π)
    (hs : Function.Surjective π) : ∃ T : Finset (G →* Multiplicative (ZMod p)), T.card = p ^ (2 * g) ∧
      ∀ χ ∈ T, IsOpen (χ.ker : Set G) ∧ ∀ δ : G, π δ = 1 → χ δ = 1 := by
  classical
  choose u hu using fun x : (⊤ : Subgroup F) => hs (x : F)
  have hM : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])
  have hrel : ∀ α β : Fin g → Multiplicative (ZMod p),
      (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1 := by
    intro α β
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [mul_comm (α i) (β i)]
    group
  choose t ht using fun α : (Fin g → Multiplicative (ZMod p)) × (Fin g → Multiplicative (ZMod p)) =>
    (hb.2.2 _ hM α.1 α.2 (hrel _ _)).exists
  let L : (Fin g → Multiplicative (ZMod p)) × (Fin g → Multiplicative (ZMod p)) →
      G →* Multiplicative (ZMod p) := fun α =>
    ((t α).comp (Subgroup.topEquiv.symm.toMonoidHom)).comp π
  have hL : ∀ α x, L α (u x) = t α x := by
    intro α x
    show t α (Subgroup.topEquiv.symm (π (u x))) = _
    rw [hu x]
    rfl
  have hinj : Function.Injective L := by
    intro α β h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [← (ht α).2.1 i, ← (ht β).2.1 i, ← hL, ← hL, h]
    · rw [← (ht α).2.2 i, ← (ht β).2.2 i, ← hL, ← hL, h]
  refine ⟨Finset.univ.image L, ?_, fun χ hχ => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, two_mul, pow_add]
    simp
  · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hχ
    refine ⟨ge_open π hπ _ (ht α).1, fun δ hδ => ?_⟩
    show t α (Subgroup.topEquiv.symm (π δ)) = 1
    rw [hδ, map_one, map_one]

section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem le_two_mul_genus_add_card_of_Ind_dvd_ord_via_kummer (S : Finset (Place k M)) (r : ℕ) (f : Fin r → M) (hf : Ind p f)
    (h : ∀ (i : Fin r) (V : Place k M), V ∉ S → (p : ℤ) ∣ ord V (f i)) : r ≤ 2 * gen k M + (S.card - 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have := picardClassesAndDivisors_holds p k M r f hf fun i V => h i V (Finset.notMem_empty V)
    omega
  · have := w79_Kum p k M S r f hS hf h
    omega

theorem rk_cnt {Ω : Type} [Field Ω] [Algebra M Ω] [IsGalois M Ω] (S : Finset (Place k M))
    (T : Finset ((Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)))
    (hT : ∀ χ ∈ T, IsOpen (χ.ker : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ V ∉ S, ∀ O : ValuationSubring Ω,
      O.comap (algebraMap M Ω) = V.1 → ∀ δ : Ω ≃ₐ[M] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) → χ δ = 1) :
    ∃ d : ℕ, d ≤ 2 * gen k M + (S.card - 1) ∧ T.card ≤ p ^ d := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.2 hp0⟩
  obtain ⟨ζ0, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p k)
    (Polynomial.degree_cyclotomic_pos p _ (Nat.pos_of_ne_zero hp0)).ne'
  have hζ : IsPrimitiveRoot (algebraMap k M ζ0) p :=
    (Polynomial.isRoot_cyclotomic_iff.1 hz).map_of_injective (algebraMap k M).injective
  set ζ := algebraMap k M ζ0
  have hζ2 : IsPrimitiveRoot (algebraMap M Ω ζ) p := hζ.map_of_injective (algebraMap M Ω).injective
  obtain ⟨d, χ, hχ, hli, hc⟩ := exists_linearIndependent_card_le_pow (p := p) T
    (fun (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)) (γ : Ω ≃ₐ[M] Ω) => Multiplicative.toAdd (χ γ))
    (fun a b hab => MonoidHom.ext fun γ => congrFun hab γ)
  choose r hr0 hr using fun j => exists_character_eigenvector (χ j) (hT _ (hχ j)).1 hζ
  have hfix : ∀ j, ∃ F : M, algebraMap M Ω F = r j ^ p := by
    intro j
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_
    rw [map_pow, hr j γ, mul_pow, ← pow_mul, mul_comm _ p, pow_mul, hζ2.pow_eq_one, one_pow, one_mul]
  choose f hf using hfix
  exact ⟨d, le_two_mul_genus_add_card_of_Ind_dvd_ord_via_kummer S d f (pthPower_independent_of_eigenvectors χ hli hζ r hr0 hr f hf) fun j V hV =>
    dvd_ord_of_character_unramified (χ j) V ((hT _ (hχ j)).2 V hV) hζ2 (hr0 j) (hr j) (hf j), hc⟩

theorem rk_core {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (hb : SurfSys p ⊤ g a b)
    {KK : Type} [Field KK] [Algebra k KK] (af : Q →* RingAut KK) (j : M →ₐ[k] KK) (hL : ProfiniteSurfaceGroupLocal.Lin k af)
    (hF : ProfiniteSurfaceGroupLocal.Fix af j) (hi : Function.Injective af) (S : Finset (Place k KK))
    (hS : ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O) :
    2 * g ≤ 2 * gen k M + (S.card - 1) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsGalois M (AlgebraicClosure M) := inferInstance
  obtain ⟨ι, ρ, hc, hs, hj, h1, -, h3, -⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k M Q Q KK af j (MonoidHom.id Q) hL hF
    continuous_id Function.surjective_id fun f hf => hi (hf.trans (map_one af).symm)
  obtain ⟨-, o2, o3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M Q KK af j hL hF
  choose v hv using o2
  obtain ⟨T, hT1, hT⟩ := rk_many p a b ρ hb hc hs
  obtain ⟨d, hd, hle⟩ := rk_cnt (S.image v) T fun χ hχ => ⟨(hT χ hχ).1, fun V hV O hO δ hδ => by
    refine (hT χ hχ).2 δ ?_
    obtain ⟨f, hf⟩ := h1 δ
    rw [h3 δ f hf]
    by_contra hf1
    have hcm : (O.comap ι).comap (j : M →+* KK) = V.1 := by
      rw [← hO]
      ext m
      show ι (j m) ∈ O ↔ algebraMap M _ m ∈ O
      rw [hj]
    let O1 : Place k KK := ⟨O.comap ι, fun c => by
      have h := V.2.1 c
      rw [← hcm] at h
      have e : j (algebraMap k M c) = algebraMap k KK c := j.commutes c
      rw [← e]
      exact h, fun h => V.2.2 (by
        rw [← hcm, h]
        rfl)⟩
    obtain ⟨O0, h0, e, he⟩ := hS O1 f hf1 fun z => by
      show ι z ∈ O ↔ ι (af f z) ∈ O
      rw [hf]
      exact hδ _
    refine hV (Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩)
    rw [← hv O0, (o3 O0 O1).2 ⟨e, he⟩]
    exact hcm⟩
  rw [hT1] at hle
  have h5 := (Nat.pow_le_pow_iff_right hp1).1 hle
  have h6 : (S.image v).card ≤ S.card := Finset.card_image_le
  omega
end

theorem rk_of (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)) (hGA : TowerGaloisCorrespondence k Q) : SurfaceTowerKummerProperty p k Q a b := by
  rintro hS T n S ⟨_, _, _, rfl⟩ hr
  refine rk_core a b hS.2.2 T.af (fx k T.af ⊤).val T.lin (fun z => ⟨fun h => ?_, ?_⟩) T.inj S hr
  · exact ⟨⟨z, ((hGA T).1 ⊤ z).2 fun d _ => h d⟩, rfl⟩
  · rintro ⟨m, rfl⟩ d
    exact ((hGA T).1 ⊤ m).1 m.2 d (Subgroup.mem_top d)

end ProPGrothendieck
