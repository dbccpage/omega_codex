import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CharacterFamilies.Characters
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)} {J : Finset F.Prime} {v : F.Prime}

def Point.Rigid (z : Point (Y n b S)) : Prop := ∀ I, z.Contributes I → ∃ J : Finset (Fin (n + 1)), ∀ v, (I v).card = J.card ∧
  ∀ g ∈ Dec v.1, F.ε g = 1 → ∏ i ∈ I v, z.pt.δ v i g = ∏ i ∈ J, z.pt.δ v i g

variable (S) in
def HomsTrivialOffAreMultiples (V : Finset F.Prime) : Prop :=
  ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S.primes \ V, Deep w → ∀ g ∈ Dec w, η g = 0) → ∃ c : ZMod p, η = c • F.σ

theorem HomsTrivialOffAreMultiples.mono (h : HomsTrivialOffAreMultiples S J) (hJ : J ⊆ S.primes) (l : S ≤ T) (hT : T.IsDeep) : HomsTrivialOffAreMultiples T J := by
  intro η hη hd
  refine h η (CharacterFamilies.homs_of_new hη fun v hv hv' x hx => ?_) fun w hw d => hd w ?_ d
  · exact hd v (Finset.mem_sdiff.2 ⟨hv, fun j => hv' (hJ j)⟩) (CharacterFamilies.deep_of_new hT hv hv') x (Place.I_le_D _ hx)
  · exact Finset.mem_sdiff.2 ⟨primes_subset.2 l (Finset.mem_sdiff.1 hw).1, (Finset.mem_sdiff.1 hw).2⟩
theorem eventually_homsTrivialOffAreMultiples (hJ : J ⊆ S.primes) : ∀ᶠ T in big F, HomsTrivialOffAreMultiples T J := by
  have := CharacterFamilies.finite_homs (p := p) S
  let ev : F.G → (S.homs (ZMod p) →ₗ[ZMod p] ZMod p) := fun g => (LinearMap.proj g).comp (Submodule.subtype _)
  let K0 : Submodule (ZMod p) (S.homs (ZMod p)) := ⨅ g : {g : F.G // F.ε g = 1}, LinearMap.ker (ev g.1)
  have mem : ∀ η, η ∈ K0 ↔ ∀ g : F.G, F.ε g = 1 → η.1 g = 0 := fun η => by
    simp [K0, ev, Submodule.mem_iInf]
  have det := eventually_detects (S := S) (fun g : F.G => (LinearMap.ker (ev g)).map K0.mkQ) (by
    intro y hy
    obtain ⟨η, rfl⟩ := K0.mkQ_surjective y
    obtain ⟨g0, e0, n0⟩ : ∃ g, F.ε g = 1 ∧ η.1 g ≠ 0 := by
      by_contra a
      simp only [not_exists, not_and, not_not] at a
      exact hy ((Submodule.Quotient.mk_eq_zero K0).2 ((mem η).2 a))
    obtain ⟨add, cont, unr⟩ := S.mem_homs_zmod.1 η.2
    refine ⟨{g | η.1 g ≠ 0}, ⟨(isOpen_discrete {0}ᶜ).preimage cont, fun g hg x => ?_, fun g hg x hx => ?_, ⟨g0, n0, e0⟩⟩,
      fun g hg he hy' => ?_⟩
    · let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (η.1 x)) add
      have e : f (x * g * x⁻¹) = f g := by rw [map_mul, map_mul, map_inv, mul_comm (f x), mul_inv_cancel_right]
      show η.1 (x * g * x⁻¹) ≠ 0
      rw [show η.1 (x * g * x⁻¹) = η.1 g from congrArg Multiplicative.toAdd e]
      exact hg
    · obtain ⟨w, hw, i⟩ := hx
      show η.1 (g * x) ≠ 0
      rw [add, unr w hw x i, add_zero]
      exact hg
    · obtain ⟨η', h', e⟩ := hy'
      have := (mem _).1 ((Submodule.Quotient.eq K0).1 e) g he
      have h'' : η'.1 g = 0 := h'
      simp [h''] at this
      exact hg this)
  filter_upwards [det, eventually_deep (F := F)] with T hdet hT η hη hd
  have hS : η ∈ S.homs (ZMod p) := CharacterFamilies.homs_of_new hη fun v hv hv' x hx =>
    hd v (Finset.mem_sdiff.2 ⟨hv, fun j => hv' (hJ j)⟩) (CharacterFamilies.deep_of_new hT hv hv') x (Place.I_le_D _ hx)
  have z0 := hdet (K0.mkQ ⟨η, hS⟩) fun w hw fr => ⟨⟨η, hS⟩, hd w
    (Finset.mem_sdiff.2 ⟨hw, fun j => fr.notMem (hJ j)⟩) fr.deep _ (frob_mem w), rfl⟩
  exact CharacterFamilies.exists_smul_σ hS ((mem _).1 ((Submodule.Quotient.mk_eq_zero K0).1 z0))

variable (h0 : I0 n b S ≤ z.ker)
include h0

theorem agree_iff_of_onlyRel {i k} (h : z.pt.OnlyRel v i k) {I I' : Finset (Fin (n + 1))} :
    (∀ g ∈ Dec v, F.ε g = 1 → ∏ i ∈ I, z.pt.δ v i g = ∏ i ∈ I', z.pt.δ v i g) ↔ I = I' ∨ I = I'.image (Equiv.swap i k) := by
  classical
  have ne : ∀ j g, z.pt.δ v j g ≠ 0 := fun j g => by
    rw [δ_eq_χ h0]
    have := ((Group.isUnit g).map (CharacterFamilies.diagCharProd h0 {j})).ne_zero
    simpa using this
  constructor
  · intro hyp
    let a : Fin (n + 1) → ℤ := fun j => (if j ∈ I then 1 else 0) - (if j ∈ I' then 1 else 0)
    obtain ⟨m, hm⟩ := (h a).1 fun g hg hε => by
      have e1 : ∀ J : Finset (Fin (n + 1)), ∏ j, z.pt.δ v j g ^ (if j ∈ J then 1 else 0 : ℤ) = ∏ j ∈ J, z.pt.δ v j g := fun J => by
        exact (Finset.prod_subset (Finset.subset_univ J) fun x _ hx => by simp [hx]).symm.trans
          (Finset.prod_congr rfl fun x hx => by simp [hx])
      simp only [a, zpow_sub₀ (ne _ g), Finset.prod_div_distrib, e1]
      rw [hyp g hg hε, div_self (Finset.prod_ne_zero_iff.2 fun j _ => ne j g)]
    by_cases hik : i = k
    · left
      ext j
      have := congrFun hm j
      subst hik
      simp [a, rootVec] at this
      by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> simp_all
    have hi := congrFun hm i
    have hk := congrFun hm k
    have hj : ∀ j, j ≠ i → j ≠ k → (j ∈ I ↔ j ∈ I') := fun j ji jk => by
      have := congrFun hm j
      simp [a, rootVec, ji, jk] at this
      by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> simp_all
    simp [a, rootVec, hik, Ne.symm hik] at hi hk
    by_cases m0 : m = 0
    · left
      ext j
      rcases eq_or_ne j i with rfl | ji
      · by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> simp_all
      rcases eq_or_ne j k with rfl | jk
      · by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> simp_all
      exact hj j ji jk
    right
    ext j
    rw [Finset.mem_image]
    have : (∃ x ∈ I', Equiv.swap i k x = j) ↔ Equiv.swap i k j ∈ I' :=
      ⟨fun ⟨x, hx, e⟩ => by simpa [← e] using hx, fun hx => ⟨_, hx, by simp⟩⟩
    rw [this]
    rcases eq_or_ne j i with rfl | ji
    · rw [Equiv.swap_apply_left]
      by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> by_cases C : k ∈ I <;> by_cases D : k ∈ I' <;>
        simp [A, B, C, D] at hi hk ⊢ <;> omega
    rcases eq_or_ne j k with rfl | jk
    · rw [Equiv.swap_apply_right]
      by_cases A : j ∈ I <;> by_cases B : j ∈ I' <;> by_cases C : i ∈ I <;> by_cases D : i ∈ I' <;>
        simp [A, B, C, D] at hi hk ⊢ <;> omega
    rw [Equiv.swap_apply_of_ne_of_ne ji jk]
    exact hj j ji jk
  · rintro (rfl | rfl) g hg hε
    · rfl
    have eq : z.pt.δ v i g = z.pt.δ v k g := by
      by_cases hik : i = k
      · rw [hik]
      have r := (h (rootVec i k)).2 ⟨1, by simp⟩ g hg hε
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _
        (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩), Finset.prod_eq_one, mul_one] at r
      · simp [rootVec, hik, Ne.symm hik, zpow_neg] at r
        rwa [mul_inv_eq_one₀ (ne k g)] at r
      · intro j hj
        simp only [Finset.mem_erase] at hj
        simp [rootVec, hj.1, hj.2.1]
    rw [Finset.prod_image fun x _ y _ e => (Equiv.swap i k).injective e]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | ji
    · rw [Equiv.swap_apply_left, eq]
    rcases eq_or_ne j k with rfl | jk
    · rw [Equiv.swap_apply_right, eq]
    rw [Equiv.swap_apply_of_ne_of_ne ji jk]
theorem Point.Rigid.at (h : z.Rigid) (ok : Ok n b S) (l : S ≤ T) (hT : T.IsDeep) : (z.at l).Rigid := by
  intro I hI
  obtain ⟨cS, ω, cω, kω, loc⟩ := CharacterFamilies.restrict h0 ok l hT hI
  obtain ⟨J, hJ⟩ := h _ cS
  have agree : ∀ g, F.ε g = 1 → ω g = CharacterFamilies.diagCharProd h0 J g := fun g hg =>
    CharacterFamilies.eq_on_ker ok cω (CharacterFamilies.isCont_diagCharProd h0 J) kω (CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 ok.deep J) (fun v hv d x hx => by
      rw [CharacterFamilies.diagCharProd_apply, loc ⟨v, primes_subset.2 l hv⟩ x hx]
      have := (hJ ⟨v, hv⟩).2 x hx (CharacterFamilies.ε_eq_one d hx)
      simpa only [δ_eq_χ h0] using this) hg
  obtain ⟨r, -, -, hr⟩ := hI.1
  obtain ⟨u, hu⟩ := CharacterFamilies.exists_wild F
  refine ⟨J, fun v => ⟨?_, fun g hg hε => ?_⟩⟩
  · rw [hr v, ← (hJ ⟨u, hu.mem S⟩).1, hr]
  · have e : ∀ K : Finset (Fin (n + 1)), (∏ i ∈ K, ((z.at l).pt.δ v i g : z.k)) = ∏ i ∈ K, z.pt.χ i g := fun K =>
      Finset.prod_congr rfl fun i _ => (CharacterFamilies.at_δ l v i g).trans (δ_eq_χ h0 v i g)
    exact (e _).trans ((loc v g hg).symm.trans ((agree g hε).trans (e J).symm))
theorem eventually_rigid (ok : Ok n b S) : ∀ᶠ T in big F, ∀ l : S ≤ T, (z.at l).Rigid := by
  classical
  let Good : (S.primes → Finset (Fin (n + 1))) → (F.G →* z.k) → Prop := fun I ω =>
    (IsCont (Y n b S) fun g => ω g) ∧ clKer F.G S.set ≤ ω.eqLocus 1 ∧
      ∀ (v : S.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g
  let Js : (S.primes → Finset (Fin (n + 1))) → Finset (Finset (Fin (n + 1))) := fun I =>
    Finset.univ.filter fun J => ∀ v, (I v).card = J.card
  have key : ∀ I : S.primes → Finset (Fin (n + 1)), ∀ᶠ T in big F, ∀ ω, Good I ω →
      (∃ J ∈ Js I, ∀ g, F.ε g = 1 → ω g = CharacterFamilies.diagCharProd h0 J g) ∨
      ∃ w ∈ T.primes, Deep w ∧ ∀ J ∈ Js I, ω (frob w) ≠ CharacterFamilies.diagCharProd h0 J (frob w) := by
    intro I
    by_cases ex : ∃ ω0, Good I ω0 ∧ ¬ ∃ J ∈ Js I, ∀ g, F.ε g = 1 → ω0 g = CharacterFamilies.diagCharProd h0 J g
    swap
    · exact Filter.Eventually.of_forall fun T ω hω => .inl (by_contra fun c => ex ⟨ω, hω, c⟩)
    obtain ⟨ω0, ⟨c0, k0, l0⟩, none⟩ := ex
    simp only [not_exists, not_and, not_forall] at none
    have ne := CharacterFamilies.exists_ne (Js I) h0 c0 (fun J _ => CharacterFamilies.isCont_diagCharProd h0 J) k0 (fun J _ => CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 ok.deep J)
      fun J hJ => (none J hJ).imp fun g ⟨a, c⟩ => ⟨a, c⟩
    have test := CharacterFamilies.isTest_ne (Js I) c0 (fun J _ => CharacterFamilies.isCont_diagCharProd h0 J) k0 (fun J _ => CharacterFamilies.clKer_le_eqLocus_diagCharProd h0 ok.deep J) ne
    filter_upwards [test.eventually] with T ⟨w, hw, fr, hU⟩ ω ⟨c, k, lw⟩
    refine .inr ⟨w, hw, fr.deep, fun J hJ => ?_⟩
    rw [CharacterFamilies.eq_on_ker ok c c0 k k0 (fun v hv _ g hg => (lw ⟨v, hv⟩ g hg).trans (l0 ⟨v, hv⟩ g hg).symm)
      (CharacterFamilies.ε_eq_one fr.deep (frob_mem w))]
    exact hU J hJ
  filter_upwards [Filter.eventually_all.2 key, eventually_deep (F := F)] with T hk hT l I hI
  obtain ⟨-, ω, cω, kω, loc⟩ := CharacterFamilies.restrict h0 ok l hT hI
  obtain ⟨r, -, -, hr⟩ := hI.1
  have e : ∀ (v : F.Prime) (K : Finset (Fin (n + 1))) (g : F.G),
      (∏ i ∈ K, ((z.at l).pt.δ v i g : z.k)) = ∏ i ∈ K, z.pt.χ i g := fun v K g =>
    Finset.prod_congr rfl fun i _ => (CharacterFamilies.at_δ l v i g).trans (δ_eq_χ h0 v i g)
  rcases hk _ ω ⟨cω, kω, fun v => loc ⟨v.1, primes_subset.2 l v.2⟩⟩ with ⟨J, hJ, ag⟩ | ⟨w, hw, d, hne⟩
  · obtain ⟨u, hu⟩ := CharacterFamilies.exists_wild F
    have cJ := (Finset.mem_filter.1 hJ).2 ⟨u, hu.mem S⟩
    refine ⟨J, fun v => ⟨?_, fun g hg hε => ?_⟩⟩
    · rw [hr v, ← cJ, hr]
    · exact (e _ _ g).trans ((loc v g hg).symm.trans ((ag g hε).trans (e _ J g).symm))
  · exact absurd (loc ⟨w, hw⟩ _ (frob_mem w)) (hne (I ⟨w, hw⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v => by rw [hr, hr]⟩))

end ArtinAllFields.Gal
