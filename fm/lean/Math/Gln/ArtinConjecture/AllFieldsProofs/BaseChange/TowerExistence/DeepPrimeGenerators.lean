import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.LocalSurjection
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

section hom
variable {A : Type} [AddCommGroup A] {η : F.G → A}

theorem hom_one (h : ∀ a b, η (a * b) = η a + η b) : η 1 = 0 := by simpa using h 1 1
theorem hom_inv (h : ∀ a b, η (a * b) = η a + η b) (g : F.G) : η g⁻¹ = - η g :=
  eq_neg_of_add_eq_zero_left (by rw [← h, inv_mul_cancel, hom_one h])
theorem hom_conj (h : ∀ a b, η (a * b) = η a + η b) (g x : F.G) : η (g * x * g⁻¹) = η x := by
  rw [h, h, hom_inv h]; abel
theorem hom_pow (h : ∀ a b, η (a * b) = η a + η b) (g : F.G) (n : ℕ) : η (g ^ n) = n • η g := by
  induction n with
  | zero => simpa using hom_one h
  | succ n ih => rw [pow_succ, h, ih, succ_nsmul]

theorem van_smul (h : ∀ a b, η (a * b) = η a + η b) {g : 𝔾 p} (hg : g ∈ F.G) {w : Place p} (hv : Van η w) : Van η (g • w) := by
  intro x hx
  let g' : F.G := ⟨g, hg⟩
  have hm : ((g'⁻¹ * x * g' : F.G) : 𝔾 p) ∈ w.D := by
    rw [← Place.conj_mem_D_smul (g := g)]
    simpa [g', mul_assoc] using hx
  have := hv _ hm
  rwa [show g'⁻¹ * x * g' = g'⁻¹ * x * g'⁻¹⁻¹ by rw [inv_inv], hom_conj h] at this

theorem van_smul_iff (h : ∀ a b, η (a * b) = η a + η b) {g : 𝔾 p} (hg : g ∈ F.G) {w : Place p} : Van η (g • w) ↔ Van η w :=
  ⟨fun hv => by simpa using van_smul h (inv_mem hg) hv, van_smul h hg⟩

theorem exists_ne_and {H : Subgroup F.G} {B : Type} [AddCommGroup B] {η' : F.G → B} (h : ∀ a b, η (a * b) = η a + η b)
    (h' : ∀ a b, η' (a * b) = η' a + η' b) {a b : F.G} (ha : a ∈ H) (hb : b ∈ H) (h1 : η a ≠ 0) (h2 : η' b ≠ 0) :
    ∃ g ∈ H, η g ≠ 0 ∧ η' g ≠ 0 := by
  by_cases c : η' a = 0
  · by_cases d : η b = 0
    · exact ⟨a * b, mul_mem ha hb, by rw [h, d, add_zero]; exact h1, by rw [h', c, zero_add]; exact h2⟩
    · exact ⟨b, hb, d, h2⟩
  · exact ⟨a, ha, h1, c⟩

end hom

theorem bar_add {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (a b : F.G) : bar η (a * b) = bar η a + bar η b := by
  simp [bar, h.1]

theorem toCl_inertia {w : Place p} (hw : w ∉ S) {x : F.G} (hx : (x : 𝔾 p) ∈ w.I) : S.toCl x = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w (by simpa using hw) hx)

theorem homs_inertia {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) {w : Place p} (hw : w ∉ S) {x : F.G}
    (hx : (x : 𝔾 p) ∈ w.I) : η x = 0 := h.2 x ((QuotientGroup.eq_one_iff _).1 (toCl_inertia hw hx))

theorem toCl_ramKer {x : F.G} (hx : (x : 𝔾 p) ∈ ramKer F.G S.set) : S.toCl x = 1 := by
  have hc : IsClosed ((S.toCl.toMonoidHom.ker.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_singleton.preimage (map_continuous S.toCl))
  obtain ⟨y, hy, e⟩ := (ramKer_le_iff S.isLevel.stable hc).2 (fun w hw z hz =>
    ⟨⟨z, hz.2⟩, toCl_inertia (by simpa using hw) hz.1, rfl⟩) hx
  rwa [Subtype.ext e] at hy

theorem toCl_congr {g x : F.G} (h : (g : 𝔾 p)⁻¹ * x ∈ ramKer F.G S.set) : S.toCl x = S.toCl g :=
  (inv_mul_eq_one.1 (by simpa using toCl_ramKer (S := S) (x := g⁻¹ * x) h)).symm

theorem homs_toCl {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) {g x : F.G} (e : S.toCl x = S.toCl g) : η x = η g := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  rw [hf, hf, e]

theorem eps_eq_one {w : Place p} (hd : w.IsDeep F.G) {x : F.G} (hx : (x : 𝔾 p) ∈ w.D) : F.ε x = 1 := hd.2 ⟨hx, x.2⟩

def deepPrimeTameGenerator {q : Marked p} (hd : q.IsDeep F.G) : F.G := ⟨q.τ, hd.isTau.1.2⟩
def deepPrimeFrobenius {q : Marked p} (hd : q.IsDeep F.G) : F.G := ⟨q.φ, hd.isFrob.1⟩
theorem deepPrimeTameGenerator_mem_decomposition {q : Marked p} (hd : q.IsDeep F.G) : (deepPrimeTameGenerator hd : 𝔾 p) ∈ q.w.D := q.w.I_le_D hd.isTau.1.1
theorem deepPrimeFrobenius_mem_decomposition {q : Marked p} (hd : q.IsDeep F.G) : (deepPrimeFrobenius hd : 𝔾 p) ∈ q.w.D := Place.IsFrob.mem_D hd.isFrob

theorem tau_eq_zero {A : Type} [CommRing A] {η : F.G → A} (h : η ∈ S.homs A) {q : Marked p} (hd : q.IsDeep F.G) (hq : q.w ∉ S) :
    η (deepPrimeTameGenerator hd) = 0 := homs_inertia h hq hd.isTau.1.1

theorem van_marked {A : Type} [AddCommGroup A] [TopologicalSpace A] [T2Space A] {η : F.G → A}
    (h : ∀ a b, η (a * b) = η a + η b) (hc : Continuous η) {q : Marked p} (hd : q.IsDeep F.G)
    (hτ : η (deepPrimeTameGenerator hd) = 0) (hφ : η (deepPrimeFrobenius hd) = 0) : Van η q.w := by
  let H : Subgroup F.G :=
    { carrier := {x | η x = 0}
      one_mem' := hom_one h
      mul_mem' := fun {a b} ha hb => by change η (a * b) = 0; rw [h, ha, hb, add_zero]
      inv_mem' := fun {a} ha => by change η a⁻¹ = 0; rw [hom_inv h, ha, neg_zero] }
  intro g hg
  have cl : IsClosed ((H.map F.G.subtype : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact F.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hc)
  obtain ⟨y, hy, e⟩ := hd.toIsOver.D_le (K := F.K) cl ⟨deepPrimeTameGenerator hd, hτ, rfl⟩ ⟨deepPrimeFrobenius hd, hφ, rfl⟩ ⟨hg, g.2⟩
  rw [← Subtype.ext e]
  exact hy

theorem onto_of_two {ψ ξ : F.G → ℤ_[p]} (hψ : ψ ∈ T.homs ℤ_[p]) (hξ : ξ ∈ T.homs ℤ_[p]) {q : Marked p} (hd : q.IsDeep F.G)
    (h0 : ψ (deepPrimeTameGenerator hd) = 0) (hu : IsUnit (ψ (deepPrimeFrobenius hd))) (hv : IsUnit (ξ (deepPrimeTameGenerator hd))) (a b : ℤ_[p]) :
    ∃ g : F.G, (g : 𝔾 p) ∈ q.w.D ∧ ψ g = a ∧ ξ g = b := by
  let Φ : ↥(q.w.D ⊓ F.G) → ℤ_[p] × ℤ_[p] := fun x => (ψ ⟨x, x.2.2⟩, ξ ⟨x, x.2.2⟩)
  have cont : Continuous Φ := by
    have : Continuous fun x : ↥(q.w.D ⊓ F.G) => (⟨x, x.2.2⟩ : F.G) := continuous_subtype_val.subtype_mk _
    exact ((T.mem_homs_padic.1 hψ).2.1.comp this).prodMk ((T.mem_homs_padic.1 hξ).2.1.comp this)
  have : CompactSpace ↥(q.w.D ⊓ F.G) := isCompact_iff_compactSpace.1
    ((q.w.isClosed_D.inter F.K.isClosed).isCompact)
  have closed := (isCompact_range cont).isClosed
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  let x : ℤ_[p] := a * ↑u⁻¹
  let y : ℤ_[p] := (b - x * ξ (deepPrimeFrobenius hd)) * ↑v⁻¹
  have key : ∀ x y : ℤ_[p], (x * ψ (deepPrimeFrobenius hd), x * ξ (deepPrimeFrobenius hd) + y * ξ (deepPrimeTameGenerator hd)) ∈ Set.range Φ := fun x y => by
    refine (PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast).induction_on (p := fun z : ℤ_[p] × ℤ_[p] =>
      (z.1 * ψ (deepPrimeFrobenius hd), z.1 * ξ (deepPrimeFrobenius hd) + z.2 * ξ (deepPrimeTameGenerator hd)) ∈ Set.range Φ) (x, y)
      (closed.preimage (by fun_prop)) fun ⟨m, n⟩ => ?_
    refine ⟨⟨(deepPrimeFrobenius hd ^ m * deepPrimeTameGenerator hd ^ n : F.G), mul_mem (pow_mem (deepPrimeFrobenius_mem_decomposition hd) m) (pow_mem (deepPrimeTameGenerator_mem_decomposition hd) n), SetLike.coe_mem _⟩, ?_⟩
    change (ψ (deepPrimeFrobenius hd ^ m * deepPrimeTameGenerator hd ^ n), ξ (deepPrimeFrobenius hd ^ m * deepPrimeTameGenerator hd ^ n)) = _
    rw [hψ.1, hξ.1, hom_pow hψ.1, hom_pow hψ.1, hom_pow hξ.1, hom_pow hξ.1, h0]; simp
  obtain ⟨g, hg⟩ := key x y
  refine ⟨⟨g, g.2.2⟩, g.2.1, (congrArg Prod.fst hg).trans ?_, (congrArg Prod.snd hg).trans ?_⟩
  · rw [← hu]; simp [x, mul_assoc]
  · rw [← hv]; simp [y, mul_assoc]

theorem zetaMul_one (S : F.Lev) : S.zetaMul 1 = S.zeta := (S.int_one _).trans (Pt.aug_taylor _ _)

theorem not_sigma_ker {η : F.G → ZMod p} (hη : η ∈ S.homs (ZMod p)) (h : ∀ c : ZMod p, η ≠ c • F.σ) :
    ∃ g : F.G, F.ε g = 1 ∧ η g ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc', hs, hσ, hk, -⟩ := F.exists_cyc
  obtain ⟨g₁, hg₁⟩ := hs 1
  refine h (η g₁) (funext fun g => ?_)
  have hker : PadicInt.toZMod (c g - (((F.σ g).val : ℕ) : ℤ_[p])) = 0 := by simp [hσ]
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  obtain ⟨y, hy⟩ := hker
  obtain ⟨k, hk'⟩ := hs y
  have hc1 := (hc' S).1
  have e : η (g * (g₁ ^ (F.σ g).val * k ^ p)⁻¹) = 0 := hc _ ((hk _).1 (by
    rw [hc1, hom_inv hc1, hc1, hom_pow hc1, hom_pow hc1, hg₁, hk', nsmul_eq_mul, nsmul_eq_mul, ← hy]; ring))
  rw [hη.1, hom_inv hη.1, hη.1, hom_pow hη.1, hom_pow hη.1] at e
  simpa [add_neg_eq_zero, mul_comm] using e

end ArtinAllFieldsProofs.TowerMarkedPrimes
