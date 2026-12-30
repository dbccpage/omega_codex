import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalModel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.EulerFactorMultisets
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.CyclicPrimeBaseChange₂
open ArtinGalois.Data CharactersWithLocalConditions AutomorphyLiftingStatement
open ArtinGaloisProofs.l1b (E eul_eq)
open ArtinGaloisProofs.b1_b91 (dg)

section alg

theorem prod_root {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) (y : ℂ) :
    ∏ i ∈ Finset.range f, (1 - ζ ^ i * y) = 1 - y ^ f := by
  have h := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hf (α := y) rfl)
  simpa [Polynomial.eval_prod] using h.symm

theorem prod_map {ι : Type} (s : Finset ι) (m : Multiset ℂ) (F : ι → ℂ → ℂ) :
    ∏ i ∈ s, (m.map (F i)).prod = (m.map fun z => ∏ i ∈ s, F i z).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [Finset.prod_insert hi, ih, Multiset.prod_map_mul]

theorem E_pow {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) (a b : Multiset ℂ) (X : ℂ) :
    E (a.map (· ^ f)) (b.map (· ^ f)) (X ^ f) = ∏ i ∈ Finset.range f, E a b (ζ ^ i * X) := by
  simp only [E, Multiset.map_map, Function.comp_def]
  rw [prod_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  rw [prod_map]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  rw [← mul_pow, ← mul_pow, ← prod_root hf hζ]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem map_pow_mul {a : Multiset ℂ} {z : ℂ} (h : a.map (· * z) = a) (i : ℕ) : a.map (· * z ^ i) = a := by
  induction i with
  | zero => simp
  | succ i ih =>
    conv_rhs => rw [← h, ← ih, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp [pow_succ, mul_assoc]

theorem E_inv {f : ℕ} (hf : 0 < f) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) {a b : Multiset ℂ}
    (h : a.map (· * ζ) = a) (X : ℂ) : E (a.map (· ^ f)) (b.map (· ^ f)) (X ^ f) = E a b X ^ f := by
  rw [E_pow hf hζ]
  have : ∀ i ∈ Finset.range f, E a b (ζ ^ i * X) = E a b X := fun i _ => by
    rw [← ArtinGaloisProofs.l1b.E_map, map_pow_mul h]
  rw [Finset.prod_congr rfl this, Finset.prod_const, Finset.card_range]

theorem E_chars {l : ℕ} (he : l.Prime) {c x : ℂ} (hx : x ^ l = 1) (X : ℂ)
    (hc : c ^ (if x = 1 then 1 else l) = 1) {n : ℕ} (hn : n * (if x = 1 then 1 else l) = l) :
    E {1} {1} (X ^ (if x = 1 then 1 else l)) ^ n = ∏ k : Fin l, E {c} {(x ^ (k : ℕ))⁻¹} X := by
  have e1 : ∀ a b y : ℂ, E {a} {b} y = 1 - a * b * y := fun a b y => by simp [E]
  simp only [e1, one_mul]
  rw [Fin.prod_univ_eq_prod_range (fun k => 1 - c * (x ^ k)⁻¹ * X) l]
  split_ifs at hc hn ⊢ with h
  · subst h
    rw [pow_one] at hc
    subst hc
    simp only [mul_one] at hn
    simp [hn]
  · haveI : Fact l.Prime := ⟨he⟩
    have hp : IsPrimitiveRoot x l := by rw [← orderOf_eq_prime hx h]; exact IsPrimitiveRoot.orderOf _
    obtain rfl : n = 1 := Nat.eq_of_mul_eq_mul_right he.pos (hn.trans (one_mul l).symm)
    rw [pow_one, show 1 - X ^ l = 1 - (c * X) ^ l by rw [mul_pow, hc, one_mul], ← prod_root he.pos hp.inv]
    exact Finset.prod_congr rfl fun k _ => by rw [inv_pow]; ring

end alg

section sys
variable {F : Type} [Field F] [NumberField F]

theorem sys (f : RamanujanSelberg.Form F) : ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin f.n)) (α : RamanujanSelberg.Pl F → Fin f.n → ℂ), π.Unitary ∧
    ∀ v a, RamanujanSelberg.Sat v f.φ a → AutomorphicRepresentationsGL.HeckeM (π.loc v) (α v) ∧ AutomorphicRepresentationsGL.ms (α v) = a := by
  obtain ⟨π, hu, hπ⟩ := ArtinGaloisProofs.l1b.model f
  have ex : ∀ v, ∃ α : Fin f.n → ℂ, ∀ a, RamanujanSelberg.Sat v f.φ a → AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = a := fun v => by
    by_cases h : ∃ a, RamanujanSelberg.Sat v f.φ a
    · obtain ⟨a, ha⟩ := h
      obtain ⟨-, α, h1, h2⟩ := hπ v a ha
      exact ⟨α, fun a' ha' => ⟨h1, h2.trans (CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f ha ha')⟩⟩
    · exact ⟨fun _ => 0, fun a ha => (h ⟨a, ha⟩).elim⟩
  choose α hα using ex
  exact ⟨π, α, hu, hα⟩

theorem parameterMultiset_inv {n : ℕ} (α : Fin n → ℂ) : AutomorphicRepresentationsGL.ms α⁻¹ = (AutomorphicRepresentationsGL.ms α).map (·⁻¹) := by
  simp only [AutomorphicRepresentationsGL.ms, Multiset.map_map]
  rfl

theorem satake_multiset_eq {n m : ℕ} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)} (h : RankinSelbergTheory.Du π π'.dual 0) {S : Finset (RankinSelbergTheory.Pl F)}
    {α : RankinSelbergTheory.Pl F → Fin n → ℂ} {β : RankinSelbergTheory.Pl F → Fin m → ℂ} (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) :
    ∀ v ∉ S, AutomorphicRepresentationsGL.ms (α v) = AutomorphicRepresentationsGL.ms (β v) := by
  obtain ⟨rfl, e⟩ := h
  simp only [Complex.ofReal_zero, zero_mul, RankinSelbergTheory.GammaVerticalStrips.tw_zero] at e
  obtain ⟨γ, hγ, eγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual hα
  obtain ⟨δ, hδ, eδ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual hβ
  intro v hv
  have h2 := hδ v hv
  rw [e] at h2
  have := RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (hγ v hv) h2
  rw [eγ v hv, eδ v hv, parameterMultiset_inv, parameterMultiset_inv] at this
  exact Multiset.map_injective inv_injective this

theorem ident {A B : ℂ → ℂ} (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (h : ∀ s : ℂ, 1 < s.re → A s = B s) : A = B := by
  have ev : A =ᶠ[𝓝 (2 : ℂ)] B :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)) h
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => hA.analyticAt s) (fun s _ => hB.analyticAt s) ev

end sys

variable {K K' : Fld} {l : ℕ} [NumberField K] [NumberField K']

theorem residueCard_cpow_above (h : K ≤ K') (w : RamanujanSelberg.Pl K') (s : ℂ) : letI := ArtinGalois.alg h;
    (SymplecticTransfer.qv w : ℂ) ^ (-s) = ((SymplecticTransfer.qv (w.under (𝓞 K)) : ℂ) ^ (-s)) ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  letI := ArtinGalois.alg h
  have e1 : (SymplecticTransfer.qv w : ℂ) = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) := by simp [SymplecticTransfer.qv]
  have e2 : (SymplecticTransfer.qv (w.under (𝓞 K)) : ℂ) = ((Ideal.absNorm (w.under (𝓞 K)).asIdeal : ℕ) : ℂ) := by simp [SymplecticTransfer.qv]
  rw [e1, e2, absNorm_place_above h w, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem lFunction_eq_prod_of_local_factors (hc : CycExt l K K') {ι : Type} [Fintype ι] {n m : ι → ℕ} {n' m' : ℕ}
    {S : Finset (RamanujanSelberg.Pl K)} {α : ∀ i, RamanujanSelberg.Pl K → Fin (n i) → ℂ} {β : ∀ i, RamanujanSelberg.Pl K → Fin (m i) → ℂ}
    {α' : RamanujanSelberg.Pl K' → Fin n' → ℂ} {β' : RamanujanSelberg.Pl K' → Fin m' → ℂ}
    {L : ι → ℂ → ℂ} {L' : ℂ → ℂ} (hL : ∀ i, RankinSelbergTheory.IsPartialRankinSelbergL S (α i) (β i) (L i))
    (hL' : RankinSelbergTheory.IsPartialRankinSelbergL (S.biUnion (Ovs hc)) α' β' L')
    (loc : ∀ v ∉ S, ∀ s : ℂ, ∏ w ∈ Ovs hc v, E (AutomorphicRepresentationsGL.ms (α' w)) (AutomorphicRepresentationsGL.ms (β' w)) ((SymplecticTransfer.qv w : ℂ) ^ (-s)) =
      ∏ i, E (AutomorphicRepresentationsGL.ms (α i v)) (AutomorphicRepresentationsGL.ms (β i v)) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))
    (s : ℂ) (hs : 1 < s.re) : L' s = ∏ i, L i s := by
  letI := ArtinGalois.alg hc.1
  have mem : ∀ w, w ∈ S.biUnion (Ovs hc) ↔ w.under (𝓞 K) ∈ S := fun w => by
    simp only [Finset.mem_biUnion, mem_placesOver₃]
    exact ⟨fun ⟨v, hv, e⟩ => e ▸ hv, fun h => ⟨_, h, rfl⟩⟩
  let e : (Σ v : {v // v ∉ S}, {w // w ∈ Ovs hc v.1}) ≃ {w // w ∉ S.biUnion (Ovs hc)} :=
    { toFun := fun x => ⟨x.2.1, fun h => x.1.2 ((mem_placesOver₃ hc _ _).1 x.2.2 ▸ (mem _).1 h)⟩
      invFun := fun w => ⟨⟨w.1.under (𝓞 K), fun h => w.2 ((mem _).2 h)⟩, w.1, (mem_placesOver₃ hc _ _).2 rfl⟩
      left_inv := by
        rintro ⟨⟨v, hv⟩, w, hw⟩
        obtain rfl := (mem_placesOver₃ hc v w).1 hw
        rfl
      right_inv := fun w => rfl }
  have h1 := ((e.hasProd_iff).2 (hL' s hs)).sigma fun v => hasProd_fintype _
  refine h1.unique ?_
  refine (hasProd_prod fun i (_ : i ∈ Finset.univ) => hL i s hs).congr_fun fun v => ?_
  show ∏ w : {w // w ∈ Ovs hc v.1}, (RankinSelbergTheory.eul (α' w.1) (β' w.1) ((SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹ = _
  simp only [eul_eq, Finset.prod_inv_distrib]
  rw [Finset.univ_eq_attach, Finset.prod_attach (Ovs hc v.1) fun w => E (AutomorphicRepresentationsGL.ms (α' w)) (AutomorphicRepresentationsGL.ms (β' w)) ((SymplecticTransfer.qv w : ℂ) ^ (-s)),
    loc v.1 v.2 s]

end ArtinGaloisProofs.CyclicPrimeBaseChange₂
