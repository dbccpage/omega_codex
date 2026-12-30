import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMTypesWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Conjugates
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
namespace MonodromyLiftingTowers
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight
variable {l n : ℕ} [Fact l.Prime]

def wc (n s : ℕ) (a : ℤ) (K : Fld) : (K →+* ℂ) → Fin n → ℤ :=
  fun _ i => a + s * ((n : ℤ) - 1 - i) - ((n : ℤ) - 1) + i

omit [Fact l.Prime] in
theorem progressionWeight_admissible {K : Fld} {s : ℕ} {a : ℤ} (hs : 0 < s) (ha : 2 * a = ((n : ℤ) - 1) * (1 - s)) :
    TameTaylorWilesSystems.IsDominantConjSelfDualWeight (wc n s a K) := fun φ => ⟨fun i j hij => anti_aux s hs _ _ _ hij, fun i => by
  simp only [wc, rev_z]
  linarith⟩

omit [Fact l.Prime] in
theorem Wt_wc_iff_AP {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {s : ℕ} {a : ℤ} (hs : 0 < s)
    (ha : 2 * a = ((n : ℤ) - 1) * (1 - s)) : π.Wt (wc n s a K) ↔ HasArithmeticProgressionWeights π s := by
  have hc : (2 : ℂ) * a = ((n : ℂ) - 1) * (1 - s) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) ha
  have e : ∀ φ : K →+* ℂ, apM n s =
      Multiset.map (fun i : Fin n => -(((wc n s a K φ i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB n i)) Finset.univ.val := fun φ => by
    rw [apM, rng]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [wc, AutomorphicRepresentationsGL.rhoB]
    push_cast
    linear_combination (1 / 2 : ℂ) * hc
  exact ⟨fun h φ => (h φ).2.trans (e φ).symm, fun h φ => ⟨(progressionWeight_admissible hs ha φ).1, (h φ).trans (e φ)⟩⟩

theorem spread {K : Fld} [NumberField K] {f : ℤ} {h : HodgeTateWeightFamily l} (w : IsConjugateSymmetricWeights K f h) :
    ∃ s : ℕ, Odd s ∧ ¬ l ∣ s ∧ ∀ τ, ∀ x ∈ h τ, ∀ y ∈ h τ, x - y < s := by
  have lp : l.Prime := Fact.out
  let rs : (Qb →+* Ql l) → (K →+* Ql l) := fun τ => τ.comp (algebraMap K Qb)
  have key : ∀ τ τ', rs τ = rs τ' → h τ = h τ' := fun τ τ' e => by
    obtain ⟨g, eg⟩ := PolarisedDeformation.th2.emb_conj τ τ'
    have gK : g ∈ Gal K := mem_Gal.2 fun x hx => τ.injective (by
      rw [eg]
      exact (RingHom.congr_fun e ⟨x, hx⟩).symm)
    rw [← (w τ).1 g gK]
    exact congrArg h (RingHom.ext eg)
  let F : (K →+* Ql l) → ℕ := fun φ => if z : ∃ τ, rs τ = φ then ((h z.choose).map Int.natAbs).sum else 0
  have b : ∀ τ, ∀ x ∈ h τ, x.natAbs ≤ ∑ φ, F φ := fun τ x hx => by
    have z : ∃ τ', rs τ' = rs τ := ⟨τ, rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (rs τ)))
    simp only [F, dif_pos z]
    rw [key _ _ z.choose_spec]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hx)
  generalize ∑ φ, F φ = t at b
  refine ⟨2 * (l * t) + 1, odd_two_mul_add_one _, fun d => lp.one_lt.ne' (Nat.dvd_one.1
    ((Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.intro _ rfl) 2)).1 d)), fun τ x hx y hy => ?_⟩
  have h1 := b τ x hx
  have h2 := b τ y hy
  have h3 : t ≤ l * t := Nat.le_mul_of_pos_left _ lp.pos
  omega

theorem good_l (hFl : PolarisedDeformation.K.Fl) {K : Fld} {R : Rep n (Ol l)} (hR : IsRep (Gal K) R)
    {P : Ideal Zb} (hm : P.IsMaximal) (hl : (l : Zb) ∈ P) (hc : PadicHodge.D.IsPotentiallyCrystalline₂ K P R) :
    ∃ k' : Fld, FiniteDimensional ℚ k' ∧ ∀ N : Fld, FiniteDimensional ℚ N → K ≤ N → k' ≤ N →
      PadicHodge.D.cris n l N P R ∧ n ≤ GaloisComparison.qq N P := by
  obtain ⟨k₁, a, f₁, c⟩ := hc
  obtain ⟨k₂, f₂, -, -, q⟩ := hFl.2.1 ⊥ P (n + 1) inferInstance hm n.succ_pos
  rw [bot_sup_eq] at q
  refine ⟨k₁ ⊔ k₂, fd_sup f₁ f₂, fun N fN KN le => ⟨?_, ?_⟩⟩
  · exact (BreuilKisin.deformationRing_hypotheses_holds.L.res n l k₁ N P R R ⟨f₁, hm, hl⟩ ⟨fN, hm, hl⟩ (loc_mono (le_sup_left.trans le))
      (hR.mono (loc_le.trans (Gal_anti a))) (hR.mono (loc_le.trans (Gal_anti KN))) (.refl _ _)).1 c
  · have := f₂
    have := fN
    have := hm
    obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (le_sup_right.trans le) P
    have h2 : 1 < GaloisComparison.qq (⊥ : Fld) P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
    have h3 : 1 < GaloisComparison.qq k₂ P := WeilDeligneTheory.one_lt_residueCard₁₃ _ P
    calc n ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le.trans' n.le_succ
      _ ≤ GaloisComparison.qq (⊥ : Fld) P ^ (n + 1) := Nat.pow_le_pow_left h2 _
      _ = GaloisComparison.qq k₂ P := q.symm
      _ ≤ GaloisComparison.qq k₂ P ^ f := Nat.le_self_pow f0.ne' _
      _ = GaloisComparison.qq N P := hf.symm

theorem cris_ex (hFl : PolarisedDeformation.K.Fl) {K X : Fld} {R : Rep n (Ol l)} (fK : FiniteDimensional ℚ K)
    (fX : FiniteDimensional ℚ X) (hR : IsRep (Gal K) R)
    (hc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧ K ≤ N ∧ X ≤ N ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l N P R ∧ n ≤ GaloisComparison.qq N P := by
  have lp : l.Prime := Fact.out
  obtain ⟨T, -, tT, cT⟩ := reps_of hFl fK (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  have ex : ∀ P : Ideal Zb, ∃ k' : Fld, P.IsMaximal → (l : Zb) ∈ P → FiniteDimensional ℚ k' ∧
      ∀ N : Fld, FiniteDimensional ℚ N → K ≤ N → k' ≤ N → PadicHodge.D.cris n l N P R ∧ n ≤ GaloisComparison.qq N P := fun P => by
    by_cases h : P.IsMaximal ∧ (l : Zb) ∈ P
    · obtain ⟨k', a⟩ := good_l hFl hR h.1 h.2 (hc P h.1 h.2)
      exact ⟨k', fun _ _ => a⟩
    · exact ⟨⊥, fun z z' => (h ⟨z, z'⟩).elim⟩
  choose k hk using ex
  obtain ⟨N, f, nN, le, b⟩ := TensorProductLifting.big_normal T k (fun P h => (hk P (tT P h).1 (tT P h).2).1) (fd_sup fK fX)
  have KN : K ≤ N := le_sup_left.trans le
  refine ⟨N, f, nN, KN, le_sup_right.trans le, fun P hm hl => ?_⟩
  obtain ⟨Q, hQ, s, hs, rfl⟩ := not_out (cT P ⟨hm, hl⟩)
  have mQ := (tT Q hQ).1
  have g := (hk Q mQ (tT Q hQ).2).2 N f KN (b Q hQ)
  have := f
  have := mQ
  refine ⟨cris_move f nN KN hR mQ (tT Q hQ).2 hs g.1, ?_⟩
  rw [qq_smul_eq_of_conj_mem (fun x hx => nN s x hx) (fun x hx => by simpa using nN s⁻¹ x hx)]
  exact g.2

omit [Fact l.Prime] in
theorem idx_eq {K K' X : Fld} (le : K ≤ K') (d : LinearlyDisjointFromGalois K K' X) (c : cyc l ≤ X) :
    (Gal (cyc l)).relIndex (Gal K') = (Gal (cyc l)).relIndex (Gal K) := by
  have : (Gal (cyc l)).Normal := ⟨fun h hh g => (mm1.galOver_cyc l).2 g (Gal_bot g) h hh⟩
  have e : ∀ H : Subgroup G, (Gal (cyc l)).relIndex H = Nat.card (H.map (QuotientGroup.mk' (Gal (cyc l)))) :=
    fun H => by rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  rw [e, e]
  congr 2
  refine le_antisymm (Subgroup.map_mono (Gal_anti le)) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h, hh, z⟩ := d g hg
  exact ⟨h, hh, QuotientGroup.eq.2 (Gal_anti c z)⟩

variable (l n) in
def HasBigImageAndCyclotomicIndex (K : Fld) (R : Rep n (Ol l)) : Prop := Big K (red R) ∧ n * n < (Gal (cyc l)).relIndex (Gal K)

theorem exists_field_preserving_bigImage (hIm : PolarisedDeformation.H.ImUp) {K : Fld} {R : Rep n (Ol l)} (hK : Fd K) (rep : IsRep (Gal K) R) (k : HasBigImageAndCyclotomicIndex l n K R) :
    ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver (kp K) X ∧ (∀ g ∈ Gal X, red R g = 1) ∧
      ∀ K', K ≤ K' → LinearlyDisjointFromGalois K K' X → HasBigImageAndCyclotomicIndex l n K' R := by
  obtain ⟨X, fX, gX, KX, h1, cX, hX⟩ := hIm l n K R hK rep
  refine ⟨X, fX, ⟨inf_le_left.trans KX, fun g _ h hh => gX.2 g (Gal_bot g) h hh⟩, h1, fun K' le d => ?_⟩
  obtain ⟨e, -, i⟩ := hX X K' le_rfl le d
  exact ⟨⟨i k.1.1, e ▸ k.1.2.1, fun h z hz => le (k.1.2.2 h z hz)⟩, (idx_eq le d cX).symm ▸ k.2⟩

theorem tow (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) {K N : Fld} {R : Rep n (Ol l)} (hK : Fd K) (rep : IsRep (Gal K) R)
    (k : HasBigImageAndCyclotomicIndex l n K R) (fN : FiniteDimensional ℚ N) {S Z : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) (invZ : ∀ P ∈ Z, ∀ g ∈ Gal (kp K), g • P ∈ Z)
    (dj : ∀ P ∈ Z, P ∉ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ HasBigImageAndCyclotomicIndex l n K₁ R ∧
      (∀ P ∈ S, loc K P ≤ Gal K₁) ∧ ∀ P ∈ Z, Spl K₁ P ∧ loc K₁ P ≤ Gal N := by
  obtain ⟨X, fX, gX, -, hX⟩ := exists_field_preserving_bigImage hIm hK rep k
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal N
  obtain ⟨K₁, t, f, d, a, b⟩ := PrescribedCompletionTower.exists_tower_enlarge_split hFl hK fX gX fN₀ ⟨bot_le, fun g _ h hh => nN g h hh⟩ hS hZ inv invZ dj
  exact ⟨K₁, t, f, hX K₁ (le_of_fieldTower₃ t) d, fun P hP => (a P hP).2 ▸ loc_le,
    fun P hP => ⟨(b P hP).1, (b P hP).2.trans (Gal_anti leN)⟩⟩

omit [Fact l.Prime] in
theorem parahoricFixed_of_spherical {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P : Ideal Zb} {s : ℕ} {b : Fin s → ℕ}
    (pos : ∀ j, 0 < b j) (sum : ∑ j, b j = n) (h : Sph π P) : HasParahoricFixedVector π P b := by
  obtain ⟨β, h1, h2⟩ := TameTaylorWilesSystems.HeckeEigensystems.exists_blocks b pos sum
  obtain ⟨hP, h⟩ := h
  exact ⟨hP, β, h1, h2, kb.fixes_mono ((Subgroup.closure_le _).2 fun _ hg => hg.1) h⟩

omit [Fact l.Prime] in
theorem parahoricFixed_smul {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P : Ideal Zb} {s : ℕ} {b : Fin s → ℕ}
    {g : G} (hg : g ∈ Gal K) (h : HasParahoricFixedVector π P b) : HasParahoricFixedVector π (g • P) b := by
  obtain ⟨hP, β, h1, h2, h⟩ := h
  refine ⟨max_smul hP g, β, h1, h2, ?_⟩
  rw [PolarisedDeformation.da.pt_smul P hP hg]
  exact h
end MonodromyLiftingTowers
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
namespace MonodromyLiftingTowers
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight
variable {l n : ℕ} [Fact l.Prime]

omit [Fact l.Prime] in
theorem inertiaGenerator_smul {K : Fld} {P : Ideal Zb} {τ g : G} (hg : g ∈ Gal K) (h : TameTaylorWilesSystems.GeneratesProLInertia l K P τ) :
    TameTaylorWilesSystems.GeneratesProLInertia l K (g • P) (g * τ * g⁻¹) := by
  have up : ∀ x ∈ Ine P ⊓ Gal K, g * x * g⁻¹ ∈ Ine (g • P) ⊓ Gal K := fun x hx =>
    ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hx.1), (Gal K).mul_mem ((Gal K).mul_mem hg hx.2) ((Gal K).inv_mem hg)⟩
  refine ⟨up τ h.1, fun Q _ f hf sm pw x hx => ?_⟩
  obtain ⟨N, fN, hN⟩ := sm
  obtain ⟨N₀, fN₀, leN, nN⟩ := CharactersWithLocalConditions.exists_normal N
  have := h.2 Q (fun y => f (g * y * g⁻¹)) (fun a ha b hb => by
      rw [← hf _ (up a ha) _ (up b hb)]
      congr 1
      group)
    ⟨N₀, fN₀, fun y hy h0 => hN _ (up y hy) (Gal_anti leN (nN g y h0))⟩ (fun y hy => pw _ (up y hy))
    (g⁻¹ * x * g) ⟨mem_Ine_smul.1 hx.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hg) hx.2) hg⟩
  simpa [mul_assoc] using this

theorem isHom_map_conj₃ {A : Type} [Group A] {H : Subgroup G} {f : G → A} (hf : IsHom H f) {g x : G} (hg : g ∈ H) (hx : x ∈ H) :
    f (g * x * g⁻¹) = f g * f x * (f g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← hf _ (mul_mem (mul_mem hg hx) (inv_mem hg)) _ hg, ← hf _ hg _ hx]
  simp

theorem jordanTypeEquations_and_exact_conj {K : Fld} {R : Rep n (Ol l)} (rep : IsRep (Gal K) R) {g τ : G} (hg : g ∈ Gal K) (hτ : τ ∈ Gal K)
    {s : ℕ} {b : Fin s → ℕ} (h : TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val ∧ TameTaylorWilesSystems.Exact b (gen R τ).val) :
    TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R (g * τ * g⁻¹)).val ∧ TameTaylorWilesSystems.Exact b (gen R (g * τ * g⁻¹)).val := by
  have e : (gen R (g * τ * g⁻¹)).val = (gen R g).val * (gen R τ).val * (gen R g)⁻¹.val := by
    simp only [gen, isHom_map_conj₃ rep.1 hg hτ, map_mul, map_inv, Units.val_mul]
  rw [e]
  exact ⟨th3.jordanTypeEquations_conj _ h.1, th3.exact_conj_matrix _ h.2⟩

theorem exists_type_extension_exact_parahoricFixed (hFl : PolarisedDeformation.K.Fl) {K L : Fld} [NumberField K] [NumberField L] {Y : TameTypeData l n} {ρ : Rep n (kl l)}
    (fK : Fd K) (fL : Fd L) (le : K ≤ L) (hom : IsHom (Gal K) ρ)
    (ok : Y.Ok K ∅ ρ) (sp : ∀ P ∈ Y.U K, loc K P ≤ Gal L) : ∃ Y' : TameTypeData l n, Y'.U L = Y.U K ∧ Y'.Ok L ∅ ρ ∧
      (∀ R : Rep n (Ol l), IsRep (Gal K) R → ExY Y R → ExY Y' R) ∧
      ∀ π : Cusp K (Fin n), (∀ P ∈ Y.T, HasParahoricFixedVector π P (Y.n P)) → ∀ P ∈ Y'.T, HasParahoricFixedVector π P (Y'.n P) := by
  have GK : Gal K ≤ Gal (kp K) := Gal_anti fK.1.le
  have GL' : Gal (kp L) ≤ Gal (kp K) := Gal_anti (maximalReal_mono le)
  obtain ⟨B, hB⟩ := ok.dv.fin
  let S : Set (Ideal Zb) := {P | ∃ Q ∈ Y.T, ∃ g ∈ Gal K, P = g • Q}
  have SU : ∀ P ∈ S, P ∈ Y.U K := by
    rintro _ ⟨Q, hQ, g, hg, rfl⟩ o
    exact o Q hQ ⟨g, GK hg, rfl⟩
  obtain ⟨T, rT, tT, cT⟩ := reps_of hFl fL.1.tr.1 (S := S) (B := B) fun P h => ⟨ok.dv.max P (SU P h), hB P (SU P h)⟩
  have ex : ∀ P, ∃ (Q : Ideal Zb) (g : G), P ∈ T → Q ∈ Y.T ∧ g ∈ Gal K ∧ P = g • Q := fun P => by
    by_cases h : P ∈ T
    · obtain ⟨Q, hQ, g, hg, e⟩ := tT P h
      exact ⟨Q, g, fun _ => ⟨hQ, hg, e⟩⟩
    · exact ⟨P, 1, fun z => (h z).elim⟩
  choose q g hq using ex
  let Y' : TameTypeData l n := ⟨T, fun P => Y.s (q P), fun P => Y.n (q P), fun P => g P * Y.τ (q P) * (g P)⁻¹, fun P => Y.c (q P)⟩
  have hU : Y'.U L = Y.U K := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, t, ht, rfl⟩ := not_out h
      exact ok.dv.inv Q (SU Q (tT Q hQ)) t (GL' ht)
    · intro h
      obtain ⟨Q, hQ, t, ht, rfl⟩ := not_out h
      by_cases tK : t ∈ Gal K
      · exact cT _ ⟨Q, hQ, t, tK, rfl⟩
      · obtain ⟨c, hc⟩ := mh1.exists_conj
        obtain ⟨Q', hQ', u, hu', e⟩ := not_out (cT _ ⟨Q, hQ, c * t,
          fK.1.two c (hu.conj_mem hc) t ht (fK.1.cx c hc) tK, rfl⟩)
        intro o
        refine o Q' hQ' ⟨c⁻¹ * u, mul_mem (inv_mem (PolarisedDeformation.hu.conj_mem hc)) hu', ?_⟩
        rw [mul_smul, ← e, mul_smul, inv_smul_smul]
  have back : ∀ P ∈ T, ∀ x ∈ loc L P, (g P)⁻¹ * x * g P ∈ loc K (q P) := fun P h x hx => by
    obtain ⟨a, b, c⟩ := hq P h
    exact (loc_smul fK.1 (GK b)).1 (c ▸ loc_mono le hx)
  have conj : ∀ (a x : G), x = a * (a⁻¹ * x * a) * a⁻¹ := fun a x => by group
  refine ⟨Y', hU, ⟨rT, hU.symm ▸ mt1.isSplitPlaceSetAwayFromEll_of_le fK fL le ok.dv, Set.empty_disjoint _, fun P h x hx => ?_,
    fun P h x hx => ?_, fun P h => ok.sum _ (hq P h).1, fun P h => ok.pos _ (hq P h).1, fun P h => ?_,
    fun P h => ok.inj _ (hq P h).1, fun P h j => ?_⟩, fun R rep hR P h => ?_, fun π hπ P h => ?_⟩
  · rw [conj (g P) x]
    exact (mm1.galOver_cyc l).2 _ (Gal_bot _) _ (ok.q _ (hq P h).1 (back P h x hx))
  · rw [conj (g P) x, isHom_map_conj₃ hom (hq P h).2.1 (loc_le (back P h x hx)), ok.triv _ (hq P h).1 _ (back P h x hx)]
    simp
  · refine mt1.lgen_of_inertia_eq (inertia_inf_gal_eq_of_decomposition_le le (sp P (SU P (tT P h)))).symm ?_
    have := inertiaGenerator_smul (hq P h).2.1 (ok.gen _ (hq P h).1)
    rwa [← (hq P h).2.2] at this
  · have e : TameTaylorWilesSystems.residueFieldCard₃ L P = TameTaylorWilesSystems.residueFieldCard₃ K (q P) := by
      have e1 : GaloisComparison.qq L P = GaloisComparison.qq K P := residueCard_eq_of_split₂ le (rT.1 P h) (sp P (SU P (tT P h)))
      have := ok.reps.1 _ (hq P h).1
      have b := (hq P h).2.1
      have e2 := qq_smul_eq_of_conj_mem (K := K) (P := q P) (g := g P) (fun x hx => mul_mem (mul_mem b hx) (inv_mem b))
        (fun x hx => mul_mem (mul_mem (inv_mem b) hx) b)
      rw [← (hq P h).2.2] at e2
      exact e1.trans e2
    rw [e]
    exact ok.root _ (hq P h).1 j
  · exact jordanTypeEquations_and_exact_conj rep (hq P h).2.1 (ok.gen _ (hq P h).1).1.2 (hR _ (hq P h).1)
  · have := parahoricFixed_smul (hq P h).2.1 (hπ _ (hq P h).1)
    rwa [← (hq P h).2.2] at this
end MonodromyLiftingTowers
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight
namespace MonodromyLiftingTowers

theorem raise_level_harris_step (hR : LevelRaisingWithDrift) (hH : HsU) (hC : CrystallineWeightBounds) (hB : AutomorphyLifting.T.BfF) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal)
    (hAt : E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) (n : ℕ) :
    ∃ C : ℕ, ∀ (l s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
    (r R : Rep n (Ol l)) (U : Set (Ideal Zb)), C < l → HasBigImageAndCyclotomicIndex l n K R → Sw K ι s h π r R U →
    (∀ P : Ideal Zb, P.IsMaximal → Sph π P) → (∀ P ∈ U, loc K P ≤ Gal (cyc l)) →
    (∀ P ∈ U, ∀ g ∈ loc K P, red r g = 1) → (∀ P ∈ U, ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen R x).val - 1)) →
    SwO K ι h R := by
  obtain ⟨C₁, h1⟩ := hR n
  obtain ⟨C₂, h2⟩ := hH n
  refine ⟨C₁ + C₂ + n, ?_⟩
  intro l s _ K _ ι h π r R U lC kp0 sw sph cU tr nil
  have lp : l.Prime := Fact.out
  have n1 := sw.rg.one
  have n0 : 0 < n := by omega
  have fK := sw.rg.fd
  have s0 := sw.odd.pos
  obtain ⟨t, ht⟩ := sw.odd
  have ha : 2 * (-((n : ℤ) - 1) * t) = ((n : ℤ) - 1) * (1 - s) := by
    rw [ht]
    push_cast
    ring
  generalize -((n : ℤ) - 1) * t = a at ha
  obtain ⟨Y, ok, hYU, hty⟩ := LiftBaseChangeFields.exists_jordanType_data (R := R) (r := r) hTG hFl hJ fK sw.dv (by omega) cU tr nil
  subst hYU
  have bigr := LiftBaseChangeFields.big_iso sw.tgt.iso sw.big
  have irr : Irr (Gal K) (red r) := Irr.mono bigr.1 inf_le_left
  have nn : n ≤ n * n := Nat.le_mul_of_pos_right n n0
  obtain ⟨T₁, rT, tT, cT⟩ := reps_of hFl fK.1.tr.1 (S := {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (B := {l})
    fun P h => ⟨h.1, fun o => o l (by simp) lp h.2⟩
  obtain ⟨lo, hi, hc⟩ := hC l n K ι (wc n s a K)
  have isoL : ∀ σ ∈ Lifts (Gal K) (red r), AutomorphyLiftingStatement.Iso (Gal K) (red r) (red σ) := fun σ hσ =>
    ⟨1, fun g hg => by simp [hσ.2 g hg]⟩
  obtain ⟨π₅, σ, rg5, w5, at5, li5, lv5, ex5⟩ := h1 l K ι (wc n s a K) π r Y T₁ lo hi R (by omega)
    ⟨sw.rg, (Wt_wc_iff_AP s0 ha).2 sw.ap, (hB l (n * n) K lp).2.1 n nn sw.bf, lt_of_le_of_lt nn kp0.2, sw.att, bigr, ok,
      fun P m _ => sph P m, fun P hP => parahoricFixed_of_spherical (ok.pos P hP) (ok.sum P hP) (sph P (ok.reps.1 P hP))⟩
    rT (fun P hP => (tT P hP).2)
    (fun P m hl => by
      obtain ⟨Q, hQ, g, hg, e⟩ := not_out (cT P ⟨m, hl⟩)
      exact ⟨Q, hQ, g, hg, e⟩)
    (fun π' σ rg w at' li sp P hP hl => hc π' σ n1 rg.conjSelfDual₂ w at' (irr.iso (isoL σ li)) P (tT P hP).1 hl
      (sp P (tT P hP).1 hl)) sw.tgt.rep sw.tgt.iso hty
  have u5 := rg5.conjSelfDual₂.1
  obtain ⟨B₅, hB₅⟩ := (hLo n K π₅ ⊥ n0 fK u5).2.2.1
  obtain ⟨B, hBU⟩ := ok.dv.fin
  let Z : Set (Ideal Zb) := {P | P.IsMaximal ∧ P ∉ Y.U K ∧ ¬ Sph π₅ P}
  have zB : ∀ P ∈ Z, ¬ Off (B ∪ B₅) P := fun P hP o =>
    hP.2.2 (hB₅ P hP.1 fun p hp => o p (Finset.mem_union_right _ hp))
  obtain ⟨N, fN, -, hk⟩ := hK n K π₅ Z (B ∪ B₅) fK u5 zB
  obtain ⟨L, tL, fL, kpL, sU, sZ⟩ := tow hFl hIm fK sw.tgt.rep kp0 fN (S := Y.U K) (Z := Z) (B := B ∪ B₅)
    (fun P hP => ⟨ok.dv.max P hP, fun o => hBU P hP fun p hp => o p (Finset.mem_union_left _ hp)⟩)
    (fun P hP => ⟨hP.1, zB P hP⟩) ok.dv.inv
    (fun P hP g hg => ⟨max_smul hP.1 g, fun z => hP.2.1 (by simpa using ok.dv.inv _ z g⁻¹ (inv_mem hg)),
      fun z => hP.2.2 (by
        simpa using ((hLo n K π₅ (g • P) n0 fK u5).2.2.2.2.2.2.2.2.2.2 g⁻¹ (inv_mem hg) rg5.conjSelfDual₂).2.1 z)⟩)
    fun P hP => hP.2.1
  have := mt1.nf fL
  have le := le_of_fieldTower₃ tL
  have isoR : AutomorphyLiftingStatement.Iso (Gal L) (red R) (red σ) := (sw.tgt.iso.trans (isoL σ li5)).mono (Gal_anti le)
  have A := (hAt l n K ι π₅ (hf n) σ).2 n0 u5 at5
  obtain ⟨π₆, u6, bc6⟩ := A.2.2.2.2.2.2 L tL (TensorProductLifting.irr_gen ((Irr.mono kpL.1.1 inf_le_left).iso isoR))
  have at6 : IsAttachedHalfExponent π₆ ι (hf n) σ := (A.1 L π₆ le).1 bc6
  have up := hUp n K L π₅ π₆ fK tL u5 u6 bc6
  have okσ : Y.Ok K ∅ (red σ) := { ok with triv := fun P hP g hg => (li5.2 g hg.2).trans (ok.triv P hP g hg) }
  obtain ⟨Y', hU', ok', ex', par'⟩ := exists_type_extension_exact_parahoricFixed hFl fK fL le li5.1.1.red okσ sU
  have sph6 : ∀ P : Ideal Zb, P.IsMaximal → P ∉ Y'.U L → Sph π₆ P := fun P m hP => by
    rw [hU'] at hP
    by_cases z : Sph π₅ P
    · exact (up.2.2.2.2.2.2 P).2.1 z
    · refine (hk L π₆ tL u6 bc6 P ⟨m, hP, z⟩ (sZ P ⟨m, hP, z⟩).2).1 ?_
      exact ((lv5.out P m hP fun hl => z (lv5.ell P m hl)).resolve_left z).2
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  obtain ⟨M, _, A', t4, rest⟩ := h2 l s L ι h π₆ σ R Y' (by omega) kpL.2
    ⟨sw.nd, sw.odd, sw.ns, (hB l _ K lp).1 L sw.bf tL, (hB l _ K lp).1 L sw.bs tL,
      ⟨n1, fL, up.2.1 rg5.conjSelfDual₂, regularAlgebraic_baseChange_of_tower hUp fK tL u5 u6 bc6 rg5.ra, up.2.2.2.1 rg5.gd⟩,
      (up.2.2.2.2.2.1 s).1 ((Wt_wc_iff_AP s0 ha).1 w5), at6, sph6, ok'.dv,
      ⟨sw.tgt.rep.mono (Gal_anti le), DworkFamily.BrauerDescentCMFields.pol_mono fK fL le sw.tgt.pol, isoR, fun P m hP hl g hg =>
        sw.tgt.unr P m (hU' ▸ hP) hl g ⟨hg.1, Gal_anti le hg.2⟩⟩, kpL.1,
      fun P m hl => by
        have z := Lw.res n l K L P R R ⟨fdK, m, hl⟩ ⟨fL.1.fd, m, hl⟩ (loc_mono le) (sw.tgt.rep.mono loc_le)
          (sw.tgt.rep.mono (loc_le.trans (Gal_anti le))) (.refl _ _)
        exact ⟨z.1 (sw.ht P m hl).1, z.2 _ (sw.ht P m hl).2.1, (sw.ht P m hl).2.2⟩, sw.weightSubLt⟩ ok'
    (fun P hP => by
      have z := par' π₅ lv5.par P hP
      exact (((up.2.2.2.2.2.2 P).2.2.2.2.1 (kb.iwa_of_parF z)).1 _ _).1 z)
    (ex' σ li5.1 ex5) (ex' R sw.tgt.rep hty)
  exact ⟨M, inferInstance, A', tL.trans t4, rest⟩
end MonodromyLiftingTowers
open MonodromyLiftingTowers

theorem liftM_of (hW : E.JacobiSumWeightsMetabelianRigidity) (hR : LevelRaisingWithDrift) (hH : HsU) (hC : CrystallineWeightBounds) (hD : E.TowerDescentEveryRank) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF)
    (hQ : DworkFamily.T.GrothendieckQuasiUnipotence) (hJ : DworkFamily.T.UnipotentJordanForm) (hTG : TameTaylorWilesSystems.T.TameGal) (hAt : E.At) (hWt : WtEx) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo)
    (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : AutomorphyLifting.X.LiftM := by
  intro n
  obtain ⟨C, hC'⟩ := raise_level_harris_step hR hH hC hB hJ hTG hAt hUp hLo hK hFl hIm n
  refine ⟨C + 2 * n, ?_⟩
  intro l _ K _ ι π r R h lC n1 fK idx cπ ra att lf hl
  have lp : l.Prime := Fact.out
  have n0 : 0 < n := by omega
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨s, os, ls, spr⟩ := spread (hWt l n K R h n0 fK.1 lf.rep
    ((TensorProductLifting.irr_gen lf.big.1).mono inf_le_left) lf.pol fun P m z => (hl P m z).2.1)
  have s0 := os.pos
  obtain ⟨t, ht⟩ := id os
  have ha : 2 * (-((n : ℤ) - 1) * t) = ((n : ℤ) - 1) * (1 - s) := by
    rw [ht]
    push_cast
    ring
  generalize -((n : ℤ) - 1) * t = a at ha
  obtain ⟨X, fX, gX, tX, hX⟩ := exists_field_preserving_bigImage hIm fK lf.rep ⟨lf.big, idx⟩
  obtain ⟨K₁, t1, -, dj, bf1, -⟩ := (hB l (n * n * s) K lp).2.2 X fK fX gX
  have kp1 := hX K₁ (le_of_fieldTower₃ t1) dj
  obtain ⟨B₀, hB₀⟩ := (hLo n K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨B₁, hB₁⟩ := lf.ae
  obtain ⟨N₁, f1, hN₁⟩ := hIw n K π n0 fK uπ
  obtain ⟨B, hBdef⟩ : ∃ B, insert l (B₀ ∪ B₁) = B := ⟨_, rfl⟩
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B₁ P := fun o => off_of (hBdef ▸ o)
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  obtain ⟨Nq, fq, -, kq⟩ := DworkFamily.ClearedFamilyPolarisation.exists_field_inertia_unipotent_uniform hQ hFl fdK lf.rep (Z := U) (B := B) fun P h => h
  obtain ⟨N, fN, nN, KN, XN, hCr⟩ := cris_ex (n := n) (l := l) hFl fdK
    (fd_sup (fd_sup f1 (fd_cyc (pow_pos lp.pos n))) (fd_sup (fd_sup fX fq) (fd_cyc lp.pos))) lf.rep
    fun P m h => (hl P m h).1
  have tw : ∀ {k M : Fld}, Fd k → K ≤ k → HasBigImageAndCyclotomicIndex l n k R → FiniteDimensional ℚ M → ∃ k', FieldTower₃ k k' ∧ Fd k' ∧
      HasBigImageAndCyclotomicIndex l n k' R ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl k' P ∧ loc k' P ≤ Gal M := fun f le k fM => by
    obtain ⟨k', a, b, c, -, d⟩ := tow hFl hIm f (lf.rep.mono (Gal_anti le)) k fM (S := ∅)
      (Z := {P | P.IsMaximal ∧ ¬ Off B P}) (B := B) (fun _ z => z.elim) (fun _ z => z) (fun _ z => z.elim)
      (fun P z g _ => ⟨max_smul z.1 g, by rw [off_smul]; exact z.2⟩) fun _ _ z => z
    exact ⟨k', a, b, c, fun P m o => d P ⟨m, o⟩⟩
  obtain ⟨K₂, t2, f2, kp2, tb⟩ := tw bf1.fd (le_of_fieldTower₃ t1) kp1 fN
  have big2 := kp2.1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := mt1.nf f2
  have irr2 : Irr (Gal K₂) (red r) :=
    (Irr.mono big2.1 inf_le_left).iso (lf.iso.mono (Gal_anti (le_of_fieldTower₃ t12)))
  have A₁ := (hAt l n K ι π (hf n) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf n) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp n K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨n1, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l (n * n * s) K₂ := (hB l _ K₁ lp).1 K₂ bf1 t2
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  have nn : n ≤ n * n := Nat.le_mul_of_pos_right n n0
  have nns : n * n ≤ n * n * s := Nat.le_mul_of_pos_right _ s0
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l n K₂ ι π₂ r U (wc n s a K₂) rg
    ((hB l _ K₂ lp).2.1 n (nn.trans nns) bf2) (progressionWeight_admissible s0 ha) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1
        (((tb P h.1 h.2.1).2).trans (Gal_anti ((le_sup_left.trans le_sup_left).trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti ((le_sup_right.trans le_sup_left).trans XN))⟩)
    (fun P m h => by
      have := m
      exact (hCr P m h).2.trans (qq_le_of_local_galois_fixes (tb P m (lB P h)).2))
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK n K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', kp3, tb3⟩ := tw f2 (le_of_fieldTower₃ t12) kp2 f3
  have big3 := kp3.1
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : NumberField K₃ := mt1.nf f3'
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red R) (red r₃) :=
    (lf.iso.mono (Gal_anti le13)).trans (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l n K₂ ι π₃ (hf n) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf n) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp n K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l (n * n * s) K₃ := (hB l _ K₂ lp).1 K₃ bf2 t3
  have lN : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc K₃ P ≤ Gal N := fun P m o =>
    (loc_mono le23).trans (tb P m o).2
  have Lw := BreuilKisin.deformationRing_hypotheses_holds.L
  obtain ⟨M, _, A, t4, irrM, cA, raA, iA, attA⟩ := hC' l s K₃ ι h π₄ r₃ R U (by omega) kp3
    ⟨fun d => by have := Nat.le_of_dvd (by omega) d; omega, os, ls, (hB l _ K₃ lp).2.1 _ nns bf3,
      (hB l _ K₃ lp).2.1 _ (Nat.mul_le_mul_right s nn) bf3,
      ⟨n1, f3', up4.2.1 c3, regularAlgebraic_baseChange_of_tower hUp f2 t3 c3.1 u4 bc4 ⟨_, w3⟩, fun P m => .inr (sph4 P m)⟩,
      (up4.2.2.2.2.2.1 s).1 ((Wt_wc_iff_AP s0 ha).1 w3), at4, fun P m _ => sph4 P m, mt1.isSplitPlaceSetAwayFromEll_of_le f2 f3' le23 dv,
      ⟨lf.rep.mono (Gal_anti le13), DworkFamily.BrauerDescentCMFields.pol_mono fK f3' le13 lf.pol, isoR, fun P m hU hl g hg =>
        hB₁ P m (oB (by
          by_contra o
          exact hU ⟨m, o, hl⟩)).2 g ⟨hg.1, Gal_anti le13 hg.2⟩⟩, big3,
      fun P m z => by
        have r3 : IsRep (loc K₃ P) R := lf.rep.mono (loc_le.trans (Gal_anti le13))
        exact ⟨(Lw.res n l N K₃ P R R ⟨fN, m, z⟩ ⟨f3'.1.fd, m, z⟩ (fun x hx => ⟨hx.1, lN P m (lB P z) hx⟩)
          (lf.rep.mono (loc_le.trans (Gal_anti KN))) r3 (.refl _ _)).1 (hCr P m z).1,
          (Lw.res n l K K₃ P R R ⟨fdK, m, z⟩ ⟨f3'.1.fd, m, z⟩ (loc_mono le13)
            (lf.rep.mono loc_le) r3 (.refl _ _)).2 _ (hl P m z).2.1, (hl P m z).2.2⟩, spr⟩ sph4
    (fun P z => (lN P z.1 z.2.1).trans (Gal_anti ((le_sup_right.trans le_sup_right).trans XN)))
    (fun P z g hg => by
      obtain ⟨Y₀, hY₀⟩ := isoR
      rw [hY₀ g hg.2, tX g (Gal_anti ((le_sup_left.trans (le_sup_left.trans le_sup_right)).trans XN)
        (lN P z.1 z.2.1 hg))]
      simp)
    (fun P z x hx => kq P z x ⟨⟨hx.1, Gal_anti le13 hx.2⟩,
      Gal_anti ((le_sup_right.trans (le_sup_left.trans le_sup_right)).trans XN)
        (lN P z.1 z.2.1 ⟨Ine_le_Dec P hx.1, hx.2⟩)⟩)
  have t14 : FieldTower₃ K M := t13.trans t4
  obtain ⟨π', cs, ra', bc', at', -⟩ := hD l n K M ι A R n1 fK t14 cA raA
    lf.rep ⟨B₁, hB₁⟩ lf.pol (TensorProductLifting.irr_gen irrM) attA
  exact ⟨π', cs, ra', fun φ => ((hUp n K M π' A fK t14 cs.1 cA.1 bc').2.2.1 φ).symm.trans (iA φ), at'⟩
end AutomorphyLifting.X
end
end
