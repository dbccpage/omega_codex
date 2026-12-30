import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.TwistedProductTrace
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors HE
private theorem frob (p m : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (h : Function.Bijective fun x : R => x ^ p) :
    ∃ σ : R ≃+* R, ∀ i x, ((σ : R →+* R) ^ i) x = x ^ p ^ (m * i) := by
  have : PerfectRing R p := ⟨h⟩
  refine ⟨iterateFrobeniusEquiv R p m, fun i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    intro x
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, mul_add, mul_one, pow_add, pow_mul x]
    exact iterateFrobeniusEquiv_def ..
private theorem top_of {K : Type} [Field K] (s : ValuationSubring (Cl K)) (h : below s = ⊤) (x : Cl K) : x ∈ s := by
  have hK : ∀ a : K, algebraMap K (Cl K) a ∈ s := fun a => by
    have : a ∈ below s := by rw [h]; trivial
    exact this
  let _ : Algebra K s := ((algebraMap K (Cl K)).codRestrict s hK).toAlgebra
  have : IsScalarTower K s (Cl K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((Algebra.IsIntegral.isIntegral (R := K) x).tower_top (A := s))
  exact y.2
variable {K : Type} [Field K] (C : CoordinateChart K) [Fact C.p.Prime]
omit [Fact C.p.Prime] in
private theorem regularFixedFunctions_le_univ_diff_top (S : ValuationSubringSet K) (e : ℕ) : RegularFixedFunctions C S e ≤ RegularFixedFunctions C (Set.univ \ {⊤}) e :=
  inf_le_inf (le_iInf₂ fun s hs x _ => top_of s (by simpa using hs) x) le_rfl
omit [Fact C.p.Prime] in
private theorem regularFixedFunctions_mono {S S' : ValuationSubringSet K} (h : S ⊆ S') (e : ℕ) : RegularFixedFunctions C S e ≤ RegularFixedFunctions C S' e :=
  inf_le_inf (biInf_mono fun _ hs h' => hs (h h')) le_rfl
private theorem bijective_pow_char_frobeniusFixedConstants [CharP (Cl K) C.p] (e : ℕ) : Function.Bijective fun x : FrobeniusFixedConstants₂ C e => x ^ C.p := by
  have hi := (PerfectRing.bijective_frobenius (R := Cl K) (p := C.p))
  refine ⟨fun x y h => Subtype.ext (hi.1 (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨y, hy⟩ := hi.2 x
  have hx : (x : Cl K) ∈ (iterateFrobenius (Cl K) C.p (C.f * e)).eqLocus (RingHom.id _) := Subring.closure_le.2 (fun z hz => hz) x.2
  have hx' : (x : Cl K) ^ C.p ^ (C.f * e) = x := hx
  refine ⟨⟨y, Subring.subset_closure (hi.1 ?_)⟩, Subtype.ext hy⟩
  have hy' : y ^ C.p = x := hy
  show (y ^ _) ^ C.p = y ^ C.p
  rw [pow_right_comm, hy', hx']
private theorem sub1 {Ω : Type} [Field Ω] {A B : Subring Ω} (h : A ≤ B) (T : Finset B) (hT : ∀ x ∈ T.image Subtype.val, x ∈ A ∧ x⁻¹ ∈ A) :
    ∀ a ∈ T, ∃ y, Subring.inclusion h y = a ∧ (a ≠ 0 → IsUnit y) := fun a ha => by
  obtain ⟨m1, m2⟩ := hT a (Finset.mem_image_of_mem _ ha)
  exact ⟨⟨a, m1⟩, rfl, fun h0 => IsUnit.of_mul_eq_one ⟨_, m2⟩ (Subtype.ext (mul_inv_cancel₀ fun h => h0 (Subtype.ext h)))⟩
private theorem sub2 {Ω : Type} [Field Ω] {A B D : Subring Ω} (h : A ≤ B) (h' : B ≤ D) (h'' : A ≤ D) :
    (Subring.inclusion h').comp (Subring.inclusion h) = Subring.inclusion h'' := rfl
omit [Fact C.p.Prime] in
private theorem val_res {S S' : ValuationSubringSet K} {e : ℕ} (h : RegularFixedFunctions C S e ≤ RegularFixedFunctions C S' e) {z : ClosureCoordinateTuple C} {b : ℕ} {f : RegularFixedFunctions C S' e →+* Cl K} (hf : Val C S' e z b f) :
    Val C S e z b (f.comp (Subring.inclusion h)) := by
  obtain ⟨s, g1, g2⟩ := hf
  refine ⟨s, g1, fun x => ?_⟩
  have := g2 (Subring.inclusion h x)
  rw [Subring.coe_inclusion] at this
  rw [RingHom.comp_apply]
  exact this
theorem d3_holds : D1 → PerfectRingExhaustion → SymmetricFunctionAlgebra.Slope → Blk → D3 := by
  intro h1 hA hS hB ka K _ _ _ C _ S e hOk he E em Φ g b hEm hΦ hT
  obtain ⟨_, hL, hbij, hex, -⟩ := hA ka K C S e hOk he
  choose σ hσ using fun S' : ValuationSubringSet K => frob C.p (C.f * e) (RegularFixedFunctions C S' e) (hbij S')
  have hσ1 : ∀ S' x, σ S' x = x ^ C.p ^ (C.f * e) := fun S' x => by simpa using hσ S' 1 x
  obtain ⟨k, hk, T, H⟩ := pow_dvd_twistedNormTrace_sub_sum_slopes hS hB E hL (σ _) (Subring.inclusion (regularFixedFunctions_le_univ_diff_top C S e)) (dg E h1 hEm.1 _ (hbij _))
    (fun k hk => dg _ h1 (eis_expand E hEm.1 hk) _ (hbij _)) Φ hΦ (E.natDegree * (b * e))
  have hE' := eis_expand E hEm.1 hk
  obtain ⟨S', hSS, hfin, hT'⟩ := hex (T.image Subtype.val) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.2)
  obtain ⟨N, d, s, W, hW⟩ := H _ (Subring.inclusion (regularFixedFunctions_mono C hSS e)) (Subring.inclusion (regularFixedFunctions_le_univ_diff_top C S' e)) (σ S') (Subring.inclusion_injective _) (sub2 _ _ _)
    (fun x => by rw [hσ1, hσ1, map_pow]) (dg _ h1 hE' _ (hbij _)) (sub1 _ T hT')
  obtain ⟨em', n1, n2⟩ := em_up E em hEm.2 hk
  refine ⟨S', _, em', N, d, s, W, hSS, hfin, ⟨hE', n1⟩, fun n hn hen z hz t ht => ?_⟩
  have hyp231 : IsAdmissibleCurveCoordinates C ka S' := ⟨hOk.1, hOk.2.1, hOk.2.2.1, hOk.2.2.2.1, hfin, fun V hV => hOk.2.2.2.2.2.1 V fun h => hV (hSS h), hOk.2.2.2.2.2.2⟩
  obtain ⟨v1, v2⟩ := (hA ka K C S' e hyp231 he).2.2.2.2 n hn hen z hz
  obtain ⟨f, hf, -⟩ := v1 0
  have hv : ∀ i, Val C S' e z (e * i) (f.comp ((σ S' : _ →+* _) ^ i)) := fun i => by
    obtain ⟨f', hf', -⟩ := v1 (e * i)
    convert hf'
    ext1 x
    rw [(v2 _ f f' hf hf' x).1, RingHom.comp_apply, hσ, map_pow, mul_assoc]
  obtain ⟨m, rfl⟩ := hen
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_left hn
  have hdiv : e * m / e = m := Nat.mul_div_cancel_left m he
  have gC := dg _ h1 hE' (Cl K) PerfectRing.bijective_frobenius
  have gQ := dg _ h1 hE' (FrobeniusFixedConstants₂ C e) (bijective_pow_char_frobeniusFixedConstants C e)
  obtain ⟨t₀, e0, hc⟩ := hT _ hn ⟨m, rfl⟩ z ⟨hz.1.imp fun s h => ⟨h.1, fun h' => h.2 (hSS h')⟩, hz.2⟩
  obtain ⟨H₁, hH₁⟩ := hW m hm
  rw [hdiv, ← e0, ← n2]
  refine twistedProductTrace_fin E k hk (Subring.inclusion (regularFixedFunctions_mono C hSS e)) (σ S') f (FrobeniusFixedConstants₂ C e).subtype (FrobeniusFixedConstants₂ C e).subtype_injective gC gQ Φ N d s W b e m H₁ ?_ hH₁ t₀ t
    (fun c => ?_) (fun j c => ?_) em' n1
  · ext1 y
    rw [RingHom.comp_apply, hσ, map_pow, mul_assoc]; exact (v2 0 f f hf hf y).2
  · obtain ⟨H₀, hH₀⟩ := hc c
    refine ⟨H₀, fun h hh => ?_⟩
    have := hH₀ h hh _ _ (fun i => ⟨_, val_res C (regularFixedFunctions_mono C hSS e) (hv i), ovr_mp E _⟩) (ovr_mp E _)
    rw [hdiv] at this
    unfold TwistedProductTrace
    exact this
  · have := ht j c _ _ (fun i => ⟨_, hv i, ovr_mp _ _⟩) (ovr_mp _ _)
    rw [hdiv] at this
    unfold TwistedProductTrace
    exact this
end PadicSections.G.FunctionFieldLanglands.DworkTheory
