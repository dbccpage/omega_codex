import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
open AutomorphicRepComparison (Fin' Pre IsCapelliFinite Mod IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsAdelicSubquotientIso HasSubquotientSatakeParameter InIndI AtI hk)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
namespace InducedConstituentsAutomorphic
section alg
variable {S : Type} [AddCommGroup S] [Module ℂ S]

theorem cen_mem {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {M M' : Submodule ℂ S}
    (hG : GoursatData B E M M') {z : Module.End ℂ S} (hz : z ∈ B) (hc : ∀ b ∈ B, z * b = b * z)
    {x : S} (hx : x ∈ M') : z x ∈ M' := by
  obtain ⟨b, hb, hbx⟩ := hG.loc 2 ![x, z x]
  have h0 : b x = E x := by simpa using hbx 0
  have h1 : b (z x) = E (z x) := by simpa using hbx 1
  obtain ⟨-, h', -⟩ := hG.det z hz
  have hE : E (z x) ∈ M' := by simpa using h' x hx
  have hzb : z (b x) = b (z x) := by
    have := congrArg (fun f : Module.End ℂ S => f x) (hc b hb)
    simpa using this
  have e : z x = E (z x) := by rw [← h1, ← hzb, h0, hG.fix' x hx]
  rw [e]; exact hE

theorem hull_fin {B : Subalgebra ℂ (Module.End ℂ S)} {E : Module.End ℂ S} {M M' : Submodule ℂ S}
    (hG : GoursatData B E M M') {φ : S} (hφ : φ ∈ hull B M') : ∃ U : Submodule ℂ S, FiniteDimensional ℂ U ∧ φ ∈ U ∧
    ∀ z ∈ B, (∀ b ∈ B, z * b = b * z) → ∀ y ∈ U, z y ∈ U := by
  have := hG.fd'
  induction hφ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, x, hx, rfl⟩ := hy
    refine ⟨M'.map b, inferInstance, ⟨x, hx, rfl⟩, ?_⟩
    rintro z hz hc _ ⟨x', hx', rfl⟩
    refine ⟨z x', cen_mem hG hz hc hx', ?_⟩
    have := congrArg (fun f : Module.End ℂ S => f x') (hc b hb)
    simpa using this.symm
  | zero =>
    refine ⟨⊥, inferInstance, zero_mem _, fun z _ _ y hy => ?_⟩
    rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨U₁, f1, m1, s1⟩ := hx
    obtain ⟨U₂, f2, m2, s2⟩ := hy
    have := f1; have := f2
    refine ⟨U₁ ⊔ U₂, inferInstance, Submodule.add_mem_sup m1 m2, ?_⟩
    intro z hz hc w hw
    obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]; exact Submodule.add_mem_sup (s1 z hz hc a ha) (s2 z hz hc c hc')
  | smul c x _ hx =>
    obtain ⟨U, f, m, s⟩ := hx
    exact ⟨U, f, U.smul_mem c m, s⟩
end alg

section sub
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem atInfinitePlaces_imp₂ {P Q : ∀ (𝕜 : Type) [RCLike 𝕜], (RamanujanSelberg.GLFin n 𝕜 →* RamanujanSelberg.GK K n) → Prop}
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] j, P 𝕜 j → Q 𝕜 j) (hp : AtI P) : AtI Q := by
  unfold AtI at *
  exact ⟨fun w => h _ _ (hp.1 w), fun w => ⟨h _ _ (hp.2 w).1, h _ _ (hp.2 w).2⟩⟩

theorem map_comap_subtype_eq_of_le {V : Submodule ℂ (Fa K n)} (hV : V ≤ SmoothKFiniteSpan K n) :
    (V.comap (SmoothKFiniteSpan K n).subtype).map (SmoothKFiniteSpan K n).subtype = V :=
  Submodule.map_comap_eq_self (by rwa [Submodule.range_subtype])

theorem comap_map_subtype_eq (A : Submodule ℂ (SmoothKFiniteSpan K n)) :
    (A.map (SmoothKFiniteSpan K n).subtype).comap (SmoothKFiniteSpan K n).subtype = A :=
  Submodule.comap_map_eq_of_injective (fun a b h => Subtype.ext h) A

theorem map_subtype_le_submodule (A : Submodule ℂ (SmoothKFiniteSpan K n)) : A.map (SmoothKFiniteSpan K n).subtype ≤ SmoothKFiniteSpan K n := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem isIrreducibleSubquotient_comap (h5 : ∀ U : Submodule ℂ (SmoothKFiniteSpan K n), Invt (SmoothKFiniteActionAlgebra K n) U ↔ IsAdelicLieCompactSubmodule (U.map (SmoothKFiniteSpan K n).subtype))
    {V₀ V₁ : Submodule ℂ (Fa K n)} (hV : V₁ ≤ SmoothKFiniteSpan K n) (h : IsIrreducibleAdelicSubquotient V₀ V₁) :
    IsIrreducibleSubquotient₂ (SmoothKFiniteActionAlgebra K n) (V₀.comap (SmoothKFiniteSpan K n).subtype) (V₁.comap (SmoothKFiniteSpan K n).subtype) := by
  obtain ⟨s0, s1, lt, mx⟩ := h
  have hV0 : V₀ ≤ SmoothKFiniteSpan K n := lt.le.trans hV
  refine ⟨by rw [h5, map_comap_subtype_eq_of_le hV0]; exact s0, by rw [h5, map_comap_subtype_eq_of_le hV]; exact s1, ?_, ?_⟩
  · obtain ⟨f, hf1, hf0⟩ := SetLike.exists_of_lt lt
    refine lt_of_le_of_ne (Submodule.comap_mono lt.le) fun he => hf0 ?_
    have : (⟨f, hV hf1⟩ : SmoothKFiniteSpan K n) ∈ V₁.comap (SmoothKFiniteSpan K n).subtype := hf1
    rw [← he] at this; exact this
  · intro U hU h0 h1
    have key : U = (U.map (SmoothKFiniteSpan K n).subtype).comap (SmoothKFiniteSpan K n).subtype := (comap_map_subtype_eq U).symm
    rcases mx (U.map (SmoothKFiniteSpan K n).subtype) ((h5 U).1 hU)
      (by rw [← map_comap_subtype_eq_of_le hV0]; exact Submodule.map_mono h0)
      (by rw [← map_comap_subtype_eq_of_le hV]; exact Submodule.map_mono h1) with e | e
    · left; rw [key, e]
    · right; rw [key, e]

theorem irreducibleStable_map_of_isIrreducibleSubquotient (h5 : ∀ U : Submodule ℂ (SmoothKFiniteSpan K n), Invt (SmoothKFiniteActionAlgebra K n) U ↔ IsAdelicLieCompactSubmodule (U.map (SmoothKFiniteSpan K n).subtype))
    {A₀ A₁ : Submodule ℂ (SmoothKFiniteSpan K n)} (h : IsIrreducibleSubquotient₂ (SmoothKFiniteActionAlgebra K n) A₀ A₁) :
    IsIrreducibleAdelicSubquotient (A₀.map (SmoothKFiniteSpan K n).subtype) (A₁.map (SmoothKFiniteSpan K n).subtype) := by
  obtain ⟨s0, s1, lt, mx⟩ := h
  refine ⟨(h5 A₀).1 s0, (h5 A₁).1 s1, ?_, ?_⟩
  · refine lt_of_le_of_ne (Submodule.map_mono lt.le) fun e => lt.ne ?_
    rw [← comap_map_subtype_eq A₀, e, comap_map_subtype_eq]
  · intro U hU h0 h1
    have hm : (U.comap (SmoothKFiniteSpan K n).subtype).map (SmoothKFiniteSpan K n).subtype = U :=
      map_comap_subtype_eq_of_le (h1.trans (map_subtype_le_submodule A₁))
    have hi : Invt (SmoothKFiniteActionAlgebra K n) (U.comap (SmoothKFiniteSpan K n).subtype) := by rw [h5, hm]; exact hU
    rcases mx _ hi (by rw [← comap_map_subtype_eq A₀]; exact Submodule.comap_mono h0)
      (by rw [← comap_map_subtype_eq A₁]; exact Submodule.comap_mono h1) with e | e
    · left; rw [← hm, e]
    · right; rw [← hm, e]
end sub

section main
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ}

theorem main_zero (π : ∀ i, Cusp K (Fin (m i))) (h0 : ∑ i, m i = 0) (V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i)))
    (hirr : IsIrreducibleAdelicSubquotient V₀ V₁) (hind : ∀ f ∈ V₁, InIndI π f) : ∃ W V, IsRep W V ∧ IsAdelicSubquotientIso V₀ V₁ W V := by
  have : Subsingleton (G K (∑ i, m i)) := by rw [h0]; infer_instance
  refine ⟨V₀, V₁, ⟨hirr, fun φ hφ => ⟨⟨(hind φ hφ).1, fun γ g => by rw [Subsingleton.elim (rationalToAdelicGL₄ K _ γ * g) g],
    fun g => ⟨‖φ g‖, 0, fun h => by rw [Subsingleton.elim (g * (h, 1)) g]; simp⟩⟩, ⊤, inferInstance, trivial, ?_⟩⟩,
    LinearMap.id, ?_, ?_⟩
  · unfold AtI
    exact ⟨fun _ _ _ _ => trivial, fun _ => ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
  · rw [Submodule.map_id]; exact sup_eq_left.2 hirr.2.2.1.le
  · intro f hf
    refine ⟨Iff.rfl, ?_, fun k _ => by simp, fun h => by simp⟩
    unfold AtI
    simp

theorem main_pos (hB : Bas) (hS : SmS) (hT : ExistsKTypeSpace) (hC : CapelliInActionAlgebra) (hGo : GoursatLemma) (hW : WInd) (hP : Pack)
    (π : ∀ i, Cusp K (Fin (m i))) (hm : ∀ i, 0 < m i) (hpos : 0 < ∑ i, m i)
    (V₀ V₁ : Submodule ℂ (Fa K (∑ i, m i))) (hirr : IsIrreducibleAdelicSubquotient V₀ V₁) (hind : ∀ f ∈ V₁, InIndI π f) :
    ∃ W V, IsRep W V ∧ IsAdelicSubquotientIso V₀ V₁ W V := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS K (∑ i, m i)
  have hV1 : V₁ ≤ SmoothKFiniteSpan K (∑ i, m i) := fun f hf => (h1 f).2 (hind f hf).1
  obtain ⟨f, hf1, hf0⟩ := SetLike.exists_of_lt hirr.2.2.1
  have hfin := (hind f hf1).1
  obtain ⟨hcont, hfu⟩ := h2 f hfin.sm hfin.lev
  obtain ⟨T, hGT, hTf, hsph⟩ := (hT hB K _).1 f hcont (hfu.1 hfin)
  obtain ⟨U₀, hU₀o, hU₀f⟩ := hfin.lev
  obtain ⟨v, hv⟩ := (hT hB K _).2.2 f U₀ hU₀o hU₀f
  obtain ⟨E, M, M', hG, hEM, hhull⟩ := hP K r m π hm hpos T v hGT (hsph v hv)
  have hirrB := isIrreducibleSubquotient_comap h5 hV1 hirr
  have hinv1 := hirrB.2.1
  have hEMV : ∀ x ∈ V₁.comap (SmoothKFiniteSpan K (∑ i, m i)).subtype, E x ∈ M := by
    intro x hx
    obtain ⟨b, hb, hbx⟩ := hG.loc 1 ![x]
    have hbx' : b x = E x := by simpa using hbx 0
    have hEx : E x ∈ V₁.comap (SmoothKFiniteSpan K (∑ i, m i)).subtype := hbx' ▸ hinv1 b hb x hx
    exact (hEM (E x)).2.2 (hW K r m π hm _ (hind _ hEx)) (hEM x).1
  have hf' : ∃ f' ∈ V₁.comap (SmoothKFiniteSpan K (∑ i, m i)).subtype, f' ∉ V₀.comap (SmoothKFiniteSpan K (∑ i, m i)).subtype ∧ E f' = f' :=
    ⟨⟨f, hV1 hf1⟩, hf1, hf0, (hEM _).2.1 hTf⟩
  obtain ⟨A₀, A₁, T', hA, hAh, hAT, hAf⟩ := hGo _ (SmoothKFiniteActionAlgebra K _) E M M' _ _ hG hirrB hEMV hf'
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((SmoothKFiniteSpan K (∑ i, m i)).subtype ∘ₗ T')
  have hLf : ∀ x : SmoothKFiniteSpan K (∑ i, m i), L x.1 = (T' x).1 := fun x => LinearMap.congr_fun hL x
  refine ⟨A₀.map (SmoothKFiniteSpan K _).subtype, A₁.map (SmoothKFiniteSpan K _).subtype, ⟨irreducibleStable_map_of_isIrreducibleSubquotient h5 hA, ?_⟩, L, ?_, ?_⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    have hh := hAh hψ
    obtain ⟨hli, hmo⟩ := hhull ψ hh
    refine ⟨⟨(h1 ψ.1).1 ψ.2, hli, hmo⟩, ?_⟩
    obtain ⟨U, hUf, hψU, hUz⟩ := hull_fin hG hh
    have := hUf
    refine ⟨U.map (SmoothKFiniteSpan K _).subtype, inferInstance, ⟨ψ, hψU, rfl⟩, ?_⟩
    refine atInfinitePlaces_imp₂ (fun 𝕜 _ j hz u => ?_) (hC hS K _)
    obtain ⟨z, hz, hzc, hzb⟩ := hz u
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨z y, hUz z hz hzb y hy, hzc y⟩
  · have e1 : V₁.map L = ((V₁.comap (SmoothKFiniteSpan K _).subtype).map T').map (SmoothKFiniteSpan K _).subtype := by
      conv_lhs => rw [← map_comap_subtype_eq_of_le hV1]
      rw [← Submodule.map_comp, ← Submodule.map_comp, hL]
    rw [e1, ← Submodule.map_sup, hAT]
  · intro g hg
    have hgS := hV1 hg
    have hg' : (⟨g, hgS⟩ : SmoothKFiniteSpan K _) ∈ V₁.comap (SmoothKFiniteSpan K _).subtype := hg
    obtain ⟨hA0, hAb⟩ := hAf _ hg'
    have hmapW : ∀ x : SmoothKFiniteSpan K (∑ i, m i), x.1 ∈ A₀.map (SmoothKFiniteSpan K _).subtype ↔ x ∈ A₀ := fun x =>
      ⟨fun ⟨y, hy, e⟩ => (Subtype.ext e : y = x) ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    have hD : ∀ D ∈ Acts K (∑ i, m i), L (D g) - D (L g) ∈ A₀.map (SmoothKFiniteSpan K _).subtype := by
      intro D hDm
      obtain ⟨d, hd⟩ := h3 D hDm
      have hdA : d ∈ SmoothKFiniteActionAlgebra K _ := Algebra.subset_adjoin ⟨D, hDm, hd⟩
      have hx := (hmapW _).2 (hAb d hdA)
      have e : (T' (d ⟨g, hgS⟩) - d (T' ⟨g, hgS⟩)).1 = L (D g) - D (L g) := by
        simp only [Submodule.coe_sub, hd, ← hLf]
      rwa [e] at hx
    refine ⟨?_, ?_, fun k hk => hD _ (Or.inl ⟨k, hk, rfl⟩), fun h => hD _ (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    · rw [show L g = (T' ⟨g, hgS⟩).1 from hLf ⟨g, hgS⟩, hmapW]; exact hA0
    · unfold AtI
      exact ⟨fun w X => hD _ (Or.inr (Or.inr (Or.inl ⟨w, X, rfl⟩))),
        fun w => ⟨fun X => hD _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨w, X, rfl⟩)))),
          fun X => hD _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, X, rfl⟩))))⟩⟩
end main
end InducedConstituentsAutomorphic

theorem inducedConstituentsOfInputs_holds : InducedConstituentsOfInputs := by
  intro hB hS hT hC hGo hW hP K _ _ r m π hm V₀ V₁ hirr hind
  rcases Nat.eq_zero_or_pos (∑ i, m i) with h0 | hpos
  · exact InducedConstituentsAutomorphic.main_zero π h0 V₀ V₁ hirr hind
  · exact InducedConstituentsAutomorphic.main_pos hB hS hT hC hGo hW hP π hm hpos V₀ V₁ hirr hind

end IsobaricSumTheory
end
