import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.NoQuotientOfOrderP
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.Fields
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.RootNorm
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.TameInertiaMoves
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.TameInertiaFixed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem step (L : PField p) (x : PadicHodge.Fl p) (hL : Plain L)
    (hW : ∃ s ∈ L.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s x = x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1)
    (hx : ∃ π ∈ L, ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (a : PadicAlgCl p) (ha : a ∈ L) (ha1 : ‖a‖ ≤ 1) (N₀ : ℕ) :
    ∃ L' : PField p, IsGaloisTower₂ L L' ∧ Plain L' ∧
      (∃ s ∈ L'.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s x = x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1) ∧
      ∃ N ≥ N₀, ∃ w ∈ L', w ^ p ^ N = (p : PadicAlgCl p) * w + a := by
  classical
  have := hL.fd
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℚ_[p] L := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = max N₀ (max 2 (d + 1)) := ⟨_, rfl⟩
  have hN₀ : N₀ ≤ N := hNdef ▸ le_max_left _ _
  have hN2 : 2 ≤ N := hNdef ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hNd : d + 1 ≤ N := hNdef ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hpp : 1 < p := (Fact.out : p.Prime).one_lt
  have hQ : 1 ≤ p ^ N := Nat.one_le_pow _ _ (by omega)
  have hNQ : N < p ^ N := Nat.lt_pow_self hpp
  have hnum : ∀ Q : ℕ, N < Q → d < Q - 1 := by intro Q h; omega
  have hdm : d < p ^ N - 1 := hnum _ hNQ
  have hm : ¬ p ∣ p ^ N - 1 := by
    intro hdv
    have h1 : p ∣ p ^ N := dvd_pow_self p (by omega)
    have h2 : p ∣ p ^ N - (p ^ N - 1) := Nat.dvd_sub h1 hdv
    rw [Nat.sub_sub_self hQ] at h2
    exact hpp.ne' (Nat.dvd_one.1 h2)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (lt_of_le_of_lt (Nat.zero_le d) hdm)
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by intro e; rw [e] at hdm; omega : p ^ N - 1 ≠ 0)] at hc
    exact hp0 hc.symm
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
  let f : (PadicAlgCl p)[X] := X ^ p ^ N - C (p : PadicAlgCl p) * X - C a
  have hQ1 : p ^ N ≠ 1 := by
    intro e; rw [e] at hNQ; omega
  have hQ0 : p ^ N ≠ 0 := (pow_pos (by omega : 0 < p) N).ne'
  have hcoeff : f.coeff (p ^ N) = 1 := by
    simp [f, coeff_X, coeff_C, Ne.symm hQ1, (Fact.out : p.Prime).ne_zero]
  have hf0 : f ≠ 0 := by intro h; rw [h, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hdeg : f.degree ≠ 0 := by
    intro h
    have e := eq_C_of_degree_eq_zero h
    rw [e, coeff_C, if_neg hQ0] at hcoeff
    exact zero_ne_one hcoeff
  let R : Finset (PadicAlgCl p) := f.roots.toFinset
  have hmemR : ∀ w, w ∈ R ↔ w ^ p ^ N = (p : PadicAlgCl p) * w + a := by
    intro w
    simp only [R, Multiset.mem_toFinset, mem_roots hf0, IsRoot, f, eval_sub, eval_pow, eval_X, eval_mul,
      eval_C]
    rw [sub_sub, sub_eq_zero]
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ ∈ R := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root f hdeg
    exact ⟨w, Multiset.mem_toFinset.2 ((mem_roots hf0).2 hw)⟩
  have hperm : ∀ s ∈ L.fixingSubgroup, ∀ z ∈ R, s z ∈ R := by
    intro s hs z hz
    rw [hmemR] at hz ⊢
    have hsa : s a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs a ha
    rw [← map_pow, hz, map_add, map_mul, map_natCast, hsa]
  obtain ⟨L', hL'def⟩ : ∃ L' : PField p, L' = IntermediateField.adjoin ℚ_[p] ((L : Set (PadicAlgCl p)) ∪ (R : Set _)) :=
    ⟨_, rfl⟩
  have hLL' : L ≤ L' := fun y hy => hL'def ▸ IntermediateField.subset_adjoin _ _ (Or.inl hy)
  have hRL' : ∀ r ∈ R, r ∈ L' := fun r hr => hL'def ▸ IntermediateField.subset_adjoin _ _ (Or.inr hr)
  have hfd : FiniteDimensional ℚ_[p] L' := by
    have e : L' = L ⊔ IntermediateField.adjoin ℚ_[p] (R : Set (PadicAlgCl p)) := by
      rw [hL'def, IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (R : Set (PadicAlgCl p))) :=
      IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
    rw [e]; infer_instance
  have hstab : ∀ s ∈ L.fixingSubgroup, ∀ y ∈ L', s y ∈ L' := by
    intro s hs y hy
    have hmap : L'.map (s : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) ≤ L' := by
      rw [hL'def, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      change s z ∈ _
      rcases hz with hz | hz
      · rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hs z hz]
        exact IntermediateField.subset_adjoin _ _ (Or.inl hz)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr (hperm s hs z hz))
    exact hmap ((IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩)
  have hfixL' : ∀ s ∈ L.fixingSubgroup, (∀ r ∈ R, s r = r) → s ∈ L'.fixingSubgroup := by
    intro s hs hsR
    have hle : L' ≤ IntermediateField.fixedField (Subgroup.zpowers s) := by
      rw [hL'def, IntermediateField.adjoin_le_iff]
      intro z hz
      have hsz : s z = z := by
        rcases hz with hz | hz
        · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs z hz
        · exact hsR z hz
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro g hg
      have hst : s ∈ MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) z := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hsz
      have hg' : g ∈ MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) z := (Subgroup.zpowers_le.2 hst) hg
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hg'
      exact hg'
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hy) s (Subgroup.mem_zpowers s)
  have hrn : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ‖(r - r') / c‖ = 1 := by
    intro r hr r' hr' hne
    rw [norm_div, (rootNorm hN2 ha1 hc ((hmemR r).1 hr) ((hmemR r').1 hr')).2.1 hne, div_self hcn.ne']
  have hdiv : ∀ r ∈ R, ∀ r' ∈ R, ‖(r - r') / c‖ ≤ 1 := by
    intro r hr r' hr'
    by_cases hne : r = r'
    · rw [hne, sub_self, zero_div, norm_zero]; exact zero_le_one
    · exact (hrn r hr r' hr' hne).le
  have hgc : ∀ g : PadicAbsoluteGaloisGroup₂ p, ‖g c / c‖ = 1 := by
    intro g; rw [norm_div, PadicHodge.norm_gal, div_self hcn.ne']
  have hgp : ∀ g : PadicAbsoluteGaloisGroup₂ p, g (p : PadicAlgCl p) = p := fun g => map_natCast g p
  let u : PadicAlgCl p → Res p := fun r => red ((r - r₀) / c)
  let lam : PadicAbsoluteGaloisGroup₂ p → Res p := fun g => red (g c / c)
  let t : PadicAbsoluteGaloisGroup₂ p → Res p := fun g => red ((g r₀ - r₀) / c)
  have hRH : ∀ g ∈ InertiaStabilizer L x, ∀ r ∈ R, g • r ∈ R := by
    intro g hg r hr; rw [AlgEquiv.smul_def]; exact hperm g hg.1 r hr
  have hu : Set.InjOn u R := by
    intro r hr r' hr' h
    by_contra hne
    have h1 := (red_eq_iff (hdiv r hr r₀ hr₀) (hdiv r' hr' r₀ hr₀)).1 h
    have e : (r - r₀) / c - (r' - r₀) / c = (r - r') / c := by ring
    rw [e, hrn r hr r' hr' hne] at h1
    exact lt_irrefl _ h1
  have hrel : ∀ g ∈ InertiaStabilizer L x, ∀ r ∈ R, u (g • r) = lam g * u r + t g := by
    intro g hg r hr
    rw [AlgEquiv.smul_def]
    have hgc0 : g c ≠ 0 := by rw [Ne, map_eq_zero_iff g g.injective]; exact hc0
    have e : (g r - r₀) / c = g c / c * g ((r - r₀) / c) + (g r₀ - r₀) / c := by
      rw [map_div₀, map_sub]; field_simp; ring
    have hgr := hperm g hg.1 r hr
    have hgr₀ := hperm g hg.1 r₀ hr₀
    have hn1 : ‖g ((r - r₀) / c)‖ ≤ 1 := by rw [PadicHodge.norm_gal]; exact hdiv r hr r₀ hr₀
    have hn2 : ‖g c / c * g ((r - r₀) / c)‖ ≤ 1 := by
      rw [norm_mul, hgc, one_mul]; exact hn1
    show red ((g r - r₀) / c) = red (g c / c) * red ((r - r₀) / c) + red ((g r₀ - r₀) / c)
    rw [e, red_add hn2 (hdiv _ hgr₀ r₀ hr₀), red_mul (hgc g).le hn1, red_inertia hg.2.1 (hdiv r hr r₀ hr₀)]
  have hlam : ∀ g ∈ InertiaStabilizer L x, lam g ^ (p ^ N - 1) = 1 := by
    intro g _
    show red (g c / c) ^ (p ^ N - 1) = 1
    rw [← red_pow (hgc g).le, div_pow, ← map_pow, hc, hgp, div_self hp0, red_one]
  obtain ⟨s₀, hs₀L, hs₀d, hs₀x, hs₀e⟩ := hW
  obtain ⟨h₀, hh₀L, hh₀d, hh₀c⟩ := tameMove L (p ^ N - 1) (hd ▸ hdm) c hc
  obtain ⟨g₁, hg₁H, hg₁c⟩ := tameFix L hL.mu x hx N (by omega) c hc h₀ hh₀L hh₀d hh₀c
  have hl₁ : lam g₁ ≠ 1 := by
    show red (g₁ c / c) ≠ 1
    refine red_ne_one hm ?_ ?_
    · rw [div_pow, ← map_pow, hc, hgp, div_self hp0]
    · intro h; exact hg₁c ((div_eq_one_iff_eq hc0).1 h)
  have hχ : ∀ g ∈ InertiaStabilizer L x, ∀ h ∈ InertiaStabilizer L x, epsRes (g * h) = epsRes g + epsRes h :=
    fun g hg h hh => epsRes_mul (hL.mu g hg.1) (hL.mu h hh.1)
  have key : ∃ s ∈ InertiaStabilizer L x, (∀ r ∈ R, s r = r) ∧ epsRes s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := noOrderP (InertiaStabilizer L x) R hRH u hu lam t hrel (p ^ N - 1) (zmod_sq_nsmul hm) hlam g₁ hg₁H hl₁
      epsRes hχ (fun g hg hfix => hcon g hg fun r hr => by simpa [AlgEquiv.smul_def] using hfix r hr)
      s₀ ⟨hs₀L, hs₀d, hs₀x⟩
    exact hs₀e (epsRes_eq_zero.1 h0)
  obtain ⟨s, hsH, hsR, hse⟩ := key
  have hsL' := hfixL' s hsH.1 hsR
  have hse' : ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1 := fun h => hse (epsRes_eq_zero.2 h)
  exact ⟨L', tower_of_le_of_stable hLL' hstab, plain_up hL hLL' hfd ⟨s, hsL', hsH.2.1, hse'⟩,
    ⟨s, hsL', hsH.2.1, hsH.2.2, hse'⟩, N, hN₀, r₀, hRL' r₀ hr₀, (hmemR r₀).1 hr₀⟩

end ArtinAllFieldsProofs.CyclotomicCharacterModPSquared
