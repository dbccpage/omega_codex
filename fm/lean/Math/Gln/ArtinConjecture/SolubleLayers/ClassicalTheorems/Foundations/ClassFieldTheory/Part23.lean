import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ClassFieldTheory.Part22
namespace ComplementsTheory
section
open NumberField Filter Polynomial
open AdelicSymplecticBasics (Pl LocalCompletion₂)
open AdelicConjugation (conjugatePlace₃)
open TotallyRealLocalGeneralLinear (GLv)
open TB9 WeilGroupLocal
open TC9 hiding Pl
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace LocalCyclicSolvable
namespace T
def LocFin : Prop := ∀ (k : Fld) [NumberField k] (P : Ideal AlgebraicIntegers₂) (n : ℕ), P.IsMaximal → ∃ N : Fld, FiniteDimensional ℚ N ∧
  ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n → IsHom (loc k P) f → InducedEmbeddings.IsFiniteLevelOn (loc k P) f → ∀ g ∈ loc k P ⊓ Gal N, f g = 1
end T
end LocalCyclicSolvable
end
end
section
open TB9 TC9
namespace LocalCyclicSolvable
namespace KummerFinitenessCyclicSolvable
def CycFin : Prop := ∀ (k : Fld) (P : Ideal AlgebraicIntegers₂) (l : ℕ), FiniteDimensional ℚ k → P.IsMaximal → l.Prime →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ U : Subgroup G, U ≤ loc k P →
    (∃ N' : Fld, FiniteDimensional ℚ N' ∧ loc k P ⊓ Gal N' ≤ U) → (∀ g ∈ loc k P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∃ s ∈ loc k P, s ^ l ∈ U ∧ ∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ⊓ Gal N ≤ U
def Solv : Prop := ∀ (k : Fld) (P : Ideal AlgebraicIntegers₂) (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), FiniteDimensional ℚ k →
  P.IsMaximal → IsHom (loc k P) f → InducedEmbeddings.IsFiniteLevelOn (loc k P) f → (∀ x : Δ, ∃ g ∈ loc k P, f g = x) → Nontrivial Δ →
  ∃ M : Subgroup Δ, M.Normal ∧ M.index.Prime
end KummerFinitenessCyclicSolvable
end LocalCyclicSolvable
end
section
open TB9 TC9
open scoped Classical
namespace LocalCyclicSolvable
namespace KummerFinitenessHom
theorem hom_one {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) : f 1 = 1 := by
  have := hf 1 (one_mem _) 1 (one_mem _)
  simpa using this.symm
theorem hom_inv {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) {g : G} (hg : g ∈ H) :
    f g⁻¹ = (f g)⁻¹ := by
  have := hf g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, hom_one hf] at this
  exact (eq_inv_of_mul_eq_one_left this.symm)
theorem hom_pow {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) {g : G} (hg : g ∈ H) (i : ℕ) :
    f (g ^ i) = f g ^ i := by
  induction i with
  | zero => simpa using hom_one hf
  | succ i ih => rw [pow_succ, hf _ (pow_mem hg i) _ hg, ih, pow_succ]
def pre {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) (M : Subgroup Δ) : Subgroup G where
  carrier := {g | g ∈ H ∧ f g ∈ M}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by rw [hf a ha.1 b hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [hom_one hf]; exact one_mem _⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [hom_inv hf ha.1]; exact inv_mem ha.2⟩
noncomputable def codRestrictOrOne {Δ : Type} [Group Δ] (f : G → Δ) (M : Subgroup Δ) (g : G) : M :=
  if h : f g ∈ M then ⟨f g, h⟩ else 1
theorem cut_hom {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (M : Subgroup Δ) :
    IsHom (pre H f hf M) (codRestrictOrOne f M) := by
  intro a ha b hb
  have hab := mul_mem ha hb
  apply Subtype.ext
  simp only [codRestrictOrOne, dif_pos ha.2, dif_pos hb.2, dif_pos hab.2, Subgroup.coe_mul]
  exact hf a ha.1 b hb.1
theorem cut_eq {Δ : Type} [Group Δ] {f : G → Δ} {M : Subgroup Δ} {g : G} (hg : f g ∈ M) :
    ((codRestrictOrOne f M g : M) : Δ) = f g := by simp [codRestrictOrOne, dif_pos hg]
theorem smooth_codRestrictOrOne {Δ : Type} [Group Δ] {H : Subgroup G} {f : G → Δ} (hf : IsHom H f) (M : Subgroup Δ)
    (hs : InducedEmbeddings.IsFiniteLevelOn H f) : InducedEmbeddings.IsFiniteLevelOn (pre H f hf M) (codRestrictOrOne f M) := by
  obtain ⟨N, hN, h⟩ := hs
  refine ⟨N, hN, fun g hg hN' => Subtype.ext ?_⟩
  rw [cut_eq hg.2, h g hg.1 hN']; rfl
end KummerFinitenessHom
end LocalCyclicSolvable
end
section
open TB9 TC9
namespace LocalCyclicSolvable
namespace KummerFinitenessOpenSubgroups
theorem open_loc (k N : Fld) (P : Ideal AlgebraicIntegers₂) [FiniteDimensional ℚ N] (hkN : k ≤ N)
    (hn : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) (U : Subgroup G) (h1 : loc k P ⊓ Gal N ≤ U)
    (h2 : U ≤ loc k P) : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ loc k' P = U := by
  have hN : (Gal N).Normal := ⟨fun n hn' g => hn g n hn'⟩
  set V : Subgroup G := U ⊔ Gal N with hV
  have hVo : IsOpen (V : Set G) := Subgroup.isOpen_mono le_sup_right (isOpen_Gal N)
  have hVc : IsClosed (V : Set G) := Subgroup.isClosed_of_isOpen V hVo
  refine ⟨IntermediateField.fixedField V, ?_, ?_⟩
  · have hle : IntermediateField.fixedField V ≤ N := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup N]
      exact IntermediateField.fixedField_antitone le_sup_right
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  · have hG : Gal (IntermediateField.fixedField V) = V :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨V, hVc⟩
    apply le_antisymm
    · intro x hx
      have hxV : x ∈ V := by rw [← hG]; exact (Subgroup.mem_inf.1 hx).2
      rw [← SetLike.mem_coe, hV, Subgroup.mul_normal] at hxV
      obtain ⟨u, hu, h, hh, rfl⟩ := hxV
      have hu' := Subgroup.mem_inf.1 (h2 hu)
      have hhD : h ∈ Dec P := by
        have := mul_mem (inv_mem hu'.1) (Subgroup.mem_inf.1 hx).1
        simpa using this
      have hhl : h ∈ loc k P ⊓ Gal N := ⟨⟨hhD, Gal_anti hkN hh⟩, hh⟩
      exact mul_mem hu (h1 hhl)
    · intro x hx
      exact ⟨(Subgroup.mem_inf.1 (h2 hx)).1, by rw [hG]; exact Subgroup.mem_sup_left hx⟩
theorem finite_subgroups_between_decomposition (k N : Fld) (P : Ideal AlgebraicIntegers₂) [FiniteDimensional ℚ N]
    (hn : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) :
    Finite {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P} := by
  have hN : (Gal N).Normal := ⟨fun n hn' g => hn g n hn'⟩
  have hfi : (Gal N).FiniteIndex := ⟨by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  haveI : Finite (G ⧸ Gal N) := Subgroup.finite_quotient_of_finiteIndex
  have key : ∀ U U' : {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P},
      (QuotientGroup.mk : G → G ⧸ Gal N) '' (U.1 : Set G) = (QuotientGroup.mk : G → G ⧸ Gal N) '' (U'.1 : Set G) →
      U.1 ≤ U'.1 := by
    intro U U' he x hx
    have hm : (QuotientGroup.mk x : G ⧸ Gal N) ∈ (QuotientGroup.mk : G → G ⧸ Gal N) '' (U'.1 : Set G) :=
      he ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hm
    have h1 : y⁻¹ * x ∈ Gal N := QuotientGroup.eq.1 hxy
    have h2 : y⁻¹ * x ∈ loc k P := mul_mem (inv_mem (U'.2.2 hy)) (U.2.2 hx)
    have := mul_mem hy (U'.2.1 (Subgroup.mem_inf.2 ⟨h2, h1⟩))
    simpa using this
  refine Finite.of_injective (fun U : {U : Subgroup G // loc k P ⊓ Gal N ≤ U ∧ U ≤ loc k P} =>
    (QuotientGroup.mk : G → G ⧸ Gal N) '' (U.1 : Set G)) ?_
  intro U U' he
  exact Subtype.ext (le_antisymm (key U U' he) (key U' U he.symm))
end KummerFinitenessOpenSubgroups
end LocalCyclicSolvable
end
section
namespace LocalCyclicSolvable
namespace KummerFinitenessPrimeIndex
theorem prime_index {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) [M.Normal] (hp : M.index.Prime) :
    ∃ t : Δ, t ^ M.index ∈ M ∧ ∀ x, ∃ i : ℕ, ∃ m ∈ M, x = t ^ i * m := by
  have hc : Nat.card (Δ ⧸ M) = M.index := rfl
  haveI : Fact (Nat.card (Δ ⧸ M)).Prime := ⟨hc ▸ hp⟩
  haveI : IsCyclic (Δ ⧸ M) := isCyclic_of_prime_card rfl
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := Δ ⧸ M)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨t, ?_, fun x => ?_⟩
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hc, pow_card_eq_one']
  · have h := hq (x : Δ ⧸ M)
    rw [← mem_powers_iff_mem_zpowers] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, (t ^ i)⁻¹ * x, ?_, by group⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    simp only at hi
    rw [hi, inv_mul_cancel]
theorem index_le {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) : M.index ≤ Nat.card Δ :=
  Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M)
theorem card_lt {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) (hp : M.index.Prime) :
    Nat.card M < Nat.card Δ := by
  have h := Subgroup.card_mul_index M
  have h1 : 0 < Nat.card M := Nat.card_pos
  have h2 := hp.two_le
  nlinarith
theorem card_lt_ne {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) (h : M ≠ ⊤) :
    Nat.card M < Nat.card Δ := by
  have e := Subgroup.card_mul_index M
  have h1 : 0 < Nat.card M := Nat.card_pos
  have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h2 : M.index ≠ 1 := fun h' => h (Subgroup.index_eq_one.1 h')
  have h3 : 2 ≤ M.index := by omega
  nlinarith
end KummerFinitenessPrimeIndex
end LocalCyclicSolvable
end
section
open TB9 TC9 LocalCyclicSolvable.KummerFinitenessHom LocalCyclicSolvable.KummerFinitenessOpenSubgroups LocalCyclicSolvable.KummerFinitenessPrimeIndex LocalCyclicSolvable.KummerFinitenessCyclicSolvable
namespace LocalCyclicSolvable
namespace KummerFinitenessInductionBase
def Claim (n : ℕ) : Prop := ∀ (k : Fld) (P : Ideal AlgebraicIntegers₂), FiniteDimensional ℚ k → P.IsMaximal →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n →
    IsHom (loc k P) f → InducedEmbeddings.IsFiniteLevelOn (loc k P) f → ∀ g ∈ loc k P ⊓ Gal N, f g = 1
theorem claim_zero : Claim 0 := by
  intro k P hk hP
  refine ⟨k, hk, fun Δ _ _ f hc _ _ g _ => ?_⟩
  have := (Nat.card_pos (α := Δ)).ne'
  omega
def img {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) : Subgroup Δ where
  carrier := f '' (H : Set G)
  mul_mem' := fun {a b} ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩ => ⟨x * y, mul_mem hx hy, by rw [hf x hx y hy, hxa, hyb]⟩
  one_mem' := ⟨1, one_mem _, hom_one hf⟩
  inv_mem' := fun {a} ⟨x, hx, hxa⟩ => ⟨x⁻¹, inv_mem hx, by rw [hom_inv hf hx, hxa]⟩
theorem pre_img {Δ : Type} [Group Δ] (H : Subgroup G) (f : G → Δ) (hf : IsHom H f) :
    pre H f hf (img H f hf) = H := by
  ext g; exact ⟨fun h => h.1, fun h => ⟨h, g, h, rfl⟩⟩
end KummerFinitenessInductionBase
end LocalCyclicSolvable
end
section
open TB9 TC9 LocalCyclicSolvable.KummerFinitenessHom LocalCyclicSolvable.KummerFinitenessOpenSubgroups LocalCyclicSolvable.KummerFinitenessPrimeIndex LocalCyclicSolvable.KummerFinitenessCyclicSolvable LocalCyclicSolvable.KummerFinitenessInductionBase
namespace LocalCyclicSolvable
namespace KummerFinitenessInductionStep
def CycP (k : Fld) (P : Ideal AlgebraicIntegers₂) (l : ℕ) (N : Fld) : Prop := ∀ U : Subgroup G, U ≤ loc k P →
    (∃ N' : Fld, FiniteDimensional ℚ N' ∧ loc k P ⊓ Gal N' ≤ U) → (∀ g ∈ loc k P, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∃ s ∈ loc k P, s ^ l ∈ U ∧ ∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ⊓ Gal N ≤ U
theorem step_sub {Δ : Type} [Group Δ] [Finite Δ] {k N : Fld} {P : Ideal AlgebraicIntegers₂} {f : G → Δ}
    (hf : IsHom (loc k P) f) (hsm : InducedEmbeddings.IsFiniteLevelOn (loc k P) f) (hsu : ∀ x : Δ, ∃ g ∈ loc k P, f g = x)
    (M : Subgroup Δ) [M.Normal] (hp : M.index.Prime) (hN : CycP k P M.index N) :
    loc k P ⊓ Gal N ≤ pre (loc k P) f hf M := by
  obtain ⟨t, ht, htx⟩ := prime_index M hp
  obtain ⟨s, hs, rfl⟩ := hsu t
  apply hN
  · exact fun g hg => hg.1
  · obtain ⟨N', hN', h'⟩ := hsm
    refine ⟨N', hN', fun g hg => ⟨(Subgroup.mem_inf.1 hg).1, ?_⟩⟩
    rw [h' g (Subgroup.mem_inf.1 hg).1 (Subgroup.mem_inf.1 hg).2]; exact one_mem M
  · intro g hg u hu
    refine ⟨mul_mem (mul_mem hg hu.1) (inv_mem hg), ?_⟩
    rw [hf _ (mul_mem hg hu.1) _ (inv_mem hg), hf _ hg _ hu.1, hom_inv hf hg]
    exact Subgroup.Normal.conj_mem inferInstance _ hu.2 _
  · refine ⟨s, hs, ⟨pow_mem hs _, by rw [hom_pow hf hs]; exact ht⟩, fun g hg => ?_⟩
    obtain ⟨i, m, hm, he⟩ := htx (f g)
    have hsi : (s ^ i)⁻¹ ∈ loc k P := inv_mem (pow_mem hs i)
    refine ⟨i, (s ^ i)⁻¹ * g, ⟨mul_mem hsi hg, ?_⟩, by group⟩
    rw [hf _ hsi _ hg, hom_inv hf (pow_mem hs i), hom_pow hf hs, he, inv_mul_cancel_left]
    exact hm
theorem claim_succ (hc : CycFin) (hs : Solv) (n : ℕ) (ih : Claim n) : Claim (n + 1) := by
  intro k P hk hP
  have hcf : ∀ l : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ (l.Prime → CycP k P l N) := by
    intro l
    by_cases hl : l.Prime
    · obtain ⟨N, h1, h2⟩ := hc k P l hk hP hl
      exact ⟨N, h1, fun _ => h2⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hl⟩
  choose Nl hNl hPl using hcf
  haveI : ∀ l, FiniteDimensional ℚ (Nl l) := hNl
  set N₁ : Fld := ⨆ l ∈ Finset.range (n + 2), Nl l with hN₁
  haveI : FiniteDimensional ℚ N₁ := IntermediateField.finiteDimensional_iSup_of_finset
  obtain ⟨N₂, hN₂, hle, hn⟩ := exists_normal (k ⊔ N₁)
  haveI := hN₂
  haveI hfin := finite_subgroups_between_decomposition k N₂ P hn
  have hS : ∀ U : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P}, ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ (Δ : Type) [Group Δ] [Finite Δ] (f : G → Δ), Nat.card Δ ≤ n →
        IsHom U.1 f → InducedEmbeddings.IsFiniteLevelOn U.1 f → ∀ g ∈ U.1 ⊓ Gal N, f g = 1 := by
    intro U
    obtain ⟨k', hk', he⟩ := open_loc k N₂ P (le_sup_left.trans hle) hn U.1 U.2.1 U.2.2
    obtain ⟨N, h1, h2⟩ := ih k' P hk' hP
    rw [he] at h2
    exact ⟨N, h1, h2⟩
  choose NU hNU hPU using hS
  haveI : ∀ U, FiniteDimensional ℚ (NU U) := hNU
  refine ⟨N₂ ⊔ ⨆ U, NU U, inferInstance, fun Δ _ _ f hcard hf hsm g hg => ?_⟩
  have hg1 := Subgroup.mem_inf.1 hg
  have hg2 : g ∈ Gal N₂ := Gal_anti le_sup_left hg1.2
  have hgU : ∀ U, g ∈ Gal (NU U) := fun U => Gal_anti ((le_iSup NU U).trans le_sup_right) hg1.2
  by_cases hsur : img (loc k P) f hf = ⊤
  · have hsu : ∀ x : Δ, ∃ g ∈ loc k P, f g = x := fun x => by
      have : x ∈ img (loc k P) f hf := hsur ▸ Subgroup.mem_top x
      exact this
    by_cases hnt : Nontrivial Δ
    · obtain ⟨M, hMn, hMp⟩ := hs k P Δ f hk hP hf hsm hsu hnt
      have hl : M.index ∈ Finset.range (n + 2) := Finset.mem_range.2 (by have := index_le M; omega)
      have hNM : loc k P ⊓ Gal N₂ ≤ pre (loc k P) f hf M := fun x hx =>
        step_sub hf hsm hsu M hMp (hPl _ hMp) (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1,
          Gal_anti ((le_iSup₂ (f := fun l (_ : l ∈ Finset.range (n + 2)) => Nl l) _ hl).trans
            (le_sup_right.trans hle)) (Subgroup.mem_inf.1 hx).2⟩)
      let U1 : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P} := ⟨_, hNM, fun x hx => hx.1⟩
      have hgM : g ∈ pre (loc k P) f hf M := hNM (Subgroup.mem_inf.2 ⟨hg1.1, hg2⟩)
      have := hPU U1 M (codRestrictOrOne f M) (by have := card_lt M hMp; omega) (cut_hom hf M) (smooth_codRestrictOrOne hf M hsm) g
        (Subgroup.mem_inf.2 ⟨hgM, hgU U1⟩)
      rw [← cut_eq hgM.2, this]; rfl
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  · let U0 : {U : Subgroup G // loc k P ⊓ Gal N₂ ≤ U ∧ U ≤ loc k P} := ⟨loc k P, inf_le_left, le_rfl⟩
    have hR := pre_img (loc k P) f hf
    have hh := cut_hom hf (img (loc k P) f hf)
    have hm := smooth_codRestrictOrOne hf (img (loc k P) f hf) hsm
    rw [hR] at hh hm
    have hgR : f g ∈ img (loc k P) f hf := ⟨g, hg1.1, rfl⟩
    have := hPU U0 _ (codRestrictOrOne f (img (loc k P) f hf)) (by have := card_lt_ne _ hsur; omega) hh hm g
      (Subgroup.mem_inf.2 ⟨hg1.1, hgU U0⟩)
    rw [← cut_eq hgR, this]; rfl
end KummerFinitenessInductionStep
end LocalCyclicSolvable
end
section
namespace LocalCyclicSolvable
namespace KummerFinitenessCyclicGenerator
theorem cyc_gen {Γ : Type} [Group Γ] {H U : Subgroup Γ} (hn : ∀ g ∈ H, ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    {l : ℕ} (hl : l.Prime) {s s' : Γ} (hs : s ∈ H) (hsl : s ^ l ∈ U)
    (hgen : ∀ g ∈ H, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) (hs' : s' ∈ H) (hs'U : s' ∉ U) :
    s' ^ l ∈ U ∧ ∀ g ∈ H, ∃ i : ℕ, ∃ u ∈ U, g = s' ^ i * u := by
  haveI hV : (U.subgroupOf H).Normal := ⟨fun n hn' g => by
    rw [Subgroup.mem_subgroupOf] at hn' ⊢; simpa using hn g g.2 n hn'⟩
  have hπ : ∀ x : H, (QuotientGroup.mk x : H ⧸ U.subgroupOf H) = 1 ↔ (x : Γ) ∈ U := fun x => by
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  set q : H ⧸ U.subgroupOf H := QuotientGroup.mk (⟨s, hs⟩ : H) with hqd
  set q' : H ⧸ U.subgroupOf H := QuotientGroup.mk (⟨s', hs'⟩ : H) with hq'd
  have hall : ∀ g (hg : g ∈ H), ∃ i : ℕ, (QuotientGroup.mk (⟨g, hg⟩ : H) : H ⧸ U.subgroupOf H) = q ^ i := by
    intro g hg
    obtain ⟨i, u, hu, rfl⟩ := hgen g hg
    refine ⟨i, ?_⟩
    have hu' : u ∈ H := by
      have := mul_mem (inv_mem (pow_mem hs i)) hg
      simpa using this
    have e : (⟨s ^ i * u, hg⟩ : H) = ⟨s, hs⟩ ^ i * ⟨u, hu'⟩ := Subtype.ext (by simp)
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_pow, (hπ ⟨u, hu'⟩).2 hu, mul_one]
  have hql : q ^ l = 1 := by
    rw [hqd, ← QuotientGroup.mk_pow]; exact (hπ _).2 (by simpa using hsl)
  have hq'1 : q' ≠ 1 := fun h => hs'U ((hπ _).1 h)
  obtain ⟨j, hj⟩ := hall s' hs'
  rw [← hq'd] at hj
  have hoq : orderOf q = l := by
    rcases hl.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hql) with h | h
    · exact absurd (by rw [hj, orderOf_eq_one_iff.1 h, one_pow]) hq'1
    · exact h
  have hcop : Nat.Coprime j l := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
    rintro ⟨c, hc⟩
    apply hq'1
    rw [hj, hc, pow_mul, hql, one_pow]
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hl.one_lt
  have hqq : q' ^ m = q := by rw [hj, ← pow_mul, ← pow_mod_orderOf, hoq, hm, pow_one]
  refine ⟨?_, fun g hg => ?_⟩
  · have h1 : q' ^ l = 1 := by rw [hj, ← pow_mul, mul_comm, pow_mul, hql, one_pow]
    rw [hq'd, ← QuotientGroup.mk_pow] at h1
    simpa using (hπ _).1 h1
  · obtain ⟨i, hi⟩ := hall g hg
    have hm' : (s' ^ (m * i))⁻¹ * g ∈ H := mul_mem (inv_mem (pow_mem hs' _)) hg
    refine ⟨m * i, (s' ^ (m * i))⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
    have hx : (⟨(s' ^ (m * i))⁻¹ * g, hm'⟩ : H) = (⟨s', hs'⟩ ^ (m * i))⁻¹ * ⟨g, hg⟩ := Subtype.ext (by simp)
    refine (hπ ⟨_, hm'⟩).1 ?_
    rw [hx, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hi, ← hq'd, pow_mul, hqq,
      inv_mul_cancel]
end KummerFinitenessCyclicGenerator
end LocalCyclicSolvable
end
section
open TB9 TC9 LocalCyclicSolvable.KummerFinitenessCyclicSolvable LocalCyclicSolvable.KummerFinitenessOpenSubgroups LocalCyclicSolvable.KummerFinitenessCyclicGenerator
namespace LocalCyclicSolvable
namespace KummerFinitenessCyclicQuotients
theorem cycFin : CycFin := by
  intro k P l hk hP hl
  haveI := hk
  haveI : FiniteDimensional ℚ (cyc l) := fd_cyc hl.pos
  obtain ⟨N₀, hN₀, hI⟩ := InducedEmbeddings.B.index_fin (k := k ⊔ cyc l) (P := P) inferInstance hP hl
  haveI := hN₀
  refine ⟨N₀ ⊔ (k ⊔ cyc l), inferInstance, fun U hU ⟨N', hN', hU'⟩ hnorm ⟨s, hs, hsl, hgen⟩ g hg => ?_⟩
  haveI := hN'
  have hg1 := Subgroup.mem_inf.1 hg
  have hgk' : g ∈ loc (k ⊔ cyc l) P :=
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg1.1).1, Gal_anti le_sup_right hg1.2⟩
  by_cases hsub : loc (k ⊔ cyc l) P ≤ U
  · exact hsub hgk'
  obtain ⟨s', hs'1, hs'2⟩ := SetLike.not_le_iff_exists.1 hsub
  have hs'k : s' ∈ loc k P := loc_mono le_sup_left hs'1
  obtain ⟨N'', hN'', hle, hn⟩ := exists_normal (k ⊔ N')
  haveI := hN''
  obtain ⟨k'', -, he⟩ := open_loc k N'' P (le_sup_left.trans hle) hn U
    (fun x hx => hU' (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1,
      Gal_anti (le_sup_right.trans hle) (Subgroup.mem_inf.1 hx).2⟩)) hU
  have hUc : IsClosed (U : Set G) := he ▸ InducedEmbeddings.B.closed_loc k'' P
  obtain ⟨hpow, hgen'⟩ := cyc_gen hnorm hl hs hsl hgen hs'k hs'2
  have key := hI (U ⊓ loc (k ⊔ cyc l) P) s' (hUc.inter (InducedEmbeddings.B.closed_loc _ P)) inf_le_right hs'1
    (Subgroup.mem_inf.2 ⟨hpow, pow_mem hs'1 l⟩)
    (fun u hu => Subgroup.mem_inf.2 ⟨by
        have := hnorm s'⁻¹ (inv_mem hs'k) u (Subgroup.mem_inf.1 hu).1
        simpa using this,
      mul_mem (mul_mem (inv_mem hs'1) (Subgroup.mem_inf.1 hu).2) hs'1⟩)
    (fun x hx => by
      obtain ⟨i, u, hu, rfl⟩ := hgen' x (loc_mono le_sup_left hx)
      refine ⟨i, u, Subgroup.mem_inf.2 ⟨hu, ?_⟩, rfl⟩
      have := mul_mem (inv_mem (pow_mem hs'1 i)) hx
      simpa using this)
    (loc_le.trans (Gal_anti le_sup_right)) g hgk' (Gal_anti le_sup_left hg1.2)
  exact (Subgroup.mem_inf.1 key).1
end KummerFinitenessCyclicQuotients
end LocalCyclicSolvable
end
section
open scoped commutatorElement
namespace LocalCyclicSolvable
namespace PrimeQuotient
theorem prime_quot {Δ : Type} [Group Δ] [Finite Δ] [Nontrivial Δ] (n : ℕ) (hn : derivedSeries Δ n = ⊥) :
    ∃ M : Subgroup Δ, M.Normal ∧ M.index.Prime := by
  have hc : commutator Δ ≠ ⊤ := by
    intro h
    have hall : ∀ m, derivedSeries Δ m = ⊤ := by
      intro m
      induction m with
      | zero => exact derivedSeries_zero Δ
      | succ m ih => rw [derivedSeries_succ, ih, ← commutator_def, h]
    obtain ⟨x, hx⟩ := exists_ne (1 : Δ)
    have hx' : x ∈ derivedSeries Δ n := by rw [hall n]; exact Subgroup.mem_top x
    rw [hn] at hx'
    exact hx ((Subgroup.mem_bot).1 hx')
  obtain ⟨M, -, hM⟩ := Set.Finite.exists_le_maximal
    (s := {M : Subgroup Δ | M.Normal ∧ commutator Δ ≤ M ∧ M ≠ ⊤}) (Set.toFinite _)
    (a := commutator Δ) ⟨inferInstance, le_rfl, hc⟩
  obtain ⟨⟨hMn, hMc, hMt⟩, hmax⟩ := hM
  haveI := hMn
  obtain ⟨x, hxM⟩ : ∃ x, x ∉ M := by
    by_contra hne
    push Not at hne
    exact hMt (eq_top_iff.2 fun y _ => hne y)
  haveI : Nontrivial (Δ ⧸ M) := ⟨⟨(x : Δ ⧸ M), 1, fun e => hxM ((QuotientGroup.eq_one_iff x).1 e)⟩⟩
  haveI : IsMulCommutative (Δ ⧸ M) := ⟨⟨fun a b => by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    apply hMc
    have e : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [e, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩⟩
  have hsimp : ∀ K : Subgroup (Δ ⧸ M), K.Normal → K = ⊥ ∨ K = ⊤ := by
    intro K hK
    have hK' : (K.comap (QuotientGroup.mk' M)).Normal := hK.comap _
    have hle : M ≤ K.comap (QuotientGroup.mk' M) := fun y hy => by
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).2 hy]; exact one_mem K
    by_cases ht : K.comap (QuotientGroup.mk' M) = ⊤
    · right
      refine eq_top_iff.2 fun q _ => ?_
      induction q using QuotientGroup.induction_on with | H y => ?_
      have : y ∈ K.comap (QuotientGroup.mk' M) := ht ▸ Subgroup.mem_top y
      exact this
    · left
      have he := hmax ⟨hK', hMc.trans hle, ht⟩ hle
      refine eq_bot_iff.2 fun q hq => ?_
      induction q using QuotientGroup.induction_on with | H y => ?_
      exact (Subgroup.mem_bot).2 ((QuotientGroup.eq_one_iff y).2 (he hq))
  haveI : IsSimpleGroup (Δ ⧸ M) := { eq_bot_or_eq_top_of_normal := hsimp }
  exact ⟨M, hMn, Group.is_simple_iff_prime_card.1 inferInstance⟩
end PrimeQuotient
end LocalCyclicSolvable
end
section
open TB9 TC9 LocalCyclicSolvable.KummerFinitenessCyclicSolvable LocalCyclicSolvable.KummerFinitenessHom LocalCyclicSolvable.PrimeQuotient
namespace LocalCyclicSolvable
namespace LocalGaloisSolvable
theorem solv : Solv := by
  intro k P Δ _ _ f hk hP hf hsm hsu hnt
  obtain ⟨N, hN, hsmN⟩ := hsm
  haveI := hN
  haveI := hP
  obtain ⟨n, hn⟩ := WeilGroupLocal.B.dec_solv N P
  let φ : loc k P →* Δ :=
    { toFun := fun x => f x, map_one' := hom_one hf, map_mul' := fun x y => hf x x.2 y y.2 }
  have hφs : Function.Surjective φ := fun x => by
    obtain ⟨g, hg, e⟩ := hsu x
    exact ⟨⟨g, hg⟩, e⟩
  let ι : loc k P →* Dec P := Subgroup.inclusion (inf_le_left : loc k P ≤ Dec P)
  have hds : derivedSeries Δ n = ⊥ := by
    rw [← map_derivedSeries_eq hφs n]
    refine eq_bot_iff.2 ?_
    rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    have h1 := map_derivedSeries_le_derivedSeries ι n (Subgroup.mem_map_of_mem ι hx)
    have h2 := hn _ h1
    rw [Subgroup.mem_comap, Subgroup.mem_bot]
    exact hsmN x x.2 h2
  exact prime_quot n hds
end LocalGaloisSolvable
end LocalCyclicSolvable
end
section
open TB9 TC9 LocalCyclicSolvable.KummerFinitenessCyclicSolvable LocalCyclicSolvable.KummerFinitenessInductionBase LocalCyclicSolvable.KummerFinitenessInductionStep
namespace LocalCyclicSolvable
theorem locFin_holds : LocalCyclicSolvable.T.LocFin := by
  have hcl : ∀ n, Claim n := fun n => by
    induction n with
    | zero => exact claim_zero
    | succ n ih => exact claim_succ LocalCyclicSolvable.KummerFinitenessCyclicQuotients.cycFin LocalCyclicSolvable.LocalGaloisSolvable.solv n ih
  intro k _ P n hP
  obtain ⟨N, h1, h2⟩ := hcl n k P inferInstance hP
  exact ⟨N, h1, fun Δ _ _ f hcard hf hsm => h2 Δ f hcard hf hsm⟩
end LocalCyclicSolvable
end
section
open NumberField IsDedekindDomain WeilGroupLocal.F
open scoped Classical
noncomputable section
namespace RationalPlaceCompletion
namespace PadicCompletionRank
variable (l : ℕ) [hl : Fact l.Prime]
def ratPlaceAt : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨l, hl.out⟩
section qsec
noncomputable local instance (priority := 5000) adicAlgCl1 {R : Type*} [CommRing R] [IsDedekindDomain R] {K S : Type*} [Field K]
    [CommSemiring S] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) [Algebra S K] :
    Algebra S (v.adicCompletion K) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (R := R) (K := K) (S := S) (v := v)
def padicEquivCompletion₂ : ℚ_[l] ≃+* AdicCompletionAt (ratPlaceAt l) := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).toAlgEquiv.toRingEquiv
lemma continuous_padicEquivCompletion₂ : Continuous (padicEquivCompletion₂ l) := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).continuous
lemma ratPlaceAt_asIdeal : (ratPlaceAt l).asIdeal = Ideal.span {(l : 𝓞 ℚ)} := by
  change Ideal.map _ (Ideal.span {((l : ℕ) : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp
end qsec
variable {l}
variable {L : Type} [Field L] [NumberField L]
lemma liesOver_ratPlaceAt_iff (w : HeightOneSpectrum (𝓞 L)) : Ov (algebraMap ℚ L) (ratPlaceAt l) w ↔ (l : 𝓞 L) ∈ w.asIdeal := by
  constructor
  · intro h
    have : (l : 𝓞 ℚ) ∈ (ratPlaceAt l).asIdeal := by rw [ratPlaceAt_asIdeal]; exact Ideal.mem_span_singleton_self _
    rw [← h, Ideal.mem_comap, map_natCast] at this
    exact this
  · intro h
    have hm := (ratPlaceAt l).isMaximal
    refine (hm.eq_of_le ?_ ?_).symm
    · exact (Ideal.IsPrime.comap _ (hK := w.isPrime)).ne_top
    · rw [ratPlaceAt_asIdeal, Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ w.asIdeal.comap _
      rw [Ideal.mem_comap, map_natCast]; exact h
variable {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal)
include h
def completionExtension₃ : AdicCompletionAt (ratPlaceAt l) →+* AdicCompletionAt w := ((liesOver_ratPlaceAt_iff w).2 h).ex.choose
lemma completionExtension_extends_algebraMap : IsCompletionExtension (algebraMap ℚ L) (completionExtension₃ h) := ((liesOver_ratPlaceAt_iff w).2 h).ex.choose_spec
def padicToCompletion : ℚ_[l] →+* AdicCompletionAt w := (completionExtension₃ h).comp (padicEquivCompletion₂ l).toRingHom
lemma phi_cont : Continuous (padicToCompletion h) := (completionExtension_extends_algebraMap h).1.comp (continuous_padicEquivCompletion₂ l)
lemma phi_l : Valued.v (padicToCompletion h l) < 1 := by
  rw [map_natCast]
  have e : ((l : ℕ) : AdicCompletionAt w) = algebraMap L (AdicCompletionAt w) (algebraMap (𝓞 L) L (l : 𝓞 L)) := by
    rw [map_natCast, map_natCast]
  rw [e, val_alg, HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact h
abbrev padicCompletionAlgebra : Algebra ℚ_[l] (AdicCompletionAt w) := (padicToCompletion h).toAlgebra
lemma fin_rank : letI := padicCompletionAlgebra h; letI := (completionExtension₃ h).toAlgebra;
    FiniteDimensional ℚ_[l] (AdicCompletionAt w) ∧ Module.finrank ℚ_[l] (AdicCompletionAt w) = Module.finrank (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w) := by
  let _ := padicCompletionAlgebra h
  let _ : Algebra (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w) := (completionExtension₃ h).toAlgebra
  let _ : Algebra ℚ_[l] (AdicCompletionAt (ratPlaceAt l)) := (padicEquivCompletion₂ l).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[l] (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w) := (completionExtension_extends_algebraMap h).fin
  let f := LinearEquiv.ofBijective (Algebra.linearMap ℚ_[l] (AdicCompletionAt (ratPlaceAt l))) (padicEquivCompletion₂ l).bijective
  have : Module.Finite ℚ_[l] (AdicCompletionAt (ratPlaceAt l)) := Module.Finite.equiv f
  refine ⟨Module.Finite.trans (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w), ?_⟩
  rw [← Module.finrank_mul_finrank ℚ_[l] (AdicCompletionAt (ratPlaceAt l)) (AdicCompletionAt w), ← f.finrank_eq, Module.finrank_self, one_mul]
end PadicCompletionRank
end RationalPlaceCompletion
end
end
section
open NumberField IsDedekindDomain WeilGroupLocal.F RationalPlaceCompletion.PadicCompletionRank
open scoped Classical
noncomputable section
namespace RationalPlaceCompletion
namespace LocalDegreeSum
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L]
lemma mem_T {w : HeightOneSpectrum (𝓞 L)} : w ∈ PlacesAboveAlong (algebraMap ℚ L) (ratPlaceAt l) ↔ (l : 𝓞 L) ∈ w.asIdeal :=
  mem_placesAboveAlong_iff.trans (liesOver_ratPlaceAt_iff w)
lemma phi_uniq {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (f : ℚ_[l] →+* AdicCompletionAt w)
    (hf : Continuous f) : f = padicToCompletion h :=
  RingHom.ext fun x => congrFun (DenseRange.equalizer (Padic.denseRange_ratCast l) hf (phi_cont h)
    (funext fun (q : ℚ) => by simp only [Function.comp_apply, map_ratCast])) x
theorem sum_rank : ∑ u : PlacesAboveAlong (algebraMap ℚ L) (ratPlaceAt l), (letI := padicCompletionAlgebra (mem_T.1 u.2); Module.finrank ℚ_[l] (AdicCompletionAt u.1)) =
    Module.finrank ℚ L := by
  have e := finrank_sum (c := algebraMap ℚ L) (ratPlaceAt l)
  have hs : (algebraMap ℚ L).toAlgebra = (inferInstance : Algebra ℚ L) := Subsingleton.elim _ _
  have e2 : @Module.finrank ℚ L _ _ ((algebraMap ℚ L).toAlgebra.toModule) = Module.finrank ℚ L := by rw [hs]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (e.trans e2)
  rw [(fin_rank (mem_T.1 u.2)).2, show exT u = completionExtension₃ (mem_T.1 u.2) from (isCompletionExtension_placesAboveAlong u).uniq (completionExtension_extends_algebraMap _)]
end LocalDegreeSum
end RationalPlaceCompletion
end
end
section
open TB9 TC9 NumberField IsDedekindDomain
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace RationalBaseField
namespace RationalPrimeIdeal
variable {l : ℕ} [Fact l.Prime]
abbrev ptB (P : Ideal AlgebraicIntegers₂) (hP : P.IsMaximal) : WeilGroupLocal.Pt := WeilGroupLocal.ptP ⊥ inferInstance P hP
theorem gal_bot : Gal (⊥ : Fld) = ⊤ :=
  eq_top_iff.2 fun g _ => mem_Gal.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact g.commutes q
omit [Fact l.Prime] in
theorem l_mem_P {L : Fld} [NumberField L] {w : AdelicSymplecticBasics.Pl L} (h : (l : 𝓞 L) ∈ w.asIdeal) {P : Ideal AlgebraicIntegers₂}
    (hu : P.under (𝓞 L) = w.asIdeal) : (l : AlgebraicIntegers₂) ∈ P := by
  rw [← hu, Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact h
omit [Fact l.Prime] in
theorem l_mem_bot {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hl : (l : AlgebraicIntegers₂) ∈ P) : (l : 𝓞 (⊥ : Fld)) ∈ (ptB P hP).v.asIdeal := by
  show (l : 𝓞 (⊥ : Fld)) ∈ P.under (𝓞 (⊥ : Fld))
  rw [Ideal.under, Ideal.mem_comap, map_natCast]
  exact hl
theorem rank_bot {P : Ideal AlgebraicIntegers₂} (hP : P.IsMaximal) (hl : (l : AlgebraicIntegers₂) ∈ P) :
    (letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra (l_mem_bot hP hl); Module.finrank ℚ_[l] (ptB P hP).K) = 1 := by
  letI : NumberField (⊥ : Fld) := inferInstanceAs (NumberField (ptB P hP).k)
  have hs := RationalPlaceCompletion.LocalDegreeSum.sum_rank (l := l) (L := (⊥ : Fld))
  rw [IntermediateField.finrank_bot] at hs
  have hmem : (ptB P hP).v ∈ WeilGroupLocal.F.PlacesAboveAlong (algebraMap ℚ (⊥ : Fld)) (RationalPlaceCompletion.PadicCompletionRank.ratPlaceAt l) :=
    RationalPlaceCompletion.LocalDegreeSum.mem_T.2 (l_mem_bot hP hl)
  have hle := Finset.single_le_sum (f := fun u : WeilGroupLocal.F.PlacesAboveAlong (algebraMap ℚ (⊥ : Fld)) (RationalPlaceCompletion.PadicCompletionRank.ratPlaceAt l) =>
    (letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra (RationalPlaceCompletion.LocalDegreeSum.mem_T.1 u.2); Module.finrank ℚ_[l] (WeilGroupLocal.F.AdicCompletionAt u.1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨_, hmem⟩)
  letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra (l_mem_bot hP hl)
  haveI := (RationalPlaceCompletion.PadicCompletionRank.fin_rank (l_mem_bot hP hl)).1
  have hp : 0 < Module.finrank ℚ_[l] (ptB P hP).K := Module.finrank_pos
  have : Module.finrank ℚ_[l] (ptB P hP).K ≤ 1 := hle.trans hs.le
  omega
theorem degree_eq₂ {L : Fld} [NumberField L] {w : AdelicSymplecticBasics.Pl L} (h : (l : 𝓞 L) ∈ w.asIdeal) {P : Ideal AlgebraicIntegers₂}
    (hP : P.IsMaximal) (hu : P.under (𝓞 L) = w.asIdeal) :
    (letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra h; Module.finrank ℚ_[l] (WeilGroupLocal.F.AdicCompletionAt w)) = (Dec P ⊓ Gal L).relIndex (Dec P) := by
  let y : WeilGroupLocal.Pt := ⟨L, inferInstance, w, P, hP, hu⟩
  let x := ptB P hP
  have hle : x.FieldWithPlaceLe y := ⟨bot_le, rfl⟩
  obtain ⟨f, hf⟩ := (WeilGroupLocal.F.liesOver_of_le hle).ex
  have hd := WeilGroupLocal.locDeg hle ((WeilGroupLocal.F.isExt_iff hle.1).2 hf)
  have hxD : x.D = Dec P := by
    show Dec P ⊓ Gal ⊥ = Dec P
    rw [gal_bot, inf_top_eq]
  have hl := l_mem_P h hu
  have h0 := l_mem_bot hP hl
  letI := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra h0
  letI := f.toAlgebra
  letI : Algebra ℚ_[l] (WeilGroupLocal.F.AdicCompletionAt w) := RationalPlaceCompletion.PadicCompletionRank.padicCompletionAlgebra h
  have e : f.comp (RationalPlaceCompletion.PadicCompletionRank.padicToCompletion h0) = RationalPlaceCompletion.PadicCompletionRank.padicToCompletion h :=
    RationalPlaceCompletion.LocalDegreeSum.phi_uniq h _ (hf.1.comp (RationalPlaceCompletion.PadicCompletionRank.phi_cont h0))
  haveI : IsScalarTower ℚ_[l] x.K (WeilGroupLocal.F.AdicCompletionAt w) := IsScalarTower.of_algebraMap_eq fun a => (DFunLike.congr_fun e a).symm
  haveI := (RationalPlaceCompletion.PadicCompletionRank.fin_rank h0).1
  rw [← Module.finrank_mul_finrank ℚ_[l] x.K (WeilGroupLocal.F.AdicCompletionAt w), rank_bot hP hl, one_mul]
  exact hd.trans (by rw [hxD]; rfl)
end RationalPrimeIdeal
end RationalBaseField
end
end
section
open scoped NumberField Polynomial Pointwise
open Polynomial NumberField IsDedekindDomain
noncomputable section
namespace RationalAlgClosure
namespace AlgClosureInstances
abbrev Qb : Type := AlgebraicClosure ℚ
local instance isAlgClosure_ratAlgebraicClosure : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.RationalAlgClosure.AlgClosureInstances.isAlgClosure_ratAlgebraicClosure
local instance normal_ratAlgebraicClosure : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
scoped[ComplementsTheory] attribute [instance] ComplementsTheory.RationalAlgClosure.AlgClosureInstances.normal_ratAlgebraicClosure
end AlgClosureInstances
end RationalAlgClosure
end
end
end ComplementsTheory
