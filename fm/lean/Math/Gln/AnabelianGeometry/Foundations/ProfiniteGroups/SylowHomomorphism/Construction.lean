import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.VirtualCharacters
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.OpenKernel
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.SylowSubgroup

namespace PadicSections.G.SylowEquivariantHomAssembly

open PadicSections.G PadicSections.G.QuotientFunctionModule

theorem sylowEquivariantHomOfInputs_of_free (hT1 : FreeT1) (hT2 : FreeT2) : SylowEquivariantHomOfInputs := by
  classical
  intro G' G _ _ _ _ D PR h01 hPR hpr h0 h3 N₃ _ hN₃ V hV
  obtain ⟨i1, i2, i3⟩ := h01.prof'
  obtain ⟨j1, j2, j3⟩ := h01.isProfinite₂
  obtain ⟨N'', hN'', hC1⟩ := h01.C1 N₃ hN₃
  obtain ⟨r₀, hr₀⟩ := h3 N₃ hN₃
  haveI : Finite (G ⧸ N₃) := Subgroup.quotient_finite_of_isOpen N₃ hN₃
  letI : Fintype (G ⧸ N₃) := Fintype.ofFinite _
  set n := Nat.card (G ⧸ N₃) with hndef
  have hn : 0 < n := Nat.card_pos
  haveI := hV.2
  haveI := hN''.2
  have hKo : IsOpenNormalSubgroup (V ⊓ N'') :=
    ⟨by rw [Subgroup.coe_inf]; exact hV.1.inter hN''.1, inferInstance⟩
  have hKpos := ProfiniteIntIdempotent.idxPos (V ⊓ N'') hKo.1
  set F := n.factorial ^ 2 with hF
  set Q4 := n ^ 4 with hQ4
  obtain ⟨r, hrPR, hrB⟩ := hPR.exists_gt (n + F + Q4 + r₀ + (V ⊓ N'').index + 3 * n + 3)
  have hr := hpr r hrPR
  haveI : Fact r.Prime := ⟨hr⟩
  obtain ⟨y₀, x₀, be₀, hy₀, hCC₀, ⟨hbeA, hbeO⟩, hx₀, hoff⟩ := hr₀ r hr (by omega)
  have hKr : ¬ r ∣ (V ⊓ N'').index := fun h => by
    have := Nat.le_of_dvd hKpos h; omega
  have hy₀K : y₀ ∈ V ⊓ N'' := PrimaryElementsModSubgroup.proRMem hr _ hKo hKr y₀ hy₀
  have hinN : ∀ (y : G') (x : G), y ∈ V ⊓ N'' → (y, x) ∈ D.CC → x ∈ N₃ := fun y x hy hyx =>
    PrimaryElementsModSubgroup.inN h01 N₃ N'' hC1 y x (Subgroup.mem_inf.mp hy).2 hyx
  have hx₀N := hinN y₀ x₀ hy₀K hCC₀
  obtain ⟨Hq, hHqo, hHq⟩ := kerOpen N₃ be₀ hbeA hN₃ hbeO
  have hHqpos := ProfiniteIntIdempotent.idxPos Hq hHqo.1
  haveI := hHqo.2
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / r) with hζdef
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr.ne_zero
  have hIn := fun la : ((G ⧸ N₃ → ZMod r) →ₗ[ZMod r] ZMod r) =>
    h0 r hrPR N₃ hN₃ (by omega) (characterOfLinearForm N₃ be₀ la) (isOpenKernelCharOn_characterOfLinearForm N₃ be₀ hbeA Hq hHqo.1 hHq la) ζ hζ
  choose Ml Hl hMl hMH hHl hHr d₁ d₂ ρ₁ ρ₂ htriv htr using hIn
  haveI : Finite ((G ⧸ N₃ → ZMod r) →ₗ[ZMod r] ZMod r) := Module.finite_of_finite (ZMod r)
  haveI : ∀ la, (Ml la).Normal := fun la => (hMl la).2
  haveI : (⨅ la, Ml la).Normal := Subgroup.normal_iInf_normal fun la => (hMl la).2
  set M₀ : Subgroup G' := (V ⊓ N'') ⊓ ⨅ la, Ml la with hM₀def
  have hM₀o : IsOpenNormalSubgroup M₀ := by
    refine ⟨?_, inferInstance⟩
    rw [hM₀def, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hKo.1.inter (isOpen_iInter_of_finite fun la => (hMl la).1)
  haveI := hM₀o.2
  have hM₀pos := ProfiniteIntIdempotent.idxPos M₀ hM₀o.1
  have hM₀K : M₀ ≤ V ⊓ N'' := inf_le_left
  have hM₀M : ∀ la, M₀ ≤ Ml la := fun la => inf_le_right.trans (iInf_le _ la)
  obtain ⟨j₀, hj₀⟩ := hy₀ M₀ hM₀o
  obtain ⟨P, hM₀P, hy₀P, hPr, hPel⟩ := SylowStepOpenNormal.sylowPart M₀ hM₀pos hr y₀ j₀ hj₀
  have hPK : P ≤ V ⊓ N'' := fun p hp => by
    obtain ⟨j, hj⟩ := hPel p hp; exact PrimaryElementsModSubgroup.memOf _ hr hKr p j (hM₀K hj)
  have hPH : ∀ la, P ≤ Hl la := fun la p hp => by
    haveI := (hHl la).2
    obtain ⟨j, hj⟩ := hPel p hp
    exact PrimaryElementsModSubgroup.memOf _ hr (hHr la) p j (hMH la (hM₀M la hj))
  obtain ⟨hPbfin, k, hk⟩ := SylowStepOpenNormal.pQuot M₀ hM₀pos hr P hPel
  letI : Fintype (P ⧸ M₀.subgroupOf P) := Fintype.ofFinite _
  have hdesc1 : ∀ la, M₀.subgroupOf P ≤ ((ρ₁ la).comp (Subgroup.inclusion (hPH la))).ker :=
    fun la x hx => MonoidHom.mem_ker.mpr
      (htriv la (Subgroup.inclusion (hPH la) x) (hM₀M la (Subgroup.mem_subgroupOf.mp hx))).1
  have hdesc2 : ∀ la, M₀.subgroupOf P ≤ ((ρ₂ la).comp (Subgroup.inclusion (hPH la))).ker :=
    fun la x hx => MonoidHom.mem_ker.mpr
      (htriv la (Subgroup.inclusion (hPH la) x) (hM₀M la (Subgroup.mem_subgroupOf.mp hx))).2
  have hlift : ∀ (y : P) (x : G), ((y : G'), x) ∈ D.CC → ∃ (y' : P) (x' : G),
      (y' : P ⧸ M₀.subgroupOf P) = y ∧ IsProRElement r (y' : G') ∧ ((y' : G'), x') ∈ D.CC ∧
        qF N₃ be₀ x' = qF N₃ be₀ x := by
    intro y x hyx
    obtain ⟨y', x', hcc, hpy, hpx⟩ := PrimaryElementsModSubgroup.lift h01 hr _ x hyx
    obtain ⟨j, hj⟩ := hPel _ y.2
    have hm := ProfiniteIntIdempotent.congrMod hr M₀ hM₀o hM₀pos _ y' hpy j hj
    have hy'P : y' ∈ P := by
      have := P.mul_mem y.2 (P.inv_mem (hM₀P hm)); simpa using this
    have hpro := ProfiniteIntIdempotent.isProRElement_of_isProfinitePow_idempotent hr _ y' hpy
    refine ⟨⟨y', hy'P⟩, x', ?_, hpro, hcc, ?_⟩
    · apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]; simpa using hm
    · obtain ⟨kk, hkk, hmm⟩ := hpx Hq hHqo hHqpos
      obtain ⟨h1, -⟩ := ProfiniteIntIdempotent.profiniteIdempotent_modEq hr ⟨Hq.index, hHqpos⟩ kk hkk
      exact qPowEq N₃ be₀ hbeA hr Hq hHqpos hHq x x' (hinN _ x (hPK y.2) hyx)
        (hinN y' x' (hPK hy'P) hcc) kk h1 hmm
  let R : P ⧸ M₀.subgroupOf P → Multiset (G ⧸ N₃ → ZMod r) → Prop := fun z M =>
    ∃ (y : P) (x : G), (y : P ⧸ M₀.subgroupOf P) = z ∧ IsProRElement r (y : G') ∧
      ((y : G'), x) ∈ D.CC ∧ M = Finset.univ.val.map fun ga => leftTranslationRep₅ _ _ ga (qF N₃ be₀ x)
  have hRc : ∀ z M, R z M → Multiset.card M = n := by
    rintro z M ⟨y, x, -, -, -, rfl⟩
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, hndef, Nat.card_eq_fintype_card]
  have hRe : ∀ z, ∃ M, R z M := by
    intro z
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x, hx⟩ := h01.onto (y : G')
    obtain ⟨y', x', hz, hpro, hcc, -⟩ := hlift y x hx
    exact ⟨_, y', x', hz, hpro, hcc, rfl⟩
  have hch : ∀ la : (G ⧸ N₃ → ZMod r) →ₗ[ZMod r] ZMod r, ∃ (d₁ d₂ : ℕ)
      (σ₁ : P ⧸ M₀.subgroupOf P →* GL (Fin d₁) ℂ) (σ₂ : P ⧸ M₀.subgroupOf P →* GL (Fin d₂) ℂ),
      ∀ z M, R z M →
        (σ₁ z : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (σ₂ z : Matrix (Fin d₂) (Fin d₂) ℂ).trace =
          ((M.map la).map fun a => ζ ^ a.val).sum := by
    intro la
    refine ⟨d₁ la, d₂ la, QuotientGroup.lift _ _ (hdesc1 la), QuotientGroup.lift _ _ (hdesc2 la),
      ?_⟩
    rintro z M ⟨y, x, rfl, hpro, hcc, rfl⟩
    have hxN := hinN _ x (hPK y.2) hcc
    rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, MonoidHom.comp_apply, MonoidHom.comp_apply,
      htr la (Subgroup.inclusion (hPH la) y) x hpro hcc, finsum_eq_sum_of_fintype,
      Multiset.map_map, Multiset.map_map]
    refine Finset.sum_congr rfl fun ga _ => ?_
    simp only [Function.comp_apply]
    rw [characterOfLinearForm_of_mem N₃ be₀ la _ ((inferInstance : N₃.Normal).conj_mem x hxN _),
      conjCharacterFunction_conj N₃ be₀ hbeA _ _ hxN, QuotientGroup.out_eq']
  obtain ⟨ka₀, hka₀⟩ := VirtualCharFiniteStep.core hT1 hT2 hr (by omega) (by omega) (by omega) (by omega) hn
    (Pb := P ⧸ M₀.subgroupOf P) ⟨k, by rw [Fintype.card_eq_nat_card]; exact hk⟩ ζ hζ R hRc hRe hch
  let ka : P →* Multiplicative (G ⧸ N₃ → ZMod r) := ka₀.comp (QuotientGroup.mk' _)
  have horb : ∀ (y : P) (x : G), ((y : G'), x) ∈ D.CC → ∃ hx : x ∈ N₃, ∃ ga : G ⧸ N₃,
      Multiplicative.toAdd (ka y) =
        leftTranslationRep₅ _ _ ga (Multiplicative.toAdd (qHom N₃ be₀ hbeA ⟨x, hx⟩)) := by
    intro y x hyx
    have hx := hinN _ x (hPK y.2) hyx
    obtain ⟨y', x', hz, hpro, hcc, hq⟩ := hlift y x hyx
    have hmem := hka₀ (y : P ⧸ M₀.subgroupOf P) _ ⟨y', x', hz, hpro, hcc, rfl⟩
    obtain ⟨ga, -, hga⟩ := Multiset.mem_map.mp hmem
    refine ⟨hx, ga, ?_⟩
    rw [qHom_apply, ← hq, hga]
    rfl
  refine ⟨r, hr, P, M₀, G ⧸ N₃ → ZMod r, inferInstance, inferInstance, inferInstance, leftTranslationRep₅ _ _,
    qHom N₃ be₀ hbeA, ka, by omega, fun p hp => (Subgroup.mem_inf.mp (hPK hp)).1, hM₀o, hM₀P,
    ⟨k, hk⟩, hPr, fun g g' x x' h hx hx' => hC1 g g' x x' (Subgroup.mem_inf.mp (hPK h)).2 hx hx',
    fun g m h => equiv N₃ be₀ hbeA g m h, ?_, horb, ?_⟩
  · intro y hy
    have h1 : (y : P ⧸ M₀.subgroupOf P) = 1 :=
      (QuotientGroup.eq_one_iff y).mpr (Subgroup.mem_subgroupOf.mpr hy)
    show ka₀ (QuotientGroup.mk' _ y) = 1
    rw [QuotientGroup.mk'_apply, h1, map_one]
  · obtain ⟨hx, ga', hga'⟩ := horb ⟨y₀, hy₀P⟩ x₀ hCC₀
    refine ⟨⟨y₀, hy₀P⟩, ?_⟩
    rw [hga', qHom_apply, qSingle N₃ be₀ hbeA x₀ hx hoff]
    exact indep ga' (be₀ x₀) hx₀

end PadicSections.G.SylowEquivariantHomAssembly
