import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs

noncomputable section
namespace ArtinAllFieldsProofs.SubgroupCoreMembership
open ArtinSoluble

section
variable {G : Type*} [Group G] {p : ℕ}

def coreIn (H U : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ U ∧ ∀ g ∈ H, g * x * g⁻¹ ∈ U}
  one_mem' := ⟨one_mem _, fun g _ => by simp⟩
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, fun g hg => by
    simpa [mul_assoc] using mul_mem (hx.2 g hg) (hy.2 g hg)⟩
  inv_mem' {x} hx := ⟨inv_mem hx.1, fun g hg => by
    simpa [mul_assoc] using inv_mem (hx.2 g hg)⟩

theorem coreIn_le (H U : Subgroup G) : coreIn H U ≤ U := fun _ hx => hx.1

theorem coreIn_conj_mem {H U : Subgroup G} {g x : G} (hg : g ∈ H) (hx : x ∈ coreIn H U) :
    g * x * g⁻¹ ∈ coreIn H U :=
  ⟨hx.2 g hg, fun a ha => by simpa [mul_assoc] using hx.2 (a * g) (mul_mem ha hg)⟩

theorem isOpen_coreIn [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H U : Subgroup G}
    (hU : IsOpen (U : Set G)) : IsOpen (coreIn H U : Set G) := by
  haveI : U.FiniteIndex := by
    haveI := U.quotient_finite_of_isOpen hU
    exact Subgroup.finiteIndex_of_finite_quotient
  have hc : IsClosed (U.normalCore : Set G) :=
    U.normalCore_isClosed (U.isClosed_of_isOpen hU)
  refine Subgroup.isOpen_mono (H₁ := U.normalCore) ?_ (U.normalCore.isOpen_of_isClosed_of_finiteIndex hc)
  exact fun x hx => ⟨U.normalCore_le hx, fun g _ => hx g⟩

theorem exists_isGalPExt_le_of_trans [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H H' U : Subgroup G}
    (h : IsGalPExt p H H') (h' : IsGalPExt p H' U) : ∃ V, IsGalPExt p H V ∧ V ≤ U := by
  obtain ⟨n, hn⟩ := h.pow_mem
  obtain ⟨m, hm⟩ := h'.pow_mem
  refine ⟨coreIn H U, ⟨isOpen_coreIn h'.isOpen, fun x hx => h.le (h'.le hx.1),
    fun g hg x hx => coreIn_conj_mem hg hx, n + m, fun a ha => ⟨?_, fun g hg => ?_⟩⟩, coreIn_le H U⟩
  · rw [pow_add, pow_mul]; exact hm _ (hn a ha)
  · rw [pow_add, pow_mul, ← conj_pow]
    exact hm _ (h.conj_mem g hg _ (hn a ha))

def prodIn (A B : Subgroup G) (h : ∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A) : Subgroup G where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ B, x = a * b}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a * (b * a' * b⁻¹), mul_mem ha (h b hb a' ha'), b * b', mul_mem hb hb', by simp [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b⁻¹ * a⁻¹ * b⁻¹⁻¹, h _ (inv_mem hb) _ (inv_mem ha), b⁻¹, inv_mem hb, by simp [mul_assoc]⟩

end

open ArtinAllFields ArtinAllFields.EisensteinLadder

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F₁ F₂ F' : Fld E}

theorem isGalPExt_of_isStep {ψ : F₁.G → ZMod p} (s : F₁.IsStep F₂ ψ) : IsGalPExt p F₁.G F₂.G := by
  have h1 : ψ 1 = 0 := by
    have := s.map_mul 1 1
    rw [one_mul] at this
    simpa using this
  refine ⟨F₂.K.isOpen, s.le, fun a ha u hu => ?_, 1, fun a ha => ?_⟩
  · refine (s.ker ((⟨a, ha⟩ : F₁.G) * ⟨u, s.le hu⟩ * ⟨a, ha⟩⁻¹)).2 ?_
    have h2 : ψ ⟨u, s.le hu⟩ = 0 := (s.ker _).1 hu
    have h3 : ψ (⟨a, ha⟩ : F₁.G)⁻¹ + ψ ⟨a, ha⟩ = 0 := by rw [← s.map_mul, inv_mul_cancel, h1]
    rw [s.map_mul, s.map_mul, h2, add_zero, add_comm]
    exact h3
  · have h2 : ∀ (x : F₁.G) (n : ℕ), ψ (x ^ n) = n * ψ x := fun x n => by
      induction n with
      | zero => simp [h1]
      | succ n ih => rw [pow_succ, s.map_mul, ih]; push_cast; ring
    rw [pow_one]
    refine (s.ker ((⟨a, ha⟩ : F₁.G) ^ p)).2 ?_
    rw [h2, ZMod.natCast_self, zero_mul]

theorem exists_isGalPExt_le_of_layer {S : F.Lev} {k : ℕ} (h : Layer S k F') :
    ∀ U, IsGalPExt p F'.G U → ∃ V, IsGalPExt p F.G V ∧ V ≤ U := by
  induction h with
  | refl => exact fun U hU => ⟨U, hU, le_rfl⟩
  | step _ s _ ih =>
    intro U hU
    obtain ⟨V, hV, hVU⟩ := exists_isGalPExt_le_of_trans (isGalPExt_of_isStep s) hU
    obtain ⟨W, hW, hWV⟩ := ih V hV
    exact ⟨W, hW, hWV.trans hVU⟩

theorem exists_unram_of_layer {S : F.Lev} {k : ℕ} (h : Layer S k F') {T : Set (Place p)} (hT : IsStable F.G T)
    (hu : UnramOutside F.G F'.G T) {U : Subgroup (𝔾 p)} (hU : IsGalPExt p F'.G U)
    (hU' : UnramOutside F'.G U T) :
    ∃ W, (IsGalPExt p F.G W ∧ UnramOutside F.G W T) ∧ W ≤ U := by
  obtain ⟨V, hV, hVU⟩ := exists_isGalPExt_le_of_layer h U hU
  obtain ⟨n, hn⟩ := hV.pow_mem
  have le : V ≤ coreIn F.G U := fun x hx => ⟨hVU hx, fun g hg => hVU (hV.conj_mem g hg x hx)⟩
  refine ⟨coreIn F.G U, ⟨⟨Subgroup.isOpen_mono le hV.isOpen, fun x hx => h.le (hU.le hx.1),
    fun g hg x hx => coreIn_conj_mem hg hx, n, fun a ha => le (hn a ha)⟩, fun w hw x hx => ?_⟩,
    coreIn_le _ _⟩
  obtain ⟨hxI, hxF⟩ := hx
  refine ⟨hU' w hw ⟨hxI, hu w hw ⟨hxI, hxF⟩⟩, fun g hg => ?_⟩
  have hgw : g • w ∉ T := fun hm => hw (by simpa using hT g⁻¹ (F.G.inv_mem hg) _ hm)
  have hI : g * x * g⁻¹ ∈ (g • w).I := Place.conj_mem_I_smul.2 hxI
  exact hU' _ hgw ⟨hI, hu _ hgw ⟨hI, F.G.mul_mem (F.G.mul_mem hg hxF) (F.G.inv_mem hg)⟩⟩

abbrev Member (T : F.Lev) : Type := {U : Subgroup (𝔾 p) // IsGalPExt p F.G U ∧ UnramOutside F.G U T.set}

theorem exists_mul_of_mem (S T T' : F.Lev) (h : ∀ w ∈ T, w ∈ T' → w ∈ S) {g : 𝔾 p} (hg : g ∈ pKer S) :
    ∃ a ∈ pKer T, ∃ b ∈ pKer T', g = a * b := by
  haveI : Nonempty (Member T × Member T') :=
    ⟨⟨F.G, .refl F.K.isOpen, fun _ _ => inf_le_right⟩, ⟨F.G, .refl F.K.isOpen, fun _ _ => inf_le_right⟩⟩
  let A : Member T × Member T' → Set (𝔾 p) := fun U => {a | a ∈ U.1.1 ∧ a⁻¹ * g ∈ U.2.1}
  have hA : ∀ U, IsClosed (A U) := fun U =>
    (U.1.1.isClosed_of_isOpen U.1.2.1.isOpen).inter
      ((U.2.1.isClosed_of_isOpen U.2.2.1.isOpen).preimage
        (f := fun a : 𝔾 p => a⁻¹ * g) (by fun_prop))
  have hdir : Directed (fun s t => t ⊆ s) A := fun U V =>
    ⟨(⟨U.1.1 ⊓ V.1.1, U.1.2.1.inf V.1.2.1, fun w hw => le_inf (U.1.2.2 w hw) (V.1.2.2 w hw)⟩,
      ⟨U.2.1 ⊓ V.2.1, U.2.2.1.inf V.2.2.1, fun w hw => le_inf (U.2.2.2 w hw) (V.2.2.2 w hw)⟩),
      fun _ ha => ⟨ha.1.1, ha.2.1⟩, fun _ ha => ⟨ha.1.2, ha.2.2⟩⟩
  have hne : ∀ U, (A U).Nonempty := by
    rintro ⟨⟨U, hU, hUr⟩, ⟨V, hV, hVr⟩⟩
    have hn : ∀ b ∈ V, ∀ a ∈ U, b * a * b⁻¹ ∈ U := fun b hb a ha => hU.conj_mem b (hV.le hb) a ha
    have hle : U ≤ prodIn U V hn := fun a ha => ⟨a, ha, 1, one_mem _, (mul_one a).symm⟩
    have hle' : V ≤ prodIn U V hn := fun b hb => ⟨1, one_mem _, b, hb, (one_mul b).symm⟩
    obtain ⟨n, hn'⟩ := hU.pow_mem
    have hP : IsGalPExt p F.G (prodIn U V hn) := by
      refine ⟨Subgroup.isOpen_mono hle hU.isOpen, ?_, ?_, n, fun a ha => hle (hn' a ha)⟩
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact mul_mem (hU.le ha) (hV.le hb)
      · rintro c hc _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨c * a * c⁻¹, hU.conj_mem c hc a ha, c * b * c⁻¹, hV.conj_mem c hc b hb, by simp [mul_assoc]⟩
    have hPr : UnramOutside F.G (prodIn U V hn) S.set := fun w hw => by
      by_cases hwT : w ∈ T
      · exact (hVr w fun hwT' => hw (h w hwT hwT')).trans hle'
      · exact (hUr w hwT).trans hle
    have hgP : g ∈ prodIn U V hn := Subgroup.mem_sInf.1 hg _ ⟨hP, hPr⟩
    obtain ⟨a, ha, b, hb, e⟩ := hgP
    exact ⟨a, ha, by simpa [e] using hb⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A hdir hne
    (fun U => (hA U).isCompact) hA
  have ha' := Set.mem_iInter.1 ha
  let U₀ : Member T := ⟨F.G, .refl F.K.isOpen, fun _ _ => inf_le_right⟩
  let V₀ : Member T' := ⟨F.G, .refl F.K.isOpen, fun _ _ => inf_le_right⟩
  exact ⟨a, Subgroup.mem_sInf.2 fun U hU => (ha' (⟨U, hU⟩, V₀)).1, a⁻¹ * g,
    Subgroup.mem_sInf.2 fun V hV => (ha' (U₀, ⟨V, hV⟩)).2, (mul_inv_cancel_left a g).symm⟩

end ArtinAllFieldsProofs.SubgroupCoreMembership
