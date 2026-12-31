import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

noncomputable section

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem ext_open {Q : Type} [Group Q] {d : ℕ} {x : Fin d → E}
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    (φ₁ φ₂ : E →* Q) (h₁ : IsOpen (φ₁.ker : Set E)) (h₂ : IsOpen (φ₂.ker : Set E))
    (h : ∀ i, φ₁ (x i) = φ₂ (x i)) : φ₁ = φ₂ := by
  have hle : φ₁.ker ⊓ φ₂.ker ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    intro g hg
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hg
    show φ₁ g = φ₂ g
    rw [hg.1, hg.2]
  have hopen : IsOpen ((MonoidHom.eqLocus φ₁ φ₂ : Subgroup E) : Set E) :=
    Subgroup.isOpen_mono hle (by rw [Subgroup.coe_inf]; exact h₁.inter h₂)
  have hcl := Subgroup.isClosed_of_isOpen _ hopen
  have hcs : Subgroup.closure (Set.range x) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  ext g
  exact closure_minimal hcs hcl (hd g)

theorem continuous_monoidHom_ext_of_dense_generators {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {d : ℕ}
    {x : Fin d → E} (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    (φ₁ φ₂ : E →* H) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂)
    (h : ∀ i, φ₁ (x i) = φ₂ (x i)) : φ₁ = φ₂ := by
  have hcl : IsClosed ((MonoidHom.eqLocus φ₁ φ₂ : Subgroup E) : Set E) := isClosed_eq h₁ h₂
  have hcs : Subgroup.closure (Set.range x) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  ext g
  exact closure_minimal hcs hcl (hd g)

end

end G
end PadicSections


namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem exists_continuous_hom_of_cgFreeOn {l : ℕ} (hl : l.Prime) {d : ℕ} {x : Fin d → E} (hx : CgFreeOn l x)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : CgProL l G) (y : Fin d → G) :
    ∃ ψ : E →* G, Continuous ψ ∧ ∀ i, ψ (x i) = y i := by
  classical
  have hfin : ∀ U : OpenNormalSubgroup G,
      Finite (G ⧸ (U : Subgroup G)) ∧ IsPGroup l (G ⧸ (U : Subgroup G)) := by
    intro U
    obtain ⟨a, ha⟩ := hG (U : Subgroup G) U.isNormal' U.isOpen'
    have hc : Nat.card (G ⧸ (U : Subgroup G)) = l ^ a := by
      rw [← Subgroup.index_eq_card]; exact ha
    refine ⟨Nat.finite_of_card_ne_zero ?_, IsPGroup.of_card hc⟩
    rw [hc]; exact pow_ne_zero _ hl.ne_zero
  have hφ : ∀ U : OpenNormalSubgroup G, ∃ φ : E →* G ⧸ (U : Subgroup G),
      IsOpen (φ.ker : Set E) ∧ ∀ i, φ (x i) = (y i : G ⧸ (U : Subgroup G)) := by
    intro U
    have := (hfin U).1
    exact hx.2 _ (hfin U).2 _
  choose φ hφo hφx using hφ
  have hcomp : ∀ U V : OpenNormalSubgroup G, ∀ h : (U : Subgroup G) ≤ V,
      (QuotientGroup.map _ _ (MonoidHom.id G) h).comp (φ U) = φ V := by
    intro U V h
    apply ext_open hx.1
    · refine Subgroup.isOpen_mono ?_ (hφo U)
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      rw [MonoidHom.comp_apply, hg, map_one]
    · exact hφo V
    · intro i
      rw [MonoidHom.comp_apply, hφx, hφx]
      rfl
  let S : E → OpenNormalSubgroup G → Set G := fun g U =>
    {z : G | (z : G ⧸ (U : Subgroup G)) = φ U g}
  have hSne : ∀ g U, (S g U).Nonempty := by
    intro g U
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (φ U g)
    exact ⟨z, hz⟩
  have hScl : ∀ g U, IsClosed (S g U) := by
    intro g U
    obtain ⟨z₀, hz₀⟩ := hSne g U
    have hS : S g U = (fun z => z⁻¹ * z₀) ⁻¹' ((U : Subgroup G) : Set G) := by
      ext z
      show (z : G ⧸ (U : Subgroup G)) = φ U g ↔ z⁻¹ * z₀ ∈ (U : Subgroup G)
      rw [← hz₀, QuotientGroup.eq]
    rw [hS]
    exact (Subgroup.isClosed_of_isOpen _ U.isOpen').preimage (continuous_inv.mul continuous_const)
  have hSmono : ∀ g (U V : OpenNormalSubgroup G), (U : Subgroup G) ≤ V → S g U ⊆ S g V := by
    intro g U V h z hz
    show (z : G ⧸ (V : Subgroup G)) = φ V g
    rw [← hcomp U V h, MonoidHom.comp_apply]
    have hz' : (z : G ⧸ (U : Subgroup G)) = φ U g := hz
    rw [← hz']
    rfl
  have hex : ∀ g, (⋂ U, S g U).Nonempty := by
    intro g
    have : Nonempty (OpenNormalSubgroup G) :=
      ⟨(ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_univ (Set.mem_univ (1 : G))).choose⟩
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro U V
      exact ⟨U ⊓ V, hSmono g _ _ inf_le_left, hSmono g _ _ inf_le_right⟩
    · exact hSne g
    · exact fun U => (hScl g U).isCompact
    · exact hScl g
  have huniq : ∀ g z z', (∀ U, z ∈ S g U) → (∀ U, z' ∈ S g U) → z = z' := by
    intro g z z' hz hz'
    by_contra hne
    have ht : z⁻¹ * z' ≠ 1 := by
      intro h; apply hne; rw [inv_mul_eq_one] at h; exact h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := z⁻¹ * z')) (Ne.symm ht)
    have h1 : (z : G ⧸ (U : Subgroup G)) = z' := (hz U).trans (hz' U).symm
    rw [QuotientGroup.eq] at h1
    exact hU h1 rfl
  let ψf : E → G := fun g => (hex g).some
  have hψ : ∀ g U, ψf g ∈ S g U := fun g => Set.mem_iInter.mp (hex g).some_mem
  have hmul : ∀ g h, ψf (g * h) = ψf g * ψf h := by
    intro g h
    apply huniq (g * h) _ _ (hψ (g * h))
    intro U
    show ((ψf g * ψf h : G) : G ⧸ (U : Subgroup G)) = φ U (g * h)
    rw [QuotientGroup.mk_mul, map_mul]
    exact congrArg₂ (· * ·) (hψ g U) (hψ h U)
  let ψ : E →* G := MonoidHom.mk' ψf hmul
  refine ⟨ψ, ?_, ?_⟩
  · apply continuous_of_continuousAt_one ψ
    rw [continuousAt_def, map_one]
    intro A hA
    obtain ⟨W, hWA, hWo, hW1⟩ := mem_nhds_iff.mp hA
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo hW1
    refine Filter.mem_of_superset ((hφo U).mem_nhds (one_mem _)) ?_
    intro g hg
    have hg' : φ U g = 1 := hg
    have h2 : ((ψf g : G) : G ⧸ (U : Subgroup G)) = 1 := (hψ g U).trans hg'
    rw [QuotientGroup.eq_one_iff] at h2
    exact hWA (hU h2)
  · intro i
    symm
    apply huniq (x i) _ _ _ (hψ (x i))
    intro U
    exact (hφx U i).symm

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def ContinuousCharactersZMod : Subgroup (↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) where
  carrier := {f | IsOpen ((f.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))}
  one_mem' := by
    show IsOpen (((1 : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)).ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))
    rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  mul_mem' {f g} hf hg := by
    have hf' : IsOpen ((f.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G)) := hf
    have hg' : IsOpen ((g.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G)) := hg
    refine Subgroup.isOpen_mono (H₁ := f.ker ⊓ g.ker) ?_ (by rw [Subgroup.coe_inf]; exact hf'.inter hg')
    intro t ht
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at ht
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, ht.1, ht.2, one_mul]
  inv_mem' {f} hf := by
    show IsOpen (((f⁻¹).ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))
    have : (f⁻¹).ker = f.ker := by
      ext t; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    rw [this]; exact hf

variable {l G}

def CharactersTrivialAt {m : ℕ} (x : Fin m → G) : Subgroup (ContinuousCharactersZMod l G) where
  carrier := {χ | ∀ i, (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, Subgroup.mem_top _⟩ = 1}
  one_mem' := fun i => rfl
  mul_mem' {a b} ha hb i := by
    show (a : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩ *
      (b : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩ = 1
    rw [ha i, hb i, one_mul]
  inv_mem' {a} ha i := by
    show ((a : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩)⁻¹ = 1
    rw [ha i, inv_one]

theorem charactersTrivialAt_zero (x : Fin 0 → G) : CharactersTrivialAt (l := l) x = ⊤ := by
  ext χ
  simp only [Subgroup.mem_top, iff_true]
  intro i; exact i.elim0

theorem card_characters_trivial_at_step (hl : l.Prime) {m : ℕ} (x : Fin m → G) (g : G)
    (χ : ContinuousCharactersZMod l G) (hχ : χ ∈ CharactersTrivialAt x)
    (hg : (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨g, Subgroup.mem_top _⟩ ≠ 1) :
    Nat.card (CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G)) * l = Nat.card (CharactersTrivialAt (l := l) x) := by
  let ρ : CharactersTrivialAt (l := l) x →* Multiplicative (ZMod l) :=
    { toFun := fun ψ => ((ψ : ContinuousCharactersZMod l G) : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l))
        ⟨g, Subgroup.mem_top _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hle : CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G) ≤ CharactersTrivialAt x := by
    intro ψ hψ i
    exact hψ i.succ
  have hker : ρ.ker = (CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G)).subgroupOf (CharactersTrivialAt x) := by
    ext ψ
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h
      · exact ψ.2 j
    · intro h
      exact h 0
  have hrange : Nat.card ρ.range = l := by
    have hdvd : Nat.card ρ.range ∣ l := by
      haveI : NeZero l := ⟨hl.ne_zero⟩
      have := Subgroup.card_subgroup_dvd_card ρ.range
      rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod l)), Fintype.card_multiplicative,
        ZMod.card] at this
    rcases hl.eq_one_or_self_of_dvd _ hdvd with h | h
    · exfalso
      have hb := Subgroup.eq_bot_of_card_eq _ h
      apply hg
      have : ρ ⟨χ, hχ⟩ ∈ ρ.range := ⟨_, rfl⟩
      rw [hb, Subgroup.mem_bot] at this
      exact this
    · exact h
  have h1 := Subgroup.card_mul_index ρ.ker
  rw [Subgroup.index_ker, hrange, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  exact h1

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_family_separating_cgChar (hl : l.Prime) (d : ℕ) (hd : CgD l (⊤ : Subgroup G) d) :
    ∃ x : Fin d → G, ∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂ := by
  have hCh : Nat.card (ContinuousCharactersZMod l G) = l ^ d := by
    rw [← hd]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  have hl1 : 1 < l := hl.one_lt
  have key : ∀ m, m ≤ d → ∃ x : Fin m → G, Nat.card (CharactersTrivialAt (l := l) x) = l ^ (d - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      rw [charactersTrivialAt_zero, Subgroup.card_top, hCh, Nat.sub_zero]
    | succ m ih =>
      intro hm
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hm)
      have hdm : d - m = (d - (m + 1)) + 1 := by omega
      have hne : ∃ χ ∈ CharactersTrivialAt (l := l) x, χ ≠ 1 := by
        by_contra hall
        push_neg at hall
        have hb : CharactersTrivialAt (l := l) x = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr hall
        rw [hb, Subgroup.card_bot, hdm, pow_succ] at hx
        have : l ≤ 1 := by
          calc l ≤ l ^ (d - (m + 1)) * l := Nat.le_mul_of_pos_left l (pow_pos hl.pos _)
            _ = 1 := hx.symm
        omega
      obtain ⟨χ, hχ, hχ1⟩ := hne
      have hχ1' : (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ≠ 1 := by
        intro h; apply hχ1; exact Subtype.ext h
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hχ1'
      have hst := card_characters_trivial_at_step hl x t.1 χ hχ (by simpa using ht)
      refine ⟨Fin.cons t.1 x, ?_⟩
      rw [hx, hdm, pow_succ] at hst
      exact Nat.eq_of_mul_eq_mul_right hl.pos hst
  obtain ⟨x, hx⟩ := key d le_rfl
  rw [Nat.sub_self, pow_zero] at hx
  have hb := Subgroup.eq_bot_of_card_eq _ hx
  refine ⟨x, fun χ₁ χ₂ h => ?_⟩
  let a : ContinuousCharactersZMod l G := ⟨χ₁.1, χ₁.2⟩
  let b : ContinuousCharactersZMod l G := ⟨χ₂.1, χ₂.2⟩
  have hab : a * b⁻¹ ∈ CharactersTrivialAt (l := l) x := by
    intro i
    show χ₁.1 ⟨x i, _⟩ * (χ₂.1 ⟨x i, _⟩)⁻¹ = 1
    rw [h i, mul_inv_cancel]
  rw [hb, Subgroup.mem_bot, mul_inv_eq_one] at hab
  exact Subtype.ext (congrArg Subtype.val hab)

end

section
variable {l : ℕ}

theorem exists_cgFreeOn_of_sdFrC (hl : l.Prime) (D : SdDatum l) (hfr : freeRankFormulaByCharacters D) :
    ∃ d, ∃ x : Fin d → D.E, CgFreeOn l x := by
  obtain ⟨d, hd1, hd, hH⟩ := hfr
  obtain ⟨x, hx⟩ := exists_family_separating_cgChar hl d hd
  exact ⟨d, x, freeOfSchreierCount_holds l D.E d hl D.proL hd1 hd hH x hx⟩

theorem exists_continuous_lift_comp_eq (hl : l.Prime) (D : SdDatum l) (hfr : freeRankFormulaByCharacters D)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : CgProL l G)
    {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (π : G →* H)
    (hs : Function.Surjective π) (hπ : Continuous π) (f : D.E →* H) (hf : Continuous f) :
    ∃ F : D.E →* G, Continuous F ∧ π.comp F = f := by
  obtain ⟨d, x, hx⟩ := exists_cgFreeOn_of_sdFrC hl D hfr
  choose y hy using fun i => hs (f (x i))
  obtain ⟨ψ, hψc, hψx⟩ := exists_continuous_hom_of_cgFreeOn hl hx hG y
  refine ⟨ψ, hψc, continuous_monoidHom_ext_of_dense_generators hx.1 _ _ (hπ.comp hψc) hf (fun i => ?_)⟩
  rw [MonoidHom.comp_apply, hψx, hy]

end

end G
end PadicSections

end
