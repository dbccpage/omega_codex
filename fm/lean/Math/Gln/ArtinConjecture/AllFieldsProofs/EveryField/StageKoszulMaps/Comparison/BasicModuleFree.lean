import Gln.ArtinConjecture.AllFieldsProofs.EveryField.StageKoszulMaps.Comparison.BlockLattices
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ Filter Topology Pointwise
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {B : Blk n M K}
variable (𝔫 : NeatLevel p B)

variable (S) in
def setSub : Subgroup (GroupTimesTorus n M K) where
  carrier := 𝔫.set S
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [cut_mul, Prod.fst_mul]; exact 𝔫.𝕂.mul_mem ha.1 hb.1
    · obtain ⟨t, ht⟩ := ha.2
      obtain ⟨t', ht'⟩ := hb.2
      exact ⟨t * t', by rw [cut_mul, Prod.snd_mul, ht, ht', mul_pow]⟩
  one_mem' := mem_set_of_cut 𝔫 cut_one
  inv_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · rw [cut_inv, Prod.fst_inv]; exact 𝔫.𝕂.inv_mem ha.1
    · obtain ⟨t, ht⟩ := ha.2
      exact ⟨t⁻¹, by rw [cut_inv, Prod.snd_inv, ht, inv_pow]⟩

theorem mem_setSub {a : GroupTimesTorus n M K} : a ∈ setSub S 𝔫 ↔ a ∈ 𝔫.set S := Iff.rfl

theorem neZero_Q : NeZero 𝔫.Q :=
  ⟨by obtain ⟨e, he⟩ := 𝔫.pow; rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

theorem setSub_isOpen (fin : S.Finite) : IsOpen (setSub S 𝔫 : Set (GroupTimesTorus n M K)) := by
  haveI := neZero_Q 𝔫
  apply Subgroup.isOpen_of_mem_nhds
  have h1 : ∀ᶠ x : GA K M in 𝓝 1, part B.V x ∈ 𝔫.𝕂 :=
    𝔫.co.isOpen.mem_nhds (show part B.V (1 : GA K M) ∈ 𝔫.𝕂 by rw [map_one]; exact 𝔫.𝕂.one_mem)
  have h2 : ∀ᶠ y : Fin n → (Af K)ˣ in 𝓝 1, ∀ i : Fin n, ∃ z, z ^ 𝔫.Q = part {v | v ∈ S ∧ ¬B.Has v i} (y i) := by
    rw [nhds_pi]
    exact Filter.eventually_pi fun i => ArtinAllFields.EF.Sh.FixedFieldPlaces.pows_nhds (fin.subset fun v h => h.1) 𝔫.Q
  have h3 : ∀ᶠ a : GroupTimesTorus n M K in 𝓝 1, a ∈ setSub S 𝔫 := (h1.prod_nhds h2).mono fun a ha => by
    refine ⟨ha.1, ?_⟩
    choose z hz using ha.2
    exact ⟨z, funext fun i => by rw [Pi.pow_apply, hz i]; rfl⟩
  exact h3

variable (R) in
abbrev basicInducingSet (S : Set (Pl K)) : Set (GroupTimesTorus n M K × Unit × R) := {b | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1}

variable {F : Type} [AddCommGroup F] [Module R F]

theorem apply_mul (f : indSub (basicInducingSet R 𝔫 S) (.trivial R Unit F)) (g : GroupTimesTorus n M K) {h : GroupTimesTorus n M K} (hh : h ∈ setSub S 𝔫) : f.1 (g * h) = f.1 g := by
  have := f.2.1 (h, (), 1) ⟨hh, rfl⟩ g
  simpa using this

theorem apply_out (f : indSub (basicInducingSet R 𝔫 S) (.trivial R Unit F)) (g : GroupTimesTorus n M K) :
    f.1 (QuotientGroup.mk (s := setSub S 𝔫) g).out = f.1 g := by
  obtain ⟨h, hh, e⟩ : ∃ h ∈ setSub S 𝔫, (QuotientGroup.mk (s := setSub S 𝔫) g).out = g * h :=
    ⟨g⁻¹ * (QuotientGroup.mk (s := setSub S 𝔫) g).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm, by group⟩
  rw [e, apply_mul 𝔫 f g hh]

theorem supp_finite (fin : S.Finite) (f : indSub (basicInducingSet R 𝔫 S) (.trivial R Unit F)) :
    {c : GroupTimesTorus n M K ⧸ setSub S 𝔫 | f.1 c.out ≠ 0}.Finite := by
  obtain ⟨C, hC, hf⟩ := f.2.2.2
  have ho := setSub_isOpen 𝔫 fin
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun g : GroupTimesTorus n M K => g • (setSub S 𝔫 : Set (GroupTimesTorus n M K))) (fun g => ho.smul g)
    (fun x _ => Set.mem_iUnion.2 ⟨x, Set.mem_smul_set.2 ⟨1, (setSub S 𝔫).one_mem, mul_one x⟩⟩)
  refine (t.finite_toSet.image (QuotientGroup.mk (s := setSub S 𝔫))).subset fun c hc => ?_
  by_contra hn
  apply hc
  apply hf
  intro b hb hbC
  obtain ⟨g, hg, hmem⟩ := Set.mem_iUnion₂.1 (ht hbC)
  obtain ⟨h, hh, e⟩ := Set.mem_smul_set.1 hmem
  apply hn
  refine ⟨g, hg, ?_⟩
  have e1 : (QuotientGroup.mk (s := setSub S 𝔫) (c.out * b.1)) = c := by
    rw [QuotientGroup.mk_mul_of_mem _ hb.1, QuotientGroup.out_eq']
  rw [← e1, ← e]
  exact (QuotientGroup.mk_mul_of_mem g hh).symm


theorem ofFs_mem (fin : S.Finite) (φ : GroupTimesTorus n M K ⧸ setSub S 𝔫 →₀ F) :
    (fun g => φ (QuotientGroup.mk g)) ∈ indSub (basicInducingSet R 𝔫 S) (.trivial R Unit F) := by
  have ho := setSub_isOpen 𝔫 fin
  refine ⟨fun b hb g => ?_, ?_, ?_⟩
  · have e : (QuotientGroup.mk (s := setSub S 𝔫) (g * b.1)) = QuotientGroup.mk g :=
      QuotientGroup.mk_mul_of_mem g (show b.1 ∈ setSub S 𝔫 from hb.1)
    simp [hb.2, e]
  · have hc : ∀ c ∈ φ.support, ∀ᶠ x : GroupTimesTorus n M K in 𝓝 1, c.out⁻¹ * x * c.out ∈ setSub S 𝔫 := fun c _ =>
      (Continuous.tendsto' (by fun_prop) 1 1 (by simp)).eventually (ho.mem_nhds (setSub S 𝔫).one_mem)
    filter_upwards [(Filter.eventually_all_finset φ.support).2 hc] with x hx g
    have key : ∀ c ∈ φ.support, QuotientGroup.mk (s := setSub S 𝔫) (x * g) = c ↔ QuotientGroup.mk (s := setSub S 𝔫) g = c := by
      intro c hcs
      have hxc := hx c hcs
      constructor
      · intro h
        have h1 : c.out⁻¹ * (x * g) ∈ setSub S 𝔫 := by
          rw [← h]; exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
        rw [← QuotientGroup.out_eq' c]
        refine QuotientGroup.eq.2 ?_
        rw [show g⁻¹ * c.out = ((c.out⁻¹ * x * c.out)⁻¹ * (c.out⁻¹ * (x * g)))⁻¹ by group]
        exact (setSub S 𝔫).inv_mem ((setSub S 𝔫).mul_mem ((setSub S 𝔫).inv_mem hxc) h1)
      · intro h
        have h1 : c.out⁻¹ * g ∈ setSub S 𝔫 := by
          rw [← h]; exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
        rw [← QuotientGroup.out_eq' c]
        refine QuotientGroup.eq.2 ?_
        rw [show (x * g)⁻¹ * c.out = ((c.out⁻¹ * x * c.out) * (c.out⁻¹ * g))⁻¹ by group]
        exact (setSub S 𝔫).inv_mem ((setSub S 𝔫).mul_mem hxc h1)
    by_cases hg : QuotientGroup.mk (s := setSub S 𝔫) g ∈ φ.support
    · show φ _ = φ _
      rw [(key _ hg).2 rfl]
    · show φ _ = φ _
      rw [Finsupp.notMem_support_iff.1 hg]
      by_contra hne
      exact hg ((key _ (Finsupp.mem_support_iff.2 hne)).1 rfl ▸ Finsupp.mem_support_iff.2 hne)
  · classical
    refine ⟨(φ.support.image Quotient.out : Set (GroupTimesTorus n M K)), (Finset.finite_toSet _).isCompact, fun g hg => ?_⟩
    by_contra hne
    have hs : QuotientGroup.mk (s := setSub S 𝔫) g ∈ φ.support := Finsupp.mem_support_iff.2 hne
    refine hg (g⁻¹ * (QuotientGroup.mk (s := setSub S 𝔫) g).out, (), 1)
      ⟨(show g⁻¹ * (QuotientGroup.mk (s := setSub S 𝔫) g).out ∈ setSub S 𝔫 from QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm), rfl⟩ ?_
    simp only [mul_inv_cancel_left]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs)

def fsEquiv (fin : S.Finite) : indSub (basicInducingSet R 𝔫 S) (.trivial R Unit F) ≃ₗ[R] (GroupTimesTorus n M K ⧸ setSub S 𝔫 →₀ F) where
  toFun f := Finsupp.ofSupportFinite (fun c => f.1 c.out) (supp_finite 𝔫 fin f)
  map_add' f f' := by ext c; simp only [Finsupp.coe_add, Pi.add_apply]; rfl
  map_smul' r f := by ext c; simp only [Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]; rfl
  invFun φ := ⟨fun g => φ (QuotientGroup.mk g), ofFs_mem 𝔫 fin φ⟩
  left_inv f := Subtype.ext (funext fun g => apply_out 𝔫 f g)
  right_inv φ := by ext c; simp [Finsupp.ofSupportFinite_coe]

theorem free_basic (fin : S.Finite) (F : Type) [AddCommGroup F] [Module R F] [Module.Free R F] : Module.Free R (𝔫.basic R S F) :=
  Module.Free.of_equiv (fsEquiv 𝔫 fin (F := F)).symm


theorem IsBasic.free (fin : S.Finite) {V : Rep.{0} R (GroupTimesTorus n M K)} (h : 𝔫.IsBasic S V) : Module.Free R V := by
  obtain ⟨ι, ⟨e⟩⟩ := h
  haveI := free_basic 𝔫 fin (R := R) (ι →₀ R)
  exact Module.Free.of_equiv (ArtinAllFields.EF.Sh.Par.linEquiv e.symm)

end ArtinAllFieldsProofs.StageKoszulMapReduction
