import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters Topology

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (Φ : Extension (SurfaceGroup p g) G) (hg : 2 ≤ g)

include hg

theorem exists_translation_ne {x : Layer Φ.kernel} (hx : x ≠ 1) : ∃ s, translation Φ x s ≠ s := by
  obtain ⟨M⟩ := nonempty_model Φ hg
  obtain ⟨N, hN⟩ := not_forall.1 (mt Tower.Profinite.eq_one_of_forall_mem (inv_ne_one.2 hx))
  by_contra! h
  obtain ⟨a, ha⟩ := M.dvd_of_forall_smul_eq_zero (a := 1 - Iwasawa.of p x⁻¹) fun s => by
    rw [sub_smul, one_smul, ← DualModule.translation_eq_smul, h, sub_self]
  rw [← nsmul_eq_mul] at ha
  have e := congrArg (fun b => (Iwasawa.proj p N b).coeff 1) ha
  simp only [map_sub, map_one, map_nsmul, Iwasawa.proj_of, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne' (mt (QuotientGroup.eq_one_iff (N := N.toSubgroup) x⁻¹).1 hN)] at e
  simpa using congrArg PadicInt.toZMod e

theorem exists_finset_stabilizer_subset {A : Set (Layer Φ.kernel)} (hA : A ∈ 𝓝 1) :
    ∃ S : Finset (DualModule Φ), ∀ x, (∀ s ∈ S, translation Φ x s = s) → x ∈ A := by
  obtain ⟨S, hS⟩ := (isOpen_interior (s := A)).isClosed_compl.isCompact.elim_finite_subcover
    (fun s => {x | translation Φ x s ≠ s}) (fun s => isLocallyConstant_translation Φ s {s}ᶜ)
    fun x hx => Set.mem_iUnion.2
      (exists_translation_ne Φ hg fun h => hx (h ▸ mem_interior_iff_mem_nhds.2 hA))
  refine ⟨S, fun x hx => interior_subset (by_contra fun h => ?_)⟩
  obtain ⟨s, hs, hne⟩ := Set.mem_iUnion₂.1 (hS h)
  exact hne (hx s hs)

theorem exists_isDeep_mk_mem {A : Set (Layer Φ.kernel)} (hA : A ∈ 𝓝 1) :
    ∃ S : Finset (DualModule Φ), ∀ L η, IsDeep Φ S L η → ∀ x : Φ.kernel, x.1 ∈ L → Layer.mk _ x ∈ A := by
  obtain ⟨S, hS⟩ := exists_finset_stabilizer_subset Φ hg hA
  refine ⟨S, fun L η h x hx => hS _ fun s hs => ?_⟩
  rw [translation_mk]
  exact mem_fixedSpace.1 (h.mem_fixedSpace_of_mem hs) x hx

theorem exists_isDeep_le {L₀ : Subgroup Φ.group} (h : derived Φ.kernel 1 ≤ L₀)
    (h₀ : IsOpenIn L₀ Φ.kernel) : ∃ S : Finset (DualModule Φ), ∀ L η, IsDeep Φ S L η → L ≤ L₀ := by
  obtain ⟨S, hS⟩ := exists_isDeep_mk_mem Φ hg
    (((Layer.isOpenQuotientMap_mk Φ.kernel).isOpenMap _ h₀.isOpen).mem_nhds ⟨1, one_mem _, rfl⟩)
  refine ⟨S, fun L η hη x hx => ?_⟩
  obtain ⟨y, hy, e⟩ := hS L η hη ⟨x, hη.isOpenIn.le hx⟩ hx
  simpa using L₀.mul_mem (h (Layer.mk_eq_mk_iff.1 e.symm)) hy

theorem exists_isDeep_le_relIndex (n : ℕ) :
    ∃ S : Finset (DualModule Φ), ∀ L η, IsDeep Φ S L η → n ≤ L.relIndex Φ.kernel := by
  obtain ⟨b, -⟩ := isBasis_generator Φ
  have : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  have : Infinite (Layer Φ.kernel) := .of_surjective _ b.surjective
  let u : Fin n ↪ Layer Φ.kernel := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  choose x hx using fun i => Layer.mk_surjective _ (u i)
  obtain ⟨S, hS⟩ := exists_isDeep_mk_mem Φ hg (A := {y | ∀ i j, i ≠ j → y ≠ (u i)⁻¹ * u j})
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun hij =>
      eventually_ne_nhds fun e => hij (u.injective (inv_mul_eq_one.1 e.symm)))
  refine ⟨S, fun L η h => ?_⟩
  have := h.isOpenIn.finiteIndex Φ.isClosed_kernel
  refine (Nat.card_fin n).ge.trans (Nat.card_le_card_of_injective
    (fun i => (x i : Φ.kernel ⧸ L.subgroupOf Φ.kernel)) fun i j e => by_contra fun hij => ?_)
  exact hS L η h ((x i)⁻¹ * x j) ((QuotientGroup.eq (s := L.subgroupOf Φ.kernel)).1 e) i j hij (by simp [hx])

end MainClauses.AnabelianReciprocity.Tower.Exact
