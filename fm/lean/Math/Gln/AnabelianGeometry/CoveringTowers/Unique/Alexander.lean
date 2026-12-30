import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover
import Gln.AnabelianGeometry.CoveringTowers.Unique.Koszul

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Unique

open scoped commutatorElement

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {X : Level p g k G} (N : Cover X)
  [N.subgroup.Normal]

theorem exists_scalar : ∃ d : X.group ⧸ derived N.subgroup 1 → Iwasawa p (Layer N.subgroup),
    ∀ x : N.subgroup, d x.1 = Iwasawa.of p (Layer.mk _ x) - 1 := by
  have : Function.FactorsThrough (fun x => Iwasawa.of p (Layer.mk N.subgroup x) - 1)
      fun x => (x.1 : X.group ⧸ derived N.subgroup 1) := fun x y h => by
    simp only [Layer.mk_eq_mk_iff.2 (div_eq_mul_inv x.1 y ▸ QuotientGroup.eq_iff_div_mem.1 h)]
  exact ⟨_, this.extend_apply 0⟩

variable {N} {S S' : System X} {L L' : Lift X}

theorem exists_isFullKernelMap (hk : 1 ≤ k) (hS : S.IsAlexander L)
    {d : X.group ⧸ derived N.subgroup 1 → Iwasawa p (Layer N.subgroup)}
    (hd : ∀ x : N.subgroup, d x.1 = Iwasawa.of p (Layer.mk _ x) - 1) :
    ∃ q : L.level.group → (S.complex N).module,
      IsFullKernelMap ((QuotientGroup.mk' _).comp L.down.hom.toMonoidHom)
        (N.subgroup.map (QuotientGroup.mk' _)) d q ∧
      ∀ a, (L.down.hom a : X.group ⧸ derived N.subgroup 1) = 1 →
        (q a = 0 → a ∈ derived (N.subgroup.comap L.down.hom.toMonoidHom) 2) ∧
        ∀ y, q (y * a * y⁻¹) = (S.action N).rep ⟨L.down.hom y, N.mem_normalizer _⟩ (q a) := by
  obtain ⟨q₀, surj, ker, conj⟩ := hS N
  obtain ⟨q, hq⟩ : ∃ q : L.level.group → (S.complex N).module, ∀ a ha, q a = (q₀ ⟨a, ha⟩).toAdd :=
    ⟨_, fun a ha => Subtype.val_injective.extend_apply (fun a => (q₀ a).toAdd) 0 ⟨a, ha⟩⟩
  have mem : ∀ {a}, (L.down.hom a : X.group ⧸ derived N.subgroup 1) = 1 ↔
      a ∈ derived (N.subgroup.comap L.down.hom.toMonoidHom) 1 := by
    rw [← L.down.comap_derived_one hk]; exact QuotientGroup.eq_one_iff _
  have act : ∀ a, (L.down.hom a : X.group ⧸ derived N.subgroup 1) = 1 →
      ∀ y, q (y * a * y⁻¹) = (S.action N).rep ⟨L.down.hom y, N.mem_normalizer _⟩ (q a) := fun a ha y => by
    rw [hq a (mem.1 ha), hq _ (mem.1 (by simp [ha]))]
    exact conj y _ _ _ rfl
  refine ⟨q, ⟨⟨?_, fun {a b} ha hb => ?_, fun {x a} hx ha => ?_⟩,
    QuotientGroup.mk_surjective.comp L.down.surjective, fun m => ?_, fun W hW m => ?_⟩,
    fun a ha => ⟨fun h => (ker ⟨a, mem.1 ha⟩).1 ((hq _ _).symm.trans h), act a ha⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy))
  · rw [hq a (mem.1 ha), hq b (mem.1 hb), ← toAdd_mul, ← map_mul]
    exact hq _ _
  · have le : derived N.subgroup 1 ≤ N.subgroup :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_self _) N.isClosed
    replace hx : L.down.hom x ∈ N.subgroup := by
      rw [← Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' _).trans_le le)]; exact hx
    refine (act a ha x).trans ((S.inner N ⟨_, hx⟩ _).trans ?_)
    rw [← eq_sub_iff_add_eq'.1 (hd ⟨_, hx⟩), add_smul, one_smul]
    rfl
  · obtain ⟨a, ha⟩ := surj (.ofAdd m)
    exact ⟨a, mem.2 a.2, (hq a a.2).trans ha⟩
  · obtain ⟨a, ha⟩ := surj (.ofAdd m)
    have : derived (N.subgroup.comap L.down.hom.toMonoidHom) 1 ≤
        (W.toAddSubgroup.toSubgroup.comap q₀.toMonoidHom).map (Subgroup.subtype _) := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun x hx y hy => ?_)
        ((Subgroup.isClosed_topologicalClosure _).isClosedMap_subtype_val _
          (((S.complex N).isClosed_submodule W).preimage q₀.continuous))
      have hxy := Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator hx hy)
      have := hW x y ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩
      rw [hq _ hxy] at this
      exact ⟨⟨_, hxy⟩, this, rfl⟩
    obtain ⟨b, hb, e⟩ := this a.2
    obtain rfl : b = a := Subtype.ext e
    exact Set.mem_of_eq_of_mem (s := (W : Set (S.complex N).module)) ha.symm hb

theorem exists_approximation (hk : 1 ≤ k) (hS : S.IsAlexander L) (hS' : S'.IsAlexander L')
    (h : S.SimilarAt S' N) : ∃ φ : L.level.group → L'.level.group,
      (∀ a, L'.down.hom (φ a) * (L.down.hom a)⁻¹ ∈ derived N.subgroup 1) ∧
      ∀ a b, φ a * φ b * (φ (a * b))⁻¹ ∈ derived (N.subgroup.comap L'.down.hom.toMonoidHom) 2 := by
  obtain ⟨f, ψ, hf⟩ := h
  obtain ⟨d, hd⟩ := exists_scalar N
  obtain ⟨q, full, hq⟩ := exists_isFullKernelMap hk hS hd
  obtain ⟨q', full', hq'⟩ := exists_isFullKernelMap hk hS' hd
  have : (N.subgroup.map (QuotientGroup.mk' (derived N.subgroup 1))).Normal :=
    .map ‹_› _ QuotientGroup.mk_surjective
  have param : ∀ l, (S'.complex N).param l ∈
      d '' N.subgroup.map (QuotientGroup.mk' (derived N.subgroup 1)) := fun l => by
    obtain ⟨x, hx⟩ := Layer.mk_surjective _ ((S'.complex N).basis l)
    exact ⟨x.1, ⟨x, x.2, rfl⟩, by rw [hd, hx]; rfl⟩
  have := Fin.nontrivial_iff_two_le.2 (le_trans (by norm_num) (S'.complex N).four_le)
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin (S'.complex N).rank)
  have H := hasCyclicCohomology _ hij param <| by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (hd ⟨x, hx⟩) (Iwasawa.of_sub_one_mem _)
  obtain ⟨s₁, h₁, e₁⟩ := param i
  obtain ⟨s₂, h₂, e₂⟩ := param j
  rw [← e₁, ← e₂] at H
  obtain ⟨φ, proj, mul, -⟩ := exists_approximate_hom (full.equiv f) full' h₁ h₂ H fun y y' e => by
    obtain ⟨z, hz⟩ := L.down.surjective (L'.down.hom y')
    refine ⟨(S'.action N).rep ⟨L'.down.hom y', N.mem_normalizer _⟩,
      ψ ⟨L'.down.hom y', N.mem_normalizer _⟩, fun m hm => ?_, fun a ha => ?_, fun a ha => (hq' a ha).2 y'⟩
    · refine Submodule.smul_induction_on hm (fun a ha m _ => ?_) fun _ _ hm hn => ?_
      · rw [(S'.action N).semilinear]
        exact Submodule.smul_mem_smul ((Iwasawa.augmentation_map _ _).trans ha) trivial
      · rw [map_add]; exact add_mem hm hn
    · rw [← hf, ← hz, ← (hq a ha).2, full.conj_congr (y := z) ha (e.trans (congrArg _ hz.symm))]
  refine ⟨φ, fun a => ?_, fun a b => (hq' _ ?_).1 (mul a b)⟩
  · rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.1 (proj a)
  · change ((QuotientGroup.mk' _).comp L'.down.hom.toMonoidHom) _ = 1
    simp only [map_mul, map_inv, proj, mul_inv_cancel]

end MainClauses.AnabelianReciprocity.Tower.Unique
