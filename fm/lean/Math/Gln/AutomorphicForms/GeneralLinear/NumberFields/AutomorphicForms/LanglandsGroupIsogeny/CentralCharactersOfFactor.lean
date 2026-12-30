import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.PermutedDirectSum
import Gln.GaussianModel.Foundations.Hecke.CompactDual

open Function Subgroup MulAction
open scoped Classical commutatorElement

noncomputable section
namespace GeneralLinearForms.Unique
namespace FlatP
variable {G : Cpt} {g : G} {m n : Subgroup G}

@[reducible] def cj (G : Cpt) : MulAction G (Subgroup G) where
  smul g m := m.comap (MulAut.conj g⁻¹).toMonoidHom
  one_smul m := by ext x; show MulAut.conj 1⁻¹ x ∈ m ↔ _; simp
  mul_smul a b m := by ext x; show MulAut.conj (a * b)⁻¹ x ∈ m ↔ MulAut.conj b⁻¹ (MulAut.conj a⁻¹ x) ∈ m; simp [mul_assoc]
attribute [local instance] cj

theorem mem_smul {x : G} : x ∈ g • m ↔ g⁻¹ * x * g⁻¹⁻¹ ∈ m := Iff.rfl
theorem smul_mono (l : m ≤ n) : g • m ≤ g • n := fun _ h => l h
theorem closed_smul (c : IsClosed (m : Set G)) : IsClosed ((g • m : Subgroup G) : Set G) := c.preimage (IsTopologicalGroup.continuous_conj g⁻¹)
theorem comm_smul [k : n.Normal] : ⁅n, g • m⁆ ≤ g • ⁅n, m⁆ := commutator_le.2 fun a s b t => by
  rw [mem_smul, conjugate_commutatorElement]
  exact commutator_mem_commutator (k.conj_mem a s _) t
theorem smul_normal [k : n.Normal] : g • n = n := by
  ext x
  refine ⟨fun h => ?_, fun h => k.conj_mem x h _⟩
  simpa [mul_assoc] using k.conj_mem _ h g
theorem mem_stab : g ∈ stabilizer G m ↔ Normalises g m := by
  rw [← inv_mem_iff, mem_stabilizer_iff, SetLike.ext_iff]
  simp only [mem_smul, inv_inv, Normalises]

theorem smul_mem_maximalSubgroups [(Der G).Normal] (g : G) (h : m ∈ Mx G) : g • m ∈ Mx G := by
  have a (g : G) (N : Subgroup G) (h : IsClosed (N : Set G) ∧ N < Der G ∧ ⁅Der G, N⁆ ≤ N) :
      IsClosed ((g • N : Subgroup G) : Set G) ∧ g • N < Der G ∧ ⁅Der G, g • N⁆ ≤ g • N :=
    ⟨closed_smul h.1, lt_of_le_of_ne ((smul_mono h.2.1.le).trans smul_normal.le) fun e => h.2.1.ne (by rw [← inv_smul_smul g N, e, smul_normal]),
      comm_smul.trans (smul_mono h.2.2)⟩
  refine ⟨a g m h.1, fun N t l => ?_⟩
  have := h.2 (a g⁻¹ N t) ((inv_smul_smul g m).ge.trans (smul_mono l))
  exact (smul_inv_smul g N).ge.trans (smul_mono this)

def CharactersKillingCommutator (A m : Subgroup G) : Subgroup (CircleCharacters A) where
  carrier := {χ | Continuous χ ∧ ∀ a : A, a.1 ∈ ⁅Der G, m⁆.topologicalClosure → χ a = 1}
  one_mem' := ⟨continuous_const, fun _ _ => rfl⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun x t => by simp [a.2 x t, b.2 x t]⟩
  inv_mem' a := ⟨a.1.inv, fun x t => by simp [a.2 x t]⟩

theorem act_mem [(Der G).Normal] {A : Subgroup G} [A.Normal] {χ : CircleCharacters A} (h : χ ∈ CharactersKillingCommutator A m) : act g χ ∈ CharactersKillingCommutator A (g • m) :=
  ⟨h.1.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _), fun _ t => h.2 _
    (topologicalClosure_minimal _ (comm_smul.trans (smul_mono (le_topologicalClosure _))) (closed_smul (isClosed_topologicalClosure _)) t)⟩

theorem fin_of_mem {A : Subgroup G} {χ : CircleCharacters A} (h : χ ∈ ⨆ m : Mx G, CharactersKillingCommutator A m) : ∃ t : Set (Subgroup G), t.Finite ∧ t ⊆ Mx G ∧ ∀ Y, (∀ m ∈ t, CharactersKillingCommutator A m ≤ Y) → χ ∈ Y := by
  refine iSup_induction (C := fun χ => ∃ t : Set (Subgroup G), t.Finite ∧ t ⊆ Mx G ∧ ∀ Y, (∀ m ∈ t, CharactersKillingCommutator A m ≤ Y) → χ ∈ Y) _ h (fun m x t => ?_) ?_ ?_
  · exact ⟨{m.1}, Set.finite_singleton _, Set.singleton_subset_iff.2 m.2, fun Y l => l _ rfl t⟩
  · exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun Y _ => Y.one_mem⟩
  · rintro x y ⟨s, a, b, c⟩ ⟨t, d, e, f⟩
    exact ⟨s ∪ t, a.union d, Set.union_subset b e, fun Y l => mul_mem (c Y fun m u => l m (.inl u)) (f Y fun m u => l m (.inr u))⟩

theorem closed_A : IsClosed ((IdentityComponentCentre₂ G ⊓ Der G : Subgroup G) : Set G) :=
  (isClosed_connectedComponent.inter (Set.isClosed_centralizer _)).inter (isClosed_topologicalClosure _)

theorem sep {A N : Subgroup G} (c : IsClosed (A : Set G)) (l : A ≤ IdentityComponentCentre₂ G) (k : IsClosed (N : Set G)) (a : A)
    (h : ∀ χ : CircleCharacters A, Continuous χ → (∀ b : A, b.1 ∈ N → χ b = 1) → χ a = 1) : a.1 ∈ N := by
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := fun x y => Subtype.ext ((l y.2).2 x (l x.2).1) }
  have : CompactSpace A := isCompact_iff_compactSpace.1 c.isCompact
  have : IsClosed (N.subgroupOf A : Set A) := k.preimage continuous_subtype_val
  by_contra n
  obtain ⟨χ, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_char (G := A ⧸ N.subgroupOf A) (a := a) fun t => n ((QuotientGroup.eq_one_iff (N := N.subgroupOf A) a).1 t)
  exact e (h (χ.comp (proj _)).toMonoidHom (χ.comp (proj _)).continuous fun b t => (congrArg χ ((QuotientGroup.eq_one_iff (N := N.subgroupOf A) b).2 t)).trans (map_one χ))

theorem main (h45 : St_centre) (h59 : St_real) (h60 : St_factor) : St_flat := by
  intro G _ hil
  have := (h45.2 G).2.1
  refine ⟨⨆ m : Mx G, CharactersKillingCommutator _ m, ⟨closed_A, inf_le_left, fun χ h => ?_, fun s hs => ?_⟩, le_antisymm ?_ fun a h => ⟨⟨a, h.1⟩, ?_, rfl⟩⟩
  · exact iSup_induction (C := fun χ : CircleCharacters (IdentityComponentCentre₂ G ⊓ Der G) => Continuous χ) _ h (fun _ _ t => t.1) continuous_const fun _ _ a b => a.mul b
  · choose! t fin sub mem using fun χ h => fin_of_mem (hs χ h)
    have six : ∀ m ∈ Mx G, ∃ U₀ : Subgroup G, IsOpen (U₀ : Set G) ∧ U₀ ≤ stabilizer G m ∧ (∀ g ∈ stabilizer G m, Normalises g U₀) ∧ U₀.relIndex (stabilizer G m) ∣ 6 ∧
        ∀ g ∈ U₀, ∀ χ ∈ CharactersKillingCommutator (IdentityComponentCentre₂ G ⊓ Der G) m, act g χ = χ := fun m hm => by
      obtain ⟨U₀, U, a, b, c, d, e, f⟩ := (h60 G m hm).2
      obtain rfl : U = stabilizer G m := Subgroup.ext fun g => (a g).trans mem_stab.symm
      refine ⟨U₀, b, c, d, e, fun g hg χ h => MonoidHom.ext fun x => ?_⟩
      have := h.2 (MulAut.conjNormal g⁻¹ x * x⁻¹) (f (commutator_mem_commutator (inv_mem hg) x.2))
      rwa [map_mul, map_inv χ, mul_inv_eq_one] at this
    let T : SubMulAction G (Subgroup G) := ⟨⋃ χ ∈ s, ⋃ m ∈ t χ, orbit G m, fun g x h => by
      simp only [Set.mem_iUnion] at h ⊢
      obtain ⟨χ, a, m, b, c⟩ := h
      exact ⟨χ, a, m, b, mem_orbit_of_mem_orbit g c⟩⟩
    have mx (i : T) : i.1 ∈ Mx G := by
      obtain ⟨χ, a, h⟩ := Set.mem_iUnion₂.1 i.2
      obtain ⟨m, b, g, e⟩ := Set.mem_iUnion₂.1 h
      exact e ▸ smul_mem_maximalSubgroups g (sub χ a b)
    have : Finite T := s.finite_toSet.biUnion fun χ a => (fin χ a).biUnion fun m b => by
      obtain ⟨U₀, o, l, -⟩ := six m (sub χ a b)
      have := (stabilizer G m).quotient_finite_of_isOpen (isOpen_mono l o)
      exact Finite.of_equiv _ (orbitEquivQuotientStabilizer G m).symm
    have := Fintype.ofFinite T
    obtain ⟨Y, a, b, c⟩ := pieces (fun i : T => CharactersKillingCommutator (IdentityComponentCentre₂ G ⊓ Der G) i.1) (fun g i χ h => act_mem h) (fun c h e i => MonoidHom.ext fun z => by
      obtain ⟨z₁, u, v, w⟩ := (h60 G i (mx i)).1 ((Finset.univ.erase i).image Subtype.val) (by
        simp only [Finset.forall_mem_image]
        exact fun j t => ⟨mx j, fun e => (Finset.mem_erase.1 t).1 (Subtype.ext e)⟩) z z.2
      have p := DFunLike.congr_fun e ⟨z₁, u⟩
      rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i (fun j _ t => (h j).2 _ (w _ (Finset.mem_image_of_mem _ (by simpa)))) (by simp)] at p
      have q := (h i).2 ((⟨z₁, u⟩ : ↥(IdentityComponentCentre₂ G ⊓ Der G))⁻¹ * z) v
      simpa [p] using q) (fun i => by rw [SubMulAction.stabilizer_of_subMul]; exact six i (mx i)) fun i H o χ h f => h59 G H χ hil o h.1 f
    refine ⟨Y, b.trans (iSup_le fun i => le_iSup (fun m : Mx G => CharactersKillingCommutator _ m.1) ⟨i, mx i⟩), fun χ h => mem χ h Y fun m u => a ⟨m, ?_⟩, c⟩
    exact Set.mem_iUnion₂.2 ⟨χ, h, Set.mem_iUnion₂.2 ⟨m, u, mem_orbit_self m⟩⟩
  · rintro _ ⟨a, h, rfl⟩
    refine ⟨a.2, mem_iInf.2 fun m => mem_iInf.2 fun hm => sep closed_A inf_le_left (isClosed_topologicalClosure _) a fun χ c k => ?_⟩
    exact mem_iInf.1 (mem_iInf.1 h χ) (le_iSup (fun m : Mx G => CharactersKillingCommutator _ m.1) ⟨m, hm⟩ ⟨c, k⟩)
  · refine mem_iInf.2 fun χ => mem_iInf.2 fun t => ?_
    exact iSup_induction (C := fun χ : CircleCharacters (IdentityComponentCentre₂ G ⊓ Der G) => χ ⟨a, h.1⟩ = 1) _ t (fun m _ u => u.2 _ (mem_iInf.1 (mem_iInf.1 h.2 m) m.2)) rfl
      fun x y a b => by simp [a, b]

end FlatP

theorem s_flat (h45 : St_centre) (h59 : St_real) (h60 : St_factor) : St_flat := FlatP.main h45 h59 h60

end GeneralLinearForms.Unique
