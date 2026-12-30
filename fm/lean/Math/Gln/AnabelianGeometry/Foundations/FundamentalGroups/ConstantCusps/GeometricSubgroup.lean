import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Closed
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace ConstantFixingSubgroup

variable {K : Type} [Field K]

theorem kSet_map (p : ℕ) (s : HE.GK K) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) :
    s x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem bar_one (p : ℕ) (H : Subgroup (HE.GK K)) : (1 : HE.GK K) ∈ HE.barPart (K := K) p H :=
  ⟨H.one_mem, fun _ _ => rfl⟩

theorem bar_mul {p : ℕ} {H : Subgroup (HE.GK K)} {g h : HE.GK K} (hg : g ∈ HE.barPart (K := K) p H)
    (hh : h ∈ HE.barPart (K := K) p H) : g * h ∈ HE.barPart (K := K) p H :=
  ⟨H.mul_mem hg.1 hh.1, fun x hx => by rw [AlgEquiv.mul_apply, hh.2 x hx, hg.2 x hx]⟩

theorem bar_inv {p : ℕ} {H : Subgroup (HE.GK K)} {g : HE.GK K} (hg : g ∈ HE.barPart (K := K) p H) :
    g⁻¹ ∈ HE.barPart (K := K) p H :=
  ⟨H.inv_mem hg.1, fun x hx => by
    have h := hg.2 x hx
    calc g⁻¹ x = g⁻¹ (g x) := by rw [h]
      _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]⟩

theorem bar_conj {p : ℕ} {H : Subgroup (HE.GK K)} {s g : HE.GK K} (hs : s ∈ H)
    (hg : g ∈ HE.barPart (K := K) p H) : s * g * s⁻¹ ∈ HE.barPart (K := K) p H :=
  ⟨H.mul_mem (H.mul_mem hs hg.1) (H.inv_mem hs), fun x hx => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg.2 _ (kSet_map p _ hx), ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]⟩

theorem stab_closed (x : HE.Cl K) : IsClosed {g : HE.GK K | g x = x} := by
  let S : Subgroup (HE.GK K) :=
    { carrier := {g | g x = x}
      mul_mem' := fun {a b} ha hb => by
        show (a * b) x = x
        rw [AlgEquiv.mul_apply, show b x = x from hb, show a x = x from ha]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        show a⁻¹ x = x
        have h : a x = x := ha
        calc a⁻¹ x = a⁻¹ (a x) := by rw [h]
          _ = x := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] }
  exact S.isClosed_of_isOpen (isOpen_galois_stabilizer₂ x)

theorem bar_closed (p : ℕ) (H : Subgroup (HE.GK K)) (hH : IsClosed (H : Set (HE.GK K))) :
    IsClosed (HE.barPart (K := K) p H) := by
  have : HE.barPart (K := K) p H =
      (H : Set (HE.GK K)) ∩ ⋂ x ∈ HE.kSet (K := K) p, {g : HE.GK K | g x = x} := by
    ext g; simp [HE.barPart]
  rw [this]
  exact hH.inter (isClosed_biInter fun x _ => stab_closed x)

theorem cpt_seq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (S : Set G) (hS : IsClosed S) (P : ℕ → G → Prop)
    (hloc : ∀ c, ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ y ∈ S, ∀ n ∈ U, y * n ∈ S → (P c (y * n) ↔ P c y))
    (hanti : ∀ c y, y ∈ S → P (c + 1) y → P c y)
    (hne : ∀ c, ∃ y ∈ S, P c y) : ∃ y ∈ S, ∀ c, P c y := by
  let T : ℕ → Set G := fun c => {y | y ∈ S ∧ P c y}
  have hcl : ∀ c, IsClosed (T c) := by
    intro c
    obtain ⟨U, hU, h1, hUP⟩ := hloc c
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hyS : y ∈ S := hS.closure_subset (closure_mono (fun z hz => hz.1) hy)
    have hnb : (fun n => y * n) '' U ∈ nhds y :=
      (isOpenMap_mul_left y U hU).mem_nhds ⟨1, h1, mul_one y⟩
    obtain ⟨z, hz, hzT⟩ := mem_closure_iff_nhds.mp hy _ hnb
    obtain ⟨n, hn, rfl⟩ := hz
    exact ⟨hyS, (hUP y hyS n hn hzT.1).mp hzT.2⟩
  have hdec : ∀ c, T (c + 1) ⊆ T c := fun c y hy => ⟨hy.1, hanti c y hy.1 hy.2⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hdec
    (fun c => by obtain ⟨y, h1, h2⟩ := hne c; exact ⟨y, h1, h2⟩) (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hy
  exact ⟨y, (hy 0).1, fun c => (hy c).2⟩

end ConstantFixingSubgroup
end HR
end G
end PadicSections
