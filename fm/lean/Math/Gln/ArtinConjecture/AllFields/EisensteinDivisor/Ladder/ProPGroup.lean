import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.NormalCore.KernelProduct
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ProPGroups.Main
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T T' : F.Lev} {S' : F'.Lev} {w w' : Place p} {g h : 𝔾 p}

theorem pKer_le : pKer S ≤ F.G := sInf_le ⟨.refl F.K.isOpen, fun _ _ => inf_le_right⟩
theorem isClosed_pKer : IsClosed (pKer S : Set (𝔾 p)) := by
  rw [pKer, Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.1.isOpen
theorem conj_mem_pKer (hg : g ∈ F.G) (hh : h ∈ pKer S) : g * h * g⁻¹ ∈ pKer S :=
  Subgroup.mem_sInf.2 fun U hU => hU.1.conj_mem g hg h (Subgroup.mem_sInf.1 hh U hU)
theorem inertia_le_pKer (hw : w ∉ S) : w.I ⊓ F.G ≤ pKer S := le_sInf fun _ hU => hU.2 w hw
theorem pKer_anti (le : F' ≤ F) (h : S.set ⊆ S'.set) : pKer S' ≤ pKer S := by
  refine le_sInf fun U ⟨hU, hU'⟩ => ?_
  obtain ⟨n, hn⟩ := hU.pow_mem
  have leG : F'.G ≤ F.G := le
  refine le_trans (sInf_le (a := U ⊓ F'.G)
    ⟨⟨hU.isOpen.inter F'.K.isOpen, inf_le_right, fun a ha u hu =>
      ⟨hU.conj_mem a (leG ha) u hu.1, F'.G.mul_mem (F'.G.mul_mem ha hu.2) (F'.G.inv_mem ha)⟩,
      n, fun a ha => ⟨hn a (leG ha), pow_mem ha _⟩⟩, fun w hw x hx => ?_⟩) inf_le_left
  exact ⟨hU' w (fun hS => hw (h hS)) ⟨hx.1, leG hx.2⟩, hx.2⟩
theorem toCl_pKer {g : F.G} (h : ↑g ∈ pKer S) : S.toCl g = 1 := by
  refine (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun U hU => ?_)
  obtain ⟨ho, hc, ⟨n, hn⟩, hr⟩ := hU
  have hN : U.Normal := by apply Subgroup.Normal.of_commutator_le; exact hc
  have hm : (g : 𝔾 p) ∈ U.map F.G.subtype := by
    refine Subgroup.mem_sInf.1 h _ ⟨⟨?_, ?_, ?_, n, ?_⟩, ?_⟩
    · exact (IsOpen.isOpenMap_subtype_val F.K.isOpen) _ ho
    · exact Subgroup.map_subtype_le U
    · rintro a ha _ ⟨u, hu, rfl⟩
      exact ⟨⟨a, ha⟩ * u * ⟨a, ha⟩⁻¹, hN.conj_mem u hu _, rfl⟩
    · exact fun a ha => ⟨(⟨a, ha⟩ : F.G) ^ p ^ n, hn _, rfl⟩
    · exact fun w hw x hx => ⟨⟨x, hx.2⟩, hr w hw hx.1, rfl⟩
  obtain ⟨u, hu, e⟩ := hm
  rwa [← Subtype.ext e]

theorem Layer.pKer_eq {k} (h : Layer S k F') (hu : UnramOutside F.G F'.G T.set) : pKer (T.above h.le) = pKer T := by
  refine le_antisymm (pKer_anti h.le (subset_refl T.set)) (le_sInf fun U hU => ?_)
  obtain ⟨W, hW, hWU⟩ := ArtinAllFieldsProofs.SubgroupCoreMembership.exists_unram_of_layer h T.isLevel.stable hu hU.1 hU.2
  exact (sInf_le (a := W) hW).trans hWU

theorem exists_mul_of_mem_pKer (h : ∀ w ∈ T, w ∈ T' → w ∈ S) (hg : g ∈ pKer S) :
    ∃ a ∈ pKer T, ∃ b ∈ pKer T', g = a * b := ArtinAllFieldsProofs.SubgroupCoreMembership.exists_mul_of_mem S T T' h hg

theorem FrobIs.mem (H : FrobIs S w g) : g ∈ F.G := by
  obtain ⟨-, φ, hφ, e⟩ := H
  simpa using mul_mem hφ.mem (inv_mem (pKer_le e))
theorem FrobIs.iff (H : FrobIs S w g) : FrobIs S w h ↔ g⁻¹ * h ∈ pKer S := by
  obtain ⟨hw, φ, hφ, e⟩ := H
  refine ⟨fun ⟨_, φ', hφ', e'⟩ => ?_, fun e' => ⟨hw, φ, hφ, ?_⟩⟩
  · simpa [mul_assoc] using mul_mem (mul_mem e (inertia_le_pKer hw (hφ.isFrob_iff.1 hφ'))) (inv_mem e')
  · simpa [mul_assoc] using mul_mem (inv_mem e') e
theorem FrobIs.smul (H : FrobIs S w g) (hh : h ∈ F.G) : FrobIs S (h • w) (h * g * h⁻¹) := by
  obtain ⟨hw, φ, hφ, e⟩ := H
  exact ⟨fun hm => hw ((S.isLevel.stable.smul_mem_iff hh).1 hm), _, hφ.smul hh,
    by simpa [mul_assoc] using conj_mem_pKer hh e⟩
theorem FrobIs.anti (H : FrobIs T w g) (le : S ≤ T) : FrobIs S w g :=
  ⟨fun hm => H.1 (le hm), H.2.imp fun _ e => ⟨e.1, pKer_anti le_rfl le e.2⟩⟩
theorem exists_frob (hw : w ∉ S) : ∃ g, w.IsFrob F.G g ∧ FrobIs S w g := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K w
  exact ⟨φ, hφ, hw, φ, hφ, by simp⟩
theorem FrobIs.layer {k} (H : FrobIs T w g) (h : Layer S k F') (hu : UnramOutside F.G F'.G T.set) (hg : g ∈ F'.G)
    (le : S'.set ⊆ T.set) : w.Split F.G F'.G ∧ FrobIs S' w g := by
  obtain ⟨hw, φ, hφ, e⟩ := H
  rw [← h.pKer_eq hu] at e
  have hφ' : φ ∈ F'.G := by simpa using mul_mem hg (pKer_le e)
  have hs : w.Split F.G F'.G := hφ.D_le (F'.G.isClosed_of_isOpen F'.K.isOpen) (hu w hw) hφ'
  exact ⟨hs, fun hm => hw (le hm), φ, (hs.isFrob_iff h.le).2 hφ, pKer_anti le_rfl le e⟩
theorem exists_frobIs (S : F.Lev) (hg : g ∈ F.G) : ∃ w, w.IsMoving ∧ FrobIs S w g := by
  obtain ⟨q, hq, -, -, hS, e, -⟩ := ArtinSoluble.chebotarev (K := F.K) S.isLevel.1 hg Set.countable_empty
  have hne : q.w ∉ S := by simpa using hS 1
  refine ⟨q.w, hq.moving, hne, q.φ, hq.isFrob, ?_⟩
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) isClosed_pKer e
  rintro _ ⟨v, hv, a, ha, x, hx, rfl⟩
  exact conj_mem_pKer ha (inertia_le_pKer hv hx)

def IsEventuallyConstantNear {α : Type} (S : F.Lev) (f : Place p → α) (w : Place p) : Prop :=
  ∀ B : F.Lev, w ∈ B → ∃ T : F.Lev, (∀ v ∈ T, v ∈ B → v ∈ S) ∧ ∀ v g, FrobIs T w g → FrobIs T v g → f v = f w

theorem IsEventuallyConstantNear.eq {α : Type} {f : Place p → α} (s : IsEventuallyConstantNear S f w) (s' : IsEventuallyConstantNear S f w') (H : FrobIs S w g)
    (H' : FrobIs S w' g) : f w = f w' := by
  have hB : w ∈ S.add w := Or.inr (Place.mem_prime_self _ w)
  obtain ⟨T, hT, hf⟩ := s _ hB
  obtain ⟨φ, hφ, Hφ⟩ := exists_frob (S := T) fun hm => H.1 (hT w hm hB)
  have hB' : w' ∈ T ⊔ S.add w' := Or.inr (Or.inr (Place.mem_prime_self _ w'))
  obtain ⟨T', hT', hf'⟩ := s' _ hB'
  obtain ⟨ψ, hψ, Hψ⟩ := exists_frob (S := T') fun hm => H'.1 (hT' w' hm hB')
  have eφ := (H.iff (h := φ)).1 ⟨H.1, φ, hφ, by simp⟩
  have eψ := (H'.iff (h := ψ)).1 ⟨H'.1, ψ, hψ, by simp⟩
  have e : φ⁻¹ * ψ ∈ pKer S := by simpa [mul_assoc] using mul_mem (inv_mem eφ) eψ
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_mem_pKer (T := T) (T' := T')
    (fun v hv hv' => hT' v hv' (Or.inl hv)) e
  have hx : φ * a ∈ F.G := mul_mem hφ.mem (pKer_le ha)
  obtain ⟨v, -, Hv⟩ := exists_frobIs (T ⊔ T') hx
  have Hw : FrobIs T w (φ * a) := Hφ.iff.2 (by simpa using ha)
  have Hw' : FrobIs T' w' (φ * a) := Hψ.iff.2 (by
    have he : ψ = φ * a * b := by rw [mul_assoc, ← hab, mul_inv_cancel_left]
    simpa [he, mul_assoc] using inv_mem hb)
  rw [← hf v _ Hw (Hv.anti le_sup_left), hf' v _ Hw' (Hv.anti le_sup_right)]

theorem exists_gens (S : F.Lev) : ∃ (r : ℕ) (a : Fin r → F.G),
    (Subgroup.closure (Set.range a) ⊔ (pKer S).subgroupOf F.G).topologicalClosure = ⊤ := ArtinAllFieldsProofs.ProPGroupOfLevel.gens S

theorem has_of_pKer {M : Type} [CommGroup M] (χ : F.G →* M) (h : ∀ g : F.G, ↑g ∈ pKer S → χ g = 1) : S.Has χ := ArtinAllFieldsProofs.ProPGroupOfLevel.has χ h

theorem isCont_of_fg {A B C ι : Type} [CommRing A] [CA.IsCNL A] (hp : (p : A) ∈ maximalIdeal A) [Ring B] [Algebra A B]
    [CommRing C] [Algebra A C] [Finite ι] (x : F.G →* B) (hx : ∀ g : F.G, ↑g ∈ pKer S → x g = 1)
    (fg : (Submodule.span A (Set.range x)).FG) (π : ι → B →ₐ[A] C) (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) : IsCont A x := ArtinAllFieldsProofs.ProPGroupOfLevel.isCont hp x hx fg π nil one

theorem eq_one_of_pKer {A B C ι : Type} [CommRing A] [CA.IsCNL A] (hp : (p : A) ∈ maximalIdeal A) [Ring B] [Algebra A B]
    [CommRing C] [Algebra A C] [Finite ι] (x : F.G →* B) (hc : IsCont A x) (hx : ∀ g ∈ inertiaOff F.G S.set, x g = 1)
    (π : ι → B →ₐ[A] C) (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) {g : F.G} (hg : ↑g ∈ pKer S) : x g = 1 := ArtinAllFieldsProofs.ProPGroupOfLevel.eq_one hp x hc hx π nil one hg

end ArtinAllFields.EisensteinLadder
