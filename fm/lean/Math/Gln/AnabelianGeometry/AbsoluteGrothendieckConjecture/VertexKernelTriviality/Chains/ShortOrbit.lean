import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.TrivialOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.VertexGroupsCommutativeQuotient

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.LeglessGraphSystems.FixedLifts
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {S : Sys F 0} {a : Act S} {g : ℕ}

def ch0_G (a : Act S) (M : OpenSubgroup F) (c : F) : Subgroup a.E where
  carrier := {e : a.E | PreservesSubgroup (a.κ e) M ∧ a.κ e c * c⁻¹ ∈ M}
  one_mem' := ⟨operator_one_preserves _, by simpa using M.toSubgroup.one_mem⟩
  mul_mem' := fun {e e' : a.E} h h' => ⟨operator_mul_preserves h.1 h'.1, by
    have := M.toSubgroup.mul_mem ((h.1 _).2 h'.2) h.2
    simpa [mul_assoc] using this⟩
  inv_mem' := fun {e : a.E} h => ⟨operator_inv_preserves h.1, by
    have := M.toSubgroup.inv_mem ((operator_inv_preserves h.1 _).2 h.2)
    simpa [map_inv] using this⟩

theorem ch0_short (hC : Cnt_Cut p) {l : ℕ} [Fact l.Prime] (hl : l ≠ p) (ok : a.Ok) {σ : a.E} (hsm : a.Small p σ)
    (hL : a.PrimeOrderElementCount p g) {N A M : OpenSubgroup F} (hX : (S.X M).IsAdmissibleLevelGraph p (nil F) g) (hM : Lam l N A M) (hAN : Nle A N)
    (kN : PreservesSubgroup (a.κ σ) N) (kM : PreservesSubgroup (a.κ σ) M) {c : F} (c1 : c ∈ A) (c2 : c ∉ M) (c3 : c ^ l ∈ M)
    (c4 : ∀ f ∈ N, f * c * f⁻¹ * c⁻¹ ∈ M) (c5 : a.κ σ c * c⁻¹ ∈ M) {k : ℕ}
    (hk : ¬ p ^ (k + 1) ∣ (l - 1) * ((N : Subgroup F).index * (2 * g - 2))) :
    ∃ v : (S.X M).V, c ∉ (S.X M).K v ∧ ∃ y ∈ N, (y ∉ A ∧ (S.X M).av y v = v) ∨ a.ev M (a.ι y * σ ^ p ^ k) v = v := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨φ, φ1, φ2⟩ := hL l M c Fact.out hl (hM.1.2 (hAN.1 c1)) c2 c3
  let N' : Subgroup a.E := (N : Subgroup F).map a.ι
  let H : Subgroup a.E := Subgroup.zpowers σ ⊔ N'
  have hG : H ≤ ch0_G a M c := sup_le (Subgroup.zpowers_le.2 ⟨kM, c5⟩) (by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨inner_operator_preserves_of_mem_normalizer ok (hM.1.2 hf), by rw [ok.inn]; exact c4 f hf⟩)
  have hst : ∀ e ∈ ch0_G a M c, ∀ v : (S.X M).V, c ∉ (S.X M).K v → c ∉ (S.X M).K (a.ev M e v) := by
    intro e he v hv h
    have hi := (ch0_G a M c).inv_mem he
    have h1 := ok.kk M e⁻¹ hi.1 _ _ h
    rw [vertexOperator_inv_apply_apply ok he.1] at h1
    have h2 := Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hX.2.2.2.2.2.1 v).1 hi.2)) h1
    exact hv (by simpa using h2)
  let V : Type := {v : (S.X M).V // c ∉ (S.X M).K v}
  letI : MulAction H V :=
    { smul := fun (h : H) (v : V) => ⟨a.ev M h v.1, hst h (hG h.2) v.1 v.2⟩
      one_smul := fun v => Subtype.ext (vertexOperator_one ok v.1)
      mul_smul := fun h h' v => Subtype.ext (ok.ev_mul M _ _ (hG h.2).1 (hG h'.2).1 v.1) }
  have hs : ∀ (h : H) (v : V), (h • v).1 = a.ev M h v.1 := fun _ _ => rfl
  have hn : (N'.subgroupOf H).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).2
    (sup_le (Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2 fun x => ⟨by
      rintro ⟨f, hf, rfl⟩
      exact ⟨a.κ σ f, (kN f).2 hf, ok.eqv σ f⟩, by
      rintro ⟨f, hf, e⟩
      refine ⟨a.κ σ⁻¹ f, (operator_inv_preserves kN f).2 hf, ?_⟩
      rw [ok.eqv, e]
      group⟩)) Subgroup.le_normalizer)
  obtain ⟨j, hj⟩ := hsm M
  have hσ : σ ∈ H := Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)
  have hfix : ∀ v : V, ∀ y ∈ N, a.ev M (a.ι y) v.1 = v.1 → y ∈ A := fun v y hy h => by
    by_contra hA
    exact (hno v.1 v.2 y hy).1 hA (by rwa [ok.ev_ι M y (hM.1.2 hy)] at h)
  have hd := hC H V (N'.subgroupOf H) (((A : Subgroup F).map a.ι).subgroupOf H) ⟨σ, hσ⟩ k j (fun v => φ v.1)
    (Subgroup.comap_mono (Subgroup.map_mono hAN.1)) (by
      apply Subgroup.map_injective H.subtype_injective
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_subgroupOf_eq_of_le le_sup_right,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      rfl)
    (fun v => Subtype.ext (hj.2.1 v.1)) (fun h v => φ1 h (hG h.2).1 (hG h.2).2 v.1)
    (fun v y ⟨f, hf, e⟩ h => ⟨f, hfix v f hf (by rw [e]; exact congrArg Subtype.val h), e⟩)
    (fun v y ⟨f, hf, e⟩ h => (hno v.1 v.2 f hf).2 (by rw [e]; exact congrArg Subtype.val h))
  have hsum : ∑ v : V, φ v.1 = ((l : ℤ) - 1) * (((M : Subgroup F).index * (2 * g - 2) : ℕ) : ℤ) := by
    rw [← φ2]
    exact (Finset.sum_subtype _ (fun v => by simp) φ).symm
  obtain ⟨b, hb⟩ := hM.2.2
  have hl1 : ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub (Fact.out : l.Prime).one_le]; rfl
  have hi : (M : Subgroup F).index = l ^ b * ((A : Subgroup F).relIndex N * (N : Subgroup F).index) := by
    rw [Subgroup.relIndex_mul_index hAN.1, ← hb, Subgroup.relIndex_mul_index hM.2.1]
  have hA0 : (A : Subgroup F).relIndex N ≠ 0 := fun h0 => (CommonVertexKernel.openSubgroup_finiteIndex M).index_ne_zero (by rw [hi, h0]; simp)
  have hcop : Nat.Coprime (p ^ (k + 1)) (l ^ b) := Nat.Coprime.pow _ _ ((Nat.coprime_primes Fact.out Fact.out).2 hl.symm)
  have hfin : ¬ (A : Subgroup F).relIndex N * p ^ (k + 1) ∣ (l - 1) * ((M : Subgroup F).index * (2 * g - 2)) := by
    intro h
    refine hk (hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hA0) (h.trans (dvd_of_eq ?_))))
    rw [hi]
    ring
  rw [hsum, hl1, ← Nat.cast_mul, Int.natCast_dvd_natCast] at hd
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, hl1, ← Nat.cast_mul] at hsum
    exact hfin (by rw [Int.natCast_eq_zero.1 hsum.symm]; exact dvd_zero _)
  · refine hfin (Dvd.dvd.trans (dvd_of_eq ?_) hd)
    rw [Subgroup.relIndex_subgroupOf le_sup_right, ← Subgroup.relIndex_comap, ← Subgroup.inf_relIndex_right,
      ← Subgroup.inf_relIndex_right (Subgroup.comap _ _)]
    congr 2
    ext y
    refine ⟨fun h => ⟨⟨y, h.1, rfl⟩, h.2⟩, fun ⟨⟨x, hx, e⟩, h⟩ => ⟨?_, h⟩⟩
    have := hfix v (x⁻¹ * y) (N.toSubgroup.mul_mem (N.toSubgroup.inv_mem (hAN.1 hx)) h) (by
      rw [map_mul, map_inv, e, inv_mul_cancel, vertexOperator_one ok])
    simpa using A.toSubgroup.mul_mem hx this

end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
