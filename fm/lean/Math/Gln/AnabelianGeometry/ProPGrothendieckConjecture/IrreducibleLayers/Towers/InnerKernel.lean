import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem exists_subgroup_ker_inner_on_level {p : ℕ} [Fact p.Prime] {Q H Γ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group Γ] (tg : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (zc : ∀ d : Q, (∀ v, d * v = v * d) → d = 1) {J : Set Q} (l : ProPLevel p J) (i : Q →* H) (μ : H →* MulAut Q) (ρ : H →* Γ) (α : H →* MulAut l.Y.Q)
    (cμ : Continuous fun z : H × Q => μ z.1 z.2) (cα : ∀ h, Continuous (α h)) (ko : IsStableUnderAction μ l.O) (ai : ∀ h, l.In (μ h) (α h)) (kj : ∀ q, μ (i q) = MulAut.conj q) (D : Subgroup H) [nD : D.Normal]
    (hD : D ⊓ ρ.ker = i.range) : MulAut.conj.range ≤ D.map α ∧ ∀ N₀ : OpenSubgroup l.Y.Q, (∀ c, CentralizesModuloInner (D.map α) c → (∀ q, (c q)⁻¹ * q ∈ N₀) → c ∈ MulAut.conj.range) →
      ∃ R : OpenSubgroup H, (∀ y, ∃ d ∈ D, d ∈ R ∧ ρ d = 1 ∧ α d = MulAut.conj y) ∧ (∀ h ∈ R, ρ h = 1 → α h ∈ MulAut.conj.range) ∧ ∀ h, μ h = 1 → h ∈ R := by
  have ao : ∀ o : l.O.toSubgroup, α (i o) = MulAut.conj (l.q o) := fun o => MulEquiv.ext (l.sur.forall.2 fun u => by
    rw [← ai _ u (o * u * o⁻¹) (by rw [kj]; rfl)]; simp)
  refine ⟨?_, fun N₀ h0 => ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨o, rfl⟩ := l.sur y
    exact ⟨i o, (hD.ge ⟨o, rfl⟩).1, ao o⟩
  obtain ⟨N₁, n1, -⟩ := exists_characteristic_openNormal_central_le tg zc l.O
  obtain ⟨C, -, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis tg
  obtain ⟨n, hn⟩ := c3 (N₁.toOpenSubgroup ⊓ ⟨(N₀.toSubgroup.comap l.q).map l.O.toSubgroup.subtype, l.O.isOpen.isOpenMap_subtype_val _ (N₀.isOpen.preimage l.con)⟩)
  replace c2 := fun h => c2 n (μ h) (cμ.comp (Continuous.prodMk_right h))
  generalize C n = N at c2 hn
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod i μ kj (fun x => cμ.comp (f := fun e => (e, x)) (by fun_prop)) N c2 l.O.toSubgroup
  have key : ∀ h, ρ h = 1 → (∀ x, x * (μ h x)⁻¹ ∈ N.toSubgroup) → α h ∈ MulAut.conj.range := fun h a b => h0 _ ⟨cα h, by
      rintro _ ⟨d, m, rfl⟩
      obtain ⟨q, e⟩ := hD.le (show h * d * h⁻¹ * d⁻¹ ∈ D ⊓ ρ.ker from ⟨D.mul_mem (nD.conj_mem d m h) (D.inv_mem m), by simp [a]⟩)
      have o : q ∈ l.O := n1 q fun x => (hn (by
        rw [← MulAut.conj_apply, ← kj, e]
        simpa using mul_mem (inv_mem (b (μ d ((μ h).symm ((μ d).symm x))))) (c2 d _ (b ((μ h).symm ((μ d).symm x)))))).1
      exact ⟨_, (ao ⟨q, o⟩).symm.trans (by rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← e])⟩⟩
    (l.sur.forall.2 fun u => by
      obtain ⟨v, m, e⟩ := (hn (N.isNormal'.conj_mem _ (b u) u⁻¹)).2
      rw [← ai h u ⟨_, ko h _ u.2⟩ rfl, ← map_inv, ← map_mul]
      rw [show v = (⟨_, ko h _ u.2⟩ : l.O.toSubgroup)⁻¹ * u from Subtype.ext (e.trans (by simp))] at m
      exact m)
  refine ⟨R, l.sur.forall.2 fun o => ⟨i o, (hD.ge ⟨o, rfl⟩).1, (hR _).2 ⟨o, o.2, fun x => by simp [kj]⟩, (hD.ge ⟨o, rfl⟩).2, ao o⟩, fun h m a => ?_,
    fun h b => (hR h).2 ⟨1, one_mem _, fun x => by simp [b]⟩⟩
  obtain ⟨o, u, v⟩ := (hR h).1 m
  have := key ((i o)⁻¹ * h) (by rw [map_mul, map_inv, a, (hD.ge ⟨o, rfl⟩).2]; simp) fun x => by
    simpa [kj, mul_assoc] using N.isNormal'.conj_mem _ (v x) o⁻¹
  rw [map_mul, map_inv, ao ⟨o, u⟩] at this
  exact (MulAut.conj.range.mul_mem_cancel_left (MulAut.conj.range.inv_mem ⟨l.q ⟨o, u⟩, rfl⟩)).1 this
end ProPGrothendieck.IR
