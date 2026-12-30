import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.FinitelyManyRamifiedPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.Characters
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.TraceOneElement
import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.SymbolLevelDescent
import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.UnramifiedCharacters
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces Characters₂ Different₂ TraceOneElement NewtonApproximationStep
theorem ramificationBound_of_reciprocity_of_different (h1 : E1) (hI : FieldOfCoverExists) (hR : Rec) (hF : DifferentInCovers) : RamificationBound₃ := by
  intro l p _ ka K _ _ _ hB N V
  have E : LocalFrobeniusFacts p K := fun H hH => (h1 l p ka K hB H hH).2
  have L := lk hI hB
  have D : DK p K := hF l p ka K hB
  have R := rk hI hR hB E
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have := Fact.mk hp
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have P := pk hK
  have hN : IsOpenGaloisSubgroup₂ N.toSubgroup := N.isOpen
  obtain ⟨b, hb⟩ := bd1 L D E N V
  obtain ⟨n, x, y, hy, hxy⟩ := idem N.toSubgroup hN (L _ hN).1
  obtain ⟨_, m, -, hm⟩ := P (Finset.univ.image x ∪ Finset.univ.image y)
  refine ⟨b + (4 * m + 1), fun H μ s t k hH hs hV hw hμ ht hk => ⟨(hb H s t k hH hs hV hw ht hk).trans
    (mul_le_mul_of_nonneg_right (by omega) (by omega)), ?_⟩⟩
  subst hV
  have e0 := Nat.pos_of_ne_zero (E H hH s hs).2.2.1
  let U : Subgroup (GK K) := (mh hμ.1).toHomUnits.ker.map H.subtype ⊓ N.toSubgroup
  have k1 : ∀ g : H, (mh hμ.1).toHomUnits g = 1 ↔ o1 μ g = 1 := fun g => by rw [o1i, ← Units.val_eq_one]; rfl
  have mU : ∀ g, g ∈ U ↔ (g ∈ H ∧ o1 μ g = 1) ∧ g ∈ N.toSubgroup := fun g => and_congr
    ⟨by rintro ⟨g, hg, rfl⟩; exact ⟨g.2, (k1 g).1 hg⟩, fun h => ⟨⟨g, h.1⟩, (k1 _).2 h.2, rfl⟩⟩ Iff.rfl
  have hU : IsOpenGaloisSubgroup₂ U := by
    unfold IsOpenGaloisSubgroup₂
    rw [show (U : Set (GK K)) = {g | g ∈ H ∧ o1 μ g = 1} ∩ N.toSubgroup from Set.ext mU]
    exact hμ.2.1.inter hN
  have hl : U ≤ H := fun g hg => ((mU g).1 hg).1.1
  have : (U.subgroupOf H).Normal := ⟨fun u hu g => (mU _).2 ⟨⟨(g * u * g⁻¹).2, (k1 _).1 ((MonoidHom.normal_ker _).conj_mem u
    ((k1 u).2 ((mU _).1 hu).1.2) g)⟩, N.isNormal'.conj_mem _ ((mU _).1 hu).2 g.1⟩⟩
  have := fi hU
  have := fi hH
  have := Fintype.ofFinite (H ⧸ U.subgroupOf H)
  obtain ⟨θ, hθ, t1, t2⟩ := theta (J := H ⊓ N.toSubgroup) L D E hU hs (le_inf hl inf_le_right) inf_le_left
    (fun g hg => (mU g).2 ⟨⟨hg.1.1, hμ.2.2 g hg.1.1 ⟨hg.2, hg.1.2⟩⟩, hg.1.2⟩) x y (fun i => fixedBy_of_le inf_le_right (hy i))
    (fun g hg => by simp only [hxy, Subgroup.mem_inf, hg, true_and]) _ (fun i => (hm (x i) (by simp) s hs 1).2 t ht)
    fun i g _ => (hm (y i) (by simp) s hs g).2 t ht
  obtain ⟨Z0, hZ0, hr⟩ := ram P U hU (L U hU).1
  obtain ⟨_, m', -, hm'⟩ := P {θ}
  have hz : InertiaOff₂ (insert (below s) Z0) ⊆ U := fun g ⟨s', a, b⟩ => hr ⟨s', ⟨a.1, fun e => a.2 (Or.inr e)⟩, b⟩
  have hρ : IsOpenKernelRepresentation H (InertiaOff₂ (insert (below s) Z0)) (o1 μ) := ⟨hμ.1, hμ.2.1, fun g _ hg => ((mU g).1 (hz hg)).1.2⟩
  obtain ⟨N0, hN0⟩ := R H μ _ hH (hZ0.insert _) hρ
  have an := fun s hs t (ht : IsUniformizerFixedBy H s t) => (zpow_right_strictAnti₀ ((L H hH).2 s hs t ht).1 ht.2.1).antitone
  have up : ∀ s ≠ ⊤, ∀ t τ, IsUniformizerFixedBy ⊤ s t → IsUniformizerFixedBy H s τ → s.valuation t = s.valuation τ ^ (ee H s : ℤ) := fun s hs t τ a b => by
    obtain ⟨-, -, -, h⟩ := (D ⊤ s isOpen_univ hs).2 H le_top _ hH ee_eq_ee_mul_ee_top
    rw [zpow_natCast, h t τ a b]
  have nw := newton (n := fun s' => if ∃ g ∈ H, act g s = s' then (b + (4 * m + 1)) * ee H s else 2 * (H.index * m') + 1)
    L D E hH hU hl (fun g hg => hz hg.2) hμ.1 (fun u hu => ((mU u).1 hu).1.2) hθ t1
    (fun s' hs' _ => by
      split_ifs with h
      · obtain ⟨g, hg, rfl⟩ := h
        refine ⟨2 * m * ee H s, by nlinarith, fun τ hτ g' hg' => ?_⟩
        rw [alz, hτ.1.2 _ (H.inv_mem hg)]
        refine (t2 (g⁻¹ * g') (H.mul_mem (H.inv_mem hg) hg')).trans (le_of_eq ?_)
        rw [up s hs t τ ht (uf_of_uf_act hg hτ), ← zpow_mul, ← zpow_add₀ ((L H hH).2 s hs τ (uf_of_uf_act hg hτ)).1.ne']
        congr 1; push_cast; ring
      · refine ⟨_, le_rfl, fun τ hτ g _ => ?_⟩
        obtain ⟨t', ht'⟩ := (D ⊤ s' isOpen_univ hs').1
        refine ((hm' θ (by simp) s' hs' g).2 t' ht').trans ?_
        rw [up s' hs' t' τ ht' hτ, ← zpow_mul]
        refine an s' hs' τ hτ ?_
        have : ee H s' ≤ H.index := by
          rw [← Subgroup.relIndex_top_right]
          exact Subgroup.relIndex_le_of_le_right le_top (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero)
        have := Nat.mul_le_mul_right m' this
        rw [mul_neg, neg_le_neg_iff]; exact_mod_cast this)
    hs (Set.mem_insert _ _) (N0 + 1) fun y c a b c0 hc => hN0 y c a b c0 fun s t hs ht =>
      ⟨(hc s t hs ht).1, fun e => ((hc s t hs ht).2 e).trans (an s hs t ht (by omega))⟩
  refine ⟨Nat.mul_pos (by omega) e0, _, 2 * (H.index * m'), hZ0.insert _, Set.mem_insert _ _, hρ, fun y c hy c0 hc => nw y c hy ?_ c0
    fun s t hs ht => ⟨(hc s t hs ht).1, fun e => by rw [Nat.cast_zero, add_zero, zpow_natCast]; exact (hc s t hs ht).2 e⟩⟩
  obtain ⟨τ, hτ⟩ := (D H s hH hs).1
  rintro rfl
  exact (zpow_pos ((L H hH).2 s hs τ hτ).1 _).ne (by simpa using (hc s τ hs hτ).1)
theorem conductorInCoversImplication_of_nt (h : E1 → FieldOfCoverExists → Rec → DifferentInCovers → TameCoverNormBound) : ConductorInCoversImplication := fun a b c d => ⟨h a b c d, ramificationBound_of_reciprocity_of_different a b c d⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
