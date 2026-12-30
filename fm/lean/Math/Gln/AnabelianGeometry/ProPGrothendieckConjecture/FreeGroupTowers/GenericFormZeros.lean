import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.ExactCocycle

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)

example (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (r : ℕ) :
    (∀ (V : OpenSubgroup G) (T : BranchedGaloisCover (Qb p) G), (∃ w, HasWeightOneOn p T V.toSubgroup w ∧ ∃ v ∈ V, w v ≠ 0) → Fr p G r → T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) →
      ∀ δ, Del p T δ → ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (_ : Algebra (Qb p) Ω) (m : ℕ) (θ : Fin m → Ω),
        AlgebraicIndependent (Qb p) θ ∧ ∃ (w : Fin m → {w // HasWeightOneOn p T V.toSubgroup w}) (Y : Finset (Fin m → Ω)),
          Y.card ≤ V.toSubgroup.index * (r - 1) ∧
          (∀ u, HasWeightOneOn p T V.toSubgroup u → ∃ a : Fin m → Qb p, ∑ j, a j • δ V.toSubgroup (w j) = δ V.toSubgroup u) ∧
          ∀ φ ∈ TowerFormsPoints.HyperplanePointSet (Qb p) (fun j => δ V.toSubgroup (w j)) θ, ∃ la : Ω, ∃ y ∈ Y, (fun j => φ (δ V.toSubgroup (w j))) = la • y) ↔
    FreeTowerWeightOneDimension p G r := by
  constructor
  · intro H hF T δ V hS hD hV ⟨u, hu, hi⟩
    obtain ⟨Ω, _, _, _, _, m, θ, hθ, w, Y, a, b, c⟩ := H ⟨V, hV⟩ T ⟨u 0, hu 0, by
      by_contra h
      exact one_ne_zero (congrFun (hi 1 fun v hv => by simpa using not_not.1 fun e => h ⟨v, hv, e⟩) 0)⟩ hF hS δ hD
    exact ⟨m, fun j => w j, Ω, _, ‹_›, ‹_›, _, θ, Y, fun j => (w j).2, fun u h => (Submodule.mem_span_range_iff_exists_fun _).2 (b u h), hθ,
      Nat.lt_succ_of_le a, fun φ h => let ⟨la, y, hy, e⟩ := c φ h; ⟨y, hy, la, congrFun e⟩⟩
  · intro H V T ⟨u, hu, v, hv, h0⟩ hF hS δ hD
    obtain ⟨m, w, Ω, _, _, _, _, θ, Y, a, b, hθ, c, d⟩ := H hF T δ V hS hD V.isOpen ⟨fun _ => u, fun _ => hu, fun c h => funext fun i => by
      obtain rfl := Subsingleton.elim i 0
      simpa [h0] using h v hv⟩
    exact ⟨Ω, _, ‹_›, ‹_›, _, m, θ, hθ, fun j => ⟨w j, a j⟩, Y, Nat.le_of_lt_succ c,
      fun u h => (Submodule.mem_span_range_iff_exists_fun _).1 (b u h), fun φ h => let ⟨y, hy, la, e⟩ := d φ h; ⟨la, y, hy, funext e⟩⟩

theorem allExactCocycle_of_allTowerSection (hSCH : allFreeProPSchreier) (hMAT : allFreeGroupClasses) (hSEC : allTowerSection) : allExactCocycle := by
  classical
  intro p _ G _ _ _ _ _ _ r hF T δ V hS hD hV ⟨u0, hu0, hi⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hF' := (hSCH p G r hF).2.2 V hV
  have h0 : ¬ ∀ v ∈ V, u0 0 v = 0 := fun h => one_ne_zero (congrFun (hi 1 fun v hv => by simpa using h v hv) 0)
  obtain ⟨G1, H0, ρ1, ρ, s, hA, hs, h1, h2, h3, hW⟩ := hSEC p V _ hF' (towerRestrict T V hV) ∅ (st_towerRestrict hV p hS)
  have wt : ∀ w : G → ℂ_[p], HasWeightOneOn p T V w ↔ W1 p ρ1 fun v => w v.1 := fun w => (weight_iff_towerRestrict p hV T w).trans (hW _).symm
  obtain ⟨h, m, ab0, c, Ω, _, _, _, _, θ, Y, hab, hc, hsp, hθ, hY, hM⟩ := hMAT p V _ hF' G1 H0 ρ1 ρ hA h1 h2 h3
    ⟨_, (wt _).1 (hu0 0), fun e => h0 fun v hv => congrFun e ⟨v, hv⟩⟩
  obtain ⟨ab, rfl⟩ : ∃ ab : G → Fin h → ℤ_[p], ab0 = fun v => ab v.1 :=
    ⟨Function.extend Subtype.val ab0 0, funext fun v => (Subtype.val_injective.extend_apply _ _ v).symm⟩
  have hw : ∀ j, HasWeightOneOn p T V fun v => form (c j) (ab v) := fun j => (wt _).2 (hc j)
  have sp : ∀ u, HasWeightOneOn p T V u → ∃ a : Fin m → Qb p, ∑ j, a j • δ V (fun v => form (c j) (ab v)) = δ V u := fun u hu =>
    (hsp _ ((wt u).1 hu)).imp fun a e => (form_eq_sum_smul_of_eq_sum hD hV hw hu a fun v hv => e ⟨v, hv⟩).symm
  obtain ⟨T1, i, R, u, hQ, hu, hg⟩ := (hD V hV).2
  choose g hg hδ using fun j => hg h (c j) ab (fun l => ⟨continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 (hab l).1),
    fun x hx y hy => (hab l).2 ⟨x, hx⟩ trivial ⟨y, hy⟩ trivial⟩) (hw j)
  have g0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha⟩ := sp _ (hu0 0)
    exact h0 (((hD V hV).1 _ (hu0 0)).2.1.1 (by simp [← ha, hδ]))
  obtain ⟨b, hb⟩ := Function.ne_iff.1 g0
  let e : T1.KK ≃ₐ[Qb p] T.KK := AlgEquiv.ofBijective i ⟨i.toRingHom.injective, fun y => (hQ.2 y).2 fun v hv => by
    rw [show v = 1 from hv]; simp⟩
  obtain ⟨Φ, B, f1, f2, f3⟩ := exists_exact_cocycle hA.1 hs (transportPresentation (T' := towerRestrict T V hV) R e hQ.1)
  have key := @hM R.M R.iF R.iR R.iD R.iA R.iS Φ B _ g f1 f2 (fun γ _ => congrArg (fun v : V => ab v.1) (f3 γ).symm) hg g0
  refine ⟨m, _, Ω, _, ‹_›, ‹_›, _, θ, Y.image fun t j => t.1 j b, hw, fun u h => (Submodule.mem_span_range_iff_exists_fun _).2 (sp u h), hθ,
    Finset.card_image_le.trans_lt hY, fun φ hφ => ⟨_, Finset.mem_image_of_mem _ (key (φ.comp (i.comp R.j)) ?_), φ (i (R.j (g b)) * u), fun j => ?_⟩⟩
  · simp only [hδ, map_mul, ← mul_assoc, ← Finset.sum_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right ((map_ne_zero φ).2 hu)
  · show _ = _ * φ (i (R.j (g j / g b)))
    rw [hδ, ← map_mul, mul_right_comm, ← map_mul, ← map_mul, mul_div_cancel₀ _ hb]
end ProPGrothendieck.FreeGroupTowers
