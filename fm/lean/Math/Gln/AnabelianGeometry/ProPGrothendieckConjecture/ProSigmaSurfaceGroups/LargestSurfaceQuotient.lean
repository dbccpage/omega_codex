import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)

abbrev b1_R (G : Type) [Group G] (g : ℕ) : Type := {r : (Fin g → G) × (Fin g → G) // ProPGrothendieck.rel r.1 r.2 = 1}

theorem b1_card (G : Type) [CommGroup G] (g : ℕ) : Nat.card (b1_R G g) = Nat.card G ^ g * Nat.card G ^ g := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun r => by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    rw [mul_comm (r.1 j) (r.2 j)]
    group), Nat.card_prod, Nat.card_fun, Nat.card_fin]

section
variable {P : Set ℕ} {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F] {g g' : ℕ}
  {α β : Fin g → F} {α' β' : Fin g' → E}
theorem b1_ext (h : proPSurfacePresentation P α β) {G : Type} [Group G] [Finite G] (hP : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) (t1 t2 : F →* G)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (ha : t1 ∘ α = t2 ∘ α) (hb : t1 ∘ β = t2 ∘ β) : t1 = t2 :=
  (h.2 G hP _ _ (by rw [rel_comp_map, h.1, map_one])).unique ⟨h1, ha, hb⟩ ⟨h2, rfl, rfl⟩

theorem b1_inj (h : proPSurfacePresentation P α β) (h' : proPSurfacePresentation P α' β') (q : E →* F) (hq : Continuous q) (hs : Function.Surjective q)
    (G : Type) [Group G] [Finite G] (hP : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) : ∃ u : b1_R G g → b1_R G g', Function.Injective u ∧
      ∀ r, ∃ t : F →* G, IsLocallyConstant t ∧ t.comp q ∘ α' = (u r).1.1 ∧ t.comp q ∘ β' = (u r).1.2 := by
  choose T h0 ha hb using fun r : b1_R G g => (h.2 G hP r.1.1 r.1.2 r.2).exists
  refine ⟨fun r => ⟨((T r).comp q ∘ α', (T r).comp q ∘ β'), by rw [rel_comp_map, h'.1, map_one]⟩, fun r r' e => ?_,
    fun r => ⟨T r, h0 r, rfl, rfl⟩⟩
  have e3 := b1_ext h' hP ((T r).comp q) ((T r').comp q) ((h0 r).comp_continuous hq) ((h0 r').comp_continuous hq)
    (congrArg (fun w : b1_R G g' => w.1.1) e) (congrArg (fun w : b1_R G g' => w.1.2) e)
  have e4 : T r = T r' := (MonoidHom.cancel_right hs).1 e3
  exact Subtype.ext (Prod.ext (by rw [← ha, ← ha, e4]) (by rw [← hb, ← hb, e4]))

theorem b1_le {p : ℕ} [hp : Fact p.Prime] (hm : p ∈ P) (h : proPSurfacePresentation P α β) (h' : proPSurfacePresentation P α' β') (q : E →* F) (hq : Continuous q)
    (hs : Function.Surjective q) : g ≤ g' := by
  have hc : Nat.card (Multiplicative (ZMod p)) = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨u, hu, -⟩ := b1_inj h h' q hq hs (Multiplicative (ZMod p)) fun l hl hd => by
    rw [hc] at hd
    rwa [(Nat.prime_dvd_prime_iff_eq hl hp.out).1 hd]
  have h1 := Nat.card_le_card_of_injective u hu
  rw [b1_card, b1_card, ← pow_add, ← pow_add, hc, Nat.pow_le_pow_iff_right hp.out.one_lt] at h1
  omega
end

theorem b1_gen {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} {P : Set ℕ} (hC : Cv L C)
    {p : ℕ} [Fact p.Prime] (hm : p ∈ P) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {n g : ℕ}
    (hn : IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) n) [Group Q] [TopologicalSpace Q] [T2Space Q] {a b : Fin g → Q} (hS : proPSurfacePresentation P a b)
    {h : Ge L →* Q} (hc : Continuous h) (hs : Function.Surjective h) (hin : NuS L ∅ P ≤ h.ker) : g = n ↔ h.ker ≤ NuS L ∅ P := by
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨E, _, _, _, _, α, β, π, h', πc, πs, πk⟩ := exists_proP_surface_quotient_ker_NuS P hC hι hn
  obtain ⟨q, hq, hqπ⟩ := as_lift π h πc πs hc fun γ e => hin (πk.le e)
  have hqs : Function.Surjective q := fun y => by
    obtain ⟨δ, rfl⟩ := hs y
    exact ⟨π δ, hqπ δ⟩
  refine ⟨fun hg γ hγ => Subgroup.mem_sInf.2 fun N hN => ?_, fun hk => le_antisymm (b1_le hm hS h' q hq hqs) ?_⟩
  · subst hg
    have := hN.1
    have : Finite (Ge L ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
    have : DiscreteTopology (Ge L ⧸ N) := QuotientGroup.discreteTopology hN.2.1
    obtain ⟨t0, ht0, ht0π⟩ := as_lift π (QuotientGroup.mk' N) πc πs QuotientGroup.continuous_mk fun δ e =>
      (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (πk.le e) N hN)
    obtain ⟨u, hu, hut⟩ := b1_inj hS h' q hq hqs (Ge L ⧸ N) hN.2.2.1
    obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.1 hu ⟨(t0 ∘ α, t0 ∘ β), by rw [rel_comp_map, h'.1, map_one]⟩
    obtain ⟨t, k0, ka, kb⟩ := hut r
    rw [hr] at ka kb
    have e := b1_ext h' hN.2.2.1 (t.comp q) t0 (k0.comp_continuous hq) ((IsLocallyConstant.iff_continuous _).2 ht0) ka kb
    have h1 := ht0π γ
    rw [← e, MonoidHom.comp_apply, hqπ, MonoidHom.mem_ker.1 hγ, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 h1.symm
  · obtain ⟨r, hr, hrπ⟩ := as_lift h π hc hs πc fun γ e => πk.ge (hk e)
    refine b1_le hm h' hS r hr fun y => ?_
    obtain ⟨δ, rfl⟩ := πs y
    exact ⟨h δ, hrπ δ⟩

theorem b1_of (r : ProSigmaQuotientTowers) : B1 := by
  intro p _ P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h hp hm hC hS hc hs hk _
  have H : CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧
      ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P :=
    have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
    have : IsAlgClosed (algebraicClosure K Ω) := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
    (r K Ω L C hC P Q h hc hs hk).1
  refine ⟨H.1, H.2.1, ⟨hp, hm, hS, H.2.2⟩, fun {_ _} => ⟨(r K Ω L C hC P Q h hc hs hk).2.1, fun hι T e hT => ?_⟩⟩
  obtain ⟨⟨n, hn⟩, -⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨hf, hu⟩ := (r K Ω L C hC P Q h hc hs hk).2.2 T e hT
  have hg : ∀ m, IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af ⊤) m ↔ m = n := by
    let φ := ((IntermediateField.equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (IntermediateField.equivOfEq hf)).symm
    exact (genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes
  have key := b1_gen hC hm hι hn (show proPSurfacePresentation P a b from hS.2) hc hs
  exact ⟨fun H => le_antisymm ((key (hu.1 H.2)).1 ((hg g).1 H.1)) (hu.1 H.2),
    fun H => ⟨(hg g).2 ((key H.ge).2 H.le), hu.2 H.ge⟩⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
