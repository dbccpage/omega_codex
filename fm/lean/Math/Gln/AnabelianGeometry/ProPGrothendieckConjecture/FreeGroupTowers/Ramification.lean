import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LevelGenusBound

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

example (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ) :
    (∀ (T : BranchedGaloisCover k G) (_ : k →+* Qb p), (∀ N : OpenSubgroup G, ∃ (V : OpenNormalSubgroup G) (m : ℕ), IsFunctionFieldOfGenus k (fx k T.af V.toSubgroup) m ∧
      V.toSubgroup ≤ N.toSubgroup ∧ 2 * m ≤ V.toSubgroup.index * (r - 1) + 2) → Fr p G r →
      ∃ (S : Finset (Place k T.KK)) (n : ℕ), 0 < S.card ∧ 2 * n + S.card - 1 ≤ r ∧ IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧
        ∀ O, (∀ O0 ∈ S, ∀ f, ¬ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) → ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) ↔ LowGenusFreeTowerIsMaximal p k G r := by
  constructor
  · rintro h hF ⟨ι⟩ T hc
    obtain ⟨S, n, b, c, a, d⟩ := h T ι (fun N => by
      obtain ⟨V, x, y, z, m, v, w⟩ := hc N.toSubgroup N.isOpen
      exact ⟨⟨⟨V, y⟩, z⟩, m, w, x, v⟩) hF
    refine ⟨n, S, a, Finset.card_pos.1 b, by omega, fun O f e hf => ?_⟩
    by_contra q
    push Not at q
    exact e (d O q f hf)
  · intro h T ι hc hF
    obtain ⟨n, S, a, b, c, d⟩ := h hF ⟨ι⟩ T fun N hN => by
      obtain ⟨V, m, w, x, v⟩ := hc ⟨N, hN⟩
      exact ⟨V.toSubgroup, x, V.isOpen, inferInstance, m, v, w⟩
    refine ⟨S, n, b.card_pos, by omega, a, fun O hO f hf => ?_⟩
    by_contra e
    obtain ⟨O0, h0, g, hg⟩ := d O f e hf
    exact hO O0 h0 g hg

theorem two_mul_genus_add_le_of_riemannHurwitz {r g0 g' m d s : ℕ} (hm : 0 < m) (h1 : 2 * g' ≤ m * r + 1 + 1)
    (h3 : 2 * (g' : ℤ) - 2 + s = m * (2 * (g0 : ℤ) - 2 + d)) (h4 : s * (d + 1) ≤ d * m) : 2 * g0 + d ≤ r + 1 + 1 := by
  have hs : s < m := by
    by_contra hc
    have := Nat.mul_le_mul_right (d + 1) (not_lt.1 hc)
    nlinarith
  have h5 : 2 * (g0 : ℤ) - 2 + d < r + 1 := by
    have h1' : 2 * (g' : ℤ) ≤ m * r + 1 + 1 := by exact_mod_cast h1
    have hs' : (s : ℤ) < m := by exact_mod_cast hs
    have hm'' : (0 : ℤ) < m := by exact_mod_cast hm
    apply lt_of_mul_lt_mul_left _ hm''.le
    nlinarith
  omega

theorem allRamificationBound_of_schreier (hSCH : allFreeProPSchreier) (hISO : allFreeTowerIsomorphism) : allRamificationBound := by
  classical
  intro p _ k _ _ _ G _ _ _ _ _ _ r hF hι T hlow
  obtain ⟨g0, hg0⟩ := T.curveCondition
  obtain ⟨S0, hS0⟩ := T.ram
  obtain ⟨-, hdn, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af _ T.lin (fix_fixedField_top T)
  choose dn hdn using hdn
  let R : Place k (fx k T.af ⊤) → Prop := fun W => ∃ (O : Place k T.KK) (x : G),
    O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 ∧ x ≠ 1 ∧ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af x O O
  let S : Finset (Place k (fx k T.af ⊤)) := (S0.image dn).filter R
  have hSR : ∀ W, W ∈ S ↔ R W := fun W => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => by
    refine Finset.mem_filter.2 ⟨?_, h⟩
    obtain ⟨O, x, e, hx, hO⟩ := h
    obtain ⟨O0, h0, f, hf⟩ := hS0 O x hx hO
    refine Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩
    rw [← hdn O0, ← e]
    exact (horb _ _).2 ⟨f, hf⟩⟩
  have hch : ∀ W : S, R W := fun W => (hSR _).1 W.2
  choose up x hup hx1 hxm using hch
  have hcov : ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ Finset.univ.image up, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O := fun O d hd hO => by
    have hm : dn O ∈ S := (hSR _).2 ⟨O, d, hdn O, hd, hO⟩
    refine ⟨up ⟨_, hm⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (horb _ _).1 ?_⟩
    rw [hup, hdn]
  have hcard : (Finset.univ.image up).card ≤ S.card := Finset.card_image_le.trans (by simp)
  obtain ⟨N, hNo, -, -, hNx⟩ := ram_open x (fun W h => hx1 W ((hSCH p G r hF).1 _ h)) S.card ⊤ isOpen_univ
  obtain ⟨V, hVN, hVo, hVn, n, hn, hGn⟩ := hlow N hNo
  have : Finite (G ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm : 0 < V.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨n', A, _, u, hn', hRH, -, hc, hu⟩ := riemannHurwitz_level_orbits T g0 hg0 S (fun O W e hW f hf => by
    by_contra h1
    exact hW ((hSR W).2 ⟨O, f, e, h1, hf⟩)) V hVo
  obtain rfl : n' = n := ((gn_holds₂ k _ _ _ hGn).1 (RingEquiv.refl k) (RingEquiv.refl _) (fun _ => rfl) n').1 hn'
  have hc' : ∀ s : A, ∃ (W : S) (f : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f (up W) (u s) := fun s => by
    obtain ⟨W, hW, e⟩ := hc s
    exact ⟨⟨W, hW⟩, (horb _ _).1 (by rw [hup, e])⟩
  choose c f hf using hc'
  have hcnt := ram_count V x S.card (fun i j j' h => hNx i j j' (hVN h)) c f (fun s t a a' e hv => by
    have h2 := hf t
    rw [← e] at h2
    exact hu s t _ hv (ram_mul (ram_inv (ram_mul (ram_pow (hxm _) a) (hf s))) (ram_mul (ram_pow (hxm _) a') h2)))
  rw [Nat.card_eq_finsetCard] at hcnt
  have h2 := hF.2.2.1
  have key := two_mul_genus_add_le_of_riemannHurwitz hm hn hRH hcnt
  refine ⟨g0, Finset.univ.image up, hg0, ?_, by omega, hcov⟩
  by_contra he
  have h3 := hISO p k G r hF hι T V n' (fun O d hO => by
    by_contra hd
    obtain ⟨O0, h0, -⟩ := hcov O d hd hO
    exact he ⟨O0, h0⟩) hVo hn'
  have h4 : 0 < V.index * (r - 1) := Nat.mul_pos hm (by omega)
  simp only [rk] at h3 hn
  omega
end ProPGrothendieck.FreeGroupTowers
