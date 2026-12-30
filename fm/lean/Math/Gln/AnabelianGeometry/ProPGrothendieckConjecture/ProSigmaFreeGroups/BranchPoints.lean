import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

theorem free_quotient_rank_le {p : ℕ} [Fact p.Prime] {k M Ω F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω]
    [Algebra M Ω] [IsAlgClosed Ω] (hA : Algebra.IsAlgebraic M Ω) [Group F] [TopologicalSpace F] [T2Space F]
    (hι : Nonempty (k →+* Qb p)) {n r : ℕ} (hn : IsFunctionFieldOfGenus k M n) {e} (hF : FreeSys p (⊤ : Subgroup F) r e) (S : Finset (Place k M))
    (π : (Ω ≃ₐ[M] Ω) →* F) (hc : Continuous π) (hs : Function.Surjective π) (hin : ∀ γ, FixesMaxProPUnramifiedExtension p S γ → π γ = 1) :
    r ≤ 2 * n + (S.card - 1) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨E, _, _, _, _, π0, α, β, x, hπ, h'⟩ := exists_grp_and_pre p hA hι hn S
  obtain ⟨q, hq, o⟩ := as_lift π0 π hπ.1 hπ.2.1 hc fun γ h => hin γ ((hπ.2.2 γ).1 h)
  let u : locallyConstantMonoidHom F (Multiplicative (ZMod p)) → locallyConstantMonoidHom E (Multiplicative (ZMod p)) := fun t => ⟨t.1.comp q, t.2.comp_continuous hq⟩
  have hu : Function.Injective u := fun t t' w => Subtype.ext (MonoidHom.ext (hs.forall.2 fun γ =>
    o γ ▸ DFunLike.congr_fun (congrArg Subtype.val w) (π0 γ)))
  have h1 := Nat.card_le_card_of_injective _ ((generatorValues_injective₂ h' as_zmodp).comp hu)
  rwa [Nat.card_eq_of_bijective _ (bijective_locallyConstantMonoidHom_of_freeSys hF as_zmodp), natCard_pi_prod_pi_prod_pi, Nat.card_fun, Nat.card_fin,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt] at h1

theorem typ_holds : MaximalTowerBranchPoints := by
  classical
  rintro p _ k _ _ _ G _ _ _ _ _ _ r T hF hι ⟨n, S0, hn, hne, hb, hS0⟩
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
  have hup0 : S.card ≤ S0.card := (Finset.card_filter_le _ _).trans Finset.card_image_le
  have h0 := hne.card_pos
  have h2 := hF.2.2.1
  have hS : S.Nonempty := by
    by_contra he
    have h3 := aISO_holds p k G r hF hι T ⊤ n (fun O d hO => by
      by_contra hd
      exact he ⟨dn O, (hSR _).2 ⟨O, d, hdn O, hd, hO⟩⟩) isOpen_univ hn
    simp only [rk, Subgroup.index_top] at h3
    omega
  have h4 := hS.card_pos
  obtain ⟨-, hP, -, e, he⟩ := hF
  obtain ⟨A⟩ := rep_ex T
  obtain ⟨S', c, h⟩ := rep_unr p A hP _ hcov
  simp only [fixesMaxProPUnramifiedOutside_iff₃] at h
  have l := free_quotient_rank_le inferInstance hι ⟨_, A.iD, A.iS, rfl⟩ he S' A.π A.cont A.surj h
  rw [rep_gen A hn] at l
  refine ⟨n, S, hn, hS, by omega, fun O W hW => ?_⟩
  have e1 : O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 := by
    ext z
    exact (hW z).symm
  refine (hSR W).trans ⟨fun ⟨O', d, e2, hd, hO⟩ => ?_, fun ⟨d, hd, hO⟩ => ⟨O, d, e1, hd, hO⟩⟩
  obtain ⟨f, hf⟩ := (horb O' O).1 (e2.trans e1.symm)
  refine ⟨_, fun w => hd ?_, ram_mul (ram_inv hf) (ram_mul hO hf)⟩
  exact conj_eq_one_iff.1 w

example : (∀ (p : ℕ) [Fact p.Prime] (k F : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (_ : k →+* Qb p) (r m c : ℕ) (T : BranchedGaloisCover k F)
    (B : Finset (Place k T.KK)), Fr p F r → IsFunctionFieldOfGenus k (fx k T.af ⊤) m → B.card = c + 1 → 2 * m + c ≤ r →
    (∀ g O, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O O → g = 1 ∨ ∃ f, ∃ O0 ∈ B, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) →
    ∃ (S : Finset (Place k (fx k T.af ⊤))) (n d : ℕ), S.card = d + 1 ∧ 2 * n + d = r ∧ IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧
      ∀ (W : Place k (fx k T.af ⊤)) (O : Place k T.KK), O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 →
        (W ∉ S ↔ ∀ g, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O O → g = 1)) ↔ MaximalTowerBranchPoints := by
  have key : ∀ {F : Type} [One F] {a : Prop} {b : F → Prop}, (¬ a ↔ ∀ g, b g → g = 1) ↔ (a ↔ ∃ g, g ≠ 1 ∧ b g) := by
    intro F _ a b
    rw [← not_iff_not (a := a)]
    refine iff_congr Iff.rfl ⟨fun h ⟨g, x, y⟩ => x (h g y), fun h g y => by_contra fun x => h ⟨g, x, y⟩⟩
  constructor
  · rintro H p _ k _ _ _ F _ _ _ _ _ _ r T hF ⟨ι⟩ ⟨m, B, g, h, i, j⟩
    have := h.card_pos
    obtain ⟨S, n, d, a, b, c, e⟩ := H p k F ι r m (B.card - 1) T B hF g (by omega) (by omega) fun g O m =>
      or_iff_not_imp_left.2 fun o => let ⟨x, y, z, w⟩ := j O g o m; ⟨z, x, y, w⟩
    exact ⟨n, S, c, Finset.card_pos.1 (by omega), by omega, fun O W hW => key.1 (e W O (by ext z; exact (hW z).symm))⟩
  · intro H p _ k F _ _ _ _ _ _ _ _ _ ι r m c T B hF g h i j
    obtain ⟨n, S, a, b, d, e⟩ := H p k F r T hF ⟨ι⟩ ⟨m, B, g, Finset.card_pos.1 (by omega), by omega, fun O g o m =>
      let ⟨x, y, z, w⟩ := (j g O m).resolve_left o; ⟨y, z, x, w⟩⟩
    have := b.card_pos
    exact ⟨S, n, S.card - 1, by omega, by omega, a, fun W O hW => key.2 (e O W fun z => by rw [← hW]; rfl)⟩
end ProPGrothendieck.ProSigmaFreeGroups
