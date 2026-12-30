import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.Functoriality.SmallRank.Parts.Part03
noncomputable section
namespace ArtinSoluble.D.Local
open PadicHodge (Γ Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p}

theorem exists_global {w : Place p} {loc : Γ p →ₜ* 𝔾 p} (h : IsLoc w loc) {F : LimitField p}
    (hF : IsFixedField F.toSubgroup) {H : Subgroup (Γ p)} (hH : ∀ s, s ∈ H ↔ loc s ∈ F)
    (f : H →* Multiplicative (ZMod p)) (o : IsOpen (f.ker : Set H)) :
    ∃ ξ : F.toSubgroup →* Multiplicative (ZMod p), IsOpen (ξ.ker : Set F.toSubgroup) ∧
      (∀ x : F.toSubgroup, toAbsoluteGalois p x = 1 → ξ x = 1) ∧ ∀ s : H, ξ ⟨loc s, (hH s).1 s.2⟩ = f s := by
  classical
  obtain ⟨M, oM, eM⟩ := R.Setting.Aux.exists_comap hF
  obtain ⟨k, fd, rfl⟩ := GQ.exists_field oM
  have m : ∀ g, toAbsoluteGalois p g ∈ CharactersWithLocalConditions.Gal k ↔ g ∈ F := SetLike.ext_iff.1 eM
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨v, -, hD, -⟩ := h.exists_inducedPlace
  simp only [QPlace.D_eq] at hD
  let r := (toAbsoluteGalois p).comp loc
  let e : H ≃* AutomorphyLiftingStatement.loc k v.ideal := .ofBijective ((r.toMonoidHom.comp H.subtype).codRestrict (AutomorphyLiftingStatement.loc k v.ideal)
    fun s => ⟨(hD _).2 ⟨s, rfl⟩, (m _).2 ((hH s).1 s.2)⟩)
    ⟨fun _ _ e => Subtype.ext (h.toGQ_loc_injective congr($e.1)), by
      rintro ⟨x, a, b⟩; obtain ⟨s, rfl⟩ := (hD x).1 a; exact ⟨⟨s, (hH s).2 ((m _).1 b)⟩, rfl⟩⟩
  obtain ⟨O, oO, hO⟩ := (((map_continuous r).isClosedEmbedding h.toGQ_loc_injective).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal).isOpen_iff.1 o
  obtain ⟨N₀, f₀, h₀⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb O).1 (oO.mem_nhds (by simpa using hO.ge f.ker.one_mem))
  obtain ⟨ξ, N, fN, hN, -, hξ⟩ := PolarisedDeformation.hg.grunwald_character_trivial_at_real_places k hp.out {v.ideal} (by simp [PolarisedDeformation.GreenbergWilesCohomology.Reps, v.isMaximal])
    (Function.update 1 v.ideal (f.comp e.symm.toMonoidHom)) (fun _ => N₀) (fun _ => f₀) (by
      intro Q hQ g hg
      obtain rfl := Finset.mem_singleton.1 hQ
      obtain ⟨s, rfl⟩ := e.surjective g
      simpa using (Set.ext_iff.1 hO s).1 (h₀ hg))
  refine ⟨ξ.comp (((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => (m _).2 x.2),
    Subgroup.isOpen_mono (H₁ := N.fixingSubgroup.comap ((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)))
      (fun x hx => hN _ hx) (N.fixingSubgroup_isOpen.preimage ((toAbsoluteGalois p).continuous.comp continuous_subtype_val)),
    fun x hx => hN _ (show toAbsoluteGalois p x ∈ _ from hx ▸ one_mem _), fun s => ?_⟩
  exact (hξ _ (Finset.mem_singleton_self _) (e s)).trans (by simp)

structure Nonsplit (L L' : D.TotallyRealLayer) : Prop where
  step : IsStep L.F L'.F
  degree : (L'.H 1).relIndex (L.H 1) = p

theorem Nonsplit.le {L L' : D.TotallyRealLayer} (h : Nonsplit L L') : L'.H 1 ≤ L.H 1 := fun _ k => ⟨k.1, h.step.galois.1 k.2⟩

theorem index_ker {G : Type} [Group G] (f : G →* Multiplicative (ZMod p)) {g : G} (h : f g ≠ 1) : f.ker.index = p :=
  (hp.out.eq_one_or_self_of_dvd _ (by simpa [Subgroup.index_ker] using f.range.card_subgroup_dvd_card)).resolve_left
    fun e => h ((Subgroup.index_eq_one.1 e).ge (Subgroup.mem_top g))

theorem exists_step (L : D.TotallyRealLayer) {μ} (h : P.IsChar (L.H 1) μ) (ord : ∀ s ∈ L.H 1, μ s ^ p = 1)
    {s} (hs : s ∈ L.H 1) (ne : μ s ≠ 1) : ∃ L', Nonsplit L L' ∧ ∀ s ∈ L'.H 1, μ s = 1 := by
  let e : rootsOfUnity p (Qp p) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq (p := p) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) (by simp)
  obtain ⟨f, hf⟩ : ∃ f : L.H 1 →* Multiplicative (ZMod p), ∀ s, f s = 1 ↔ μ s = 1 :=
    ⟨e.toMonoidHom.comp ((P.PadicPeriodWeights.hom h).toMonoidHom.codRestrict _ fun s => ord s s.2),
      fun s => e.map_eq_one_iff.trans Subtype.ext_iff⟩
  have := P.PadicPeriodWeights.compactSpace (isOpen_H L 1)
  have o := (P.isOpen_ker_and_finite_order_of_padicLog (P.PadicPeriodWeights.hom h) fun s =>
    have f := Units.isOfFinOrder_val.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.out.pos, ord s s.2⟩)
    (P.padicLogarithm_eq_zero_iff f.norm_eq_one).2 f).1
  have mH : ∀ (L : D.TotallyRealLayer) s, s ∈ L.H 1 ↔ D.loc s ∈ L.F := fun L s => by simp [mem_H_iff]
  obtain ⟨ξ, oξ, fix, hξ⟩ := exists_global D.isLoc (F_fixed L) (mH L) f (by convert o using 1; exact Set.ext hf)
  let F' : LimitField p := ⟨ξ.ker.map (Subgroup.subtype _), L.F.isOpen.isOpenMap_subtype_val _ oξ⟩
  have m : ∀ x : L.F.toSubgroup, x.1 ∈ F' ↔ ξ x = 1 := fun x => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
  have st : IsStep L.F F' := ⟨⟨Subgroup.map_subtype_le _, by
      rintro g hg _ ⟨x, hx, rfl⟩; exact ⟨_, ξ.normal_ker.conj_mem x hx ⟨g, hg⟩, rfl⟩⟩,
    (congrArg Subgroup.index (Subgroup.ext m)).trans (index_ker ξ ((hξ ⟨s, hs⟩).trans_ne (mt (hf _).1 ne))),
    fun g hg => (m ⟨g, F_fixed L g hg⟩).2 (fix _ hg)⟩
  let L' : D.TotallyRealLayer := ⟨F', L.reach.tail st⟩
  have m' : ∀ s : L.H 1, s.1 ∈ L'.H 1 ↔ f s = 1 := fun s => by rw [mH L', ← hξ, ← m]
  have n : Nonsplit L L' :=
    ⟨st, (congrArg Subgroup.index (Subgroup.ext m')).trans (index_ker f (mt (hf ⟨s, hs⟩).1 ne))⟩
  exact ⟨L', n, fun s hs => (hf ⟨s, n.le hs⟩).1 ((m' _).1 hs)⟩

theorem exists_tower (L : D.TotallyRealLayer) {μ} (h : P.IsChar (L.H 1) μ) {m : ℕ} (ord : ∀ s ∈ L.H 1, μ s ^ p ^ m = 1) :
    ∃ L', Relation.ReflTransGen Nonsplit L L' ∧ L'.H 1 ≤ L.H 1 ∧ Set.EqOn μ 1 (L'.H 1) := by
  induction m generalizing L with
  | zero => exact ⟨L, .refl, le_rfl, fun s hs => by simpa using ord s hs⟩
  | succ m ih =>
    by_cases! k : ∀ s ∈ L.H 1, μ s ^ p ^ m = 1
    · exact ih L h k
    obtain ⟨s, hs, ne⟩ := k
    obtain ⟨L₁, n, k⟩ := exists_step L (μ := fun s => μ s ^ p ^ m)
      ⟨fun a ha b hb => by simp only [h.1 a ha b hb, mul_pow], h.2.pow _⟩
      (fun s hs => by rw [← pow_mul]; exact ord s hs) hs ne
    obtain ⟨L', r, le, e⟩ := ih L₁ ⟨fun a ha b hb => h.1 a (n.le ha) b (n.le hb), h.2.mono n.le⟩ k
    exact ⟨L', r.head n, le.trans n.le, e⟩

end ArtinSoluble.D.Local
