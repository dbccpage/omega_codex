import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.TransposedModels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups

open Function Topology

namespace ArtinSoluble.Model

open Net

variable {p : ℕ} {X X' σ : Type} [AddCommGroup X] [AddCommGroup X'] {S Z : Set (Place p)}

theorem continuous_epsMod [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {ε : G →* ℤ_[p]ˣ} (hε : Continuous ε)
    (k : ℕ) : Continuous (epsMod ε k) := IsLocallyConstant.continuous <|
  (IsLocallyConstant.iff_eventually_eq _).2 fun t => (isCont_self_iff.1
    (IsCont.padic (A := ℤ_[p]) PadicInt.p_nonunit (.id _) (Units.continuous_val.comp hε)) k t).mono fun g h => by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff] at h
      exact h

theorem StageDual.card_eq [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {ε : G →* ℤ_[p]ˣ} {H : Subgroup G}
    {s : Stage H} {π : Representation ℤ G X} {π' : Representation ℤ G X'} {B} (h : StageDual ε s π π' B) :
    Nat.card X = Nat.card X' := by
  have := h.left.finite
  have := h.right.finite
  have := (dualises _).finite h.left.torsion
  have := (dualises _).finite h.right.torsion
  exact le_antisymm ((Nat.card_le_card_of_injective B ((injective_iff_map_eq_zero _).2 fun x a =>
      h.sepLeft x (DFunLike.congr_fun a))).trans (dualises _ _ h.right.torsion).le)
    ((Nat.card_le_card_of_injective B.flip ((injective_iff_map_eq_zero _).2 fun x a =>
      h.sepRight x (DFunLike.congr_fun a))).trans (dualises _ _ h.left.torsion).le)

section

variable {K : Subgroup (𝔾 p)} {H : Subgroup K} {s : Stage H} {π : Representation ℤ K X}

theorem exists_normal_sub {V : Set K} (h : V ∈ 𝓝 1) : ∃ N : OpenNormalSubgroup (𝔾 p), ∀ g : K, (g : 𝔾 p) ∈ N → g ∈ V := by
  obtain ⟨_, h1, ⟨W, hW, rfl⟩, h2⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h2
  exact ⟨N, fun g hg => h1 (hN hg)⟩

theorem isFin_of_mod (h : s.Mod p π) : DiscreteCohomology.IsFin p π :=
  let ⟨N, hN⟩ := exists_normal_sub s.U.mem_nhds_one
  ⟨h.finite, fun x => ⟨N, fun g hg => h.trivial g (hN g hg) x⟩, _, h.torsion⟩

theorem isCont_iff_smooth [CompactSpace K] {h : K → X} (hh : ∀ a b, h (a * b) = h a + π a (h b)) :
    IsCont ℤ h ↔ ∃ N : OpenNormalSubgroup (𝔾 p), ∀ a u : K, (u : 𝔾 p) ∈ N → h (a * u) = h a := by
  refine isCont_int_iff.trans ⟨fun c => ?_, fun ⟨N, hN⟩ => (IsLocallyConstant.iff_exists_open _).2 fun a => ?_⟩
  · obtain ⟨N, hN⟩ := exists_normal_sub (c.eventually_eq 1)
    exact ⟨N, fun a u hu => by rw [hh, show h u = h 1 from hN u hu, ← hh, mul_one]⟩
  · exact ⟨(fun b : K => ((a⁻¹ * b : K) : 𝔾 p)) ⁻¹' N, N.isOpen.preimage (by fun_prop), by simp,
      fun b hb => by simpa using hN a (a⁻¹ * b) hb⟩

theorem mem_Z1S_iff_isContCocycle_of_compact [CompactSpace K] {h : K → X} : h ∈ Dual.Z1S π S ↔ IsContCocycle ℤ π (inertiaOff K S) h :=
  ⟨fun ⟨⟨⟨N, hN⟩, b⟩, c⟩ => have m := fun x y => b x y trivial trivial
    ⟨m, (isCont_iff_smooth m).2 ⟨N, fun x y => hN x y trivial trivial⟩, fun g ⟨w, hw, hg⟩ => c w hw g hg⟩,
    fun a => let ⟨N, hN⟩ := (isCont_iff_smooth a.mul).1 a.cont
    ⟨⟨⟨N, fun x y _ _ => hN x y⟩, fun x y _ _ => a.mul x y⟩, fun w hw g hg => a.unr g ⟨w, hw, hg⟩⟩⟩

theorem mem_iff_reps (hZ : IsStable K Z) {v : σ → Place p} (hv : IsReps K Z v) (z : Place p) :
    z ∈ Z ↔ ∃ i, ∃ g : K, g • v i = z :=
  ⟨fun h => let ⟨i, g, hg, e⟩ := hv.surj z h; ⟨i, ⟨g, hg⟩, e⟩, fun ⟨i, g, e⟩ => e ▸ hZ g g.2 _ (hv.mem i)⟩

theorem symbols_equiv [CompactSpace K] (hπ : s.Mod p π) (hI : inertiaOff K S ⊆ H) (hZ : IsStable K Z) (hZS : Z ⊆ S)
    (h1 : Z.Nonempty) {v : σ → Place p} (hv : IsReps K S v) {F : Finset σ} (hF : ∀ i, i ∈ F ↔ v i ∈ Z) :
    Nonempty ({b // (Eqns.symbol (inertiaOff K S) Z).Sol ℤ (fun g => π g) b} × X ≃ Dual.Pairs π S v F) := by
  have hr : IsReps K Z fun i : F => v i := ⟨fun i => (hF i).1 i.2, fun z hz => by
    obtain ⟨i, g, hg, rfl⟩ := hv.surj z (hZS hz)
    exact ⟨⟨i, (hF i).2 ((hZ.smul_mem_iff hg).1 hz)⟩, g, hg, rfl⟩, fun i j g hg e => Subtype.ext (hv.inj _ _ g hg e)⟩
  have st : ∀ g : K, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  have cb : ∀ x, IsContCocycle ℤ π (inertiaOff K S) (cobd π x) := fun x => mem_Z1S_iff_isContCocycle_of_compact.1
    ⟨DiscreteCohomology.B1_le_Z1 (isFin_of_mod hπ).smooth ⟨x, fun _ _ => rfl⟩,
      fun w hw g hg => sub_eq_zero.2 (hπ.trivial g (s.le (hI ⟨w, hw, hg⟩)) x)⟩
  obtain ⟨o, -⟩ := hr.surj _ h1.some_mem
  have ho : v o ∈ Z := hr.mem o
  simp only [Eqns.sol_symbol]
  refine ⟨.ofBijective (fun q => ⟨((fun g : K => q.1.1 (v o, g • v o)) + cobd π q.2, fun i => q.1.1 (v i, v o) + q.2),
    add_mem (mem_Z1S_iff_isContCocycle_of_compact.2 (q.1.2.cocycle st ho)) (mem_Z1S_iff_isContCocycle_of_compact.2 (cb _)), fun i g (hg : g • v i = v i) => by
      simp only [Pi.add_apply, q.1.2.cocycle_eq st ho (hr.mem i), hg, cobd_apply, map_add]; abel⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨⟨b, hb⟩, x⟩ ⟨⟨b', hb'⟩, x'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
    obtain rfl : x = x' := by simpa [hb.self, hb'.self] using congrFun e2 o
    obtain rfl : b = b' := hb.ext hb' st ho (congrFun (add_right_cancel e1)) fun z hz => by
      obtain ⟨i, g, rfl⟩ := (mem_iff_reps hZ hr z).1 hz
      exact ⟨g⁻¹, by simpa using congrFun e2 i⟩
    rfl
  · rintro ⟨⟨h, x⟩, hh, hx⟩
    have c : IsContCocycle ℤ π _ h := mem_Z1S_iff_isContCocycle_of_compact.1 hh
    obtain ⟨b, hb, e⟩ := c.exists_symbol cb (mem_iff_reps hZ hr) (fun i j g => hr.inj i j g g.2) x hx
    refine ⟨(⟨b, hb⟩, x o), Subtype.ext (Prod.ext (funext fun g => by simp [e]) (funext fun i => ?_))⟩
    simpa [c.one, eq_sub_iff_add_eq] using e i o 1

variable [Fact p.Prime]

variable (K) in
noncomputable abbrev epsOn : K →* ℤ_[p]ˣ := (eps p).toMonoidHom.comp K.subtype

theorem continuous_epsOn : Continuous (epsOn K) := (eps p).continuous.comp continuous_subtype_val

theorem inertiaOff_le (hS : pPlaces p ⊆ S) (hI : inertiaOff K S ⊆ H) : inertiaOff K S ⊆ ↑(H ⊓ (epsOn K).ker) :=
  fun _ ⟨w, hw, hg⟩ => ⟨hI ⟨w, hw, hg⟩, Place.eps_eq_one_of_mem_I (fun h => hw (hS h)) hg⟩

theorem StageDual.isDual {π' : Representation ℤ K X'} {B} (h : StageDual (epsOn K) s π π' B) : Dual.IsDual π π' B :=
  ⟨⟨.zmod _, fun g x y => (h.equiv g x y).trans (pmul_zmod _ _).symm⟩, isFin_of_mod h.left, isFin_of_mod h.right,
    inferInstance, h.sepLeft, h.sepRight⟩

theorem tate_eq {A R ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing R] [Algebra A R] [Fintype ι]
    [DecidableEq ι] (hp : (p : A) ∈ IsLocalRing.maximalIdeal A) (ρ : MatRep K ι R) (φ : ℤ_[p] →+* A) (g : K) :
    ρ.tate A g = φ (epsOn K g) • (ρ g⁻¹).transpose := by
  rw [MatRep.tate_apply, epsChar_eq hp φ, algebraMap_smul]; rfl

end

variable {K : LimitField p}

theorem bounded_of_primeSet (J : Set K.toSubgroup) (hZ : IsPrimeSet K Z) : (Eqns.symbol J Z).Bounded :=
  let ⟨_, _, hv⟩ := hZ.exists_reps
  Eqns.bounded_symbol J (mem_iff_reps hZ.stable hv)

variable [Fact p.Prime]

section Global

variable {H : Subgroup K.toSubgroup}

theorem finSol_cocycle (hS : IsPrimeSet K S) : FinSol p H (Eqns.cocycle (inertiaOff K.toSubgroup S)) := fun _ _ _ π hπ => by
  simp only [Eqns.sol_cocycle, ← mem_Z1S_iff_isContCocycle_of_compact]
  exact Dual.finite_Z1S (isFin_of_mod hπ) hS

theorem finSol_symbol (hS : IsPrimeSet K S) (hI : inertiaOff K.toSubgroup S ⊆ H) (hZ : IsStable K Z) (hZS : Z ⊆ S)
    (h1 : Z.Nonempty) : FinSol p H (Eqns.symbol (inertiaOff K.toSubgroup S) Z) := fun _ X _ π hπ => by
  classical
  obtain ⟨n, v, hv⟩ := hS.exists_reps
  obtain ⟨e⟩ := symbols_equiv hπ hI hZ hZS h1 hv (F := {i | v i ∈ Z}) (by simp)
  have := hπ.finite
  have := Dual.finite_Z1S (isFin_of_mod hπ) hS
  have := e.finite_iff.2 (((Set.toFinite (Dual.Z1S π S : Set (K.toSubgroup → X))).prod Set.finite_univ).subset
    fun _ h => ⟨h.1, trivial⟩)
  exact @Finite.prod_left _ X this _

theorem counts_cocycle_symbol (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hI : inertiaOff K.toSubgroup S ⊆ H) :
    Counts H (epsOn K.toSubgroup) (Eqns.cocycle (inertiaOff K.toSubgroup S)) (Eqns.symbol (inertiaOff K.toSubgroup S) S) 0
      (K.toSubgroup.index / 2 + 1) := by
  have h1 : S.Nonempty := by
    obtain ⟨v, hv⟩ := QPlace.exists_char_eq (Fact.out : p.Prime)
    exact ⟨Place.ofQ p v, hS.pPlaces_subset ((Place.char_ofSeq _).trans (by rw [hv]; rfl))⟩
  refine ⟨finSol_cocycle hS.1, finSol_symbol hS.1 hI hS.stable le_rfl h1, fun s X X' _ _ π π' B h => ?_⟩
  obtain ⟨n, v, hv⟩ := hS.1.exists_reps
  obtain ⟨e⟩ := symbols_equiv h.right hI hS.stable le_rfl h1 hv (F := ∅ᶜ) (by simp [hv.mem])
  have c := Dual.card_pairs hK hS hv h.isDual (fun w hw g hg => h.left.trivial g (s.le (hI ⟨w, hw, hg⟩))) ∅
  have e' : {x // x ∈ Dual.Z1S π S} ≃ Dual.Pairs π S v ∅ := ⟨fun x => ⟨(x, 0), x.2, by simp⟩, fun x => ⟨x.1.1, x.2.1⟩,
    fun _ => rfl, fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))⟩
  rw [← Nat.card_congr e, ← Nat.card_congr e', Finset.sum_empty, Nat.card_prod, ← h.card_eq] at c
  simp only [Eqns.sol_cocycle, ← mem_Z1S_iff_isContCocycle_of_compact, c]
  ring

theorem counts_H1 [Fintype σ] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hI : inertiaOff K.toSubgroup S ⊆ H)
    (hZ : IsStable K Z) (hZS : Z ⊆ S) (h1 : Z.Nonempty) (h2 : (S \ Z).Nonempty) {v : σ → Place p} (hv : IsReps K Z v) :
    Counts H (epsOn K.toSubgroup) (Eqns.symbol (inertiaOff K.toSubgroup S) Z)
      (Eqns.symbol (inertiaOff K.toSubgroup S) (S \ Z)) (∑ i, Dual.pDeg K (v i)) (K.toSubgroup.index / 2) := by
  classical
  have hZ' := hS.1.diff hZ
  refine ⟨finSol_symbol hS.1 hI hZ hZS h1, finSol_symbol hS.1 hI hZ'.stable (fun _ h => h.1) h2, fun s X X' _ _ π π' B h => ?_⟩
  obtain ⟨n, v', hv'⟩ := hZ'.exists_reps
  have hw : IsReps K S (Sum.elim v v') := by
    refine ⟨Sum.forall.2 ⟨fun i => hZS (hv.mem i), fun i => (hv'.mem i).1⟩,
      fun z hz => Sum.exists.2 ((em (z ∈ Z)).imp (hv.surj z) fun h => hv'.surj z ⟨hz, h⟩), ?_⟩
    rintro (i | i) (j | j) g hg e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [hv.inj i j g hg e]
    · exact ((hv'.mem j).2 (e ▸ hZ g hg _ (hv.mem i))).elim
    · exact ((hZ'.stable g hg _ (hv'.mem i)).2 (e ▸ hv.mem j)).elim
    · rw [hv'.inj i j g hg e]
  obtain ⟨e⟩ := symbols_equiv h.left hI hZ hZS h1 hw (F := Finset.univ.map .inl) (by simp [hv.mem, (hv'.mem _).2])
  obtain ⟨e'⟩ := symbols_equiv h.right hI hZ'.stable (fun _ h => h.1) h2 hw (F := (Finset.univ.map .inl)ᶜ)
    (by simp [hv.mem, (hv'.mem _).2, (hv'.mem _).1])
  have c := Dual.card_pairs hK hS hw h.isDual (fun w hw g hg => h.left.trivial g (s.le (hI ⟨w, hw, hg⟩)))
    (Finset.univ.map .inl)
  rw [← Nat.card_congr e, ← Nat.card_congr e', Finset.sum_map, Nat.card_prod, Nat.card_prod, ← h.card_eq] at c
  have := h.left.finite
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := X)) ((mul_right_comm _ _ _).trans (c.trans (by ring)))

theorem counts_balanced {E : ImagQuad p} (hZ : IsBalanced E K S Z) (hI : inertiaOff K.toSubgroup S ⊆ H) :
    Counts H (epsOn K.toSubgroup) (Eqns.symbol (inertiaOff K.toSubgroup S) Z)
      (Eqns.symbol (inertiaOff K.toSubgroup S) (S \ Z)) (K.toSubgroup.index / 2) (K.toSubgroup.index / 2) := by
  classical
  obtain ⟨n, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hw : IsReps K E.star.P fun i : {i // v i ∈ pPlaces p} => v i := by
    rw [E.star_P]
    refine ⟨fun i => ⟨i.2, (hZ.upper (hv.mem i)).2⟩, fun z hz => ?_, fun i j g hg e => Subtype.ext (hv.inj _ _ g hg e)⟩
    obtain ⟨i, g, hg, rfl⟩ := hv.surj z (hZ.lower hz)
    exact ⟨⟨i, Place.smul_mem_pPlaces.1 hz.1⟩, g, hg, rfl⟩
  have c := counts_H1 (E.complex.mono hZ.le) hZ.level hI hZ.stable (fun _ h => (hZ.upper h).1) (E.nonempty_Pbar.mono hZ.lower)
    (E.P_nonempty.mono fun _ h => ⟨hZ.level.pPlaces_subset (E.P_subset h), fun k => (hZ.upper k).2 h⟩) hv
  suffices K.toSubgroup.index / 2 = ∑ i, Dual.pDeg K (v i) by rwa [← this] at c
  rw [← Subgroup.relIndex_mul_index (show K.toSubgroup ≤ E.E from hZ.le), E.index_eq, Nat.mul_div_cancel _ two_pos]
  refine (E.star.sum_locDeg hZ.le hw).symm.trans ?_
  simp only [Dual.pDeg]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (Finset.filter _ _) (p := fun i => v i ∈ pPlaces p) (by simp)]

end Global

section Local

def invEqns (G : Type) [Group G] : Eqns G Unit := ⟨Set.range fun g => [(1, g, ()), (-1, 1, ())], ∅⟩

theorem sol_invEqns {G A R : Type} [Group G] [TopologicalSpace G] [CommRing A] [CommRing R] [Module A X] [Module R X]
    {π : Representation R G X} {b : Unit → X} : (invEqns G).Sol A (fun g => π g) b ↔ ∀ g, π g (b ()) = b () := by
  simp [Eqns.Sol, invEqns, add_neg_eq_zero]

theorem bounded_invEqns {G : Type} [Group G] [TopologicalSpace G] : (invEqns G).Bounded :=
  ⟨∅, le_rfl, Set.finite_empty, Set.univ, Set.finite_univ, fun _ _ _ _ _ _ _ _ _ h => funext fun t => h t trivial⟩

variable {w : Place p} {H : Subgroup ↥(w.D ⊓ K.toSubgroup)}

theorem exists_extension (s : Stage H) : ∃ (L : LimitField p) (τ : L.toSubgroup → ↥(w.D ⊓ K.toSubgroup)),
    Dual.pDeg L w = Dual.pDeg K w ∧ (∀ g, epsMod (epsOn _) s.k (τ g) = epsMod (epsOn _) s.k g) ∧
    ∀ (X : Type) [AddCommGroup X] (π : Representation ℤ ↥(w.D ⊓ K.toSubgroup) X), s.Mod p π →
      ∃ π₁ : Representation ℤ L.toSubgroup X, (∀ g, π₁ g = π (τ g)) ∧ DiscreteCohomology.IsFin p π₁ ∧
        Nat.card (DiscreteCohomology.Z0 π₁ w.D) = Nat.card {x // (invEqns _).Sol ℤ (fun g => π g) x} ∧
        Nat.card {h // h ∈ DiscreteCohomology.Z1 π₁ w.D ∧ ∀ g : L.toSubgroup, (g : 𝔾 p) ∉ w.D → h g = 0} =
          Nat.card {x // (Eqns.cocycle ∅).Sol ℤ (fun g => π g) x} := by
  classical
  have : CompactSpace ↥(w.D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact
  obtain ⟨N₀, h₀⟩ := exists_normal_sub s.U.mem_nhds_one
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((N₀.isOpen.inter K.isOpen).inter
    ((isOpen_discrete {1}).preimage (continuous_epsMod (ε := (eps p).toMonoidHom) (eps p).continuous s.k)))
    ⟨⟨N₀.one_mem, K.one_mem⟩, map_one _⟩
  let L : LimitField p := ⟨w.D ⊓ K.toSubgroup ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  have hL : L.toSubgroup ≤ K := sup_le inf_le_right fun _ h => (hN h).1.2
  have hD : w.D ⊓ K.toSubgroup ≤ L := le_sup_left
  have : ∀ g : L.toSubgroup, ∃ d : ↥(w.D ⊓ K.toSubgroup), ((d : 𝔾 p) : 𝔾 p ⧸ N.toSubgroup) = (g : 𝔾 p) := fun g => by
    obtain ⟨d, hd, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 g.2
    exact ⟨⟨d, hd⟩, by rw [← e, QuotientGroup.mk_mul_of_mem _ hn]⟩
  clear_value L
  choose τ hτ using this
  refine ⟨L, τ, ?_, fun g => ?_, fun X _ π hπ => ?_⟩
  · simp only [Dual.pDeg, Place.locDeg]
    rw [← Subgroup.inf_relIndex_left, le_antisymm (inf_le_inf_left _ hL) (le_inf inf_le_left hD), Subgroup.inf_relIndex_left]
  · exact (MonoidHom.eq_iff (epsMod (eps p).toMonoidHom s.k)).2 (hN (QuotientGroup.eq.1 (hτ g).symm)).2
  have k : ∀ a b : ↥(w.D ⊓ K.toSubgroup), ((a : 𝔾 p) : 𝔾 p ⧸ N.toSubgroup) = (b : 𝔾 p) → π a = π b := fun a b e =>
    (MonoidHom.eq_iff π).2 (LinearMap.ext (hπ.trivial _ (h₀ _ (hN (QuotientGroup.eq.1 e.symm)).1.1)))
  obtain ⟨π₁, h1⟩ : ∃ π₁ : Representation ℤ L.toSubgroup X, ∀ g, π₁ g = π (τ g) :=
    ⟨⟨⟨fun g => π (τ g), (k _ 1 (hτ 1)).trans π.map_one⟩, fun a b => (k _ (τ a * τ b) (by simp [hτ])).trans (π.map_mul _ _)⟩,
      fun _ => rfl⟩
  let i := Subgroup.inclusion hD
  have h2 : ∀ d, π₁ (i d) = π d := fun d => (h1 _).trans (k _ _ (hτ _))
  let j : ∀ g : L.toSubgroup, (g : 𝔾 p) ∈ w.D → ↥(w.D ⊓ K.toSubgroup) := fun g h => ⟨g, h, hL g.2⟩
  refine ⟨π₁, h1, ⟨hπ.finite, fun x => ⟨N, fun g hg => ?_⟩, _, hπ.torsion⟩, ?_, ?_⟩
  · rw [h1, k _ 1 ((hτ g).trans ((QuotientGroup.eq_one_iff _).2 hg)), map_one]; rfl
  · refine (Nat.card_congr ((Equiv.funUnique Unit X).subtypeEquiv fun x => ?_)).symm
    rw [sol_invEqns]
    simp only [← h2]
    exact ⟨fun a g hg => a (j g hg), fun a g => a (i g) g.2.1⟩
  have z : ∀ h, h ∈ DiscreteCohomology.Z1 π₁ w.D ↔ IsContCocycle ℤ π ∅ (h ∘ i) := fun h =>
    ⟨fun ⟨⟨N, hN⟩, b⟩ =>
      have m : ∀ x y, (h ∘ i) (x * y) = (h ∘ i) x + π x ((h ∘ i) y) := fun x y => h2 x ▸ b (i x) (i y) x.2.1 y.2.1
      ⟨m, (isCont_iff_smooth m).2 ⟨N, fun x y => hN (i x) (i y) x.2.1 y.2.1⟩, by simp⟩,
    fun a => let ⟨N, hN⟩ := (isCont_iff_smooth a.mul).1 a.cont
      ⟨⟨N, fun x y hx hy => hN (j x hx) (j y hy)⟩, fun x y hx hy => (a.mul (j x hx) (j y hy)).trans (by rw [← h2]; rfl)⟩⟩
  have r : ∀ h : ↥(w.D ⊓ K.toSubgroup) → X, (fun g : L.toSubgroup => if a : (g : 𝔾 p) ∈ w.D then h (j g a) else 0) ∘ i = h :=
    fun h => funext fun g => dif_pos g.2.1
  simp only [Eqns.sol_cocycle, z]
  refine Nat.card_congr ⟨fun h => ⟨_, h.2.1⟩, fun h => ⟨fun g => if a : (g : 𝔾 p) ∈ w.D then h.1 (j g a) else 0,
    by rw [r]; exact h.2, fun g a => dif_neg a⟩, fun h => Subtype.ext (funext fun g => ?_), fun h => Subtype.ext (r _)⟩
  by_cases a : (g : 𝔾 p) ∈ w.D
  · exact dif_pos a
  · exact (dif_neg a).trans (h.2.2 g a).symm

theorem counts_local : Counts H (epsOn _) (Eqns.cocycle ∅) (invEqns _) 0 (1 + Dual.pDeg K w) := by
  refine ⟨fun s X _ π hπ => ?_, fun s X _ π hπ => have := hπ.finite; Set.toFinite _, fun s X X' _ _ π π' B h => ?_⟩ <;>
    obtain ⟨L, τ, hd, hε, k⟩ := exists_extension s
  · obtain ⟨π₁, -, f, -, c⟩ := k X π hπ
    obtain ⟨π₂, d⟩ := Dual.exists_dual f hπ.torsion
    have := hπ.finite
    have := d.right.finite
    exact Nat.finite_of_card_ne_zero (c.symm.trans_ne ((Dual.card_Z1_local_euler_characteristic d w).trans_ne
      (mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne'))
  · obtain ⟨π₁, e, f, -, c⟩ := k X π h.left
    obtain ⟨π₂, e', f', c', -⟩ := k X' π' h.right
    rw [← c, ← c', ← hd, pow_zero, mul_one, mul_comm]
    exact Dual.card_Z1_local_euler_characteristic (B := B) ⟨⟨.zmod _, fun g x y => by rw [e, e', h.equiv, hε, pmul_zmod]; rfl⟩, f, f',
      inferInstance, h.sepLeft, h.sepRight⟩ w

end Local

end ArtinSoluble.Model
