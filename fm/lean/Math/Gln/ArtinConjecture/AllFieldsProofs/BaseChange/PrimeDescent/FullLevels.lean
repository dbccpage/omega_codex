import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.PrimeDescent.DeterminantalIdeal
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.ZetaExpansion
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Simple
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.DeterminantalIdealHeight
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev}

abbrev New (T V : F.Lev) : Type := {v : F.Prime // v ∈ V.primes ∧ v ∉ T.primes}

instance : Fintype (New T V) := Fintype.subtype (V.primes \ T.primes) fun v => by simp

theorem wild_mem {w : Place p} (h : w ∈ pPlaces p) (T : F.Lev) : w ∈ T := T.isLevel.pPlaces_subset h

theorem deep_new (hV : V.IsDeep) (v : New T V) : Gal.Deep v.1 :=
  (hV _ (V.mem_primes.1 v.2.1)).resolve_left fun a => v.2.2 (T.mem_primes.2 (wild_mem a T))

theorem adds (h : T ≤ V) (hV : V.IsDeep) :
    LinkLocus.Adds T V (fun v : New T V => v.1) (fun v => Gal.tau v.1) (fun v => Gal.frob v.1) where
  inj := Subtype.val_injective
  deep v := (deep_new hV v).marked
  notMem v a := v.2.2 (T.mem_primes.2 a)
  mem w := by
    refine ⟨fun a => or_iff_not_imp_left.2 fun b => ⟨⟨F.prime w, V.prime_mem_primes.2 a, mt T.prime_mem_primes.1 b⟩, rfl⟩, ?_⟩
    rintro (a | ⟨i, e⟩)
    exacts [h a, V.prime_mem_primes.1 (e ▸ i.2.1)]

theorem toCl_tau (hV : V.IsDeep) (v : New T V) : T.toCl (Gal.tau v.1) = 1 :=
  toCl_inertia (fun a => v.2.2 (T.mem_primes.2 a)) (deep_new hV v).marked.isTau.1.1

theorem ker_lower_le {ι : Type} {v : ι → F.Prime} {τ φ : ι → F.G} (h : LinkLocus.Adds T V v τ φ) {H : Subgroup V.LevelClassGroup}
    (c : IsClosed (H : Set V.LevelClassGroup)) (hH : ∀ i, V.toCl (τ i) ∈ H) {x : V.LevelClassGroup} (hx : Lev.lower h.le x = 1) : x ∈ H := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le H).2 ?_) c ((Cl.ker_map F.K h.le).le hx)
  rintro _ ⟨w, a, x, hx, rfl⟩
  obtain ⟨i, e⟩ := ((h.mem w).1 a.1).resolve_left a.2
  let m : F.G := ⟨_, F.mover_mem w⟩
  obtain ⟨y, hy, e⟩ := (h.deep i).isTau.I_le (H := (H.comap V.toCl.toMonoidHom).map F.G.subtype) (h.deep i).moving
    (F.K.isClosed.isClosedMap_subtype_val _ (c.preimage V.toCl.continuous)) ⟨τ i, hH i, rfl⟩
    (Subgroup.mem_inf.2 ⟨by simpa [← e, ← F.mover_smul, m, Place.mem_I_smul, mul_assoc] using hx.1, (m * ⟨x, hx.2⟩ * m⁻¹).2⟩)
  rw [Subtype.ext e, SetLike.mem_coe, Subgroup.mem_comap, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at hy
  rwa [cl_of_mem hx.2]

theorem mem_homs_of_tau (h : T ≤ V) (hV : V.IsDeep) {η : F.G → ℤ_[p]} (hη : η ∈ V.homs ℤ_[p])
    (z : ∀ v : New T V, η (Gal.tau v.1) = 0) : η ∈ T.homs ℤ_[p] := by
  refine ⟨hη.1, fun g hg => ?_⟩
  obtain ⟨f, hf⟩ := V.mem_homs_iff.1 hη
  have c : IsClosed (f.ker : Set V.LevelClassGroup) := by
    have cf : Continuous fun x : V.LevelClassGroup => (f x).toAdd := by
      refine (Lev.isFn_of_mem hη).continuous.congr fun x => ?_
      simp [hf, Function.comp]
    convert isClosed_singleton.preimage cf (t := {(0 : ℤ_[p])})
    ext x; simp [MonoidHom.mem_ker]
  have := ker_lower_le (adds h hV) c (fun v => MonoidHom.mem_ker.2 (toAdd_eq_zero.1 ((hf _).symm.trans (z v)))) (x := V.toCl g)
    (by rw [LinkLocus.lower_toCl]; exact (QuotientGroup.eq_one_iff g).2 hg)
  rw [hf, MonoidHom.mem_ker.1 this, toAdd_one]

open Classical in
theorem card_new (h : T ≤ V) (hV : V.IsDeep) :
    {v ∈ V.primes | v.place.IsDeep F.G}.card = {v ∈ T.primes | v.place.IsDeep F.G}.card + Fintype.card (New T V) := by
  rw [Fintype.card_of_subtype (V.primes \ T.primes) fun v => by simp, ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨fun a => ?_, ?_⟩
    · by_cases b : v ∈ T.primes
      exacts [.inl ⟨b, a.2⟩, .inr ⟨a.1, b⟩]
    · rintro (a | a)
      exacts [⟨V.mem_primes.2 (h (T.mem_primes.1 a.1)), a.2⟩, ⟨a.1, deep_new hV ⟨v, a⟩⟩]
  · exact Finset.disjoint_left.2 fun v a b => (Finset.mem_sdiff.1 b).2 (Finset.mem_filter.1 a).1

theorem exists_det (h : T ≤ V) (hV : V.IsDeep) (hT : T.Full) (hVf : V.Full) :
    ∃ (e : Fin (Fintype.card (New T V)) ≃ New T V) (η : Fin (Fintype.card (New T V)) → F.G → ℤ_[p]),
      (∀ i, η i ∈ V.homs ℤ_[p]) ∧ (Matrix.of fun i j => η i (Gal.tau (e j).1)).det ≠ 0 := by
  classical
  set r := Fintype.card (New T V) with hr
  let Φ : V.homs ℤ_[p] →ₗ[ℤ_[p]] (New T V → ℤ_[p]) :=
    (LinearMap.pi fun v => LinearMap.proj (Gal.tau v.1)).comp (V.homs ℤ_[p]).subtype
  have le : T.homs ℤ_[p] ≤ V.homs ℤ_[p] := Lev.homs_mono (S := T) (T := V) h
  have k : LinearMap.ker Φ = (T.homs ℤ_[p]).comap (V.homs ℤ_[p]).subtype := by
    ext η
    refine ⟨fun a => mem_homs_of_tau h hV η.2 fun v => congrFun a v, fun a => funext fun v => ?_⟩
    obtain ⟨f, hf⟩ := T.mem_homs_iff.1 a
    change η.1 (Gal.tau v.1) = 0
    rw [show η.1 (Gal.tau v.1) = _ from hf _, toCl_tau hV v, map_one, toAdd_one]
  have a := (finrank_homs hVf).trans (congrArg (fun n => F.d + n + 1) (card_new h hV))
  have b := finrank_homs hT
  have fin : ∀ {M : Type} [AddCommGroup M] [Module ℤ_[p] M], 0 < Module.finrank ℤ_[p] M →
      Module.rank ℤ_[p] M = Module.finrank ℤ_[p] M := fun {M} _ _ pos => by
    rw [Module.finrank, Cardinal.cast_toNat_of_lt_aleph0]
    exact lt_of_not_ge fun big => pos.ne' (Cardinal.toNat_apply_of_aleph0_le big)
  have rk := LinearMap.rank_range_add_rank_ker Φ
  rw [k, LinearEquiv.rank_eq (Submodule.comapSubtypeEquivOfLe le), ← Module.finrank_eq_rank ℤ_[p] (LinearMap.range Φ),
    fin (M := T.homs ℤ_[p]) (by omega), fin (M := V.homs ℤ_[p]) (by omega)] at rk
  have rr : Module.finrank ℤ_[p] (LinearMap.range Φ) = r := by
    norm_cast at rk; omega
  let B := Module.finBasisOfFinrankEq ℤ_[p] (LinearMap.range Φ) rr
  choose η hη using fun i => (B i).2
  let e := (Fintype.equivFin (New T V)).symm
  refine ⟨e, fun i => (η i).1, fun i => (η i).2, fun d0 => ?_⟩
  obtain ⟨c, c0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d0
  refine c0 (funext fun i => Fintype.linearIndependent_iff.1 B.linearIndependent c (Subtype.ext (funext fun v => ?_)) i)
  have := congrFun hc (e.symm v)
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
  simpa [← hη, Φ] using this

theorem natCast_mem_comap (h : T ≤ V) {P : Ideal T.Λ} (hp : (p : T.Λ) ∈ P) : (p : V.Λ) ∈ P.comap (down h) := by
  simpa using hp

theorem down_surjective (h : T ≤ V) : Function.Surjective (down h : V.Λ →+* T.Λ) :=
  push_surjective (A := ℤ_[p]) (φ := Lev.lower h) (Cl.map_surjective _ _)

theorem down_tau (h : T ≤ V) (hV : V.IsDeep) (v : New T V) : down h (of ℤ_[p] (V.toCl (Gal.tau v.1)) - 1) = 0 := by
  simp [down, LinkLocus.lower_toCl, toCl_tau hV v]

theorem descend (h : T ≤ V) (hV : V.IsDeep) (hT : T.Full) (hVf : V.Full) {𝔮 : Ideal V.Λ} [𝔮.IsPrime]
    (hp : (p : V.Λ) ∈ 𝔮) {R : Ideal T.Λ} [R.IsPrime] (le : 𝔮 ≤ R.comap (down h)) :
    ∃ 𝔮' : Ideal T.Λ, 𝔮'.IsPrime ∧ 𝔮' ≤ R ∧ 𝔮 ≤ 𝔮'.comap (down h) ∧ 𝔮'.height ≤ 𝔮.height := by
  have : IsCM ℤ_[p] := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  obtain ⟨e, η, hη, hd⟩ := exists_det h hV hT hVf
  refine exists_descent (down h) (down_surjective h) (fun v : New T V => of ℤ_[p] (V.toCl (Gal.tau v.1)) - 1)
    (down_tau h hV) (fun P _ hP => (adds h hV).ker_le hP) p (fun P hP hpP => ?_) hp le
  exact lt_height_of_kills (natCast_mem_comap h hpP) hη hd fun i => by
    rw [Ideal.mem_comap, down_tau h hV (e i)]; exact P.zero_mem

theorem wild_height (hT : T.Full) {w : Place p} (hw : w ∈ pPlaces p) (hF : F.F1) (big : 4 ≤ w.locDeg F.G)
    {𝔮 : Ideal T.Λ} [𝔮.IsPrime] (hp : (p : T.Λ) ∈ 𝔮) (hc : T.Collides 𝔮 w) : 4 < 𝔮.height := by
  classical
  set v := F.prime w with hv
  have hvW : Gal.Wild v := by simpa [Gal.Wild, hv, ← F.mover_smul] using hw
  obtain ⟨B⟩ := Gal.nonempty_locBasis hF hvW
  have big' : 4 ≤ v.place.locDeg F.G := by rwa [hv, ← F.mover_smul, Fld.locDeg_smul_of_mem (F.mover_mem w)]
  let ε : Fin 4 → Fin (v.place.locDeg F.G + 1) := fun i => ⟨i, by omega⟩
  let i : v.D →ₜ* Gal.Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  let l : Fin 4 → v.H →* Multiplicative ℤ_[p] := fun j =>
    QuotientGroup.lift (clKer v.D Set.univ) ((B.l (ε j)).comp i).toMonoidHom fun x hx => by
      refine IsFiniteZpModule.eq_one fun U => clKer_le_comap_open _ U (IsFiniteZpModule.exists_pow_mem U) (fun w hw => absurd trivial hw) hx
  let vT : T.primes := ⟨v, T.prime_mem_primes.2 (wild_mem hw T)⟩
  have L : ∀ j, ∃ η ∈ T.homs ℤ_[p], ∀ g : Gal.Dec v, η g.1 = (B.l (ε j) g).toAdd := fun j => by
    obtain ⟨η, hη, e⟩ := exists_hom (S := T) (V := {u | u ∈ T ∧ u.IsDeep F.G})
      (fun g hg u hu => ⟨(T.smul_mem_iff hg).2 hu.1, hu.2.smul hg⟩) (fun u hu => hu)
      (fun χ hχ h0 => hT.l1 χ hχ fun u hu hd => h0 u ⟨hu, hd⟩) ((l j).comp (T.proj vT).toMonoidHom)
    refine ⟨η, hη, fun g => ?_⟩
    have nd : ¬ v.place.IsDeep F.G := fun a => Gal.Deep.not_wild a hvW
    rw [e v.place (wild_mem hvW T) (fun a => nd a.2) g.1 g.2]
    congr 1
    let m : v.D := ⟨F.mover v.place, by
      have := F.mover_smul v.place
      rw [F.prime_place] at this
      exact Place.mem_D.2 this, F.mover_mem _⟩
    have ev : F.prime v.place = v := F.prime_place v
    change l j (T.proj vT (T.loc v.place g.1)) = _
    rw [Lev.loc]
    generalize F.prime v.place = u at ev ⊢
    subst ev
    rw [Lev.proj_incl (v := vT)]
    rw [show cl v.D Set.univ (F.mover v.place * ↑g.1 * (F.mover v.place)⁻¹) =
      toCl v.D Set.univ (m * (show v.D from ⟨g.1, g.2, g.1.2⟩) * m⁻¹) from cl_of_mem _]
    change ((l j).comp (toCl v.D Set.univ).toMonoidHom) (m * (show v.D from ⟨g.1, g.2, g.1.2⟩) * m⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    rfl
  choose η hη e using L
  refine lt_height_of_kills hp (g := fun j => (B.g (ε j)).1) hη ?_ fun j => ?_
  · rw [show (Matrix.of fun a b => η a (B.g (ε b)).1) = 1 by
      ext a b; simp [e, B.dual, Matrix.one_apply, ε, Fin.ext_iff]]
    simp
  let m : F.G := ⟨_, F.mover_mem w⟩
  let x := (B.g (ε j)).1
  have : ↑(m⁻¹ * x * m) ∈ w.D := by
    have : (x : 𝔾 p) ∈ (F.prime w).place.D := (B.g (ε j)).2
    rw [← F.mover_smul, Place.mem_D_smul] at this
    simpa [m, x, mul_assoc] using this
  have := hc _ this
  simpa [x, map_mul, mul_comm, mul_left_comm] using this

end ArtinAllFieldsProofs.DeterminantalIdealHeight
