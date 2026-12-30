import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.BoundaryRings
noncomputable section
namespace ArtinSoluble.L.Lead
open Function Filter Groups Lines Expansion
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U V : Lev K} {Z : Set (Place p)} {𝒢 : Groups K} {B : Base p}
  [B.Over K.toSubgroup] {A R R' ι κ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Q : ι → Marked p}

variable (𝒢 B A) in
structure Sys where
  Θ : ∀ S : Lev K, 𝒢.𝔸 B A S
  H : Place p → Polynomial A
  Ω : Set (Place p) := .univ

variable {θ : Sys 𝒢 B A}

structure Sys.Norm (θ : Sys 𝒢 B A) (S : Lev K) : Prop where
  smul : ∀ w ∉ S.S, ∀ g ∈ K.toSubgroup, θ.H (g • w) = θ.H w
  step : ∀ (T U : Lev K) (h : T.S ⊆ U.S), S.S ⊆ T.S → U.S ⊆ θ.Ω → ∀ w ∉ T.S, U.S = T.S ∪ w.prime K → ∀ φ, w.IsFrob K φ →
    𝒢.lower B A h (θ.Θ U) = (θ.H w).aeval (𝒢.u B A T φ) * θ.Θ T

theorem Sys.Norm.mono (h : θ.Norm S) (k : S.S ⊆ T.S) : θ.Norm T :=
  ⟨fun w n => h.smul w (n <| k ·), fun U V l m => h.step U V l (k.trans m)⟩

theorem Sys.Norm.zero (h : θ.Norm S) : (zero K θ.H).NormRel S.S := ⟨S.level, h.smul, by simp⟩

theorem Sys.Norm.lower_eq (h : θ.Norm S) (k : S.S ⊆ T.S) (o : T.S ⊆ θ.Ω) : 𝒢.lower B A k (θ.Θ T) = 𝒢.eul B θ.H S (T.S \ S.S) * θ.Θ S := by
  refine System.prime_induction (ps T S) (P := fun Y => ∀ (U : Lev K) (k : S.S ⊆ U.S), U.S ⊆ θ.Ω → U.S = S.S ∪ Y →
    𝒢.lower B A k (θ.Θ U) = 𝒢.eul B θ.H S Y * θ.Θ S) ?_ ?_ T k o (Set.union_diff_cancel k).symm
  · intro U k _ e
    obtain rfl : U = S := lev_ext (by simpa using e)
    simp
  intro Y _ hY w hw hwY ih U k o e
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  rw [← Set.union_assoc] at e
  have l := Set.subset_union_left.trans e.ge
  rw [← lower_lower (T := add S hY) Set.subset_union_left l, h.step (add S hY) U l Set.subset_union_left o w (·.elim hw.2 hwY) e φ hφ,
    map_mul, lower_aeval, ih _ _ (l.trans o) rfl, eul_union hY (w.isPrimeSet_prime _) (System.disjoint_prime hY.stable hwY)]
  simp only [eul, h.zero.eul_prime hw.2 hφ, ι_euler]; ring

theorem kills_inertia {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] (f : K.toSubgroup →ₜ* G) {q : Marked p} (d : q.IsDeep K)
    (e : f ⟨q.τ, d.isTau.1.2⟩ = 1) {w} (hw : w ∈ q.w.prime K) (x : K.toSubgroup) (hx : x.1 ∈ w.I) : f x = 1 := by
  obtain ⟨g, hg, rfl⟩ := hw
  have := d.isTau.I_le d.moving (H := f.toMonoidHom.ker.map K.toSubgroup.subtype)
    (K.isClosed.isClosedMap_subtype_val _ ((isClosed_singleton (x := 1)).preimage f.continuous)) ⟨_, e, rfl⟩
  obtain ⟨z, hz : f z = 1, r⟩ := @this (g⁻¹ * x * g) ⟨Place.mem_I_smul.1 hx, (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩).2⟩
  simpa [show z = ⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩ from Subtype.ext r] using hz

theorem Groups.descend (f : K.toSubgroup →ₜ* 𝒢.G T) (h : ∀ w ∉ S.S, ∀ x : K.toSubgroup, x.1 ∈ w.I → f x = 1) :
    ∃ F : 𝒢.G S →ₜ* 𝒢.G T, ∀ g, F (𝒢.pr S g) = f g := by
  have := (𝒢.fin T).isTopologicalGroup; have := (𝒢.fin T).compactSpace; have := (𝒢.fin T).totallyDisconnectedSpace
  obtain ⟨E, hE⟩ := Cl.exists_lift (S := S.S) (fun a n =>
    let ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := a)) n.symm
    ⟨U.toOpenSubgroup, fun m => hU m rfl, IsFiniteZpModule.exists_pow_mem _⟩) f h
  obtain ⟨F, hF⟩ := 𝒢.lift S _ (· T) E
  exact ⟨F, fun g => (hF _).trans (hE g)⟩

theorem Sys.Norm.exists_form (h : θ.Norm S) (k : S.S ⊆ T.S) (o : T.S ⊆ θ.Ω) (n : IsNew K S.S Q) (hT : ∀ i, (Q i).w ∈ T.S)
    (tame : ∀ i, ∃ a : 𝒢.G T →ₜ* Multiplicative ℤ_[p], a (𝒢.cls T (Q i).τ) = .ofAdd 1 ∧ (∀ j ≠ i, a (𝒢.cls T (Q j).τ) = 1) ∧
      (∀ j, a (𝒢.cls T (Q j).φ) = 1) ∧ ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, g.1 ∈ w.D → a (𝒢.pr T g) = 1) :
    ∃ c, θ.Θ T = form c (fun i => 𝒢.u B A T (Q i).τ - 1) fun i => (θ.H (Q i).w).aeval (𝒢.u B A T (Q i).φ) := by
  have := (𝒢.fin T).isTopologicalGroup; have := (𝒢.fin T).totallyDisconnectedSpace
  obtain ⟨ε, ε0, εε, ετ, εφ, εp, εk⟩ : ∃ ε : Finset ι → 𝒢.G T →ₜ* 𝒢.G T, (∀ g, ε ∅ g = g) ∧ (∀ i I g, ε {i} (ε I g) = ε (insert i I) g) ∧
      (∀ I i, ε I (𝒢.cls T (Q i).τ) = if i ∈ I then 1 else 𝒢.cls T (Q i).τ) ∧ (∀ I i, ε I (𝒢.cls T (Q i).φ) = 𝒢.cls T (Q i).φ) ∧
      (∀ I, ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, g.1 ∈ w.I → ε I (𝒢.pr T g) = 𝒢.pr T g) ∧
      ∀ i g, ε {i} g = 1 → g ∈ (Subgroup.closure {𝒢.cls T (Q i).τ}).topologicalClosure := by
    have : ∀ i, ∃ z : 𝒢.G T →ₜ* 𝒢.G T, (∀ g, z g ∈ (Subgroup.closure {𝒢.cls T (Q i).τ}).topologicalClosure) ∧
        (∀ j, z (𝒢.cls T (Q j).τ) = if j = i then 𝒢.cls T (Q j).τ else 1) ∧ (∀ j, z (𝒢.cls T (Q j).φ) = 1) ∧
        ∀ w ∈ pPlaces p, ∀ g : K.toSubgroup, g.1 ∈ w.I → z (𝒢.pr T g) = 1 := fun i => by
      obtain ⟨a, a1, a2, a3, a4⟩ := tame i
      have := IsFiniteZpModule.subgroup (p := p) _ (Subgroup.closure {𝒢.cls T (Q i).τ}).isClosed_topologicalClosure
      obtain ⟨z, z1, z2⟩ : ∃ z : Multiplicative ℤ_[p] →ₜ* 𝒢.G T, z (.ofAdd 1) = 𝒢.cls T (Q i).τ ∧
          ∀ g, z g ∈ (Subgroup.closure {𝒢.cls T (Q i).τ}).topologicalClosure :=
        let ⟨z, e⟩ := this.exists_zpow ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.mem_closure_singleton_self _)⟩
        ⟨.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩ z, by exact congrArg Subtype.val e, fun g => by exact (z g).2⟩
      exact ⟨z.comp a, fun _ => z2 _, fun j => by by_cases e : j = i <;> simp [e, a1, a2, z1], by simp [a3],
        fun w hw g hg => by simp [a4 w hw g (Place.I_le_D _ hg)]⟩
    choose z z1 z2 z3 z4 using this
    have key (j g) (f f' : 𝒢.G T →ₜ* 𝒢.G T) (e : f (𝒢.cls T (Q j).τ) = f' (𝒢.cls T (Q j).τ)) : f (z j g) = f' (z j g) :=
      Subgroup.topologicalClosure_minimal _ (t := f.toMonoidHom.eqLocus f'.toMonoidHom)
        ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 e)) (isClosed_eq f.continuous f'.continuous) (z1 j g)
    have zz (i j g) : z i (z j g) = if j = i then z j g else 1 := by
      split_ifs with e
      exacts [key j g _ (.id _) ((z2 i j).trans (if_pos e)), key j g _ 1 ((z2 i j).trans (if_neg e))]
    obtain ⟨ε, e⟩ : ∃ ε : Finset ι → 𝒢.G T →ₜ* 𝒢.G T, ∀ I g, ε I g = g / ∏ i ∈ I, z i g :=
      ⟨fun I => ⟨.mk' (fun g => g / ∏ i ∈ I, z i g) fun _ _ => by simp [Finset.prod_mul_distrib, mul_div_mul_comm],
        IsFiniteZpModule.continuous (p := p) _⟩, fun _ _ => rfl⟩
    exact ⟨ε, by simp [e], fun i I g => by by_cases m : i ∈ I <;> simp [e, zz, m, div_div, mul_comm],
      fun I i => by by_cases m : i ∈ I <;> simp [e, z2, m], by simp [e, z3], fun I w hw g hg => by simp [e, z4 _ w hw g hg],
      fun i g m => by rw [e, Finset.prod_singleton, div_eq_one] at m; rw [m]; exact z1 _ _⟩
  have hε (I) : (𝒢.edge B T).IsHom (𝒢.edge B T) (ε I) := isHom_of B le_rfl _ (εp I)
  obtain ⟨L, hL⟩ : ∃ L : Finset ι → Lev K, ∀ I, (L I).S = T.S \ ⋃ i ∈ I, (Q i).w.prime K :=
    ⟨fun I => ⟨_, System.isLevel_sdiff S.level T.level k n.not_mem I⟩, fun _ => rfl⟩
  have : ∀ I, ∃ s : 𝒢.G (L I) →ₜ* 𝒢.G T, ∀ g, s (𝒢.pr _ g) = ε I (𝒢.pr T g) := fun I => descend ((ε I).comp (𝒢.pr T)) fun w hw g hg => by
    by_cases m : w ∈ T.S
    · obtain ⟨i, hi, r⟩ := Set.mem_iUnion₂.1 (not_not.1 fun k => hw ((hL I).ge ⟨m, k⟩))
      exact kills_inertia _ (n.deep i) (by simp [projection_eq_class, ετ, hi]) r g hg
    · simp [Groups.pr, toCl_inertia m hg]
  choose s e using this
  have hs (I) : (𝒢.edge B (L I)).IsHom (𝒢.edge B T) (s I) := isHom_of B le_rfl _ fun w hw g hg => (e I g).trans (εp I w hw g hg)
  have ae {U : Lev K} {f} (hf : (𝒢.edge B U).IsHom (𝒢.edge B T) f) {g} (e : f (𝒢.cls U g) = 𝒢.cls T g) (P : Polynomial A) :
      Edge.map hf (.id A) (P.aeval (𝒢.u B A U g)) = P.aeval (𝒢.u B A T g) := by
    simp only [u, Polynomial.aeval_algebraMap_apply, map_aeval, e]
  refine Expansion.exists_form _ _ _ (fun i => Edge.map (hε {i}) (.id A)) (fun i => dvd_sub_map _ (by simp [εε]) (εk i))
    (fun i j ne => by simp [u, ετ, ne]) (fun i j _ => ae _ (εφ _ _) _)
    (fun i j r => (map_map _ _ (hε _) (εε _ _) r).trans (map_map _ _ _ (by simp [εε, Finset.pair_comm]) r).symm)
    (fun I => Edge.map (hs I) (.id A) (θ.Θ (L I))) ?_ fun I i hi => ?_
  · have : ∀ U f (hf : (𝒢.edge B U).IsHom (𝒢.edge B T) f), T = U → (∀ g, f (𝒢.pr U g) = 𝒢.pr T g) → Edge.map hf (.id A) (θ.Θ U) = θ.Θ T := by
      rintro _ f hf rfl e; exact map_self _ ((𝒢.pr_surjective₂ _).forall.2 e) _
    exact this _ _ _ (lev_ext (by simp [hL])) (by simp [e, ε0])
  have r : (L I).S = (L (insert i I)).S ∪ (Q i).w.prime K := by
    rw [hL (insert i I), Finset.set_biUnion_insert, Set.union_comm ((Q i).w.prime K), ← Set.diff_diff, ← hL, Set.diff_union_of_subset
      (System.prime_subset (L I).level.stable ((hL I).ge ⟨hT i, System.notMem_biUnion (v := fun i => (Q i).w) n.inj hi⟩))]
  have l := Set.subset_union_left.trans r.ge
  have c : (𝒢.edge B (L I)).IsHom (𝒢.edge B T) ((s _).comp (𝒢.low l)) := isHom_of B le_rfl _ fun w hw g hg => by simp [e, εp _ w hw g hg]
  rw [map_map _ _ c ((𝒢.pr_surjective₂ _).forall.2 fun g => by simp [e, εε]), ← map_map (𝒢.isHom B l) (hs _) c fun _ => rfl, ← lower,
    h.step _ _ l (hL _ ▸ System.subset_sdiff S.level k n.not_mem _) (fun w m => o ((hL I).le m).1) _
      (fun m => ((hL _).le m).2 (Set.mem_biUnion (Finset.mem_insert_self i I) (Place.mem_prime_self _ _))) r _ (n.deep i).isFrob,
    map_mul, ae]
  simpa only [projection_eq_class, εφ] using e (insert i I) ⟨_, (n.deep i).isFrob.1⟩

end ArtinSoluble.L.Lead
