import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.QuotientTori
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.Basic
noncomputable section
namespace ArtinSoluble.L.Rep.WideToriPoints
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [Finite ι]
  {S : Lev D.K} {γ : D.GK} {g : ι → D.GK}

theorem span_eq (G : Set D.GK) : Ideal.span ((fun g => (univ D.B Λ S g : 𝔸 D.B Λ S) - 1) '' G) =
    (Iwasawa.augIdeal Λ (toTorus D.K.toSubgroup S.S '' G)).map (algebraMap _ _) := by
  simp only [Iwasawa.augIdeal, Ideal.map_span, Set.image_image, map_sub, map_one]; rfl

theorem exists_endo (h : AreTame S fun i => (g i : 𝔾 p)) : ∃ (ε : _) (h : (S.edge D.B).IsHom (S.edge D.B) ε), (∀ t, ε (ε t) = ε t) ∧
    {t | ε t = 1} = (Subgroup.closure (.range fun i => toTorus D.K.toSubgroup S.S (g i))).topologicalClosure ∧
    ∀ (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ],
      RingHom.ker (ArtinSoluble.L.Edge.map h (.id Λ)) = .span ((fun g => (univ D.B Λ S g : 𝔸 D.B Λ S) - 1) '' .range g) := by
  obtain ⟨ε, e1, e2, e3⟩ := exists_retract (p := p) (S.edge D.B).D (fun i => toTorus D.K.toSubgroup S.S (g i)) fun i => by
    obtain ⟨a, a0, a1⟩ := h i
    simp only [cl_coe] at a1
    refine ⟨Torus.lift a, iSup₂_le fun w hw => ?_, a1⟩
    rintro _ ⟨y, hy, rfl⟩
    have := a0 w hw y (w.I_le_D hy)
    rwa [cl_coe] at this
  refine ⟨ε, ⟨fun d m => by rwa [e2 d m], fun d m => by rw [e2 d m]⟩, e1, e3, fun Λ _ _ _ => ?_⟩
  rw [ker_map _ _ e1, span_eq, Iwasawa.ker_push (p := p), e3, Iwasawa.augIdeal_topologicalClosure (p := p), ← Set.range_comp]; rfl

theorem exists_field {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] [IsDomain Λ] {E : ArtinSoluble.L.Edge p G} {ε}
    (h : E.IsHom E ε) : ∃ (k : Type) (_ : Field k) (x : E.𝔸 Λ →+* k), RingHom.ker x = RingHom.ker (ArtinSoluble.L.Edge.map h (.id Λ)) ∧
      ∀ t, x (E.univ Λ t) = 1 ↔ ε t = 1 := by
  have fr (R : Type) [CommRing R] [IsDomain R] : ∃ (k : Type) (_ : Field k) (i : R →+* k), Function.Injective i :=
    ⟨FractionRing R, inferInstance, algebraMap R _, IsFractionRing.injective R _⟩
  obtain ⟨k, F, i, hi⟩ := fr (E.𝔸 Λ)
  have a := RingHom.ker_comp_of_injective (ArtinSoluble.L.Edge.map h (.id Λ)) hi
  have b (t) : (i.comp (ArtinSoluble.L.Edge.map h (.id Λ))) (E.univ Λ t) = 1 ↔ ε t = 1 := by
    have := ((hi.comp (E.algebraMap_injective (Λ := Λ))).comp (Iwasawa.of_injective (p := p) (A := Λ) (G := G))).eq_iff (a := ε t) (b := 1)
    simpa using this
  generalize ArtinSoluble.L.Edge.map h (.id Λ) = f at a b ⊢
  exact ⟨k, F, i.comp f, a, b⟩

theorem exists_generic [IsDomain Λ] (h : AreTame S fun i => (g i : 𝔾 p)) : ∃ (k : Type) (_ : Field k) (x : 𝔸 D.B Λ S →+* k),
    RingHom.ker x = .span ((fun g => (univ D.B Λ S g : 𝔸 D.B Λ S) - 1) '' .range g) ∧
    ∀ y, chi x y = 1 ↔ toTorus _ S.S y ∈ (Subgroup.closure (.range fun i => toTorus D.K.toSubgroup S.S (g i))).topologicalClosure := by
  obtain ⟨ε, h, -, e, ker⟩ := exists_endo h
  obtain ⟨k, i, x, a, b⟩ := exists_field (Λ := Λ) h
  exact ⟨k, i, x, a.trans (ker Λ), fun y => Units.ext_iff.trans ((b (toTorus _ _ y)).trans (Set.ext_iff.1 e _))⟩

variable (S) in
theorem exists_eps : ∃ e : Torus D.K.toSubgroup S.S →ₜ* ℤ_[p]ˣ, ∀ g, e (toTorus _ _ g) = eps p g :=
  BaseAux.descend _ toTorus_surjective ((eps p).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩) fun g h => by
    have : IsOfFinOrder (toCl _ S.S g) := (IsFiniteZpModule.isClosed_torsion (p := p)).closure_subset ((QuotientGroup.eq_one_iff _).1 h)
    refine ArtinSoluble.G.Char.eps_torsion (D := D.toR) le_rfl ?_
    rw [← cl_coe, ← Cl.map_cl le_rfl S.level.pPlaces_subset g.2, cl_coe]
    exact (Cl.map le_rfl S.level.pPlaces_subset).toMonoidHom.isOfFinOrder this

theorem exists_char {T Z} (h : Aux.Onto D.K.toSubgroup ℤ_[p] T Z) (le : Z ⊆ S.S) {v : Place p} (hv : v ∈ T)
    (f : ↥(v.D ⊓ D.K) →ₜ* Multiplicative ℤ_[p]) (unr : v ∉ S.S → ∀ y, y.1 ∈ v.I → f y = 1) :
    ∃ a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p], (∀ (g : D.GK) (m : g.1 ∈ v.D), a (toCl _ _ g) = f ⟨g, m, g.2⟩) ∧
      ∀ u ∈ T, u ∉ v.prime D.K → ∀ g : D.GK, g.1 ∈ u.D → a (toCl _ _ g) = 1 := by
  obtain ⟨F, F1, F2, F3⟩ := h.exists_char (fun _ : Unit => v) (fun _ => hv) (fun _ _ _ _ _ => rfl) fun _ => f
  obtain ⟨E, hE⟩ := Aux.exists_cl (S := S.S) F fun w hw => by
    by_cases hi : w ∈ v.prime D.K
    · exact Aux.unram_of_mem_prime F hi fun x hx => (F1 () x (Place.I_le_D _ hx)).trans (unr (hw <| System.prime_subset S.level.stable · hi) _ hx)
    · exact F3 w (hw <| le ·) fun _ => hi
  have e (g) : E (toCl _ _ g) = F g := by rw [← cl_coe, hE _ g.2]
  exact ⟨E, fun g m => (e g).trans (F1 () g m), fun u hu n g m => (e g).trans (F2 u hu (fun _ => n) g m)⟩

theorem exists_wide [IsDomain Λ] {S₀} (hS : D.IsGoodModulus S₀) (hc : D.CStable S₀) {w} (hw : w ∉ S₀) (hg : D.Good w)
    (hd : w.IsDeep D.K) (hγ : w.IsFrob D.K γ) (hℓ : D.B.ell γ = 0) :
    ∃ (S : Lev D.K) (k : Type) (_ : Field k) (x : 𝔸 D.B Λ S →+* k), w ∉ S.S ∧ S₀ ⊆ S.S ∧ D.CStable S.S ∧ IsWide x γ ∧ chi x (D.cK γ) ≠ 1 := by
  obtain ⟨S₁, le, hS, hc, hw, v₀, hv₀⟩ : ∃ S₁, S₀ ⊆ S₁ ∧ D.IsGoodModulus S₁ ∧ D.CStable S₁ ∧ w ∉ S₁ ∧ (S₁ \ D.pR).Nonempty := by
    obtain ⟨_, f, v, hv⟩ := ArtinSoluble.R.Moduli.exists_fresh_nonempty D.toR
      (ArtinSoluble.R.Moduli.finite_union D.isGoodModulus_basePlaces.finite ((Set.finite_singleton w).image _))
    obtain ⟨Z, le, f, c⟩ := f.exists_cStable
    exact ⟨_, Set.subset_union_left, f.isGoodModulus hS, fun v => .imp (hc v) (c v), fun m => f.notMem (m.resolve_left hw) (.inr rfl),
      v, .inr (le hv), fun m => f.notMem (le hv) (.inl m)⟩
  obtain ⟨T, sub, wT, cT⟩ : ∃ T : Lev D.K, S₁ ⊆ T.S ∧ w ∈ T.S ∧ D.c • w ∈ T.S :=
    ⟨⟨_, hS.toIsLevel.union (isPrimeSet_primesOf _ ((Set.toFinite {w, D.c • w}).image _))⟩, Set.subset_union_left,
      .inr ⟨_, .inl rfl, Place.mem_prime_self _ _⟩, .inr ⟨_, .inr rfl, Place.mem_prime_self _ _⟩⟩
  obtain ⟨Z, fr, c, onto, gen⟩ := exists_aux (RingHom.id (𝔸 D.B Λ T)) subset_rfl
  obtain ⟨S, eS⟩ : ∃ S : Lev D.K, S.S = S₁ ∪ Z := ⟨⟨_, (fr.isGoodModulus hS).toIsLevel⟩, rfl⟩
  obtain ⟨l1, l2⟩ := Set.union_subset_iff.1 eS.ge
  obtain ⟨k, _, x, ker, one⟩ := exists_generic (Λ := Λ) (S := S) (g := fun _ : Unit => γ) fun _ => by
    obtain ⟨f, f1, f2⟩ := w.exists_unramChar D.K
    obtain ⟨a, a1, a2⟩ := exists_char onto l2 wT f fun _ => f1
    exact ⟨a, fun v m => triv_of (a2 v (T.level.pPlaces_subset m) ((System.disjoint_prime hS.stable hw).notMem_of_mem_left (hS.pPlaces_subset m))),
      by rw [cl_coe, a1 _ hγ.mem_D]; exact f2 _ hγ, fun _ n => (n rfl).elim⟩
  have key {H : Type} [Group H] [TopologicalSpace H] (_ : T1Space H) (F : Torus D.K.toSubgroup S.S →ₜ* H) (z : F (toTorus _ _ γ) = 1) (g)
      (e : chi x g = 1) : F (toTorus _ _ g) = 1 :=
    Subgroup.topologicalClosure_minimal (t := F.toMonoidHom.ker) _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun _ => z))
      (isClosed_singleton.preimage F.continuous) ((one g).1 e)
  have thr : chi x γ = 1 := (one γ).2 (subset_closure (Subgroup.subset_closure ⟨(), rfl⟩))
  have ell : ∀ g, chi x g = 1 → D.B.ell g = 0 := by
    have := key (H := Multiplicative ℚ_[p]) (inferInstanceAs (T1Space ℚ_[p])) (D.B.ellOn (toTorus D.K.toSubgroup S.S))
    simp only [Base.HasEll.ellOn_apply] at this
    exact this hℓ
  have ram (v) (m : v ∈ S₁) : ∃ g : D.GK, g.1 ∈ v.I ∧ chi x g ≠ 1 := by
    by_cases hp : v ∈ pPlaces p
    · obtain ⟨y, i, k, n⟩ := D.B.exists_ell_ne D.K hp
      exact ⟨⟨y, k⟩, i, mt (ell _) n⟩
    obtain ⟨q, rfl, o⟩ := (hS.deep v m hp).1.exists_marked D.K
    obtain ⟨f, f1, -⟩ := Marked.IsDeep.exists_coords ⟨o, hS.deep _ m hp⟩
    obtain ⟨a, a1, a2⟩ := exists_char onto l2 (sub m) ((ContinuousMonoidHom.fst (Multiplicative ℤ_[p]) (Multiplicative ℤ_[p])).comp f)
      (absurd (l1 m) ·)
    refine ⟨⟨_, o.isTau.1.2⟩, o.isTau.1.1, fun e => one_ne_zero (α := ℤ_[p]) ?_⟩
    exact ((a1 ⟨_, o.isTau.1.2⟩ (q.w.I_le_D o.isTau.1.1)).trans (congrArg Prod.fst (f1 _ rfl))).symm.trans
      (key inferInstance (Torus.lift a) (a2 w wT (hw <| System.prime_subset hS.stable m ·) γ hγ.mem_D) _ e)
  refine ⟨S, k, ‹_›, x, eS ▸ fun m => fr.notMem (m.resolve_left hw) wT, le.trans l1, eS ▸ fun v => .imp (hc v) (c v),
    ⟨eS ▸ fr.isGoodModulus hS, ?_, ell, ?_, fun v m => ?_, ⟨v₀, ⟨l1 hv₀.1, hv₀.2⟩, ram _ hv₀.1⟩, thr⟩, fun e => one_ne_zero (α := ℤ_[p]) ?_⟩
  · refine (ker.trans_le (Ideal.span_mono (Set.image_mono (Set.range_subset_iff.2 fun _ => thr)))).antisymm (Ideal.span_le.2 ?_)
    rintro _ ⟨g, e, rfl⟩
    exact (RingHom.sub_mem_ker_iff x).2 ((congrArg Units.val e).trans x.map_one.symm)
  · obtain ⟨E, hE⟩ := exists_eps S
    simpa only [hE] using key inferInstance E ((hE γ).trans ((hγ.isDeep_iff hg.1).1 hd))
  · obtain m | m := eS.le m
    · exact (ram v m).imp fun _ h => ⟨v.I_le_D h.1, h.2⟩
    obtain ⟨φ, hφ⟩ := v.exists_isFrob D.K
    exact ⟨⟨φ, hφ.1⟩, hφ.mem_D, mt (ell _) (gen v m _ hφ).1⟩
  · obtain ⟨f, f1, f2⟩ := (D.c • w).exists_unramChar D.K
    obtain ⟨a, a1, a2⟩ := exists_char onto l2 cT f fun _ => f1
    have fc := hγ.conj (conj_iff D.c_mem_F)
    exact ((a1 (D.cK γ) fc.mem_D).trans (f2 _ fc)).symm.trans (key inferInstance (Torus.lift a)
      (a2 w wT (fun ⟨k, hk, e⟩ => hg.c_notMem_prime ⟨k⁻¹, inv_mem hk, inv_smul_eq_iff.2 e.symm⟩) γ hγ.mem_D) _ e)

end ArtinSoluble.L.Rep.WideToriPoints
