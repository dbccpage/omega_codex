import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Primitivity.CharacterConstruction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Primitivity.GoodLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.XiDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
namespace ArtinSoluble.L.Fam.FamilyPrimitivity
open Lines C.Mix.ValuationRingPoints C.Gal Iwasawa IsLocalRing PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {A R κ G H : Type} [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing R] [Field κ]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (E : Edge p G)

theorem exists_hom (f : Iwasawa A G →+* R) (h : ∀ a ∈ maximalIdeal A, f (algebraMap A _ a) = 0) (k : ∀ d ∈ E.D, E.ℓ d = 1 → f (of A d) = 1)
    (u : IsUnit (f (of A E.γ) - 1)) : ∃ F : E.𝔸 A →+* R, E.𝕀 A ≤ RingHom.ker F ∧ ∀ a, F (algebraMap _ _ a) = f a := by
  have le : E.I A ≤ RingHom.ker f := E.I_le h fun d a b => by simp [k d a b]
  exact ⟨Bdry.lift ⊥ f (Ideal.map_le_iff_le_comap.2 le) (by simpa [Edge.T]), Ideal.map_le_iff_le_comap.2 fun a m => by simpa using le m, by simp⟩

variable (A) in
theorem exists_field (a : C.Dir p G) (h : ∀ d ∈ E.D, a d = 1 ↔ E.ℓ d = 1) : ∃ (κ : Type) (_ : Field κ) (_ : CharP κ p) (F : E.𝔸 A →+* κ),
    E.𝕀 A ≤ RingHom.ker F ∧ ∀ g, F (algebraMap _ _ (of A g)) = 1 ↔ a g = 1 := by
  have := charP_residueField A hp.1
  have : PComplete p (ResidueField A) := .of_charP
  obtain ⟨κ, _, i, inj⟩ : ∃ (κ : Type) (_ : Field κ) (i : Iwasawa (ResidueField A) (Multiplicative ℤ_[p]) →+* κ), Function.Injective i :=
    ⟨FractionRing (Iwasawa (ResidueField A) (Multiplicative ℤ_[p])), inferInstance, _, IsFractionRing.injective _ _⟩
  let f := i.comp ((push _ a).toRingHom.comp (mapCoeff G (residue A)))
  have e (g) : f (of A g) = 1 ↔ a g = 1 := by simp [f, map_eq_one_iff i inj, map_eq_one_iff _ (of_injective (p := p))]
  obtain ⟨F, le, k⟩ := exists_hom E f (fun a m => by simp [f, (residue_eq_zero_iff a).2 m]) (fun d m => ((e d).trans (h d m)).2)
    (sub_ne_zero.2 (mt ((e _).trans (h _ E.γ_mem)).1 E.ℓ_γ)).isUnit
  exact ⟨κ, _, ((i.comp (algebraMap (ResidueField A) _)).charP_iff_charP p).1 ‹_›, F, le, fun g => by rw [k, e]⟩

variable {E} in
theorem exists_deform [Algebra ℤ_[p] A] {E' : Edge p H} {φ} (h : E.IsHom E' φ) (F₀ : E'.𝔸 A →+* κ) (le : E'.𝕀 A ≤ RingHom.ker F₀) (l : C.Dir p G) (hl : ∀ d ∈ E.D, l d = 1) :
    ∃ F : E.𝔸 A →+* κ⟦X⟧, E.𝕀 A ≤ RingHom.ker F ∧ (∀ x, constantCoeff (F x) = F₀ (Edge.map h (.id A) x)) ∧
      ∀ g (n : ℕ), F₀ (algebraMap _ _ (of A (φ g))) = 1 → l g = .ofAdd n → F (algebraMap _ _ (of A g)) = (1 + X) ^ n := by
  obtain ⟨f, hf⟩ : ∃ f : Iwasawa A G →+* κ, ∀ a, f a = F₀ (Edge.map h (.id A) (algebraMap _ _ a)) :=
    ⟨(F₀.comp (Edge.map h (.id A))).comp (algebraMap _ _), fun _ => rfl⟩
  have z {a} (m : a ∈ E.I A) : f a = 0 := by rw [hf, Edge.map_algebraMap]; exact le (Ideal.mem_map_of_mem _ (h.I_le (.id A) m))
  have u : IsUnit (f (E.T A)) := hf _ ▸ ((Bdry.isUnit_T _ _).map _).map _
  obtain ⟨F, k, e⟩ := exists_hom E ((PowerSeries.map f).comp (C.ser (.id A _) l)) (fun a m => by simp [z (E.algebraMap_mem_I m)])
    (fun d m k => by simp [hl d m, show f (of A d) = 1 by simpa [sub_eq_zero] using z (E.of_sub_one_mem_I A m k)])
    (by simpa [isUnit_iff_constantCoeff, hl _ E.γ_mem, Edge.T] using u)
  have : constantCoeff.comp F = F₀.comp (Edge.map h (.id A)) :=
    Bdry.hom_ext ⊥ (fun a m => by simp [RingHom.mem_ker.1 (k (Ideal.mem_map_of_mem _ m))]) fun a => by
      simp only [RingHom.comp_apply, e, ← hf]
      exact congrArg f (C.constantCoeff_ser (.id A _) l a)
  refine ⟨F, k, RingHom.congr_fun this, fun g n h k => ?_⟩
  simp [e, k, C.bin, show f (of A g) = 1 by simpa [hf]]

theorem sah_of_character_ne_one {Γ M : Type} [Group Γ] [CommGroup M] (π : Γ →* M) (ρ : MatRep Γ Unit κ) (h : ∀ g, π g = 1 → ρ g () () = 1) {z}
    (hz : ρ z () () ≠ 1) : Density.SahLemmaHypotheses ρ.lin π.ker where
  normal := MonoidHom.normal_ker _
  trivial g hg := LinearMap.ext fun v => by rw [C.lin_eq, h g hg]; simp
  span_eq_top := eq_top_iff.2 fun f _ => by
    have : f = f (Pi.single () 1) () • ρ.lin 1 := by ext; simp
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  central := ⟨z, fun g => by simp, by
    convert (sub_ne_zero.2 hz).isUnit.map (algebraMap κ (Module.End κ (Unit → κ)))
    exact LinearMap.ext fun v => by rw [LinearMap.sub_apply, C.lin_eq]; simp⟩

theorem unit_pow [CharP κ p] (f : ℤ_[p] →+* κ) (u : ℤ_[p]ˣ) : f u ^ (p - 1) = 1 := by
  have : u.1 ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by simp [ZMod.pow_card_sub_one_eq_one (u.isUnit.map PadicInt.toZMod).ne_zero]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  simpa [sub_eq_zero] using map_dvd f this

variable {D : Setting p} {S T 𝓛 : Set (Place p)}

theorem ne_two (D : Setting p) : p ≠ 2 := by have := D.N_eq; unfold Basic.N at this; omega
theorem complex (D : Setting p) : TotallyComplex D.K.toSubgroup := D.E.complex.mono D.K_le_E

variable (A) in
theorem isRep_universalBranchRep (b) (hS : IsLevel D.K.toSubgroup S) : (universalBranchRep D A b S).IsRep (Iwasawa A (Cl D.K.toSubgroup S)) S := by
  have := System.zpFinite hS
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup S)) := {}
  have e (g) : (br D b g : ℂ_[p]) = (sgn D b g : ℤ) := by cases b; exacts [Int.cast_one.symm, rfl]
  have i : Function.Injective fun u : ℤˣ => ((u : ℤ) : ℂ_[p]) := Int.cast_injective.comp Units.val_injective
  have lc : IsLocallyConstant (sgn D b) := (IsLocallyConstant.iff_continuous _).2 ((continuous_of_discreteTopology.isClosedEmbedding i).continuous_iff.2
    ((Units.continuous_val.comp (br D b).continuous).congr e))
  have r := (C.isRep_universalChar A hS).twist (χ := (Units.map (Int.castRingHom (Iwasawa A (Cl D.K.toSubgroup S))).toMonoidHom).comp (sgn D b))
    (.of_isLocallyConstant (lc.comp fun u => ((u : ℤ) : Iwasawa A (Cl D.K.toSubgroup S))))
    fun g ⟨w, hw, hg⟩ => by simp [show sgn D b g = 1 from i (by simp [← e, br_unramifiedOutside D b S w hw g hg])]
  convert r using 1; exact MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp

theorem sgn_unr {w : Place p} {g : D.K.toSubgroup} (h : ↑g ∈ w.I) : sgn D true g = 1 :=
  Units.ext (Int.cast_eq_one.1 ((branchCharacter_true D g).symm.trans (congrArg Units.val (br_unramifiedOutside D true ∅ w id g h))))

theorem urep_eq_of_sgn_eq_one (b) {g : D.K.toSubgroup} (h : sgn D true g = 1) : universalBranchRep D A b S g () () = of A (toCl _ S g) := by
  have : sgn D b g = 1 := by cases b; exacts [rfl, h]
  simp [this, C.universalChar]

theorem Start.exists_lines [CharP κ p] [Algebra A κ] (o : ℤ_[p] →+* A) {l a} (h : Start S T 𝓛 D.toR l a) (reg : ∀ w ∈ T, ¬ Kills a w.D) {z} (hz : z ∈ T \ pPlaces p)
    {I : Type} [Fintype I] {d : I → ℕ} {ρ : I → MatRep D.K.toSubgroup Unit κ} {c : ∀ i, Fin (d i) → 𝔾 p →₀ κ} (card : ∀ i, d i = D.K.toSubgroup.index / 2)
    (ind : ∀ i, Indep A (ρ i) (pPlaces p) (c i)) (rep : ∀ i, (ρ i).IsRep A T) (e : ∀ i g, sgn D true g = 1 → (ρ i g () () = 1 ↔ a g = 1))
    (hL : IsPrimeSet D.K 𝓛) : (∀ i g, ρ i g () () = 1 → a g = 1) ∧ ∃ (n : ℕ) (Q : Fin n → Marked p), IsNew D.K (T ∪ 𝓛) Q ∧
      (∀ j, D.toΓ (inK _ (Q j).φ) ≠ 1 ∧ sgn D true (inK _ (Q j).φ) = 1 ∧ a (inK _ (Q j).φ) = 1) ∧
      ∀ i, Point A (ρ i) T (T \ pPlaces p) z (c i) Q ∧ ∃ J, LineConditions.Triv A (ρ i) T (T \ pPlaces p) (c i) Q J := by
  have fin (i g) {n : ℕ} (n0 : n ≠ 0) (k : ρ i g () () ^ n = 1) : a g = 1 := by
    have pw (g) (n : ℕ) : ρ i (g ^ n) () () = ρ i g () () ^ n := by simpa only [Matrix.det_unique, map_pow] using Matrix.det_pow (ρ i g) n
    have := (e i ((g ^ n) ^ 2) (by rw [map_pow, Int.units_sq])).1 (by rw [pw, pw, k, one_pow])
    rw [map_pow, map_pow] at this
    simpa [n0] using this
  have tt (i) (g : D.K.toSubgroup) : (ρ i).tate A g () () = (algebraMap A κ).comp o (eps p g) * ρ i g⁻¹ () () := by
    simp [MatRep.tate_apply, epsChar_eq (PComplete.mem_maximalIdeal p A) o]
  have r1 (i g) (k : ρ i g () () = 1) : a g = 1 := fin i g one_ne_zero (by rwa [pow_one])
  have r2 (i g) (k : (ρ i).tate A g () () = 1) : a g = 1 := by
    simpa using fin i g⁻¹ (Nat.sub_ne_zero_of_lt hp.1.one_lt) (by simpa only [tt, mul_pow, unit_pow, one_mul, one_pow] using congrArg (· ^ (p - 1)) k)
  replace reg (w) (m : w ∈ T) : ∃ g : D.K.toSubgroup, ↑g ∈ w.D ∧ a g ≠ 1 := by by_contra! k; exact reg w m k
  have P (i) : Point A (ρ i) T (T \ pPlaces p) z (c i) Empty.elim :=
    ⟨LineConditions.SelmerKillingLines.defect (complex D) h.level hz (by simp [card]), rep i, by rw [Set.diff_diff_cancel_left h.level.2]; exact ind i,
      fun w m => C.localInv_eq_bot ((reg w m.1).imp fun g => .imp_right (mt (r1 i g))),
      fun w m => C.localInv_eq_bot ((reg w m.1).imp fun g => .imp_right (mt (r2 i g))), ⟨nofun, nofun, nofun⟩, nofun⟩
  obtain ⟨π, hπ⟩ : ∃ π : D.K.toSubgroup →* ℤ_[p]ˣ × ℤˣ × Multiplicative ℤ_[p], ∀ g, π g = 1 ↔ eps p g = 1 ∧ sgn D true g = 1 ∧ a g = 1 :=
    ⟨((eps p).toMonoidHom.comp D.K.toSubgroup.subtype).prod ((sgn D true).prod a.toMonoidHom), fun g => by simp⟩
  have dc := C.isDeepCoset h.level
  have dc : IsDeepCoset T π.ker 1 := by
    obtain ⟨F, k⟩ := ArtinSoluble.Aux.exists_cl a h.unr
    refine ⟨fun x m => (hπ x).2 ⟨dc.2 x (dc.1 x m), (D.mem_Kω.1 ?_).2, (k _ x.2).symm.trans (by rw [cl_eq_one_of_mem_ramKer m, map_one])⟩, fun g m => ((hπ g).1 m).1, dc.3⟩
    exact (ramKer_le_iff (L := D.Kω.toSubgroup) h.level.stable D.Kω.isClosed).2 (fun w _ g k => D.mem_Kω.2 ⟨k.2, sgn_unr (g := ⟨g, k.2⟩) k.1⟩) m
  obtain ⟨g, g1, g2, g3⟩ := h.line
  obtain ⟨x, -, -, ne⟩ := h.rich
  obtain ⟨n, Q, ok, gd, t⟩ := LineConditions.SelmerKillingLines.exists_all (H := π.ker) D.toΓ.toMonoidHom (toΓ_ramKer D.toR) (g := g ^ 2) ((hπ _).2 (by simp [g1, g3, Int.units_sq]))
    ((D.goodElt_pow (g ^ 2).2 hp.1.ne_zero).2 ((D.goodElt_pow g.2 two_ne_zero).2 ⟨g.2, g2⟩)).2 .univ dc (h.level.union hL) Set.subset_union_left P
    (fun i => sah_of_character_ne_one π _ (fun g k => let ⟨_, b, c⟩ := (hπ g).1 k; (e i g b).2 c) (mt (r1 i x) ne))
    fun i => sah_of_character_ne_one π _ (fun g k => let ⟨a, b, c⟩ := (hπ g).1 k; by rw [tt, a, (e i g⁻¹ (by simp [b])).2 (by simp [c])]; simp) (mt (r2 i x) ne)
  refine ⟨r1, n, Q, ok.1, fun j => ⟨gd j, ?_⟩, fun i => ⟨ok.point (P i) Set.subset_union_left
    (sah_of_character_ne_one π _ (fun g k => let ⟨_, b, c⟩ := (hπ g).1 k; (e i g b).2 c) (mt (r1 i x) ne)), t i (by simp)⟩⟩
  obtain ⟨γ, m, k⟩ := ok.2 j
  rw [k, inK_coe, mul_one]; exact ((hπ γ).1 m).2

theorem on_D [Fact (IsLevel D.K.toSubgroup T)] {l l' : C.Dir p (Cl D.K.toSubgroup T)}
    (h : ∀ w ∈ pPlaces p, ∀ x : D.K.toSubgroup, ↑x ∈ w.D → l (toCl _ T x) = l' (toCl _ T x)) : ∀ d ∈ (edge D.B D.K T).D, l d = l' d :=
  show unitsIn _ _ ≤ l.toMonoidHom.eqLocus l' from iSup₂_le fun w m => Subgroup.map_le_iff_le_comap.2 fun x k => h w m x (Place.I_le_D _ k)

set_option maxHeartbeats 800000 in
theorem atLarge [Algebra ℤ_[p] A] {I : Type} [Fintype I] (b : I → Bool) (Θ : I → ∀ T [Fact (IsLevel D.K.toSubgroup T)], (edge D.B D.K T).𝔸 A)
    (xi : ∀ S [Fact (IsLevel D.K.toSubgroup S)] i, ∃ n c, IsXi (n := n) D (b i) S (Θ i) c) (hS : IsLevel D.K.toSubgroup S)
    (hL : IsPrimeSet D.K.toSubgroup 𝓛) (dj : Disjoint S 𝓛) : AtLarge D S 𝓛 fun T _ => ∀ i, Through D (S \ pPlaces p) 𝓛 (Θ i T) := by
  classical
  have := Fact.mk (isLevel_pPlaces (p := p) D.K.toSubgroup)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : C.Dir p _, ∀ g, ℓ g = 1 ↔ (edge D.B D.K (pPlaces p)).ℓ g = 1 := ⟨_, fun _ => (edge D.B D.K (pPlaces p)).top.ℓ₁_eq_one rfl⟩
  obtain ⟨T, a, h⟩ := exists_start (D := D.toR) (ne_two D) (complex D) hS hL dj (ℓ.comp (toCl _ _))
  have := Fact.mk h.level
  have reg (w) (m : w ∈ T) : ¬ Kills a w.D := fun k => h.reg w ⟨m, fun m => by
    obtain ⟨x, i, K, ne⟩ := D.B.exists_ell_ne D.K m
    have := (hℓ (toCl _ _ _)).1 ((h.eq w m ⟨x, K⟩ (Place.I_le_D _ i)).symm.trans (k _ (Place.I_le_D _ i)))
    rw [Base.edge_ℓ, Base.HasEll.ellOn_apply] at this
    exact ne this⟩ k
  obtain ⟨a', ha⟩ := ArtinSoluble.Aux.exists_cl a h.unr
  replace ha (g) : a' (toCl _ T g) = a g := by rw [← cl_coe]; exact ha _ g.2
  obtain ⟨κ, _, _, F₀, le₀, e₀⟩ := exists_field A (edge D.B D.K T) a' fun d m => by
    rw [on_D (l := a') (l' := ℓ.comp (Cl.map le_rfl h.level.2)) (fun w m x k => by rw [ha, h.eq w m x k]; simp) d m]
    exact (hℓ _).trans ((isHom_map D.B le_rfl h.level.2).ker d m)
  obtain ⟨_, alg⟩ : ∃ _ : Algebra (Iwasawa A (Cl D.K.toSubgroup T)) κ, ∀ a : Iwasawa A (Cl D.K.toSubgroup T), F₀ (algebraMap _ _ a) = algebraMap _ _ a :=
    ⟨(F₀.comp (algebraMap _ _)).toAlgebra, fun _ => rfl⟩
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup T)) := {}
  choose d c xi using xi T
  obtain ⟨z, hz⟩ := h.tame
  obtain ⟨r1, n, Q, new, fr, pt⟩ := h.exists_lines ((algebraMap A _).comp (algebraMap _ A)) reg hz (fun i => (xi i).card) (fun i => (xi i).indep κ F₀ alg)
    (fun i => (isRep_universalBranchRep A _ h.level).base κ) (fun i g k => by rw [← ha, ← e₀, alg, ← urep_eq_of_sgn_eq_one (b i) k]; rfl) hL
  have h1 := Bundle.level (h.level.union hL) Q
  obtain ⟨g, g1, g2, g3⟩ := h.rich
  obtain ⟨U, aux, deep, o⟩ := ArtinSoluble.Aux.exists_onto (ne_two D) (complex D) h1 (rich_ne_one₂ D.toR a g1 g2 g3)
  have hT := (Bundle.level h.level Q).union aux.1
  have := Fact.mk hT
  have le : T ⊆ T ∪ primes D.K Q ∪ U := fun _ m => .inl (.inl m)
  refine ⟨_, this, h.le.trans le, (h.disj.union_left (Set.disjoint_left.2 fun w m k => ?_)).union_left (aux.disjoint.symm.mono_right fun _ m => .inl (.inr m)), ?_, fun i => ?_⟩
  · obtain ⟨j, g, m', rfl⟩ := Set.mem_iUnion.1 m
    exact new.not_mem j (.inr ((hL.stable.smul_mem_iff m').1 k))
  · rintro w ⟨(m | m) | m, k⟩
    exacts [h.good w ⟨m, k⟩, (Set.mem_iUnion.1 m).elim fun j => good_prime (new.deep j) (fun k => new.not_mem j (.inl (h.level.2 k))) (fr j).1,
      ⟨good_aux h1 aux (Set.forall_mem_image.2 fun g k => ⟨g.2, k.2⟩) m, deep w m⟩]
  obtain ⟨P, J, t⟩ := pt i
  obtain ⟨_, H⟩ := exists_takes (.id _) continuous_id (h.level.union hL) new o (fun j => (if j ∈ J then 1 else 0 : ℕ)) fun j => (if j ∈ J then 0 else 1 : ℕ)
  obtain ⟨l, hl⟩ := (H.hom.mono (T := T ∪ primes D.K Q ∪ U) fun _ h => h.symm.imp_left .inr).exists_dir
  obtain ⟨F, ker, const, val⟩ := exists_deform (isHom_map D.B (le_refl D.K) le) F₀ le₀ l (on_D (l' := 1) fun w m x k => (hl x).trans (H.triv w (.inl (h.level.2 m)) x k))
  replace val (g) (n : ℕ) (k : a g = 1) := val (toCl _ _ g) n ((e₀ _).2 (by simpa [ha]))
  refine ⟨RingHom.ker F, RingHom.ker_isPrime F, ker, ?_, fun w g m => ?_⟩
  swap
  · rw [RingHom.sub_mem_ker_iff, Edge.coe_univ, val g 0 (h.through w g m), pow_zero, map_one]
    rw [Nat.cast_zero]
    exact (hl g).trans (m.elim (fun m => H.triv w (.inr m.1) g m.2) fun m => H.triv w (.inl (h.le m.1.1)) g (Place.I_le_D _ m.2))
  obtain ⟨c', Δ, hc, hΔ, as⟩ := (xi i).det _ le z ⟨le hz.1, hz.2⟩
  rw [RingHom.mem_ker, (as.map F).eq_zero_iff, map_app]
  have : CA.IsCNL (Iwasawa A (Cl D.K.toSubgroup (T ∪ primes D.K Q ∪ U))) := {}
  have : IsLocalHom (push A (Cl.map (le_refl D.K.toSubgroup) le)).toRingHom := ⟨(isLocalHom_push (p := p) _).1⟩
  refine LineConditions.SelmerKillingLines.lead (ne_two D) P t hT Set.subset_union_left (fun w m φ k => mt (r1 i φ) ?_) (push A (Cl.map (le_refl D.K.toSubgroup) le)).toRingHom
    (isRep_universalBranchRep A _ hT) (fun g => by simp [C.universalChar]) hΔ (F.comp (algebraMap _ _)) constantCoeff (fun x => by simp [const, alg])
    (fun j g => by simp only [Finsupp.mapRange_apply, const, hc]) (fun j => ?_) fun j => ?_
  · obtain ⟨_, ⟨g, hg, rfl⟩, -, e⟩ := aux.cl_frob (m.1.resolve_left m.2) k
    rw [← ha, ← cl_coe, e T fun _ m => .inl (.inl m), cl_coe, ha]; exact hg.1
  · have m : ↑(inK D.K.toSubgroup (Q j).τ) ∈ (Q j).w.I := by rw [inK_of_mem (new.deep j).isTau.1.2]; exact (new.deep j).isTau.1.1
    rw [urep_eq_of_sgn_eq_one _ (sgn_unr m), RingHom.comp_apply, val _ _ (h.unr _ (P.new.not_mem j) _ m) ((hl _).trans (H.τ j))]
    by_cases k : j ∈ J <;> simp [k, X_ne_zero]
  · rw [urep_eq_of_sgn_eq_one _ (fr j).2.1, RingHom.comp_apply, val _ _ (fr j).2.2 ((hl _).trans (H.φ j))]
    by_cases k : j ∈ J <;> simp [k, X_ne_zero]

end ArtinSoluble.L.Fam.FamilyPrimitivity
